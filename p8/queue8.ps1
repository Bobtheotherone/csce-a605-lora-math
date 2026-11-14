# Phase 8, first GPU run (only after the user's go): train the lemma proposer, then the development-set arms.
# Every step is resumable; the queue stops on battery, on a capped GPU, or if another process holds the GPU.
#   powershell -NoProfile -ExecutionPolicy Bypass -File p8\queue8.ps1
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
New-Item -ItemType Directory -Force runs8\logs | Out-Null
$log = "runs8\logs\queue8.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
function OnAC() { return ((Get-CimInstance -Namespace root\wmi -ClassName BatteryStatus).PowerOnline -eq $true) }
function GpuFree() {
    # another process holding more than 4 GB of GPU memory means the GPU is in use by someone else
    $used = [int]((nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits) | Select-Object -First 1)
    return ($used -lt 4000)
}
function Step($name, $argv, $out) {
    if (-not (OnAC)) { Say "on battery before $name : queue stops"; exit 2 }
    Say "START $name"
    & $py -u @argv *>> $out
    Say "END $name exit $LASTEXITCODE"
    if ($LASTEXITCODE -ne 0) { Say "queue stops after $name"; exit $LASTEXITCODE }
}
Say "queue8 start"
if (-not (GpuFree)) { Say "the GPU is in use by another process: queue does not start"; exit 3 }
& $py -m tools.gpu_preflight *>> runs8\logs\preflight8.out
if ($LASTEXITCODE -ne 0) { Say "GPU capped (preflight exit $LASTEXITCODE): queue does not start; ask the user"; exit 1 }
$ad = "artifacts/phase8/step-4B-r0"
if (-not (Test-Path "$ad\lora.pt")) {
    Step "train step-4B-r0" @("-m","p8.lora8","--model","Qwen3-4B","--steps","1000","--batch","32","--micro","16","--ckpt","100","--out",$ad) "runs8\logs\train_step-4B-r0.out"
}
Step "arm L1 (LoRA) on dev" @("-m","p8.arm8","run","--set","dev","--name","L1","--model","Qwen3-4B","--adapter",$ad,"--k","32","--rounds","8","--b","2","--budget","120") "runs8\logs\arm_L1_dev.out"
Step "arm L0 (untrained base) on dev" @("-m","p8.arm8","run","--set","dev","--name","L0","--model","Qwen3-4B","--k","32","--rounds","8","--b","2","--budget","120") "runs8\logs\arm_L0_dev.out"
Step "arm Srand (random small equations) on dev" @("-m","p8.arm8","run","--set","dev","--name","Srand","--symbolic","rand","--k","32","--rounds","8","--b","2","--budget","120") "runs8\logs\arm_Srand_dev.out"
foreach ($r in "L1_dev_s0","L0_dev_s0","Srand_dev_s0") { & $py -m p8.arm8 cert --run $r *>> runs8\logs\cert_dev.out }
& $py -m p8.arm8 table *>> runs8\logs\queue8_table.out
Say "queue8 done"
