# Phase 8, first GPU run (only after the user's go): train the lemma proposer, then the development-set arms.
# Every step is resumable; the queue stops on battery, on a capped GPU, or if another process holds the GPU.
#   powershell -NoProfile -ExecutionPolicy Bypass -File p8\queue8.ps1
# Integration of 2026-11-16 (from the arm-audit copy runs8/agents/arm-audit/patches/queue8_patched.ps1):
#   Q1 the power watchdog p8\watchdog8.ps1 runs next to the jobs (INVARIANTS A8: the arms check AC between rounds,
#      the trainer every 10 steps; the watchdog stops every 'python -m p8.*' process within 15 s of a power loss)
#   Q2 the audited scripts p8.lora8b (atomic checkpoints, power check every 10 steps, stop on a non-finite loss) and
#      p8.arm8b (interrupted-round resume, per-chunk seeds, resume-stable Srand, full provenance, legs mode multi_c)
#   Q3 the arms run on the development ids below L0300 only; dev.json ids L0300-L0545 stay untouched for a later,
#      pre-registered evaluation
#   Training rows: runs8/data/step_rows.json as rebuilt by p8.steps8 on 2026-11-16 (firewall classes and the phase-5
#   development pool removed at the level of every equation of a row).
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
New-Item -ItemType Directory -Force runs8\logs | Out-Null
$log = "runs8\logs\queue8.log"
$ids = 300                                                                                   # Q3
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
if (-not (OnAC)) { Say "on battery: queue does not start"; exit 2 }
if (-not (GpuFree)) { Say "the GPU is in use by another process: queue does not start"; exit 3 }
& $py -m tools.gpu_preflight *>> runs8\logs\preflight8.out
if ($LASTEXITCODE -ne 0) { Say "GPU capped (preflight exit $LASTEXITCODE): queue does not start; ask the user"; exit 1 }
# Q1: it matches every 'python -m p8.' process on the machine, so no other phase-8 job may run while the queue runs.
Start-Process -FilePath powershell.exe -WindowStyle Hidden -ArgumentList @("-NoProfile", "-ExecutionPolicy", "Bypass", "-File", "p8\watchdog8.ps1")
Say "watchdog8 started"
$ad = "artifacts/phase8/step-4B-r0"
if (-not (Test-Path "$ad\lora.pt")) {
    Step "train step-4B-r0" @("-m","p8.lora8b","--model","Qwen3-4B","--steps","1000","--batch","32","--micro","16","--ckpt","100","--out",$ad) "runs8\logs\train_step-4B-r0.out"
}
$sel = @("--id-below", "$ids")
Step "arm L1 (LoRA) on dev" (@("-m","p8.arm8b","run","--set","dev","--name","L1","--model","Qwen3-4B","--adapter",$ad,"--k","32","--rounds","8","--b","2","--budget","120") + $sel) "runs8\logs\arm_L1_dev.out"
Step "arm L0 (untrained base) on dev" (@("-m","p8.arm8b","run","--set","dev","--name","L0","--model","Qwen3-4B","--k","32","--rounds","8","--b","2","--budget","120") + $sel) "runs8\logs\arm_L0_dev.out"
Step "arm Srand (random small equations) on dev" (@("-m","p8.arm8b","run","--set","dev","--name","Srand","--symbolic","rand","--k","32","--rounds","8","--b","2","--budget","120") + $sel) "runs8\logs\arm_Srand_dev.out"
foreach ($r in "L1_dev_s0","L0_dev_s0","Srand_dev_s0") { & $py -m p8.arm8b cert --run $r *>> runs8\logs\cert_dev.out }
& $py -m p8.arm8b table *>> runs8\logs\queue8_table.out
Say "queue8 done"
