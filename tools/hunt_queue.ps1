# Phase 7 GPU queue (the user's instruction of 2026-11-12): the ladder's LoRA arms as they stand, and the discovery
# hunt on the frozen open list (research/hunt_open_list.json), interleaved on the one GPU. Sampling steps run one
# after another on the GPU; every check runs as its own CPU process next to them.
#   powershell -NoProfile -ExecutionPolicy Bypass -File tools\hunt_queue.ps1
# Resumable (finished batches are skipped). Hunt sampling stops after 3 GPU-hours. Stops on battery, on a failed
# preflight, or when another process already holds the GPU; it never touches that process.
$ErrorActionPreference = "Continue"
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$logs = "runs7h\logs"
New-Item -ItemType Directory -Force $logs | Out-Null
$q = "$logs\queue.log"
$adapter = "artifacts/phase7/L2c-8B"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $q }
function Guard() {
    if ((Get-CimInstance -Namespace root\wmi -ClassName BatteryStatus).PowerOnline -ne $true) { Say "on battery: stop"; exit 2 }
    $used = [int]((nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits) | Select-Object -First 1)
    if ($used -gt 6000) { Say "GPU already holds $used MiB (another process): stop, nothing touched"; exit 4 }
}
function Gpu($name, $argList) {          # a sampling step: waits for it
    Guard
    Say "GPU START $name"
    $p = Start-Process -FilePath $py -ArgumentList $argList -NoNewWindow -PassThru -Wait -RedirectStandardOutput "$logs\$name.out" -RedirectStandardError "$logs\$name.err"
    Say "GPU END   $name exit=$($p.ExitCode)"
    return $p.ExitCode
}
function Cpu($name, $argList) {          # a checking step: started and left running
    Say "CPU START $name"
    Start-Process -FilePath $py -ArgumentList $argList -NoNewWindow -RedirectStandardOutput "$logs\$name.out" -RedirectStandardError "$logs\$name.err" | Out-Null
}
function HuntHours() {
    $s = 0.0
    Get-ChildItem runs7h\*.texts.json -ErrorAction SilentlyContinue | ForEach-Object { $s += [double]((Get-Content $_.FullName -Raw | ConvertFrom-Json).gen_secs) }
    return $s / 3600.0
}
Say "queue start; waiting for the clause LoRA"
while (-not (Test-Path "$adapter\train_info.json")) {
    if (-not (Get-CimInstance Win32_Process -Filter "Name='python.exe'" | Where-Object { $_.CommandLine -match "tools\.train6c" })) { Start-Sleep -Seconds 5; if (-not (Test-Path "$adapter\train_info.json")) { Say "training is not running and no adapter exists: stop"; exit 5 } }
    Start-Sleep -Seconds 15
}
Start-Sleep -Seconds 10
Say "adapter present: $((Get-FileHash "$adapter\lora.pt" -Algorithm SHA256).Hash)"
# 1. hunt: the 52 order-five targets, 256 samples each
if ((Gpu "hunt_order5" @("-u", "-m", "tools.hunt7", "sample", "--part", "order5", "--k", "256", "--adapter", $adapter)) -ne 0) { exit 6 }
Cpu "check_order5" @("-u", "-m", "tools.hunt7", "check", "--batch", "L2_order5_k256_s0", "--workers", "6")
# 2. ladder arm L2 as registered (128 samples per law, 288 laws)
if ((Gpu "ladder_L2_gen" @("-u", "-m", "tools.ladder7", "llm", "--name", "L2", "--model", "Qwen3-8B", "--adapter", $adapter, "--gen-only")) -ne 0) { exit 7 }
Cpu "ladder_L2_check" @("-u", "-m", "tools.ladder7", "llm", "--name", "L2", "--model", "Qwen3-8B", "--adapter", $adapter, "--workers", "5")
# 3. hunt: ALPS hard tier in the frozen order, 32 samples each, first block
if ((HuntHours) -lt 3.0) {
    if ((Gpu "hunt_alps_0" @("-u", "-m", "tools.hunt7", "sample", "--part", "alps", "--start", "0", "--count", "1000", "--k", "32", "--adapter", $adapter)) -ne 0) { exit 8 }
    Cpu "check_alps_0" @("-u", "-m", "tools.hunt7", "check", "--batch", "L2_alps_00000_01000_k32_s0", "--workers", "5")
}
# 4. ladder arm L0 as registered (untrained Qwen3-8B)
if ((Gpu "ladder_L0_gen" @("-u", "-m", "tools.ladder7", "llm", "--name", "L0", "--model", "Qwen3-8B", "--gen-only")) -ne 0) { exit 9 }
Cpu "ladder_L0_check" @("-u", "-m", "tools.ladder7", "llm", "--name", "L0", "--model", "Qwen3-8B", "--workers", "4")
# 5. hunt: the rest of the ALPS hard tier, until 3 GPU-hours of hunt sampling
foreach ($b in @(@(1000, "L2_alps_01000_02000_k32_s0"), @(2000, "L2_alps_02000_03000_k32_s0"), @(3000, "L2_alps_03000_03964_k32_s0"))) {
    $h = HuntHours
    if ($h -ge 3.0) { Say ("hunt sampling has used {0:N2} GPU-hours: no further hunt batch" -f $h); break }
    if ((Gpu "hunt_alps_$($b[0])" @("-u", "-m", "tools.hunt7", "sample", "--part", "alps", "--start", "$($b[0])", "--count", "1000", "--k", "32", "--adapter", $adapter)) -ne 0) { exit 10 }
    Cpu "check_alps_$($b[0])" @("-u", "-m", "tools.hunt7", "check", "--batch", $b[1], "--workers", "5")
}
Say ("QUEUE DONE; hunt sampling used {0:N2} GPU-hours" -f (HuntHours))
