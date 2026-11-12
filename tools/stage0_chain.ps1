# Phase 7, Stage-0 calibration ladder, LLM arms (research/prereg/PHASE7_STAGE0_LADDER_PREREG.md with amendment S0-A1):
# clause LoRA training (phase-6 recipe), then L0 and L2 on the 16 calibration classes and the 128 ALPS units, then
# the report with rule K1. Started by hand only after the symbolic arms have run on every unit and K1's power has
# been appended to the pre-registration.
#   powershell -NoProfile -ExecutionPolicy Bypass -File tools\stage0_chain.ps1
# Resumable. Stops on battery, on a failed preflight, or when another process already holds the GPU; it never
# touches that process. It runs nothing of V7 and touches no confirmation data.
$ErrorActionPreference = "Continue"
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$logs = "runs7v\logs"
$chain = "$logs\stage0_chain.log"
function Say($m) { "$(Get-Date -Format 'HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $chain }
function Guard() {
    if ((Get-CimInstance -Namespace root\wmi -ClassName BatteryStatus).PowerOnline -ne $true) { Say "on battery: stop"; exit 2 }
    $used = [int]((nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits) | Select-Object -First 1)
    if ($used -gt 6000) { Say "GPU already holds $used MiB (another process): stop, nothing touched"; exit 4 }
}
function Run($name, $argList) {
    Guard
    Say "START $name"
    $p = Start-Process -FilePath $py -ArgumentList $argList -NoNewWindow -PassThru -Wait `
        -RedirectStandardOutput "$logs\$name.out" -RedirectStandardError "$logs\$name.err"
    Get-Content "$logs\$name.out" | Out-File -Append -Encoding utf8 "$logs\$name.log"
    Say "END   $name exit=$($p.ExitCode)"
    return $p.ExitCode
}
Say "LLM arms of the Stage-0 ladder: start"
while (Get-CimInstance Win32_Process -Filter "Name='python.exe'" | Where-Object { $_.CommandLine -match "tools\.v7c run" }) { Start-Sleep -Seconds 20 }
Guard
$p = Start-Process -FilePath $py -ArgumentList @("-m", "tools.gpu_preflight") -NoNewWindow -PassThru -Wait -RedirectStandardOutput "$logs\stage0_preflight.out" -RedirectStandardError "$logs\stage0_preflight.err"
if ($p.ExitCode -ne 0) { Say "preflight failed: stop"; exit 3 }
Say "preflight ok"
if (-not (Test-Path artifacts\phase7\L2c-8B\train_info.json)) {
    if ((Run "stage0_train_L2c" @("-u", "-m", "tools.train6c", "--model", "Qwen3-8B", "--steps", "300", "--out", "artifacts/phase7/L2c-8B")) -ne 0) { Say "LoRA training failed"; exit 6 }
}
if ((Run "stage0_L0" @("-u", "-m", "tools.ladder7", "llm", "--name", "L0", "--model", "Qwen3-8B")) -ne 0) { Say "L0 failed"; exit 7 }
if ((Run "stage0_L2" @("-u", "-m", "tools.ladder7", "llm", "--name", "L2", "--model", "Qwen3-8B", "--adapter", "artifacts/phase7/L2c-8B")) -ne 0) { Say "L2 failed"; exit 8 }
Run "stage0_report" @("-u", "-m", "tools.ladder7", "report") | Out-Null
Say "STAGE 0 LADDER DONE"
