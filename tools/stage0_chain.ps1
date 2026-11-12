# Phase 7, after the V7 dev chain: (1) V7 frontier curves on dev and the dev report (amendment V7-A2);
# (2) Stage-0 calibration ladder, GPU arms (research/prereg/PHASE7_STAGE0_LADDER_PREREG.md): clause LoRA training,
#     L0 and L2 on Trace-Tree's 32 classifications, report with rule K1.
#   powershell -NoProfile -ExecutionPolicy Bypass -File tools\stage0_chain.ps1
# No confirmation data is touched (no stage-2 freeze exists). Resumable. Stops on battery, on a failed preflight, or
# when another process already holds the GPU; it never touches that process.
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
Say "waiting for the V7 dev chain"
while (Get-CimInstance Win32_Process -Filter "Name='powershell.exe'" | Where-Object { $_.CommandLine -match "v7c_dev\.ps1" }) { Start-Sleep -Seconds 20 }
Say "V7 dev chain ended"
Guard
$p = Start-Process -FilePath $py -ArgumentList @("-m", "tools.gpu_preflight") -NoNewWindow -PassThru -Wait -RedirectStandardOutput "$logs\stage0_preflight.out" -RedirectStandardError "$logs\stage0_preflight.err"
if ($p.ExitCode -ne 0) { Say "preflight failed: stop"; exit 3 }
Say "preflight ok"
# (1) V7 on dev: frontier curves, selection table, report
if ((Run "v7c_dev_curve" @("-u", "-m", "tools.v7c", "curve", "--setting", "dev", "--seed", "0")) -ne 0) { Say "curve step failed"; exit 5 }
Run "v7c_dev_select_final" @("-u", "-m", "tools.v7c", "select") | Out-Null
Run "v7c_dev_report" @("-u", "-m", "tools.v7c_report", "--setting", "dev") | Out-Null
Say "V7 DEV DONE"
# (2) Stage-0 ladder, GPU arms
if (-not (Test-Path artifacts\phase7\L2c-8B\train_info.json)) {
    if ((Run "stage0_train_L2c" @("-u", "-m", "tools.train6c", "--model", "Qwen3-8B", "--steps", "300", "--out", "artifacts/phase7/L2c-8B")) -ne 0) { Say "LoRA training failed"; exit 6 }
}
if ((Run "stage0_L0" @("-u", "-m", "tools.ladder7", "llm", "--name", "L0", "--model", "Qwen3-8B")) -ne 0) { Say "L0 failed"; exit 7 }
if ((Run "stage0_L2" @("-u", "-m", "tools.ladder7", "llm", "--name", "L2", "--model", "Qwen3-8B", "--adapter", "artifacts/phase7/L2c-8B")) -ne 0) { Say "L2 failed"; exit 8 }
Run "stage0_report" @("-u", "-m", "tools.ladder7", "report") | Out-Null
Say "STAGE 0 LADDER DONE"
