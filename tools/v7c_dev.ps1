# Phase 7, V7 dev stage (pre-registration: research/prereg/PHASE7_V7_PREREG.md) and the A8 re-shrink of the V5 dev grid.
#   powershell -NoProfile -ExecutionPolicy Bypass -File tools\v7c_dev.ps1
# Resumable: finished runs are skipped. Stops (exit 2/3/4) on battery, on a failed preflight, or when another
# process already holds the GPU; it never touches that process.
$ErrorActionPreference = "Continue"
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$logs = "runs7v\logs"
New-Item -ItemType Directory -Force $logs | Out-Null
$chain = "$logs\v7c_dev_chain.log"
function Say($m) { "$(Get-Date -Format 'HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $chain }
function Guard() {
    if ((Get-CimInstance -Namespace root\wmi -ClassName BatteryStatus).PowerOnline -ne $true) { Say "on battery: stop"; exit 2 }
    $used = [int]((nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits) | Select-Object -First 1)
    if ($used -gt 6000) { Say "GPU already holds $used MiB (another process): stop, nothing touched"; exit 4 }
}
function Run($name, $argList) {
    Guard
    Say "START $name"
    $p = Start-Process -FilePath $py -ArgumentList (@("-u", "-m") + $argList) -NoNewWindow -PassThru -Wait `
        -RedirectStandardOutput "$logs\$name.out" -RedirectStandardError "$logs\$name.err"
    Get-Content "$logs\$name.out" | Out-File -Append -Encoding utf8 "$logs\$name.log"
    Say "END   $name exit=$($p.ExitCode)"
    return $p.ExitCode
}
Guard
$p = Start-Process -FilePath $py -ArgumentList @("-m", "tools.gpu_preflight") -NoNewWindow -PassThru -Wait -RedirectStandardOutput "$logs\v7c_dev_preflight.out" -RedirectStandardError "$logs\v7c_dev_preflight.err"
if ($p.ExitCode -ne 0) { Say "preflight failed: stop"; exit 3 }
Say "preflight ok"
for ($i = 0; $i -lt 3; $i++) {                       # grid -> select -> edge extension (once per arm) -> dependent arms
    if ((Run "v7c_dev_grid" @("tools.v7c", "run", "--setting", "dev", "--seed", "0", "--mode", "grid")) -ne 0) { exit 5 }
    Run "v7c_dev_select" @("tools.v7c", "select") | Out-Null
    Run "v7c_dev_extend" @("tools.v7c", "extend") | Out-Null
}
Run "v7c_dev_select" @("tools.v7c", "select") | Out-Null
Say "V7 DEV GRID DONE"
if ((Run "v7_reshrink" @("tools.v7", "reshrink", "--setting", "dev")) -ne 0) { exit 6 }
Run "v7_select_A8" @("tools.v7", "select") | Out-Null
Run "v7_extend_A8" @("tools.v7", "extend") | Out-Null
Run "v7_certset_dev" @("tools.v7_certset", "--setting", "dev", "--mode", "grid") | Out-Null
Say "DEV CHAIN DONE"
