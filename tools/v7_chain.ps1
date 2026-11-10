# Phase 7 validation chain (pre-registration: research/prereg/PHASE7_VALIDATION_PREREG.md).
#   powershell -File tools\v7_chain.ps1 dev      -> gauge LPs (CPU, parallel) + head grid + deep grid + select
#   powershell -File tools\v7_chain.ps1 confirm  -> preflight, theta0, cache, gauge (CPU, parallel), head, deep, report
# Every step is resumable: finished runs are skipped. The confirm steps refuse to run before the stage-2 freeze.
param([string]$setting = "dev")
$ErrorActionPreference = "Continue"
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$logs = "runs7v\logs"
New-Item -ItemType Directory -Force $logs | Out-Null
function Step($name, $argList) {
    "$(Get-Date -Format 'HH:mm:ss') START $name" | Out-File -Append -Encoding utf8 "$logs\${setting}_chain.log"
    & $py -u -m tools.v7 @argList *>> "$logs\${setting}_$name.log"
    "$(Get-Date -Format 'HH:mm:ss') END   $name exit=$LASTEXITCODE" | Out-File -Append -Encoding utf8 "$logs\${setting}_chain.log"
    return $LASTEXITCODE
}
if ((Get-CimInstance -Namespace root\wmi -ClassName BatteryStatus).PowerOnline -ne $true) { "on battery: stop" | Out-File -Append "$logs\${setting}_chain.log"; exit 2 }
& $py -m tools.gpu_preflight *>> "$logs\${setting}_preflight.log"
if ($LASTEXITCODE -ne 0) { "preflight failed: stop" | Out-File -Append -Encoding utf8 "$logs\${setting}_chain.log"; exit 3 }
if ($setting -eq "confirm") {
    if ((Step "theta0" @("theta0", "--setting", $setting)) -ne 0) { exit 4 }
    if ((Step "cache" @("cache", "--setting", $setting)) -ne 0) { exit 5 }
}
$g = Start-Process -FilePath $py -ArgumentList @("-u", "-m", "tools.v7", "gauge", "--setting", $setting, "--workers", "8") -NoNewWindow -PassThru `
    -RedirectStandardOutput "$logs\${setting}_gauge.log" -RedirectStandardError "$logs\${setting}_gauge.err"
$mode = if ($setting -eq "dev") { "grid" } else { "final" }
Step "head" @("head", "--setting", $setting, "--mode", $mode) | Out-Null
if ($setting -eq "confirm") {
    "$(Get-Date -Format 'HH:mm:ss') START certset" | Out-File -Append -Encoding utf8 "$logs\${setting}_chain.log"
    & $py -u -m tools.v7_certset --setting confirm --mode final *>> "$logs\${setting}_certset.log"
    "$(Get-Date -Format 'HH:mm:ss') END   certset exit=$LASTEXITCODE" | Out-File -Append -Encoding utf8 "$logs\${setting}_chain.log"
}
Step "deep" @("deep", "--setting", $setting, "--mode", $mode) | Out-Null
Wait-Process -Id $g.Id -ErrorAction SilentlyContinue
"$(Get-Date -Format 'HH:mm:ss') gauge process ended" | Out-File -Append -Encoding utf8 "$logs\${setting}_chain.log"
if ($setting -eq "dev") { Step "select" @("select") | Out-Null } else {
    "$(Get-Date -Format 'HH:mm:ss') START report" | Out-File -Append -Encoding utf8 "$logs\${setting}_chain.log"
    & $py -u -m tools.v7_report --setting confirm *>> "$logs\${setting}_report.log"
    "$(Get-Date -Format 'HH:mm:ss') END   report exit=$LASTEXITCODE" | Out-File -Append -Encoding utf8 "$logs\${setting}_chain.log"
}
"$(Get-Date -Format 'HH:mm:ss') CHAIN DONE" | Out-File -Append -Encoding utf8 "$logs\${setting}_chain.log"
