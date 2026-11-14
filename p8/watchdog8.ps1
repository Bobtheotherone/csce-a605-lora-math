# Phase 8 power watchdog (same rule as tools\power_watchdog.ps1): every 15 s, if the laptop is on battery, stop the
# agent's OWN phase-8 jobs (python -m p8.*, their worker processes, and the Vampire batch driver inside WSL) and exit.
# It touches nothing else.  It ends by itself when no phase-8 job has been running for 10 minutes.
#   powershell -NoProfile -ExecutionPolicy Bypass -File p8\watchdog8.ps1
Set-Location D:\Claude\Project_LoRA\lab
New-Item -ItemType Directory -Force runs8\logs | Out-Null
$log = "runs8\logs\watchdog8.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
function Mine() {
    $all = Get-CimInstance Win32_Process -Filter "Name='python.exe'"
    $par = @($all | Where-Object { $_.CommandLine -match "-m p8\." })
    $ids = @($par | ForEach-Object { $_.ProcessId })
    $kids = @($all | Where-Object { $ids -contains $_.ParentProcessId })
    $ids2 = @($kids | ForEach-Object { $_.ProcessId })
    $grand = @($all | Where-Object { $ids2 -contains $_.ParentProcessId })
    return $par + $kids + $grand
}
Say "watchdog start"
$idle = 0
while ($true) {
    $jobs = Mine
    if ($jobs.Count -eq 0) { $idle += 15 } else { $idle = 0 }
    if ($idle -ge 600) { Say "no phase-8 job for 10 minutes: watchdog ends"; break }
    if ((Get-CimInstance -Namespace root\wmi -ClassName BatteryStatus).PowerOnline -ne $true) {
        Say "ON BATTERY: stopping $($jobs.Count) of my own phase-8 processes and the WSL prover driver"
        $jobs | ForEach-Object { Stop-Process -Id $_.ProcessId -Force -Confirm:$false -ErrorAction SilentlyContinue }
        wsl -d Ubuntu -- bash -c "pkill -f '[w]sl_vampire.py'; pkill -f 'vampire_linux/[v]ampire'"
        Start-Sleep -Seconds 3
        Mine | ForEach-Object { Stop-Process -Id $_.ProcessId -Force -Confirm:$false -ErrorAction SilentlyContinue }
        Say "stopped; watchdog ends (everything is resumable; rerun on AC)"
        break
    }
    Start-Sleep -Seconds 15
}
