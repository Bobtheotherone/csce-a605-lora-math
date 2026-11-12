# Power watchdog (charter power rule; added 2026-11-12 after a training run kept going on battery).
# Every 15 s: if the laptop is on battery, stop the agent's OWN lab jobs (queue script, training, sampling, checks)
# and exit. It touches nothing else. It ends by itself when no lab job has been running for 10 minutes.
#   powershell -NoProfile -ExecutionPolicy Bypass -File tools\power_watchdog.ps1
Set-Location D:\Claude\Project_LoRA\lab
New-Item -ItemType Directory -Force runs7h\logs | Out-Null
$log = "runs7h\logs\power_watchdog.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
function Mine() {
    $py = Get-CimInstance Win32_Process -Filter "Name='python.exe'" | Where-Object { $_.CommandLine -match "tools\.(train6c|hunt7|ladder7)" }
    $ps = Get-CimInstance Win32_Process -Filter "Name='powershell.exe'" | Where-Object { $_.CommandLine -match "hunt_queue\.ps1" }
    return @($ps) + @($py)
}
Say "watchdog start"
$idle = 0
while ($true) {
    $jobs = Mine
    if ($jobs.Count -eq 0) { $idle += 15 } else { $idle = 0 }
    if ($idle -ge 600) { Say "no lab job for 10 minutes: watchdog ends"; break }
    if ((Get-CimInstance -Namespace root\wmi -ClassName BatteryStatus).PowerOnline -ne $true) {
        Say "ON BATTERY: stopping $($jobs.Count) of my own lab processes"
        $jobs | ForEach-Object { Stop-Process -Id $_.ProcessId -Force -Confirm:$false -ErrorAction SilentlyContinue }
        Start-Sleep -Seconds 3
        Mine | ForEach-Object { Stop-Process -Id $_.ProcessId -Force -Confirm:$false -ErrorAction SilentlyContinue }
        Say "stopped; watchdog ends (everything is resumable; rerun on AC)"
        break
    }
    Start-Sleep -Seconds 15
}
