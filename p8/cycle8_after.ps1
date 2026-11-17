# Waits until the line "END <After>" is in runs8\logs\cycle8.log, then starts the next cycle (same arguments as cycle8.ps1).
param([string]$After, [string]$Runs, [string]$Common = "--rounds 6 --k 32 --collapse-cps 300 --collapse-secs 8 --workers 10")
Set-Location D:\Claude\Project_LoRA\lab
while (-not (Select-String -Path runs8\logs\cycle8.log -Pattern "END $After " -Quiet)) { Start-Sleep -Seconds 5 }
& powershell.exe -NoProfile -ExecutionPolicy Bypass -File p8\cycle8.ps1 -Runs $Runs -Common $Common
