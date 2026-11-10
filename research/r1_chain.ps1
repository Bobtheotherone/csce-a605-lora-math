# R1: exploratory gauge measurement (free search split, no training). Run from lab/.
# 15:39 on 2026-11-09: tools.gpu_preflight exited 1 (33 W, P5), so the measurement runs on CPU, time-bounded.
$ErrorActionPreference = "Continue"
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$env:CUDA_VISIBLE_DEVICES = ""
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$online = (Get-CimInstance -Namespace root\wmi -ClassName BatteryStatus).PowerOnline
"PowerOnline=$online  $(Get-Date -Format 'HH:mm:ss')"
if (-not $online) { "ON BATTERY: not running"; exit 2 }
& $py -u research\r1_gauge_real.py
"gauge exit=$LASTEXITCODE  $(Get-Date -Format 'HH:mm:ss')"
