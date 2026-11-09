# Phase 5 chain D: K1 calibration ladder (all arms, 32 Trace-Tree laws, k = 64), then the exploration rounds.
param([int]$Rounds = 5)
$ErrorActionPreference = "Continue"
$lab = Split-Path -Parent $PSScriptRoot
Set-Location $lab
$env:PYTHONPATH = "$lab\compat;$lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
& $py -m tools.freeze5 --verify
if ($LASTEXITCODE -ne 0) { Write-Output "MANIFEST5 VERIFY FAILED"; exit 1 }
& $py -m tools.gpu_preflight | Out-Null
& $py -m tools.ladder5 --arms "specs5/S0.json,specs5/S1.json,specs5/L0.json,specs5/L1.json,specs5/L2.json"
Write-Output "LADDER DONE $(Get-Date -Format HH:mm)"
powershell -NoProfile -ExecutionPolicy Bypass -File tools\chain5c.ps1 -Rounds $Rounds
