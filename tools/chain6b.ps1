# Phase 6 chain B: wait for Stage A (A_L0_8B) to finish, train the Qwen3-8B hint LoRA, then run it on the 42 classes.
$ErrorActionPreference = "Continue"
$lab = Split-Path -Parent $PSScriptRoot
Set-Location $lab
$env:PYTHONPATH = "$lab\compat;$lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
while (-not (Test-Path runs6/stageA/A_L0_8B.json)) { Start-Sleep -Seconds 30 }
& $py -m tools.gpu_preflight | Out-Null
& $py -m tools.train6h --steps 300 --out artifacts/phase6/L2h-8B
$s = Get-Content specs6\A_L0_8B.json -Raw | ConvertFrom-Json
$s.id = "A_L2_8B"; $s.adapter = "artifacts/phase6/L2h-8B"
$s | ConvertTo-Json -Depth 5 | Out-File -Encoding ascii specs6\A_L2_8B.json
& $py -m tools.burst5x --spec specs6/A_L2_8B.json --pool runs6/pools/olaws42.json --split target --status TARGET --k 256 --timeout 300 --out runs6/stageA/A_L2_8B.json
Write-Output "CHAIN6B DONE $(Get-Date -Format HH:mm)"
