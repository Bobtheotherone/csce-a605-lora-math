# Phase 6 chain C (clause channel, LLM arms): after the 8B hint run, L0c-8B (base) on the open laws, then train the
# clause LoRA L2c-8B on certified programs of non-open laws (masks + patches), then L2c-8B on the open laws.
$ErrorActionPreference = "Continue"
$lab = Split-Path -Parent $PSScriptRoot
Set-Location $lab
$env:PYTHONPATH = "$lab\compat;$lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
while (-not (Test-Path runs6/stageA/A_L2_8B.json)) { Start-Sleep -Seconds 20 }
& $py -m tools.gpu_preflight | Out-Null
& $py -m tools.clauserun6 --model Qwen3-8B --set open --k 256 --T 1.0 --seed 0 --out runs6/clause/L0c_8B_open.json
Write-Output "L0c done $(Get-Date -Format HH:mm)"
while (-not (Test-Path runs6/sft/clause_rows_patch.json)) { Start-Sleep -Seconds 20 }
& $py -m tools.train6c --model Qwen3-8B --steps 300 --out artifacts/phase6/L2c-8B
Write-Output "L2c trained $(Get-Date -Format HH:mm)"
& $py -m tools.clauserun6 --model Qwen3-8B --adapter artifacts/phase6/L2c-8B --set open --k 256 --T 1.0 --seed 0 --out runs6/clause/L2c_8B_open.json
& $py -m tools.clauserun6 --model Qwen3-8B --adapter artifacts/phase6/L2c-8B --set calib --k 128 --T 1.0 --seed 0 --out runs6/clause/L2c_8B_calib.json
Write-Output "CHAIN6C DONE $(Get-Date -Format HH:mm)"
