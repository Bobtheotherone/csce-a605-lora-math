# Phase 5 chain B: arm specs (archive shots), then train L2 (Qwen3-4B LoRA r32) and L1 (tiny from scratch).
param([int]$Steps2 = 300, [int]$Steps1 = 800)
$ErrorActionPreference = "Stop"
$lab = Split-Path -Parent $PSScriptRoot
Set-Location $lab
$env:PYTHONPATH = "$lab\compat;$lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
& $py -m tools.gpu_preflight
if ($LASTEXITCODE -ne 0) { Write-Output "PREFLIGHT FAILED"; exit 1 }
& $py -m tools.mkspecs5
& $py -m tools.train5 --which L2 --steps $Steps2
& $py -m tools.train5 --which L1 --steps $Steps1
Write-Output "TRAINING DONE $(Get-Date -Format HH:mm)"
