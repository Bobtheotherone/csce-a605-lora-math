# Phase 5 chain A: harvest certified (law, hint) artifacts on the TRAIN split (S1 then S0, all proposals evaluated),
# build the SFT file, train L2 (Qwen3-4B LoRA r32, pure PyTorch) and L1 (tiny from scratch).
param([int]$K = 64, [int]$Limit = 0, [int]$Steps2 = 300, [int]$Steps1 = 1500)
$ErrorActionPreference = "Stop"
$lab = Split-Path -Parent $PSScriptRoot
Set-Location $lab
$env:PYTHONPATH = "$lab\compat;$lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$lim = @(); if ($Limit -gt 0) { $lim = @("--limit", "$Limit") }
& $py -m tools.burst5 --spec specs5/S1.json --pool runs5/pools/dev_o7.json --split train --status HARD --k $K --all @lim --out runs5/harvest/S1_train_o7.json
& $py -m tools.burst5 --spec specs5/S0.json --pool runs5/pools/dev_o7.json --split train --status HARD --k ([int]($K / 2)) --all @lim --out runs5/harvest/S0_train_o7.json
& $py -m tools.burst5 --spec specs5/S1.json --pool runs5/pools/dev_o6.json --split train --status HARD --k $K --all --out runs5/harvest/S1_train_o6.json
& $py -m tools.burst5 --spec specs5/S0.json --pool runs5/pools/dev_o6.json --split train --status HARD --k $K --all --out runs5/harvest/S0_train_o6.json
& $py -m tools.sft5 --bursts "runs5/harvest/S1_train_o7.json,runs5/harvest/S0_train_o7.json,runs5/harvest/S1_train_o6.json,runs5/harvest/S0_train_o6.json" --pools "runs5/pools/dev_o6.json,runs5/pools/dev_o7.json"
Write-Output "HARVEST DONE $(Get-Date -Format HH:mm)"
