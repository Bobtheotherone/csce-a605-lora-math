# Phase 6 Stage A: the phase-5 hint channel aimed at the 42 open-law classes (k = 256 per arm).
$ErrorActionPreference = "Continue"
$lab = Split-Path -Parent $PSScriptRoot
Set-Location $lab
$env:PYTHONPATH = "$lab\compat;$lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
foreach ($arm in @("A_L2", "A_S1", "A_L0", "A_S0", "A_L0_8B")) {
    $out = "runs6/stageA/$arm.json"
    if (Test-Path $out) { continue }
    & $py -m tools.burst5x --spec "specs6/$arm.json" --pool runs6/pools/olaws42.json --split target --status TARGET --k 256 --timeout 300 --out $out
    Write-Output "stage A arm $arm done $(Get-Date -Format HH:mm)"
}
Write-Output "STAGE A DONE $(Get-Date -Format HH:mm)"
