# Phase 5 chain C: exploration rounds (PHASE5_PLAN 4b; descriptive only).  Each round: a fresh sample of generator
# laws one extension step beyond the previous pool's HARD+MODEL laws (new salt), screened; then every arm on the
# round's HARD laws at k = 64.  All certified structures are sealed into the O-ledger by the acceptor.
param([int]$Rounds = 5, [int]$Sample = 400, [string]$Arms = "L2,S1,L0,L1", [string]$Start = "runs5/pools/dev_o7.json")
$ErrorActionPreference = "Stop"
$lab = Split-Path -Parent $PSScriptRoot
Set-Location $lab
$env:PYTHONPATH = "$lab\compat;$lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$prev = $Start
for ($r = 1; $r -le $Rounds; $r++) {
    $pool = "runs5/pools/explore_r$r.json"
    if (-not (Test-Path $pool)) {
        & $py -m tools.screen5 --steps 1 --from_pool $prev --from_status "HARD,MODEL" --sample $Sample --salt "explore-$r|" --split_salt "explore-$r|" --out $pool
    }
    foreach ($arm in $Arms.Split(",")) {
        $out = "runs5/explore/$($arm)_r$r.json"
        if (Test-Path $out) { continue }
        & $py -m tools.gpu_preflight | Out-Null
        if ($LASTEXITCODE -ne 0) { Write-Output "PREFLIGHT FAILED $(Get-Date -Format HH:mm) (GPU capped); CPU arms only"; if ($arm -like "L*") { continue } }
        # 05:03: exploration uses tools.burst5x (fresh process per law + 240 s timeout; same acceptance code path)
        & $py -m tools.burst5x --spec "specs5/$arm.json" --pool $pool --split explore --status HARD --k 64 --out $out
        Write-Output "round $r arm $arm done $(Get-Date -Format HH:mm)"
    }
    $prev = $pool
}
Write-Output "EXPLORATION DONE $(Get-Date -Format HH:mm)"
