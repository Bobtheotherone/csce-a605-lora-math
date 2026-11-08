# Second sequential GPU chain: bank B1 (rerun after the adapter-name fix), transport mix, paraconsistent ledger.
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
Set-Location $PSScriptRoot\..
function Log($m) { Add-Content -Path runs3\chain_b.log -Value ("{0} {1}" -f (Get-Date -Format "HH:mm:ss"), $m) -Encoding utf8 }
Log "chain b start"
& $py -m tools.burst3 runs3\B1-0.6B\spec.json --direction "adapter bank D11.1" --hypothesis "a routed bank trained on certified training-class laws yields more (i)-(iv) laws than controls" 2>&1 | Out-File -Append -Encoding utf8 runs3\chain_b.log
Log "B1 burst done"
& $py -m tools.burst3 specs3\B1-dual.json --direction "transport T7.4 (opposite operation)" --hypothesis "spending half the slots on duals of the bank's own proposals raises (i)-(iv) yield per slot" 2>&1 | Out-File -Append -Encoding utf8 runs3\chain_b.log
Log "B1-dual burst done"
& $py -m src.ledger3 runs3\B1-0.6B\spec.json runs3\C-stat\search-full 2>&1 | Out-File -Append -Encoding utf8 runs3\chain_b.log
Log "ledger done"
Log "chain b end"
