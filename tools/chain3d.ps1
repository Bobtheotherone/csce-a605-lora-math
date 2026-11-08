# Fourth GPU chain (after chain c): RL rerun (OOM fix) + burst, then the second formal gate query with the refined
# full system (uniform-mixture bank), then the finalisation pass.
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
Set-Location $PSScriptRoot\..
function Log($m) { Add-Content -Path runs3\chain_d.log -Value ("{0} {1}" -f (Get-Date -Format "HH:mm:ss"), $m) -Encoding utf8 }
Log "waiting for chain3c"
while (Get-CimInstance Win32_Process -Filter "Name='powershell.exe'" | Where-Object { $_.CommandLine -like '*tools\chain3c.ps1*' }) { Start-Sleep -Seconds 20 }
Log "chain d start"
& $py -m src.rl3 cfg3\RL1-0.6B.json 2>&1 | Out-File -Append -Encoding utf8 runs3\chain_d.log
Log "RL trained"
if (Test-Path runs3\RL1-0.6B\spec.json) {
  & $py -m tools.burst3 runs3\RL1-0.6B\spec.json --direction "RL from verifier rewards (training classes)" --hypothesis "group-baseline REINFORCE on certified-law rewards raises held-out (i)-(iv) yield over its SFT start (C-act)" 2>&1 | Out-File -Append -Encoding utf8 runs3\chain_d.log
  Log "RL burst done"
}
& $py -m protected.phase3.gate3 --candidate specs3\B1-uniform.json --reason "refined full system: the same D11.1 bank with an equal mixture of all adapters (routing ablation, best LLM system on the search split); second formal gate query" 2>&1 | Out-File -Append -Encoding utf8 runs3\chain_d.log
Log "gate 2 done"
powershell -NoProfile -ExecutionPolicy Bypass -File tools\finalize3.ps1
Log "chain d end"
