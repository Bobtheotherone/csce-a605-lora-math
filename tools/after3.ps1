# Wait for tools/chain3.ps1 to finish, then run chain3b (bank, transport mix, ledger) and chain3c (gate, RL, 1.7B).
Set-Location $PSScriptRoot\..
function Log($m) { Add-Content -Path runs3\after.log -Value ("{0} {1}" -f (Get-Date -Format "HH:mm:ss"), $m) -Encoding utf8 }
Log "waiting for chain3"
while (Get-CimInstance Win32_Process -Filter "Name='powershell.exe'" | Where-Object { $_.CommandLine -like '*tools\chain3.ps1*' }) { Start-Sleep -Seconds 20 }
Log "chain3 finished; starting chain3b"
powershell -NoProfile -ExecutionPolicy Bypass -File tools\chain3b.ps1
Log "chain3b finished; starting chain3c"
powershell -NoProfile -ExecutionPolicy Bypass -File tools\chain3c.ps1 -Candidate "runs3\B1-0.6B\spec.json" -Reason "full system = pre-registered D11.1 bank B1 (Qwen3-0.6B, 5x r8, router); formal gate query of the ladder"
Log "chain3c finished"
