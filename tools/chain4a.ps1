# Phase 4, GPU chain A: preflight, then Qwen3-4B adapters on the phase-3 certified SFT data (training classes only).
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
Set-Location $PSScriptRoot\..
function Log($m) { Add-Content -Path runs3\chain4a.log -Value ("{0} {1}" -f (Get-Date -Format "HH:mm:ss"), $m) -Encoding utf8 }
Log "chain4a start"
& $py -m tools.gpu_preflight --seconds 15 2>&1 | Out-File -Append -Encoding utf8 runs3\chain4a.log
if ($LASTEXITCODE -ne 0) { Log "GPU CAPPED - abort"; exit 1 }
& $py -m src.train3 cfg3\S-4B-r32.json 2>&1 | Out-File -Append -Encoding utf8 runs3\chain4a.log
Log "S-4B-r32 trained"
& $py -m src.train3 cfg3\B-4B.json 2>&1 | Out-File -Append -Encoding utf8 runs3\chain4a.log
Log "B-4B trained"
Log "chain4a end"
