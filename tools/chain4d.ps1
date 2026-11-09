# Phase 4, GPU chain D: preflight, then ONE gated select query (protected.phase4.gate4; prints only PASS/FAIL + budget).
param([string]$Candidate, [string]$Reason)
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
Set-Location $PSScriptRoot\..
function Log($m) { Add-Content -Path runs4\chain4d.log -Value ("{0} {1}" -f (Get-Date -Format "HH:mm:ss"), $m) -Encoding utf8 }
Log ("chain4d start: gate4 " + $Candidate)
& $py -m tools.gpu_preflight --seconds 10 2>&1 | Out-File -Append -Encoding utf8 runs4\chain4d.log
if ($LASTEXITCODE -ne 0) { Log "GPU CAPPED - abort"; exit 1 }
& $py -u -m protected.phase4.gate4 --candidate $Candidate --reason $Reason 2>&1 | Out-File -Append -Encoding utf8 runs4\chain4d.log
Log ("gate4 exit=" + $LASTEXITCODE)
Log "chain4d end"
