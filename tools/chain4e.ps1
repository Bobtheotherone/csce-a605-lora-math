# Phase 4, GPU chain E: preflight, then a fresh-pair confirmation (pair 1) or replication (pair 2) with all controls,
# then the pre-registered decisions (protected.phase4.decide4).
param([int]$Set, [string]$Candidate, [string]$Purpose, [switch]$Replicate)
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
Set-Location $PSScriptRoot\..
function Log($m) { Add-Content -Path runs4\chain4e.log -Value ("{0} {1}" -f (Get-Date -Format "HH:mm:ss"), $m) -Encoding utf8 }
Log ("chain4e start: confirm4 set " + $Set + " " + $Candidate + " replicate=" + $Replicate)
& $py -m tools.gpu_preflight --seconds 10 2>&1 | Out-File -Append -Encoding utf8 runs4\chain4e.log
if ($LASTEXITCODE -ne 0) { Log "GPU CAPPED - abort"; exit 1 }
$args4 = @("-u", "-m", "protected.phase4.confirm4", "--set", "$Set", "--candidate", $Candidate,
           "--control", "specs4\C-base-4B.json", "--control", "specs4\C-stat4.json",
           "--control", "specs4\C-rand4.json", "--control", "specs4\C-brute4.json", "--purpose", $Purpose)
if ($Replicate) { $args4 += "--replicate" }
& $py @args4 2>&1 | Out-File -Append -Encoding utf8 runs4\chain4e.log
Log ("confirm4 exit=" + $LASTEXITCODE)
& $py -m protected.phase4.decide4 2>&1 | Out-File -Append -Encoding utf8 runs4\chain4e.log
Log "chain4e end"
