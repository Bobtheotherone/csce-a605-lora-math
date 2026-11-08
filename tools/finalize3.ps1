# Final phase-3 pass (after all GPU chains): analyses, LLM surprise, artifacts, report, numbers check, paper build.
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
Set-Location $PSScriptRoot\..
function Log($m) { Add-Content -Path runs3\finalize.log -Value ("{0} {1}" -f (Get-Date -Format "HH:mm:ss"), $m) -Encoding utf8 }
Log "finalize start"
& $py -m tools.final3 2>&1 | Out-File -Append -Encoding utf8 runs3\finalize.log
Log "final3 done"
& $py -m tools.surprise3 --n 200000 --llm 2>&1 | Out-File -Append -Encoding utf8 runs3\finalize.log
Log "surprise done"
& $py -B paper_tools\make_p12_artifacts.py --png-preview ..\paper_v2\latex\gen\_preview 2>&1 | Out-File -Append -Encoding utf8 runs3\finalize.log
& $py paper_tools\make_p3_artifacts.py 2>&1 | Out-File -Append -Encoding utf8 runs3\finalize.log
Log "artifacts done"
& $py -m tools.report3 2>&1 | Out-File -Append -Encoding utf8 runs3\finalize.log
& $py paper_tools\verify_numbers.py 2>&1 | Out-File -Append -Encoding utf8 runs3\finalize.log
Log "report + verify done"
Push-Location ..\paper_v2\latex
& C:\Users\dimen\mdtools\tectonic\tectonic.exe -X compile -C --keep-logs main.tex 2>&1 | Out-File -Append -Encoding utf8 ..\..\lab\runs3\finalize.log
Copy-Item main.pdf ..\mathematical_discovery_v2.pdf -Force
Pop-Location
Log "paper built"
