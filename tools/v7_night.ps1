# Phase 7 validation, unattended sequence after the dev deep selection cycle:
#   wait for tools\v7_devsel.ps1 deep  ->  final dev selection  ->  stage-2 freeze (tools.v7_stage2; stops here if a
#   gate fails)  ->  commit  ->  confirmation chain  ->  printed tables  ->  exploratory deep run of session R2 (dev).
# Every step is logged in runs7v\logs\night.log. Nothing here chooses a value: stage 2 reads the dev selection files.
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$log = "runs7v\logs\night.log"
function Say($m) { "$(Get-Date -Format 'HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
Say "waiting for the dev deep selection cycle"
while (Get-CimInstance Win32_Process -Filter "Name='powershell.exe'" | Where-Object { $_.CommandLine -match "v7_devsel\.ps1 deep" }) { Start-Sleep -Seconds 30 }
Say "dev deep cycle ended"
& $py -u -m tools.v7 select *> runs7v\logs\dev_select_final.log
& $py -u -m tools.v7_certset --setting dev --mode grid *> runs7v\logs\dev_certset_final.log
& $py -u -m tools.v7_stage2 *> runs7v\logs\stage2.log
$rc = $LASTEXITCODE
Say "stage2 exit=$rc"
if ($rc -ne 0) { Say "STOP: stage 2 not frozen; see runs7v\logs\stage2.log"; exit 1 }
& $py -m pytest tests/test_ret7.py -q *> runs7v\logs\pytest_stage2.log
Say "pytest exit=$LASTEXITCODE"
if ($LASTEXITCODE -ne 0) { Say "STOP: tests failed after the freeze"; exit 1 }
git add research/prereg/PHASE7_VALIDATION_PREREG.md research/prereg/V7_FREEZE2.json research/v7_dev_select.json research/v7_dev_certset_select.json tools/v7_stage2.py tools/v7_night.ps1 src/ret7.py tools/v7.py tools/v7_certset.py tools/v7_chain.ps1 tests/test_ret7.py
git -c user.name="Claude (lab agent)" -c user.email="noreply@anthropic.com" commit -q -m "Phase 7 validation: STAGE-2 FREEZE (knob values and V2 thresholds by the pre-registered rules, code hashes) before any confirmation datum"
Say "committed: $(git log --oneline | Select-Object -First 1)"
powershell -NoProfile -ExecutionPolicy Bypass -File tools\v7_chain.ps1 confirm
Say "confirm chain exit=$LASTEXITCODE"
& $py research\v7_print.py confirm *> runs7v\logs\confirm_print.log
Say "tables printed"
& $py -u research\r2_certset_deep_dev.py *> runs7v\logs\r2_certset_deep_dev.log
Say "exploratory deep dev run exit=$LASTEXITCODE"
Say "NIGHT DONE"
