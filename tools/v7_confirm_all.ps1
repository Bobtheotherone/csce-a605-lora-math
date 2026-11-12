# Phase 7: stage-2 freeze (V0-V6 and V7 together), then ONE pass over the confirmation pools.
#   powershell -NoProfile -ExecutionPolicy Bypass -File tools\v7_confirm_all.ps1 [-SkipFreeze]
# Order: stage 2 (stops if a gate fails) -> tests -> commit -> V0-V6 confirmation chain -> tables -> V7 seeds 0,1,2
# -> V7 report. Resumable: every step skips finished runs; rerun with -SkipFreeze after an interruption.
# Stops on battery, on a failed preflight, or when another process already holds the GPU (nothing is touched).
param([switch]$SkipFreeze)
$ErrorActionPreference = "Continue"
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$logs = "runs7v\logs"
$chain = "$logs\confirm_all.log"
function Say($m) { "$(Get-Date -Format 'HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $chain }
function Guard() {
    if ((Get-CimInstance -Namespace root\wmi -ClassName BatteryStatus).PowerOnline -ne $true) { Say "on battery: stop"; exit 2 }
    $used = [int]((nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits) | Select-Object -First 1)
    if ($used -gt 6000) { Say "GPU already holds $used MiB (another process): stop, nothing touched"; exit 4 }
}
function Run($name, $argList) {
    Guard
    Say "START $name"
    $p = Start-Process -FilePath $py -ArgumentList $argList -NoNewWindow -PassThru -Wait `
        -RedirectStandardOutput "$logs\$name.out" -RedirectStandardError "$logs\$name.err"
    Get-Content "$logs\$name.out" | Out-File -Append -Encoding utf8 "$logs\$name.log"
    Say "END   $name exit=$($p.ExitCode)"
    return $p.ExitCode
}
if (-not $SkipFreeze) {
    if ((Run "stage2" @("-u", "-m", "tools.v7_stage2")) -ne 0) { Say "STOP: stage 2 not frozen; see $logs\stage2.out"; exit 1 }
    if ((Run "pytest_stage2" @("-m", "pytest", "tests/test_ret7.py", "tests/test_ret7c.py", "-q")) -ne 0) { Say "STOP: tests failed after the freeze"; exit 1 }
    git add research/prereg/PHASE7_VALIDATION_PREREG.md research/prereg/PHASE7_V7_PREREG.md research/prereg/V7_FREEZE2.json research/v7_dev_select.json research/v7_dev_certset_select.json research/v7c_dev_select.json src/ret7.py src/ret7c.py tools/v7.py tools/v7c.py tools/v7_certset.py tools/v7_stage2.py tools/v7c_report.py tools/v7_report.py tools/v7_confirm_all.ps1 tools/v7c_dev.ps1 tests/test_ret7.py tests/test_ret7c.py
    git -c user.name="Claude (lab agent)" -c user.email="noreply@anthropic.com" commit -q -m "Phase 7: STAGE-2 FREEZE of V0-V6 and V7 (knob values, test arm and V2 thresholds by the pre-registered rules; code hashes) before any confirmation datum"
    Say "committed: $(git log --oneline | Select-Object -First 1)"
}
if (-not (Test-Path research\prereg\V7_FREEZE2.json)) { Say "STOP: no freeze file"; exit 1 }
Guard
powershell -NoProfile -ExecutionPolicy Bypass -File tools\v7_chain.ps1 confirm
Say "V0-V6 confirmation chain exit=$LASTEXITCODE"
if ($LASTEXITCODE -ne 0) { Say "STOP: V0-V6 chain did not finish"; exit 7 }
Run "confirm_print" @("-u", "research\v7_print.py", "confirm") | Out-Null
foreach ($s in 0, 1, 2) {
    if ((Run "v7c_confirm_s$s" @("-u", "-m", "tools.v7c", "run", "--setting", "confirm", "--seed", "$s", "--mode", "final")) -ne 0) { Say "STOP: V7 seed $s did not finish"; exit 8 }
}
Run "v7c_confirm_curve" @("-u", "-m", "tools.v7c", "curve", "--setting", "confirm", "--seed", "0") | Out-Null
Run "v7c_confirm_report" @("-u", "-m", "tools.v7c_report", "--setting", "confirm") | Out-Null
Say "CONFIRM ALL DONE"
