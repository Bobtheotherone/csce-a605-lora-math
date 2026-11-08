# Phase 4, GPU chain B: preflight, then free-split bursts (W-search, T-search, k = 64, --shadow) of the 4B systems.
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
Set-Location $PSScriptRoot\..
function Log($m) { Add-Content -Path runs4\chain4b.log -Value ("{0} {1}" -f (Get-Date -Format "HH:mm:ss"), $m) -Encoding utf8 }
New-Item -ItemType Directory -Force runs4 | Out-Null
Log "chain4b start"
& $py -m tools.gpu_preflight --seconds 15 2>&1 | Out-File -Append -Encoding utf8 runs4\chain4b.log
if ($LASTEXITCODE -ne 0) { Log "GPU CAPPED - abort"; exit 1 }
$runs = @(
  @("specs4\C-base-4B-L.json", "focus", "untrained Qwen3-4B on LOOP tasks only (fp16acc): base rate of useful reserved LOOP laws"),
  @("specs4\S-4B-r32-L.json", "lora-single", "4B single LoRA (training classes) on LOOP tasks: more useful reserved laws than the untrained 4B"),
  @("specs4\B-4B-uni-L.json", "lora-bank-uniform", "4B uniform adapter mixture on LOOP tasks: phase-3's best family scaled to 4B")
)
foreach ($r in $runs) {
  Log ("burst " + $r[0])
  & $py -m tools.burst4 $r[0] --direction $r[1] --hypothesis $r[2] --clusters "LOOP=0,QND=1,AFF=1" --shadow 2>&1 | Out-File -Append -Encoding utf8 runs4\chain4b.log
  Log ("done " + $r[0] + " exit=" + $LASTEXITCODE)
}
Log "chain4b end"
