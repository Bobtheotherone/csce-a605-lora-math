# Phase 4, GPU chain C: preflight, then free-split LOOP bursts of S-4B-r32 decoding/prompt variants (k = 64, --shadow).
param([string[]]$Specs = @("specs4\S-4B-r32-L-p4ol.json", "specs4\S-4B-r32-L-p4l.json", "specs4\S-4B-r32-L-o2.json"),
      [string]$Direction = "lora-single-variants",
      [string]$Hypothesis = "generic lemma prompt (p4v1) / distinct oversampling raise the number of useful reserved LOOP laws")
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
Set-Location $PSScriptRoot\..
$Specs = @($Specs | ForEach-Object { $_ -split "," } | Where-Object { $_ })
function Log($m) { Add-Content -Path runs4\chain4c.log -Value ("{0} {1}" -f (Get-Date -Format "HH:mm:ss"), $m) -Encoding utf8 }
Log "chain4c start (waits for chain4b end)"
# (no wait: chain4b was stopped by the agent at 15:07)
& $py -m tools.gpu_preflight --seconds 10 2>&1 | Out-File -Append -Encoding utf8 runs4\chain4c.log
if ($LASTEXITCODE -ne 0) { Log "GPU CAPPED - abort"; exit 1 }
foreach ($s in $Specs) {
  Log ("burst " + $s)
  & $py -u -m tools.burst4 $s --direction $Direction --hypothesis $Hypothesis --clusters "LOOP=0,QND=1,AFF=1" --shadow 2>&1 | Out-File -Append -Encoding utf8 runs4\chain4c.log
  Log ("done " + $s + " exit=" + $LASTEXITCODE)
}
Log "chain4c end"
