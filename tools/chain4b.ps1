# Phase 4, GPU chain B: preflight, then free-split bursts (W-search, T-search, k = 64, --shadow) of the 4B systems.
# Starts once runs3/S-4B-r32/adapter exists (may overlap the B-4B training of chain4a: specs cap 64 sequences per call).
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
Set-Location $PSScriptRoot\..
function Log($m) { Add-Content -Path runs4\chain4b.log -Value ("{0} {1}" -f (Get-Date -Format "HH:mm:ss"), $m) -Encoding utf8 }
New-Item -ItemType Directory -Force runs4 | Out-Null
Log "chain4b start"
while (-not (Test-Path runs3\S-4B-r32\spec.json)) { Start-Sleep -Seconds 30 }
Log "S-4B-r32 adapter present"
& $py -m tools.gpu_preflight --seconds 10 2>&1 | Out-File -Append -Encoding utf8 runs4\chain4b.log
Log ("preflight exit=" + $LASTEXITCODE + " (training may share the GPU; a cap shows as P5 / <60 % of 175 W)")
function Burst($spec, $dir, $hyp, $clusters, $shadow) {
  Log ("burst " + $spec)
  if ($shadow) {
    & $py -u -m tools.burst4 $spec --direction $dir --hypothesis $hyp --clusters $clusters --shadow 2>&1 | Out-File -Append -Encoding utf8 runs4\chain4b.log
  } else {
    & $py -u -m tools.burst4 $spec --direction $dir --hypothesis $hyp --clusters $clusters 2>&1 | Out-File -Append -Encoding utf8 runs4\chain4b.log
  }
  Log ("done " + $spec + " exit=" + $LASTEXITCODE)
}
Burst "specs4\C-base-4B-L.json" "focus" "untrained Qwen3-4B on LOOP tasks only (fp16acc): base rate of useful reserved LOOP laws" "LOOP=0,QND=1,AFF=1" $true
Burst "specs4\S-4B-r32-L.json" "lora-single" "4B single LoRA (training classes) on LOOP tasks: more useful reserved laws than the untrained 4B" "LOOP=0,QND=1,AFF=1" $true
while (-not (Test-Path runs3\B-4B\spec.json)) { Start-Sleep -Seconds 30 }
Log "B-4B bank present"
Burst "specs4\B-4B-uni-L.json" "lora-bank-uniform" "4B uniform adapter mixture on LOOP tasks: phase-3's best family scaled to 4B" "LOOP=0,QND=1,AFF=1" $true
Burst "specs4\C-base-4B.json" "incumbent" "the ladder incumbent on the whole free split: reference for a gate rehearsal" "LOOP=0,QND=0,AFF=0" $false
Log "chain4b end"
