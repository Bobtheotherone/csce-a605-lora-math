# Third GPU chain: the pre-registered gate query for the full system, then RL and model-size directions.
# usage: powershell -File tools\chain3c.ps1 <candidate spec path> "<gate reason>"
param([string]$Candidate, [string]$Reason)
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
Set-Location $PSScriptRoot\..
function Log($m) { Add-Content -Path runs3\chain_c.log -Value ("{0} {1}" -f (Get-Date -Format "HH:mm:ss"), $m) -Encoding utf8 }
Log "chain c start; gate candidate $Candidate"
& $py -m tools.burst3 specs3\B1-uniform.json --direction "adapter bank D11.1: routing ablation" --hypothesis "the bank with an equal mixture of all adapters (no routing) recovers the single-LoRA yield, so routing to the nearest training class causes the zero yield" 2>&1 | Out-File -Append -Encoding utf8 runs3\chain_c.log
Log "B1-uniform burst done"
& $py -m protected.phase3.gate3 --candidate $Candidate --reason $Reason 2>&1 | Out-File -Append -Encoding utf8 runs3\chain_c.log
Log "gate done"
& $py -m src.rl3 cfg3\RL1-0.6B.json 2>&1 | Out-File -Append -Encoding utf8 runs3\chain_c.log
Log "RL trained"
& $py -m tools.burst3 runs3\RL1-0.6B\spec.json --direction "RL from verifier rewards (training classes)" --hypothesis "group-baseline REINFORCE on certified-law rewards raises held-out (i)-(iv) yield over its SFT start (C-act)" 2>&1 | Out-File -Append -Encoding utf8 runs3\chain_c.log
Log "RL burst done"
& $py -m src.train3 cfg3\S-1.7B-r16.json 2>&1 | Out-File -Append -Encoding utf8 runs3\chain_c.log
Log "1.7B trained"
& $py -m tools.burst3 runs3\S-1.7B-r16\spec.json --direction "model size (Qwen3-1.7B)" --hypothesis "a larger base with the same SFT recipe raises (i)-(iv) yield over the 0.6B single LoRA" --max-clusters 10 2>&1 | Out-File -Append -Encoding utf8 runs3\chain_c.log
Log "chain c end"
