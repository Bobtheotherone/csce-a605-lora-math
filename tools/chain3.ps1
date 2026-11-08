# Sequential GPU chain for phase-3 bursts (one GPU job at a time on the power-capped GPU).
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
Set-Location $PSScriptRoot\..
function Log($m) { Add-Content -Path runs3\chain.log -Value ("{0} {1}" -f (Get-Date -Format "HH:mm:ss"), $m) }
Log "chain start"
& $py -m tools.burst3 runs3\B1-0.6B\spec.json --direction "adapter bank D11.1" --hypothesis "a routed bank trained on certified training-class laws yields more (i)-(iv) laws than controls" *>> runs3\chain.log
Log "B1 burst done"
& $py -m tools.burst3 specs3\C-base-0.6B.json --direction "control: untrained LLM" --hypothesis "reference yield of the untrained model with the same prompts" *>> runs3\chain.log
Log "C-base burst done"
& $py -m src.train3 cfg3\C-act-0.6B.json *>> runs3\chain.log
Log "C-act trained"
& $py -m tools.burst3 runs3\C-act-0.6B\spec.json --direction "T11.3 matched control (active rank 16)" --hypothesis "single LoRA with the bank's active rank matches the bank" *>> runs3\chain.log
Log "C-act burst done"
& $py -m src.train3 cfg3\C-tot-0.6B.json *>> runs3\chain.log
Log "C-tot trained"
& $py -m tools.burst3 runs3\C-tot-0.6B\spec.json --direction "T11.3 matched control (total rank 40)" --hypothesis "single LoRA with the bank's total rank matches the bank" *>> runs3\chain.log
Log "C-tot burst done"
& $py -m src.train3 cfg3\C-shuf-0.6B.json *>> runs3\chain.log
Log "C-shuf trained"
& $py -m tools.burst3 runs3\C-shuf-0.6B\spec.json --direction "control: shuffled certified labels" --hypothesis "the bank's yield depends on correct certified targets" *>> runs3\chain.log
Log "chain end"
