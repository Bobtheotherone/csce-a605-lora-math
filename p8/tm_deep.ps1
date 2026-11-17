# Prediction P14: the deep laws of one fold (ledger and one-step grammar fail, exact).  Waits for the seed chain, then the
# adapters of P13 (act, facts; three seeds) and the controls on the same laws, same acceptance, same cost ledger.
param([string]$After = "fold 0 seed 2 done", [int]$Fold = 0, [string]$Seeds = "0;1;2", [int]$Workers = 8, [string]$Model = "Qwen3-0.6B")
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$log = "runs8\logs\tm_cycle.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
function Run($name, $argv) {
    $p = Start-Process -FilePath $py -ArgumentList $argv -WorkingDirectory D:\Claude\Project_LoRA\lab -RedirectStandardOutput "runs8\logs\tm_$name.out" -RedirectStandardError "runs8\logs\tm_$name.err" -WindowStyle Hidden -PassThru -Wait
    Say "$name exit $($p.ExitCode)"
}
while (-not (Select-String -Path $log -SimpleMatch $After -Quiet)) { Start-Sleep -Seconds 10 }
Say "deep fold $Fold start"
foreach ($s in $Seeds.Split(";")) {
    foreach ($arm in @("act", "facts")) {
        Run "D_${arm}_f${Fold}_s$s" @("-u","-m","p8.tm9","run","--testset","deep","--model",$Model,"--arm",$arm,"--adapter","artifacts/phase8/tm_${arm}_f${Fold}_s$s","--fold","$Fold","--seed","$s","--workers","$Workers","--name","D_${arm}_f${Fold}_s$s")
    }
}
$base = @("-u","-m","p8.tm9","control","--testset","deep","--fold","$Fold","--workers","$Workers")
foreach ($s in $Seeds.Split(";")) { Run "D_randgen_f${Fold}_s$s" ($base + @("--kind","randgen","--seed","$s","--name","D_randgen_f${Fold}_s$s")) }
Run "D_grammar_f$Fold" ($base + @("--kind","grammar","--name","D_grammar_f$Fold"))
Run "D_vampire_f$Fold" ($base + @("--kind","vampire","--name","D_vampire_f$Fold"))
Run "D_twee_f$Fold" ($base + @("--kind","twee","--name","D_twee_f$Fold"))
Run "D_enum2_f$Fold" ($base + @("--kind","enum","--depth","2","--cap","600","--judge","exact","--name","D_enum2_f$Fold"))
Say "deep fold $Fold done"
