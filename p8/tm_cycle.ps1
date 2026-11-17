# Rewrite-system proposer (prediction P13): for one fold and one seed, train the adapter with the obstruction (act) and the
# adapter with the law only (facts) on the same rows, steps and seed; then the arms act, facts, unrel (act adapter, another
# law's obstruction) and, with -Frozen, the base model with three worked examples.  Table: python -m p8.tm9 table
param([string]$Model = "Qwen3-0.6B", [int]$Fold = 0, [int]$Seed = 0, [int]$Steps = 250, [int]$Limit = 300, [int]$Workers = 8, [switch]$Frozen, [string]$Tag = "")
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$log = "runs8\logs\tm_cycle.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
function Run($name, $argv) {
    $p = Start-Process -FilePath $py -ArgumentList $argv -WorkingDirectory D:\Claude\Project_LoRA\lab -RedirectStandardOutput "runs8\logs\tm_$name.out" -RedirectStandardError "runs8\logs\tm_$name.err" -WindowStyle Hidden -PassThru -Wait
    Say "$name exit $($p.ExitCode)"
}
Say "fold $Fold seed $Seed start (steps $Steps, limit $Limit)"
foreach ($arm in @("act", "facts")) {
    $ad = "artifacts/phase8/tm${Tag}_${arm}_f${Fold}_s$Seed"
    Run "train${Tag}_${arm}_f${Fold}_s$Seed" @("-u","-m","p8.lora8b","--model",$Model,"--rows","runs8/tm/rows${Tag}_${arm}_f$Fold.json","--dev","runs8/tm/rows${Tag}_${arm}_dev_f$Fold.json","--steps","$Steps","--batch","16","--micro","16","--seed","$Seed","--ckpt","125","--out",$ad)
    Run "${arm}${Tag}_f${Fold}_s$Seed" @("-u","-m","p8.tm9","run","--model",$Model,"--arm",$arm,"--adapter",$ad,"--fold","$Fold","--limit","$Limit","--seed","$Seed","--workers","$Workers","--name","${arm}${Tag}_f${Fold}_s$Seed")
}
$ad = "artifacts/phase8/tm${Tag}_act_f${Fold}_s$Seed"
Run "unrel${Tag}_f${Fold}_s$Seed" @("-u","-m","p8.tm9","run","--model",$Model,"--arm","unrel","--adapter",$ad,"--fold","$Fold","--limit","$Limit","--seed","$Seed","--workers","$Workers","--name","unrel${Tag}_f${Fold}_s$Seed")
if ($Frozen) {
    Run "frozen_f${Fold}_s$Seed" @("-u","-m","p8.tm9","run","--model",$Model,"--arm","frozen","--fold","$Fold","--limit","$Limit","--seed","$Seed","--workers","$Workers","--name","frozen_f${Fold}_s$Seed")
}
Say "fold $Fold seed $Seed done"
