# Prediction P15: the lean proposer (law-only target, short training, two proposals, exact acceptance) on all held-out
# laws of one fold, three seeds, obstruction arm and law-only arm; controls with -Controls.
param([string]$Model = "Qwen3-0.6B", [int]$Fold = 0, [string]$Seeds = "0;1;2", [int]$Steps = 120, [int]$K = 2, [int]$Workers = 8, [switch]$Controls, [switch]$SkipGrammar, [string]$After = "", [switch]$Quiet)
# -Quiet: the clean measurement of P15: everything sequential in this one driver (adapters, runs, then controls), names Q_*.
# NOTE: never pass an argument that contains a space through Start-Process -ArgumentList (it is split): -After takes one word.
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$log = "runs8\logs\tm_cycle.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
function Run($name, $argv) {
    $p = Start-Process -FilePath $py -ArgumentList $argv -WorkingDirectory D:\Claude\Project_LoRA\lab -RedirectStandardOutput "runs8\logs\tm_$name.out" -RedirectStandardError "runs8\logs\tm_$name.err" -WindowStyle Hidden -PassThru -Wait
    Say "$name exit $($p.ExitCode)"
}
if ($After) { while (-not (Select-String -Path $log -SimpleMatch $After -Quiet)) { Start-Sleep -Seconds 10 } }
$test = @("--fold","$Fold","--cap-test","100000","--judge","exact","--workers","$Workers")
if ($Quiet) {
    Say "quiet P15 fold $Fold start (steps $Steps, k $K)"
    foreach ($s in $Seeds.Split(";")) {
        foreach ($arm in @("act", "facts")) {
            $ad = "artifacts/phase8/tmQ_${arm}_f${Fold}_s$s"
            Run "trainQ_${arm}_f${Fold}_s$s" @("-u","-m","p8.lora8b","--model",$Model,"--rows","runs8/tm/rowsL_${arm}_f$Fold.json","--dev","runs8/tm/rowsL_${arm}_dev_f$Fold.json","--steps","$Steps","--batch","16","--micro","16","--seed","$s","--ckpt","60","--out",$ad)
            Run "Q_${arm}_f${Fold}_s$s" (@("-u","-m","p8.tm9","run","--model",$Model,"--arm",$arm,"--adapter",$ad,"--k","$K","--max-new","48","--gen-batch","24","--seed","$s","--name","Q_${arm}_f${Fold}_s$s") + $test)
        }
    }
    $base = @("-u","-m","p8.tm9","control") + $test
    Run "Q_grammar_f$Fold" ($base + @("--kind","grammar","--name","Q_grammar_f$Fold"))
    foreach ($s in $Seeds.Split(";")) { Run "Q_randgen2_f${Fold}_s$s" ($base + @("--kind","randgen","--k","2","--seed","$s","--name","Q_randgen2_f${Fold}_s$s")) }
    Run "Q_randgen8_f${Fold}_s0" ($base + @("--kind","randgen","--k","8","--seed","0","--name","Q_randgen8_f${Fold}_s0"))
    Say "quiet P15 fold $Fold done"
    exit
}
if ($Controls) {
    $base = @("-u","-m","p8.tm9","control") + $test
    if ($SkipGrammar) { while (-not (Test-Path "runs8\tm\L_grammar_f$Fold\summary.json")) { Start-Sleep -Seconds 10 } }
    else { Run "L_grammar_f$Fold" ($base + @("--kind","grammar","--name","L_grammar_f$Fold")) }
    foreach ($s in $Seeds.Split(";")) { Run "L_randgen2_f${Fold}_s$s" ($base + @("--kind","randgen","--k","2","--seed","$s","--name","L_randgen2_f${Fold}_s$s")) }
    Run "L_randgen8_f${Fold}_s0" ($base + @("--kind","randgen","--k","8","--seed","0","--name","L_randgen8_f${Fold}_s0"))
    Say "lean controls fold $Fold done"
} else {
    Say "lean fold $Fold start (steps $Steps, k $K)"
    foreach ($s in $Seeds.Split(";")) {
        foreach ($arm in @("act", "facts")) {
            $ad = "artifacts/phase8/tmL_${arm}_f${Fold}_s$s"
            Run "trainL_${arm}_f${Fold}_s$s" @("-u","-m","p8.lora8b","--model",$Model,"--rows","runs8/tm/rowsL_${arm}_f$Fold.json","--dev","runs8/tm/rowsL_${arm}_dev_f$Fold.json","--steps","$Steps","--batch","16","--micro","16","--seed","$s","--ckpt","60","--out",$ad)
            Run "L_${arm}_f${Fold}_s$s" (@("-u","-m","p8.tm9","run","--model",$Model,"--arm",$arm,"--adapter",$ad,"--k","$K","--max-new","48","--gen-batch","24","--seed","$s","--name","L_${arm}_f${Fold}_s$s") + $test)
        }
    }
    Run "L_frozen_f${Fold}_s0" (@("-u","-m","p8.tm9","run","--model",$Model,"--arm","frozen","--k","$K","--max-new","48","--seed","0","--limit","150","--name","L_frozen_f${Fold}_s0") + $test)
    Say "lean fold $Fold done"
}
