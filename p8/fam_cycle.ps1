# Family test (prediction P11): whole artifact families held out.  For each fold:
#   random edits of training artifacts (1 edit; up to 3 edits)            -> lawgen9 sample --control mutate
#   the yield-weighted unconditional generator trained on the training families -> lawgen9 sample
#   the conditional proposer on the held-out laws, arms act and facts at the same budget, and random edits -> cgen9 run
# One cost ledger per run.  Tables: python -m p8.lawgen9 famtable ; python -m p8.cgen9 table --tag _f0
param([string]$Model = "Qwen3-0.6B", [string]$Folds = "0;1;2", [int]$N = 3000, [int]$Wait = 1)
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$log = "runs8\logs\fam_cycle.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
function Run($name, $argv) {
    $p = Start-Process -FilePath $py -ArgumentList $argv -WorkingDirectory D:\Claude\Project_LoRA\lab -RedirectStandardOutput "runs8\logs\fam_$name.out" -RedirectStandardError "runs8\logs\fam_$name.err" -WindowStyle Hidden -PassThru -Wait
    Say "$name exit $($p.ExitCode)"
}
if ($Wait -eq 1) {
    Say "waiting for the seed-0 cycle of the first split"
    while (-not (Select-String -Path runs8\logs\cgen_cycle.log -Pattern "seed 0 done" -Quiet)) { Start-Sleep -Seconds 10 }
    # the adapter trained without solver-only targets (I2), act arm, on the first split
    Run "train_yieldT_s0" @("-u","-m","p8.lora8b","--model",$Model,"--rows","runs8/cgen/rows_yieldT.json","--dev","runs8/cgen/rows_dev.json","--steps","200","--batch","16","--micro","16","--seed","0","--ckpt","100","--out","artifacts/phase8/cgen_yieldT_s0")
    Run "yieldT_s0_act" @("-u","-m","p8.cgen9","run","--model",$Model,"--arm","act","--adapter","artifacts/phase8/cgen_yieldT_s0","--name","yieldT_s0_act","--k","8","--seed","0")
    Run "yield_s0_none" @("-u","-m","p8.cgen9","run","--model",$Model,"--arm","none","--adapter","artifacts/phase8/cgen_yield_s0","--name","yield_s0_none","--k","8","--seed","0")
}
foreach ($f in $Folds.Split(";")) {
    Say "fold $f start"
    Run "f${f}_mut1" @("-u","-m","p8.lawgen9","sample","--control","mutate","--edits","1","--tag","_f$f","--name","fam${f}_mut1","--n","$N","--seed","$f")
    Run "f${f}_mut3" @("-u","-m","p8.lawgen9","sample","--control","mutate","--edits","3","--tag","_f$f","--name","fam${f}_mut3","--n","$N","--seed","$f")
    $ad = "artifacts/phase8/lawgen_yield_f$f"
    Run "f${f}_train_gen" @("-u","-m","p8.lora8b","--model",$Model,"--rows","runs8/lawgen/rows_yield_f$f.json","--dev","runs8/lawgen/rows_dev.json","--steps","150","--batch","16","--micro","16","--seed","$f","--ckpt","50","--out",$ad)
    Run "f${f}_yield" @("-u","-m","p8.lawgen9","sample","--model",$Model,"--adapter",$ad,"--tag","_f$f","--name","fam${f}_yield","--n","$N","--seed","$f")
    $ad2 = "artifacts/phase8/cgen_yield_f$f"
    Run "f${f}_train_cond" @("-u","-m","p8.lora8b","--model",$Model,"--rows","runs8/cgen/rows_yield_f$f.json","--dev","runs8/cgen/rows_dev_f$f.json","--steps","200","--batch","16","--micro","16","--seed","$f","--ckpt","100","--out",$ad2)
    foreach ($arm in @("act","facts")) {
        Run "f${f}_cond_$arm" @("-u","-m","p8.cgen9","run","--model",$Model,"--arm",$arm,"--adapter",$ad2,"--tag","_f$f","--name","f${f}_$arm","--k","16","--seed","$f")
    }
    Run "f${f}_cond_rand" @("-u","-m","p8.cgen9","run","--arm","rand","--tag","_f$f","--name","f${f}_rand","--k","64","--seed","$f")
    Say "fold $f done"
}
Say "fam cycle done"
