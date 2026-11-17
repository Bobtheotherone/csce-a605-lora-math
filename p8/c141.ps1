# One C14.1 cycle on the clause-repair task: train one adapter per arm on its own rows (same laws, same steps), then the
# exact offline evaluation on the held-out trees.  Arms: act (actual obstruction), facts (same products, no failure
# narrative), unrel (an unrelated valid obstruction), none.
#   powershell -NoProfile -ExecutionPolicy Bypass -File p8\c141.ps1 -Model Qwen3-1.7B -Steps 200 -Tag c1
param([string]$Model = "Qwen3-1.7B", [int]$Steps = 200, [string]$Tag = "c1", [int]$Batch = 16, [int]$Micro = 4, [int]$K = 8, [string]$Arms = "act;facts;unrel;none")
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$log = "runs8\logs\c141_$Tag.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
foreach ($arm in $Arms.Split(";")) {
    $ad = "artifacts/phase8/rep_${Tag}_$arm"
    Say "TRAIN $arm ($Model, $Steps steps)"
    $p = Start-Process -FilePath $py -ArgumentList @("-u","-m","p8.lora8b","--model",$Model,"--rows","runs8/deep/rows_$arm.json","--dev","runs8/deep/rows_${arm}_test.json","--steps","$Steps","--batch","$Batch","--micro","$Micro","--ckpt","100","--out",$ad) -WorkingDirectory D:\Claude\Project_LoRA\lab -RedirectStandardOutput "runs8\logs\c141_${Tag}_train_$arm.out" -RedirectStandardError "runs8\logs\c141_${Tag}_train_$arm.err" -WindowStyle Hidden -PassThru -Wait
    Say "TRAIN $arm exit $($p.ExitCode)"
    $q = Start-Process -FilePath $py -ArgumentList @("-u","-m","p8.deep8","eval","--arm",$arm,"--name","${Tag}_$arm","--model",$Model,"--adapter",$ad,"--k","$K") -WorkingDirectory D:\Claude\Project_LoRA\lab -RedirectStandardOutput "runs8\logs\c141_${Tag}_eval_$arm.out" -RedirectStandardError "runs8\logs\c141_${Tag}_eval_$arm.err" -WindowStyle Hidden -PassThru -Wait
    Say "EVAL $arm exit $($q.ExitCode)"
}
Say "cycle $Tag done"
