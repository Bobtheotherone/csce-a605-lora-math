# Law generators (plain and yield-weighted) and the random-edit control: train, sample, judge, ledger.
#   powershell -NoProfile -ExecutionPolicy Bypass -File p8\lawgen_cycle.ps1 -Seed 0
param([string]$Model = "Qwen3-0.6B", [int]$Steps = 150, [int]$Seed = 0, [int]$N = 4000, [string]$Kinds = "yield;uni")
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$log = "runs8\logs\lawgen_cycle.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
function Run($name, $argv) {
    $p = Start-Process -FilePath $py -ArgumentList $argv -WorkingDirectory D:\Claude\Project_LoRA\lab -RedirectStandardOutput "runs8\logs\lawgen_$name.out" -RedirectStandardError "runs8\logs\lawgen_$name.err" -WindowStyle Hidden -PassThru -Wait
    Say "$name exit $($p.ExitCode)"
}
Say "CONTROL mutate_s$Seed"
Run "sample_mutate_s$Seed" @("-u","-m","p8.lawgen9","sample","--control","mutate","--name","mutate_s$Seed","--n","$N","--seed","$Seed")
foreach ($kind in $Kinds.Split(";")) {
    $name = "${kind}_s$Seed"
    $ad = "artifacts/phase8/lawgen_$name"
    Say "TRAIN $name"
    Run "train_$name" @("-u","-m","p8.lora8b","--model",$Model,"--rows","runs8/lawgen/rows_$kind.json","--dev","runs8/lawgen/rows_dev.json","--steps","$Steps","--batch","16","--micro","16","--seed","$Seed","--ckpt","50","--out",$ad)
    Say "SAMPLE $name"
    Run "sample_$name" @("-u","-m","p8.lawgen9","sample","--model",$Model,"--adapter",$ad,"--name",$name,"--n","$N","--seed","$Seed")
}
Say "lawgen cycle done"
