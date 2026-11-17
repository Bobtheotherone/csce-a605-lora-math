# Austin-type artifact generator (prediction P12): consolidation rounds for one seed, with the random-edit control of
# every round on the same training set.  Table: python -m p8.ausgen9 table
param([string]$Model = "Qwen3-0.6B", [int]$Seed = 0, [string]$Rounds = "0;1;2", [int]$N = 4000, [int]$Steps = 120)
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$log = "runs8\logs\aus_cycle.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
function Run($name, $argv) {
    $p = Start-Process -FilePath $py -ArgumentList $argv -WorkingDirectory D:\Claude\Project_LoRA\lab -RedirectStandardOutput "runs8\logs\aus_$name.out" -RedirectStandardError "runs8\logs\aus_$name.err" -WindowStyle Hidden -PassThru -Wait
    Say "$name exit $($p.ExitCode)"
}
foreach ($r in $Rounds.Split(";")) {
    Say "seed $Seed round $r start"
    Run "build_r${r}_s$Seed" @("-u","-m","p8.ausgen9","build","--round","$r")
    Run "r${r}_mut_s$Seed" @("-u","-m","p8.ausgen9","sample","--round","$r","--control","mutate","--edits","2","--name","r${r}_mut_s$Seed","--n","$N","--seed","$Seed")
    $ad = "artifacts/phase8/ausgen_r${r}_s$Seed"
    Run "train_r${r}_s$Seed" @("-u","-m","p8.lora8b","--model",$Model,"--rows","runs8/ausgen/rows_r$r.json","--dev","runs8/ausgen/rows_r$r.json","--steps","$Steps","--batch","16","--micro","16","--seed","$Seed","--ckpt","60","--out",$ad)
    Run "r${r}_s$Seed" @("-u","-m","p8.ausgen9","sample","--model",$Model,"--round","$r","--adapter",$ad,"--name","r${r}_s$Seed","--n","$N","--seed","$Seed")
}
Say "seed $Seed done"
