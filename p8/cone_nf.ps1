# The 'no free cones' variant (prediction P8): train the cone cost with --prefilter 0, so that the adapter itself has to
# keep its mass off the cones of the failures it is shown; then re-evaluate it and the seed-0 adapters with the extra
# row 'cone search, record of F given to no arm'.  Waits for the law-generator cycle to leave the GPU.
param([string]$Model = "Qwen3-0.6B", [int]$Seed = 0)
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$log = "runs8\logs\cone_nf.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
function Run($name, $argv) {
    $p = Start-Process -FilePath $py -ArgumentList $argv -WorkingDirectory D:\Claude\Project_LoRA\lab -RedirectStandardOutput "runs8\logs\cone_$name.out" -RedirectStandardError "runs8\logs\cone_$name.err" -WindowStyle Hidden -PassThru -Wait
    Say "$name exit $($p.ExitCode)"
}
Say "waiting for the law-generator cycle"
while (-not (Select-String -Path runs8\logs\lawgen_cycle.log -Pattern "lawgen cycle done" -Quiet)) { Start-Sleep -Seconds 10 }
$ad = "artifacts/phase8/cone_costnf_s$Seed"
Say "TRAIN costnf_s$Seed"
Run "train_costnf_s$Seed" @("-u","-m","p8.conelora9","train","--model",$Model,"--loss","cost","--prefilter","0","--steps","200","--seed","$Seed","--out",$ad)
Say "EVAL costnf_s$Seed"
Run "eval_costnf_s$Seed" @("-u","-m","p8.conelora9","eval","--model",$Model,"--adapter",$ad,"--name","costnf_s$Seed")
foreach ($n in @("cost_s$Seed", "ce_s$Seed", "mass_s$Seed")) {
    Say "RE-EVAL $n"
    Run "eval2_$n" @("-u","-m","p8.conelora9","eval","--model",$Model,"--adapter","artifacts/phase8/cone_$n","--name",$n)
}
Say "nf done"
