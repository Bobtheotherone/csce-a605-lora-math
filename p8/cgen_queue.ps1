# After seed 0 of the conditional proposer: (1) the adapter trained WITHOUT solver-only targets (I2: rows whose target
# has an exactly checked finite model), act arm; (2) seeds 1 and 2 of the main comparison (random edits, the
# yield-weighted adapter with the arms act / facts / none).  One cost ledger; table: python -m p8.cgen9 table
param([string]$Model = "Qwen3-0.6B")
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$log = "runs8\logs\cgen_cycle.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
function Run($name, $argv) {
    $p = Start-Process -FilePath $py -ArgumentList $argv -WorkingDirectory D:\Claude\Project_LoRA\lab -RedirectStandardOutput "runs8\logs\cgen_$name.out" -RedirectStandardError "runs8\logs\cgen_$name.err" -WindowStyle Hidden -PassThru -Wait
    Say "$name exit $($p.ExitCode)"
}
while (-not (Select-String -Path $log -Pattern "seed 0 done" -Quiet)) { Start-Sleep -Seconds 10 }
$ad = "artifacts/phase8/cgen_yieldT_s0"
Run "train_yieldT_s0" @("-u","-m","p8.lora8b","--model",$Model,"--rows","runs8/cgen/rows_yieldT.json","--dev","runs8/cgen/rows_dev.json","--steps","200","--batch","16","--micro","16","--seed","0","--ckpt","100","--out",$ad)
Run "yieldT_s0_act" @("-u","-m","p8.cgen9","run","--model",$Model,"--arm","act","--adapter",$ad,"--name","yieldT_s0_act","--k","8","--seed","0")
foreach ($seed in 1, 2) {
    $p = Start-Process -FilePath powershell.exe -ArgumentList @("-NoProfile","-ExecutionPolicy","Bypass","-File","p8\cgen_cycle.ps1","-Model",$Model,"-Seed","$seed","-Uni","0","-Frozen","0") -WorkingDirectory D:\Claude\Project_LoRA\lab -WindowStyle Hidden -PassThru -Wait
}
Say "cgen queue done"
