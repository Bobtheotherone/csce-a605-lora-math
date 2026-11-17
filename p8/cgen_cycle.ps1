# Conditional artifact proposer, one seed: train the yield-weighted adapter (and, with -Uni 1, the plain one), then the
# arms act / facts / none of the same adapter, the frozen model and random edits on the same tasks; one cost ledger.
#   powershell -NoProfile -ExecutionPolicy Bypass -File p8\cgen_cycle.ps1 -Seed 0 -Uni 1
param([string]$Model = "Qwen3-0.6B", [int]$Steps = 200, [int]$Seed = 0, [int]$K = 8, [int]$Uni = 0, [int]$Frozen = 1)
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$log = "runs8\logs\cgen_cycle.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
function Run($name, $argv) {
    $p = Start-Process -FilePath $py -ArgumentList $argv -WorkingDirectory D:\Claude\Project_LoRA\lab -RedirectStandardOutput "runs8\logs\cgen_$name.out" -RedirectStandardError "runs8\logs\cgen_$name.err" -WindowStyle Hidden -PassThru -Wait
    Say "$name exit $($p.ExitCode)"
}
Say "seed $Seed start"
Run "rand_s$Seed" @("-u","-m","p8.cgen9","run","--arm","rand","--name","rand_s$Seed","--k","$K","--seed","$Seed")
$kinds = @("yield"); if ($Uni -eq 1) { $kinds += "uni" }
foreach ($kind in $kinds) {
    $ad = "artifacts/phase8/cgen_${kind}_s$Seed"
    Run "train_${kind}_s$Seed" @("-u","-m","p8.lora8b","--model",$Model,"--rows","runs8/cgen/rows_$kind.json","--dev","runs8/cgen/rows_dev.json","--steps","$Steps","--batch","16","--micro","16","--seed","$Seed","--ckpt","100","--out",$ad)
    $arms = @("act","facts","none"); if ($kind -eq "uni") { $arms = @("act") }
    foreach ($arm in $arms) {
        Run "${kind}_s${Seed}_$arm" @("-u","-m","p8.cgen9","run","--model",$Model,"--arm",$arm,"--adapter",$ad,"--name","${kind}_s${Seed}_$arm","--k","$K","--seed","$Seed")
    }
}
if ($Frozen -eq 1) {
    Run "frozen_s$Seed" @("-u","-m","p8.cgen9","run","--model",$Model,"--arm","frozen","--name","frozen_s$Seed","--k","$K","--seed","$Seed")
}
Say "seed $Seed done"
