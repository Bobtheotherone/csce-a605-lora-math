# Adapters for the open-law stage: trained on ALL families (nothing held out; the open laws are in no row).
param([string]$Model = "Qwen3-0.6B", [string]$Seeds = "0", [int]$Steps = 250, [string]$Arms = "act;facts")
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$log = "runs8\logs\tm_cycle.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
foreach ($s in $Seeds.Split(";")) {
    foreach ($arm in $Arms.Split(";")) {
        $ad = "artifacts/phase8/tm_${arm}_fall_s$s"
        $p = Start-Process -FilePath $py -ArgumentList @("-u","-m","p8.lora8b","--model",$Model,"--rows","runs8/tm/rows_${arm}_fall.json","--dev","runs8/tm/rows_${arm}_dev_fall.json","--steps","$Steps","--batch","16","--micro","16","--seed","$s","--ckpt","125","--out",$ad) -WorkingDirectory D:\Claude\Project_LoRA\lab -RedirectStandardOutput "runs8\logs\tm_train_${arm}_fall_s$s.out" -RedirectStandardError "runs8\logs\tm_train_${arm}_fall_s$s.err" -WindowStyle Hidden -PassThru -Wait
        Say "train_${arm}_fall_s$s exit $($p.ExitCode)"
    }
}
