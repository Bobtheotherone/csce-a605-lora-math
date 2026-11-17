# Open-law stage (prediction P16): the lean adapters trained on all families propose systems for the open laws that no
# system on record, no direct completion and no one-step generalisation settles; controls on the same laws.
# Everything sequential in this one driver.  Table: python -m p8.tmopen9 table
param([string]$Model = "Qwen3-0.6B", [string]$Seeds = "0", [int]$Steps = 120, [int]$K = 4, [int]$Workers = 8, [int]$Limit = 0, [switch]$NoTrain)
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$log = "runs8\logs\tm_cycle.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
function Run($name, $argv) {
    $p = Start-Process -FilePath $py -ArgumentList $argv -WorkingDirectory D:\Claude\Project_LoRA\lab -RedirectStandardOutput "runs8\logs\tmopen_$name.out" -RedirectStandardError "runs8\logs\tmopen_$name.err" -WindowStyle Hidden -PassThru -Wait
    Say "open $name exit $($p.ExitCode)"
}
Say "open stage start (k $K, limit $Limit)"
$slice = @("--limit","$Limit","--workers","$Workers","--judge","exact")
foreach ($s in $Seeds.Split(";")) {
    foreach ($arm in @("act", "facts")) {
        $ad = "artifacts/phase8/tmL_${arm}_fall_s$s"
        if (-not $NoTrain) {
            Run "train_${arm}_fall_s$s" @("-u","-m","p8.lora8b","--model",$Model,"--rows","runs8/tm/rowsL_${arm}_fall.json","--dev","runs8/tm/rowsL_${arm}_dev_fall.json","--steps","$Steps","--batch","16","--micro","16","--seed","$s","--ckpt","60","--out",$ad)
        }
        Run "${arm}_s$s" (@("-u","-m","p8.tmopen9","run","--model",$Model,"--arm",$arm,"--adapter",$ad,"--k","$K","--max-new","48","--gen-batch","24","--seed","$s","--name","${arm}_s$s") + $slice)
    }
    Run "randgen_s$s" (@("-u","-m","p8.tmopen9","control","--kind","randgen","--k","$K","--seed","$s","--name","randgen_s$s") + $slice)
}
Run "harvest" @("-u","-m","p8.tmopen9","harvest","--workers","$Workers")
Say "open stage done"
