# One LoRA cycle on the hard benchmark laws: runs the given p8.loop8 configurations one after the other (one GPU).
#   powershell -NoProfile -ExecutionPolicy Bypass -File p8\cycle8.ps1 -Runs "ttt_b|--ttt","frz_b|"
param([string[]]$Runs, [string]$Set = "known", [string]$IdsFile = "runs8\fast\known\hard_ids.txt", [string]$Common = "--rounds 6 --k 32 --collapse-cps 300 --collapse-secs 8 --workers 10")
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$ids = (Get-Content $IdsFile -Raw).Trim()
$Runs = @($Runs | ForEach-Object { $_.Split(";") } | Where-Object { $_ })      # -File passes one string: "a|x;b|y"
foreach ($r in $Runs) {
    $name, $extra = $r.Split("|", 2)
    $argv = @("-u","-m","p8.loop8","run","--set",$Set,"--name",$name,"--ids",$ids) + ($Common.Split(" ") | Where-Object { $_ }) + ($extra.Split(" ") | Where-Object { $_ })
    "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') START $name : $($argv[6..($argv.Count-1)] -join ' ')" | Out-File -Append -Encoding utf8 runs8\logs\cycle8.log
    $p = Start-Process -FilePath $py -ArgumentList $argv -WorkingDirectory D:\Claude\Project_LoRA\lab -RedirectStandardOutput "runs8\logs\loop_$name.out" -RedirectStandardError "runs8\logs\loop_$name.err" -WindowStyle Hidden -PassThru -Wait
    "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') END $name exit $($p.ExitCode)" | Out-File -Append -Encoding utf8 runs8\logs\cycle8.log
}
