# Completion-repair stage (2026-11-19), CPU only, sequential, resumable.  Finishes what was started by hand:
#   1. the anti-unification CONTROL on the open targets (lgg and law1; law texts and ids only), until every law is done
#   2. Level 3: every repair system on record against the whole open list (p8.repair9 l3)
#   3. kernel replay of the repairs of open laws (p8.repair_lean run) and of the Level-3 entries (p8.repair_lean l3)
#   4. training rows for the repair adapter from the certified repairs of DEVELOPMENT laws, and the law file of a box run
# No GPU work.  Log: runs8\logs\repair_night.log.  Each step refuses to start on battery.
param([int]$Workers = 10)
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$log = "runs8\logs\repair_night.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
function Run($name, $argv) {
    $p = Start-Process -FilePath $py -ArgumentList $argv -WorkingDirectory D:\Claude\Project_LoRA\lab -RedirectStandardOutput "runs8\logs\night_$name.out" -RedirectStandardError "runs8\logs\night_$name.err" -WindowStyle Hidden -PassThru -Wait
    Say "$name exit $($p.ExitCode)"
}
Say "repair night start"
# wait for the control run started by hand (it holds the output file)
while (Get-CimInstance Win32_Process -Filter "Name='python.exe'" | Where-Object { $_.CommandLine -like '*repair9*land*--set*open*' }) { Start-Sleep -Seconds 20 }
for ($i = 0; $i -lt 4; $i++) {
    $n = (Get-Content runs8\repair\land_open.jsonl | Measure-Object -Line).Lines
    if ($n -ge 4617) { break }
    Say "control on the open laws: $n of 4617 done, continuing"
    Run "land_open_$i" @("-u","-m","p8.repair9","land","--set","open","--classes","lgg,law1","--workers","$Workers","--minutes","45")
}
Run "l3_a" @("-u","-m","p8.repair9","l3","--workers","6")
Run "lean_own" @("-u","-m","p8.repair_lean","run","--timeout","240")
Run "lean_l3" @("-u","-m","p8.repair_lean","l3","--timeout","240")
# the mining of the order-8 development pool was started by hand as well: wait for it, then rows and the box file
while (Get-CimInstance Win32_Process -Filter "Name='python.exe'" | Where-Object { $_.CommandLine -like '*repair9*land*pool8_train*' }) { Start-Sleep -Seconds 20 }
Run "l3_b" @("-u","-m","p8.repair9","l3","--workers","6")
Run "lean_l3_b" @("-u","-m","p8.repair_lean","l3","--timeout","240")
Run "rows2" @("-u","-m","p8.repair9","rows2","--from","train,pool8_train","--family-weight","3","--law-cap","3")
Run "export" @("-u","-m","p8.repair9","export")
Say "repair night done"
