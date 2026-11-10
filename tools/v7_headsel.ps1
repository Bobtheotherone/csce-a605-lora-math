# Dev head selection cycle (amendments A4, A5): select -> extend -> grid, repeated until nothing is pending.
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$log = "runs7v\logs\dev_headsel.log"
for ($i = 0; $i -lt 4; $i++) {
    & $py -u -m tools.v7 select *> runs7v\logs\dev_select_tmp.log
    & $py -u -m tools.v7 extend *>> $log
    & $py -u -m tools.v7 head --setting dev --mode grid *>> $log
}
& $py -u -m tools.v7 select *> runs7v\logs\dev_select_tmp.log
"done" | Out-File -Append -Encoding utf8 $log
