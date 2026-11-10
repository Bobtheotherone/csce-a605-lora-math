# Dev selection cycle for one adapter kind (amendments A4-A6): grid -> select -> extend, repeated until nothing is
# pending. The OSC-W grid starts once OSC has a selected lambda; it is rerun if that lambda changes.
#   powershell -File tools\v7_devsel.ps1 head|deep
param([string]$kind = "deep")
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$log = "runs7v\logs\dev_${kind}sel.log"
for ($i = 0; $i -lt 5; $i++) {
    "$(Get-Date -Format 'HH:mm:ss') cycle $i" | Out-File -Append -Encoding utf8 $log
    & $py -u -m tools.v7 $kind --setting dev --mode grid *>> "runs7v\logs\dev_${kind}.log"
    & $py -u -m tools.v7 select *> runs7v\logs\dev_select_tmp.log
    & $py -u -m tools.v7 extend *>> $log
}
& $py -u -m tools.v7 $kind --setting dev --mode grid *>> "runs7v\logs\dev_${kind}.log"
& $py -u -m tools.v7 select *> runs7v\logs\dev_select_tmp.log
"$(Get-Date -Format 'HH:mm:ss') done" | Out-File -Append -Encoding utf8 $log
