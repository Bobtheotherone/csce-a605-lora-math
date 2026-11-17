# Queue after the first cone cycle (seed 0: ce, mass, cost): waits for it, then runs, one after the other,
#   1. the repair loop on dev laws the fixed grammar did not settle, with the cost adapter, the plain adapter and the
#      frozen model (p8.conehunt9; predictions P4 in NOTEBOOK.md)
#   2. the loss variants list, point and l3 on seed 0 (predictions P5)
#   3. seeds 1 and 2 for ce, cost and l3 (repeatability)
param([string]$Model = "Qwen3-0.6B")
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$log = "runs8\logs\cone_queue.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
function Run($name, $argv) {
    $p = Start-Process -FilePath $py -ArgumentList $argv -WorkingDirectory D:\Claude\Project_LoRA\lab -RedirectStandardOutput "runs8\logs\cone_$name.out" -RedirectStandardError "runs8\logs\cone_$name.err" -WindowStyle Hidden -PassThru -Wait
    Say "$name exit $($p.ExitCode)"
}
function Cycle($seed, $losses) {
    $p = Start-Process -FilePath powershell.exe -ArgumentList @("-NoProfile","-ExecutionPolicy","Bypass","-File","p8\cone_cycle.ps1","-Model",$Model,"-Seed","$seed","-Steps","200","-Losses",$losses) -WorkingDirectory D:\Claude\Project_LoRA\lab -WindowStyle Hidden -PassThru -Wait
    Say "cycle seed $seed [$losses] exit $($p.ExitCode)"
}
Say "queue started; waiting for the first cycle"
while (-not (Select-String -Path runs8\logs\cone_cycle.log -Pattern "cycle done" -Quiet)) { Start-Sleep -Seconds 10 }
Say "HUNT cost_s0"
Run "hunt_cost_s0" @("-u","-m","p8.conehunt9","run","--model",$Model,"--adapter","artifacts/phase8/cone_cost_s0","--name","cost_s0","--k","8","--rounds","2")
Say "HUNT ce_s0"
Run "hunt_ce_s0" @("-u","-m","p8.conehunt9","run","--model",$Model,"--adapter","artifacts/phase8/cone_ce_s0","--name","ce_s0","--k","8","--rounds","2")
Say "HUNT base"
Run "hunt_base" @("-u","-m","p8.conehunt9","run","--model",$Model,"--adapter","none","--name","base","--k","8","--rounds","2")
Cycle 0 "l3;point;list"
Cycle 1 "ce;cost;l3"
Cycle 2 "ce;cost;l3"
Say "queue done"
