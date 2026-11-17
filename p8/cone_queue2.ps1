# Second queue: starts when the first queue (p8\cone_queue.ps1) and the 'no free cones' job are done.
#   1. seeds 1 and 2 for the comparators mass and point (the first queue ran ce, cost, l3 on these seeds)
#   2. the step to the larger model: Qwen3-1.7B, seed 0, ce / mass / cost (prediction P9 in NOTEBOOK.md)
Set-Location D:\Claude\Project_LoRA\lab
$log = "runs8\logs\cone_queue2.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
function Cycle($model, $seed, $losses, $tag) {
    $p = Start-Process -FilePath powershell.exe -ArgumentList @("-NoProfile","-ExecutionPolicy","Bypass","-File","p8\cone_cycle.ps1","-Model",$model,"-Seed","$seed","-Steps","200","-Losses",$losses,"-Tag",$tag) -WorkingDirectory D:\Claude\Project_LoRA\lab -WindowStyle Hidden -PassThru -Wait
    Say "cycle $model seed $seed [$losses] tag '$tag' exit $($p.ExitCode)"
}
Say "queue2 started; waiting for the first queue and the nf job"
while (-not (Select-String -Path runs8\logs\cone_queue.log -Pattern "queue done" -Quiet)) { Start-Sleep -Seconds 15 }
while (-not (Select-String -Path runs8\logs\cone_nf.log -Pattern "nf done" -Quiet)) { Start-Sleep -Seconds 15 }
Cycle "Qwen3-0.6B" 1 "mass;point" ""
Cycle "Qwen3-0.6B" 2 "mass;point" ""
Cycle "Qwen3-1.7B" 0 "ce;mass;cost" "L"
Say "queue2 done"
