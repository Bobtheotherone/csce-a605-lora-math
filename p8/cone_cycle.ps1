# One short cycle on the labelled generalisation lattice: train one adapter per loss on the same stream of states,
# then the exact held-out evaluation (closed form E5 on the scored menus, four obstruction arms).
#   powershell -NoProfile -ExecutionPolicy Bypass -File p8\cone_cycle.ps1 -Seed 0 -Steps 200 -Losses "ce;mass;cost"
param([string]$Model = "Qwen3-0.6B", [int]$Steps = 200, [int]$Seed = 0, [string]$Losses = "ce;mass;cost", [string]$Eps = "0.1",
      [string]$Tag = "", [int]$Base = 0, [int]$Prefilter = 1)
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$log = "runs8\logs\cone_cycle$Tag.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
function Run($name, $argv) {
    $p = Start-Process -FilePath $py -ArgumentList $argv -WorkingDirectory D:\Claude\Project_LoRA\lab -RedirectStandardOutput "runs8\logs\cone_$name.out" -RedirectStandardError "runs8\logs\cone_$name.err" -WindowStyle Hidden -PassThru -Wait
    Say "$name exit $($p.ExitCode)"
}
if ($Base -eq 1) {
    Say "EVAL base model"
    Run "eval_base$Tag" @("-u","-m","p8.conelora9","eval","--model",$Model,"--adapter","none","--name","base$Tag")
}
foreach ($loss in $Losses.Split(";")) {
    $name = "${loss}${Tag}_s$Seed"
    $ad = "artifacts/phase8/cone_$name"
    Say "TRAIN $name ($Model, $Steps steps, eps $Eps)"
    Run "train_$name" @("-u","-m","p8.conelora9","train","--model",$Model,"--loss",$loss,"--eps",$Eps,"--steps","$Steps","--seed","$Seed","--prefilter","$Prefilter","--out",$ad)
    Say "EVAL $name"
    Run "eval_$name" @("-u","-m","p8.conelora9","eval","--model",$Model,"--adapter",$ad,"--name",$name)
}
Say "cycle done"
