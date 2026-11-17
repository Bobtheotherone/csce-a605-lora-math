# Sensitivity of P15 to the checker's limits: the same adapters (tmQ_*), the same laws and proposals budget, but every
# exact check with the tight limits (--kw fast: 0.3 s and 150 steps per completion) for the adapter arms AND the controls.
# Sequential, to be run on a quiet machine.  Names F_*.
param([string]$Model = "Qwen3-0.6B", [int]$Fold = 0, [string]$Seeds = "0;1;2", [int]$K = 2, [int]$Workers = 8)
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$log = "runs8\logs\tm_cycle.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
function Run($name, $argv) {
    $p = Start-Process -FilePath $py -ArgumentList $argv -WorkingDirectory D:\Claude\Project_LoRA\lab -RedirectStandardOutput "runs8\logs\tm_$name.out" -RedirectStandardError "runs8\logs\tm_$name.err" -WindowStyle Hidden -PassThru -Wait
    Say "$name exit $($p.ExitCode)"
}
Say "fast-limit sensitivity fold $Fold start"
$test = @("--fold","$Fold","--cap-test","100000","--judge","exact","--kw","fast","--workers","$Workers")
$base = @("-u","-m","p8.tm9","control") + $test
Run "F_grammar_f$Fold" ($base + @("--kind","grammar","--name","F_grammar_f$Fold"))
foreach ($s in $Seeds.Split(";")) {
    foreach ($arm in @("facts", "act")) {
        $ad = "artifacts/phase8/tmQ_${arm}_f${Fold}_s$s"
        Run "F_${arm}_f${Fold}_s$s" (@("-u","-m","p8.tm9","run","--model",$Model,"--arm",$arm,"--adapter",$ad,"--k","$K","--max-new","48","--gen-batch","24","--seed","$s","--name","F_${arm}_f${Fold}_s$s") + $test)
    }
}
Run "F_randgen2_f${Fold}_s0" ($base + @("--kind","randgen","--k","2","--seed","0","--name","F_randgen2_f${Fold}_s0"))
Say "fast-limit sensitivity fold $Fold done"
