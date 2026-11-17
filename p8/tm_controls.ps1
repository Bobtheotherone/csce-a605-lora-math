# Controls of the rewrite-system test (prediction P13) on the test laws of one fold, same acceptance and same cost ledger:
# the one-step grammar, enumeration to depth 2 (exact-only), random generalisation walks, random rule sets, Vampire, Twee.
param([int]$Fold = 0, [int]$Limit = 300, [int]$Workers = 8, [string]$Seeds = "0", [string]$Kinds = "grammar;vampire;twee;enum;randgen;randsys")
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$log = "runs8\logs\tm_cycle.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
function Run($name, $argv) {
    $p = Start-Process -FilePath $py -ArgumentList $argv -WorkingDirectory D:\Claude\Project_LoRA\lab -RedirectStandardOutput "runs8\logs\tm_$name.out" -RedirectStandardError "runs8\logs\tm_$name.err" -WindowStyle Hidden -PassThru -Wait
    Say "$name exit $($p.ExitCode)"
}
$base = @("-u","-m","p8.tm9","control","--fold","$Fold","--limit","$Limit","--workers","$Workers")
foreach ($k in $Kinds.Split(";")) {
    if ($k -eq "grammar") { Run "grammar_f$Fold" ($base + @("--kind","grammar","--name","grammar_f$Fold")) }
    if ($k -eq "vampire") { Run "vampire_f$Fold" ($base + @("--kind","vampire","--name","vampire_f$Fold")) }
    if ($k -eq "twee")    { Run "twee_f$Fold" ($base + @("--kind","twee","--name","twee_f$Fold")) }
    if ($k -eq "enum")    { Run "enum2_f$Fold" ($base + @("--kind","enum","--depth","2","--cap","600","--judge","exact","--name","enum2_f$Fold")) }
    if ($k -eq "enum3")   { Run "enum3_f$Fold" ($base + @("--kind","enum","--depth","3","--cap","6000","--judge","exact","--name","enum3_f$Fold")) }
    foreach ($s in $Seeds.Split(";")) {
        if ($k -eq "randgen") { Run "randgen_f${Fold}_s$s" ($base + @("--kind","randgen","--seed","$s","--name","randgen_f${Fold}_s$s")) }
        if ($k -eq "randsys") { Run "randsys_f${Fold}_s$s" ($base + @("--kind","randsys","--seed","$s","--name","randsys_f${Fold}_s$s")) }
    }
}
Say "controls fold $Fold done ($Kinds)"
