# Night run 2026-11-16/17: the LoRA-hint arm (L1h) on the hard-tier target chunks, one chunk after the other, then the
# certificates of each chunk.  Protocol: research\PHASE8_NIGHT_PROTOCOL.md (section 5b), committed before this ran.
#   powershell -NoProfile -ExecutionPolicy Bypass -File p8\night8_hard.ps1 -Sets hard_c00,hard_c01 -Rounds 2
param([string[]]$Sets = @("hard_c00","hard_c01","hard_c02","hard_c03","hard_c04","hard_c05"), [int]$Rounds = 2, [int]$Workers = 8,
      [string]$Name = "L1h", [string]$Adapter = "artifacts/phase8/step-4B-r0", [string]$B = "10")
Set-Location D:\Claude\Project_LoRA\lab
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
$log = "runs8\logs\night8_hard.log"
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') $m" | Out-File -Append -Encoding utf8 $log }
function OnAC() { return ((Get-CimInstance -Namespace root\wmi -ClassName BatteryStatus).PowerOnline -eq $true) }
foreach ($s in $Sets) {
    if (-not (OnAC)) { Say "on battery before $s : stop"; exit 2 }
    Say "START $Name on $s ($Rounds rounds)"
    $p = Start-Process -FilePath $py -ArgumentList @("-u","-m","p8.arm8b","run","--set",$s,"--name",$Name,"--model","Qwen3-4B","--adapter",$Adapter,"--k","32","--rounds","$Rounds","--patience","$Rounds","--b",$B,"--budget","600","--legs","hints9","--workers","$Workers") -WorkingDirectory D:\Claude\Project_LoRA\lab -RedirectStandardOutput "runs8\logs\arm_${Name}_$s.out" -RedirectStandardError "runs8\logs\arm_${Name}_$s.err" -WindowStyle Hidden -PassThru -Wait
    Say "END $Name on $s exit $($p.ExitCode)"
    if ($p.ExitCode -ne 0) { Say "stop after $s"; exit $p.ExitCode }
    $c = Start-Process -FilePath $py -ArgumentList @("-u","-m","p8.arm8b","cert","--run","${Name}_${s}_s0") -WorkingDirectory D:\Claude\Project_LoRA\lab -RedirectStandardOutput "runs8\logs\cert_${Name}_$s.out" -RedirectStandardError "runs8\logs\cert_${Name}_$s.err" -WindowStyle Hidden -PassThru -Wait
    Say "CERT $Name on $s exit $($c.ExitCode)"
}
Say "night8_hard done"
