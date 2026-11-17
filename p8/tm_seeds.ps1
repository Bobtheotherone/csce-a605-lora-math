# Waits for a line in runs8\logs\tm_cycle.log, then runs p8\tm_cycle.ps1 for each seed in turn (same fold, same limits).
param([string]$After = "fold 0 seed 0 done", [int]$Fold = 0, [string]$Seeds = "1;2", [int]$Workers = 6, [int]$Steps = 250, [int]$Limit = 300)
Set-Location D:\Claude\Project_LoRA\lab
while (-not (Select-String -Path runs8\logs\tm_cycle.log -SimpleMatch $After -Quiet)) { Start-Sleep -Seconds 10 }
foreach ($s in $Seeds.Split(";")) {
    & powershell -NoProfile -ExecutionPolicy Bypass -File p8\tm_cycle.ps1 -Fold $Fold -Seed $s -Workers $Workers -Steps $Steps -Limit $Limit
}
