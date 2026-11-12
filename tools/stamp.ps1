# Replaces the tokens @@NOW@@ (system clock) and @@HEAD@@ (current git commit, short hash and commit time) in a file.
# Rule from the user (2026-11-12): every timestamp in a lab document comes from the system clock or a git commit.
#   powershell -NoProfile -ExecutionPolicy Bypass -File tools\stamp.ps1 <file>
param([Parameter(Mandatory = $true)][string]$Path)
$now = Get-Date -Format "yyyy-MM-dd HH:mm:ss"
$head = (git -C (Split-Path -Parent $PSScriptRoot) log -1 --format="%h, committed %ci")
$text = [System.IO.File]::ReadAllText((Resolve-Path $Path))
$text = $text.Replace("@@NOW@@", $now).Replace("@@HEAD@@", $head)
[System.IO.File]::WriteAllText((Resolve-Path $Path), $text, (New-Object System.Text.UTF8Encoding($false)))
"stamped $Path at $now (HEAD $head)"
