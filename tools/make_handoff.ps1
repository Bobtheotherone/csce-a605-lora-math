# Builds the handoff package (the user's request of 2026-11-13): stamps the brief from the system clock, mirrors it
# into the lab repository and commits, writes a git bundle of the lab, stages framework / history / proofs / data /
# tools, runs the invariant checks on the staged files, writes MANIFEST.sha256 and zips everything into
#   D:\Claude\Project_LoRA\handoff.zip
# Light work: file copies, one git bundle, one zip. No GPU, no long CPU job.
#   powershell -NoProfile -ExecutionPolicy Bypass -File tools\make_handoff.ps1 [-SkipCommit]
#   (-SkipCommit: steps 1-2 were already done; rebuild the package only)
param([switch]$SkipCommit)
$ErrorActionPreference = "Continue"      # git writes progress and "is okay" to stderr; failures are checked explicitly
$root = "D:\Claude\Project_LoRA"
$lab = "$root\lab"
$H = "$root\handoff"
Set-Location $lab
$env:PYTHONPATH = "$lab\compat;$lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
function Put($src, $dstDir) {
    if (-not (Test-Path $src)) { "  missing (skipped): $src"; return }
    New-Item -ItemType Directory -Force $dstDir | Out-Null
    Copy-Item -Path $src -Destination $dstDir -Recurse -Force
}

if (-not $SkipCommit) {
# 1. timestamps from the system clock
foreach ($d in "README.md", "PROMPT.md", "INVARIANTS.md", "HANDOFF.md") { powershell -NoProfile -ExecutionPolicy Bypass -File tools\stamp.ps1 "$H\$d" }
powershell -NoProfile -ExecutionPolicy Bypass -File tools\stamp.ps1 "$root\frontier.md"

# 2. mirror the brief and the charter into the repository; notebook entry; commit
New-Item -ItemType Directory -Force handoff\phase8 | Out-Null
foreach ($d in "README.md", "PROMPT.md", "INVARIANTS.md", "HANDOFF.md") { Copy-Item "$H\$d" "handoff\phase8\$d" -Force }
Copy-Item "$root\frontier.md" handoff\frontier_v3_7_snapshot.md -Force
$now = Get-Date -Format "yyyy-MM-dd HH:mm:ss"
Add-Content -Path NOTEBOOK.md -Encoding utf8 -Value "- **$now (system clock) - HANDOFF to a fresh agent, at the user's request.** The user: 'take everything we learned, make a complete handoff.zip, along with certain verified invariants that the other agent must consider regardless of implementation, and we give this other agent the freedom to be smarter, and do things with a fresh start/perspective'. Package: D:\Claude\Project_LoRA\handoff.zip (unpacked in handoff/; brief mirrored in lab/handoff/phase8/): PROMPT.md (launch prompt), INVARIANTS.md (Part A: the only binding rules; Part B: verified facts with evidence), HANDOFF.md (history, lessons, leads, how-to), framework/, history/, proofs/, data/, tools_snapshot/, lab_repo.bundle, INVARIANT_CHECKS.txt, MANIFEST.sha256. Charter frontier.md marked as history. Nothing was run on GPU; the hunt stays stopped as of 2026-11-12 15:55:33."
git add handoff/phase8 handoff/frontier_v3_7_snapshot.md NOTEBOOK.md tools/check_invariants.py tools/make_handoff.ps1
git -c user.name="Claude (lab agent)" -c user.email="noreply@anthropic.com" commit -q -m "Handoff to a fresh agent: brief (prompt, invariants, handoff), invariant checks, packaging script; charter marked as history"
"committed: " + (git log -1 --format="%h %ci")
}

# 3. the lab repository with its full history
if (Test-Path "$H\lab_repo.bundle") { Remove-Item "$H\lab_repo.bundle" -Force }
cmd /c "git bundle create `"$H\lab_repo.bundle`" --all > NUL 2>&1"
cmd /c "git bundle verify `"$H\lab_repo.bundle`" > NUL 2>&1"
if ($LASTEXITCODE -ne 0) { "STOP: the git bundle does not verify"; exit 1 }
"bundle verified: {0:N1} MB, HEAD {1}" -f ((Get-Item "$H\lab_repo.bundle").Length / 1MB), (git log -1 --format="%h %ci")

# 4. framework (David's)
$F = "$H\framework"
foreach ($s in "$root\lora_discovery_specification.md", "$root\mathematical_discovery_final.pdf", "$root\work\blueprint.md", "$root\theorem_verification.json", "$root\mathematical_audit.md", "$lab\PAPER_DIGEST.md") { Put $s $F }
if (Test-Path "$F\paper_proofs") { Remove-Item "$F\paper_proofs" -Recurse -Force }
Copy-Item "$root\proofs" "$F\paper_proofs" -Recurse -Force

# 5. history
$Y = "$H\history"
New-Item -ItemType Directory -Force "$Y\phase7\prereg" | Out-Null
Copy-Item "$root\frontier.md" "$Y\frontier_charter.md" -Force
foreach ($s in "$lab\Routes to legitimate serendipitous discovery.md", "$lab\SESSION_REPORT.md", "$lab\SESSION_REPORT_PHASE3.md", "$lab\SESSION_REPORT_PHASE4.md", "$lab\SESSION_REPORT_PHASE5.md", "$lab\SESSION_REPORT_PHASE6.md", "$lab\NOTEBOOK.md") { Put $s $Y }
foreach ($s in "$lab\PHASE7_PLAN.md", "$lab\RUNBOOK_PHASE7.md") { Put $s "$Y\phase7" }
Get-ChildItem "$lab\research\PHASE7_*.md" | ForEach-Object { Copy-Item $_.FullName "$Y\phase7\" -Force }
Get-ChildItem "$lab\research\prereg\*.md" | ForEach-Object { Copy-Item $_.FullName "$Y\phase7\prereg\" -Force }

# 6. the lab's Lean proofs
if (Test-Path "$H\proofs") { Remove-Item "$H\proofs" -Recurse -Force }
Copy-Item "$lab\proofs" "$H\proofs" -Recurse -Force

# 7. data
$D = "$H\data"
foreach ($s in "$lab\research\hunt_open_list.json", "$lab\runs7s0\alps_sanitized.json", "$lab\runs6\sft\clause_rows.json", "$lab\runs6\sft\clause_rows_patch.json", "$lab\specs6\clause_shots.json") { Put $s $D }
Copy-Item "$lab\artifacts\phase7\L2c-8B\train_info.json" "$D\L2c-8B_train_info.json" -Force
New-Item -ItemType Directory -Force "$D\hunt\logs", "$D\ladder", "$D\v7" | Out-Null
Get-ChildItem "$lab\runs7h\*.json", "$lab\runs7h\*.jsonl" | ForEach-Object { Copy-Item $_.FullName "$D\hunt\" -Force }
Get-ChildItem "$lab\runs7h\logs\*" -File | Where-Object { $_.Length -gt 0 } | ForEach-Object { Copy-Item $_.FullName "$D\hunt\logs\" -Force }
foreach ($s in "$lab\runs7s0\L2_s0.texts.json", "$lab\runs7s0\L2_s0.checks.jsonl", "$lab\runs7s0\sym_x1.json", "$lab\runs7s0\sym_x10.json", "$lab\runs7s0\sym_x1_alps.log", "$lab\runs7s0\nn_x1.log", "$lab\runs7s0\units_alps.json", "$lab\research\stage0_ladder.json", "$lab\research\stage0_ladder_symbolic_only.json", "$lab\research\stage0_unit_flags.json", "$lab\research\stage0_unit_strata.json") { Put $s "$D\ladder" }
foreach ($s in "$lab\research\v7c_dev_select.json", "$lab\research\v7_dev_select.json", "$lab\research\v7_dev_certset_select.json", "$lab\research\r2_certset_numeric.json", "$lab\research\r2_certset_dev.json", "$lab\research\r3_checks.json", "$lab\research\r3_q3_samevocab.json", "$lab\research\r4_bounds.json") { Put $s "$D\v7" }

# 8. key code, for reading without unpacking the bundle
$T = "$H\tools_snapshot"
foreach ($s in "src\qwen5.py", "src\clausearm6.py", "protected\phase6\clause6.py", "protected\phase6\clausedsl6.py", "protected\phase6\record6.py", "protected\phase5\record5.py", "protected\phase5\terms5.py", "tools\train6c.py", "tools\clausedata6.py", "tools\hunt7.py", "tools\hunt_queue.ps1", "tools\ladder7.py", "tools\tt_check.py", "tools\tt_index.py", "tools\alps_extract.py", "tools\alps_judge.py", "tools\etp_scan.py", "tools\stamp.ps1", "tools\power_watchdog.ps1", "tools\check_invariants.py", "tools\gpu_preflight.py") { Put "$lab\$s" $T }

# 9. invariant checks on the staged package
& $py -m tools.check_invariants --staged $H 2>&1 | Out-File -Encoding utf8 "$H\INVARIANT_CHECKS.txt"
$rc = $LASTEXITCODE
"invariant checks exit=$rc"
Get-Content "$H\INVARIANT_CHECKS.txt"
if ($rc -ne 0) { "STOP: an invariant check failed; no zip written"; exit 1 }

# 10. manifest
$base = (Resolve-Path $H).Path
$lines = Get-ChildItem $H -Recurse -File | Where-Object { $_.Name -ne "MANIFEST.sha256" } | Sort-Object FullName | ForEach-Object { (Get-FileHash $_.FullName -Algorithm SHA256).Hash.ToLower() + "  " + $_.FullName.Substring($base.Length + 1).Replace("\", "/") }
[System.IO.File]::WriteAllLines("$H\MANIFEST.sha256", $lines, (New-Object System.Text.UTF8Encoding($false)))
"manifest: $($lines.Count) files"

# 11. zip
Add-Type -AssemblyName System.IO.Compression.FileSystem
$zip = "$root\handoff.zip"
if (Test-Path $zip) { Remove-Item $zip -Force }
[System.IO.Compression.ZipFile]::CreateFromDirectory($H, $zip, [System.IO.Compression.CompressionLevel]::Optimal, $true)
$zh = (Get-FileHash $zip -Algorithm SHA256).Hash.ToLower()
Set-Content -Path "$root\handoff.zip.sha256" -Value "$zh  handoff.zip" -Encoding ascii
"zip: {0:N1} MB, sha256 {1}, built {2}" -f ((Get-Item $zip).Length / 1MB), $zh, (Get-Date -Format "yyyy-MM-dd HH:mm:ss")
