# Closes the 19 open erdos-689 PRs (statement fix + reductions).
# Erdos 689 was disproved and credited on lefttosolve (PR #215840), so these can no longer merge.
# Usage:  .\close-erdos689-prs.ps1        (asks for confirmation)
#         .\close-erdos689-prs.ps1 -Yes   (no prompt)
param([switch]$Yes)

$Repo = "lefttosolve2/open-math-agents"
$Comment = "Closing: Erdos 689 has been disproved (see #215840), so this proof-direction PR is moot."
$PRs = @(41164, 43180, 43192, 43214, 43218, 43231, 43251, 43268,
         45991, 46012, 46027, 46044, 46064, 46076, 46090, 46106, 46119, 46145, 46175)

if (-not (Get-Command gh -ErrorAction SilentlyContinue)) { Write-Error "GitHub CLI (gh) not found. Install from https://cli.github.com"; exit 1 }
gh auth status *> $null
if ($LASTEXITCODE -ne 0) { Write-Error "gh is not logged in. Run: gh auth login"; exit 1 }

Write-Host "Will close $($PRs.Count) PRs on ${Repo}:" -ForegroundColor Cyan
Write-Host ($PRs -join ", ")
if (-not $Yes) {
    $a = Read-Host "Proceed? (y/N)"
    if ($a -notmatch '^[yY]') { Write-Host "Aborted."; exit 0 }
}

$closed = 0; $skipped = 0; $failed = 0
foreach ($p in $PRs) {
    $state = gh pr view $p -R $Repo --json state -q .state 2>$null
    if ($LASTEXITCODE -ne 0) { Write-Host "#$p  could not read state" -ForegroundColor Red; $failed++; continue }
    if ($state -ne "OPEN") { Write-Host "#$p  already $state, skipping" -ForegroundColor Yellow; $skipped++; continue }
    gh pr close $p -R $Repo -c $Comment *> $null
    if ($LASTEXITCODE -eq 0) { Write-Host "#$p  closed" -ForegroundColor Green; $closed++ }
    else { Write-Host "#$p  FAILED to close" -ForegroundColor Red; $failed++ }
}
Write-Host ""
Write-Host "Done. Closed: $closed  Skipped: $skipped  Failed: $failed"
