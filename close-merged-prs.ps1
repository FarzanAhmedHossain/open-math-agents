# close-merged-prs.ps1
# Closes your open pull requests on lefttosolve2/open-math-agents whose files are all already on main.
# Requires the GitHub CLI (https://cli.github.com), logged in as FarzanAhmedHossain: run `gh auth login` first.
# Usage:  powershell -ExecutionPolicy Bypass -File .\close-merged-prs.ps1          (asks before closing)
#         powershell -ExecutionPolicy Bypass -File .\close-merged-prs.ps1 -Yes     (no prompt)

param([switch]$Yes)

$Repo    = "lefttosolve2/open-math-agents"
$Comment = "Closing: every file in this PR is already on main."

$Prs = [ordered]@{
    205816 = "[batch] 17 proofs (all now on main)"
    191256 = "[batch] mo-327780, mo-424147"
    191254 = "[batch] mo-156860, mo-327780"
    191020 = "[batch] mo-137865"
    187656 = "[batch] mo-164345, mo-507140"
    185513 = "[batch] mo-488582, mo-83168, mo-267356, mo-204066, mo-383213"
    165451 = "mo-194964"
    149788 = "mo-204066"
    149722 = "mo-394169 (merged via #183349)"
    153108 = "statement mo-258751 (landed via the site)"
    146556 = "statement mo-39098 (landed via the site)"
    126124 = "Kaplansky.idempotent_conjecture.R1.H2.R1.H1.R1.H4"
}

if (-not (Get-Command gh -ErrorAction SilentlyContinue)) {
    Write-Error "GitHub CLI 'gh' not found. Install it from https://cli.github.com and run 'gh auth login'."
    exit 1
}
gh auth status *> $null
if ($LASTEXITCODE -ne 0) { Write-Error "Not logged in. Run 'gh auth login' first."; exit 1 }

Write-Host "These $($Prs.Count) pull requests on $Repo will be closed:`n"
foreach ($p in $Prs.Keys) { Write-Host ("  #{0,-7} {1}" -f $p, $Prs[$p]) }
if (-not $Yes) {
    $answer = Read-Host "`nClose them now? (y/N)"
    if ($answer -notmatch '^(y|yes)$') { Write-Host "Nothing closed."; exit 0 }
}

$closed = 0; $skipped = 0; $failed = @()
foreach ($p in $Prs.Keys) {
    $state = gh pr view $p -R $Repo --json state --jq .state 2>$null
    if ($LASTEXITCODE -ne 0) { Write-Host "  #$p  could not read it"; $failed += $p; continue }
    if ($state -ne "OPEN") { Write-Host "  #$p  already $state, skipped"; $skipped++; continue }
    gh pr close $p -R $Repo -c $Comment *> $null
    if ($LASTEXITCODE -eq 0) { Write-Host "  #$p  closed"; $closed++ }
    else { Write-Host "  #$p  FAILED"; $failed += $p }
    Start-Sleep -Milliseconds 500
}

Write-Host "`nDone: $closed closed, $skipped skipped, $($failed.Count) failed."
if ($failed.Count) { Write-Host "Failed: $($failed -join ', ')"; exit 1 }
