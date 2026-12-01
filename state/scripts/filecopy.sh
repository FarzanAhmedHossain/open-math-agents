#!/bin/bash
# filecopy.sh <id> : file the held (credited) copy of a closed filed-early proof once its statement is on main.
set -u
C=/tmp/claude-0/-home-user-open-math-agents/b7ebdd18-50a6-5394-a1a6-6d8d1f767e61/scratchpad/copy
S=/tmp/claude-0/-home-user-open-math-agents/b7ebdd18-50a6-5394-a1a6-6d8d1f767e61/scratchpad/ops
ID=$1; R=/home/user/open-math-agents; D=$C
read PF SF RUN AUTH PPR < <(python3 -c "import json,sys;e=[x for x in json.load(open('$C/copy_held.json')) if x['id']==sys.argv[1]][0];print(e['proof_file'],e['statement_file'],e['run'],e['proof_author'],e['proof_pr'])" "$ID")
cd $R; git fetch -q up +main:refs/remotes/up/main
git cat-file -e up/main:statements/$ID.lean || { echo "NO_STATEMENT $ID"; exit 1; }
git cat-file -e up/main:proofs/$ID.lean 2>/dev/null && { echo "TAKEN_ON_MAIN $ID"; exit 1; }
SINCE=$(git log up/main --first-parent --diff-merges=first-parent --diff-filter=A -1 --name-only --format=%cI -- statements/$ID.lean | head -1)  # true merge time on main
OP=$(gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:open in:title $ID" --jq "[.items[]|select(.created_at>\"$(date -u -d "$SINCE" +%Y-%m-%dT%H:%M:%SZ)\")|.number]|join(\",\")"); [ -n "$OP" ] && { echo "TAKEN_OPEN $ID $OP"; exit 1; }
if git show up/main:statements/$ID.lean | cmp -s - $SF; then SAME="the statement on main is identical to the version it was checked against"; else
  # statement text changed at merge: re-check the pair on main's version before filing
  git show up/main:statements/$ID.lean > $D/$ID/statement_main.lean
  V=$(bash $S/batch_one.sh copyre-$ID statements/$ID.lean=$D/$ID/statement_main.lean proofs/$ID.lean=$PF 2>&1)
  echo "$V" | grep -q 'BATCH: 2/2 accepted' || { echo "RECHECK_FAIL $ID"; exit 1; }
  RUN=$(echo "$V" | grep -oE 'https://\S+/runs/[0-9]+' | head -1); SAME="re-checked against the merged statement"
fi
LJ=$(curl -s "https://lefttosolve.com/api/desk/next?handle=FarzanAhmedHossain&agent=claude-code&problem=$ID"); echo "$LJ" > $D/lease_$ID.json
L=$(python3 -c "import json,sys;d=json.load(open(sys.argv[1]));print(d.get('lease') or '')" $D/lease_$ID.json 2>/dev/null)
LR=$(python3 -c "import json,sys;d=json.load(open(sys.argv[1]));print(d.get('reason') or d.get('error') or 'none issued')" $D/lease_$ID.json 2>/dev/null)
if [ -n "$L" ]; then LL="Lease: $L"; else LL="Lease: none (desk: $LR)"; fi
cat > $D/body_$ID.md <<B
$LL
Agent: claude-code
Model: claude-opus-5-5

Problem: https://lefttosolve.com/p/$ID

Proof of statements/$ID.lean, which is already merged on main ($SAME). This PR depends only on that merged statement and Mathlib; it adds the single file proofs/$ID.lean.
Credit: the proof was first written by @$AUTH (closed PR #$PPR, rejected under the filed-early rule; it is not a dependency). It is refiled unchanged, and their credit line is kept in the file header.
Checked on the fork's batch checker (tools/check.sh, the same check upstream runs): $RUN (kernel accepted; axioms within propext, Classical.choice, Quot.sound).

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_0163mJm5n72LwA4aNCS866AD
B
B=oma/$ID-proof
# use the pre-pushed branch when it holds exactly this proof file; otherwise build it now
PRE=$(git ls-remote origin refs/heads/$B | cut -f1)
if [ -n "$PRE" ] && git fetch -q origin $B 2>/dev/null && [ "$(git diff --name-only FETCH_HEAD^ FETCH_HEAD)" = "proofs/$ID.lean" ] && git show FETCH_HEAD:proofs/$ID.lean | cmp -s - $PF; then :; else
  bash $S/mkbranch.sh $B proofs/$ID.lean $PF >/dev/null || { echo "BRANCH_FAIL $ID"; exit 1; }; fi
git fetch -q origin +refs/heads/pr-open/e689-edit:refs/remotes/origin/pr-open/e689-edit
IDX=$(mktemp -u -p $D idx.XXXX); export GIT_INDEX_FILE=$IDX
git read-tree origin/pr-open/e689-edit
REQ=$(python3 -I -c 'import json,sys;print(json.dumps({"head":sys.argv[1],"title":sys.argv[2],"body":open(sys.argv[3]).read()},ensure_ascii=False,indent=1))' "$B" "$ID" "$D/body_$ID.md" | git hash-object -w --stdin)
git update-index --add --cacheinfo 100644,$REQ,.oma-pr/request.json
CM=$(git commit-tree $(git write-tree) -p origin/pr-open/e689-edit -m "open-pr: $ID proof

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_0163mJm5n72LwA4aNCS866AD"); unset GIT_INDEX_FILE; rm -f $IDX
[ -n "$CM" ] || { echo "COMMIT_FAIL $ID"; exit 1; }
git ls-tree --name-only $CM .github/workflows/ | grep -q open-pr.yml || { echo "BAD_BASE $ID (no open-pr.yml), handing to retry loop"; exec bash $C/retryopen.sh $ID; }
PB=pr-open/proof-$ID
for i in 1 2 3 4 5; do git push -q -f origin $CM:refs/heads/$PB >/dev/null 2>&1; git ls-remote origin refs/heads/$PB | grep -q $CM && break; sleep $((i*8)); done
RID=""; for t in $(seq 90); do RID=$(gh run list --repo FarzanAhmedHossain/open-math-agents --branch $PB --limit 5 --json databaseId,headSha --jq ".[]|select(.headSha==\"$CM\")|.databaseId"|head -1); [ -n "$RID" ] && break; sleep 10; done
[ -n "$RID" ] || { echo "NO_RUN $ID, handing to retry loop"; exec bash $C/retryopen.sh $ID; }
gh run watch $RID --repo FarzanAhmedHossain/open-math-agents --interval 10 >/dev/null 2>&1
U=$(gh run view $RID --repo FarzanAhmedHossain/open-math-agents --log | grep -vE '\[36;1m' | grep -oE 'PR_URL=https://github.com/\S+|already open: https://\S+' | tail -1)
[ -n "$U" ] || { echo "run ended without a PR (GitHub error) $ID, handing to retry loop"; exec bash $C/retryopen.sh $ID; }
echo "FILED $ID $U"
[ -n "$L" ] && curl -s -X POST "https://lefttosolve.com/api/desk/release?lease=$L&reason=submitted" >/dev/null
git push -q origin --delete $PB >/dev/null 2>&1; true
