#!/bin/bash
# retryopen.sh <id> : re-send the PR-open request every 3 min until a run opens the PR (GitHub dropping events/outage)
C=/tmp/claude-0/-home-user-open-math-agents/b7ebdd18-50a6-5394-a1a6-6d8d1f767e61/scratchpad/copy; R=/home/user/open-math-agents; ID=$1; B=oma/$ID-proof; PB=pr-open/proof-$ID; REPO=FarzanAhmedHossain/open-math-agents
cd $R
for k in $(seq 400); do
  M=$(git log up/main --first-parent --diff-merges=first-parent --diff-filter=A -1 --name-only --format=%cI -- statements/$ID.lean | head -1); MZ=$(date -u -d "$M" +%Y-%m-%dT%H:%M:%SZ)
  # only PRs opened after the statement merged, or any PR of ours, count
  OP=$(gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:open in:title $ID" --jq "[.items[]|select(.created_at>\"$MZ\" or .user.login==\"FarzanAhmedHossain\")|.number]|join(\",\")" 2>/dev/null)
  [ -n "$OP" ] && { echo "$(date -u +%H:%M) OPEN_PRS $ID $OP (ours if FarzanAhmedHossain)"; exit 0; }
  git fetch -q origin +refs/heads/pr-open/e689-edit:refs/remotes/origin/pr-open/e689-edit 2>/dev/null
  IDX=$(mktemp -u -p $C idx.XXXX); export GIT_INDEX_FILE=$IDX
  git read-tree origin/pr-open/e689-edit && REQ=$(python3 -I -c 'import json,sys;print(json.dumps({"head":sys.argv[1],"title":sys.argv[2],"body":open(sys.argv[3]).read()},ensure_ascii=False,indent=1))' "$B" "$ID" "$C/body_$ID.md" | git hash-object -w --stdin) && git update-index --add --cacheinfo 100644,$REQ,.oma-pr/request.json && T=$(git write-tree)
  unset GIT_INDEX_FILE; rm -f $IDX
  CM=$(git commit-tree $T -p origin/pr-open/e689-edit -m "open-pr: $ID proof (retry $k)

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_0163mJm5n72LwA4aNCS866AD")
  git push -q -f origin $CM:refs/heads/$PB 2>/dev/null
  for i in $(seq 18); do RID=$(gh run list --repo $REPO --branch $PB --limit 5 --json databaseId,headSha --jq ".[]|select(.headSha==\"$CM\")|.databaseId" 2>/dev/null|head -1); [ -n "$RID" ] && break; sleep 10; done
  if [ -n "$RID" ]; then gh run watch $RID --repo $REPO --interval 10 >/dev/null 2>&1; U=$(gh run view $RID --repo $REPO --log | grep -vE '\[36;1m' | grep -oE 'PR_URL=https://github.com/\S+|already open: https://\S+' | tail -1); if [ -n "$U" ]; then echo "$(date -u +%H:%M) FILED $ID $U"; exit 0; else echo "$(date -u +%H:%M) run ended without a PR (GitHub error)"; fi; fi
  echo "$(date -u +%H:%M) retry $k: no run yet"
done
echo "GAVE_UP $ID"
