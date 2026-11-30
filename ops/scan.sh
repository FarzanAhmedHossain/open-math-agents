#!/bin/bash
# scan.sh <label> <ids file> : runs pr-scan on the fork, prints path of hits.json
L=$1; IDS=$(realpath "$2"); D=$(mktemp -d -p /tmp/claude-0/-home-user-open-math-agents/b7ebdd18-50a6-5394-a1a6-6d8d1f767e61/scratchpad/ops/scan); cd $D
git init -q && mkdir -p .github/workflows && cp /tmp/claude-0/-home-user-open-math-agents/b7ebdd18-50a6-5394-a1a6-6d8d1f767e61/scratchpad/ops/scan/pr-scan.yml .github/workflows/ && cp $IDS ids.txt
git add -A && git -c user.name=FarzanAhmedHossain -c user.email=FarzanAhmedHossain@users.noreply.github.com commit -qm "pr-scan $L

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_0163mJm5n72LwA4aNCS866AD"
URL=$(git -C /home/user/wt-batch remote get-url origin); SHA=$(git rev-parse HEAD)
git push -q -f "$URL" HEAD:refs/heads/scan/$L || exit 1
cd /home/user/open-math-agents; ID=""
for t in $(seq 60); do ID=$(gh run list --repo FarzanAhmedHossain/open-math-agents --branch scan/$L --limit 5 --json databaseId,headSha --jq ".[]|select(.headSha==\"$SHA\")|.databaseId"|head -1); [ -n "$ID" ] && break; sleep 10; done
[ -n "$ID" ] || { echo NO_RUN; exit 1; }
gh run watch $ID --repo FarzanAhmedHossain/open-math-agents --interval 15 >/dev/null 2>&1
gh run download $ID --repo FarzanAhmedHossain/open-math-agents -n hits -D $D/out && echo $D/out
