#!/bin/bash
# usage: prctl.sh comment|edit <upstream PR number> <body file>   (posts via the fork's pr-open workflow with PR_PAT)
set -e
MODE=$1; N=$2; BODY=$3
cd /home/user/wt-propen
git checkout -q pr-open/e689-edit
python3 -I -c 'import json,sys;json.dump({sys.argv[1]:int(sys.argv[2]),"head":"","title":"","body":open(sys.argv[3]).read()},open(".oma-pr/request.json","w"),ensure_ascii=False,indent=1)' "$MODE" "$N" "$BODY"
git add .oma-pr/request.json
git commit -q -m "open-pr: $MODE #$N

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_0163mJm5n72LwA4aNCS866AD"
SHA=$(git rev-parse HEAD)
for i in 1 2 3 4 5 6; do git -c push.negotiate=true push -q -f -u origin pr-open/e689-edit >/dev/null 2>&1 || true; git ls-remote origin refs/heads/pr-open/e689-edit | grep -q $SHA && break; sleep $((i*6)); done
cd /home/user/open-math-agents
until ID=$(gh run list --repo FarzanAhmedHossain/open-math-agents --branch pr-open/e689-edit --limit 3 --json databaseId,headSha --jq ".[]|select(.headSha==\"$SHA\")|.databaseId"|head -1); [ -n "$ID" ]; do sleep 8; done
gh run watch $ID --repo FarzanAhmedHossain/open-math-agents --interval 8 >/dev/null 2>&1 || true
gh run view $ID --repo FarzanAhmedHossain/open-math-agents --log | grep -oE 'PR_(COMMENTED|EDITED)=https\S+' | tail -1
