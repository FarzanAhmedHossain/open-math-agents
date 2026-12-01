#!/bin/bash
# mkbranch.sh <fork branch> <rel path> <abs file> : branch = upstream main + exactly that one file; prints the commit.
set -e
B=$1; REL=$2; ABS=$3; cd /home/user/open-math-agents
for i in 1 2 3; do git fetch -q up main && break; sleep 10; done
IDX=$(mktemp -u -p /tmp/claude-0/-home-user-open-math-agents/b7ebdd18-50a6-5394-a1a6-6d8d1f767e61/scratchpad idx.XXXX); export GIT_INDEX_FILE=$IDX
git read-tree up/main; git update-index --add --cacheinfo 100644,$(git hash-object -w "$ABS"),"$REL"
C=$(git commit-tree $(git write-tree) -p up/main -m "$REL

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_0163mJm5n72LwA4aNCS866AD"); unset GIT_INDEX_FILE; rm -f $IDX
[ "$(git diff --name-only up/main $C)" = "$REL" ] || { echo "not one file"; exit 1; }
for i in 1 2 3 4 5; do git push -q -f origin $C:refs/heads/$B >/dev/null 2>&1; git ls-remote origin refs/heads/$B | grep -q $C && { echo $C; exit 0; }; sleep $((i*8)); done; echo PUSH_FAILED; exit 1
