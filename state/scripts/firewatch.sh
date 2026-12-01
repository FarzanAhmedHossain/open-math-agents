#!/bin/bash
# firewatch.sh : every 2 min, file the held proof of any statement that has just landed on upstream main.
S=/tmp/claude-0/-home-user-open-math-agents/b7ebdd18-50a6-5394-a1a6-6d8d1f767e61/scratchpad/ops; R=/home/user/open-math-agents
while true; do
  git -C $R fetch -q up main 2>/dev/null
  for id in $(python3 -c "import json;print(' '.join(e['id'] for e in json.load(open('$S/held.json'))))"); do
    [ -n "$(git -C $R ls-tree up/main statements/$id.lean)" ] || continue
    [ -f $S/proofs/fired_$id ] && continue; touch $S/proofs/fired_$id
    echo "$(date -u +%H:%M) MERGED $id -> filing proof"
    bash $S/proofs/fileproof.sh $id > $S/proofs/log2_$id.txt 2>&1
    R1=$(grep -E 'FILED|FAIL|NO_RUN' $S/proofs/log2_$id.txt); echo "$(date -u +%H:%M) $R1"
    echo "$R1" | grep -q '^FILED' && python3 -c "import json;p='$S/held.json';h=json.load(open(p));json.dump([e for e in h if e['id']!='$id'],open(p,'w'),indent=1)"
  done
  sleep 120
done
