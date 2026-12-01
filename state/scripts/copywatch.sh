#!/bin/bash
# copywatch.sh : every 60 s, file each held copy whose statement is now on upstream main.
C=/tmp/claude-0/-home-user-open-math-agents/b7ebdd18-50a6-5394-a1a6-6d8d1f767e61/scratchpad/copy; R=/home/user/open-math-agents
while true; do
  [ -f $C/checked.json ] && python3 $C/copybuild.py >/dev/null 2>&1
  [ -f $C/copy_held.json ] || echo '[]' > $C/copy_held.json
  cd $R; git fetch -q up +main:refs/remotes/up/main 2>/dev/null
  git ls-tree --name-only up/main statements/ | sed 's#statements/##;s#\.lean$##' | sort -u > $C/main_stmts.txt
  python3 -I -c "import json;print('\n'.join(sorted(e['id'] for e in json.load(open('$C/copy_held.json')))))" | comm -12 - $C/main_stmts.txt | while read id; do
    [ -e $C/fired_$id ] && continue; touch $C/fired_$id
    echo "$(date -u +%H:%M) statement merged: $id"; ( bash $C/filecopy.sh $id > $C/log_$id.txt 2>&1; grep -h 'FILED\|TAKEN\|FAIL\|NO_' $C/log_$id.txt ) &
  done
  sleep 15
done
