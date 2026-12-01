#!/bin/bash
# batch_one.sh <label> <file>...   (files given as REL=ABS pairs: statements/x.lean=/abs/path)
# Pushes upstream main + cloud-batch.yml + the files to fork branch batch/<label>, waits for the run, prints verdicts and errors.
set -u
LBL=$1; shift; R=/home/user/open-math-agents; cd $R
IDX=$(mktemp -p /tmp/claude-0/-home-user-open-math-agents/b7ebdd18-50a6-5394-a1a6-6d8d1f767e61/scratchpad idx.XXXX); rm -f $IDX
export GIT_INDEX_FILE=$IDX
for i in 1 2 3; do git fetch -q up main && break; sleep 10; done
git read-tree up/main
add(){ git update-index --add --cacheinfo 100644,$(git hash-object -w "$2"),"$1"; }
add .github/workflows/cloud-batch.yml /tmp/claude-0/-home-user-open-math-agents/b7ebdd18-50a6-5394-a1a6-6d8d1f767e61/scratchpad/ops/cloud-batch.yml
LIST=$(mktemp); for p in "$@"; do case "$p" in +*) p=${p#+}; add "${p%%=*}" "${p#*=}"; continue;; esac; rel=${p%%=*}; abs=${p#*=}; add "$rel" "$abs"; echo "$rel" >> $LIST; done  # +REL=ABS: add to the tree only (not checked)
add .oma-batch/list.txt $LIST
# SIZE_CAP=<KiB> (evidence runs only): raise the lint size cap on the runner for this run
if [ -n "${SIZE_CAP:-}" ]; then CAPF=$(mktemp); echo "$SIZE_CAP" > $CAPF; add .oma-batch/size_cap_kib $CAPF; rm -f $CAPF; fi
C=$(git commit-tree $(git write-tree) -p up/main -m "batch: $LBL")
unset GIT_INDEX_FILE; rm -f $IDX $LIST
for i in 1 2 3 4 5 6; do git push -q -f origin $C:refs/heads/batch/$LBL >/dev/null 2>&1; git ls-remote origin refs/heads/batch/$LBL | grep -q $C && break; sleep $((i*8)); done
ID=""; for t in $(seq 90); do ID=$(gh run list --repo FarzanAhmedHossain/open-math-agents --branch batch/$LBL --limit 5 --json databaseId,headSha --jq ".[]|select(.headSha==\"$C\")|.databaseId"|head -1)
  [ -z "$ID" ] && ID=$(gh run list --repo FarzanAhmedHossain/open-math-agents --branch batch/$LBL --limit 5 --json databaseId,headSha,status --jq "[.[]|select(.status!=\"completed\")][0].databaseId // empty")
  [ -n "$ID" ] && break; sleep 10
  # GitHub sometimes drops push events: re-push an empty commit every 3 minutes
  if [ $((t % 18)) = 0 ] && [ "$(gh run list --repo FarzanAhmedHossain/open-math-agents --branch batch/$LBL --limit 1 --json databaseId --jq length)" = 0 ]; then C2=$(git commit-tree $C^{tree} -p $C -m retrigger); git push -q -f origin $C2:refs/heads/batch/$LBL >/dev/null 2>&1 && C=$C2; fi; done
[ -n "$ID" ] || { echo "NO_RUN"; exit 1; }
gh run watch $ID --repo FarzanAhmedHossain/open-math-agents --interval 20 >/dev/null 2>&1
echo "RUN https://github.com/FarzanAhmedHossain/open-math-agents/actions/runs/$ID"
gh run view $ID --repo FarzanAhmedHossain/open-math-agents --log 2>/dev/null | grep -vE '\[36;1m' | grep -E 'VERDICT:|BATCH:|: error|error:|FULLERR' | sed -E 's/^[^\t]*\t[^\t]*\t[0-9T:.Z-]+ //' | head -200
