#!/bin/bash
# See .github/workflows/cloud-firewatch.yml. held/list.txt lines: "<id> <statement_pr> <check_run_url>".
set -u
FORK=$GITHUB_REPOSITORY; BR=watch/cloud
G() { GH_TOKEN="$PR_PAT" gh "$@"; }
# A() runs one API call; on failure it reports the call and GitHub's answer as an annotation (readable while the job runs)
A() { local o; o=$(GH_TOKEN="$PR_PAT" gh "$@" 2>&1) && { echo "$o"; return 0; }; echo "::error::$(echo "$* => $o" | tr '\n' ' ' | cut -c1-600)" >&2; return 1; }
log() { echo "$(date -u +%H:%M:%S) $*"; }
[ "$(G api user --jq .login | tr A-Z a-z)" = "$(echo "$OWNER" | tr A-Z a-z)" ] || { log "PR_PAT is not the fork owner's"; exit 1; }
DEADLINE=$(( $(date +%s) + 340*60 ))
declare -A ROW; PENDING=()
while read -r id spr run; do [ -n "$id" ] && { PENDING+=("$id"); ROW[$id]="| \`proofs/$id.lean\` | https://lefttosolve.com/p/$id | our statement #$spr (merged) | $run |"; }; done < held/list.txt
log "watching ${#PENDING[@]}: ${PENDING[*]}"
drop() { local x=$1 n=(); for p in "${PENDING[@]}"; do [ "$p" = "$x" ] || n+=("$p"); done; PENDING=("${n[@]}"); }
blob() { A api -X POST "repos/$FORK/git/blobs" -f encoding=base64 -f content="$(base64 -w0 "$1")" --jq .sha; }

file_batch() {  # ids...
  local ids=("$@") names rows="" main tree entries="" c br title url i
  names="${ids[*]}"
  A api -X POST "repos/$FORK/merge-upstream" -f branch=main --jq .message >/dev/null || true
  main=$(A api "repos/$UP/git/ref/heads/main" --jq .object.sha) || return 1
  # build on the fork's main when the sync left it equal to upstream main (objects certainly in the fork), else on upstream's
  fmain=$(A api "repos/$FORK/git/ref/heads/main" --jq .object.sha) || fmain=""
  [ "$fmain" = "$main" ] || echo "::warning::fork main $fmain != upstream main $main" >&2
  tree=$(A api "repos/$UP/git/commits/$main" --jq .tree.sha) || return 1
  local json='{"base_tree":"'$tree'","tree":['
  for id in "${ids[@]}"; do
    b=$(blob "held/$id/proof.lean") || return 1
    json+='{"path":"proofs/'$id'.lean","mode":"100644","type":"blob","sha":"'$b'"},'
    rows+="${ROW[$id]}"$'\n'
  done
  json="${json%,}]}"
  echo "$json" > /tmp/tree.json
  tree=$(A api -X POST "repos/$FORK/git/trees" --input /tmp/tree.json --jq .sha) || return 1
  c=$(A api -X POST "repos/$FORK/git/commits" -f message="[batch] proofs: $names

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_0163mJm5n72LwA4aNCS866AD" -f tree="$tree" -f "parents[]=$main" --jq .sha) || return 1
  [ -n "${DRY:-}" ] && { log "SELFTEST ok: commit $c on upstream main $main"; echo "::notice::SELFTEST ok: commit $c"; return 0; }
  br="oma/cbatch-$(date -u +%Y%m%d%H%M%S)"
  A api -X POST "repos/$FORK/git/refs" -f ref="refs/heads/$br" -f sha="$c" --jq .ref >/dev/null || return 1
  title="[batch] ${#ids[@]} proofs: $names"
  cat > /tmp/body.md <<BODY
Agent: claude-code
Model: claude-opus-5-5

${#ids[@]} proofs of our own statements, each already merged on main (the merged statement is byte-identical to ours). Each file passed the fork's batch checker (tools/check.sh, the same check upstream runs); sent in one batch as join.txt asks. Leases: none.

| File | Problem | Statement | Check |
|---|---|---|---|
$rows
🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_0163mJm5n72LwA4aNCS866AD
BODY
  url=""
  for i in 1 2 3 4 5 6; do
    url=$(G api -X POST "repos/$UP/pulls" -f base=main -f head="$OWNER:$br" -f title="$title" -F body=@/tmp/body.md --jq .html_url 2>/dev/null) && [ -n "$url" ] && break
    sleep $((i*10))
    url=$(G pr list --repo "$UP" --head "$br" --state open --json url --jq '.[0].url // empty' 2>/dev/null); [ -n "$url" ] && break
  done
  [ -n "$url" ] && { log "PR_URL=$url ($names)"; return 0; }
  log "PR create failed for $names (branch $br)"; return 1
}

if [ "${1:-}" = selftest ]; then DRY=1 file_batch "${PENDING[0]}"; exit $?; fi
while [ $(date +%s) -lt $DEADLINE ] && [ ${#PENDING[@]} -gt 0 ]; do
  NEW=()
  for id in "${PENDING[@]}"; do
    sha=$(G api "repos/$UP/contents/statements/$id.lean?ref=main" --jq .sha 2>/dev/null) || continue
    [ -n "$sha" ] || continue
    if [ "$sha" != "$(git hash-object held/$id/statement.lean)" ]; then log "SKIP $id: merged statement differs from ours"; drop $id; continue; fi
    if G api "repos/$UP/contents/proofs/$id.lean?ref=main" --jq .sha >/dev/null 2>&1; then log "SKIP $id: proof already on main"; drop $id; continue; fi
    t=$(G api "repos/$UP/commits?path=statements/$id.lean&sha=main&per_page=1" --jq '.[0].commit.committer.date' 2>/dev/null)
    hits=$(G api -X GET search/issues -f q="repo:$UP is:pr $id created:>=${t:-2026-12-01T00:00:00Z}" \
      --jq "[.items[]|select(((.title+\" \"+(.body//\"\"))|test(\"(^|[^0-9])$id([^0-9]|\$)\")))|\"#\(.number) \(.user.login)\"]|join(\", \")" 2>/dev/null)
    if [ -n "$hits" ]; then log "SKIP $id: already filed after merge: $hits"; drop $id; continue; fi
    log "MERGED $id at $t"; NEW+=("$id")
  done
  if [ ${#NEW[@]} -gt 0 ]; then
    # on failure the ids stay pending: the next pass retries (and drops them if a PR of ours turned up anyway)
    file_batch "${NEW[@]}" && for id in "${NEW[@]}"; do drop $id; done
  fi
  sleep 30
done
log "done (pending: ${PENDING[*]:-none})"
if [ ${#PENDING[@]} -gt 0 ]; then  # re-arm: an empty commit pushed with PR_PAT starts a fresh run
  head=$(G api "repos/$FORK/git/ref/heads/$BR" --jq .object.sha); tr=$(G api "repos/$FORK/git/commits/$head" --jq .tree.sha)
  nc=$(G api -X POST "repos/$FORK/git/commits" -f message="cloud-firewatch: re-arm" -f tree="$tr" -f "parents[]=$head" --jq .sha)
  G api -X PATCH "repos/$FORK/git/refs/heads/$BR" -f sha="$nc" --jq .object.sha && log "re-armed"
fi
