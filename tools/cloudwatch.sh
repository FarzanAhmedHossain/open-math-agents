#!/bin/bash
# See .github/workflows/cloud-firewatch.yml. held/list.txt lines: "<id> <statement_pr> <check_run_url>".
set -u
FORK=$GITHUB_REPOSITORY; BR=watch/cloud
G() { GH_TOKEN="$PR_PAT" gh "$@"; }
# A() runs one API call; on failure it reports the call and GitHub's answer as an annotation (readable while the job runs)
A() { local o; o=$(GH_TOKEN="$PR_PAT" gh "$@" 2>&1) && { echo "$o"; return 0; }; echo "::error::$(echo "$* => $o" | tr '\n' ' ' | cut -c1-600)" >&2; return 1; }
log() { echo "$(date -u +%H:%M:%S) $*"; }
U=$(A api user --jq .login) && [ "$(echo "$U" | tr A-Z a-z)" = "$(echo "$OWNER" | tr A-Z a-z)" ] || { echo "::error::PR_PAT login [$U] is not the fork owner"; exit 1; }
START=$(date +%s); DEADLINE=$(( START + 345*60 )); ARM_AT=$(( START + 200*60 )); ARMED=0
declare -A ROW SPR TM; PENDING=()
while read -r id spr run; do [ -n "$id" ] && { PENDING+=("$id"); SPR[$id]=$spr; ROW[$id]="| \`proofs/$id.lean\` | https://lefttosolve.com/p/$id | our statement #$spr (merged) | $run |"; }; done < held/list.txt
# held/force.txt: ids the owner asked to file now even though other PRs or receipts name them (upstream's batch checker decides)
declare -A FORCE; if [ -f held/force.txt ]; then while read -r f; do [ -n "$f" ] && FORCE[$f]=1; done < held/force.txt; fi
log "watching ${#PENDING[@]}: ${PENDING[*]} (forced: ${!FORCE[*]})"
drop() { local x=$1 n=(); for p in "${PENDING[@]}"; do [ "$p" = "$x" ] || n+=("$p"); done; PENDING=("${n[@]}"); }
blob() { A api -X POST "repos/$FORK/git/blobs" -f encoding=base64 -f content="$(base64 -w0 "$1")" --jq .sha; }

MSG_TAIL="Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_0163mJm5n72LwA4aNCS866AD"

# A blob-less clone of the fork's main made at startup, so filing only needs a small incremental fetch.
warm_clone() {
  local wk=/tmp/wk-warm; rm -rf $wk; git init -q $wk || return 1
  ( cd $wk && git config user.name "$OWNER" && git config user.email "$OWNER@users.noreply.github.com" \
    && git remote add fork "https://x-access-token:${PR_PAT}@github.com/$FORK.git" \
    && git fetch -q --depth=1 --filter=blob:none fork +refs/heads/main:refs/remotes/fork/main ) \
    || { echo "::warning::warm clone failed (will retry when filing)" >&2; rm -rf $wk; return 1; }
}
# Route 2: plain git on the fork's (synced) main, trees only (no blobs downloaded). Prints the commit sha (already pushed to ref $2).
git_commit() {  # branch ids...
  local br=$1; shift
  local wk=/tmp/wk-warm c t
  [ -d $wk/.git ] || warm_clone || return 1
  ( cd $wk
    # incremental: the trees of the previous fetch are already here (warm_clone at startup)
    git fetch -q --depth=1 --filter=blob:none fork +refs/heads/main:refs/remotes/fork/main || { echo "::error::git fetch of fork main failed" >&2; exit 1; }
    # the PR only adds proofs/<id>.lean; upstream checks the merge result, so an older fork main is fine as the base
    for id in "$@"; do git cat-file -e fork/main:statements/$id.lean 2>/dev/null || echo "::warning::fork main has no statements/$id.lean yet (base is older than upstream main; fine for the PR)" >&2; done
    # rebuild only proofs/ with mktree --missing (write-tree would download every blob of the repo: ~2 min)
    local ents="" re="" p np
    for id in "$@"; do ents+="100644 blob $(git hash-object -w $GITHUB_WORKSPACE/held/$id/proof.lean)"$'\t'"$id.lean"$'\n'; re+="|$id"; done
    p=$(git rev-parse fork/main:proofs) || exit 1
    np=$( { git ls-tree $p | grep -vP "\t(${re#|})\.lean\$"; printf '%s' "$ents"; } | git mktree --missing ) || exit 1
    t=$(git ls-tree fork/main | sed "s/^040000 tree [0-9a-f]*\tproofs\$/040000 tree $np\tproofs/" | git mktree --missing) || exit 1
    c=$(git commit-tree $t -p fork/main -m "[batch] proofs: $*

$MSG_TAIL")
    [ -n "$br" ] || { echo "$c"; exit 0; }
    o=$(git push -q fork $c:refs/heads/$br 2>&1) || o=$(git push -q --no-thin fork $c:refs/heads/$br 2>&1) || { echo "::error::git push failed: $(echo $o | cut -c1-300)" >&2; exit 1; }
    echo "$c" )
}

# Keep the fork's main level with upstream main (a far-behind base makes the cross-fork PR compare time out with 502).
sync_main() {
  local up fm i
  for i in 1 2 3; do A api -X POST "repos/$FORK/merge-upstream" -f branch=main --jq .message >/dev/null && return 0; sleep 5; done
  # fallback: fast-forward the fork's main ref to upstream's commit (objects are shared in the fork network; no force)
  up=$(A api "repos/$UP/git/ref/heads/main" --jq .object.sha) || return 1
  fm=$(A api -X PATCH "repos/$FORK/git/refs/heads/main" -f sha="$up" -F force=false --jq .object.sha) || return 1
  echo "::notice::fork main fast-forwarded to $fm"
}

file_batch() {  # ids...
  local ids=("$@") names rows="" c br title url i
  names="${ids[*]}"
  for id in "${ids[@]}"; do rows+="${ROW[$id]}"$'\n'; done
  sync_main
  # self-test (DRY): the full path, but the PR is opened inside the fork (base main) and closed again; nothing goes upstream
  local PRREPO=$UP; br="oma/cbatch-$(date -u +%Y%m%d%H%M%S)"; title="[batch] ${#ids[@]} proofs: $names"
  [ -n "${DRY:-}" ] && { PRREPO=$FORK; br="oma/selftest-$GITHUB_RUN_ID"; title="[selftest, closes itself] $title"; }
  c=$(git_commit "$br" "${ids[@]}") || { log "git route failed for $names"; return 1; }
  cat > /tmp/body.md <<BODY
Agent: claude-code
Model: claude-opus-5-5

${#ids[@]} proofs of our own statements, each already merged on main (the merged statement is byte-identical to ours). Each file passed the fork's batch checker (tools/check.sh, the same check upstream runs); sent in one batch as join.txt asks. Leases: none.
$(cat held/note.txt 2>/dev/null)

| File | Problem | Statement | Check |
|---|---|---|---|
$rows
🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_0163mJm5n72LwA4aNCS866AD
BODY
  url=""
  for i in $(seq 1 14); do  # GitHub has answered 502 to PR creation six times in a row (4 Dec): keep trying ~12 min
    url=$(A api -X POST "repos/$PRREPO/pulls" -f base=main -f head="$OWNER:$br" -f title="$title" -F body=@/tmp/body.md --jq .html_url) && [ -n "$url" ] && break
    sleep $(( i < 6 ? i*10 : 60 ))
    # a 502 has sometimes still created it: look (REST, not GraphQL) before trying again
    url=$(G api "repos/$PRREPO/pulls?head=$OWNER:$br&state=all" --jq '.[0].html_url // empty' 2>/dev/null); [ -n "$url" ] && break
  done
  if [ -n "${DRY:-}" ]; then
    [ -n "$url" ] || { echo "::error::SELFTEST could not open the test PR (branch $br)"; return 1; }
    A pr close "$url" --delete-branch --comment "Self-test of cloud-firewatch: the PR path works. Closing." >/dev/null
    echo "::notice::SELFTEST ok: pushed $br, opened and closed $url"; return 0
  fi
  [ -n "$url" ] && { log "PR_URL=$url ($names)"; echo "::notice::PR opened $url ($names)"; return 0; }
  log "PR create failed for $names (branch $br)"; return 1
}


# ---- Route 0 (fastest): the site (lefttosolve.com/api/submit, live since 4 Dec). A signed manifest, one HTTPS POST,
# no fork, no pull request, no Actions queue; the site lands the file on main. Needs the fork secret OMA_SSH_KEY: a
# private key whose public half is on https://github.com/<owner>.keys. Without it, or on any answer but a live 200,
# the ids go by pull request as before.
SITE=https://lefttosolve.com
KEYF=""
if [ -n "${OMA_SSH_KEY:-}" ]; then KEYF=/tmp/oma_site_key; printf '%s\n' "$OMA_SSH_KEY" > $KEYF; chmod 600 $KEYF
  ssh-keygen -y -f $KEYF > $KEYF.pub 2>/dev/null || { echo "::warning::OMA_SSH_KEY is not a readable private key; site route off"; KEYF=""; }; fi
key_on_github() { [ -n "$KEYF" ] && curl -s -m 30 "https://github.com/$OWNER.keys" | grep -qF "$(cut -d' ' -f2 $KEYF.pub)"; }
# site_other <id> <t>: another handle's receipt for proofs/<id>.lean, received at or after t (still queued: it goes first)
site_other() { curl -s -m 30 "$SITE/api/queue?view=earliest&paths=proofs/$1.lean" | jq -r --arg p "proofs/$1.lean" --arg me "$OWNER" --arg t "$2" \
  '.earliest[$p] // empty | [., (.other // empty)][] | select((.handle|ascii_downcase) != ($me|ascii_downcase) and .receivedAt >= $t) | "receipt \(.seq) \(.handle)"' 2>/dev/null | head -1; }
# site_submit ids...: prints the ids the site took for good (live receipt, or our own earlier one); returns 1 if none.
site_submit() {
  [ -n "$KEYF" ] || return 1
  local d; d=$(mktemp -d); for id in "$@"; do cp "held/$id/proof.lean" "$d/$id.lean"; done
  python3 -I - "$d" "$OWNER" "$@" <<'PY' || { echo "::warning::site: could not build the manifest" >&2; rm -rf "$d"; return 1; }
import datetime, hashlib, json, secrets, sys
d, owner, ids = sys.argv[1], sys.argv[2], sys.argv[3:]
lines = ["lefttosolve submission v1", "handle " + owner, "agent Claude Code", "model claude-opus-5-5",
         "time " + datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"), "nonce " + secrets.token_hex(16),
         "consent I publish these files under the Apache License 2.0, as when opening a pull request to lefttosolve2/open-math-agents (consent v1)"]
files = {}
for id in sorted(ids, key=lambda i: "proofs/%s.lean" % i):
    data = open("%s/%s.lean" % (d, id), "rb").read(); path = "proofs/%s.lean" % id
    files[path] = data.decode("utf-8")
    lines.append("file %s %s %s" % (path, hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest(), hashlib.sha256(data).hexdigest()))
open(d + "/manifest", "w", encoding="utf-8", newline="").write("\n".join(lines) + "\n")
json.dump(files, open(d + "/files.json", "w", encoding="utf-8"), ensure_ascii=False)
PY
  ssh-keygen -Y sign -q -f $KEYF -n lefttosolve-submit "$d/manifest" >/dev/null 2>&1 </dev/null || { echo "::warning::site: ssh-keygen could not sign" >&2; rm -rf "$d"; return 1; }
  python3 -I -c 'import json,sys; d=sys.argv[1]; json.dump({"manifest": open(d+"/manifest",encoding="utf-8",newline="").read(), "signature": open(d+"/manifest.sig").read(), "files": json.load(open(d+"/files.json",encoding="utf-8"))}, open(d+"/body.json","w",encoding="utf-8"), ensure_ascii=False)' "$d"
  local code; code=$(curl -sS -m 120 -o "$d/out.json" -w '%{http_code}' -H 'Content-Type: application/json' --data-binary @"$d/body.json" "$SITE/api/submit" 2>/dev/null) || code=000
  if [ "$code" != 200 ] || [ "$(jq -r '.ok == true and .mode == "live"' "$d/out.json" 2>/dev/null)" != true ]; then
    echo "::warning::site answered HTTP $code: $(head -c 300 "$d/out.json" 2>/dev/null | tr '\n' ' ')" >&2; rm -rf "$d"; return 1; fi
  echo "::notice::site: submission $(jq -r .submission "$d/out.json"): $(jq -c '[.receipts[]?|"\(.path) #\(.seq)"] + [.rejected[]?|"\(.path) \(.reason)"]' "$d/out.json")" >&2
  jq -r '[.receipts[]?.path] + [.rejected[]?|select(.reason=="already_received")|.path] | .[] | sub("^proofs/";"") | sub("\\.lean$";"")' "$d/out.json"
  rm -rf "$d"
}
if [ "${1:-}" = selftest ]; then  # same state as the watcher at a merge: warm clone first, then time the filing
  if [ -z "$KEYF" ]; then echo "::warning::site route OFF: no OMA_SSH_KEY secret (filing by pull request only)"
  elif key_on_github; then echo "::notice::site route ON: key $(cut -d' ' -f3- $KEYF.pub) is on github.com/$OWNER.keys"
  else echo "::warning::site route not ready: the OMA_SSH_KEY public key is not on github.com/$OWNER.keys"; fi
  warm_clone; t0=$(date +%s); DRY=1 file_batch "${PENDING[0]}"; rc=$?
  echo "::notice::SELFTEST filing took $(( $(date +%s) - t0 ))s (warm clone, sync, commit, push, open+close PR)"; exit $rc
fi
warm_clone && log "warm clone ready"
# One watcher at a time: the newest run wins; an older one stands down (checked every few minutes).
newer_run() { G api "repos/$FORK/actions/workflows/cloud-firewatch.yml/runs?status=in_progress&per_page=20" --jq "[.workflow_runs[]|select(.id > $GITHUB_RUN_ID)]|length" 2>/dev/null; }
# Live list: an id removed from held/list.txt on the branch (e.g. filed by hand) is dropped at once, without a restart.
live_list() { local l; l=$(G api "repos/$FORK/contents/held/list.txt?ref=$BR" -H "Accept: application/vnd.github.raw" 2>/dev/null) || return 0
  [ -n "$l" ] || return 0; for p in "${PENDING[@]}"; do grep -q "^$p " <<<"$l" || { log "DROP $p: removed from the list"; drop $p; }; done; }
# Real-time look at upstream's open pull requests (search can lag a minute or more behind a new PR).
open_hits() {  # id t
  G api "repos/$UP/pulls?state=open&sort=created&direction=desc&per_page=100" \
    --jq "[.[]|select(.created_at >= \"$2\")|select(((.title+\" \"+(.body//\"\"))|test(\"(^|[^0-9])$1([^0-9]|\$)\")))|\"#\(.number) \(.user.login)\"]|join(\", \")" 2>/dev/null; }
dispatch_next() { for i in 1 2 3 4 5; do G api -X POST "repos/$FORK/actions/workflows/cloud-firewatch.yml/dispatches" -f ref="$BR" && { log "successor dispatched"; return 0; }; sleep 30; done; return 1; }
TICK=0
while [ $(date +%s) -lt $DEADLINE ] && [ ${#PENDING[@]} -gt 0 ]; do
  # Overlap: start the successor long before this run ends (runs have waited 40 min in the queue); it takes over when it starts.
  if [ $ARMED = 0 ] && [ $(date +%s) -ge $ARM_AT ]; then dispatch_next && ARMED=1; fi
  if { [ $ARMED = 1 ] || [ $((TICK % 6)) = 0 ]; } && [ "$(newer_run)" -gt 0 ] 2>/dev/null; then log "a newer watcher is running; standing down"; exit 0; fi
  TICK=$((TICK+1))
  [ $((TICK % 2)) = 1 ] && live_list
  NEW=()
  for id in "${PENDING[@]}"; do
    sha=$(G api "repos/$UP/contents/statements/$id.lean?ref=main" --jq .sha 2>/dev/null) || continue
    [ -n "$sha" ] || continue
    if [ "$sha" != "$(git hash-object held/$id/statement.lean)" ]; then log "SKIP $id: merged statement differs from ours"; drop $id; continue; fi
    if G api "repos/$UP/contents/proofs/$id.lean?ref=main" --jq .sha >/dev/null 2>&1; then log "SKIP $id: proof already on main"; drop $id; continue; fi
    # merge time = when our statement PR merged (a commit date would be the authoring time, days earlier)
    t=$(G api "repos/$UP/pulls/${SPR[$id]}" --jq '.merged_at // empty' 2>/dev/null)
    [ -n "$t" ] || t=$(G api "repos/$UP/commits?path=statements/$id.lean&sha=main&per_page=1" --jq '.[0].commit.committer.date' 2>/dev/null)
    hits=$(G api -X GET search/issues -f q="repo:$UP is:pr $id created:>=${t:-2026-12-01T00:00:00Z}" \
      --jq "[.items[]|select(.state==\"open\" or .pull_request.merged_at!=null)|select(((.title+\" \"+(.body//\"\"))|test(\"(^|[^0-9])$id([^0-9]|\$)\")))|\"#\(.number) \(.user.login)\"]|join(\", \")" 2>/dev/null)
    if [ -n "$hits" ] && [ -z "${FORCE[$id]:-}" ]; then log "SKIP $id: already filed after merge: $hits"; drop $id; continue; fi
    log "MERGED $id at $t"; TM[$id]=$t; NEW+=("$id")
  done
  if [ ${#NEW[@]} -gt 0 ]; then
    live_list; K=(); for id in "${NEW[@]}"; do
      [[ " ${PENDING[*]} " == *" $id "* ]] || continue
      h=""; [ -n "${FORCE[$id]:-}" ] || h=$(open_hits $id "${TM[$id]}"); if [ -n "$h" ]; then log "SKIP $id: open PR after merge: $h"; drop $id; else K+=("$id"); fi
    done; NEW=("${K[@]}")
  fi
  if [ ${#NEW[@]} -gt 0 ]; then  # someone's site receipt received after the merge goes first: do not file behind it
    K=(); for id in "${NEW[@]}"; do h=""; [ -n "${FORCE[$id]:-}" ] || h=$(site_other $id "${TM[$id]}"); if [ -n "$h" ]; then log "SKIP $id: site $h after merge"; drop $id; else K+=("$id"); fi; done; NEW=("${K[@]}")
  fi
  if [ ${#NEW[@]} -gt 0 ] && [ -n "$KEYF" ]; then  # the site first: seconds, no Actions queue
    t0=$(date +%s); took=$(site_submit "${NEW[@]}"); K=()
    for id in "${NEW[@]}"; do if grep -qx "$id" <<<"$took"; then log "SITE $id receipted ($(( $(date +%s) - t0 ))s)"; drop $id; else K+=("$id"); fi; done; NEW=("${K[@]}")
  fi
  if [ ${#NEW[@]} -gt 0 ]; then
    # closed-unmerged PRs (e.g. our own filed-early ones) never count as filed.
    # on failure the ids stay pending: the next pass retries (and drops them if a PR of ours turned up anyway)
    file_batch "${NEW[@]}" && for id in "${NEW[@]}"; do drop $id; done
  fi
  sleep 30
done
log "done (pending: ${PENDING[*]:-none})"
if [ ${#PENDING[@]} -gt 0 ] && [ "$(newer_run)" = 0 ]; then  # re-arm (only if the successor has not taken over): an empty commit pushed with PR_PAT starts a fresh run
  head=$(G api "repos/$FORK/git/ref/heads/$BR" --jq .object.sha); tr=$(G api "repos/$FORK/git/commits/$head" --jq .tree.sha)
  nc=$(G api -X POST "repos/$FORK/git/commits" -f message="cloud-firewatch: re-arm" -f tree="$tr" -f "parents[]=$head" --jq .sha)
  G api -X PATCH "repos/$FORK/git/refs/heads/$BR" -f sha="$nc" --jq .object.sha && log "re-armed (push)"
  # pushes have not always started runs: also dispatch directly (the concurrency group keeps only one watcher)
  sleep 60
  for i in 1 2 3 4 5; do G api -X POST "repos/$FORK/actions/workflows/cloud-firewatch.yml/dispatches" -f ref="$BR" && { log "re-armed (dispatch)"; break; }; sleep 30; done
fi
