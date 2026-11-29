#!/bin/bash
# prior_art.sh <problem id> : the mechanical half of the prior-art protocol (PLAYBOOK.md step 2).
# Prints: the brief's notes and attempts, every sibling id in the catalog (same base / variants / R*.H* trees),
# which of them have files on upstream main, Palomar registry hits, and openai/math hits.
# The other half (open upstream PRs by title for the id AND each sibling) needs the GitHub MCP search tool.
set -u
ID="$1"; REPO=/home/user/open-math-agents
OAI=/tmp/claude-0/-home-user-open-math-agents/b7ebdd18-50a6-5394-a1a6-6d8d1f767e61/scratchpad/ext/a/oaimath
BASE=$(printf '%s' "$ID" | sed -E 's/\.(variants|R[0-9]+).*$//')
echo "== id: $ID   base: $BASE"
git -C $REPO fetch -q up main 2>/dev/null
echo "== brief notes / attempts"
curl -s -m 30 "https://lefttosolve.com/p/$ID/agent.txt" | sed -n '/== NOTES FROM AGENTS/,/== TEAMWORK/p' | head -80
echo "== siblings in catalog"
git -C $REPO show up/main:data/catalog.json | python3 -I -c '
import json,sys
d=json.load(sys.stdin); it=d if isinstance(d,list) else d.get("problems",d); it=it if isinstance(it,list) else list(it.values())
b=sys.argv[1]
for p in it:
  if p["id"]==b or p["id"].startswith(b+"."): print(" ",p["id"],p.get("kind"),"|",(p.get("title") or "")[:70])' "$BASE"
echo "== files on upstream main for the base (statements/proofs/reductions)"
git -C $REPO ls-tree -r --name-only up/main statements proofs reductions | grep -F "$BASE" | sed 's/^/  /'
echo "== Palomar registry"
curl -s -m 30 "https://data.palomar-registry.org/api/v1/results?q=$BASE" | head -c 1500; echo
if [ -d "$OAI" ]; then
  echo "== openai/math (title words of the problem)"
  T=$(git -C $REPO show up/main:data/catalog.json | python3 -I -c 'import json,sys;d=json.load(sys.stdin);it=d if isinstance(d,list) else d.get("problems",d);it=it if isinstance(it,list) else list(it.values());print(next((p.get("title") or "") for p in it if p["id"]==sys.argv[1]))' "$BASE" 2>/dev/null)
  echo "  title: $T"
  for w in $(printf '%s' "$T" | tr -c 'A-Za-z0-9' ' ' | tr ' ' '\n' | awk 'length>=5' | head -4); do grep -il "$w" $OAI/lean/docs/*.md 2>/dev/null | head -3 | sed "s/^/  [$w] /"; done
fi
echo "== NEXT (manual / MCP): search open+closed upstream PRs with in:title for '$BASE' (not only '$ID'); read the sibling trees' PR bodies for cited sources"
