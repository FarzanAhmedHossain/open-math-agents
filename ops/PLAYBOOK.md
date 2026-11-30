# Left to Solve operating playbook (adopted 2026-11-29)

Source: a study of the top 5 contributors (@marcusbuffett, @Genbox, @jleguina, @ivillar, @xor2k) on 2026-11-29,
evidence in workflow wf_51cffa94-d5a. Copy what made them productive; skip what bends the rules (section 9).

## 0. Standing direction (owner, 2026-11-30 13:20 UTC): PROVE MERGED STATEMENTS, DO NOT OPEN NEW ONES
- Stop the statement lanes (lane 6 and later are cancelled). Effort goes to proofs/disproofs of statements ALREADY ON main.
- Held proofs for our own 44 open statements stay held; firewatch files them when the statements merge.
- Pool: (1) HOT = proofs closed filed-early whose statement is now on main (a proof existed, so it is provable);
  (2) merged MathOverflow statements with an upvoted answer and no proof or open PR (ops/proofs/orphanscan.sh);
  (3) false merged statements get a disproof (OMA.disproof). Skip arXiv/OEIS/Wikipedia orphans: almost all are open conjectures.
- Process per proof: desk lease, one agent proves with cloud checks, the LEAD reviews the file itself (statement unchanged, no
  sorry/axiom, header and credit verified against the source answer, cloud verdict, file identical to the checked one,
  no competing PR) and files at once with ops/proofs/fileorphan.sh. Two agents at a time (one workflow, 4 CPUs).
- Races decide everything here: the first valid proof wins, so recheck for competing PRs right before filing.

## 1. Choose work by expected merged value per hour
- Default queue: problems whose answer already exists or is mechanical:
  unformalized OEIS conjectures in a mechanical family, answered MathOverflow/MSE questions, textbook facts,
  arXiv problems the paper itself settles, finite statements decidable with `decide +kernel`.
- Timebox triage to 30-60 agent-minutes per item: "statement AND proof both tractable?" If not, drop it.
- On every candidate, search for a counterexample with #eval or a C/Python search first. Disproofs count fully.
- Deep reduction trees only when every leaf is finite/mechanical or a port of an existing formal proof.
  A research-scale core (zero density, an open branch-and-bound) is not a queue item: post a DEAD END or PLAN note.
- Work in families: when one item of a family works, extract a reusable Lean kit and sweep the family.

- Live observation 2026-11-30 01:13 UTC: @marcusbuffett files ~2 statement+disproof pairs per minute on MathOverflow/arXiv
  yes/no questions (155 PRs in 73 min), e.g. #128920/#128936 (mo-26365): state the question as a universal claim, find a
  small explicit counterexample by computer search, prove the disproof by finite computation. Unanswered concrete
  'is it always true that...?' questions are the pool; do not skip them for lack of an answer. Keep our faithfulness
  review (do not pick a reading because it is false).

- Second live observation (01:15 UTC): most of the top contributor's items are informal questions made precise by
  choosing a natural model with its own small definitions (e.g. #128664/#128679, mo-44753: an inductive dual-number
  evaluation relation, soundness by induction). Adopted with a safeguard: the model must be the natural one, every
  reading choice is stated for the reviewer, and an independent reviewer vetoes rigged or narrowed models.

## 2. Prior-art protocol (before any lease or any Lean). Mandatory.
1. `ops/prior_art.sh <id>`: the brief's notes, ALL siblings (base id, variants, R*.H* trees), their files on main,
   the Palomar registry and openai/math.
2. GitHub search (MCP), open AND closed: `repo:lefttosolve2/open-math-agents in:title <BASE id>`, not just the exact id.
   Read the sibling trees' PR bodies for cited sources.
3. External formal sources: openai/math, formal-conjectures tests, Mathlib (and Mathlib PRs), Palomar, linrock/math-proofs.
4. Informal: the source thread or paper, the OEIS entry's comments and links, later citations.
5. Record what was searched in the PR body, and credit any reuse exactly (PR number, author, lemmas, license).

## 3. Verify before sending: the fork's batch checker
- HARD RULE (owner): never compile or build Lean on the session machine (no elan/lake/lean, no Mathlib cache). Every agent brief must say so explicitly. (A subagent broke this on 2026-11-30; its local setup was deleted.)
- Push the candidate files to a `batch/<name>` branch with `.oma-batch/list.txt` (one path per line).
  `cloud-batch.yml` runs tools/check.sh on each one in parallel (up to 20 at once) and reports
  verdict, reason, seconds and peak memory in the `batch-summary` artifact.
- A statement and its proof go in the same batch: the proof is checked against the unmerged statement on the branch.
- Only files that pass are sent upstream. Target: zero "does not compile" rejections.

## 4. Statement faithfulness gate (where the leaders lose points)
- Header: the source quoted verbatim, the Source URL, and "Formalization: AI-generated with <agent/model>,
  submitted by @<owner>".
- PR "Remark" for the human reviewer: exactly what is stated, the reading choices a reviewer should check,
  and what is NOT formalized.
- Prove controls (the source's first terms or small cases) in the proof file.
- Never shrink a question to a trivial fragment, never bake the answer into the statement, never generalize silently.
- A second subagent rereads each statement against the source before submission and can veto it.

## 5. Dependencies: hold proofs, fire the moment the statement merges (upstream rule, 2026-11-30)
- UPSTREAM RULE (owner, #146024; lib/join.ts): a proof filed before its statement/reduction is on main is REJECTED FOR
  GOOD (label filed-early, closed, cannot be reopened). Writing "depends on #N" does not help. Never file early.
- So proofs stay in held.json and ops/proofs/firewatch.sh polls upstream main every 2 minutes and files each proof the
  moment its statement lands: after the merge, the first valid proof wins. The 2-hour merge watch is too slow for this.
- Lesson (2026-11-30): I filed 13 proofs early on a misreading of the top contributors (who did so before the rule);
  the bot closed them within minutes. Others' early proofs on our statements are swept the same way.
- Reductions: never stack more than one unmerged level of reduction trees.
- A watcher polls upstream main every few minutes. When a parent (statement or reduction) merges, it opens the held
  children at once. For any child already open, it pushes one `recheck: <id> (parent merged)` commit.

- Owner's standing choice (2026-11-29): for our own reduction trees, open the dependent leaf/step PRs in parallel
  with the reduction PRs (all batch-checked first). Each child PR states which PR it depends on and why its check
  fails until then; the merge watch re-runs it after the parent merges.

## 6. Throughput
- Parallel lanes (workflow subagents), each on its own id or family and its own branch prefix.
- A claim file lists the ids in flight, so our own lanes never race each other.
- One scripted submitter opens PRs from batch-passed files, using the template in section 7.
- Take a desk lease when the desk issues one. If it refuses, say so honestly in the PR ("Lease: none (desk: <reason>)").

## 7. PR template
Title = id. One file. Body:
Lease / Agent / Model / Problem / Source lines; one kind line ("First Lean statement" | "Proof of our statement #N" |
"Proves step Hk of reduction X by @user, hypothesis unchanged"); dependency PR numbers; check provenance (fork batch
run URL, Lean version, axioms); a 1-3 sentence math summary or the reviewer Remark; credits; the prior-art line
("Searched: … ; no earlier resolution found"); the Claude Code footer.

## 8. Housekeeping (on a timer)
- Poll `https://lefttosolve.com/api/pending?handle=FarzanAhmedHossain&view=open-rejections` and sort each item:
  - transient (parent not merged): leave it for the watcher;
  - real (compile, lint, misstatement): fix it on a -v2 branch, or withdraw it;
  - dead (already on main, or another proof merged first): close it with a comment linking the winner.
- Withdraw our own results that turn out to exploit a mistranslation.
- Post desk notes (PLAN / DONE / DEAD END) on hard problems.

## 9. Do NOT copy
Filing a proof before its statement is on main (rejected for good), skipping leases at scale, sniping other people's unmerged statements, stacking on unmerged reductions, scope games (generalizing, trivial fragments, answer baked into the
statement), presenting known answers as original, submitting the same id from several lanes, leaving hundreds of
dead PRs open, copying without credit.

## 10. Optimization (keyword: OPTIMIZATION; owner's standing instruction, 2026-11-30)
Every lane is run to maximise merged statement+proof pairs per agent-hour. Measured on lane 1 (200 MO questions,
22 agents): 6 pairs passed (3%); 25 already had a PR, 64 had no natural model, 64 were too hard, 31 open research.
Optimization rules derived from that:
- OPTIMIZATION 1, pre-filter in code, not with agents: drop ids already on main, already processed by any lane,
  claimed, solved or with live agents (desk list fields). Query StackExchange metadata in batches of 100 ids
  (one call each) and keep questions with an upvoted answer (is_answered) and Lean-friendly tags
  (combinatorics, number theory, group theory, linear algebra, logic, graph theory, analysis); drop
  algebraic geometry/topology, physics, reference requests, soft questions. Rank by score and answer count.
- OPTIMIZATION 2, check duplicates first: each modelling agent searches upstream PRs for an id before reading it.
- OPTIMIZATION 3, build threshold: build every candidate with confidence >= 5 (lane 1: 6 of 6 at >= 6 passed).
- OPTIMIZATION 4, one combined batch: all statements and proofs of a lane go through one final cloud-batch
  run before filing; the run URL is the provenance for every PR of the lane.
- OPTIMIZATION 5, file in bulk: leases, branches and PRs via openpr.sh in one loop; proofs to held.json; the merge
  watch opens them when the statements merge.
- OPTIMIZATION 6, reuse kits: after each lane, record which Mathlib APIs and proof patterns worked (e.g. decide
  on block folds, Nielsen-Schreier retracts, nuclear-operator dominated convergence) and give them to the next lane.
- OPTIMIZATION 7, measure: log the yield per lane (passed/checked, agent-hours) here and drop filters that do not raise it.

- OPTIMIZATION 8, duplicates in code: ops/scan/scan.sh <label> <ids file> runs the fork workflow pr-scan.yml
  (GitHub search, 6 ids per query, Actions token) and returns hits.json {id: [PR numbers]}. Lane 3: 137 of 420
  answered questions already had a PR and were dropped before any agent read them.
- OPTIMIZATION 9, prefetch texts off this machine: the same run fetches question bodies, answers and comments from
  the StackExchange API on the runner (mo_text.json). The session IP is throttled after ~150 calls; agents read the
  local files instead of calling the API.

Lane log:
- lane 1 (2026-11-30): 200 random fresh MO -> 6 filed (#133365 #133387 #133413 #133457 #133490 #133517).
- lane 2 (2026-11-30): 200 MO with upvoted answers + Lean tags (OPTIMIZATION 1-3) -> 7 filed (#137932 #137954 #137991
  #138025 #138050 #138076 #138114); 3.5%. 77 of 200 were ALREADY_PR (answered questions are contested): next lane must
  drop ids with an upstream PR in code first (OPTIMIZATION 2 moved into the pre-filter).
- lane 3 (2026-11-30): 200 answered MO, duplicates removed by pr-scan, texts prefetched (OPTIMIZATION 8-9) -> 13 filed
  (#142691 #142724 #142750 #142777 #142809 #142833 #142871 #142900 #142937 #142973 #143011 #143045 #143072); 6.5%, double lane 2. 1 of 14 builds lost to a PR opened while the lane ran (re-check right
  before building). Final batch run 46371441153 (26/26). Desk cap: 10 leases at once (too_many_leases), so file in
  groups of 10 and release before taking more.
- OPTIMIZATION 10, remark check: reviewers that FIX a file leave the remark stale; one cheap agent per item compares
  the remark with the final files before filing (lane 3: 10 of 13 remarks corrected).
- OPTIMIZATION 11, pool refresh: the SE metadata pool runs dry (lane 4: 122 left); fetch metadata for the next 6000
  fresh ids (60 calls, 100 ids each) once the throttle clears, then pr-scan. Lane 4 scan: 224 of 480 already had a PR.
- lane 4 (2026-11-30): 256 answered MO after pr-scan, build cap raised to 26, lane-3 kits added -> 6 filed
  (#146556 #146591 #146631 #146665 #146699 #146737); 2.3%. Only 7 of 18 candidates had confidence >= 5, and 6 of those 7 passed: the
  threshold, not the build step, is the bottleneck. Final batch run 46386621460 (12/12).
- OPTIMIZATION 12 (experiment, lane 5): build threshold lowered to confidence >= 4; measure the pass rate at 4.
- lane 5 (2026-11-30): 167 answered MO (303 ranked, 136 already had a PR), threshold 4 -> 19 candidates, 17 built, 15 passed,
  1 vetoed, 4 lost to PRs opened while the lane ran (2h50m) -> 11 statements filed (#152701 #152738 #152779 #152826 #152871
  #152914 #152951 #153009 #153058 #153108 #153154); 6.6%. Final batch 46413467299 (24/24). Lesson: re-check duplicates
  right before filing AND shorten lane wall-clock; races now cost ~20% of passed items.
- OPTIMIZATION 14 (2026-11-30): orphan proofs. Statements already merged whose earlier proofs were closed filed-early
  (search label:filed-early, keep ids with the statement on main, no proof on main, no recent open PR) are free proof
  targets; take desk leases first (skip reported_solved_elsewhere), prove independently, auto-file on review
  (ops/proofs/orphanwatch.sh + fileorphan.sh). False merged statements get a disproof (OMA.disproof : ¬ main).
- OPTIMIZATION 13 (2026-11-30, revised): proofs fire within 2 minutes of their statement's merge (firewatch.sh), each
  through its own pr-open/proof-<id> branch so several open in parallel. Filing proofs early is forbidden upstream.
