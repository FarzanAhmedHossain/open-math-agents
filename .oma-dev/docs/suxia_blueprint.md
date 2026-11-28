# Su–Xia (arXiv:2610.11092) Lean blueprint — Section 2 and the path to the H1 Aut-moment step

All Lean statements live verbatim (with `sorry` proofs) in `/home/user/wt-sx/.oma-dev/H2Dev/SX*.lean`,
namespace `SuXia`. Those files are the source of truth for the exact statements; this document gives
the informal content, proof route, dependencies, size estimates and target module for each node.
Work packages: `scratchpad/sx/packages.json`.

## 0. Design decisions (faithfulness)
- **Root.** `IsRoot p G := IsPGroup p G ∧ frattini G ≤ center G ∧ ∀ x ∈ frattini G, x^p = 1`. This is the
  paper's Lemma 2.1 characterisation of γ₃^{(p)} = 1. γ^{(p)} is never defined, and the Lemma 2.1 bridge is optional (not on the H1 path).
- **Invariants.** d and s are given by the hypotheses `Nat.card (G ⧸ frattini G) = p^d` and `Nat.card (frattini G) = p^s`.
  Here frattini is Su–Xia's W = Φ(G). It is **not** H2Dev's `WQ` = γ₂/(γ₃γ₂^p).
- **Param p d s.** A structure holding a bilinear β with `alt : β v v = 0`, an arbitrary function π, and the unified rule
  `polar : π(v+w) = πv + πw + C(p,2)•β v w`. For odd p, π is additive (hence linear). For p = 2 it is the quadratic refinement.
  Adm says that span(β(V,V) ∪ π(V)) = ⊤.
- **Γ action.** `Gam p d s = (V ≃ₗ V) × (W ≃ₗ W)`. `act g y` is defined with proofs (no sorry); `stab y` is a Set and `SameOrbit` is ∃ g.
  An explicit `MulAction` instance is deliberately not fixed. P-count builds it locally from `act` if needed.
- **Presents p G y.** This says ∃ φ : G →* V surjective with kernel Φ, and ψ : Φ ≃* W, such that
  - ψ⁅x,x'⁆ = β(φx, φx');
  - ψ(x^p) = π(φx).
  The membership proofs are guarded hypotheses, so the definition needs no lemma, and SX-R1 makes it non-vacuous.
  Mathlib's commutator differs from the paper's by a sign. The sign lies in GL(W), so orbits and counts are unchanged.
- **Counting.** `rootClasses p d s` and `rootClassesOrd p m` are images under `Quotient.mk (isIsomorphicSetoid FiniteGrp.{0})`,
  matching `Erdos1160.g` and H2Dev.DataCount. B and R are defined as `ncard`. The Aut moment uses the H1 shape
  `Nat.card (Σ x : S, Fin t → MulAut (Quotient.out x.1))`.
- `H1Stmt` is the desk statement H1 verbatim, as a `Prop` in SXDefs.
- No free groups and no U_r (Lemma 2.2): lifting uses the diagonal-subgroup trick (sec2.md §11).

## 1. SXDefs (done, no sorry)
Definitions: Dd, IsRoot, Vsp, Wsp, Param, Adm, Gam, act, stab, SameOrbit, Presents, rootClasses, B, rootClassesOrd, R, lam, H1Stmt.

## 2. Node table
| id | informal (paper item) | Lean name / file | deps | est. lines | pkg |
|---|---|---|---|---|---|
| SX-R1 | every root has a parameter (§2.3) | exists_presents / SXRoot | Burnside.lean frattini_eq_pPhi, quot_frattini_elementary | 250 | P-root |
| SX-R2 | y_G ∈ P* (§2.3) | adm_of_presents | frattini_eq_pPhi | 80 | P-root |
| SX-R3 | transport along ≃* | presents_of_mulEquiv | – | 40 | P-root |
| SX-R4 | basis change acts by Γ | presents_act | – | 40 | P-root |
| SX-R5 | y_G well defined up to Γ (Lemma 2.3 / Prop 2.4) | sameOrbit_of_presents | – | 80 | P-root |
| SX-A1 | Aut G → Γ_{y} with fibres ≤ p^{ds} (Lemma 2.3) | exists_autHom / SXAutSeq | frattini_characteristic | 150 | P-aut |
| SX-A2 | kernel ↪ Hom(V,W) (Lemma 2.3) | ncard_ker_le | – | 120 | P-aut |
| SX-A3 | \|Aut G\| ≤ p^{ds}\|Γ_y\| (Lemma 2.3, used in Prop 8.5) | card_mulAut_le | A1 | 40 | P-aut |
| SX-L1 | same parameter ⇒ ≅ (Lemma 2.3 lifting) | nonempty_mulEquiv_of_presents / SXLift | Burnside closure_image_frattini_eq_top_iff; Rigidity diagSub template | 300 | P-lift |
| SX-L2 | same orbit ⇒ ≅ (Prop 2.4 injective half) | nonempty_mulEquiv_of_sameOrbit | L1 | 50 | P-lift |
| SX-P1..P5 | \|P\| ≤ p^{sD_d}, finiteness (§2.2) | SXParam | – | 150 | P-param |
| SX-N1..N5 | λ formula, Lemma 2.8 identity, exponent bound (Lemmas 2.6/2.8) | SXNum | – | 60 | P-num |
| SX-C1..C5 | finiteness, B ≤ p^{sD}, orbit–stabilizer Aut moment (eq. (19)), R split | SXCount | R*, A3, L2, P* | 350 | P-count |
| SX-S1 | E\|Γ_y\|^h ≤ 2^{O(m)} (Lemma 3.2(a), 3.3, 8.1 crude) | stab_moment / SXStab | P | 3000+ | P-stab |
| SX-M1 | roots-only Aut moment (Prop 8.5 restricted to roots) | roots_aut_moment / SXRoots | C3, S1, N4 | 400 | P-roots |

Lemma 2.1, Lemma 2.2, Lemma 2.6's lower bound, realization (the surjectivity of class ↦ orbit) and the exact equalities |P| = p^{sD}, |Aut| = p^{ds}|Stab| are **not** on the H1 path.
They are deferred to optional files SXLower and SXCocycle. Those files would use the central-extension (Fin d → ZMod p) × W with cocycle Σ_{i>j} a_i b_j β_ij + carries (sec2.md), and are not yet skeletoned.

## 3–10. Proof sketches
These are given per package in `packages.json` ("brief"), keyed by the sections above:
- §3 P-root
- §4 P-aut
- §5 P-lift
- §6 P-param
- §7 P-num
- §8 P-count
- §9 P-stab
- §10 P-roots

Key shared helper, which P-root and P-aut each prove privately to keep packages independent: the class-2 power identity (xy)^n = x^n y^n ⁅y,x⁆^{C(n,2)}.

## 11. Parallel schedule
- **Wave 1 (independent):** P-param, P-num, P-root, P-aut, P-lift, plus P-stab as a research track.
- **Wave 2:** P-count.
- **Wave 3:** P-roots.

## 12. From SX-M1 to H1 (open)
H1 also needs nonroot control, which is Su–Xia §§4–6: Props 3.5, 5.6 and 5.7 (cohomology, nuclei, descendant trees), about 20k–30k lines.
The alternative is Li–Qiao Lemma 15.5 plus |Aut N| ≤ a(N)·2^{d(n−d)}, using the (4/27)b² slack (sec8.md §2). Its exact statement must be checked before committing.
SX-M1's statement relies on the paper's constants; it is a target, not a verified fact.

## 13. Build note
Downstream files need SXDefs' olean. The helper `scratchpad/bin/leanolean MOD` was added: it is leanrun's lock with `lean --root=/home/user/wt-sx/.oma-dev -o …`.
It wrote oleans for all ten SX modules into formal-conjectures/.lake/build/lib/lean/H2Dev/.

## 14. Revision 2 (audit fixes, 2026-11-28) — supersedes §§2, 11 where they conflict
- **SX-S1 fixed (blocker).** `stab_moment (h e b) : ∃ C, ∀ d s, d ≤ e*s → s ≤ b*d → Σ_y |Γ_y|^h ≤ 2^{C(d+s+1)}|P|`. The old all-(d,s) form was false (s=0, or y=0 with s≤1). SX-M1 uses e=3, b=1. Small d on the strip has finitely many (d,s), absorbed in C (no d0 needed).
- **Off-strip route.** New SXGL: G1 |Γ| ≤ p^{d²+s²}, G2 2^{d²+s²} ≤ 16|Γ_{2}| (|GL_n(2)| ≥ 0.2887·2^{n²}; 12 is too tight since 0.2887² ≈ 1/11.997, so 16 is used), G3 |Γ_y| ≤ |Γ|, G4 trivial moment. SXNum gains N6 `exponent_t_le` (exact identity: LHS−RHS = −x²(m+x)/2 − (5+2t)mx/6 − (5/2+t)x², x=d−2m/3, C=(5+2t)²/24+1; python slack ≥2 for t≤20, m<400), N7a `offstrip_cubic` (deficit m³/300 if ¬(d≤3s ∧ s≤d); python min slack 1.07, m<500) and N7 `offstrip_exponent_le`. These are bounded checks, not proofs.
- **SX-M1 weakened** to the H1 slack factor 2^{8m²}. The sharp factor 2^{12m²} also follows from N6, but it is not needed. New intermediate nodes: M0a `autMoment_strip`, M0b `autMoment_trivial`, C6 `autMoment_ord_le_sum` (SXCount).
- **New Wave-0 SXClass2** (K1–K3: commutator bimultiplicativity and (xy)^n = x^n y^n ⁅y,x⁆^{C(n,2)}), imported by SXRoot, SXAutSeq and SXLift. This replaces the private copies mentioned in §11.
- **New SXAction** (P-action): act_one, act_mul, the MulAction instance (built from theorems, so no sorry sits in a definition), stab = stabilizer, orbit–stabilizer, SameOrbit ↔ orbit, and exists_mulEquiv_out.
- **P-lift** split into L1a/L1b/L1c in its brief (~500 lines). SXLift now imports SXRoot so that L2 uses presents_act.
- **SXCount:** `p` is now explicit (`variable (p)`).
- **Docstring fixes:** ncard_ker_le (identity on G/Φ only), exists_autHom (no hom claim), quad_le (x ≥ 0; true for x ≥ −1/3), the commutator-sign comment in SXDefs, and exponent_le (normalisation loss handled by G2).
- **Not done, with justification:**
  - S1a–S1d are briefed but not given Lean statements: exact sub-statements need a careful re-read of paper §3, which is the first task of the P-stab prover.
  - `card_mulAut_le_pow` was dropped, because off the strip |Γ_y| ≤ |Γ| (G3/G4) suffices.
  - A1 is not linked to A2 (A2 stays as a helper usable inside A1's proof).
  - The nonroot part is a placeholder package P-nonroot with no file.
- **Waves:** 0 class2; 1 param, num, gl, action, root, aut, lift; 2 stab (research), count; 3 roots; 4 nonroot (open). Module order: /home/user/wt-sx/.oma-dev/targets.txt.
