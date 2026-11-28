import H2Dev.SXParam
import H2Dev.SXGL

/-!
# SXStab: stabilizer moments on the central strip (Su–Xia Lemma 3.2(a), 3.3, Lemma 8.1 crude)

Package `P-stab` (research core). Blueprint §9 (SX-S1). Only valid on a strip `s ≍ d`:
off it (e.g. `s = 0`, or `y = 0` with `s ≤ 1`) the stabilizer of `y = 0` is all of `Γ` and the
moment is huge. Off-strip parameters are handled by `SXGL.stab_moment_trivial` + SX-N7.

Decomposition (proved here unless marked `sorry`):
* `stab_pow_sum_eq` (S1b, Burnside/Lemma 3.3 first half): `Σ_y |Γ_y|^h = Σ_{g ∈ Γ^h} #Fix(g)`.
* `card_commonFix_le` : `#Fix(g) ≤ fixCard (g i)` for each coordinate.
* `fixCard_far` (S1a+S1c, sorry; Lemma 3.2(a) plus the `π`-fibre reduction): pairs far from the
  identity fix few parameters.
* `card_nearId_le` (S1d, sorry): `|B_K| ≤ 2^{2K(d+s)}`.
* `stab_moment` : assembled from the above (Lemma 3.3 second half, with `B = B_K`, and the loss
  `|B_K|^h ≤ 2^{2Kh(d+s)}` absorbed in `2^{C(d+s+1)}`, so Lemma 3.2(b) is not needed).
-/

namespace SuXia

open scoped Classical

/-- Number of parameters fixed by `g`. -/
noncomputable def fixCard {d s : ℕ} (g : Gam 2 d s) : ℕ :=
  Nat.card {y : Param 2 d s // act g y = y}

/-- `B_K` at `q = 2`: `rank(P - I) ≤ K` and `rank(Q - I) ≤ K`. -/
def nearId (K : ℕ) {d s : ℕ} (g : Gam 2 d s) : Prop :=
  Module.finrank (ZMod 2) (LinearMap.range
      ((g.1 : Vsp 2 d →ₗ[ZMod 2] Vsp 2 d) - LinearMap.id)) ≤ K ∧
  Module.finrank (ZMod 2) (LinearMap.range
      ((g.2 : Wsp 2 s →ₗ[ZMod 2] Wsp 2 s) - LinearMap.id)) ≤ K

/-- S1a + S1c (Su–Xia Lemma 3.2(a) at `q = 2`, transported to `P = (β, π)`), **sorry**.
For every `T` there are `K, n₀` such that on the strip, for `d ≥ n₀`, every `g ∉ B_K`
satisfies `#Fix_P(g) · 2^{T d²} ≤ |P|`.
Proof route: (i) `|P| = 2^{ds}·|X|` with `X` = alternating `β`'s and the `π`-fibres are
`Hom(V,W)`-torsors, so `#Fix_P(g) ≤ 2^{ds}·#Fix_X(g)`; (ii) `Fix_X(g)` is a subspace of
codimension `η(g) = rank(Λ²P⁻ᵀ ⊗ Q − I)`; (iii) Lemma 3.2(a): `η(g) ≥ T d²` off `B_K`
(cyclic-decomposition case analysis, paper p. 10). -/
theorem fixCard_far (e b T : ℕ) : ∃ K n₀ : ℕ, ∀ d s : ℕ, d ≤ e * s → s ≤ b * d → n₀ ≤ d →
    ∀ g : Gam 2 d s, ¬ nearId K g → fixCard g * 2 ^ (T * d ^ 2) ≤ Nat.card (Param 2 d s) := by
  sorry

/-- S1d, **sorry**: `|B_K| ≤ 2^{2K(d+s)}` (a rank-`≤ K` endomorphism factors through `F₂^K`). -/
theorem card_nearId_le (K d s : ℕ) :
    Nat.card {g : Gam 2 d s // nearId K g} ≤ 2 ^ (2 * K * (d + s)) := by
  sorry

section
variable {d s : ℕ}

noncomputable instance instFintypeParam2 : Fintype (Param 2 d s) :=
  haveI := finite_param (p := 2) d s; Fintype.ofFinite _
noncomputable instance instFintypeGam2 : Fintype (Gam 2 d s) :=
  haveI := finite_gam (p := 2) d s; Fintype.ofFinite _

/-- S1b (Burnside-type expansion, Lemma 3.3). -/
theorem stab_pow_sum_eq (h : ℕ) :
    ∑ᶠ y : Param 2 d s, Nat.card (stab y) ^ h =
      ∑ g : Fin h → Gam 2 d s, Nat.card {y : Param 2 d s // ∀ i, act (g i) y = y} := by
  rw [finsum_eq_sum_of_fintype]
  have h1 : ∀ y : Param 2 d s, Nat.card (stab y) ^ h =
      ∑ g : Fin h → Gam 2 d s, if (∀ i, act (g i) y = y) then 1 else 0 := by
    intro y
    have : Nat.card (stab y) = (Finset.univ.filter (fun g : Gam 2 d s => act g y = y)).card := by
      rw [Nat.card_eq_card_toFinset]; congr 1; ext g; simp [stab, Set.mem_toFinset]
    rw [this, ← Fintype.card_piFinset_const, Finset.sum_boole, Nat.cast_id]
    congr 1; ext g; simp [Fintype.mem_piFinset]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

theorem card_commonFix_le {h : ℕ} (g : Fin h → Gam 2 d s) (i : Fin h) :
    Nat.card {y : Param 2 d s // ∀ j, act (g j) y = y} ≤ fixCard (g i) :=
  Nat.card_le_card_of_injective (fun y => ⟨y.1, y.2 i⟩) (fun a b hab => by
    apply Subtype.ext; simpa using congrArg Subtype.val hab)

theorem card_commonFix_le_param {h : ℕ} (g : Fin h → Gam 2 d s) :
    Nat.card {y : Param 2 d s // ∀ j, act (g j) y = y} ≤ Nat.card (Param 2 d s) :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

end

/-- SX-S1: on the strip `d ≤ e s`, `s ≤ b d`: `Σ_{y ∈ P} |Γ_y|^h ≤ 2^{C(d+s+1)} |P|`.
SX-M1 uses `e = 3`, `b = 1`. -/
theorem stab_moment (h e b : ℕ) : ∃ C : ℕ, ∀ d s : ℕ, d ≤ e * s → s ≤ b * d →
    ∑ᶠ y : Param 2 d s, Nat.card (stab y) ^ h ≤ 2 ^ (C * (d + s + 1)) * Nat.card (Param 2 d s) := by
  obtain ⟨K, n₀, hK⟩ := fixCard_far e b (h * (1 + b ^ 2))
  refine ⟨2 * K * h + 1 + h * (n₀ ^ 2 * (1 + b ^ 2)), fun d s hd hs => ?_⟩
  set N := Nat.card (Param 2 d s)
  have hs2 : s ^ 2 ≤ b ^ 2 * d ^ 2 := by rw [← mul_pow]; exact Nat.pow_le_pow_left hs 2
  have hG : Nat.card (Gam 2 d s) ^ h ≤ 2 ^ (h * (1 + b ^ 2) * d ^ 2) := by
    calc Nat.card (Gam 2 d s) ^ h ≤ (2 ^ (d ^ 2 + s ^ 2)) ^ h :=
          Nat.pow_le_pow_left (card_gam_le 2 d s) h
      _ ≤ 2 ^ (h * (1 + b ^ 2) * d ^ 2) := by
          rw [← pow_mul]; apply Nat.pow_le_pow_right (by norm_num); nlinarith
  rw [stab_pow_sum_eq]
  by_cases hdn : n₀ ≤ d
  · -- main case
    have key : ∀ g : Fin h → Gam 2 d s,
        Nat.card {y : Param 2 d s // ∀ j, act (g j) y = y} * 2 ^ (h * (1 + b ^ 2) * d ^ 2) ≤
          (if ∀ i, nearId K (g i) then N * 2 ^ (h * (1 + b ^ 2) * d ^ 2) else 0) + N := by
      intro g
      split_ifs with hn
      · exact le_add_right (Nat.mul_le_mul_right _ (card_commonFix_le_param g))
      · push Not at hn
        obtain ⟨i, hi⟩ := hn
        rw [zero_add]
        exact (Nat.mul_le_mul_right _ (card_commonFix_le g i)).trans (hK d s hd hs hdn (g i) hi)
    have hsum := Finset.sum_le_sum (fun g (_ : g ∈ (Finset.univ : Finset (Fin h → Gam 2 d s))) =>
      key g)
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum
    -- count of near tuples
    have hnear : (Finset.univ.filter (fun g : Fin h → Gam 2 d s => ∀ i, nearId K (g i))).card ≤
        2 ^ (2 * K * h * (d + s)) := by
      have : (Finset.univ.filter (fun g : Fin h → Gam 2 d s => ∀ i, nearId K (g i))) =
          Fintype.piFinset (fun _ : Fin h => Finset.univ.filter (fun x : Gam 2 d s => nearId K x)) := by
        ext g; simp [Fintype.mem_piFinset]
      rw [this, Fintype.card_piFinset_const]
      have h2 : (Finset.univ.filter (fun x : Gam 2 d s => nearId K x)).card ≤ 2 ^ (2 * K * (d + s)) := by
        have := card_nearId_le K d s
        rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
      calc _ ≤ (2 ^ (2 * K * (d + s))) ^ h := Nat.pow_le_pow_left h2 h
        _ = _ := by rw [← pow_mul]; ring_nf
    have hcardG : (Finset.univ : Finset (Fin h → Gam 2 d s)).card ≤ 2 ^ (h * (1 + b ^ 2) * d ^ 2) := by
      rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.card_eq_fintype_card]; exact hG
    set M := 2 ^ (h * (1 + b ^ 2) * d ^ 2)
    have hM : 0 < M := by positivity
    set S := ∑ g : Fin h → Gam 2 d s, Nat.card {y : Param 2 d s // ∀ j, act (g j) y = y}
    have h3 : S * M ≤ (2 ^ (2 * K * h * (d + s)) + 1) * N * M := by
      calc S * M ≤ _ := hsum
        _ ≤ 2 ^ (2 * K * h * (d + s)) * (N * M) + M * N := by
          gcongr
        _ = _ := by ring
    have h4 : S ≤ (2 ^ (2 * K * h * (d + s)) + 1) * N := Nat.le_of_mul_le_mul_right h3 hM
    calc S ≤ (2 ^ (2 * K * h * (d + s)) + 1) * N := h4
      _ ≤ 2 ^ ((2 * K * h + 1 + h * (n₀ ^ 2 * (1 + b ^ 2))) * (d + s + 1)) * N := by
        gcongr
        calc 2 ^ (2 * K * h * (d + s)) + 1 ≤ 2 ^ (2 * K * h * (d + s)) * 2 := by
              have := Nat.one_le_two_pow (n := 2 * K * h * (d + s)); omega
          _ = 2 ^ (2 * K * h * (d + s) + 1) := by rw [pow_succ]
          _ ≤ _ := by
            apply Nat.pow_le_pow_right (by norm_num)
            nlinarith [Nat.zero_le (h * (n₀ ^ 2 * (1 + b ^ 2)) * (d + s + 1))]
  · -- small `d`: trivial bound
    push Not at hdn
    have htriv : ∑ g : Fin h → Gam 2 d s, Nat.card {y : Param 2 d s // ∀ j, act (g j) y = y} ≤
        Nat.card (Gam 2 d s) ^ h * N := by
      calc _ ≤ ∑ _g : Fin h → Gam 2 d s, N :=
            Finset.sum_le_sum (fun g _ => card_commonFix_le_param g)
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.card_eq_fintype_card]
    refine htriv.trans (Nat.mul_le_mul_right _ (hG.trans (Nat.pow_le_pow_right (by norm_num) ?_)))
    have hd2 : d ^ 2 ≤ n₀ ^ 2 := Nat.pow_le_pow_left hdn.le 2
    have : h * (1 + b ^ 2) * d ^ 2 ≤ h * (n₀ ^ 2 * (1 + b ^ 2)) := by
      rw [mul_assoc, mul_comm (1 + b ^ 2)]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd2)
    nlinarith [Nat.zero_le (2 * K * h + 1), Nat.zero_le (d + s)]

end SuXia
