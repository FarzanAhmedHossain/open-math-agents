import H2Dev.SXParam

/-!
# SXGL: size of `Γ = GL_d × GL_s` and trivial stabilizer bounds

Package `P-gl` (Wave 1). `|GL_n(2)| ≥ 0.2887·2^{n²}`, so `|Γ_{2,d,s}| ≥ 2^{d²+s²}/12.01`; we use 16.
Sources: `Matrix.card_GL_field`, `H2Dev.Alt2` (`card_GL_le`).
-/

namespace SuXia

lemma card_linEquiv_le (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    Nat.card (Vsp p n ≃ₗ[ZMod p] Vsp p n) ≤ p ^ (n ^ 2) := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have hinj : Function.Injective (fun e : Vsp p n ≃ₗ[ZMod p] Vsp p n =>
      (LinearMap.toMatrix' (e : Vsp p n →ₗ[ZMod p] Vsp p n) : Fin n → Fin n → ZMod p)) :=
    LinearMap.toMatrix'.injective.comp LinearEquiv.toLinearMap_injective
  calc _ ≤ Nat.card (Fin n → Fin n → ZMod p) := Nat.card_le_card_of_injective _ hinj
    _ = p ^ (n ^ 2) := by
      rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin n),
        Fintype.card_fin, ← pow_mul, sq]

/-- `F n = |GL_n(F_2)|` as a product. -/
def glProd (n : ℕ) : ℕ := ∏ i : Fin n, (2 ^ n - 2 ^ (i : ℕ))

lemma card_linEquiv_two (n : ℕ) :
    Nat.card (Vsp 2 n ≃ₗ[ZMod 2] Vsp 2 n) = glProd n := by
  rw [← Nat.card_congr (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Vsp 2 n)).toEquiv,
    ← Nat.card_congr (Matrix.GeneralLinearGroup.toLin (n := Fin n) (R := ZMod 2)).toEquiv,
    Matrix.card_GL_field, ZMod.card]
  rfl

lemma glProd_succ (n : ℕ) : glProd (n + 1) = (2 ^ (n + 1) - 1) * (2 ^ n * glProd n) := by
  unfold glProd
  rw [Fin.prod_univ_succ]
  congr 1
  have : ∀ i : Fin n, 2 ^ (n + 1) - 2 ^ ((i.succ : Fin (n + 1)) : ℕ) = 2 * (2 ^ n - 2 ^ (i : ℕ)) := by
    intro i
    rw [Fin.val_succ, pow_succ', pow_succ' 2 (i : ℕ), Nat.mul_sub]
  rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

lemma glProd_inv (n : ℕ) (hn : 1 ≤ n) :
    2 ^ (n ^ 2) * (2 ^ n + 2) ≤ 2 ^ (n + 2) * glProd n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    set x := 2 ^ n with hx
    set A := 2 ^ (n ^ 2)
    set F := glProd n
    have hx2 : 2 ≤ x := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have h1 : 2 ^ (n + 1) = 2 * x := by rw [pow_succ]; ring
    set t := 2 ^ (n + 1) - 1 with ht
    have ht' : t + 1 = 2 * x := by omega
    have hsq : 2 ^ ((n + 1) ^ 2) = A * x * x * 2 := by
      rw [show (n + 1) ^ 2 = n ^ 2 + n + n + 1 by ring, pow_add, pow_add, pow_add, pow_one]
    have hk : x * (2 * x + 2) ≤ (x + 2) * t := by nlinarith
    have key : A * x * (2 * x + 2) ≤ 4 * x * F * t := by
      calc A * x * (2 * x + 2) = A * (x * (2 * x + 2)) := by ring
        _ ≤ A * ((x + 2) * t) := Nat.mul_le_mul_left _ hk
        _ = A * (x + 2) * t := by ring
        _ ≤ (2 ^ (n + 2) * F) * t := Nat.mul_le_mul_right _ ih
        _ = 4 * x * F * t := by rw [pow_add]; ring
    rw [glProd_succ, hsq, show 2 ^ (n + 1 + 2) = 8 * x by rw [pow_add, pow_succ]; ring]
    show A * x * x * 2 * (2 ^ (n + 1) + 2) ≤ 8 * x * (t * (x * F))
    rw [h1]
    calc A * x * x * 2 * (2 * x + 2) = 2 * x * (A * x * (2 * x + 2)) := by ring
      _ ≤ 2 * x * (4 * x * F * t) := Nat.mul_le_mul_left _ key
      _ = 8 * x * (t * (x * F)) := by ring

lemma glProd_ge (n : ℕ) : 2 ^ (n ^ 2) ≤ 4 * glProd n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · have h := glProd_inv n hn
    have hx : 0 < 2 ^ n := by positivity
    have : 2 ^ (n ^ 2) * 2 ^ n ≤ 4 * glProd n * 2 ^ n := by
      calc 2 ^ (n ^ 2) * 2 ^ n ≤ 2 ^ (n ^ 2) * (2 ^ n + 2) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 2 ^ (n + 2) * glProd n := h
        _ = 4 * glProd n * 2 ^ n := by rw [pow_add]; ring
    exact Nat.le_of_mul_le_mul_right this hx

/-- SX-G1. -/
theorem card_gam_le (p : ℕ) [Fact p.Prime] (d s : ℕ) :
    Nat.card (Gam p d s) ≤ p ^ (d ^ 2 + s ^ 2) := by
  rw [Nat.card_prod, pow_add]
  exact Nat.mul_le_mul (card_linEquiv_le p d) (card_linEquiv_le p s)

/-- SX-G2 (lower bound for `p = 2`). -/
theorem card_gam_ge (d s : ℕ) : 2 ^ (d ^ 2 + s ^ 2) ≤ 16 * Nat.card (Gam 2 d s) := by
  rw [Nat.card_prod, card_linEquiv_two, card_linEquiv_two, pow_add]
  calc 2 ^ (d ^ 2) * 2 ^ (s ^ 2) ≤ (4 * glProd d) * (4 * glProd s) :=
        Nat.mul_le_mul (glProd_ge d) (glProd_ge s)
    _ = 16 * (glProd d * glProd s) := by ring

/-- SX-G3. -/
theorem card_stab_le {p : ℕ} [Fact p.Prime] {d s : ℕ} (y : Param p d s) :
    Nat.card (stab y) ≤ Nat.card (Gam p d s) := by
  haveI := finite_gam (p := p) d s
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- SX-G4: trivial moment bound (used off the central strip). -/
theorem stab_moment_trivial {p : ℕ} [Fact p.Prime] (h d s : ℕ) :
    ∑ᶠ y : Param p d s, Nat.card (stab y) ^ h ≤ Nat.card (Param p d s) * Nat.card (Gam p d s) ^ h := by
  haveI := finite_param (p := p) d s
  haveI := finite_gam (p := p) d s
  letI := Fintype.ofFinite (Param p d s)
  rw [finsum_eq_sum_of_fintype]
  calc ∑ y : Param p d s, Nat.card (stab y) ^ h ≤ ∑ _y : Param p d s, Nat.card (Gam p d s) ^ h :=
        Finset.sum_le_sum (fun y _ => Nat.pow_le_pow_left (card_stab_le y) h)
    _ = _ := by simp [Finset.sum_const, Nat.card_eq_fintype_card]

end SuXia
