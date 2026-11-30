import OMAStatements.S_mo_72679

/-!
# mo-72679: approximating a quadratic form with small discriminant by a square (disproof)

Source: https://mathoverflow.net/questions/72679
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain
Credit: the counterexample follows the one sketched in the statement's header (a completing-the-square
obstruction over the power series ring `ℚ⟦u⟧`, in the spirit of the counterexample answer on MathOverflow);
here it is used with the threshold `u³` instead of `u⁶`.

The claim is false. Take `R = ℚ⟦u⟧` (a discrete valuation ring, `2` a unit) and, in `R[s, t]`,
`a = s² + u t²`, `b = 2 u s t`, `c = u² t²`, all homogeneous of degree `2`.
Then `b² - 4ac = -4 u³ t⁴`, so every coefficient has value at most `ν = v(u³)`.
If `a = d e² + a'`, `b = 2 d e f + b'`, `c = d f² + c'` with `v(x)² ≤ ν` for all coefficients `x` of
`a', b', c'`, then `u³ ∣ x²`, hence `u² ∣ x`. Apply the ring map `R[s, t] → ℚ[s][ε]/(ε²)` sending
`u ↦ ε`, `s ↦ s`, `t ↦ 1` (it kills `a', b', c'`). Writing `D = d₀ + d₁ε` etc. we get
`d₀ e₀² = s²`, `d₀ f₀² = 0`, so `f₀ = 0`; the `ε`-part of the first equation gives
`e₀ (d₁ e₀ + 2 d₀ e₁) = 1`, so `e₀` is a unit; the `ε`-part of the second gives `s = d₀ e₀ f₁`.
Then `s² f₁ = d₀ e₀² f₁ = e₀ s`, so `s f₁ = e₀` is a unit, which is absurd.
-/

open OMA.S_mo_72679

namespace OMA.P_mo_72679

/-- The valuation ring `ℚ⟦u⟧`. -/
abbrev R := PowerSeries ℚ
/-- `ℚ[s]`. -/
abbrev P := Polynomial ℚ
/-- Dual numbers over `ℚ[s]`. -/
abbrev T := TrivSqZeroExt P P

instance instValuationRingR : ValuationRing R := by
  first
  | infer_instance
  | exact ValuationRing.iff_local_bezout_domain.mpr ⟨inferInstance, inferInstance⟩

/-! ### The value group: `v(x) ≤ v(y) ↔ y ∣ x` -/

theorem value_le_iff {S : Type} [CommRing S] [IsDomain S] [ValuationRing S] (x y : S) :
    value x ≤ value y ↔ y ∣ x := by
  show (∃ c : S, c • algebraMap S (FractionRing S) y = algebraMap S (FractionRing S) x) ↔ y ∣ x
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply IsFractionRing.injective S (FractionRing S)
    rw [← hc, Algebra.smul_def, map_mul, mul_comm]
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [Algebra.smul_def, map_mul, mul_comm]⟩

theorem value_pow {S : Type} [CommRing S] [IsDomain S] [ValuationRing S] (x : S) (n : ℕ) :
    value (x ^ n) = value x ^ n := by
  simp only [value, map_pow]

/-! ### Power series facts -/

theorem X_prime' : Prime (PowerSeries.X : R) := by
  first
  | exact PowerSeries.X_prime
  | (refine ⟨PowerSeries.X_ne_zero, fun h => ?_, fun a b h => ?_⟩
     · have := PowerSeries.isUnit_iff_constantCoeff.mp h
       simp at this
     · simpa only [PowerSeries.X_dvd_iff, map_mul, mul_eq_zero] using h)

theorem dvd_aux (x : R) (h : (PowerSeries.X : R) ^ 3 ∣ x ^ 2) : (PowerSeries.X : R) ^ 2 ∣ x := by
  have hX : Prime (PowerSeries.X : R) := X_prime'
  have h1 : (PowerSeries.X : R) ∣ x :=
    hX.dvd_of_dvd_pow (dvd_trans (dvd_pow_self (PowerSeries.X : R) (by norm_num : (3 : ℕ) ≠ 0)) h)
  obtain ⟨y, rfl⟩ := h1
  have h2 : (PowerSeries.X : R) ^ 2 * PowerSeries.X ∣ PowerSeries.X ^ 2 * y ^ 2 := by
    rw [show (PowerSeries.X : R) ^ 2 * PowerSeries.X = PowerSeries.X ^ 3 by ring,
      show (PowerSeries.X : R) ^ 2 * y ^ 2 = (PowerSeries.X * y) ^ 2 by ring]
    exact h
  have h3 := (mul_dvd_mul_iff_left (pow_ne_zero 2 hX.ne_zero)).mp h2
  obtain ⟨z, rfl⟩ := hX.dvd_of_dvd_pow h3
  exact ⟨z, by ring⟩

theorem coeff_one_mul (p q : R) :
    PowerSeries.coeff 1 (p * q) =
      PowerSeries.constantCoeff p * PowerSeries.coeff 1 q +
        PowerSeries.coeff 1 p * PowerSeries.constantCoeff q := by
  first
  | (rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
     simp [Finset.sum_range_succ, PowerSeries.coeff_zero_eq_constantCoeff_apply])
  | (rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
     simp [Finset.sum_range_succ, PowerSeries.coeff_zero_eq_constantCoeff_apply] <;> ring)
  | (rw [PowerSeries.coeff_mul]
     simp [Finset.Nat.antidiagonal_succ, PowerSeries.coeff_zero_eq_constantCoeff_apply] <;> ring)

/-! ### The ring map `ℚ⟦u⟧ → ℚ[s][ε]`, `p ↦ p(0) + p'(0) ε` -/

noncomputable def psiF (p : R) : T :=
  TrivSqZeroExt.inl (Polynomial.C (PowerSeries.constantCoeff p)) +
    TrivSqZeroExt.inr (Polynomial.C (PowerSeries.coeff 1 p))

theorem fst_m (x y : T) : (x * y).fst = x.fst * y.fst := rfl

theorem snd_m (x y : T) : (x * y).snd = x.fst * y.snd + x.snd * y.fst := by
  first
  | rfl
  | (simp [TrivSqZeroExt.snd_mul]; ring)
  | (simp [TrivSqZeroExt.snd_mul])

theorem psiF_one : psiF 1 = 1 := by
  apply TrivSqZeroExt.ext <;> simp [psiF]

theorem psiF_zero : psiF 0 = 0 := by
  apply TrivSqZeroExt.ext <;> simp [psiF]

theorem psiF_add (p q : R) : psiF (p + q) = psiF p + psiF q := by
  apply TrivSqZeroExt.ext
  · show Polynomial.C (PowerSeries.constantCoeff (p + q)) + 0 =
      (Polynomial.C (PowerSeries.constantCoeff p) + 0) + (Polynomial.C (PowerSeries.constantCoeff q) + 0)
    rw [map_add, map_add]; ring
  · show 0 + Polynomial.C (PowerSeries.coeff 1 (p + q)) =
      (0 + Polynomial.C (PowerSeries.coeff 1 p)) + (0 + Polynomial.C (PowerSeries.coeff 1 q))
    rw [map_add, map_add]; ring

theorem psiF_mul (p q : R) : psiF (p * q) = psiF p * psiF q := by
  apply TrivSqZeroExt.ext
  · rw [fst_m]
    show Polynomial.C (PowerSeries.constantCoeff (p * q)) + 0 =
      (Polynomial.C (PowerSeries.constantCoeff p) + 0) * (Polynomial.C (PowerSeries.constantCoeff q) + 0)
    rw [map_mul, map_mul]; ring
  · rw [snd_m]
    show 0 + Polynomial.C (PowerSeries.coeff 1 (p * q)) =
      (Polynomial.C (PowerSeries.constantCoeff p) + 0) * (0 + Polynomial.C (PowerSeries.coeff 1 q)) +
        (0 + Polynomial.C (PowerSeries.coeff 1 p)) * (Polynomial.C (PowerSeries.constantCoeff q) + 0)
    rw [coeff_one_mul, map_add, map_mul, map_mul]; ring

noncomputable def psi : R →+* T where
  toFun := psiF
  map_one' := psiF_one
  map_mul' := psiF_mul
  map_zero' := psiF_zero
  map_add' := psiF_add

/-- `s` in `ℚ[s][ε]`. -/
noncomputable def SS : T := TrivSqZeroExt.inl Polynomial.X
/-- `ε`. -/
noncomputable def EPS : T := TrivSqZeroExt.inr 1

theorem eps_mul_eps : EPS * EPS = 0 := by
  apply TrivSqZeroExt.ext
  · show (0 : P) * 0 = 0
    ring
  · rw [snd_m]
    show (0 : P) * 1 + 1 * 0 = 0
    ring

theorem psi_X : psi (PowerSeries.X : R) = EPS := by
  apply TrivSqZeroExt.ext
  · show Polynomial.C (PowerSeries.constantCoeff (PowerSeries.X : R)) + 0 = 0
    simp
  · show 0 + Polynomial.C (PowerSeries.coeff 1 (PowerSeries.X : R)) = 1
    simp

theorem psi_vanish (x : R) (h : (PowerSeries.X : R) ^ 2 ∣ x) : psi x = 0 := by
  obtain ⟨w, rfl⟩ := h
  rw [map_mul, map_pow, psi_X, sq, eps_mul_eps, zero_mul]

/-! ### The ring map `R[s, t] → ℚ[s][ε]` -/

noncomputable def Phi : CoeffRing R →+* T := MvPolynomial.eval₂Hom psi ![SS, 1]

theorem Phi_C (r : R) : Phi (MvPolynomial.C r) = psi r := MvPolynomial.eval₂Hom_C _ _ _

theorem Phi_X0 : Phi (MvPolynomial.X 0) = SS := by
  first
  | exact MvPolynomial.eval₂Hom_X' _ _ _
  | simp [Phi]

theorem Phi_X1 : Phi (MvPolynomial.X 1) = 1 := by
  first
  | exact MvPolynomial.eval₂Hom_X' _ _ _
  | simp [Phi]

theorem Phi_eq_zero (p : CoeffRing R)
    (hp : ∀ m, value (p.coeff m) ^ 2 ≤ value ((PowerSeries.X : R) ^ 3)) : Phi p = 0 := by
  have hc : ∀ m, psi (p.coeff m) = 0 := by
    intro m
    apply psi_vanish
    apply dvd_aux
    rw [← value_le_iff, value_pow (p.coeff m)]
    exact hp m
  first
  | (rw [Phi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
     exact Finset.sum_eq_zero (fun m _ => by rw [hc m, zero_mul]))
  | simp [Phi, MvPolynomial.eval₂_eq, hc]

/-! ### The core contradiction in `ℚ[s][ε]` -/

theorem core (D E F : T)
    (h1 : SS * SS + EPS = D * (E * E))
    (h2 : EPS * SS + EPS * SS = D * E * F + D * E * F)
    (h3 : (0 : T) = D * (F * F)) : False := by
  have a1 : (Polynomial.X : P) * Polynomial.X + 0 = D.fst * (E.fst * E.fst) :=
    congrArg TrivSqZeroExt.fst h1
  have a2 : ((Polynomial.X : P) * 0 + 0 * Polynomial.X) + 1 =
      D.fst * (E.fst * E.snd + E.snd * E.fst) + D.snd * (E.fst * E.fst) := by
    first
    | exact congrArg TrivSqZeroExt.snd h1
    | (have := congrArg TrivSqZeroExt.snd h1
       rw [TrivSqZeroExt.snd_add, snd_m, snd_m, snd_m] at this
       exact this)
  have b2 : ((0 : P) * 0 + 1 * Polynomial.X) + ((0 : P) * 0 + 1 * Polynomial.X) =
      (D.fst * E.fst * F.snd + (D.fst * E.snd + D.snd * E.fst) * F.fst) +
        (D.fst * E.fst * F.snd + (D.fst * E.snd + D.snd * E.fst) * F.fst) := by
    first
    | exact congrArg TrivSqZeroExt.snd h2
    | (have := congrArg TrivSqZeroExt.snd h2
       rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_add, snd_m, snd_m, snd_m] at this
       exact this)
  have c1 : (0 : P) = D.fst * (F.fst * F.fst) := congrArg TrivSqZeroExt.fst h3
  have hX0 : (Polynomial.X : P) ≠ 0 := Polynomial.X_ne_zero
  have hd0 : D.fst ≠ 0 := by
    intro h
    apply hX0
    have : (Polynomial.X : P) * Polynomial.X = 0 := by rw [h] at a1; linear_combination a1
    exact mul_self_eq_zero.mp this
  have hf0 : F.fst = 0 := by
    rcases mul_eq_zero.mp c1.symm with h | h
    · exact absurd h hd0
    · exact mul_self_eq_zero.mp h
  have hu : IsUnit E.fst :=
    isUnit_of_mul_eq_one E.fst (2 * D.fst * E.snd + D.snd * E.fst) (by linear_combination a2.symm)
  have h2P : (2 : P) ≠ 0 := by
    first
    | exact two_ne_zero
    | (rw [show (2 : P) = Polynomial.C 2 by simp]
       exact Polynomial.C_ne_zero.mpr two_ne_zero)
  have hX : (2 : P) * (Polynomial.X - D.fst * E.fst * F.snd) = 0 := by
    linear_combination b2 + 2 * (D.fst * E.snd + D.snd * E.fst) * hf0
  have hX' : (Polynomial.X : P) = D.fst * E.fst * F.snd :=
    sub_eq_zero.mp ((mul_eq_zero.mp hX).resolve_left h2P)
  have h5 : (Polynomial.X : P) * (Polynomial.X * F.snd - E.fst) = 0 := by
    linear_combination F.snd * a1 - E.fst * hX'
  have h6 : (Polynomial.X : P) * F.snd = E.fst :=
    sub_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left hX0)
  have hXu : IsUnit (Polynomial.X : P) := isUnit_of_mul_isUnit_left (by rw [h6]; exact hu)
  first
  | exact Polynomial.not_isUnit_X hXu
  | (have := Polynomial.natDegree_eq_zero_of_isUnit hXu
     simp at this)

/-! ### The counterexample -/

noncomputable def A : CoeffRing R :=
  MvPolynomial.X 0 * MvPolynomial.X 0 +
    MvPolynomial.C (PowerSeries.X : R) * (MvPolynomial.X 1 * MvPolynomial.X 1)

noncomputable def B : CoeffRing R :=
  MvPolynomial.C (2 * (PowerSeries.X : R)) * MvPolynomial.X 0 * MvPolynomial.X 1

noncomputable def Cc : CoeffRing R :=
  MvPolynomial.C ((PowerSeries.X : R) ^ 2) * (MvPolynomial.X 1 * MvPolynomial.X 1)

theorem hX0 : (MvPolynomial.X 0 : CoeffRing R).IsHomogeneous 1 := by
  first
  | exact MvPolynomial.isHomogeneous_X _ _
  | exact MvPolynomial.isHomogeneous_X _

theorem hX1 : (MvPolynomial.X 1 : CoeffRing R).IsHomogeneous 1 := by
  first
  | exact MvPolynomial.isHomogeneous_X _ _
  | exact MvPolynomial.isHomogeneous_X _

theorem hCr (r : R) : (MvPolynomial.C r : CoeffRing R).IsHomogeneous 0 := by
  first
  | exact MvPolynomial.isHomogeneous_C _ _
  | exact MvPolynomial.isHomogeneous_C _

theorem hA : A.IsHomogeneous 2 :=
  (hX0.mul hX0).add ((hCr _).mul (hX1.mul hX1))

theorem hB : B.IsHomogeneous 2 :=
  ((hCr _).mul hX0).mul hX1

theorem hCc : Cc.IsHomogeneous 2 :=
  (hCr _).mul (hX1.mul hX1)

theorem disc_eq : B ^ 2 - 4 * A * Cc =
    MvPolynomial.C (-4 * (PowerSeries.X : R) ^ 3) * MvPolynomial.X 1 ^ 4 := by
  simp only [A, B, Cc, map_mul, map_neg, map_pow, map_ofNat]
  ring

theorem disc_le (m : Fin 2 →₀ ℕ) :
    value ((B ^ 2 - 4 * A * Cc).coeff m) ≤ value ((PowerSeries.X : R) ^ 3) := by
  rw [disc_eq, MvPolynomial.coeff_C_mul, value_le_iff]
  exact ⟨-4 * (MvPolynomial.X 1 ^ 4 : CoeffRing R).coeff m, by ring⟩

theorem two_unit : IsUnit (2 : R) := by
  first
  | (rw [PowerSeries.isUnit_iff_constantCoeff]
     simp)
  | (rw [PowerSeries.isUnit_iff_constantCoeff, map_ofNat]
     exact isUnit_iff_ne_zero.mpr two_ne_zero)
  | simpa using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℚ) ≠ 0)).map (algebraMap ℚ R)

theorem Phi_A : Phi A = SS * SS + EPS := by
  rw [A]
  simp only [map_add, map_mul, Phi_C, Phi_X0, Phi_X1, psi_X]
  ring

theorem Phi_B : Phi B = 2 * EPS * SS := by
  rw [B]
  simp only [map_add, map_mul, Phi_C, Phi_X0, Phi_X1, psi_X, map_ofNat]
  ring

theorem Phi_Cc : Phi Cc = 0 := by
  rw [Cc]
  simp only [map_mul, map_pow, Phi_C, Phi_X1, psi_X]
  rw [sq, eps_mul_eps]
  ring

end OMA.P_mo_72679

open OMA.P_mo_72679 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72679.main) := by
  intro h
  obtain ⟨d, e, f, a', b', c', ha, hb, hc, ha', hb', hc'⟩ :=
    h R two_unit A B Cc 2 2 2 hA hB hCc rfl (value ((PowerSeries.X : R) ^ 3)) disc_le
  have za := Phi_eq_zero a' ha'
  have zb := Phi_eq_zero b' hb'
  have zc := Phi_eq_zero c' hc'
  have k1 : SS * SS + EPS = Phi d * (Phi e * Phi e) := by
    have := congrArg Phi ha
    rw [Phi_A] at this
    simp only [map_add, map_mul, map_pow, za] at this
    linear_combination this
  have k2 : EPS * SS + EPS * SS = Phi d * Phi e * Phi f + Phi d * Phi e * Phi f := by
    have := congrArg Phi hb
    rw [Phi_B] at this
    simp only [map_add, map_mul, map_ofNat, zb] at this
    linear_combination this
  have k3 : (0 : T) = Phi d * (Phi f * Phi f) := by
    have := congrArg Phi hc
    rw [Phi_Cc] at this
    simp only [map_add, map_mul, map_pow, zc] at this
    linear_combination this
  exact core _ _ _ k1 k2 k3
