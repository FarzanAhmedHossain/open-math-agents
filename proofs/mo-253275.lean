import OMAStatements.S_mo_253275

/-!
# mo-253275: Direct decompositions of torsion-free abelian groups

Source: https://mathoverflow.net/questions/253275
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain
Credit: the argument is YCor's, from his answer (253348) to the MathOverflow question.

Write `G = (B₁ × B₂) × B₃ ≅ C₁ × C₂`, with `A` the copy of `C₁` and `C` the copy of `C₂`.
Let `αᵢ : Bᵢ → C₁` and `βᵢ : C₁ → Bᵢ` be the maps induced by the two decompositions.

* `core`: if `β₁ ∘ α₁ = 0` then `C₂` splits as the image of `B₁` plus the kernel of
  `c ↦ (e⁻¹ (0, c)).1.1`; the first part is nonzero and the second one too, because otherwise
  `C₂` would embed in the rank one group `B₁`. This covers both cases of the answer
  (`A ⊆ B₂ ⊕ B₃` and `B₁ ⊆ C`), and symmetrically for `B₂`.
* Hence `α₁, β₁, α₂, β₂` are nonzero, so injective (rank one), and `B₁`, `B₂` embed in each
  other. Rank one torsion-free groups embedding in each other are isomorphic (`iso_of_inj`;
  proved by an induction that divides the maps by primes).
* With `σ : B₁ ≃ B₂`, the image of `A` in `B₁ ⊕ B₁` is a rank one subgroup; a unimodular
  integer matrix (Bézout) moves it into the first factor, giving a new decomposition
  `G ≅ (B₁ × B₂) × B₃` with `β₁ = 0`, which `core` rules out.
-/

namespace OMA.P_mo_253275

open OMA.S_mo_253275

theorem card_ne {a b : ℕ} (hab : b < a) (h : (a : Cardinal.{0}) ≤ (b : Cardinal.{0})) :
    False := by
  have := (Nat.cast_le (α := Cardinal.{0})).mp h
  omega

theorem dep {X : Type} [AddCommGroup X] (hX : Module.rank ℤ X = 1) (x y : X) :
    ∃ s t : ℤ, (s ≠ 0 ∨ t ≠ 0) ∧ s • x + t • y = 0 := by
  by_contra hcon
  push_neg at hcon
  have hli : LinearIndependent ℤ ![x, y] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_contra hne
    exact hcon s t (not_and_or.mp hne) hst
  have h2 : ((2 : ℕ) : Cardinal) ≤ Module.rank ℤ X := Module.le_rank_iff.mpr ⟨_, hli⟩
  rw [hX] at h2
  exact card_ne (a := 2) (b := 1) (by norm_num) (by exact_mod_cast h2)

theorem dep_coprime {X : Type} [AddCommGroup X] [Module.IsTorsionFree ℤ X]
    (hX : Module.rank ℤ X = 1) (x y : X) :
    ∃ s t : ℤ, IsCoprime s t ∧ s • x + t • y = 0 := by
  obtain ⟨s, t, hst, h⟩ := dep hX x y
  obtain ⟨g, s', t', hg, hgcd, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_iff.mpr hst)
  refine ⟨s', t', Int.isCoprime_iff_gcd_eq_one.mpr hgcd, ?_⟩
  have h2 : (g : ℤ) • (s' • x + t' • y) = 0 := by
    linear_combination (norm := module) h
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 (by exact_mod_cast hg.ne')
  · exact h3

theorem relnz {X : Type} [AddCommGroup X] [Module.IsTorsionFree ℤ X]
    (hX : Module.rank ℤ X = 1) {x0 : X} (hx0 : x0 ≠ 0) (x : X) :
    ∃ n m : ℤ, n ≠ 0 ∧ n • x = m • x0 := by
  obtain ⟨s, t, hst, h⟩ := dep hX x x0
  have hs : s ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add, smul_eq_zero] at h
    rcases h with h | h
    · rcases hst with h' | h'
      · exact h' rfl
      · exact h' h
    · exact hx0 h
  refine ⟨s, -t, hs, ?_⟩
  rw [neg_smul, eq_neg_iff_add_eq_zero]
  exact h

theorem inj_of_ne_zero {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module.IsTorsionFree ℤ X] [Module.IsTorsionFree ℤ Y]
    (hX : Module.rank ℤ X = 1) (f : X →ₗ[ℤ] Y) (hf : f ≠ 0) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hne
  apply hf
  ext y
  obtain ⟨n, m, hn, h⟩ := relnz hX hne y
  have h1 : n • f y = 0 := by rw [← map_smul, h, map_smul, hx, smul_zero]
  rcases smul_eq_zero.mp h1 with h2 | h2
  · exact absurd h2 hn
  · rw [h2, LinearMap.zero_apply]

theorem scal {X : Type} [AddCommGroup X] [Module.IsTorsionFree ℤ X]
    (hX : Module.rank ℤ X = 1) (e : X →ₗ[ℤ] X) {x0 : X} (hx0 : x0 ≠ 0) (q p : ℤ)
    (h : q • e x0 = p • x0) : ∀ x, q • e x = p • x := by
  intro x
  obtain ⟨n, m, hn, hnm⟩ := relnz hX hx0 x
  apply smul_right_injective X hn
  show n • q • e x = n • p • x
  calc n • q • e x = q • e (n • x) := by rw [map_smul, smul_comm]
    _ = q • e (m • x0) := by rw [hnm]
    _ = m • (q • e x0) := by rw [map_smul, smul_comm]
    _ = m • p • x0 := by rw [h]
    _ = p • (m • x0) := smul_comm _ _ _
    _ = p • (n • x) := by rw [hnm]
    _ = n • p • x := smul_comm _ _ _

theorem divmap {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module.IsTorsionFree ℤ Y]
    (φ : X →ₗ[ℤ] Y) (n : ℤ) (hn : n ≠ 0) (h : ∀ x, ∃ y, n • y = φ x) :
    ∃ ψ : X →ₗ[ℤ] Y, ∀ x, n • ψ x = φ x := by
  choose ψ hψ using h
  refine ⟨{ toFun := ψ, map_add' := ?_, map_smul' := ?_ }, fun x => hψ x⟩
  · intro a b
    apply smul_right_injective Y hn
    show n • ψ (a + b) = n • (ψ a + ψ b)
    rw [smul_add, hψ, hψ, hψ, map_add]
  · intro c a
    apply smul_right_injective Y hn
    show n • ψ (c • a) = n • (c • ψ a)
    rw [hψ, map_smul, ← hψ a]
    exact smul_comm _ _ _

theorem modl {Y : Type} [AddCommGroup Y] [Module.IsTorsionFree ℤ Y]
    (hY : Module.rank ℤ Y = 1) {ℓ : ℕ} (hℓ : ℓ.Prime) (t1 : Y)
    (ht1 : ∀ z : Y, (ℓ : ℤ) • z ≠ t1) (t2 : Y) :
    ∃ (c : ℤ) (z : Y), t2 = c • t1 + (ℓ : ℤ) • z := by
  obtain ⟨s, t, hcop, h⟩ := dep_coprime hY t2 t1
  have hp : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  by_cases hs : (ℓ : ℤ) ∣ s
  · exfalso
    have ht : ¬ (ℓ : ℤ) ∣ t := fun ht => hp.not_unit (hcop.isUnit_of_dvd' hs ht)
    obtain ⟨u, v, huv⟩ := hp.coprime_iff_not_dvd.mpr ht
    obtain ⟨a, rfl⟩ := hs
    apply ht1 (u • t1 - (v * a) • t2)
    linear_combination (norm := module) huv • t1 - v • h
  · obtain ⟨u, v, huv⟩ := hp.coprime_iff_not_dvd.mpr hs
    refine ⟨-(v * t), u • t2, ?_⟩
    linear_combination (norm := module) v • h - huv • t2

theorem iso_aux {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module.IsTorsionFree ℤ X]
    [Module.IsTorsionFree ℤ Y] (hX : Module.rank ℤ X = 1) (hY : Module.rank ℤ Y = 1) :
    ∀ (k : ℕ) (p : ℤ), p.natAbs = k → p ≠ 0 → ∀ (f : X →ₗ[ℤ] Y) (g : Y →ₗ[ℤ] X),
      (∀ x, g (f x) = p • x) → (∀ y, f (g y) = p • y) → Nonempty (X ≃ₗ[ℤ] Y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro p hk hp0 f g hgf hfg
  by_cases hk1 : k = 1
  · rw [hk1] at hk
    rcases Int.natAbs_eq p with h | h <;> rw [hk] at h
    · refine ⟨LinearEquiv.ofLinearMap f g ?_ ?_⟩
      · apply LinearMap.ext; intro y; simp [hfg, h]
      · apply LinearMap.ext; intro x; simp [hgf, h]
    · refine ⟨LinearEquiv.ofLinearMap f (-g) ?_ ?_⟩
      · apply LinearMap.ext; intro y; simp [hfg, h]
      · apply LinearMap.ext; intro x; simp [hgf, h]
  · obtain ⟨ℓ, hℓ, hℓk⟩ := Nat.exists_prime_and_dvd hk1
    have hℓp : (ℓ : ℤ) ∣ p := Int.ofNat_dvd_left.mpr (by rw [hk]; exact hℓk)
    obtain ⟨p', rfl⟩ := hℓp
    have hℓ0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
    have hp'0 : p' ≠ 0 := by
      rintro rfl
      simp at hp0
    have hlt : p'.natAbs < k := by
      rw [← hk, Int.natAbs_mul]
      have e1 : (ℓ : ℤ).natAbs = ℓ := by simp
      rw [e1]
      have h2 := hℓ.two_le
      have h3 : 0 < p'.natAbs := Int.natAbs_pos.mpr hp'0
      nlinarith
    have key : (∀ x, ∃ y, (ℓ : ℤ) • y = f x) ∨ (∀ y, ∃ x, (ℓ : ℤ) • x = g y) := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hcon
      obtain ⟨c, z, hz⟩ := modl hY hℓ (f x) hx y
      apply hy (c • p' • x + g z)
      rw [hz, map_add, map_smul, map_smul, hgf]
      module
    rcases key with hdiv | hdiv
    · obtain ⟨f', hf'⟩ := divmap f (ℓ : ℤ) hℓ0 hdiv
      refine ih _ hlt p' rfl hp'0 f' g ?_ ?_
      · intro x
        apply smul_right_injective X hℓ0
        show (ℓ : ℤ) • g (f' x) = (ℓ : ℤ) • p' • x
        rw [← map_smul g (ℓ : ℤ) (f' x), hf', hgf, mul_smul]
      · intro y
        apply smul_right_injective Y hℓ0
        show (ℓ : ℤ) • f' (g y) = (ℓ : ℤ) • p' • y
        rw [hf', hfg, mul_smul]
    · obtain ⟨g', hg'⟩ := divmap g (ℓ : ℤ) hℓ0 hdiv
      refine ih _ hlt p' rfl hp'0 f g' ?_ ?_
      · intro x
        apply smul_right_injective X hℓ0
        show (ℓ : ℤ) • g' (f x) = (ℓ : ℤ) • p' • x
        rw [hg', hgf, mul_smul]
      · intro y
        apply smul_right_injective Y hℓ0
        show (ℓ : ℤ) • f (g' y) = (ℓ : ℤ) • p' • y
        rw [← map_smul f (ℓ : ℤ) (g' y), hg', hfg, mul_smul]

/-- Rank one torsion-free groups that embed in each other are isomorphic. -/
theorem iso_of_inj {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module.IsTorsionFree ℤ X]
    [Module.IsTorsionFree ℤ Y] (hX : Module.rank ℤ X = 1) (hY : Module.rank ℤ Y = 1)
    (f : X →ₗ[ℤ] Y) (g : Y →ₗ[ℤ] X) (hf : Function.Injective f) (hg : Function.Injective g) :
    Nonempty (X ≃ₗ[ℤ] Y) := by
  have hpos : 0 < Module.rank ℤ X := by rw [hX]; exact zero_lt_one
  obtain ⟨x0, hx0⟩ := rank_pos_iff_exists_ne_zero.mp hpos
  obtain ⟨s, t, hst, h⟩ := dep hX (g (f x0)) x0
  have hfx0 : f x0 ≠ 0 := fun h0 => hx0 (hf (by rw [h0, map_zero]))
  have hgfx0 : g (f x0) ≠ 0 := fun h0 => hfx0 (hg (by rw [h0, map_zero]))
  have hs : s ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add, smul_eq_zero] at h
    rcases h with h | h
    · rcases hst with h' | h'
      · exact h' rfl
      · exact h' h
    · exact hx0 h
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero, smul_eq_zero] at h
    rcases h with h | h
    · exact hs h
    · exact hgfx0 h
  have h1 : s • (g ∘ₗ f) x0 = (-t) • x0 := by
    rw [neg_smul, eq_neg_iff_add_eq_zero]; exact h
  have hX' := scal hX (g ∘ₗ f) hx0 s (-t) h1
  have h2 : s • (f ∘ₗ g) (f x0) = (-t) • f x0 := by
    show s • f (g (f x0)) = (-t) • f x0
    rw [← map_smul f s (g (f x0)), ← map_smul f (-t) x0]
    exact congrArg f h1
  have hY' := scal hY (f ∘ₗ g) hfx0 s (-t) h2
  refine iso_aux hX hY _ (-t) rfl (neg_ne_zero.mpr ht) (s • f) g ?_ ?_
  · intro x
    rw [LinearMap.smul_apply, map_smul]
    exact hX' x
  · intro y
    rw [LinearMap.smul_apply]
    exact hY' y

section maps

variable {B1 B2 B3 C1 C2 : Type} [AddCommGroup B1] [AddCommGroup B2] [AddCommGroup B3]
  [AddCommGroup C1] [AddCommGroup C2]

theorem core [Module.IsTorsionFree ℤ B1]
    (hB1 : Module.rank ℤ B1 = 1) (hC2 : Module.rank ℤ C2 = 3) (hInd : Indecomposable C2)
    (e : ((B1 × B2) × B3) ≃ₗ[ℤ] (C1 × C2))
    (H : ∀ b : B1, (e.symm ((e ((b, 0), 0)).1, 0)).1.1 = 0) : False := by
  let σ : B1 →ₗ[ℤ] C2 := LinearMap.snd ℤ C1 C2 ∘ₗ e.toLinearMap ∘ₗ
    LinearMap.inl ℤ (B1 × B2) B3 ∘ₗ LinearMap.inl ℤ B1 B2
  let τ : C2 →ₗ[ℤ] B1 := LinearMap.fst ℤ B1 B2 ∘ₗ LinearMap.fst ℤ (B1 × B2) B3 ∘ₗ
    e.symm.toLinearMap ∘ₗ LinearMap.inr ℤ C1 C2
  have hσ : ∀ b, σ b = (e ((b, 0), 0)).2 := fun b => rfl
  have hτ : ∀ c, τ c = (e.symm (0, c)).1.1 := fun c => rfl
  have key : ∀ b, τ (σ b) = b := by
    intro b
    rw [hτ, hσ]
    have h1 : ((0 : C1), (e ((b, 0), 0)).2) = e ((b, 0), 0) - ((e ((b, 0), 0)).1, 0) := by
      ext <;> simp
    rw [h1, map_sub, LinearEquiv.symm_apply_apply, Prod.fst_sub, Prod.fst_sub, H b, sub_zero]
  have hcompl : IsCompl (LinearMap.range σ) (LinearMap.ker τ) := by
    refine IsCompl.of_eq ?_ ?_
    · rw [Submodule.eq_bot_iff]
      intro x hx
      rw [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker] at hx
      obtain ⟨⟨b, rfl⟩, hx⟩ := hx
      rw [key] at hx
      rw [hx, map_zero]
    · rw [Submodule.eq_top_iff']
      intro x
      rw [Submodule.mem_sup]
      refine ⟨σ (τ x), LinearMap.mem_range_self σ (τ x), x - σ (τ x), ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub, key, sub_self]
  rcases hInd _ _ hcompl with h | h
  · have hpos : 0 < Module.rank ℤ B1 := by rw [hB1]; exact zero_lt_one
    obtain ⟨b, hb⟩ := rank_pos_iff_exists_ne_zero.mp hpos
    have hm : σ b ∈ LinearMap.range σ := LinearMap.mem_range_self σ b
    rw [h, Submodule.mem_bot] at hm
    exact hb (by rw [← key b, hm, map_zero])
  · have hinj : Function.Injective τ := LinearMap.ker_eq_bot.mp h
    have hle := LinearMap.rank_le_of_injective τ hinj
    rw [hC2, hB1] at hle
    exact card_ne (a := 3) (b := 1) (by norm_num) (by exact_mod_cast hle)

def al1 (e : ((B1 × B2) × B3) ≃ₗ[ℤ] (C1 × C2)) : B1 →ₗ[ℤ] C1 :=
  LinearMap.fst ℤ C1 C2 ∘ₗ e.toLinearMap ∘ₗ LinearMap.inl ℤ (B1 × B2) B3 ∘ₗ LinearMap.inl ℤ B1 B2

def al2 (e : ((B1 × B2) × B3) ≃ₗ[ℤ] (C1 × C2)) : B2 →ₗ[ℤ] C1 :=
  LinearMap.fst ℤ C1 C2 ∘ₗ e.toLinearMap ∘ₗ LinearMap.inl ℤ (B1 × B2) B3 ∘ₗ LinearMap.inr ℤ B1 B2

def be1 (e : ((B1 × B2) × B3) ≃ₗ[ℤ] (C1 × C2)) : C1 →ₗ[ℤ] B1 :=
  LinearMap.fst ℤ B1 B2 ∘ₗ LinearMap.fst ℤ (B1 × B2) B3 ∘ₗ e.symm.toLinearMap ∘ₗ
    LinearMap.inl ℤ C1 C2

def be2 (e : ((B1 × B2) × B3) ≃ₗ[ℤ] (C1 × C2)) : C1 →ₗ[ℤ] B2 :=
  LinearMap.snd ℤ B1 B2 ∘ₗ LinearMap.fst ℤ (B1 × B2) B3 ∘ₗ e.symm.toLinearMap ∘ₗ
    LinearMap.inl ℤ C1 C2

theorem al2_apply (e : ((B1 × B2) × B3) ≃ₗ[ℤ] (C1 × C2)) (b : B2) :
    al2 e b = (e ((0, b), 0)).1 := rfl

theorem be2_apply (e : ((B1 × B2) × B3) ≃ₗ[ℤ] (C1 × C2)) (c : C1) :
    be2 e c = (e.symm (c, 0)).1.2 := rfl

/-- New coordinates to old ones. -/
def Fmap (σ : B1 ≃ₗ[ℤ] B2) (a b s t : ℤ) : ((B1 × B2) × B3) →ₗ[ℤ] ((B1 × B2) × B3) :=
  LinearMap.prodMap
    (LinearMap.prod
      (a • LinearMap.fst ℤ B1 B2 - t • (σ.symm.toLinearMap ∘ₗ LinearMap.snd ℤ B1 B2))
      (σ.toLinearMap ∘ₗ
        (b • LinearMap.fst ℤ B1 B2 + s • (σ.symm.toLinearMap ∘ₗ LinearMap.snd ℤ B1 B2))))
    LinearMap.id

/-- Old coordinates to new ones. -/
def Gmap (σ : B1 ≃ₗ[ℤ] B2) (a b s t : ℤ) : ((B1 × B2) × B3) →ₗ[ℤ] ((B1 × B2) × B3) :=
  LinearMap.prodMap
    (LinearMap.prod
      (s • LinearMap.fst ℤ B1 B2 + t • (σ.symm.toLinearMap ∘ₗ LinearMap.snd ℤ B1 B2))
      (σ.toLinearMap ∘ₗ
        ((-b) • LinearMap.fst ℤ B1 B2 + a • (σ.symm.toLinearMap ∘ₗ LinearMap.snd ℤ B1 B2))))
    LinearMap.id

theorem Fmap_apply (σ : B1 ≃ₗ[ℤ] B2) (a b s t : ℤ) (x : (B1 × B2) × B3) :
    Fmap σ a b s t x =
      ((a • x.1.1 - t • σ.symm x.1.2, σ (b • x.1.1 + s • σ.symm x.1.2)), x.2) := rfl

theorem Gmap_apply (σ : B1 ≃ₗ[ℤ] B2) (a b s t : ℤ) (x : (B1 × B2) × B3) :
    Gmap σ a b s t x =
      ((s • x.1.1 + t • σ.symm x.1.2, σ ((-b) • x.1.1 + a • σ.symm x.1.2)), x.2) := rfl

theorem FG (σ : B1 ≃ₗ[ℤ] B2) (a b s t : ℤ) (hab : a * s + b * t = 1) :
    (Fmap (B3 := B3) σ a b s t) ∘ₗ (Gmap σ a b s t) = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨⟨x1, x2⟩, x3⟩
  obtain ⟨y, rfl⟩ := σ.surjective x2
  rw [LinearMap.comp_apply, Gmap_apply, Fmap_apply, LinearMap.id_apply]
  simp only [LinearEquiv.symm_apply_apply]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · dsimp only
    linear_combination (norm := module) hab • x1
  · dsimp only
    congr 1
    linear_combination (norm := module) hab • y

theorem GF (σ : B1 ≃ₗ[ℤ] B2) (a b s t : ℤ) (hab : a * s + b * t = 1) :
    (Gmap (B3 := B3) σ a b s t) ∘ₗ (Fmap σ a b s t) = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨⟨z1, w2⟩, x3⟩
  obtain ⟨y, rfl⟩ := σ.surjective w2
  rw [LinearMap.comp_apply, Fmap_apply, Gmap_apply, LinearMap.id_apply]
  simp only [LinearEquiv.symm_apply_apply]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · dsimp only
    linear_combination (norm := module) hab • z1
  · dsimp only
    congr 1
    linear_combination (norm := module) hab • y

end maps

end OMA.P_mo_253275

open OMA.P_mo_253275

theorem OMA.solution : type_of% @OMA.S_mo_253275.main := by
  rintro B1 B2 B3 C1 C2 _ _ _ _ _ _ _ _ _ _ hB1 hB2 hB3 hC1 hC2 _ _ _ _ hInd ⟨e⟩
  -- `β₁ ∘ α₁ ≠ 0`
  have n1 : ∃ b : B1, be1 e (al1 e b) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact core hB1 hC2 hInd e hcon
  -- `β₂ ∘ α₂ ≠ 0`, by the same lemma after swapping `B₁` and `B₂`
  have n2 : ∃ b : B2, be2 e (al2 e b) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    refine core hB2 hC2 hInd
      (((LinearEquiv.prodComm ℤ B2 B1).prodCongr (LinearEquiv.refl ℤ B3)).trans e)
      (fun b => ?_)
    first
    | exact hcon b
    | (have hb := hcon b
       rw [be2_apply, al2_apply] at hb
       simpa using hb)
  obtain ⟨b1, hb1⟩ := n1
  obtain ⟨b2, hb2⟩ := n2
  have hal1 : al1 e ≠ 0 := fun h => hb1 (by rw [h, LinearMap.zero_apply, map_zero])
  have hbe1 : be1 e ≠ 0 := fun h => hb1 (by rw [h, LinearMap.zero_apply])
  have hal2 : al2 e ≠ 0 := fun h => hb2 (by rw [h, LinearMap.zero_apply, map_zero])
  have hbe2 : be2 e ≠ 0 := fun h => hb2 (by rw [h, LinearMap.zero_apply])
  have i1 := inj_of_ne_zero hB1 _ hal1
  have j1 := inj_of_ne_zero hC1 _ hbe1
  have i2 := inj_of_ne_zero hB2 _ hal2
  have j2 := inj_of_ne_zero hC1 _ hbe2
  obtain ⟨σ⟩ := iso_of_inj hB1 hB2 (be2 e ∘ₗ al1 e) (be1 e ∘ₗ al2 e) (j2.comp i1) (j1.comp i2)
  -- the image of `C₁` in `B₁ ⊕ B₁` is cut out by one primitive integer relation
  have hpos : 0 < Module.rank ℤ C1 := by rw [hC1]; exact zero_lt_one
  obtain ⟨c0, hc0⟩ := rank_pos_iff_exists_ne_zero.mp hpos
  obtain ⟨s, t, hcop, hst⟩ := dep_coprime hB1 (be1 e c0) (σ.symm (be2 e c0))
  obtain ⟨a, b, hab⟩ := hcop
  have hrel : ∀ c : C1, s • be1 e c + t • σ.symm (be2 e c) = 0 := by
    intro c
    obtain ⟨n, m, hn, hnm⟩ := relnz hC1 hc0 c
    have e1 : be1 e (n • c) = m • be1 e c0 := by rw [hnm, map_smul]
    have e2 : σ.symm (be2 e (n • c)) = m • σ.symm (be2 e c0) := by
      rw [hnm, map_smul, map_smul]
    rw [map_smul] at e1
    rw [map_smul, map_smul] at e2
    apply smul_right_injective B1 hn
    show n • (s • be1 e c + t • σ.symm (be2 e c)) = n • 0
    linear_combination (norm := module) s • e1 + t • e2 + m • hst
  -- change coordinates on `B₁ × B₂` by a unimodular matrix: then `A ⊆ B₂ ⊕ B₃`
  refine core hB1 hC2 hInd
    ((LinearEquiv.ofLinearMap (Fmap σ a b s t) (Gmap σ a b s t) (FG σ a b s t hab)
      (GF σ a b s t hab)).trans e) (fun b0 => ?_)
  first
  | exact hrel _
  | (rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_ofLinearMap,
      LinearEquiv.coe_ofLinearMap, Gmap_apply]
     exact hrel _)
