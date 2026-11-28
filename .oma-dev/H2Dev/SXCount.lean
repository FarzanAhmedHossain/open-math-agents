import H2Dev.SXRoot
import H2Dev.SXAutSeq
import H2Dev.SXLift
import H2Dev.SXParam
import H2Dev.SXAction

/-!
# SXCount: Prop 2.4 counting and the orbit–stabilizer Aut-moment identity (Su–Xia (19))

Package `P-count`. Blueprint §8 (SX-C1 … SX-C5).
-/

namespace SuXia
open CategoryTheory

variable (p : ℕ) [hp : Fact p.Prime]

open scoped Classical

attribute [local instance] finite_mulAut


lemma card_mulAut_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (MulAut G) = Nat.card (MulAut H) :=
  Nat.card_congr
    { toFun := fun a => (e.symm.trans a).trans e
      invFun := fun b => (e.trans b).trans e.symm
      left_inv := fun a => by ext; simp
      right_inv := fun b => by ext; simp }

lemma exists_rep {d s : ℕ} (x : rootClasses p d s) :
    ∃ y : Param p d s, ∃ G : FiniteGrp.{0}, Quotient.mk _ G = x.1 ∧ IsRoot p G ∧ Presents p G y := by
  obtain ⟨G, ⟨hG, hd, hs⟩, hx⟩ := x.2
  obtain ⟨y, hy⟩ := exists_presents hG hd hs
  exact ⟨y, G, hx, hG, hy⟩

/-- A chosen parameter of a root class. -/
noncomputable def rep {d s : ℕ} (x : rootClasses p d s) : Param p d s :=
  Classical.choose (exists_rep p x)

lemma rep_spec {d s : ℕ} (x : rootClasses p d s) :
    ∃ G : FiniteGrp.{0}, Quotient.mk _ G = x.1 ∧ IsRoot p G ∧ Presents p G (rep p x) :=
  Classical.choose_spec (exists_rep p x)

lemma rep_inj {d s : ℕ} {x x' : rootClasses p d s} (h : SameOrbit (rep p x) (rep p x')) :
    x = x' := by
  obtain ⟨G, hGx, hG, hy⟩ := rep_spec p x
  obtain ⟨G', hGx', hG', hy'⟩ := rep_spec p x'
  obtain ⟨e⟩ := nonempty_mulEquiv_of_sameOrbit hG hG' hy hy' h
  apply Subtype.ext
  rw [← hGx, ← hGx']
  exact Quotient.sound ⟨InducedCategory.isoMk (MulEquiv.toGrpIso e)⟩

lemma rep_injective {d s : ℕ} : Function.Injective (rep p (d := d) (s := s)) :=
  fun _ _ h => rep_inj p (h ▸ ⟨1, act_one _⟩)

noncomputable instance instFintypeParam (d s : ℕ) : Fintype (Param p d s) :=
  @Fintype.ofFinite _ (finite_param d s)

noncomputable instance instFintypeGam (d s : ℕ) : Fintype (Gam p d s) :=
  @Fintype.ofFinite _ (finite_gam d s)

lemma card_sigma_eq_sum (S : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0}))) [Fintype S] (t : ℕ) :
    Nat.card (Σ x : S, Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0}))
      = ∑ x : S, Nat.card (MulAut (Quotient.out x.1 : FiniteGrp.{0})) ^ t := by
  rw [Nat.card_sigma]
  simp [Nat.card_fun]

lemma card_sigma_eq_finset (S : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0}))) (hS : S.Finite) (t : ℕ) :
    Nat.card (Σ x : S, Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0}))
      = ∑ x ∈ hS.toFinset, Nat.card (MulAut (Quotient.out x : FiniteGrp.{0})) ^ t := by
  have := hS.fintype
  rw [card_sigma_eq_sum]
  exact (Finset.sum_subtype (p := fun x => x ∈ S) hS.toFinset (fun x => hS.mem_toFinset)
    (fun x => Nat.card (MulAut (Quotient.out x : FiniteGrp.{0})) ^ t)).symm

lemma sum_biUnion_le' {ι α : Type*} [DecidableEq α] (s : Finset ι) (T : ι → Finset α)
    (g : α → ℕ) : ∑ x ∈ s.biUnion T, g x ≤ ∑ i ∈ s, ∑ x ∈ T i, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    calc ∑ x ∈ T a ∪ s.biUnion T, g x ≤ ∑ x ∈ T a, g x + ∑ x ∈ s.biUnion T, g x := by
          rw [← Finset.sum_union_inter]; exact Nat.le_add_right _ _
      _ ≤ _ := Nat.add_le_add_left ih _

/-- Orbit finset. -/
noncomputable def orbF {d s : ℕ} (y : Param p d s) : Finset (Param p d s) :=
  Finset.univ.filter (fun y' => y' ∈ MulAction.orbit (Gam p d s) y)

lemma card_orbF_mul {d s : ℕ} (y y' : Param p d s) (h : y' ∈ orbF p y) :
    (orbF p y).card * Nat.card (stab y') = Nat.card (Gam p d s) := by
  have hy' : y' ∈ MulAction.orbit (Gam p d s) y := by simpa [orbF] using h
  rw [← card_orbit_mul_card_stab y', MulAction.orbit_eq_iff.mpr hy']
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

lemma sum_stab_orbF {d s : ℕ} (y : Param p d s) :
    ∑ y' ∈ orbF p y, Nat.card (stab y') = Nat.card (Gam p d s) := by
  have hy : y ∈ orbF p y := by simp [orbF, MulAction.mem_orbit_self]
  have hpos : 0 < (orbF p y).card := Finset.card_pos.mpr ⟨y, hy⟩
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun y' hy' => card_orbF_mul p y y' hy'),
    Finset.sum_const, smul_eq_mul]

lemma per_class {d s : ℕ} (t : ℕ) (x : rootClasses p d s) :
    Nat.card (Gam p d s) * Nat.card (MulAut (Quotient.out x.1 : FiniteGrp.{0})) ^ t
      ≤ ∑ y' ∈ orbF p (rep p x), p ^ (d * s * t) * Nat.card (stab y') ^ (t + 1) := by
  obtain ⟨G, hGx, hG, hy⟩ := rep_spec p x
  have hA : Nat.card (MulAut (Quotient.out x.1 : FiniteGrp.{0})) = Nat.card (MulAut G) := by
    obtain ⟨e⟩ := exists_mulEquiv_out G
    rw [← hGx]; exact card_mulAut_congr e
  rw [hA, ← sum_stab_orbF, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro y' hy'
  have hy'' : y' ∈ MulAction.orbit (Gam p d s) (rep p x) := by simpa [orbF] using hy'
  obtain ⟨g, rfl⟩ := hy''
  have hb := card_mulAut_le hG (presents_act hy g)
  calc Nat.card (stab (g • rep p x)) * Nat.card (MulAut G) ^ t
      ≤ Nat.card (stab (g • rep p x)) * (p ^ (d * s) * Nat.card (stab (act g (rep p x)))) ^ t :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb t)
    _ = _ := by simp only [smul_eq_act]; rw [mul_pow, ← pow_mul]; ring

/-- SX-C1: finiteness of root class sets. -/
theorem rootClasses_finite (d s : ℕ) : (rootClasses p d s).Finite := by
  have := finite_param (p := p) d s
  rw [← Set.finite_coe_iff]
  exact Finite.of_injective _ (rep_injective p)

/-- SX-C2 (Prop 2.4 ⇒ `B_p(d,s) ≤ |P*/Γ| ≤ p^{sD_d}`). -/
theorem B_le (d s : ℕ) : B p d s ≤ p ^ (s * Dd d) := by
  have := finite_param (p := p) d s
  unfold B
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_injective _ (rep_injective p)).trans (card_param_le d s)

/-- SX-C3 (Su–Xia (19), upper form):
`|Γ| · Σ_{classes} |Aut|^t ≤ p^{dst} Σ_{y ∈ P*} |Γ_y|^{t+1}`. -/
theorem aut_moment_ds (d s t : ℕ) :
    Nat.card (Gam p d s) *
        Nat.card (Σ x : rootClasses p d s, Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0}))
      ≤ p ^ (d * s * t) * ∑ᶠ y ∈ {y : Param p d s | Adm y}, Nat.card (stab y) ^ (t + 1) := by
  have := (rootClasses_finite p d s).fintype
  rw [card_sigma_eq_sum, Finset.mul_sum]
  have hT := Set.toFinite {y : Param p d s | Adm y}
  rw [finsum_mem_eq_finite_toFinset_sum _ hT, Finset.mul_sum]
  have hdisj : (Set.univ : Set (rootClasses p d s)).PairwiseDisjoint (fun x => orbF p (rep p x)) := by
    intro x _ x' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y h1 h2
    have h1' : y ∈ MulAction.orbit (Gam p d s) (rep p x) := by simpa [orbF] using h1
    have h2' : y ∈ MulAction.orbit (Gam p d s) (rep p x') := by simpa [orbF] using h2
    apply hne
    apply rep_inj p
    rw [sameOrbit_iff_mem_orbit, ← MulAction.orbit_eq_iff.mpr h1', MulAction.orbit_eq_iff.mpr h2']
    exact MulAction.mem_orbit_self _
  calc ∑ x : rootClasses p d s, Nat.card (Gam p d s) *
          Nat.card (MulAut (Quotient.out x.1 : FiniteGrp.{0})) ^ t
      ≤ ∑ x : rootClasses p d s, ∑ y' ∈ orbF p (rep p x),
          p ^ (d * s * t) * Nat.card (stab y') ^ (t + 1) :=
        Finset.sum_le_sum (fun x _ => per_class p t x)
    _ = ∑ y' ∈ Finset.univ.biUnion (fun x => orbF p (rep p x)),
          p ^ (d * s * t) * Nat.card (stab y') ^ (t + 1) := by
        rw [Finset.sum_biUnion (by simpa using hdisj)]
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset
        intro y' hy'
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hy'
        obtain ⟨x, hx⟩ := hy'
        have hx' : y' ∈ MulAction.orbit (Gam p d s) (rep p x) := by simpa [orbF] using hx
        obtain ⟨g, rfl⟩ := hx'
        obtain ⟨G, -, hG, hy⟩ := rep_spec p x
        rw [Set.Finite.mem_toFinset]
        exact adm_of_presents hG (presents_act hy g)

/-- SX-C4: roots of order `p^m` split by `(d,s)` with `d + s = m`. -/
theorem rootClassesOrd_eq (m : ℕ) :
    rootClassesOrd p m = ⋃ d ∈ Finset.range (m + 1), rootClasses p d (m - d) := by
  ext x
  simp only [rootClassesOrd, rootClasses, Set.mem_image, Set.mem_iUnion, Finset.mem_range,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨G, ⟨hG, hcard⟩, rfl⟩
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini G)
    rw [hcard] at h
    obtain ⟨d, hdm, hd⟩ := (Nat.dvd_prime_pow hp.out).1 (Dvd.intro _ h.symm)
    have h2 : p ^ d * p ^ (m - d) = p ^ d * Nat.card (frattini G) := by
      rw [← pow_add, Nat.add_sub_cancel' hdm, h, hd]
    have hs := Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos d) h2
    exact ⟨d, by omega, G, ⟨hG, hd, hs.symm⟩, rfl⟩
  · rintro ⟨d, hd, G, ⟨hG, h1, h2⟩, rfl⟩
    refine ⟨G, ⟨hG, ?_⟩, rfl⟩
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini G), h1, h2, ← pow_add]
    congr 1; omega

/-- SX-C5: `R_p(m) ≤ Σ_{d ≤ m} B_p(d, m−d)`. -/
theorem R_le_sum (m : ℕ) : R p m ≤ ∑ d ∈ Finset.range (m + 1), B p d (m - d) := by
  unfold R B
  rw [rootClassesOrd_eq]
  exact Finset.set_ncard_biUnion_le _ _

/-- SX-C6: the Aut moment over roots of order `p^m` splits over `d`. -/
theorem autMoment_ord_le_sum (m t : ℕ) :
    Nat.card (Σ x : rootClassesOrd p m, Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0}))
      ≤ ∑ d ∈ Finset.range (m + 1),
          Nat.card (Σ x : rootClasses p d (m - d), Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0})) := by
  rw [rootClassesOrd_eq]
  have hfin := fun d => rootClasses_finite p d (m - d)
  have hU : (⋃ d ∈ Finset.range (m + 1), rootClasses p d (m - d)).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) (fun d _ => hfin d)
  rw [card_sigma_eq_finset _ hU]
  simp only [card_sigma_eq_finset _ (hfin _)]
  refine le_trans (Finset.sum_le_sum_of_subset ?_) (sum_biUnion_le' _ (fun d => (hfin d).toFinset) _)
  intro x hx
  simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, Finset.mem_biUnion] at hx ⊢
  obtain ⟨d, hd, hx⟩ := hx
  exact ⟨d, hd, hx⟩

end SuXia
