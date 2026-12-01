import OMAStatements.S_mo_488582
import Mathlib

/-!
# Proof for mo-488582: projected corestriction along the `ℤ_p^2`-tower is `p` times cyclotomic
corestriction

Source: https://mathoverflow.net/questions/488582
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Credit: the argument is the one in David Loeffler's answer (the fibres of `A_{n+1} → A_n` have
size `p^2`, those of `G_{n+1} → G_n` have size `p`, so the two composites differ by `p`), and
Chris Wuthrich's answer (both composites send a basis element to a sum over a fibre, counted with
a multiplicity equal to the size of the extra fibre).

Both sides are linear, so it suffices to check basis elements `single σ 1`. The fibre of
`A_{n+1} → A_n` over `σ` is the product of the fibres of `G_{n+1} → G_n` over `σ.1` and `σ.2`,
so the left side is `#(fibre over σ.2) • ∑_{redG a = σ.1} single a 1`. Every fibre of the
surjective reduction `ℤ/p^(n+1) → ℤ/p^n` is a translate of the kernel, so all fibres have the
same size `k`, and `p^(n+1) = p^n * k` gives `k = p`.
-/

open OMA.S_mo_488582

namespace OMA.P_mo_488582

theorem proj_single (p : ℕ) [Fact p.Prime] {X Y : Type} (f : X → Y) (x : X) (r : ℤ_[p]) :
    proj p f (AddMonoidAlgebra.single x r) = AddMonoidAlgebra.single (f x) r :=
  AddMonoidAlgebra.mapDomainLinearMap_single f r x

theorem cor_single (p : ℕ) [Fact p.Prime] {X Y : Type} [Fintype X] [DecidableEq Y]
    (π : X → Y) (y : Y) (r : ℤ_[p]) :
    cor p π (AddMonoidAlgebra.single y r) =
      r • ∑ x ∈ Finset.univ.filter (fun x => π x = y), AddMonoidAlgebra.single x (1 : ℤ_[p]) := by
  unfold cor
  rw [LinearMap.comp_apply]
  exact Finsupp.linearCombination_single _ _ _

theorem res_apply (p n : ℕ) (τ : An p n) : res p n τ = τ.1 := rfl

/-- Every fibre of the reduction `ℤ/p^(n+1) → ℤ/p^n` has exactly `p` elements. -/
theorem fiber_card (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (c : ZMod (p ^ n)) :
    (Finset.univ.filter (fun b : ZMod (p ^ (n + 1)) => redG p n b = c)).card = p := by
  have hfib : ∀ c : ZMod (p ^ n),
      (Finset.univ.filter (fun b : ZMod (p ^ (n + 1)) => redG p n b = c)).card =
        (Finset.univ.filter (fun b : ZMod (p ^ (n + 1)) => redG p n b = 0)).card := by
    intro c
    obtain ⟨b0, hb0⟩ := ZMod.ringHom_surjective (redG p n) c
    apply Finset.card_nbij' (fun b => b - b0) (fun b => b + b0)
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [map_sub, hb, hb0, sub_self]
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [map_add, hb, hb0, zero_add]
    · intro b _
      simp
    · intro b _
      simp
  have htot : (Finset.univ : Finset (ZMod (p ^ (n + 1)))).card =
      ∑ c : ZMod (p ^ n),
        (Finset.univ.filter (fun b : ZMod (p ^ (n + 1)) => redG p n b = c)).card :=
    Finset.card_eq_sum_card_fiberwise (fun b _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have h1 : (Finset.univ : Finset (ZMod (p ^ (n + 1)))).card = p ^ (n + 1) := by
    rw [Finset.card_univ]
    exact ZMod.card _
  have h2 : (Finset.univ : Finset (ZMod (p ^ n))).card = p ^ n := by
    rw [Finset.card_univ]
    exact ZMod.card _
  rw [Finset.sum_congr rfl (fun c (_ : c ∈ Finset.univ) => hfib c), Finset.sum_const,
    h1, h2, smul_eq_mul] at htot
  have htot' : p ^ n * p = p ^ n *
      (Finset.univ.filter (fun b : ZMod (p ^ (n + 1)) => redG p n b = 0)).card := by
    rw [← pow_succ]
    exact htot
  have hk := (Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos n) htot').symm
  exact (hfib c).trans hk

/-- The fibre of `A_{n+1} → A_n` over `σ` is the product of the two coordinate fibres. -/
theorem fiber_prod (p n : ℕ) [Fact p.Prime] (σ : An p n) :
    Finset.univ.filter (fun τ : An p (n + 1) => redA p n τ = σ) =
      (Finset.univ.filter (fun a : ZMod (p ^ (n + 1)) => redG p n a = σ.1)) ×ˢ
        (Finset.univ.filter (fun b : ZMod (p ^ (n + 1)) => redG p n b = σ.2)) := by
  ext τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  exact Prod.ext_iff

end OMA.P_mo_488582

open OMA.P_mo_488582

theorem OMA.solution : type_of% @OMA.S_mo_488582.main := by
  intro p _ n x
  have key : (proj p (res p (n + 1))) ∘ₗ (cor p (redA p n)) =
      (p : ℤ_[p]) • ((cor p (redG p n)) ∘ₗ (proj p (res p n))) := by
    apply AddMonoidAlgebra.lhom_ext'
    intro σ
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, AddMonoidAlgebra.lsingle_apply,
      cor_single, proj_single, one_smul, map_sum, res_apply]
    rw [fiber_prod, Finset.sum_product]
    simp only [Finset.sum_const, fiber_card]
    rw [← Finset.smul_sum]
    exact (Nat.cast_smul_eq_nsmul ℤ_[p] p _).symm
  have h := LinearMap.congr_fun key x
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply] using h
