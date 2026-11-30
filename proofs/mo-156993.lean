import OMAStatements.S_mo_156993
import Mathlib

/-!
Disproof. Credit: the MO answer to question 156993 points out that the claim fails in
general (its example is `Add(ω, λ)` for `κ = ω`) and that `P` must at least collapse
cardinals. Here we use a simpler counterexample: with `κ = ℵ₀` and `λ = ℵ₀⁺`, let `P` be
the set of conditions whose domain is contained in a fixed point `x₀`. Then `#P = λ`, `P` is
`<κ`-closed, and every one-point condition `{(x₀, a)}` is an atom of `P`. Atoms transfer
through dense embeddings (push forward along `P → R`, pull back along `Coll → R`), but
`Coll(κ, λ)` is atomless, so `P` and `Coll(κ, λ)` are not forcing equivalent.
-/

open Cardinal OMA.S_mo_156993

namespace OMA.P_mo_156993

open Classical

/-- `p` is an atom for `r`: any two extensions of `p` are compatible. -/
def IsAtom {A : Type} (r : A → A → Prop) (p : A) : Prop :=
  ∀ q1 q2, r q1 p → r q2 p → Compat r q1 q2

theorem atom_push {A R : Type} (rA : A → A → Prop) (rR : R → R → Prop)
    (hA : Transitive rA) (hR : Reflexive rR) (hRt : Transitive rR) (e : A → R)
    (he : IsDenseEmb rA rR e) (p : A) (hp : IsAtom rA p) : IsAtom rR (e p) := by
  obtain ⟨he1, he2, he3⟩ := he
  intro r1 r2 h1 h2
  obtain ⟨q1, hq1⟩ := he3 r1
  obtain ⟨q2, hq2⟩ := he3 r2
  have c1 : Compat rA q1 p := by
    by_contra hc
    exact he2 q1 p hc ⟨e q1, hR _, hRt hq1 h1⟩
  have c2 : Compat rA q2 p := by
    by_contra hc
    exact he2 q2 p hc ⟨e q2, hR _, hRt hq2 h2⟩
  obtain ⟨q1', a1, b1⟩ := c1
  obtain ⟨q2', a2, b2⟩ := c2
  obtain ⟨s, s1, s2⟩ := hp q1' q2' b1 b2
  exact ⟨e s, hRt (he1 _ _ (hA s1 a1)) hq1, hRt (he1 _ _ (hA s2 a2)) hq2⟩

theorem atom_pull {B R : Type} (rB : B → B → Prop) (rR : R → R → Prop)
    (hRt : Transitive rR) (f : B → R) (hf : IsDenseEmb rB rR f) (r : R)
    (hr : IsAtom rR r) : ∃ q, IsAtom rB q := by
  obtain ⟨hf1, hf2, hf3⟩ := hf
  obtain ⟨q, hq⟩ := hf3 r
  refine ⟨q, fun q1 q2 h1 h2 => ?_⟩
  by_contra hc
  exact hf2 q1 q2 hc (hr _ _ (hRt (hf1 _ _ h1) hq) (hRt (hf1 _ _ h2) hq))

theorem collLE_trans {κ μ : Cardinal.{0}} {p q r : Coll κ μ} (h1 : CollLE p q)
    (h2 : CollLE q r) : CollLE p r := by
  intro x hx
  have hq : q.1 x ≠ none := by rw [h2 x hx]; exact hx
  rw [h1 x hq, h2 x hx]

theorem collLE_refl {κ μ : Cardinal.{0}} (p : Coll κ μ) : CollLE p p := fun _ _ => rfl

theorem coll_atomless {κ μ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (a b : μ.out) (hab : a ≠ b)
    (q : Coll κ μ) : ¬ IsAtom (@CollLE κ μ) q := by
  classical
  have hS : #(supp q.1) < κ := q.2
  obtain ⟨x, hx⟩ : ∃ x, x ∉ supp q.1 := by
    by_contra hcon
    push_neg at hcon
    have huniv : supp q.1 = Set.univ := Set.eq_univ_of_forall hcon
    have hlt : #(supp q.1) < κ := q.2
    rw [huniv, Cardinal.mk_univ, Cardinal.mk_out] at hlt
    exact lt_irrefl _ hlt
  have hqx : q.1 x = none := by
    simpa [supp] using hx
  have hsupp : ∀ c : μ.out, #(supp (Function.update q.1 x (some c))) < κ := by
    intro c
    have hsub : supp (Function.update q.1 x (some c)) ⊆ insert x (supp q.1) := by
      intro y hy
      by_cases hyx : y = x
      · exact Or.inl hyx
      · right
        simpa [supp, Function.update_apply, hyx] using hy
    calc #(supp (Function.update q.1 x (some c))) ≤ #(insert x (supp q.1) : Set κ.out) :=
          Cardinal.mk_le_mk_of_subset hsub
      _ ≤ #(supp q.1) + 1 := Cardinal.mk_insert_le
      _ < κ := Cardinal.add_lt_of_lt hκ hS (Cardinal.one_lt_aleph0.trans_le hκ)
  let ext : μ.out → Coll κ μ := fun c => ⟨Function.update q.1 x (some c), hsupp c⟩
  have hext_le : ∀ c, CollLE (ext c) q := by
    intro c y hy
    have hyx : y ≠ x := by
      rintro rfl
      exact hy hqx
    show Function.update q.1 x (some c) y = q.1 y
    rw [Function.update_of_ne hyx]
  have hext_x : ∀ c, (ext c).1 x = some c := by
    intro c
    show Function.update q.1 x (some c) x = some c
    simp
  intro hat
  obtain ⟨d, d1, d2⟩ := hat (ext a) (ext b) (hext_le a) (hext_le b)
  have e1 := d1 x (by rw [hext_x]; simp)
  have e2 := d2 x (by rw [hext_x]; simp)
  rw [hext_x] at e1 e2
  rw [e1] at e2
  exact hab (Option.some_injective _ e2)

/-- Conditions whose domain is contained in `{x₀}`. -/
def Pset (κ μ : Cardinal.{0}) (x0 : κ.out) : Set (Coll κ μ) :=
  {p | ∀ x, x ≠ x0 → p.1 x = none}

theorem memP {κ μ : Cardinal.{0}} {x0 : κ.out} {p : Coll κ μ} :
    p ∈ Pset κ μ x0 ↔ ∀ x, x ≠ x0 → p.1 x = none := Iff.rfl

theorem back {κ μ : Cardinal.{0}} {x0 : κ.out} (c s : Pset κ μ x0) (hs0 : s.1.1 x0 ≠ none)
    (h : SubLE (Pset κ μ x0) c s) : SubLE (Pset κ μ x0) s c := by
  intro x hx
  by_cases hx0 : x = x0
  · subst hx0
    exact (h x hs0).symm
  · exact absurd (memP.1 c.2 x hx0) hx

theorem pt_supp {κ μ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (x0 : κ.out) (o : Option μ.out) :
    #(supp (fun x : κ.out => if x = x0 then o else none)) < κ := by
  have hsub : supp (fun x : κ.out => if x = x0 then o else none) ⊆ {x0} := by
    intro y hy
    by_cases hyx : y = x0
    · exact hyx
    · simp [supp, hyx] at hy
  exact ((Set.finite_singleton x0).subset hsub).lt_aleph0.trans_le hκ

/-- The point condition `x₀ ↦ o` as an element of `P`. -/
noncomputable def pt {κ μ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (x0 : κ.out) (o : Option μ.out) :
    Pset κ μ x0 :=
  ⟨⟨fun x => if x = x0 then o else none, pt_supp hκ x0 o⟩, memP.2 fun x hx => by simp [hx]⟩

theorem pt_x0 {κ μ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (x0 : κ.out) (o : Option μ.out) :
    (pt hκ x0 o).1.1 x0 = o := by
  simp [pt]

theorem card_P {κ μ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (hκμ : κ < μ) (x0 : κ.out) :
    #(Pset κ μ x0) = μ := by
  have hinj : Function.Injective (pt (μ := μ) hκ x0) := by
    intro o1 o2 h
    rw [← pt_x0 hκ x0 o1, ← pt_x0 hκ x0 o2, h]
  have hsurj : Function.Surjective (pt (μ := μ) hκ x0) := by
    intro p
    refine ⟨p.1.1 x0, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    funext x
    by_cases hx : x = x0
    · subst hx
      exact pt_x0 hκ x (p.1.1 x)
    · rw [memP.1 p.2 x hx, memP.1 (pt hκ x0 (p.1.1 x0)).2 x hx]
  rw [← Cardinal.mk_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩), Cardinal.mk_option,
    Cardinal.mk_out]
  exact Cardinal.add_one_eq (hκ.trans hκμ.le)

theorem closed_P {κ μ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (x0 : κ.out) :
    LtClosed κ (SubLE (Pset κ μ x0)) := by
  intro C hC _
  by_cases h : ∃ s ∈ C, s.1.1 x0 ≠ none
  · obtain ⟨s, hs, hs0⟩ := h
    refine ⟨s, fun c hc => ?_⟩
    by_cases hcs : c = s
    · subst hcs
      exact collLE_refl _
    · rcases hC hc hs hcs with h1 | h1
      · exact back c s hs0 h1
      · exact h1
  · push_neg at h
    refine ⟨pt hκ x0 none, fun c hc x hx => ?_⟩
    by_cases hx0 : x = x0
    · subst hx0
      exact absurd (h c hc) hx
    · exact absurd (memP.1 c.2 x hx0) hx

theorem P_atom {κ μ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (x0 : κ.out) (a : μ.out) :
    IsAtom (SubLE (Pset κ μ x0)) (pt hκ x0 (some a)) := by
  intro q1 q2 h1 h2
  have hs0 : (pt hκ x0 (some a)).1.1 x0 ≠ none := by rw [pt_x0]; simp
  exact ⟨pt hκ x0 (some a), back q1 _ hs0 h1, back q2 _ hs0 h2⟩

theorem gen (κ μ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) (hκμ : κ < μ) :
    ¬ ∀ P : Set (Coll κ μ), LtClosed κ (SubLE P) → #P = μ →
      ForcingEquiv (SubLE P) (@CollLE κ μ) := by
  intro H
  have hne : Nonempty κ.out := Cardinal.mk_ne_zero_iff.1
    (by rw [Cardinal.mk_out]; exact (Cardinal.aleph0_pos.trans_le hκ).ne')
  have hnt : Nontrivial μ.out := Cardinal.one_lt_iff_nontrivial.1
    (by rw [Cardinal.mk_out]; exact (Cardinal.one_lt_aleph0.trans_le hκ).trans hκμ)
  obtain ⟨a, b, hab⟩ := exists_pair_ne μ.out
  let x0 : κ.out := Classical.choice hne
  obtain ⟨R, rR, hRr, hRt, e, f, he, hf⟩ :=
    H (Pset κ μ x0) (closed_P hκ x0) (card_P hκ hκμ x0)
  have hPt : Transitive (SubLE (Pset κ μ x0)) := fun _ _ _ h1 h2 => collLE_trans h1 h2
  have hR := atom_push _ rR hPt hRr hRt e he _ (P_atom hκ x0 a)
  obtain ⟨q, hq⟩ := atom_pull _ rR hRt f hf _ hR
  exact coll_atomless hκ a b hab q hq

end OMA.P_mo_156993

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156993.main) := by
  intro h
  exact OMA.P_mo_156993.gen ℵ₀ (Order.succ ℵ₀) le_rfl (Order.lt_succ _)
    (h ℵ₀ (Order.succ ℵ₀) le_rfl Cardinal.isRegular_aleph0 (Order.lt_succ _))
