import OMAStatements.S_mo_425043

/-!
# mo-425043: an infinite minimal structure with the independence property

Source: https://mathoverflow.net/questions/425043
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain
Credit: the idea of using a disjoint union of finite Boolean pieces is from the sole answer on
MathOverflow; the Boolean cube variant with the ternary interval relation follows the plan in the
statement file.

The structure `Pt` is the disjoint union over `D : ℕ` of the cubes `{0,1}^D` (a point is a pair
`(D, s)` with `s ⊆ range D`), with one ternary relation `I x y z`: the three points lie in the same
cube and `z` lies coordinatewise between `x` and `y`.

* IP: in the cube of dimension `k`, the point `e_i` lies between `0` and `1_S` iff `i ∈ S`.
* Minimality: an Ehrenfeucht-Fraisse argument. Two tuples are related at level `r` when they have
  the same cube pattern and, cube by cube, the numbers of coordinates (columns) showing each
  0/1 pattern agree or are both at least `2 ^ r`. Such tuples satisfy the same formulas of
  quantifier depth at most `r`. A translation of one cube (xor with a fixed point) is an
  automorphism, so every point outside the cubes of the parameters behaves like the zero point of
  its cube, and all zero points of large cubes avoiding the parameters agree on a given formula.
-/

open FirstOrder FirstOrder.Language Set

noncomputable section

namespace OMA.P_mo_425043

open Classical

open OMA.S_mo_425043

/-- Points: a dimension and a subset of `range dimension`. -/
abbrev Pt : Type := {p : ℕ × Finset ℕ // p.2 ⊆ Finset.range p.1}

theorem pt_ext {x y : Pt} (h1 : x.1.1 = y.1.1) (h2 : x.1.2 = y.1.2) : x = y :=
  Subtype.ext (Prod.ext h1 h2)

/-- The zero point of the cube of dimension `D`. -/
def zpt (D : ℕ) : Pt := ⟨(D, ∅), Finset.empty_subset _⟩

/-- The interval relation, inside one cube. -/
abbrev Ipred (x y z : Pt) : Prop :=
  x.1.1 = y.1.1 ∧ x.1.1 = z.1.1 ∧ ∀ k, (k ∈ x.1.2 ↔ k ∈ y.1.2) → (k ∈ z.1.2 ↔ k ∈ x.1.2)

inductive Rel : ℕ → Type
  | I : Rel 3

def Lc : Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

def relMap : {n : ℕ} → Rel n → (Fin n → Pt) → Prop
  | _, .I, xs => Ipred (xs 0) (xs 1) (xs 2)

instance strc : Lc.Structure Pt where
  funMap := fun {_} f _ => Empty.elim f
  RelMap := fun {_} r xs => relMap r xs

/-! ### The game relation and formulas -/

abbrev Atm {ι : Type} (f g : ι → Pt) : Prop :=
  (∀ i j, f i = f j ↔ g i = g j) ∧ ∀ a b c, Ipred (f a) (f b) (f c) ↔ Ipred (g a) (g b) (g c)

def Game {α : Type} : ℕ → (l : ℕ) → (α → Pt) → (Fin l → Pt) → (α → Pt) → (Fin l → Pt) → Prop
  | 0, _, v, xs, v', xs' => Atm (Sum.elim v xs) (Sum.elim v' xs')
  | q + 1, l, v, xs, v', xs' => Game q l v xs v' xs' ∧
      (∀ c : Pt, ∃ d : Pt, Game q (l + 1) v (Fin.snoc xs c) v' (Fin.snoc xs' d)) ∧
      (∀ d : Pt, ∃ c : Pt, Game q (l + 1) v (Fin.snoc xs c) v' (Fin.snoc xs' d))

theorem game_zero {α : Type} {l : ℕ} {v v' : α → Pt} {xs xs' : Fin l → Pt} :
    Game 0 l v xs v' xs' ↔ Atm (Sum.elim v xs) (Sum.elim v' xs') := Iff.rfl

theorem game_succ {α : Type} {q l : ℕ} {v v' : α → Pt} {xs xs' : Fin l → Pt} :
    Game (q + 1) l v xs v' xs' ↔ Game q l v xs v' xs' ∧
      (∀ c : Pt, ∃ d : Pt, Game q (l + 1) v (Fin.snoc xs c) v' (Fin.snoc xs' d)) ∧
      (∀ d : Pt, ∃ c : Pt, Game q (l + 1) v (Fin.snoc xs c) v' (Fin.snoc xs' d)) := Iff.rfl

theorem game_le {α : Type} (q : ℕ) : ∀ (k : ℕ) {l : ℕ} {v v' : α → Pt} {xs xs' : Fin l → Pt},
    Game (q + k) l v xs v' xs' → Game q l v xs v' xs' := by
  intro k
  induction k with
  | zero => intro l v v' xs xs' h; exact h
  | succ k ih => intro l v v' xs xs' h; exact ih (game_succ.1 h).1

theorem game_atm {α : Type} (q : ℕ) : ∀ {l : ℕ} {v v' : α → Pt} {xs xs' : Fin l → Pt},
    Game q l v xs v' xs' → Atm (Sum.elim v xs) (Sum.elim v' xs') := by
  induction q with
  | zero => intro l v v' xs xs' h; exact h
  | succ q ih => intro l v v' xs xs' h; exact ih (game_succ.1 h).1

theorem term_var {β : Type} (t : Lc.Term β) : ∃ i, ∀ w : β → Pt, t.realize w = w i := by
  cases t with
  | var i => exact ⟨i, fun _ => rfl⟩
  | func f _ => exact Empty.elim f

theorem realize_game {α : Type} : ∀ {l : ℕ} (φ : Lc.BoundedFormula α l), ∃ q : ℕ,
    ∀ (v v' : α → Pt) (xs xs' : Fin l → Pt), Game q l v xs v' xs' →
      (φ.Realize v xs ↔ φ.Realize v' xs') := by
  intro l φ
  induction φ with
  | falsum => exact ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
  | equal t₁ t₂ =>
    obtain ⟨i, hi⟩ := term_var t₁
    obtain ⟨j, hj⟩ := term_var t₂
    refine ⟨0, fun v v' xs xs' h => ?_⟩
    have h0 := (game_atm 0 h).1 i j
    show t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) ↔
      t₁.realize (Sum.elim v' xs') = t₂.realize (Sum.elim v' xs')
    simp only [hi, hj]
    exact h0
  | rel R ts =>
    cases R
    obtain ⟨a, ha⟩ := term_var (ts 0)
    obtain ⟨b, hb⟩ := term_var (ts 1)
    obtain ⟨c, hc⟩ := term_var (ts 2)
    refine ⟨0, fun v v' xs xs' h => ?_⟩
    have h0 := (game_atm 0 h).2 a b c
    show Ipred ((ts 0).realize (Sum.elim v xs)) ((ts 1).realize (Sum.elim v xs))
        ((ts 2).realize (Sum.elim v xs)) ↔
      Ipred ((ts 0).realize (Sum.elim v' xs')) ((ts 1).realize (Sum.elim v' xs'))
        ((ts 2).realize (Sum.elim v' xs'))
    simp only [ha, hb, hc]
    exact h0
  | imp f₁ f₂ ih₁ ih₂ =>
    obtain ⟨q₁, h₁⟩ := ih₁
    obtain ⟨q₂, h₂⟩ := ih₂
    refine ⟨max q₁ q₂, fun v v' xs xs' h => ?_⟩
    obtain ⟨k₁, hk₁⟩ := Nat.exists_eq_add_of_le (le_max_left q₁ q₂)
    obtain ⟨k₂, hk₂⟩ := Nat.exists_eq_add_of_le (le_max_right q₁ q₂)
    have e₁ := h₁ v v' xs xs' (game_le q₁ k₁ (by rw [hk₁] at h; exact h))
    have e₂ := h₂ v v' xs xs' (game_le q₂ k₂ (by rw [hk₂] at h; exact h))
    simp only [BoundedFormula.realize_imp]
    exact imp_congr e₁ e₂
  | all f ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q + 1, fun v v' xs xs' h => ?_⟩
    obtain ⟨_, hf, hb⟩ := game_succ.1 h
    simp only [BoundedFormula.realize_all]
    constructor
    · intro H d
      obtain ⟨c, hc⟩ := hb d
      exact (hq v v' _ _ hc).1 (H c)
    · intro H c
      obtain ⟨d, hd⟩ := hf c
      exact (hq v v' _ _ hd).2 (H d)

/-! ### Column counts -/

abbrev thr (r a b : ℕ) : Prop := a = b ∨ (2 ^ r ≤ a ∧ 2 ^ r ≤ b)

theorem thr_mono {r a b : ℕ} (h : thr (r + 1) a b) : thr r a b := by
  have hp : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨le_trans hp h1, le_trans hp h2⟩

theorem thr_symm {r a b : ℕ} (h : thr r a b) : thr r b a := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨h2, h1⟩

/-- Columns `k < D` showing the pattern `ρ` on the indices whose point lies in cube `D`. -/
def colset {ι : Type} (F : ι → Pt) (D : ℕ) (ρ : ι → Bool) : Finset ℕ :=
  (Finset.range D).filter (fun k => ∀ j, (F j).1.1 = D → decide (k ∈ (F j).1.2) = ρ j)

theorem mem_colset {ι : Type} {F : ι → Pt} {D : ℕ} {ρ : ι → Bool} {k : ℕ} :
    k ∈ colset F D ρ ↔ k < D ∧ ∀ j, (F j).1.1 = D → decide (k ∈ (F j).1.2) = ρ j := by
  unfold colset
  rw [Finset.mem_filter, Finset.mem_range]

def cntD {ι : Type} (F : ι → Pt) (D : ℕ) (ρ : ι → Bool) : ℕ := (colset F D ρ).card

abbrev Inv {ι : Type} (r : ℕ) (F G : ι → Pt) : Prop :=
  (∀ i j, (F i).1.1 = (F j).1.1 ↔ (G i).1.1 = (G j).1.1) ∧ (∀ i, thr r (F i).1.1 (G i).1.1) ∧
    ∀ i ρ, thr r (cntD F (F i).1.1 ρ) (cntD G (G i).1.1 ρ)

theorem inv_mono {ι : Type} {r : ℕ} {F G : ι → Pt} (h : Inv (r + 1) F G) : Inv r F G :=
  ⟨h.1, fun i => thr_mono (h.2.1 i), fun i ρ => thr_mono (h.2.2 i ρ)⟩

theorem inv_symm {ι : Type} {r : ℕ} {F G : ι → Pt} (h : Inv r F G) : Inv r G F :=
  ⟨fun i j => (h.1 i j).symm, fun i => thr_symm (h.2.1 i), fun i ρ => thr_symm (h.2.2 i ρ)⟩

theorem transfer {ι : Type} {F G : ι → Pt} (h : Inv 0 F G) (i : ι) (ρ : ι → Bool) (k : ℕ)
    (hk : k < (F i).1.1)
    (hp : ∀ j, (F j).1.1 = (F i).1.1 → decide (k ∈ (F j).1.2) = ρ j) :
    ∃ k', k' < (G i).1.1 ∧ ∀ j, (G j).1.1 = (G i).1.1 → decide (k' ∈ (G j).1.2) = ρ j := by
  have h1 : 0 < cntD F (F i).1.1 ρ := by
    unfold cntD
    apply Finset.card_pos.2
    exact ⟨k, mem_colset.2 ⟨hk, hp⟩⟩
  have h2 : 0 < cntD G (G i).1.1 ρ := by
    rcases h.2.2 i ρ with h3 | h3
    · omega
    · rw [pow_zero] at h3
      omega
  unfold cntD at h2
  obtain ⟨k', hk'⟩ := Finset.card_pos.1 h2
  exact ⟨k', (mem_colset.1 hk').1, (mem_colset.1 hk').2⟩

theorem atm_eq_dir {ι : Type} {F G : ι → Pt} (h : Inv 0 F G) (i j : ι) (hG : G i = G j) :
    F i = F j := by
  by_contra hne
  have hd : (F i).1.1 = (F j).1.1 := (h.1 i j).2 (congrArg (fun x : Pt => x.1.1) hG)
  have hs : ∃ k, ¬ (k ∈ (F i).1.2 ↔ k ∈ (F j).1.2) := by
    by_contra hc
    push_neg at hc
    exact hne (pt_ext hd (Finset.ext hc))
  obtain ⟨k, hk⟩ := hs
  have hkd : k < (F i).1.1 := by
    by_cases hki : k ∈ (F i).1.2
    · exact Finset.mem_range.1 ((F i).2 hki)
    · have hkj : k ∈ (F j).1.2 := by tauto
      rw [hd]
      exact Finset.mem_range.1 ((F j).2 hkj)
  obtain ⟨k', -, hk'⟩ :=
    transfer h i (fun j' => decide (k ∈ (F j').1.2)) k hkd (fun _ _ => rfl)
  have hGd : (G j).1.1 = (G i).1.1 := by rw [hG]
  have a1 := hk' i rfl
  have a2 := hk' j hGd
  rw [hG] at a1
  exact hk (decide_eq_decide.1 (a1.symm.trans a2))

theorem atm_I_dir {ι : Type} {F G : ι → Pt} (h : Inv 0 F G) (a b c : ι)
    (hG : Ipred (G a) (G b) (G c)) : Ipred (F a) (F b) (F c) := by
  obtain ⟨hab, hac, hk⟩ := hG
  have hab' : (F a).1.1 = (F b).1.1 := (h.1 a b).2 hab
  have hac' : (F a).1.1 = (F c).1.1 := (h.1 a c).2 hac
  refine ⟨hab', hac', ?_⟩
  by_contra hne
  obtain ⟨k, hk2⟩ := not_forall.1 hne
  rw [not_imp] at hk2
  obtain ⟨hk1, hk3⟩ := hk2
  have hkd : k < (F a).1.1 := by
    by_cases hka : k ∈ (F a).1.2
    · exact Finset.mem_range.1 ((F a).2 hka)
    · have hkc : k ∈ (F c).1.2 := by tauto
      rw [hac']
      exact Finset.mem_range.1 ((F c).2 hkc)
  obtain ⟨k', -, hk'⟩ :=
    transfer h a (fun j' => decide (k ∈ (F j').1.2)) k hkd (fun _ _ => rfl)
  have ea := hk' a rfl
  have eb := hk' b hab.symm
  have ec := hk' c hac.symm
  apply hk3
  have iab : (k' ∈ (G a).1.2 ↔ k' ∈ (G b).1.2) :=
    decide_eq_decide.1 (ea.trans ((decide_eq_decide.2 hk1).trans eb.symm))
  have ica := hk k' iab
  exact decide_eq_decide.1 (ec.symm.trans ((decide_eq_decide.2 ica).trans ea))

theorem atm_of_inv {ι : Type} {F G : ι → Pt} (h : Inv 0 F G) : Atm F G :=
  ⟨fun i j => ⟨atm_eq_dir (inv_symm h) i j, atm_eq_dir h i j⟩,
   fun a b c => ⟨atm_I_dir (inv_symm h) a b c, atm_I_dir h a b c⟩⟩

/-! ### The forth step -/

theorem split (r N N' N1 : ℕ) (h : thr (r + 1) N N') (h1 : N1 ≤ N) :
    ∃ N1', N1' ≤ N' ∧ thr r N1 N1' ∧ thr r (N - N1) (N' - N1') := by
  have hp : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
  rcases h with h | ⟨ha, hb⟩
  · subst h
    exact ⟨N1, h1, Or.inl rfl, Or.inl rfl⟩
  · by_cases c1 : N1 < 2 ^ r
    · exact ⟨N1, by omega, Or.inl rfl, Or.inr ⟨by omega, by omega⟩⟩
    · by_cases c2 : N - N1 < 2 ^ r
      · exact ⟨N' - (N - N1), by omega, Or.inr ⟨by omega, by omega⟩, Or.inl (by omega)⟩
      · exact ⟨2 ^ r, by omega, Or.inr ⟨by omega, le_refl _⟩, Or.inr ⟨by omega, by omega⟩⟩

theorem card_split_bool (S : Finset ℕ) (Q : ℕ → Bool) :
    (S.filter (fun k => Q k = true)).card + (S.filter (fun k => Q k = false)).card = S.card := by
  have h := Finset.card_filter_add_card_filter_not (s := S) (fun k => Q k = true)
  have e : (S.filter (fun k => ¬ (Q k = true))) = S.filter (fun k => Q k = false) := by
    ext k
    simp
  rw [← e]
  exact h

theorem choose_T (r : ℕ) (Sf Sg C : Finset ℕ) (h : thr (r + 1) Sf.card Sg.card) :
    ∃ T : Finset ℕ, T ⊆ Sg ∧ ∀ b : Bool,
      thr r ((Sf.filter (fun k => decide (k ∈ C) = b)).card)
        ((Sg.filter (fun k => decide (k ∈ T) = b)).card) := by
  have hs1 := card_split_bool Sf (fun k => decide (k ∈ C))
  obtain ⟨N1', hN1', ht1, ht2⟩ := split r Sf.card Sg.card
    (Sf.filter (fun k => decide (k ∈ C) = true)).card h (Finset.card_filter_le _ _)
  obtain ⟨T, hTs, hTc⟩ := Finset.exists_subset_card_eq hN1'
  refine ⟨T, hTs, fun b => ?_⟩
  have hs2 := card_split_bool Sg (fun k => decide (k ∈ T))
  have hTf : (Sg.filter (fun k => decide (k ∈ T) = true)).card = N1' := by
    rw [← hTc]
    congr 1
    ext k
    simp only [Finset.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hTs h, h⟩⟩
  cases b
  · have e1 : (Sf.filter (fun k => decide (k ∈ C) = false)).card =
        Sf.card - (Sf.filter (fun k => decide (k ∈ C) = true)).card := by omega
    have e2 : (Sg.filter (fun k => decide (k ∈ T) = false)).card = Sg.card - N1' := by omega
    rw [e1, e2]
    exact ht2
  · rw [hTf]
    exact ht1

theorem kcases {ι κ : Type} {e : ι → κ} {z : κ} (hcov : ∀ k, k = z ∨ ∃ i, e i = k)
    (P : κ → Prop) (h1 : P z) (h2 : ∀ i, P (e i)) : ∀ a, P a := by
  intro a
  rcases hcov a with h | ⟨i, h⟩
  · rw [h]; exact h1
  · rw [← h]; exact h2 i

theorem kappa_iff {ι κ : Type} {e : ι → κ} {z : κ} (hcov : ∀ k, k = z ∨ ∃ i, e i = k)
    {f : ι → Pt} {F : κ → Pt} (hF : ∀ i, F (e i) = f i) (D : ℕ) (ρ : κ → Bool) (k : ℕ) :
    (∀ j, (F j).1.1 = D → decide (k ∈ (F j).1.2) = ρ j) ↔
      (((F z).1.1 = D → decide (k ∈ (F z).1.2) = ρ z) ∧
        ∀ i, (f i).1.1 = D → decide (k ∈ (f i).1.2) = (ρ ∘ e) i) := by
  constructor
  · intro h
    refine ⟨h z, fun i => ?_⟩
    rw [← hF i]
    exact h (e i)
  · rintro ⟨h1, h2⟩ j
    rcases hcov j with hj | ⟨i, hj⟩
    · rw [hj]; exact h1
    · rw [← hj, hF i]; exact h2 i

theorem colset_old {ι κ : Type} {e : ι → κ} {z : κ} (hcov : ∀ k, k = z ∨ ∃ i, e i = k)
    {f : ι → Pt} {F : κ → Pt} (hF : ∀ i, F (e i) = f i) {D : ℕ} {ρ : κ → Bool}
    (hz : (F z).1.1 ≠ D) : colset F D ρ = colset f D (ρ ∘ e) := by
  ext k
  rw [mem_colset, mem_colset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, ((kappa_iff hcov hF D ρ k).1 h2).2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (kappa_iff hcov hF D ρ k).2 ⟨fun h => absurd h hz, h2⟩⟩

theorem colset_new {ι κ : Type} {e : ι → κ} {z : κ} (hcov : ∀ k, k = z ∨ ∃ i, e i = k)
    {f : ι → Pt} {F : κ → Pt} (hF : ∀ i, F (e i) = f i) {D : ℕ} {ρ : κ → Bool}
    (hz : (F z).1.1 = D) :
    colset F D ρ = (colset f D (ρ ∘ e)).filter (fun k => decide (k ∈ (F z).1.2) = ρ z) := by
  ext k
  rw [Finset.mem_filter, mem_colset, mem_colset]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := (kappa_iff hcov hF D ρ k).1 h2
    exact ⟨⟨h1, h3.2⟩, h3.1 hz⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, (kappa_iff hcov hF D ρ k).2 ⟨fun _ => h3, h2⟩⟩

def canP {ι : Type} (g : ι → Pt) (Dr : ℕ) (τ : ι → Bool) : ι → Bool :=
  fun i => if (g i).1.1 = Dr then τ i else false

def patP {ι : Type} (g : ι → Pt) (Dr k : ℕ) : ι → Bool :=
  fun i => if (g i).1.1 = Dr then decide (k ∈ (g i).1.2) else false

theorem canP_eq {ι : Type} {g : ι → Pt} {Dr : ℕ} {τ : ι → Bool} {i : ι} (h : (g i).1.1 = Dr) :
    canP g Dr τ i = τ i := by
  show (if (g i).1.1 = Dr then τ i else false) = τ i
  exact if_pos h

theorem forth {ι κ : Type} [Finite ι] (r : ℕ) (e : ι → κ) (z : κ)
    (hcov : ∀ k, k = z ∨ ∃ i, e i = k) (f g : ι → Pt) (hfg : Inv (r + 1) f g)
    (F : κ → Pt) (hF : ∀ i, F (e i) = f i) :
    ∃ d : Pt, ∀ G : κ → Pt, (∀ i, G (e i) = g i) → G z = d → Inv r F G := by
  obtain ⟨Dr, hJ, hthr, hH⟩ : ∃ Dr : ℕ, (∀ i, (f i).1.1 = (F z).1.1 ↔ (g i).1.1 = Dr) ∧
      thr (r + 1) (F z).1.1 Dr ∧ ∀ τ, thr (r + 1) (cntD f (F z).1.1 τ) (cntD g Dr τ) := by
    by_cases h1 : ∃ i1, (f i1).1.1 = (F z).1.1
    · obtain ⟨i1, hi1⟩ := h1
      refine ⟨(g i1).1.1, fun i => ?_, ?_, fun τ => ?_⟩
      · rw [← hi1]; exact hfg.1 i i1
      · rw [← hi1]; exact hfg.2.1 i1
      · rw [← hi1]; exact hfg.2.2 i1 τ
    · push_neg at h1
      have hfull : ∀ (H : ι → Pt) (D : ℕ) (τ : ι → Bool), (∀ i, (H i).1.1 ≠ D) →
          cntD H D τ = D := by
        intro H D τ hD
        unfold cntD
        have hc : colset H D τ = Finset.range D := by
          ext k
          rw [mem_colset, Finset.mem_range]
          exact ⟨fun h' => h'.1, fun h' => ⟨h', fun j hj => absurd hj (hD j)⟩⟩
        rw [hc, Finset.card_range]
      by_cases h2 : ∃ i2, (g i2).1.1 = (F z).1.1
      · obtain ⟨i2, hi2⟩ := h2
        obtain ⟨B, hB⟩ := (Set.finite_range (fun i => (g i).1.1)).bddAbove
        have hB' : ∀ i, (g i).1.1 ≤ B := fun i => hB ⟨i, rfl⟩
        have hbig : 2 ^ (r + 1) ≤ (F z).1.1 := by
          rcases hfg.2.1 i2 with h3 | h3
          · exact absurd (h3.trans hi2) (h1 i2)
          · rw [← hi2]; exact h3.2
        refine ⟨B + 1 + 2 ^ (r + 1), fun i => ⟨fun h => absurd h (h1 i), fun h => ?_⟩,
          Or.inr ⟨hbig, by omega⟩, fun τ => ?_⟩
        · have := hB' i
          omega
        · rw [hfull f _ τ h1, hfull g _ τ (fun i h => by have := hB' i; omega)]
          exact Or.inr ⟨hbig, by omega⟩
      · push_neg at h2
        refine ⟨(F z).1.1, fun i => ⟨fun h => absurd h (h1 i), fun h => absurd h (h2 i)⟩,
          Or.inl rfl, fun τ => ?_⟩
        rw [hfull f _ τ h1, hfull g _ τ h2]
        exact Or.inl rfl
  have hT : ∀ τ : ι → Bool, ∃ T : Finset ℕ, T ⊆ colset g Dr τ ∧ ∀ b : Bool,
      thr r (((colset f (F z).1.1 τ).filter (fun k => decide (k ∈ (F z).1.2) = b)).card)
        (((colset g Dr τ).filter (fun k => decide (k ∈ T) = b)).card) :=
    fun τ => choose_T r _ _ (F z).1.2 (hH τ)
  choose T _hTs hTb using hT
  have hcan_g : ∀ τ, colset g Dr (canP g Dr τ) = colset g Dr τ := by
    intro τ
    ext k
    rw [mem_colset, mem_colset]
    refine and_congr_right (fun _ => forall_congr' (fun i => imp_congr_right (fun h => ?_)))
    rw [canP_eq h]
  have hcan_f : ∀ τ, colset f (F z).1.1 (canP g Dr τ) = colset f (F z).1.1 τ := by
    intro τ
    ext k
    rw [mem_colset, mem_colset]
    refine and_congr_right (fun _ => forall_congr' (fun i => imp_congr_right (fun h => ?_)))
    rw [canP_eq ((hJ i).1 h)]
  obtain ⟨d, hd1, hd2⟩ : ∃ d : Pt, d.1.1 = Dr ∧
      ∀ τ k, k ∈ colset g Dr τ → (k ∈ d.1.2 ↔ k ∈ T (canP g Dr τ)) := by
    refine ⟨⟨(Dr, (Finset.range Dr).filter (fun k => k ∈ T (patP g Dr k))),
      Finset.filter_subset _ _⟩, rfl, fun τ k hk => ?_⟩
    have hpk : patP g Dr k = canP g Dr τ := by
      funext i
      unfold patP canP
      split_ifs with h
      · exact (mem_colset.1 hk).2 i h
      · rfl
    show k ∈ (Finset.range Dr).filter (fun k => k ∈ T (patP g Dr k)) ↔ _
    rw [Finset.mem_filter, hpk]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.2 (mem_colset.1 hk).1, h⟩⟩
  refine ⟨d, fun G hG hGz => ?_⟩
  have hGd : (G z).1.1 = Dr := by rw [hGz, hd1]
  have hnew : ∀ ρ : κ → Bool, thr r (cntD F (F z).1.1 ρ) (cntD G Dr ρ) := by
    intro ρ
    have hb := hTb (canP g Dr (ρ ∘ e)) (ρ z)
    rw [hcan_f, hcan_g] at hb
    unfold cntD
    rw [colset_new hcov hF rfl, colset_new hcov hG hGd]
    convert hb using 2
    apply Finset.filter_congr
    intro k hk
    rw [hGz, decide_eq_decide.2 (hd2 _ k hk)]
  have hold : ∀ i, (f i).1.1 ≠ (F z).1.1 → ∀ ρ : κ → Bool,
      thr r (cntD F (f i).1.1 ρ) (cntD G (g i).1.1 ρ) := by
    intro i hi ρ
    have hgi : (g i).1.1 ≠ Dr := fun h => hi ((hJ i).2 h)
    unfold cntD
    rw [colset_old hcov hF (D := (f i).1.1) (fun h => hi h.symm),
      colset_old hcov hG (D := (g i).1.1) (by rw [hGd]; exact fun h => hgi h.symm)]
    exact thr_mono (hfg.2.2 i (ρ ∘ e))
  refine ⟨kcases hcov _ (kcases hcov _ ?_ ?_) (fun i => kcases hcov _ ?_ ?_),
    kcases hcov _ ?_ ?_, kcases hcov _ ?_ ?_⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · intro j
    rw [hGd, hF j, hG j]
    exact ⟨fun h => ((hJ j).1 h.symm).symm, fun h => ((hJ j).2 h.symm).symm⟩
  · rw [hGd, hF i, hG i]
    exact hJ i
  · intro j
    rw [hF i, hF j, hG i, hG j]
    exact hfg.1 i j
  · rw [hGd]
    exact thr_mono hthr
  · intro i
    rw [hF i, hG i]
    exact thr_mono (hfg.2.1 i)
  · intro ρ
    rw [hGd]
    exact hnew ρ
  · intro i ρ
    rw [hF i, hG i]
    by_cases hi : (f i).1.1 = (F z).1.1
    · rw [hi, (hJ i).1 hi]
      exact hnew ρ
    · exact hold i hi ρ

theorem cov_snoc {α : Type} (l : ℕ) :
    ∀ k : α ⊕ Fin (l + 1), k = Sum.inr (Fin.last l) ∨ ∃ i, Sum.map id Fin.castSucc i = k := by
  intro k
  rcases k with a | i
  · exact Or.inr ⟨Sum.inl a, rfl⟩
  · induction i using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast j => exact Or.inr ⟨Sum.inr j, rfl⟩

theorem elim_snoc_map {α : Type} {l : ℕ} (v : α → Pt) (xs : Fin l → Pt) (c : Pt) :
    ∀ i, Sum.elim v (Fin.snoc xs c : Fin (l + 1) → Pt) (Sum.map id Fin.castSucc i) =
      Sum.elim v xs i := by
  intro i
  rcases i with a | j
  · rfl
  · simp

theorem game_of_inv {α : Type} [Finite α] (q : ℕ) : ∀ (l : ℕ) (v v' : α → Pt)
    (xs xs' : Fin l → Pt), Inv q (Sum.elim v xs) (Sum.elim v' xs') → Game q l v xs v' xs' := by
  induction q with
  | zero => intro l v v' xs xs' h; exact atm_of_inv h
  | succ q ih =>
    intro l v v' xs xs' h
    refine game_succ.2 ⟨ih l v v' xs xs' (inv_mono h), fun c => ?_, fun d => ?_⟩
    · obtain ⟨d, hd⟩ := forth q (Sum.map id Fin.castSucc) (Sum.inr (Fin.last l)) (cov_snoc l)
        (Sum.elim v xs) (Sum.elim v' xs') h (Sum.elim v (Fin.snoc xs c : Fin (l + 1) → Pt))
        (elim_snoc_map v xs c)
      exact ⟨d, ih (l + 1) v v' _ _ (hd (Sum.elim v' (Fin.snoc xs' d : Fin (l + 1) → Pt))
        (elim_snoc_map v' xs' d) (by simp))⟩
    · obtain ⟨c, hc⟩ := forth q (Sum.map id Fin.castSucc) (Sum.inr (Fin.last l)) (cov_snoc l)
        (Sum.elim v' xs') (Sum.elim v xs) (inv_symm h)
        (Sum.elim v' (Fin.snoc xs' d : Fin (l + 1) → Pt)) (elim_snoc_map v' xs' d)
      exact ⟨c, ih (l + 1) v v' _ _ (inv_symm (hc (Sum.elim v (Fin.snoc xs c : Fin (l + 1) → Pt))
        (elim_snoc_map v xs c) (by simp)))⟩

/-! ### Translations of one cube -/

/-- xor with `y` on the cube of `y`, identity elsewhere. -/
def tr (y x : Pt) : Pt :=
  if x.1.1 = y.1.1 then
    ⟨(x.1.1, (Finset.range x.1.1).filter (fun k => ¬ (k ∈ x.1.2 ↔ k ∈ y.1.2))),
      Finset.filter_subset _ _⟩
  else x

theorem tr_d (y x : Pt) : (tr y x).1.1 = x.1.1 := by
  unfold tr
  split_ifs <;> rfl

theorem mem_tr (y x : Pt) (k : ℕ) :
    k ∈ (tr y x).1.2 ↔ (if x.1.1 = y.1.1 then ¬ (k ∈ x.1.2 ↔ k ∈ y.1.2) else k ∈ x.1.2) := by
  unfold tr
  split_ifs with h
  · show k ∈ (Finset.range x.1.1).filter (fun k => ¬ (k ∈ x.1.2 ↔ k ∈ y.1.2)) ↔ _
    rw [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h' => h'.2
    · intro h'
      refine ⟨?_, h'⟩
      by_cases hx : k ∈ x.1.2
      · exact Finset.mem_range.1 (x.2 hx)
      · have hy : k ∈ y.1.2 := by tauto
        rw [h]
        exact Finset.mem_range.1 (y.2 hy)
  · exact Iff.rfl

theorem tr_tr (y x : Pt) : tr y (tr y x) = x := by
  apply pt_ext
  · rw [tr_d, tr_d]
  · ext k
    rw [mem_tr, tr_d, mem_tr]
    split_ifs <;> tauto

theorem tr_inj (y : Pt) : Function.Injective (tr y) := by
  intro a b h
  have h2 := congrArg (tr y) h
  rwa [tr_tr, tr_tr] at h2

theorem Ipred_tr (y a b c : Pt) : Ipred (tr y a) (tr y b) (tr y c) ↔ Ipred a b c := by
  have key : ∀ (a b c : Pt), b.1.1 = a.1.1 → c.1.1 = a.1.1 → ∀ k,
      (((k ∈ (tr y a).1.2 ↔ k ∈ (tr y b).1.2) → (k ∈ (tr y c).1.2 ↔ k ∈ (tr y a).1.2)) ↔
        ((k ∈ a.1.2 ↔ k ∈ b.1.2) → (k ∈ c.1.2 ↔ k ∈ a.1.2))) := by
    intro a b c hb hc k
    rw [mem_tr, mem_tr, mem_tr, hb, hc]
    split_ifs <;> tauto
  unfold Ipred
  rw [tr_d, tr_d, tr_d]
  constructor
  · rintro ⟨hab, hac, h⟩
    exact ⟨hab, hac, fun k => (key a b c hab.symm hac.symm k).1 (h k)⟩
  · rintro ⟨hab, hac, h⟩
    exact ⟨hab, hac, fun k => (key a b c hab.symm hac.symm k).2 (h k)⟩

theorem game_tr {α : Type} (y : Pt) (q : ℕ) :
    ∀ (l : ℕ) (v : α → Pt) (xs : Fin l → Pt), Game q l v xs (tr y ∘ v) (tr y ∘ xs) := by
  induction q with
  | zero =>
    intro l v xs
    show Atm (Sum.elim v xs) (Sum.elim (tr y ∘ v) (tr y ∘ xs))
    rw [← Sum.comp_elim]
    exact ⟨fun i j => ⟨fun h => congrArg (tr y) h, fun h => tr_inj y h⟩,
      fun a b c => (Ipred_tr y _ _ _).symm⟩
  | succ q ih =>
    intro l v xs
    refine game_succ.2 ⟨ih l v xs, fun c => ⟨tr y c, ?_⟩, fun d => ⟨tr y d, ?_⟩⟩
    · have h := ih (l + 1) v (Fin.snoc xs c : Fin (l + 1) → Pt)
      rwa [Fin.comp_snoc] at h
    · have h := ih (l + 1) v (Fin.snoc xs (tr y d) : Fin (l + 1) → Pt)
      rwa [Fin.comp_snoc, tr_tr] at h

/-! ### Minimality -/

theorem cnt_new {ι : Type} (H : ι → Pt) (P : ι → Prop) (D : ℕ) (ρ : ι → Bool)
    (hD : ∀ j, (H j).1.1 = D ↔ P j) (hs : ∀ j, P j → (H j).1.2 = ∅) :
    cntD H D ρ = if (∀ j, P j → ρ j = false) then D else 0 := by
  unfold cntD colset
  split_ifs with hρ
  · rw [Finset.filter_true_of_mem, Finset.card_range]
    intro k _ j hj
    have hPj := (hD j).1 hj
    rw [hs j hPj, hρ j hPj]
    simp
  · obtain ⟨j, hj⟩ := not_forall.1 hρ
    rw [not_imp] at hj
    rw [Finset.filter_false_of_mem, Finset.card_empty]
    intro k _ h
    have h' := h j ((hD j).2 hj.1)
    rw [hs j hj.1] at h'
    have e : decide (k ∈ (∅ : Finset ℕ)) = false := by simp
    exact hj.2 (h'.symm.trans e)

theorem inv_new {ι : Type} (r : ℕ) (F G : ι → Pt) (P : ι → Prop) (D1 D2 : ℕ)
    (h1 : 2 ^ r ≤ D1) (h2 : 2 ^ r ≤ D2)
    (hnew : ∀ i, P i → F i = zpt D1 ∧ G i = zpt D2)
    (hold : ∀ i, ¬ P i → F i = G i ∧ (F i).1.1 ≠ D1 ∧ (F i).1.1 ≠ D2) : Inv r F G := by
  have dF : ∀ i, P i → (F i).1.1 = D1 := fun i h => congrArg (fun x : Pt => x.1.1) (hnew i h).1
  have dG : ∀ i, P i → (G i).1.1 = D2 := fun i h => congrArg (fun x : Pt => x.1.1) (hnew i h).2
  have sF : ∀ i, P i → (F i).1.2 = ∅ := fun i h => congrArg (fun x : Pt => x.1.2) (hnew i h).1
  have sG : ∀ i, P i → (G i).1.2 = ∅ := fun i h => congrArg (fun x : Pt => x.1.2) (hnew i h).2
  have hDF : ∀ j, (F j).1.1 = D1 ↔ P j :=
    fun j => ⟨fun h => Classical.byContradiction (fun hn => (hold j hn).2.1 h), dF j⟩
  have hDG : ∀ j, (G j).1.1 = D2 ↔ P j := fun j =>
    ⟨fun h => Classical.byContradiction (fun hn => (hold j hn).2.2 (by rw [(hold j hn).1]; exact h)),
      dG j⟩
  refine ⟨fun i j => ?_, fun i => ?_, fun i ρ => ?_⟩
  · by_cases hi : P i <;> by_cases hj : P j
    · simp [dF i hi, dF j hj, dG i hi, dG j hj]
    · have hh := hold j hj
      rw [dF i hi, dG i hi, ← hh.1]
      exact ⟨fun h => absurd h.symm hh.2.1, fun h => absurd h.symm hh.2.2⟩
    · have hh := hold i hi
      rw [dF j hj, dG j hj, ← hh.1]
      exact ⟨fun h => absurd h hh.2.1, fun h => absurd h hh.2.2⟩
    · rw [← (hold i hi).1, ← (hold j hj).1]
  · by_cases hi : P i
    · rw [dF i hi, dG i hi]
      exact Or.inr ⟨h1, h2⟩
    · rw [(hold i hi).1]
      exact Or.inl rfl
  · by_cases hi : P i
    · rw [dF i hi, dG i hi, cnt_new F P D1 ρ hDF sF, cnt_new G P D2 ρ hDG sG]
      split_ifs
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl rfl
    · rw [← (hold i hi).1]
      unfold cntD
      apply Or.inl
      congr 1
      ext k
      rw [mem_colset, mem_colset]
      refine and_congr_right (fun _ => forall_congr' (fun j => ?_))
      by_cases hj : P j
      · rw [dF j hj, dG j hj]
        exact ⟨fun _ h => absurd h.symm (hold i hi).2.2, fun _ h => absurd h.symm (hold i hi).2.1⟩
      · rw [(hold j hj).1]

theorem finite_dims (Ds : Finset ℕ) : {x : Pt | x.1.1 ∈ Ds}.Finite := by
  have hfin : (Subtype.val ⁻¹'
      (↑(Ds ×ˢ (Finset.range (Ds.sup id + 1)).powerset) : Set (ℕ × Finset ℕ)) : Set Pt).Finite := by
    apply (Finset.finite_toSet _).preimage
    intro a _ b _ h
    exact Subtype.ext h
  apply hfin.subset
  intro x hx
  have hx' : x.1.1 ∈ Ds := hx
  have hle : x.1.1 ≤ Ds.sup id := Finset.le_sup (f := id) hx'
  simp only [Set.mem_preimage, Finset.coe_product, Set.mem_prod, Finset.mem_coe,
    Finset.mem_product, Finset.mem_powerset]
  refine ⟨hx', ?_⟩
  intro k hk
  have := Finset.mem_range.1 (x.2 hk)
  rw [Finset.mem_range]
  omega

theorem minimal : IsMinimal Lc Pt := by
  intro n φ p
  obtain ⟨q, hq⟩ := realize_game φ
  obtain ⟨M0, hM0⟩ : ∃ M : ℕ, ∀ i, (p i).1.1 ≤ M :=
    ⟨Finset.univ.sup (fun i => (p i).1.1), fun i => Finset.le_sup (Finset.mem_univ i)⟩
  have e0 : ∀ (w : Fin n ⊕ Unit → Pt) (xs : Fin 0 → Pt),
      φ.Realize w ↔ BoundedFormula.Realize φ w xs :=
    fun w xs => Iff.of_eq (congrArg (BoundedFormula.Realize φ w) (Subsingleton.elim _ _))
  have key : ∀ x : Pt, 2 ^ q ≤ x.1.1 → (∀ i, (p i).1.1 ≠ x.1.1) →
      (φ.Realize (Sum.elim p (fun _ => x)) ↔
        φ.Realize (Sum.elim p (fun _ => zpt (2 ^ q + M0 + 1)))) := by
    intro x hx hpx
    rw [e0 _ default, e0 _ default]
    have h1 := hq _ _ _ _ (game_tr x q 0 (Sum.elim p (fun _ => x)) default)
    have e1 : tr x ∘ Sum.elim p (fun _ => x) = Sum.elim p (fun _ => zpt x.1.1) := by
      funext w
      rcases w with i | u
      · show tr x (p i) = p i
        unfold tr
        rw [if_neg (hpx i)]
      · show tr x x = zpt x.1.1
        unfold tr
        rw [if_pos rfl]
        apply pt_ext
        · rfl
        · ext k
          simp [zpt]
    rw [e1, Subsingleton.elim (tr x ∘ default) default] at h1
    rw [h1]
    apply hq
    apply game_of_inv
    apply inv_new q _ _ (fun w => w = Sum.inl (Sum.inr ())) x.1.1 (2 ^ q + M0 + 1) hx (by omega)
    · intro w hw
      have hw' : w = Sum.inl (Sum.inr ()) := hw
      subst hw'
      exact ⟨rfl, rfl⟩
    · intro w hw
      rcases w with (i | u) | j
      · refine ⟨rfl, fun h => hpx i h, fun h => ?_⟩
        have := hM0 i
        change (p i).1.1 = 2 ^ q + M0 + 1 at h
        omega
      · exact absurd rfl hw
      · exact j.elim0
  have hBfin : Set.Finite {x : Pt | x.1.1 < 2 ^ q ∨ ∃ i, (p i).1.1 = x.1.1} := by
    apply (finite_dims (Finset.range (2 ^ q) ∪ Finset.univ.image (fun i => (p i).1.1))).subset
    intro x hx
    simp only [Set.mem_setOf_eq, Finset.mem_union, Finset.mem_range, Finset.mem_image,
      Finset.mem_univ, true_and] at hx ⊢
    exact hx
  have hgood : ∀ x : Pt, x ∉ {x : Pt | x.1.1 < 2 ^ q ∨ ∃ i, (p i).1.1 = x.1.1} →
      (φ.Realize (Sum.elim p (fun _ => x)) ↔
        φ.Realize (Sum.elim p (fun _ => zpt (2 ^ q + M0 + 1)))) := by
    intro x hx
    simp only [Set.mem_setOf_eq, not_or, not_lt, not_exists] at hx
    exact key x hx.1 hx.2
  dsimp only
  by_cases ht : φ.Realize (Sum.elim p (fun _ => zpt (2 ^ q + M0 + 1)))
  · right
    apply hBfin.subset
    intro x hx
    by_contra hxB
    exact hx ((hgood x hxB).2 ht)
  · left
    apply hBfin.subset
    intro x hx
    by_contra hxB
    exact ht ((hgood x hxB).1 hx)

/-! ### Independence property -/

def aP (k : ℕ) (i : Fin k) : Pt :=
  ⟨(k, {i.1}), Finset.singleton_subset_iff.2 (Finset.mem_range.2 i.2)⟩

def bS (k : ℕ) (S : Set (Fin k)) : Pt :=
  ⟨(k, (Finset.range k).filter (fun m => ∃ h : m < k, (⟨m, h⟩ : Fin k) ∈ S)),
    Finset.filter_subset _ _⟩

theorem ip : HasIP Lc Pt := by
  refine ⟨1, 2, BoundedFormula.rel (Rel.I : Lc.Relations 3)
    ![Term.var (Sum.inl (Sum.inr 0)), Term.var (Sum.inl (Sum.inr 1)),
      Term.var (Sum.inl (Sum.inl 0))],
    fun k => ⟨fun i _ => aP k i, fun S => ![zpt k, bS k S], fun i S => ?_⟩⟩
  change Ipred (zpt k) (bS k S) (aP k i) ↔ i ∈ S
  have hz : ∀ m, m ∉ (zpt k).1.2 := fun m => by simp [zpt]
  have hb : ∀ m, m ∈ (bS k S).1.2 ↔ ∃ h : m < k, (⟨m, h⟩ : Fin k) ∈ S := by
    intro m
    show m ∈ (Finset.range k).filter (fun m => ∃ h : m < k, (⟨m, h⟩ : Fin k) ∈ S) ↔ _
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have ha : ∀ m, m ∈ (aP k i).1.2 ↔ m = i.1 := fun m => by
    show m ∈ ({i.1} : Finset ℕ) ↔ _
    exact Finset.mem_singleton
  constructor
  · rintro ⟨-, -, h⟩
    by_contra hi
    have h2 := h i.1 ⟨fun hm => absurd hm (hz _),
      fun hm => absurd ((hb _).1 hm) (fun ⟨_, h'⟩ => hi h')⟩
    exact hz _ (h2.1 ((ha _).2 rfl))
  · intro hi
    refine ⟨rfl, rfl, fun m hm => ?_⟩
    have hmb : m ∉ (bS k S).1.2 := fun h' => hz m (hm.2 h')
    constructor
    · intro h'
      exfalso
      rw [ha] at h'
      subst h'
      exact hmb ((hb _).2 ⟨i.2, hi⟩)
    · intro h'
      exact absurd h' (hz m)

theorem infinite_pt : Infinite Pt :=
  Infinite.of_injective (fun n : ℕ => zpt n)
    (fun a b h => congrArg (fun x : Pt => x.1.1) h)

end OMA.P_mo_425043

open OMA.P_mo_425043

theorem OMA.solution : type_of% @OMA.S_mo_425043.main :=
  ⟨Lc, Pt, strc, infinite_pt, minimal, ip⟩
