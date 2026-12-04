import OMAStatements.S_mo_370703
import Mathlib

/-!
Proof for mo-370703 (Q1 has a positive answer, as in the asker's own answer by François Jurain).

The key gadget is the asker's `Halve` from that answer: with `A (q, s, t) = (q + s, t, s)` one has
`A^m (0, 0, 1) = (m / 2, m % 2, 1 - m % 2)` for every `m ∈ ℤ`, so the exponentiated `A` computes
quotient and remainder by `2`. We use it to build a bijection `H` of `ℤ^8` that maps
`(x, 0, 0, 1, c, 0, 0, 1)` to `(x / 2, 0, 0, 1, 2c + x % 2, 0, 0, 1)` (all ancillas are restored,
following the asker's clean-up steps). Then, instead of the asker's binary digit sums, we use:
for `n = z^2`, iterating `H` `n` times on `x = -n` gives `-1` when `n ≥ 1` (since `-n ≤ x ≤ -1`
and each halving of a number `≤ -2` raises it by at least `1`) and `0` when `n = 0`. Adding `1`
gives the zero test.
-/

open OMA.S_mo_370703

namespace OMA.Sol370703

theorem incr_apply (v : Fin 1 → ℤ) : incr v = fun i => v i + 1 := rfl

theorem permOf_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ℤ) :
    permOf σ v = fun i => v (σ.symm i) := rfl

theorem permOf_inv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ℤ) :
    (permOf σ)⁻¹ v = fun i => v (σ i) := rfl

theorem pad_apply {n : ℕ} (f : Equiv.Perm (Fin n → ℤ)) (v : Fin (n + 1) → ℤ) :
    padd f v = Fin.snoc (α := fun _ => ℤ) (f (Fin.init v)) (v (Fin.last n)) := rfl

theorem expo_apply {n : ℕ} (f : Equiv.Perm (Fin n → ℤ)) (v : Fin (n + 1) → ℤ) :
    expo f v = Fin.cons (α := fun _ => ℤ) (v 0) ((f ^ (v 0)) (Fin.tail v)) := rfl

/-- Orbits of a permutation along a successor parametrisation. -/
theorem zorbit {α : Type} (A : Equiv.Perm α) (F : ℤ → α) (h : ∀ m, A (F m) = F (m + 1))
    (m : ℤ) : (A ^ m) (F 0) = F m := by
  have hp : ∀ (j : ℤ) (k : ℕ), (A ^ k) (F j) = F (j + k) := by
    intro j k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, h]
      congr 1
      push_cast
      ring
  rcases Int.natAbs_eq m with hm | hm
  · rw [hm, zpow_natCast, hp 0, zero_add]
  · rw [hm, zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq, hp, neg_add_cancel]

theorem incr_zpow (m : ℤ) (u : Fin 1 → ℤ) : (incr ^ m) u = fun t => u t + m := by
  have h := zorbit incr (fun m => fun t => u t + m)
    (fun m => by funext t; simp [incr_apply] <;> ring) m
  simpa using h

/-! ### Padding to the first `k` coordinates, then placing on arbitrary coordinates -/

theorem padN (k : ℕ) {f : Equiv.Perm (Fin k → ℤ)} (hf : R k f) : ∀ m : ℕ,
    ∃ g : Equiv.Perm (Fin (k + m) → ℤ), R (k + m) g ∧ ∀ v : Fin (k + m) → ℤ,
      (∀ j : Fin k, g v (Fin.castAdd m j) = f (fun t => v (Fin.castAdd m t)) j) ∧
      (∀ i : Fin (k + m), k ≤ i.val → g v i = v i)
  | 0 => ⟨f, hf, fun v => ⟨fun j => rfl, fun i hi => absurd i.isLt (by omega)⟩⟩
  | m + 1 => by
    obtain ⟨g, hg, hgs⟩ := padN k hf m
    refine ⟨padd g, R.pad hg, fun v => ⟨fun j => ?_, fun i hi => ?_⟩⟩
    · have e : ∀ t : Fin k, (Fin.castAdd (m + 1) t : Fin (k + (m + 1))) =
          Fin.castSucc (Fin.castAdd m t) := fun t => Fin.ext rfl
      rw [pad_apply, e, Fin.snoc_castSucc, (hgs _).1 j]
      all_goals rfl
    · by_cases h : i.val < k + m
      · have e : i = Fin.castSucc (⟨i.val, h⟩ : Fin (k + m)) := Fin.ext rfl
        rw [pad_apply, e, Fin.snoc_castSucc, (hgs _).2 ⟨i.val, h⟩ hi]
        all_goals rfl
      · have hlt := i.isLt
        have e : i = Fin.last (k + m) := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [e]
        exact Fin.snoc_last (α := fun _ => ℤ) (p := g (Fin.init v)) (x := v (Fin.last (k + m)))

theorem embed {k n : ℕ} {f : Equiv.Perm (Fin k → ℤ)} (hf : R k f) (ι : Fin k → Fin n)
    (hι : Function.Injective ι) :
    ∃ g : Equiv.Perm (Fin n → ℤ), R n g ∧ ∀ v : Fin n → ℤ,
      (∀ j, g v (ι j) = f (v ∘ ι) j) ∧ (∀ x, (∀ j, ι j ≠ x) → g v x = v x) := by
  classical
  have hkn : k ≤ n := by simpa using Fintype.card_le_of_injective ι hι
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  obtain ⟨g, hg, hgs⟩ := padN k hf m
  have hinjc : Function.Injective (Fin.castAdd m : Fin k → Fin (k + m)) := by
    intro a b h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin (k + m)), ∀ j, σ (Fin.castAdd m j) = ι j := by
    let e : Set.range (Fin.castAdd m : Fin k → Fin (k + m)) ≃ Set.range ι :=
      (Equiv.ofInjective _ hinjc).symm.trans (Equiv.ofInjective ι hι)
    refine ⟨e.extendSubtype, fun j => ?_⟩
    have hmem : Fin.castAdd m j ∈ Set.range (Fin.castAdd m : Fin k → Fin (k + m)) := ⟨j, rfl⟩
    rw [Equiv.extendSubtype_apply_of_mem e _ hmem]
    have h2 : (Equiv.ofInjective _ hinjc).symm ⟨Fin.castAdd m j, hmem⟩ = j :=
      (Equiv.ofInjective _ hinjc).symm_apply_eq.2 rfl
    show ((Equiv.ofInjective ι hι) ((Equiv.ofInjective _ hinjc).symm
      ⟨Fin.castAdd m j, hmem⟩) : Fin (k + m)) = ι j
    rw [h2]
    rfl
  refine ⟨permOf σ * g * (permOf σ)⁻¹, R.mul (R.mul (R.perm σ) hg) (R.inv (R.perm σ)),
    fun v => ⟨fun j => ?_, fun x hx => ?_⟩⟩
  · simp only [Equiv.Perm.mul_apply, permOf_apply, permOf_inv_apply]
    rw [← hσ j, Equiv.symm_apply_apply, (hgs _).1 j]
    exact congrArg (fun w => f w j) (funext fun t => by simp [hσ])
  · simp only [Equiv.Perm.mul_apply, permOf_apply, permOf_inv_apply]
    have hk : k ≤ (σ.symm x).val := by
      by_contra hlt
      push_neg at hlt
      apply hx ⟨(σ.symm x).val, hlt⟩
      rw [← hσ]
      have e : Fin.castAdd m (⟨(σ.symm x).val, hlt⟩ : Fin k) = σ.symm x := Fin.ext rfl
      rw [e, Equiv.apply_symm_apply]
    rw [(hgs _).2 _ hk]
    simp

/-- Controlled power: `T ∈ R k` placed on coordinates `ι`, iterated `v a` times. -/
theorem ctrl {k n : ℕ} {T : Equiv.Perm (Fin k → ℤ)} (hT : R k T) (a : Fin n)
    (ι : Fin k → Fin n) (hι : Function.Injective ι) (ha : ∀ j, ι j ≠ a) :
    ∃ G : Equiv.Perm (Fin n → ℤ), R n G ∧ ∀ v : Fin n → ℤ,
      (∀ j, G v (ι j) = (T ^ (v a)) (v ∘ ι) j) ∧
      (∀ x, x ≠ a → (∀ j, ι j ≠ x) → G v x = v x) ∧ G v a = v a := by
  have hinj : Function.Injective (Fin.cons (α := fun _ => Fin n) a ι) := by
    intro p q hpq
    cases p using Fin.cases <;> cases q using Fin.cases
    · rfl
    · simp at hpq; exact absurd hpq.symm (ha _)
    · simp at hpq; exact absurd hpq (ha _)
    · simp at hpq; rw [hι hpq]
  obtain ⟨G, hG, hs⟩ := embed (R.exp hT) (Fin.cons (α := fun _ => Fin n) a ι) hinj
  refine ⟨G, hG, fun v => ⟨fun j => ?_, fun x hxa hx => ?_, ?_⟩⟩
  · have h1 := (hs v).1 j.succ
    rw [Fin.cons_succ] at h1
    rw [h1]
    first
      | rfl
      | (rw [expo_apply, Fin.cons_succ]; simp [Fin.comp_cons, Fin.tail])
  · apply (hs v).2 x
    intro j
    refine Fin.cases ?_ (fun t => ?_) j
    · rw [Fin.cons_zero]; exact Ne.symm hxa
    · rw [Fin.cons_succ]; exact hx t
  · have h0 := (hs v).1 0
    rw [Fin.cons_zero] at h0
    rw [h0]
    first
      | rfl
      | (rw [expo_apply, Fin.cons_zero]; simp)

theorem inj2 {n : ℕ} {b c : Fin n} (hbc : b ≠ c) : Function.Injective ![b, c] := by
  intro p q h
  fin_cases p <;> fin_cases q <;> simp_all

theorem inj3 {n : ℕ} {b c d : Fin n} (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective ![b, c, d] := by
  intro p q h
  fin_cases p <;> fin_cases q <;> simp_all

/-! ### Register operations -/

theorem incOp {n : ℕ} (j : Fin n) :
    ∃ g : Equiv.Perm (Fin n → ℤ), R n g ∧ ∀ v, g v = Function.update v j (v j + 1) := by
  obtain ⟨G, hG, hs⟩ := embed R.inc ![j] (fun p q _ => Subsingleton.elim p q)
  refine ⟨G, hG, fun v => funext fun x => ?_⟩
  rw [Function.update_apply]
  by_cases hx : x = j
  · subst hx
    rw [if_pos rfl]
    simpa [incr_apply] using (hs v).1 0
  · rw [if_neg hx]
    exact (hs v).2 x (fun t => by fin_cases t; simpa using Ne.symm hx)

/-- `v_j += v_i`. -/
theorem addOp {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    ∃ g : Equiv.Perm (Fin n → ℤ), R n g ∧ ∀ v, g v = Function.update v j (v j + v i) := by
  obtain ⟨G, hG, hs⟩ := ctrl R.inc i ![j] (fun p q _ => Subsingleton.elim p q)
    (fun t => by fin_cases t; simpa using Ne.symm h)
  refine ⟨G, hG, fun v => funext fun x => ?_⟩
  rw [Function.update_apply]
  by_cases hx : x = j
  · subst hx
    rw [if_pos rfl]
    have h1 := (hs v).1 0
    rw [incr_zpow] at h1
    simpa using h1
  · rw [if_neg hx]
    by_cases hxi : x = i
    · subst hxi; exact (hs v).2.2
    · exact (hs v).2.1 x hxi (fun t => by fin_cases t; simpa using Ne.symm hx)

/-- `v_j -= v_i`. -/
theorem subOp {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    ∃ g : Equiv.Perm (Fin n → ℤ), R n g ∧ ∀ v, g v = Function.update v j (v j - v i) := by
  obtain ⟨g, hg, eg⟩ := addOp i j h
  refine ⟨g⁻¹, R.inv hg, fun v => ?_⟩
  rw [Equiv.Perm.inv_eq_iff_eq, eg]
  funext x
  by_cases hx : x = j
  · subst hx
    simp [Function.update_apply, h]
  · simp [Function.update_apply, hx]

theorem swapOp {n : ℕ} (i j : Fin n) :
    ∃ g : Equiv.Perm (Fin n → ℤ), R n g ∧ ∀ v x, g v x = v (Equiv.swap i j x) :=
  ⟨permOf (Equiv.swap i j), R.perm _, fun v x => by simp [permOf_apply]⟩

/-- `v_u += v_z * v_w`. -/
theorem mulOp {n : ℕ} (z w u : Fin n) (hzw : z ≠ w) (hzu : z ≠ u) (hwu : w ≠ u) :
    ∃ g : Equiv.Perm (Fin n → ℤ), R n g ∧ ∀ v, g v = Function.update v u (v u + v z * v w) := by
  obtain ⟨T, hT, eT⟩ := addOp (n := 2) 0 1 (by decide)
  have hpow : ∀ (m : ℤ) (q : Fin 2 → ℤ), (T ^ m) q = Function.update q 1 (q 1 + m * q 0) := by
    intro m q
    have h := zorbit T (fun m => Function.update q 1 (q 1 + m * q 0)) (fun m => by
      funext i; fin_cases i <;> simp [eT, Function.update_apply] <;> ring) m
    simpa using h
  obtain ⟨G, hG, hs⟩ := ctrl hT z ![w, u] (inj2 hwu)
    (by intro t; fin_cases t <;> simp [Ne.symm hzw, Ne.symm hzu])
  refine ⟨G, hG, fun v => ?_⟩
  have hv : ∀ t, G v (![w, u] t) =
      Function.update (v ∘ ![w, u]) 1 ((v ∘ ![w, u]) 1 + v z * (v ∘ ![w, u]) 0) t := by
    intro t; rw [(hs v).1 t, hpow]
  funext x
  rw [Function.update_apply]
  by_cases hxu : x = u
  · subst hxu; rw [if_pos rfl]; simpa [Function.update_apply] using hv 1
  · rw [if_neg hxu]
    by_cases hxw : x = w
    · subst hxw; simpa [Function.update_apply] using hv 0
    · by_cases hxz : x = z
      · subst hxz; exact (hs v).2.2
      · exact (hs v).2.1 x hxz (by intro t; fin_cases t <;> simp [Ne.symm hxw, Ne.symm hxu])

/-- The asker's `Add_{1/2}`: `A (q, s, t) = (q + s, t, s)`. -/
theorem Aperm : ∃ A : Equiv.Perm (Fin 3 → ℤ), R 3 A ∧
    ∀ m : ℤ, (A ^ m) ![0, 0, 1] = ![m / 2, m % 2, 1 - m % 2] := by
  obtain ⟨g, hg, eg⟩ := addOp (n := 3) 1 0 (by decide)
  refine ⟨permOf (Equiv.swap 1 2) * g, R.mul (R.perm _) hg, fun m => ?_⟩
  have h := zorbit (permOf (Equiv.swap (1 : Fin 3) 2) * g) (fun m => ![m / 2, m % 2, 1 - m % 2])
    (fun m => by
      funext i
      fin_cases i <;>
        simp [Equiv.Perm.mul_apply, permOf_apply, eg, Function.update_apply,
          Equiv.swap_apply_def] <;> omega) m
  simpa using h

theorem Swperm : ∃ S : Equiv.Perm (Fin 2 → ℤ), R 2 S ∧
    ∀ m : ℤ, (S ^ m) ![0, 1] = ![m % 2, 1 - m % 2] := by
  refine ⟨permOf (Equiv.swap 0 1), R.perm _, fun m => ?_⟩
  have h := zorbit (permOf (Equiv.swap (0 : Fin 2) 1)) (fun m => ![m % 2, 1 - m % 2])
    (fun m => by
      funext i
      fin_cases i <;> simp [permOf_apply, Equiv.swap_apply_def] <;> omega) m
  simpa using h

/-- Controlled `A`: `(b, c, d) = (0, 0, 1)` becomes `(v a / 2, v a % 2, 1 - v a % 2)`. -/
theorem ctrlAop {n : ℕ} (a b c d : Fin n) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ g : Equiv.Perm (Fin n → ℤ), R n g ∧ ∀ v : Fin n → ℤ, v b = 0 → v c = 0 → v d = 1 →
      g v = Function.update (Function.update (Function.update v b (v a / 2)) c (v a % 2)) d
        (1 - v a % 2) := by
  obtain ⟨A, hA, eA⟩ := Aperm
  obtain ⟨G, hG, hs⟩ := ctrl hA a ![b, c, d] (inj3 hbc hbd hcd)
    (by intro t; fin_cases t <;> simp [Ne.symm hab, Ne.symm hac, Ne.symm had])
  refine ⟨G, hG, fun v hb hc hd => ?_⟩
  have hw : v ∘ ![b, c, d] = ![0, 0, 1] := by
    funext t; fin_cases t <;> simp [hb, hc, hd]
  have hv : ∀ t, G v (![b, c, d] t) = ![v a / 2, v a % 2, 1 - v a % 2] t := by
    intro t; rw [(hs v).1 t, hw, eA]
  funext x
  rw [Function.update_apply, Function.update_apply, Function.update_apply]
  by_cases hxd : x = d
  · subst hxd; rw [if_pos rfl]; simpa using hv 2
  · rw [if_neg hxd]
    by_cases hxc : x = c
    · subst hxc; rw [if_pos rfl]; simpa using hv 1
    · rw [if_neg hxc]
      by_cases hxb : x = b
      · subst hxb; rw [if_pos rfl]; simpa using hv 0
      · rw [if_neg hxb]
        by_cases hxa : x = a
        · subst hxa; exact (hs v).2.2
        · exact (hs v).2.1 x hxa
            (by intro t; fin_cases t <;> simp [Ne.symm hxb, Ne.symm hxc, Ne.symm hxd])

/-- Controlled `A⁻¹`: if `v a = 2 * v b` and `(c, d) = (0, 1)`, then `b` is reset to `0`. -/
theorem ctrlAinvOp {n : ℕ} (a b c d : Fin n) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ g : Equiv.Perm (Fin n → ℤ), R n g ∧ ∀ v : Fin n → ℤ, v c = 0 → v d = 1 →
      v a = 2 * v b → g v = Function.update v b 0 := by
  obtain ⟨A, hA, eA⟩ := Aperm
  obtain ⟨G, hG, hs⟩ := ctrl (R.inv hA) a ![b, c, d] (inj3 hbc hbd hcd)
    (by intro t; fin_cases t <;> simp [Ne.symm hab, Ne.symm hac, Ne.symm had])
  refine ⟨G, hG, fun v hc hd hva => ?_⟩
  have hw : v ∘ ![b, c, d] = (A ^ (v a)) ![0, 0, 1] := by
    rw [eA]; funext t; fin_cases t <;> simp [hc, hd, hva] <;> omega
  have hcancel : (A ^ (-(v a))) ((A ^ (v a)) ![0, 0, 1]) = ![0, 0, 1] := by
    rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  have hv : ∀ t, G v (![b, c, d] t) = ![0, 0, 1] t := by
    intro t; rw [(hs v).1 t, hw, inv_zpow', hcancel]
  funext x
  rw [Function.update_apply]
  by_cases hxb : x = b
  · subst hxb; rw [if_pos rfl]; simpa using hv 0
  · rw [if_neg hxb]
    by_cases hxc : x = c
    · subst hxc; simpa [hc] using hv 1
    · by_cases hxd : x = d
      · subst hxd; simpa [hd] using hv 2
      · by_cases hxa : x = a
        · subst hxa; exact (hs v).2.2
        · exact (hs v).2.1 x hxa
            (by intro t; fin_cases t <;> simp [Ne.symm hxb, Ne.symm hxc, Ne.symm hxd])

/-- Controlled swap: if `(b, c) = (v a % 2, 1 - v a % 2)`, then `(b, c)` becomes `(0, 1)`. -/
theorem ctrlSwOp {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ g : Equiv.Perm (Fin n → ℤ), R n g ∧ ∀ v : Fin n → ℤ, v b = v a % 2 →
      v c = 1 - v a % 2 → g v = Function.update (Function.update v b 0) c 1 := by
  obtain ⟨S, hS, eS⟩ := Swperm
  obtain ⟨G, hG, hs⟩ := ctrl hS a ![b, c] (inj2 hbc)
    (by intro t; fin_cases t <;> simp [Ne.symm hab, Ne.symm hac])
  refine ⟨G, hG, fun v hb hc => ?_⟩
  have hw : v ∘ ![b, c] = (S ^ (v a)) ![0, 1] := by
    rw [eS]; funext t; fin_cases t <;> simp [hb, hc]
  have hcancel : (S ^ (v a)) ((S ^ (v a)) ![0, 1]) = ![0, 1] := by
    rw [← Equiv.Perm.mul_apply, ← zpow_add, eS]
    funext t; fin_cases t <;> simp <;> omega
  have hv : ∀ t, G v (![b, c] t) = ![0, 1] t := by
    intro t; rw [(hs v).1 t, hw, hcancel]
  funext x
  rw [Function.update_apply, Function.update_apply]
  by_cases hxc : x = c
  · subst hxc; rw [if_pos rfl]; simpa using hv 1
  · rw [if_neg hxc]
    by_cases hxb : x = b
    · subst hxb; rw [if_pos rfl]; simpa using hv 0
    · rw [if_neg hxb]
      by_cases hxa : x = a
      · subst hxa; exact (hs v).2.2
      · exact (hs v).2.1 x hxa (by intro t; fin_cases t <;> simp [Ne.symm hxb, Ne.symm hxc])

/-! ### The halving step on 8 registers `(x, q, s, t, c, d, e, f)` -/

/-- Shape of the ancillas: `q = s = d = e = 0`, `t = f = 1`. -/
def Shp (w : Fin 8 → ℤ) : Prop :=
  w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 1 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 1

theorem Hop : ∃ H : Equiv.Perm (Fin 8 → ℤ), R 8 H ∧
    ∀ y, Shp y → Shp (H y) ∧ H y 0 = y 0 / 2 := by
  obtain ⟨S1, hS1, eS1⟩ := ctrlAop (n := 8) 0 1 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨S2, hS2, eS2⟩ := subOp (n := 8) 1 0 (by decide)
  obtain ⟨S3, hS3, eS3⟩ := subOp (n := 8) 1 0 (by decide)
  obtain ⟨S4, hS4, eS4⟩ := subOp (n := 8) 2 0 (by decide)
  obtain ⟨S5, hS5, eS5⟩ := swapOp (n := 8) 0 1
  obtain ⟨S6, hS6, eS6⟩ := addOp (n := 8) 4 5 (by decide)
  obtain ⟨S7, hS7, eS7⟩ := addOp (n := 8) 4 5 (by decide)
  obtain ⟨S8, hS8, eS8⟩ := ctrlAinvOp (n := 8) 5 4 6 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨S9, hS9, eS9⟩ := addOp (n := 8) 2 5 (by decide)
  obtain ⟨S10, hS10, eS10⟩ := ctrlSwOp (n := 8) 5 2 3 (by decide) (by decide) (by decide)
  obtain ⟨S11, hS11, eS11⟩ := swapOp (n := 8) 4 5
  refine ⟨S11 * S10 * S9 * S8 * S7 * S6 * S5 * S4 * S3 * S2 * S1,
    (((((((((hS11.mul hS10).mul hS9).mul hS8).mul hS7).mul hS6).mul hS5).mul hS4).mul
      hS3).mul hS2).mul hS1, ?_⟩
  intro y hy
  unfold Shp at hy
  obtain ⟨h1, h2, h3, h5, h6, h7⟩ := hy
  obtain ⟨x, hx⟩ : ∃ x, y 0 = x := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, y 4 = c := ⟨_, rfl⟩
  have hy : y = ![x, 0, 0, 1, c, 0, 0, 1] := by
    funext i; fin_cases i <;> simp [hx, hc, h1, h2, h3, h5, h6, h7]
  subst hy
  have t1 : S1 ![x, 0, 0, 1, c, 0, 0, 1] = ![x, x / 2, x % 2, 1 - x % 2, c, 0, 0, 1] := by
    rw [eS1]
    all_goals first
      | (funext i; fin_cases i <;> simp [Function.update_apply] <;> omega)
      | (simp <;> omega)
  have t2 : S2 ![x, x / 2, x % 2, 1 - x % 2, c, 0, 0, 1] =
      ![x - x / 2, x / 2, x % 2, 1 - x % 2, c, 0, 0, 1] := by
    rw [eS2]; funext i; fin_cases i <;> simp [Function.update_apply] <;> omega
  have t3 : S3 ![x - x / 2, x / 2, x % 2, 1 - x % 2, c, 0, 0, 1] =
      ![x - x / 2 - x / 2, x / 2, x % 2, 1 - x % 2, c, 0, 0, 1] := by
    rw [eS3]; funext i; fin_cases i <;> simp [Function.update_apply] <;> omega
  have t4 : S4 ![x - x / 2 - x / 2, x / 2, x % 2, 1 - x % 2, c, 0, 0, 1] =
      ![0, x / 2, x % 2, 1 - x % 2, c, 0, 0, 1] := by
    rw [eS4]; funext i; fin_cases i <;> simp [Function.update_apply] <;> omega
  have t5 : S5 ![0, x / 2, x % 2, 1 - x % 2, c, 0, 0, 1] =
      ![x / 2, 0, x % 2, 1 - x % 2, c, 0, 0, 1] := by
    funext i; fin_cases i <;> simp [eS5, Equiv.swap_apply_def] <;> omega
  have t6 : S6 ![x / 2, 0, x % 2, 1 - x % 2, c, 0, 0, 1] =
      ![x / 2, 0, x % 2, 1 - x % 2, c, c, 0, 1] := by
    rw [eS6]; funext i; fin_cases i <;> simp [Function.update_apply] <;> omega
  have t7 : S7 ![x / 2, 0, x % 2, 1 - x % 2, c, c, 0, 1] =
      ![x / 2, 0, x % 2, 1 - x % 2, c, 2 * c, 0, 1] := by
    rw [eS7]; funext i; fin_cases i <;> simp [Function.update_apply] <;> omega
  have t8 : S8 ![x / 2, 0, x % 2, 1 - x % 2, c, 2 * c, 0, 1] =
      ![x / 2, 0, x % 2, 1 - x % 2, 0, 2 * c, 0, 1] := by
    rw [eS8]
    all_goals first
      | (funext i; fin_cases i <;> simp [Function.update_apply] <;> omega)
      | (simp <;> omega)
  have t9 : S9 ![x / 2, 0, x % 2, 1 - x % 2, 0, 2 * c, 0, 1] =
      ![x / 2, 0, x % 2, 1 - x % 2, 0, 2 * c + x % 2, 0, 1] := by
    rw [eS9]; funext i; fin_cases i <;> simp [Function.update_apply] <;> omega
  have t10 : S10 ![x / 2, 0, x % 2, 1 - x % 2, 0, 2 * c + x % 2, 0, 1] =
      ![x / 2, 0, 0, 1, 0, 2 * c + x % 2, 0, 1] := by
    rw [eS10]
    all_goals first
      | (funext i; fin_cases i <;> simp [Function.update_apply] <;> omega)
      | (simp <;> omega)
  have t11 : S11 ![x / 2, 0, 0, 1, 0, 2 * c + x % 2, 0, 1] =
      ![x / 2, 0, 0, 1, 2 * c + x % 2, 0, 0, 1] := by
    funext i; fin_cases i <;> simp [eS11, Equiv.swap_apply_def] <;> omega
  have hfin : (S11 * S10 * S9 * S8 * S7 * S6 * S5 * S4 * S3 * S2 * S1)
      ![x, 0, 0, 1, c, 0, 0, 1] = ![x / 2, 0, 0, 1, 2 * c + x % 2, 0, 0, 1] := by
    simp only [Equiv.Perm.mul_apply]
    rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11]
  rw [hfin]
  unfold Shp
  simp

/-- Iterating the halving `n` times on `-n` (with `n ≥ 1`) gives `-1`. -/
theorem Hiter {H : Equiv.Perm (Fin 8 → ℤ)} (hHs : ∀ y, Shp y → Shp (H y) ∧ H y 0 = y 0 / 2)
    (n : ℕ) (y : Fin 8 → ℤ) (hy : Shp y) (hy0 : y 0 = -(n : ℤ)) (hn : 1 ≤ n) :
    (H ^ n) y 0 = -1 := by
  have key : ∀ k : ℕ, Shp ((H ^ k) y) ∧ (H ^ k) y 0 ≤ -1 ∧
      ((H ^ k) y 0 = -1 ∨ -(n : ℤ) + k ≤ (H ^ k) y 0) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Equiv.Perm.one_apply]
      refine ⟨hy, ?_, ?_⟩ <;> omega
    | succ k ih =>
      obtain ⟨hs, hle, hor⟩ := ih
      obtain ⟨hs', hv⟩ := hHs _ hs
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine ⟨hs', ?_, ?_⟩ <;> rw [hv] <;> omega
  obtain ⟨_, h1, h2⟩ := key n
  omega

end OMA.Sol370703

open OMA.Sol370703 in
theorem OMA.solution : type_of% @OMA.S_mo_370703.main := by
  obtain ⟨H, hH, hHs⟩ := Hop
  obtain ⟨P1, h1, e1⟩ := addOp (n := 11) 0 3 (by decide)
  obtain ⟨P2, h2, e2⟩ := mulOp (n := 11) 0 3 2 (by decide) (by decide) (by decide)
  obtain ⟨P3, h3, e3⟩ := subOp (n := 11) 2 1 (by decide)
  obtain ⟨P4, h4, e4⟩ := incOp (n := 11) 6
  obtain ⟨P5, h5, e5⟩ := incOp (n := 11) 10
  obtain ⟨P6, h6, e6⟩ := ctrl hH (2 : Fin 11) ![1, 4, 5, 6, 7, 8, 9, 10]
    (by first | decide | (intro p q h; fin_cases p <;> fin_cases q <;> simp_all)) (by decide)
  obtain ⟨P7, h7, e7⟩ := incOp (n := 11) 1
  refine ⟨9, P7 * P6 * P5 * P4 * P3 * P2 * P1,
    (((((h7.mul h6).mul h5).mul h4).mul h3).mul h2).mul h1, fun z => ?_⟩
  have hs0 : (Fin.cons (α := fun _ => ℤ) z (0 : Fin 10 → ℤ) : Fin 11 → ℤ) =
      ![z, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    funext i; fin_cases i <;> first | rfl | simp
  show (P7 * P6 * P5 * P4 * P3 * P2 * P1) (Fin.cons (α := fun _ => ℤ) z (0 : Fin 10 → ℤ)) 0 = z ∧
    (P7 * P6 * P5 * P4 * P3 * P2 * P1) (Fin.cons (α := fun _ => ℤ) z (0 : Fin 10 → ℤ)) 1 =
      if z = 0 then 1 else 0
  rw [hs0]
  have t1 : P1 ![z, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = ![z, 0, 0, z, 0, 0, 0, 0, 0, 0, 0] := by
    rw [e1]; funext i; fin_cases i <;> simp [Function.update_apply]
  have t2 : P2 ![z, 0, 0, z, 0, 0, 0, 0, 0, 0, 0] = ![z, 0, z * z, z, 0, 0, 0, 0, 0, 0, 0] := by
    rw [e2]; funext i; fin_cases i <;> simp [Function.update_apply]
  have t3 : P3 ![z, 0, z * z, z, 0, 0, 0, 0, 0, 0, 0] =
      ![z, -(z * z), z * z, z, 0, 0, 0, 0, 0, 0, 0] := by
    rw [e3]; funext i; fin_cases i <;> simp [Function.update_apply]
  have t4 : P4 ![z, -(z * z), z * z, z, 0, 0, 0, 0, 0, 0, 0] =
      ![z, -(z * z), z * z, z, 0, 0, 1, 0, 0, 0, 0] := by
    rw [e4]; funext i; fin_cases i <;> simp [Function.update_apply]
  have t5 : P5 ![z, -(z * z), z * z, z, 0, 0, 1, 0, 0, 0, 0] =
      ![z, -(z * z), z * z, z, 0, 0, 1, 0, 0, 0, 1] := by
    rw [e5]; funext i; fin_cases i <;> simp [Function.update_apply]
  have c0 : P6 ![z, -(z * z), z * z, z, 0, 0, 1, 0, 0, 0, 1] 0 = z :=
    (e6 _).2.1 0 (by decide) (by decide)
  have c1 : P6 ![z, -(z * z), z * z, z, 0, 0, 1, 0, 0, 0, 1] 1 =
      (H ^ (z * z)) ![-(z * z), 0, 0, 1, 0, 0, 0, 1] 0 := by
    have h := (e6 ![z, -(z * z), z * z, z, 0, 0, 1, 0, 0, 0, 1]).1 0
    have hι : (![z, -(z * z), z * z, z, 0, 0, 1, 0, 0, 0, 1] : Fin 11 → ℤ) ∘
        (![1, 4, 5, 6, 7, 8, 9, 10] : Fin 8 → Fin 11) = ![-(z * z), 0, 0, 1, 0, 0, 0, 1] := by
      funext t; fin_cases t <;> rfl
    rw [hι] at h
    exact h
  simp only [Equiv.Perm.mul_apply]
  rw [t1, t2, t3, t4, t5]
  constructor
  · rw [e7, Function.update_apply, if_neg (show ¬ ((0 : Fin 11) = 1) by decide), c0]
  · rw [e7, Function.update_apply, if_pos rfl, c1]
    by_cases hz : z = 0
    · subst hz
      simp
    · rw [if_neg hz]
      have hpos : 0 < z * z := mul_self_pos.2 hz
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = z * z :=
        ⟨(z * z).toNat, Int.toNat_of_nonneg hpos.le⟩
      have hS : Shp ![-(m : ℤ), 0, 0, 1, 0, 0, 0, 1] := by
        unfold Shp; simp
      have hm1 : 1 ≤ m := by
        have : (0 : ℤ) < m := by rw [hm]; exact hpos
        omega
      rw [← hm, zpow_natCast, Hiter hHs m _ hS (by simp) hm1]
      norm_num
