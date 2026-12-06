import OMAStatements.S_mo_267468
import Mathlib

/-!
Disproof for mo-267468: going-up fails for a finite free extension of almost commutative
Noetherian rings.

Credit: the MathOverflow answer at https://mathoverflow.net/questions/267468 points to
McConnell-Robson, Theorem 10.2.4 (going-up for finite normalizing extensions). The extension
below is not normalizing, and the counterexample is written for this file.

* `R = M₂(ℚ[X])`, `σ f = f(X+1)`, `φ f = diag(f, σ f)`, `S = φ(ℚ[X]) ≅ ℚ[X]`.
* `R` is free on both sides over `S` with basis the matrix units.
* `F n = {a·1 + B : deg a ≤ n, deg Bₖₗ < n}` is an exhaustive filtration with commutative `gr`.
* `p = 0 ⊆ q = (X)` in `S` and `P = 0` in `R` are prime. If `Q ⊇ P` contracts to `q`, then
  `D = φ X = diag(X, X+1) ∈ Q`, so `e₂₂ = e₂₂ D e₂₂ - e₂₁ D e₁₂ ∈ Q`, `e₁₁ = e₁₂ e₂₂ e₂₁ ∈ Q`
  and `1 ∈ Q`, hence `1 ∈ q`, which is false.
-/

open Polynomial OMA.S_mo_267468

namespace OMA.P_mo_267468

abbrev M := Matrix (Fin 2) (Fin 2) ℚ[X]

lemma comp_inv (f : ℚ[X]) : (f.comp (X + 1)).comp (X - 1) = f := by
  rw [comp_assoc]; simp

lemma comp_inv' (f : ℚ[X]) : (f.comp (X - 1)).comp (X + 1) = f := by
  rw [comp_assoc]; simp

noncomputable def φ : ℚ[X] →+* M where
  toFun f := !![f, 0; 0, f.comp (X + 1)]
  map_one' := by refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp
  map_mul' f g := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  map_zero' := by refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp
  map_add' f g := by refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp

@[simp] lemma φ00 (f : ℚ[X]) : φ f 0 0 = f := rfl
@[simp] lemma φ01 (f : ℚ[X]) : φ f 0 1 = 0 := rfl
@[simp] lemma φ10 (f : ℚ[X]) : φ f 1 0 = 0 := rfl
@[simp] lemma φ11 (f : ℚ[X]) : φ f 1 1 = f.comp (X + 1) := rfl

lemma φ_inj : Function.Injective φ := by
  intro f g h
  have := congrArg (fun A : M => A 0 0) h
  simpa using this

noncomputable def e : ℚ[X] ≃+* φ.range :=
  RingEquiv.ofBijective φ.rangeRestrict
    ⟨fun a b h => φ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩

lemma e_coe (f : ℚ[X]) : ((e f : φ.range) : M) = φ f := rfl

lemma S_ext00 (s t : φ.range) (h : (s : M) 0 0 = (t : M) 0 0) : s = t := by
  obtain ⟨f, hf⟩ := RingHom.mem_range.1 s.2
  obtain ⟨g, hg⟩ := RingHom.mem_range.1 t.2
  apply Subtype.ext
  rw [← hf, ← hg] at h ⊢
  simp only [φ00] at h
  rw [h]

lemma S_ext11 (s t : φ.range) (h : (s : M) 1 1 = (t : M) 1 1) : s = t := by
  obtain ⟨f, hf⟩ := RingHom.mem_range.1 s.2
  obtain ⟨g, hg⟩ := RingHom.mem_range.1 t.2
  apply Subtype.ext
  rw [← hf, ← hg] at h ⊢
  simp only [φ11] at h
  have h2 := congrArg (fun p : ℚ[X] => p.comp (X - 1)) h
  simp only [comp_inv] at h2
  rw [h2]

noncomputable def bas : Fin 4 → M :=
  ![!![1, 0; 0, 0], !![0, 1; 0, 0], !![0, 0; 1, 0], !![0, 0; 0, 1]]

lemma sumL (c : Fin 4 → φ.range) :
    ∑ i, (c i : M) * bas i =
      !![(c 0 : M) 0 0, (c 1 : M) 0 0; (c 2 : M) 1 1, (c 3 : M) 1 1] := by
  choose g hg using fun i => RingHom.mem_range.1 (c i).2
  simp only [← hg]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, bas, Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_two]

lemma sumR (c : Fin 4 → φ.range) :
    ∑ i, bas i * (c i : M) =
      !![(c 0 : M) 0 0, (c 1 : M) 1 1; (c 2 : M) 0 0, (c 3 : M) 1 1] := by
  choose g hg using fun i => RingHom.mem_range.1 (c i).2
  simp only [← hg]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, bas, Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_two]

lemma freeL : FreeLeft φ.range := by
  refine ⟨4, bas, fun r => ⟨![e (r 0 0), e (r 0 1), e ((r 1 0).comp (X - 1)),
    e ((r 1 1).comp (X - 1))], ?_, ?_⟩⟩
  · beta_reduce
    rw [sumL]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [e_coe, comp_inv']
  · intro c hc
    rw [sumL] at hc
    subst hc
    funext i
    fin_cases i
    · apply S_ext00; simp [e_coe]
    · apply S_ext00; simp [e_coe]
    · apply S_ext11; simp [e_coe, comp_inv']
    · apply S_ext11; simp [e_coe, comp_inv']

lemma freeR : FreeRight φ.range := by
  refine ⟨4, bas, fun r => ⟨![e (r 0 0), e ((r 0 1).comp (X - 1)), e (r 1 0),
    e ((r 1 1).comp (X - 1))], ?_, ?_⟩⟩
  · beta_reduce
    rw [sumR]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [e_coe, comp_inv']
  · intro c hc
    rw [sumR] at hc
    subst hc
    funext i
    fin_cases i
    · apply S_ext00; simp [e_coe]
    · apply S_ext11; simp [e_coe, comp_inv']
    · apply S_ext00; simp [e_coe]
    · apply S_ext11; simp [e_coe, comp_inv']

/-! ### Degree bookkeeping -/

lemma bot_lt_nat (n : ℕ) : (⊥ : WithBot ℕ) < (n : WithBot ℕ) := by
  rw [Nat.cast_withBot]; exact WithBot.bot_lt_coe n

lemma D1 {p q : ℚ[X]} {i j n : ℕ} (hp : p.degree ≤ i) (hq : q.degree ≤ j) (h : i + j ≤ n) :
    (p * q).degree ≤ n := by
  rw [← natDegree_le_iff_degree_le] at hp hq ⊢
  have := natDegree_mul_le (p := p) (q := q)
  omega

lemma D2 {p q : ℚ[X]} {i j n : ℕ} (hp : p.degree ≤ i) (hq : q.degree < j) (h : i + j ≤ n) :
    (p * q).degree < n := by
  by_cases hp0 : p = 0
  · rw [hp0, zero_mul, degree_zero]; exact bot_lt_nat n
  by_cases hq0 : q = 0
  · rw [hq0, mul_zero, degree_zero]; exact bot_lt_nat n
  rw [← natDegree_le_iff_degree_le] at hp
  rw [← natDegree_lt_iff_degree_lt hq0] at hq
  rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hp0 hq0), natDegree_mul hp0 hq0]
  omega

lemma D3 {p q : ℚ[X]} {i j n : ℕ} (hp : p.degree < i) (hq : q.degree < j) (h : i + j ≤ n + 1) :
    (p * q).degree < n := by
  by_cases hp0 : p = 0
  · rw [hp0, zero_mul, degree_zero]; exact bot_lt_nat n
  by_cases hq0 : q = 0
  · rw [hq0, mul_zero, degree_zero]; exact bot_lt_nat n
  rw [← natDegree_lt_iff_degree_lt hp0] at hp
  rw [← natDegree_lt_iff_degree_lt hq0] at hq
  rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hp0 hq0), natDegree_mul hp0 hq0]
  omega

lemma Dadd {p q : ℚ[X]} {n : ℕ} (hp : p.degree < n) (hq : q.degree < n) :
    (p + q).degree < n :=
  (degree_add_le _ _).trans_lt (max_lt hp hq)

lemma Dsub {p q : ℚ[X]} {n : ℕ} (hp : p.degree < n) (hq : q.degree < n) :
    (p - q).degree < n :=
  (degree_sub_le _ _).trans_lt (max_lt hp hq)

lemma eq_zero_of_deg {p : ℚ[X]} (h : p.degree < ((0 : ℕ) : WithBot ℕ)) : p = 0 := by
  by_contra hp
  have := (natDegree_lt_iff_degree_lt hp).2 h
  omega

/-! ### The filtration -/

noncomputable def Fil (n : ℕ) : AddSubgroup M where
  carrier := {A | ∃ (a : ℚ[X]) (B : M), a.degree ≤ (n : WithBot ℕ) ∧
    (∀ k l, (B k l).degree < (n : WithBot ℕ)) ∧ A = Matrix.diagonal (fun _ => a) + B}
  zero_mem' := ⟨0, 0, by rw [degree_zero]; exact bot_le,
    fun k l => by rw [Matrix.zero_apply, degree_zero]; exact bot_lt_nat n, by simp⟩
  add_mem' := by
    rintro A A' ⟨a, B, ha, hB, rfl⟩ ⟨a', B', ha', hB', rfl⟩
    refine ⟨a + a', B + B', (degree_add_le _ _).trans (max_le ha ha'),
      fun k l => by rw [Matrix.add_apply]; exact Dadd (hB k l) (hB' k l), ?_⟩
    refine Matrix.ext fun k l => ?_
    fin_cases k <;> fin_cases l <;> simp <;> ring
  neg_mem' := by
    rintro A ⟨a, B, ha, hB, rfl⟩
    refine ⟨-a, -B, by rwa [degree_neg], fun k l => by
      rw [Matrix.neg_apply, degree_neg]; exact hB k l, ?_⟩
    refine Matrix.ext fun k l => ?_
    fin_cases k <;> fin_cases l <;> simp <;> ring

lemma mem_Fil {n : ℕ} {A : M} : A ∈ Fil n ↔ ∃ (a : ℚ[X]) (B : M), a.degree ≤ (n : WithBot ℕ) ∧
    (∀ k l, (B k l).degree < (n : WithBot ℕ)) ∧ A = Matrix.diagonal (fun _ => a) + B :=
  Iff.rfl

lemma mul_id (a a' : ℚ[X]) (B B' : M) :
    (Matrix.diagonal (fun _ => a) + B) * (Matrix.diagonal (fun _ => a') + B') =
      Matrix.diagonal (fun _ => a * a') + Matrix.of (fun k l =>
        a * B' k l + a' * B k l + (B k 0 * B' 0 l + B k 1 * B' 1 l)) := by
  refine Matrix.ext fun k l => ?_
  fin_cases k <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma comm_id (a a' : ℚ[X]) (B B' : M) :
    (Matrix.diagonal (fun _ => a) + B) * (Matrix.diagonal (fun _ => a') + B') -
      (Matrix.diagonal (fun _ => a') + B') * (Matrix.diagonal (fun _ => a) + B) =
      Matrix.of (fun k l => (B k 0 * B' 0 l + B k 1 * B' 1 l) -
        (B' k 0 * B 0 l + B' k 1 * B 1 l)) := by
  refine Matrix.ext fun k l => ?_
  fin_cases k <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma filt : IsAlmostCommFiltration Fil := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij A hA
    obtain ⟨a, B, ha, hB, rfl⟩ := mem_Fil.1 hA
    exact mem_Fil.2 ⟨a, B, ha.trans (by exact_mod_cast hij),
      fun k l => (hB k l).trans_le (by exact_mod_cast hij), rfl⟩
  · exact mem_Fil.2 ⟨1, 0, by rw [degree_one]; exact le_refl _,
      fun k l => by rw [Matrix.zero_apply, degree_zero]; exact bot_lt_nat 0, by simp⟩
  · intro i j A A' hA hA'
    obtain ⟨a, B, ha, hB, rfl⟩ := mem_Fil.1 hA
    obtain ⟨a', B', ha', hB', rfl⟩ := mem_Fil.1 hA'
    refine mem_Fil.2 ⟨a * a', _, D1 ha ha' le_rfl, fun k l => ?_, mul_id a a' B B'⟩
    simp only [Matrix.of_apply]
    refine Dadd (Dadd (D2 ha (hB' k l) le_rfl) (D2 ha' (hB k l) (by omega)))
      (Dadd (D3 (hB k 0) (hB' 0 l) (n := i + j) (by omega))
        (D3 (hB k 1) (hB' 1 l) (n := i + j) (by omega)))
  · intro A
    refine ⟨(A 0 0).natDegree + (A 0 1).natDegree + (A 1 0).natDegree + (A 1 1).natDegree + 1,
      mem_Fil.2 ⟨0, A, by rw [degree_zero]; exact bot_le, fun k l => ?_, by simp⟩⟩
    have key : (A k l).natDegree <
        (A 0 0).natDegree + (A 0 1).natDegree + (A 1 0).natDegree + (A 1 1).natDegree + 1 := by
      fin_cases k <;> fin_cases l <;> (try simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]) <;>
        omega
    exact degree_le_natDegree.trans_lt (by exact_mod_cast key)
  · intro i j A A' hA hA'
    obtain ⟨a, B, ha, hB, rfl⟩ := mem_Fil.1 hA
    obtain ⟨a', B', ha', hB', rfl⟩ := mem_Fil.1 hA'
    rw [comm_id]
    have hC : ∀ k l, ((B k 0 * B' 0 l + B k 1 * B' 1 l) -
        (B' k 0 * B 0 l + B' k 1 * B 1 l)).degree < ((i + j - 1 : ℕ) : WithBot ℕ) := by
      intro k l
      refine Dsub (Dadd (D3 (hB k 0) (hB' 0 l) (by omega)) (D3 (hB k 1) (hB' 1 l) (by omega)))
        (Dadd (D3 (hB' k 0) (hB 0 l) (by omega)) (D3 (hB' k 1) (hB 1 l) (by omega)))
    split_ifs with h0
    · rw [AddSubgroup.mem_bot]
      have h1 : i + j - 1 = 0 := by omega
      refine Matrix.ext fun k l => ?_
      have := hC k l
      rw [h1] at this
      simpa using eq_zero_of_deg this
    · refine mem_Fil.2 ⟨0, Matrix.of (fun k l => (B k 0 * B' 0 l + B k 1 * B' 1 l) -
        (B' k 0 * B 0 l + B' k 1 * B 1 l)), by rw [degree_zero]; exact bot_le,
        fun k l => hC k l, by simp⟩

/-! ### Noetherian -/

lemma noethR : IsNoetherianRing M := inferInstance

lemma noethRop : IsNoetherianRing Mᵐᵒᵖ :=
  isNoetherianRing_of_ringEquiv M (Matrix.transposeRingEquiv (Fin 2) ℚ[X])

lemma noethS : IsNoetherianRing φ.range := isNoetherianRing_of_ringEquiv ℚ[X] e

lemma noethSop : IsNoetherianRing (φ.range)ᵐᵒᵖ :=
  isNoetherianRing_of_ringEquiv ℚ[X] ((RingEquiv.toOpposite ℚ[X]).trans (RingEquiv.op e))

/-! ### Primes -/

noncomputable def g : φ.range →+* ℚ := (Polynomial.evalRingHom 0).comp e.symm.toRingHom

lemma g_e (f : ℚ[X]) : g (e f) = f.eval 0 := by simp [g]

noncomputable def q : TwoSidedIdeal φ.range := TwoSidedIdeal.ker g

lemma q_prime : IsPrimeTS q := by
  refine ⟨fun h => ?_, fun a b h => ?_⟩
  · have h1 : (1 : φ.range) ∈ q := by rw [h]; trivial
    rw [q, TwoSidedIdeal.mem_ker, map_one] at h1
    exact one_ne_zero h1
  · have := h 1
    rw [q, TwoSidedIdeal.mem_ker, mul_one, map_mul] at this
    rcases mul_eq_zero.1 this with h2 | h2
    · left; rw [q, TwoSidedIdeal.mem_ker]; exact h2
    · right; rw [q, TwoSidedIdeal.mem_ker]; exact h2

lemma botS_prime : IsPrimeTS (⊥ : TwoSidedIdeal φ.range) := by
  refine ⟨fun h => ?_, fun a b h => ?_⟩
  · have h1 : (1 : φ.range) ∈ (⊥ : TwoSidedIdeal φ.range) := by rw [h]; trivial
    rw [TwoSidedIdeal.mem_bot] at h1
    have h2 := congrArg Subtype.val h1
    simp at h2
  · have := h 1
    rw [TwoSidedIdeal.mem_bot, mul_one] at this
    have h2 : e.symm a * e.symm b = 0 := by rw [← map_mul, this, map_zero]
    simp only [TwoSidedIdeal.mem_bot]
    rcases mul_eq_zero.1 h2 with h3 | h3
    · left; simpa using h3
    · right; simpa using h3

lemma botM_prime : IsPrimeTS (⊥ : TwoSidedIdeal M) := by
  refine ⟨fun h => ?_, fun A B h => ?_⟩
  · have h1 : (1 : M) ∈ (⊥ : TwoSidedIdeal M) := by rw [h]; trivial
    rw [TwoSidedIdeal.mem_bot] at h1
    exact one_ne_zero h1
  · simp only [TwoSidedIdeal.mem_bot] at h ⊢
    by_contra hc
    push_neg at hc
    obtain ⟨hA, hB⟩ := hc
    obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
      by_contra h'
      push_neg at h'
      exact hA (Matrix.ext fun i j => by simp [h'])
    obtain ⟨k, l, hkl⟩ : ∃ k l, B k l ≠ 0 := by
      by_contra h'
      push_neg at h'
      exact hB (Matrix.ext fun i j => by simp [h'])
    have key : (A * Matrix.single j k (1 : ℚ[X]) * B : M) i l = A i j * B k l := by
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · simp
      · intro m _ hm; simp [hm]
      · simp
    have h0 := h (Matrix.single j k (1 : ℚ[X]))
    rw [h0, Matrix.zero_apply] at key
    exact mul_ne_zero hij hkl key.symm

lemma lies_bot : LiesOver φ.range (⊥ : TwoSidedIdeal M) ⊥ := by
  intro s
  simp

theorem disproof_aux : ¬ GoingUp φ.range := by
  intro hGU
  obtain ⟨Q, -, -, hQ⟩ :=
    hGU ⊥ q botS_prime q_prime bot_le ⊥ botM_prime lies_bot
  have hd : φ X ∈ Q := by
    have := (hQ (e X)).2 (by rw [q, TwoSidedIdeal.mem_ker, g_e]; simp)
    exact this
  have h22 : (!![0, 0; 0, 1] : M) ∈ Q := by
    have key : (!![0, 0; 0, 1] : M) =
        !![0, 0; 0, 1] * φ X * !![0, 0; 0, 1] - !![0, 0; 1, 0] * φ X * !![0, 1; 0, 0] := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> simp <;> ring
    rw [key]
    exact TwoSidedIdeal.sub_mem _ (Q.mul_mem_right _ _ (Q.mul_mem_left _ _ hd))
      (Q.mul_mem_right _ _ (Q.mul_mem_left _ _ hd))
  have h11 : (!![1, 0; 0, 0] : M) ∈ Q := by
    have key : (!![1, 0; 0, 0] : M) = !![0, 1; 0, 0] * !![0, 0; 0, 1] * !![0, 0; 1, 0] := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [key]
    exact Q.mul_mem_right _ _ (Q.mul_mem_left _ _ h22)
  have h1 : (1 : M) ∈ Q := by
    have key : (1 : M) = !![1, 0; 0, 0] + !![0, 0; 0, 1] := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp
    rw [key]
    exact TwoSidedIdeal.add_mem _ h11 h22
  have := (hQ 1).1 (by simpa using h1)
  rw [q, TwoSidedIdeal.mem_ker, map_one] at this
  exact one_ne_zero this

end OMA.P_mo_267468

open OMA.P_mo_267468 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267468.main) := by
  intro h
  exact disproof_aux (h M φ.range noethR noethRop noethS noethSop freeL freeR ⟨Fil, filt⟩)
