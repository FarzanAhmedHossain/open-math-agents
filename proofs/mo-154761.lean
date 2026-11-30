import OMAStatements.S_mo_154761
import Mathlib

/-!
Disproof for mo-154761: irreducible coprime representations over a finite field need not be
absolutely irreducible.

Credit: the answer at https://mathoverflow.net/questions/154761 notes that the non absolutely
irreducible case does occur and has to be handled by rewriting the representation over a larger
field; the explicit counterexample below is written for this file.

Counterexample: `F = ZMod 2`, `n = 2`, `G = ⟨g⟩` with `g = !![0,1;1,1]`.
* `g ^ 3 = 1`, `g ≠ 1`, so `|G| = 3`, which is odd: the coprimality hypothesis holds.
* Irreducible over `ZMod 2`: if `v ≠ 0` lies in an invariant `W`, then `v, gv, g²v` are the three
  nonzero vectors of `(ZMod 2)^2`, so `W = ⊤`.
* Not absolutely irreducible: in `K = AlgebraicClosure (ZMod 2)` pick `α` with `α²+α+1 = 0`.
  Then `g (1, α) = (α, 1 + α) = α (1, α)`, so the line `K (1, α)` is invariant; it is neither
  `⊥` nor `⊤` (it does not contain `(1, 0)` since `α ≠ 0`).
-/

open Matrix Polynomial OMA.S_mo_154761

namespace OMA.P_mo_154761

def M : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 1]

theorem M_val_inv : M * (M * M) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> decide

theorem M_inv_val : M * M * M = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> decide

def g : GL (Fin 2) (ZMod 2) := ⟨M, M * M, M_val_inv, M_inv_val⟩

theorem g_pow_three : g ^ 3 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  show M ^ 3 = 1
  rw [pow_succ, pow_two]
  exact M_inv_val

theorem g_ne_one : g ≠ 1 := by
  intro h
  have h00 : M 0 0 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 :=
    congrArg (fun x : GL (Fin 2) (ZMod 2) => (x : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0) h
  first
    | (revert h00; decide)
    | (simp [M] at h00)

theorem orderOf_g : orderOf g = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact orderOf_eq_prime g_pow_three g_ne_one

theorem card_G : Nat.card (Subgroup.zpowers g) = 3 := by
  rw [Nat.card_zpowers, orderOf_g]

theorem coprime_G : ¬ ringChar (ZMod 2) ∣ Nat.card (Subgroup.zpowers g) := by
  rw [ZMod.ringChar_zmod_n, card_G]
  decide

theorem vec2_ext {R : Type} (x y : Fin 2 → R) (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  have h : ∀ i : Fin 2, x i = y i := Fin.forall_fin_two.2 ⟨h0, h1⟩
  exact funext h

theorem M_mulVec (u : Fin 2 → ZMod 2) : M *ᵥ u = ![u 1, u 0 + u 1] := by
  apply vec2_ext
  · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem key : ∀ a b c d : ZMod 2, (a ≠ 0 ∨ b ≠ 0) → (c ≠ 0 ∨ d ≠ 0) →
    (c = a ∧ d = b) ∨ (c = b ∧ d = a + b) ∨ (c = a + b ∧ d = b + (a + b)) := by
  decide

theorem irreducible_G : IsIrreducible (Subgroup.zpowers g) := by
  refine ⟨by norm_num, fun W hW => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hgv : ∀ u ∈ W, M *ᵥ u ∈ W := fun u hu => hW g (Subgroup.mem_zpowers g) u hu
  have h1 := hgv v hvW
  have h2 := hgv _ h1
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv0 (vec2_ext _ _ (by rw [h.1]; rfl) (by rw [h.2]; rfl))
  rw [Submodule.eq_top_iff']
  intro x
  by_cases hx : x 0 = 0 ∧ x 1 = 0
  · have : x = 0 := vec2_ext _ _ (by rw [hx.1]; rfl) (by rw [hx.2]; rfl)
    rw [this]
    exact W.zero_mem
  have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := not_and_or.1 hx
  rcases key (v 0) (v 1) (x 0) (x 1) hv' hx' with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have : x = v := vec2_ext _ _ e1 e2
    rw [this]
    exact hvW
  · have : x = M *ᵥ v := by
      rw [M_mulVec]
      exact vec2_ext _ _ (by first | (rw [e1]; rfl) | simp [e1]) (by first | (rw [e2]; rfl) | simp [e2])
    rw [this]
    exact h1
  · have : x = M *ᵥ (M *ᵥ v) := by
      rw [M_mulVec, M_mulVec]
      exact vec2_ext _ _ (by first | (rw [e1]; rfl) | simp [e1]) (by first | (rw [e2]; rfl) | simp [e2])
    rw [this]
    exact h2

abbrev K : Type := AlgebraicClosure (ZMod 2)

noncomputable def A : Matrix (Fin 2) (Fin 2) K := M.map (algebraMap (ZMod 2) K)

theorem not_absIrreducible_G : ¬ IsAbsIrreducible (Subgroup.zpowers g) := by
  rintro ⟨-, h⟩
  haveI : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have hdeg : (X ^ 2 + X + 1 : Polynomial K).degree ≠ 0 := by
    have hd : (X ^ 2 + X + 1 : Polynomial K).degree = 2 := by compute_degree!
    rw [hd]
    first
      | exact two_ne_zero
      | decide
      | simp
      | norm_num
  obtain ⟨α, hroot⟩ := IsAlgClosed.exists_root (X ^ 2 + X + 1 : Polynomial K) hdeg
  have hα : α ^ 2 + α + 1 = 0 := by simpa using hroot.eq_zero
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0] at hα
    simp at hα
  have hsq : α ^ 2 = 1 + α := by linear_combination hα - (α + 1) * h2
  have hAu : A *ᵥ ![1, α] = α • ![1, α] := by
    apply vec2_ext
    · simp [A, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [A, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        first | linear_combination hsq | linear_combination -hsq
  have hpow : ∀ k : ℕ, A ^ k *ᵥ ![1, α] = α ^ k • ![1, α] := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hAu, Matrix.mulVec_smul, ih, smul_smul]
      congr 1
      ring
  have hfin : IsOfFinOrder g := orderOf_pos_iff.1 (by rw [orderOf_g]; norm_num)
  have hinv : ∀ x ∈ Subgroup.zpowers g, ∀ w ∈ Submodule.span K {(![1, α] : Fin 2 → K)},
      ((x : Matrix (Fin 2) (Fin 2) (ZMod 2)).map (algebraMap (ZMod 2) K)) *ᵥ w ∈
        Submodule.span K {(![1, α] : Fin 2 → K)} := by
    intro x hx w hw
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 (hfin.mem_powers_iff_mem_zpowers.2 hx)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have hmat : ((↑(g ^ k) : Matrix (Fin 2) (Fin 2) (ZMod 2)).map (algebraMap (ZMod 2) K)) =
        A ^ k := by
      rw [Units.val_pow_eq_pow_val]
      first
        | exact map_pow (algebraMap (ZMod 2) K).mapMatrix M k
        | (rw [← RingHom.mapMatrix_apply, map_pow]; rfl)
    rw [hmat, Matrix.mulVec_smul, hpow, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rcases h K (Submodule.span K {(![1, α] : Fin 2 → K)}) hinv with hb | ht
  · have h0 := congrFun (Submodule.span_singleton_eq_bot.1 hb) 0
    simp at h0
  · have hmem : (![1, 0] : Fin 2 → K) ∈ Submodule.span K {(![1, α] : Fin 2 → K)} := by
      rw [ht]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
    have e0 := congrFun hc 0
    have e1 := congrFun hc 1
    simp at e0
    simp [e0] at e1
    exact hα0 e1

theorem disproof_main : ¬ (type_of% @OMA.S_mo_154761.main) := by
  intro h
  exact not_absIrreducible_G (h (ZMod 2) 2 (Subgroup.zpowers g) coprime_G irreducible_G).1

end OMA.P_mo_154761

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154761.main) :=
  OMA.P_mo_154761.disproof_main
