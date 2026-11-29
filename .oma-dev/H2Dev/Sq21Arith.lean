import Mathlib

/-!
# Sq21.Arith: exact integer-polynomial arithmetic for the 21-circle packing value

Polynomials are `List ℤ` (ascending coefficients). This module provides
* `evalL`, `addL`, `smulL`, `subL`, `mulL`, `derivL` with their evaluation lemmas;
* an exact division certificate `divCheck P E` (kernel-computable, exact integer division by the
  leading coefficient, no stored quotient): if `evalL P x = 0` and `divCheck P E = true` then
  `evalL E x = 0`;
* an interval enclosure via homogenised integer evaluation `hev` and the positive/negative
  coefficient split `posL`/`negL`;
* the degree-156 minimal polynomial `P156L` of `m*`, an isolating interval `[lo, hi]` of width
  `10^-300`, `mstar` (the unique root of `P156` in `[lo, hi]`), and `answer := 2 + 2 / mstar`.
-/

namespace Sq21

/-! ## Arithmetic on coefficient lists -/

/-- Evaluation of an ascending coefficient list (Horner) in any commutative ring. -/
def evalR {R : Type*} [CommRing R] : List ℤ → R → R
  | [], _ => 0
  | a :: p, x => (a : R) + x * evalR p x

/-- Real evaluation of an ascending coefficient list. -/
def evalL (p : List ℤ) (x : ℝ) : ℝ := evalR p x

@[simp] theorem evalR_nil {R : Type*} [CommRing R] (x : R) : evalR [] x = 0 := rfl
@[simp] theorem evalR_cons {R : Type*} [CommRing R] (a : ℤ) (p : List ℤ) (x : R) :
    evalR (a :: p) x = (a : R) + x * evalR p x := rfl
@[simp] theorem evalL_nil (x : ℝ) : evalL [] x = 0 := rfl
@[simp] theorem evalL_cons (a : ℤ) (p : List ℤ) (x : ℝ) :
    evalL (a :: p) x = (a : ℝ) + x * evalL p x := rfl

def addL : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: addL p q

theorem evalR_addL {R : Type*} [CommRing R] :
    ∀ (p q : List ℤ) (x : R), evalR (addL p q) x = evalR p x + evalR q x
  | [], q, x => by simp [addL]
  | a :: p, [], x => by simp [addL]
  | a :: p, b :: q, x => by
      simp only [addL, evalR_cons, evalR_addL p q x]; push_cast; ring

def smulL (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => (c * a) :: smulL c p

theorem evalR_smulL {R : Type*} [CommRing R] (c : ℤ) :
    ∀ (p : List ℤ) (x : R), evalR (smulL c p) x = c * evalR p x
  | [], x => by simp [smulL]
  | a :: p, x => by
      simp only [smulL, evalR_cons, evalR_smulL c p x]; push_cast; ring

def subL (p q : List ℤ) : List ℤ := addL p (smulL (-1) q)

theorem evalR_subL {R : Type*} [CommRing R] (p q : List ℤ) (x : R) :
    evalR (subL p q) x = evalR p x - evalR q x := by
  simp only [subL, evalR_addL, evalR_smulL]; push_cast; ring

def mulL : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => addL (smulL a q) (0 :: mulL p q)

theorem evalR_mulL {R : Type*} [CommRing R] :
    ∀ (p q : List ℤ) (x : R), evalR (mulL p q) x = evalR p x * evalR q x
  | [], q, x => by simp [mulL]
  | a :: p, q, x => by
      simp only [mulL, evalR_addL, evalR_smulL, evalR_cons, evalR_mulL p q x]; push_cast; ring

theorem evalL_addL (p q : List ℤ) (x : ℝ) : evalL (addL p q) x = evalL p x + evalL q x :=
  evalR_addL p q x
theorem evalL_smulL (c : ℤ) (p : List ℤ) (x : ℝ) : evalL (smulL c p) x = c * evalL p x :=
  evalR_smulL c p x
theorem evalL_subL (p q : List ℤ) (x : ℝ) : evalL (subL p q) x = evalL p x - evalL q x :=
  evalR_subL p q x
theorem evalL_mulL (p q : List ℤ) (x : ℝ) : evalL (mulL p q) x = evalL p x * evalL q x :=
  evalR_mulL p q x

/-- Formal derivative: `d(a + x p) = p + x dp`. -/
def derivL : List ℤ → List ℤ
  | [] => []
  | _ :: p => addL p (0 :: derivL p)

theorem hasDerivAt_evalL (x : ℝ) : ∀ p : List ℤ, HasDerivAt (evalL p) (evalL (derivL p) x) x
  | [] => by
      have e : evalL [] = fun _ => (0 : ℝ) := funext fun _ => rfl
      rw [e]; exact hasDerivAt_const x (0 : ℝ)
  | a :: p => by
      have h := ((hasDerivAt_id x).mul (hasDerivAt_evalL x p)).const_add (a : ℝ)
      have e1 : evalL (a :: p) = fun y => (a : ℝ) + ((id : ℝ → ℝ) * evalL p) y := by
        funext y; simp
      have e2 : evalL (derivL (a :: p)) x = 1 * evalL p x + id x * evalL (derivL p) x := by
        simp [derivL, evalL_addL]
      rw [e1, e2]; exact h

theorem continuous_evalL (p : List ℤ) : Continuous (evalL p) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_evalL x p).continuousAt

/-! ## Exact division certificate (descending representation) -/

/-- Evaluation of a descending coefficient list. -/
def evalD : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => (a : ℝ) * x ^ p.length + evalD p x

theorem evalD_append_single (a : ℤ) (x : ℝ) :
    ∀ l : List ℤ, evalD (l ++ [a]) x = x * evalD l x + a
  | [] => by simp [evalD]
  | b :: l => by
      simp only [List.cons_append, evalD, List.length_append, List.length_singleton,
        evalD_append_single a x l]
      ring

theorem evalD_reverse (x : ℝ) : ∀ p : List ℤ, evalD p.reverse x = evalL p x
  | [] => by simp [evalD]
  | a :: p => by
      rw [List.reverse_cons, evalD_append_single, evalD_reverse x p, evalL_cons]; ring

/-- `subFront q r s = r - q * (s ++ zeros)` (aligned at the leading end). -/
def subFront (q : ℤ) : List ℤ → List ℤ → List ℤ
  | r, [] => r
  | [], _ :: _ => []
  | a :: r, b :: s => (a - q * b) :: subFront q r s

theorem evalD_subFront (q : ℤ) (x : ℝ) : ∀ (r s : List ℤ), s.length ≤ r.length →
    (subFront q r s).length = r.length ∧
    evalD (subFront q r s) x = evalD r x - q * x ^ (r.length - s.length) * evalD s x
  | r, [], _ => by simp [subFront, evalD]
  | [], _ :: _, h => by simp at h
  | a :: r, b :: s, h => by
      have h' : s.length ≤ r.length := by simpa using h
      obtain ⟨h1, h2⟩ := evalD_subFront q x r s h'
      have hp : x ^ r.length = x ^ (r.length - s.length) * x ^ s.length := by
        rw [← pow_add, Nat.sub_add_cancel h']
      have e : r.length + 1 - (s.length + 1) = r.length - s.length := by omega
      refine ⟨by simp [subFront, h1], ?_⟩
      simp only [subFront, evalD, h1, h2, List.length_cons, e]
      rw [hp]; push_cast; ring

def allZero : List ℤ → Bool
  | [] => true
  | a :: l => (a == 0) && allZero l

theorem evalD_of_allZero (x : ℝ) : ∀ l : List ℤ, allZero l = true → evalD l x = 0
  | [], _ => by simp [evalD]
  | a :: l, h => by
      simp only [allZero, Bool.and_eq_true, beq_iff_eq] at h
      simp [evalD, h.1, evalD_of_allZero x l h.2]

/-- Exact division of a descending list by the descending divisor `lc :: s`, with fuel.
Each step requires the leading coefficient to be an exact multiple of `lc`; otherwise the
result is the nonzero list `[1]`. -/
def redF (lc : ℤ) (s : List ℤ) : ℕ → List ℤ → List ℤ
  | 0, r => r
  | _ + 1, [] => []
  | n + 1, c :: r =>
      if s.length ≤ r.length then
        if c = c / lc * lc then redF lc s n (subFront (c / lc) r s) else [1]
      else c :: r

theorem redF_sound (lc : ℤ) (s : List ℤ) (x : ℝ) (hP : evalD (lc :: s) x = 0) :
    ∀ (n : ℕ) (r : List ℤ), allZero (redF lc s n r) = true → evalD r x = 0
  | 0, r, h => evalD_of_allZero x r h
  | _ + 1, [], _ => by simp [evalD]
  | n + 1, c :: r, h => by
      simp only [redF] at h
      split_ifs at h with h1 h2
      · have ih := redF_sound lc s x hP n _ h
        obtain ⟨-, he⟩ := evalD_subFront (c / lc) x r s h1
        rw [he] at ih
        have hP' : (lc : ℝ) * x ^ s.length + evalD s x = 0 := by simpa only [evalD] using hP
        have hc : (c : ℝ) = ((c / lc : ℤ) : ℝ) * lc := by rw [← Int.cast_mul, ← h2]
        have hp : x ^ r.length = x ^ (r.length - s.length) * x ^ s.length := by
          rw [← pow_add, Nat.sub_add_cancel h1]
        simp only [evalD]
        rw [hp]
        linear_combination ih + ((c / lc : ℤ) : ℝ) * x ^ (r.length - s.length) * hP' +
          x ^ (r.length - s.length) * x ^ s.length * hc
      · exact absurd h (by decide)
      · exact evalD_of_allZero x _ h

def divCheckD : List ℤ → List ℤ → Bool
  | [], _ => false
  | lc :: s, r => allZero (redF lc s r.length r)

/-- Kernel-checkable certificate that `P` divides `E` in `ℤ[x]` (both ascending). -/
def divCheck (P E : List ℤ) : Bool := divCheckD P.reverse E.reverse

theorem evalL_eq_zero_of_divCheck (P E : List ℤ) (x : ℝ) (hP : evalL P x = 0)
    (h : divCheck P E = true) : evalL E x = 0 := by
  rw [← evalD_reverse x P] at hP
  rw [← evalD_reverse x E]
  unfold divCheck at h
  generalize P.reverse = Pr at hP h
  cases Pr with
  | nil => simp [divCheckD] at h
  | cons lc s =>
      simp only [divCheckD] at h
      exact redF_sound lc s x hP _ _ h

/-! ## Kronecker-substitution certificate (fast: a few big-integer operations per identity) -/

/-- `l.natAbs`-bound predicate on coefficients. -/
def Bnd (C : ℕ) (l : List ℤ) : Prop := ∀ c ∈ l, c.natAbs ≤ C

def norm1 : List ℤ → ℕ
  | [] => 0
  | a :: p => a.natAbs + norm1 p

def supN : List ℤ → ℕ
  | [] => 0
  | a :: p => max a.natAbs (supN p)

theorem bnd_nil (C : ℕ) : Bnd C [] := fun c hc => by simp at hc

theorem bnd_cons {C : ℕ} {a : ℤ} {l : List ℤ} (ha : a.natAbs ≤ C) (hl : Bnd C l) :
    Bnd C (a :: l) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact ha
  · exact hl c hc

theorem bnd_tail {C : ℕ} {a : ℤ} {l : List ℤ} (h : Bnd C (a :: l)) : Bnd C l :=
  fun c hc => h c (by simp [hc])

theorem bnd_head {C : ℕ} {a : ℤ} {l : List ℤ} (h : Bnd C (a :: l)) : a.natAbs ≤ C :=
  h a (by simp)

theorem bnd_mono {C D : ℕ} (hCD : C ≤ D) {l : List ℤ} (h : Bnd C l) : Bnd D l :=
  fun c hc => (h c hc).trans hCD

theorem bnd_supN : ∀ l : List ℤ, Bnd (supN l) l
  | [] => bnd_nil _
  | _ :: l => bnd_cons (le_max_left _ _) (bnd_mono (le_max_right _ _) (bnd_supN l))

theorem bnd_addL {C₁ C₂ : ℕ} : ∀ (p q : List ℤ), Bnd C₁ p → Bnd C₂ q → Bnd (C₁ + C₂) (addL p q)
  | [], q, _, hq => by simpa [addL] using bnd_mono (Nat.le_add_left _ _) hq
  | a :: p, [], hp, _ => by simpa [addL] using bnd_mono (Nat.le_add_right _ _) hp
  | a :: p, b :: q, hp, hq => by
      simp only [addL]
      exact bnd_cons ((Int.natAbs_add_le a b).trans (Nat.add_le_add (bnd_head hp) (bnd_head hq)))
        (bnd_addL p q (bnd_tail hp) (bnd_tail hq))

theorem norm1_addL : ∀ p q : List ℤ, norm1 (addL p q) ≤ norm1 p + norm1 q
  | [], q => by simp [addL, norm1]
  | a :: p, [] => by simp [addL, norm1]
  | a :: p, b :: q => by
      simp only [addL, norm1]
      have := norm1_addL p q
      have := Int.natAbs_add_le a b
      omega

theorem bnd_smulL (c : ℤ) {C : ℕ} : ∀ (p : List ℤ), Bnd C p → Bnd (c.natAbs * C) (smulL c p)
  | [], _ => by simp [smulL, bnd_nil]
  | a :: p, hp => by
      simp only [smulL]
      refine bnd_cons ?_ (bnd_smulL c p (bnd_tail hp))
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ (bnd_head hp)

theorem norm1_smulL (c : ℤ) : ∀ p : List ℤ, norm1 (smulL c p) = c.natAbs * norm1 p
  | [] => by simp [smulL, norm1]
  | a :: p => by
      simp only [smulL, norm1, Int.natAbs_mul, norm1_smulL c p]
      ring

theorem bnd_mulL {C : ℕ} (g : List ℤ) (hg : Bnd C g) : ∀ f : List ℤ, Bnd (norm1 f * C) (mulL f g)
  | [] => by simp [mulL, bnd_nil]
  | a :: f => by
      simp only [mulL, norm1]
      have h1 := bnd_smulL a g hg
      have h2 : Bnd (norm1 f * C) (0 :: mulL f g) := bnd_cons (by simp) (bnd_mulL g hg f)
      have := bnd_addL _ _ h1 h2
      rwa [← Nat.add_mul] at this

theorem norm1_mulL (g : List ℤ) : ∀ f : List ℤ, norm1 (mulL f g) ≤ norm1 f * norm1 g
  | [] => by simp [mulL, norm1]
  | a :: f => by
      simp only [mulL, norm1]
      have h1 := norm1_addL (smulL a g) (0 :: mulL f g)
      have h2 := norm1_mulL g f
      simp only [norm1, norm1_smulL, Int.natAbs_zero, zero_add] at h1
      rw [Nat.add_mul]
      exact h1.trans (Nat.add_le_add_left h2 _)

/-- Integer Horner evaluation (kernel-friendly). -/
def hornerZ : List ℤ → ℤ → ℤ
  | [], _ => 0
  | a :: p, X => a + X * hornerZ p X

theorem hornerZ_eq : ∀ (p : List ℤ) (X : ℤ), hornerZ p X = evalR p X
  | [], _ => rfl
  | a :: p, X => by simp [hornerZ, hornerZ_eq p X]

/-- If all coefficients are smaller than `X` in absolute value and the list vanishes at `X`,
then it is the zero polynomial. -/
theorem evalL_eq_zero_of_kron (X : ℤ) (hX : 0 < X) (C : ℕ) (hC : (C : ℤ) < X) :
    ∀ r : List ℤ, Bnd C r → evalR r X = 0 → ∀ x : ℝ, evalL r x = 0
  | [], _, _, x => rfl
  | c :: r, hb, h0, x => by
      have hc := bnd_head hb
      have hcC : |c| < X := by
        have : ((c.natAbs : ℕ) : ℤ) ≤ C := by exact_mod_cast hc
        rw [Int.natCast_natAbs] at this
        linarith
      obtain ⟨hc1, hc2⟩ := abs_lt.1 hcC
      simp only [evalR_cons, Int.cast_id] at h0
      set t := evalR r X with ht
      have ht0 : t = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have : t ≤ -1 := by omega
          nlinarith
        · have : 1 ≤ t := by omega
          nlinarith
      have hc0 : c = 0 := by rw [ht0] at h0; linarith
      have ih := evalL_eq_zero_of_kron X hX C hC r (bnd_tail hb) ht0 x
      simp [evalL_cons, hc0, ih]

/-- Polynomial expressions over `List ℤ` leaves. -/
inductive PE where
  | lit : List ℤ → PE
  | add : PE → PE → PE
  | sub : PE → PE → PE
  | mul : PE → PE → PE

namespace PE

/-- The coefficient list denoted by an expression (never computed by the certificate). -/
def toL : PE → List ℤ
  | lit l => l
  | add a b => addL a.toL b.toL
  | sub a b => subL a.toL b.toL
  | mul a b => mulL a.toL b.toL

/-- Real value of an expression at `x`. -/
def evalReal (x : ℝ) : PE → ℝ
  | lit l => evalL l x
  | add a b => a.evalReal x + b.evalReal x
  | sub a b => a.evalReal x - b.evalReal x
  | mul a b => a.evalReal x * b.evalReal x

/-- Integer value at `X` (kernel-computed). -/
def evalZ (X : ℤ) : PE → ℤ
  | lit l => hornerZ l X
  | add a b => a.evalZ X + b.evalZ X
  | sub a b => a.evalZ X - b.evalZ X
  | mul a b => a.evalZ X * b.evalZ X

/-- `(1-norm bound, sup-norm bound)` of the coefficients of `toL`. -/
def nrm : PE → ℕ × ℕ
  | lit l => (norm1 l, supN l)
  | add a b => (a.nrm.1 + b.nrm.1, a.nrm.2 + b.nrm.2)
  | sub a b => (a.nrm.1 + b.nrm.1, a.nrm.2 + b.nrm.2)
  | mul a b => (a.nrm.1 * b.nrm.1, a.nrm.1 * b.nrm.2)

theorem evalReal_eq (x : ℝ) : ∀ e : PE, e.evalReal x = evalL e.toL x
  | lit l => rfl
  | add a b => by simp only [evalReal, toL, evalL_addL, evalReal_eq x a, evalReal_eq x b]
  | sub a b => by simp only [evalReal, toL, evalL_subL, evalReal_eq x a, evalReal_eq x b]
  | mul a b => by simp only [evalReal, toL, evalL_mulL, evalReal_eq x a, evalReal_eq x b]

theorem evalZ_eq (X : ℤ) : ∀ e : PE, e.evalZ X = evalR e.toL X
  | lit l => hornerZ_eq l X
  | add a b => by simp only [evalZ, toL, evalR_addL, evalZ_eq X a, evalZ_eq X b]
  | sub a b => by simp only [evalZ, toL, evalR_subL, evalZ_eq X a, evalZ_eq X b]
  | mul a b => by simp only [evalZ, toL, evalR_mulL, evalZ_eq X a, evalZ_eq X b]

theorem nrm_sound : ∀ e : PE, Bnd e.nrm.2 e.toL ∧ norm1 e.toL ≤ e.nrm.1
  | lit l => ⟨bnd_supN l, le_rfl⟩
  | add a b => by
      obtain ⟨ha1, ha2⟩ := nrm_sound a
      obtain ⟨hb1, hb2⟩ := nrm_sound b
      refine ⟨bnd_addL _ _ ha1 hb1, ?_⟩
      have := norm1_addL a.toL b.toL
      simp only [nrm, toL]
      omega
  | sub a b => by
      obtain ⟨ha1, ha2⟩ := nrm_sound a
      obtain ⟨hb1, hb2⟩ := nrm_sound b
      have hs := bnd_smulL (-1) b.toL hb1
      simp only [Int.natAbs_neg, Int.natAbs_one, one_mul] at hs
      refine ⟨bnd_addL _ _ ha1 hs, ?_⟩
      have h1 := norm1_addL a.toL (smulL (-1) b.toL)
      rw [norm1_smulL] at h1
      simp only [Int.natAbs_neg, Int.natAbs_one, one_mul] at h1
      simp only [nrm, toL, subL]
      omega
  | mul a b => by
      obtain ⟨ha1, ha2⟩ := nrm_sound a
      obtain ⟨hb1, hb2⟩ := nrm_sound b
      refine ⟨bnd_mono (Nat.mul_le_mul_right _ ha2) (bnd_mulL _ hb1 a.toL), ?_⟩
      simp only [nrm, toL]
      exact (norm1_mulL b.toL a.toL).trans (Nat.mul_le_mul ha2 hb2)

end PE

/-- Core Kronecker lemma: an exact integer identity at a large `X` plus coefficient bounds
give the polynomial identity `E = q * P`, hence `E(x) = 0` at every root `x` of `P`. -/
theorem kron_core (P q : List ℤ) (E : PE) (X : ℤ) (hX : 0 < X)
    (h1 : hornerZ q X * hornerZ P X = E.evalZ X)
    (h2 : ((E.nrm.2 + norm1 q * supN P : ℕ) : ℤ) < X) (x : ℝ) (hP : evalL P x = 0) :
    E.evalReal x = 0 := by
  obtain ⟨hE, -⟩ := PE.nrm_sound E
  have hqP := bnd_mulL P (bnd_supN P) q
  have hs := bnd_smulL (-1) (mulL q P) hqP
  simp only [Int.natAbs_neg, Int.natAbs_one, one_mul] at hs
  have hR := bnd_addL _ _ hE hs
  have hR0 : evalR (subL E.toL (mulL q P)) X = 0 := by
    rw [evalR_subL, evalR_mulL, ← PE.evalZ_eq, ← hornerZ_eq, ← hornerZ_eq, h1, sub_self]
  have := evalL_eq_zero_of_kron X hX _ h2 (subL E.toL (mulL q P)) hR hR0 x
  rw [evalL_subL, evalL_mulL, hP, mul_zero, sub_zero, ← PE.evalReal_eq] at this
  exact this

/-- Balanced base-`X` digit. -/
def balDigit (X N : ℤ) : ℤ := if X < 2 * (N % X) then N % X - X else N % X

/-- Balanced base-`X` digits of `N` (ascending), with fuel. -/
def decodeBal (X : ℤ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n + 1, N => balDigit X N :: decodeBal X n ((N - balDigit X N) / X)

/-- The Kronecker certificate: with `X = 2^K`, the quotient `E(X) / P(X)` is decoded into
balanced digits `q` (fuel `n`), and the check verifies `q(X) P(X) = E(X)` and the coefficient
bound `‖E‖∞ + ‖q‖₁ ‖P‖∞ < X`. -/
def kronCheck (P : List ℤ) (E : PE) (K n : ℕ) : Bool :=
  (hornerZ (decodeBal (Int.ofNat (Nat.pow 2 K)) n
      (E.evalZ (Int.ofNat (Nat.pow 2 K)) / hornerZ P (Int.ofNat (Nat.pow 2 K))))
      (Int.ofNat (Nat.pow 2 K)) * hornerZ P (Int.ofNat (Nat.pow 2 K))
    == E.evalZ (Int.ofNat (Nat.pow 2 K))) &&
  Nat.blt (E.nrm.2 + norm1 (decodeBal (Int.ofNat (Nat.pow 2 K)) n
      (E.evalZ (Int.ofNat (Nat.pow 2 K)) / hornerZ P (Int.ofNat (Nat.pow 2 K)))) * supN P)
    (Nat.pow 2 K)

theorem evalReal_eq_zero_of_kronCheck (P : List ℤ) (E : PE) (K n : ℕ) (x : ℝ)
    (hP : evalL P x = 0) (h : kronCheck P E K n = true) : E.evalReal x = 0 := by
  simp only [kronCheck, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine kron_core P _ E (Int.ofNat (Nat.pow 2 K)) ?_ h1 ?_ x hP
  · rw [Int.ofNat_eq_natCast, Nat.pow_eq]; positivity
  · rw [Int.ofNat_eq_natCast]; exact_mod_cast h2

theorem evalL_eq_zero_of_kronCheck (P : List ℤ) (E : PE) (K n : ℕ) (x : ℝ)
    (hP : evalL P x = 0) (h : kronCheck P E K n = true) : evalL E.toL x = 0 := by
  rw [← PE.evalReal_eq]; exact evalReal_eq_zero_of_kronCheck P E K n x hP h

/-! ## Interval enclosures -/

/-- Homogenised integer evaluation: `hev a B p = B ^ len p * evalL p (a / B)`. -/
def hev (a : ℤ) (B : ℕ) : List ℤ → ℤ
  | [] => 0
  | c :: p => c * Int.ofNat (Nat.pow B (p.length + 1)) + a * hev a B p

theorem hev_spec (a : ℤ) (B : ℕ) (hB : 0 < B) : ∀ p : List ℤ,
    (hev a B p : ℝ) = (B : ℝ) ^ p.length * evalL p ((a : ℝ) / B)
  | [] => by simp [hev]
  | c :: p => by
      have hB' : (B : ℝ) * ((a : ℝ) / B) = a := by
        have : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
        field_simp
      simp only [hev, Int.ofNat_eq_natCast, Nat.pow_eq]
      push_cast
      rw [hev_spec a B hB p]
      simp only [evalL_cons, List.length_cons]
      rw [pow_succ]
      linear_combination (-((B : ℝ) ^ p.length * evalL p ((a : ℝ) / B))) * hB'

/-- Positive part of the coefficients. -/
def posL : List ℤ → List ℤ
  | [] => []
  | c :: p => (if c < 0 then 0 else c) :: posL p

/-- Negative part of the coefficients (as nonnegative integers). -/
def negL : List ℤ → List ℤ
  | [] => []
  | c :: p => (if c < 0 then -c else 0) :: negL p

theorem length_posL : ∀ p : List ℤ, (posL p).length = p.length
  | [] => rfl
  | _ :: p => by simp [posL, length_posL p]

theorem length_negL : ∀ p : List ℤ, (negL p).length = p.length
  | [] => rfl
  | _ :: p => by simp [negL, length_negL p]

theorem posL_nonneg : ∀ p : List ℤ, ∀ c ∈ posL p, 0 ≤ c
  | [], c, hc => by simp [posL] at hc
  | d :: p, c, hc => by
      simp only [posL, List.mem_cons] at hc
      rcases hc with rfl | hc
      · split_ifs <;> omega
      · exact posL_nonneg p c hc

theorem negL_nonneg : ∀ p : List ℤ, ∀ c ∈ negL p, 0 ≤ c
  | [], c, hc => by simp [negL] at hc
  | d :: p, c, hc => by
      simp only [negL, List.mem_cons] at hc
      rcases hc with rfl | hc
      · split_ifs <;> omega
      · exact negL_nonneg p c hc

theorem evalL_pos_sub_neg (x : ℝ) :
    ∀ p : List ℤ, evalL (posL p) x - evalL (negL p) x = evalL p x
  | [] => by simp [posL, negL]
  | c :: p => by
      have ih := evalL_pos_sub_neg x p
      simp only [posL, negL, evalL_cons] at ih ⊢
      have hz : (if c < 0 then 0 else c) - (if c < 0 then -c else 0) = c := by
        split_ifs <;> omega
      have hc : (((if c < 0 then 0 else c : ℤ)) : ℝ) - (((if c < 0 then -c else 0 : ℤ)) : ℝ) = c := by
        rw [← Int.cast_sub, hz]
      linear_combination hc + x * ih

theorem evalL_mono (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : ∀ p : List ℤ, (∀ c ∈ p, 0 ≤ c) →
    0 ≤ evalL p x ∧ evalL p x ≤ evalL p y
  | [], _ => by simp
  | c :: p, h => by
      have hc : (0 : ℝ) ≤ c := by exact_mod_cast h c (by simp)
      obtain ⟨h1, h2⟩ := evalL_mono x y hx hxy p (fun d hd => h d (by simp [hd]))
      simp only [evalL_cons]
      have h3 : x * evalL p x ≤ y * evalL p y := mul_le_mul hxy h2 h1 (hx.trans hxy)
      exact ⟨by nlinarith [mul_nonneg hx h1], by linarith⟩

/-- Enclosure: for `0 ≤ a/B ≤ x ≤ b/B`, `B^len p * evalL p x` lies between explicit integers. -/
theorem evalL_bounds (p : List ℤ) (a b : ℤ) (B : ℕ) (hB : 0 < B) (ha : 0 ≤ a) (x : ℝ)
    (hax : (a : ℝ) / B ≤ x) (hxb : x ≤ (b : ℝ) / B) :
    ((hev a B (posL p) - hev b B (negL p) : ℤ) : ℝ) ≤ (B : ℝ) ^ p.length * evalL p x ∧
    (B : ℝ) ^ p.length * evalL p x ≤ ((hev b B (posL p) - hev a B (negL p) : ℤ) : ℝ) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have ha0 : (0 : ℝ) ≤ (a : ℝ) / B := div_nonneg (by exact_mod_cast ha) hB0.le
  have hx0 : 0 ≤ x := ha0.trans hax
  obtain ⟨-, p1⟩ := evalL_mono _ _ ha0 hax (posL p) (posL_nonneg p)
  obtain ⟨-, p2⟩ := evalL_mono _ _ hx0 hxb (posL p) (posL_nonneg p)
  obtain ⟨-, n1⟩ := evalL_mono _ _ ha0 hax (negL p) (negL_nonneg p)
  obtain ⟨-, n2⟩ := evalL_mono _ _ hx0 hxb (negL p) (negL_nonneg p)
  have hpow : (0 : ℝ) ≤ (B : ℝ) ^ p.length := (pow_pos hB0 _).le
  push_cast
  rw [hev_spec a B hB (posL p), hev_spec b B hB (negL p), hev_spec b B hB (posL p),
    hev_spec a B hB (negL p), length_posL, length_negL, ← evalL_pos_sub_neg x p]
  constructor
  · rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (by linarith) hpow
  · rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (by linarith) hpow

theorem evalL_pos_of_bounds (p : List ℤ) (a b : ℤ) (B : ℕ) (hB : 0 < B) (ha : 0 ≤ a) (x : ℝ)
    (hax : (a : ℝ) / B ≤ x) (hxb : x ≤ (b : ℝ) / B)
    (h : 0 < hev a B (posL p) - hev b B (negL p)) : 0 < evalL p x := by
  have hb := (evalL_bounds p a b B hB ha x hax hxb).1
  have hpow : (0 : ℝ) < (B : ℝ) ^ p.length := pow_pos (by exact_mod_cast hB) _
  have h' : (0 : ℝ) < ((hev a B (posL p) - hev b B (negL p) : ℤ) : ℝ) := by exact_mod_cast h
  by_contra hc
  push Not at hc
  nlinarith

theorem evalL_neg_of_bounds (p : List ℤ) (a b : ℤ) (B : ℕ) (hB : 0 < B) (ha : 0 ≤ a) (x : ℝ)
    (hax : (a : ℝ) / B ≤ x) (hxb : x ≤ (b : ℝ) / B)
    (h : hev b B (posL p) - hev a B (negL p) < 0) : evalL p x < 0 := by
  have hb := (evalL_bounds p a b B hB ha x hax hxb).2
  have hpow : (0 : ℝ) < (B : ℝ) ^ p.length := pow_pos (by exact_mod_cast hB) _
  have h' : ((hev b B (posL p) - hev a B (negL p) : ℤ) : ℝ) < 0 := by exact_mod_cast h
  by_contra hc
  push Not at hc
  nlinarith

theorem evalL_neg_of_hev (p : List ℤ) (a : ℤ) (B : ℕ) (hB : 0 < B) (h : hev a B p < 0) :
    evalL p ((a : ℝ) / B) < 0 := by
  have hs := hev_spec a B hB p
  have hpow : (0 : ℝ) < (B : ℝ) ^ p.length := pow_pos (by exact_mod_cast hB) _
  have h' : ((hev a B p : ℤ) : ℝ) < 0 := by exact_mod_cast h
  rw [hs] at h'
  by_contra hc
  push Not at hc
  nlinarith

theorem evalL_pos_of_hev (p : List ℤ) (a : ℤ) (B : ℕ) (hB : 0 < B) (h : 0 < hev a B p) :
    0 < evalL p ((a : ℝ) / B) := by
  have hs := hev_spec a B hB p
  have hpow : (0 : ℝ) < (B : ℝ) ^ p.length := pow_pos (by exact_mod_cast hB) _
  have h' : (0 : ℝ) < ((hev a B p : ℤ) : ℝ) := by exact_mod_cast h
  rw [hs] at h'
  by_contra hc
  push Not at hc
  nlinarith

/-! ## Polynomial view -/

noncomputable def toPoly : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: p => Polynomial.C a + Polynomial.X * toPoly p

theorem aeval_toPoly (x : ℝ) : ∀ p : List ℤ, Polynomial.aeval x (toPoly p) = evalL p x
  | [] => by simp [toPoly]
  | a :: p => by simp [toPoly, aeval_toPoly x p]

/-! ## The data: `P156` and the isolating interval -/

/-- Ascending integer coefficients of `P156`, the minimal polynomial of `m*` (degree 156, irreducible over ℚ by PARI, content 1, 26 real roots; `m*` is its smallest positive root). -/
def P156L : List ℤ := [
  -4481307069125294243515653512263229018241761280000,
  459774353958519008121311202297298536102459604992000,
  -23167482283209376780953441528774022194142728998092800,
  764779640614445208294551261918248156424365801513943040,
  -18615696384973473887627127248437010771350263636084916224,
  356574294651092939909235177762946459634599547685555929088,
  -5601144782466893573487369703552233031961961445296137306112,
  74243423787138086324340779417585282436774759060646895026176,
  -847914875089352683338705045179226991268905796796819643039744,
  8476481744198881586494732916166758283703317129205492387676160,
  -75083422452607005082290198430993117710012505726921924449140736,
  594919394226165851460448879780810542254071685269047303838105600,
  -4247583456930312914394032206645516024431046940670470940170125312,
  27478433759347383771804991332741565882486853132100836102655442944,
  -161697712052013803495071046406052312697128798932123480225893842944,
  867575917638852260949437913762014174605005250290796377135478996992,
  -4247661121800263472349666707598607058825578160779309618286062206976,
  18958912654926131098210004478058200914036512146689979916675968925696,
  -76902811592969360246874839512320074412396826112192266794150169411584,
  281789910960246075538782248003171030208636741983104686698229445689344,
  -923321300283675911655266796001469567551997934242585030097032102019072,
  2661581081999137470064203951527232795598104444394240922730951912456192,
  -6584416769604831019468499270435589745366367905541050315597296087072768,
  13587242795894798029416811127485425488193462766030150195521613635518464,
  -24412276280535943475669103780162379139812341640965154790322054233063424,
  61334972781225511806213803664728719902121287233928000994265572059381760,
  -336633155522249920204464487579257713418247450889708449715523409808457728,
  2102683183595173563475784674816788204104838003086044958683491650957737984,
  -11007197416752356592671424025448598036117760961787514602461238764968607744,
  48021299345282991899191748719171999428040334592213815619152654319862415360,
  -179100364330867670161607143424880328257794448012336056354614703156755431424,
  580755726243983175015461838973136130794910035997777088826063712014888337408,
  -1649226344986825385781029192599669797730148117296697850237505149258512203776,
  4104544914073603864071285209968234790380123720841976368040954942521155256320,
  -8964055565444833865571642645439076946675334595425228361358908041742761590784,
  17668633576799291640346467114883040108086608214455118049676875090754250211328,
  -36025286102666747884088553498032480290401301732132206804035536183833479086080,
  100489422326534674326159317474151746539272811975637080480749645631465759703040,
  -394441513321438161138201293807331230969601638213877777976174533372819229638656,
  1653508759205443135821250306140843080059249999474589097548388077583362410151936,
  -6343873537196684010944832187578361606253505621865782893951838812129038679670784,
  21563936885819913558971482948187159193959923854240663188265003924365931494506496,
  -65006054055053865122130282249417360417575615782607463577678199213762165214281728,
  174468722832476574784333598401822533408833585560497314265020759347279078757498880,
  -416236829274798574119464987660478616520894340710830189227300786890885113548111872,
  872047598795120780451003285479254557164700069666110855342076317346620513686913024,
  -1549976627753317286912188665027113235801537511065753403853395314042448022257270784,
  2107614371734235434076796704793193524499877051810432884477209895064824610719268864,
  -1216505280408984771554913946078936736083516013927887811514374472422295018368073728,
  -4584241120178236308124263835626434183891243395658093478351928943674019981018923008,
  22412961359078779922761516808493468489641241254018788913271161531510410052918329344,
  -63959554249391193772222309893527906476701563894621734767362926727858148736552108032,
  143046464120119894890344896816410181076429281536037586481906908255367713321230577664,
  -264462941615485598525672510853534457095711756139924240912317734497126346013195223040,
  396239061653835711619512392027196596832044743571117131429123264043392632319310521344,
  -418247596107038765577267883222968417638777208631312081628312552116677885956687563776,
  49525403638656987384845661592321421474152020079486009757071211636558758160198101760,
  1217582938719400116559287280850526514441117290432050307467603260939053782415142226944,
  -4100854132397316149366754210270684918426261182780500438786262561548712283151335026112,
  9288305810652139362156423997378819236149139964119759882532174347637355822923470561984,
  -16776028397878934841734014987017895112766771354556111440911594750857246250782888218656,
  24590636343203960619243058512232770296981112936405336073481231860664232679429418580704,
  -26863418748353895545679269763087876305230941448716639221435605878218135621281205033176,
  11641043208302139731670143372850269468091958100719599099102966459093283041985997276348,
  40445297970169533280307971406697949150829993643166140181396587007836852410210738200179,
  -154543448391180715673968629804352269740184775198366077010262157230326050719074176046012,
  353929901167203807135446597204927607016151304505040358086743173386129673952673075713984,
  -642986787483034631178976066811056292057811899267353639334332063559940155211708152720672,
  978527432632655894382751022667621035086572761010862194145861490403304682594687958308594,
  -1230329159010912714145443877379263044277487535397608742337219409512430817875173122766044,
  1137023231623950580432604073617760811006269995645552355912536534580315317744511588217338,
  -269983286607613313675707282040138528978162454045959546492937073799255387378391305716396,
  -1976649869874077985410452862665921957019996826687476941456488794351105481095847220280519,
  6350208798422459765518650245952583846286075460549833085342626824599176396082915566984228,
  -13643795872661197332010453785147344069801064970478921934129122608732862604043610370153066,
  24539779543301949000285054696629374732606131989035263239898722164307559552652192726242452,
  -39411137471776588904296129958024302182829829906812116494097693065338036709065352543622525,
  58119925850020784257600709829864087711014809948598871791809565109471775645264270814438984,
  -79866780045478720422301624500249920676534707589584129657222228434119685020550545713791072,
  103147004082003545038605439944357918645775120420888618298438481283800311603450777774458132,
  -125853414471755584855015584629139365618639105979817148397666754125753494203580444143939199,
  145534641778817364938607311066810044003084358573091062100586359630803708815801255590707512,
  -159776754594036689982034608607205268775015520059612131295934955538830386245362476622965246,
  166637007042001292289582071481777560887364668774740083135071374523783999767661738311959092,
  -165033767166332763106527851451277631858094080759459343888593550051633916302904265843754048,
  154996090549649767776931823752508771695705035926846085253272209550112428636909825027359820,
  -137703235675528920385618384019832476720106707558763884338666134295898442906538409546053008,
  115293335471934524532525716279269828933781882341979994408474313283253520053396274733549276,
  -90478354485466144073824613369375499287034570351988135239830683430937894719063412249115215,
  66052408202206273429662454510562148026036724566298979986303295215101959681258484972578808,
  -44407302367994308803078809592384908203929093837875331094606905788615705321382589288730562,
  27164606895606676205863037548829067573901723564875043535648613340781688519833837319839304,
  -14999414543676182999629497110317114731648511594762134750588652925550098727649454212630605,
  7678036072953914265629126629444946618683019979988403455046166760003403464249565770648244,
  -4276505377576406493879674966023762539017882478985055435672648517710837971560714075136756,
  3505071587204417180512413945038403710860045384586487353183898605630335074273083350377688,
  -4046749431561233249640630385419277203329418226963075272162718094426467927307136249645692,
  4827991304063661481276430626081298194636720515538648589474315961731182802039986924630140,
  -5170565610851856039974651791936474307966018603698428026358248775730254246817306932593842,
  4813864719910702092070737249993236486413787309493769025516240441489247193849235434931832,
  -3832896512237675690257657376017802795499529584338050925687830053751575971003844163201585,
  2499148131767168114049941884428554239755921659718577716932405993120366616646708631994872,
  -1135469427708320553752995462095499791893417601527875318802903452349207815231829052941010,
  4632202048942166948200717374147842541435950123287861752467999819447042066679632885664,
  748812466336701062316800305976988492543743889180572561977537794535489605486711219326334,
  -1104232860142981197521566299573570669356902105919338439686388448781673657149658138326524,
  1133605162051137077753848292977990597619545522321738655055466131250767118313347683988520,
  -954424271484547311840826506241438791754054762415703238457960964837275462356618046699524,
  685765118789408243826555886215541840978812718039470673785124220228814161639770522866214,
  -419118485485366257176450622833983387789817459655305021311435481579573756704035089824444,
  207160534847448515248313765316594680211717041953177283891069168174432865599644991864800,
  -67064161521348346411137017110182945961459409882474151808539408565392375270895776699936,
  -8196637147179530498123537507128507011159105675460178244863986401597493418246688348256,
  37006024783877945733445025481984050912752202114837579894529057965069306482159832437080,
  -39053435858129946757325687059553975670442518255767636540144588406124003452202980389440,
  29711454907317453350091102756833271598167442695744973185673419594774150227376411946852,
  -18391484309617060618313269794962521894892995816979685469777661885117161259078944864405,
  9397731350343598906415123829832212280211696287970010552506035621525196273931027719704,
  -3738604800749555871522703668827214004386365205016713671430377326975894040657672959424,
  839682708759723339979590356902159570384995771501706928794758319542494216728724945104,
  301844575275576859615831946149012406182723639523905345886982155649293560641562996740,
  -545733444751254686803888921068985471984858816858919372134041975360129218340670048880,
  442614383653395853564657224706784722361466001148779385613688130306225818622410518804,
  -271240867504233455885967763669050821019946531889369396923754399038772869348591322760,
  136410260580495934702754013225073599047004712714861024184869831974359003527442847368,
  -56204108086105918518048017024374654691059602134367708261457948169508028656723044448,
  17355774114943989170907354354375638498618952600167761569384903299839977973781962548,
  -2237524387087021530321824563083890648708745603453664449152789274927138666531177768,
  -1895529023398572297645053675295779619039185852805779955511733192903767194551141444,
  2048017792130667130000781576916096287850459072092874576706446451015848094042623616,
  -1291075488819431891222149856363241739028968260092384699613675006656686102551655136,
  640321947843488405415486558065560502153303956097782290600942827056850298548221824,
  -266983503395031460398195649003472158353096184562477535530750493452490453128612144,
  95209656221150402937746997443540670457362155515570117339368988630138762421096512,
  -28907720587426458484122864645905506513942518333558916523141656981974778532582912,
  7290124715499779510201291170822947187546513689679476507545052397809663962033792,
  -1429895584681462009231957513012091927874608787893489610214675368480552688304832,
  172407789513047690156475224684442278139157234804683328346881475370153631137280,
  9996878237409510444715439509453561816350161586338646240519272070429465792000,
  -12631549681153065249310796640286603780135268247473209751036137999469751514112,
  4061028550117854481014816567550120522797986747816998421412464547371214608128,
  -825337526636232322248579147791207798239864721257981399290962396350096317440,
  99241904057827632142162754294737904180906203581543846789953274285257673728,
  1945430939187547089300172433858223986895980814651777664205520560856100864,
  -4589392983288187650287480974742746219145667698780698383830864003736559616,
  1396279071186517523944348082962110810098646100524359496132039408056451072,
  -280011835401050808397371260095944238607596290636892946466924110141308928,
  41480132897316863403086025185117631639365286627408541078398842507689984,
  -4148257921919673709476421157820836318946592954085578311726648282972160,
  78474176818914228812475248511012966189170948574789724490398519001088,
  74507623015301021744027333026851815213927503588696838131043422961664,
  -18796631005466691163983509928137139031348860885923097728393092792320,
  2688025899495085672095893299849047644340875717297138428202950066176,
  -253727483108447145892269442692314784998795304129275353685878112256,
  15545138757906972460994208797697485821338002535931718837848768512,
  -556775407042876205013866715967860966176622819604341267212795904,
  8734740297709058844284839848662271523253777038063338283597824]

/-- `floor(m* * 10^300)`. -/
def mloN : ℤ := 271812255359307094464880424463844639019225895250724458328596646831175322643046999387916720515759735161994965349878701844504745335310401442846899928710086772103534339641000022292721171717696448253087443954355521332798985022752776089207175017934176027236463275862919353331692853055622812009805054437753

/-- `mloN + 1`. -/
def mhiN : ℤ := 271812255359307094464880424463844639019225895250724458328596646831175322643046999387916720515759735161994965349878701844504745335310401442846899928710086772103534339641000022292721171717696448253087443954355521332798985022752776089207175017934176027236463275862919353331692853055622812009805054437754

/-- `B300 = 10 ^ 300`, the common denominator of `lo` and `hi`. -/
def B300 : ℕ := 10 ^ 300

theorem B300_pos : 0 < B300 := by decide +kernel

theorem mhiN_eq : mhiN = mloN + 1 := by decide +kernel

/-- Rational isolating interval `[lo, hi]` for `m*`, width `10^-300`. -/
def lo : ℚ := (mloN : ℚ) / (B300 : ℚ)
def hi : ℚ := (mhiN : ℚ) / (B300 : ℚ)

theorem lo_real : (lo : ℝ) = (mloN : ℝ) / (B300 : ℝ) := by simp [lo]
theorem hi_real : (hi : ℝ) = (mhiN : ℝ) / (B300 : ℝ) := by simp [hi]

theorem mloN_nonneg : 0 ≤ mloN := by decide +kernel

/-- Exact kernel evaluation: `P156(lo) < 0`. -/
theorem P_lo_neg : hev mloN B300 P156L < 0 := by decide +kernel

/-- Exact kernel evaluation: `P156(hi) > 0`. -/
theorem P_hi_pos : 0 < hev mhiN B300 P156L := by decide +kernel

/-- Enclosure of the derivative on `[lo, hi]`: `P156' > 0` there. -/
theorem dP_pos :
    0 < hev mloN B300 (posL (derivL P156L)) - hev mhiN B300 (negL (derivL P156L)) := by
  decide +kernel

theorem evalP_lo : evalL P156L (lo : ℝ) < 0 := by
  rw [lo_real]; exact evalL_neg_of_hev _ _ _ B300_pos P_lo_neg

theorem evalP_hi : 0 < evalL P156L (hi : ℝ) := by
  rw [hi_real]; exact evalL_pos_of_hev _ _ _ B300_pos P_hi_pos

theorem lo_le_hi : (lo : ℝ) ≤ hi := by
  rw [lo_real, hi_real, mhiN_eq]
  have : (0 : ℝ) < B300 := by exact_mod_cast B300_pos
  push_cast
  gcongr
  linarith

theorem exists_root : ∃ r : ℝ, (lo : ℝ) ≤ r ∧ r ≤ hi ∧ evalL P156L r = 0 := by
  obtain ⟨r, ⟨h1, h2⟩, h3⟩ := intermediate_value_Icc lo_le_hi
    (continuous_evalL P156L).continuousOn
    (show (0 : ℝ) ∈ Set.Icc (evalL P156L lo) (evalL P156L hi) from ⟨evalP_lo.le, evalP_hi.le⟩)
  exact ⟨r, h1, h2, h3⟩

theorem strictMonoOn_P : StrictMonoOn (evalL P156L) (Set.Icc (lo : ℝ) hi) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_evalL _).continuousOn
  intro x hx
  have hx' := interior_subset hx
  rw [(hasDerivAt_evalL x P156L).deriv]
  rw [lo_real, hi_real] at hx'
  exact evalL_pos_of_bounds _ _ _ _ B300_pos mloN_nonneg x hx'.1 hx'.2 dP_pos

/-- The minimal polynomial of `m*` as an integer polynomial. -/
noncomputable def P156 : Polynomial ℤ := toPoly P156L

theorem aeval_P156 (x : ℝ) : Polynomial.aeval x P156 = evalL P156L x := aeval_toPoly x P156L

theorem map_P156_ne : P156.map (algebraMap ℤ ℝ) ≠ 0 := by
  intro h0
  have h := congrArg (Polynomial.eval (lo : ℝ)) h0
  rw [Polynomial.eval_map, ← Polynomial.aeval_def, aeval_P156, Polynomial.eval_zero] at h
  exact evalP_lo.ne h

/-- The real roots of `P156` in `[lo, hi]`. -/
noncomputable def rootsIn : Finset ℝ :=
  (P156.aroots ℝ).toFinset.filter (fun r => (lo : ℝ) ≤ r ∧ r ≤ (hi : ℝ))

theorem mem_rootsIn (r : ℝ) :
    r ∈ rootsIn ↔ ((lo : ℝ) ≤ r ∧ r ≤ hi) ∧ evalL P156L r = 0 := by
  rw [rootsIn, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_aroots', aeval_P156]
  exact ⟨fun ⟨⟨_, h⟩, h'⟩ => ⟨h', h⟩, fun ⟨h', h⟩ => ⟨⟨map_P156_ne, h⟩, h'⟩⟩

theorem rootsIn_nonempty : rootsIn.Nonempty := by
  obtain ⟨r, h1, h2, h3⟩ := exists_root
  exact ⟨r, (mem_rootsIn r).2 ⟨⟨h1, h2⟩, h3⟩⟩

/-- `m*`: the (unique) root of `P156` in `[lo, hi]`, `m* = 0.27181225535930709446...`. -/
noncomputable def mstar : ℝ := rootsIn.min' rootsIn_nonempty

/-- The side length `S* = 2 + 2 / m* = 9.35801995887275659282...`. -/
noncomputable def answer : ℝ := 2 + 2 / mstar

theorem mstar_spec : (lo : ℝ) ≤ mstar ∧ mstar ≤ hi ∧ evalL P156L mstar = 0 := by
  have h := (mem_rootsIn mstar).1 (Finset.min'_mem rootsIn rootsIn_nonempty)
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem lo_le_mstar : (lo : ℝ) ≤ mstar := mstar_spec.1
theorem mstar_le_hi : mstar ≤ (hi : ℝ) := mstar_spec.2.1
theorem evalL_mstar : evalL P156L mstar = 0 := mstar_spec.2.2

theorem aeval_mstar : Polynomial.aeval mstar P156 = 0 := by
  rw [aeval_P156]; exact evalL_mstar

/-- `mstar` is the only root of `P156` in `[lo, hi]`. -/
theorem mstar_unique (r : ℝ) (h1 : (lo : ℝ) ≤ r) (h2 : r ≤ hi)
    (h3 : Polynomial.aeval r P156 = 0) : r = mstar := by
  rw [aeval_P156] at h3
  exact strictMonoOn_P.injOn ⟨h1, h2⟩ ⟨lo_le_mstar, mstar_le_hi⟩ (h3.trans evalL_mstar.symm)

theorem rootsIn_eq : rootsIn = {mstar} := by
  ext r
  rw [Finset.mem_singleton, mem_rootsIn]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact mstar_unique r h1 h2 (by rw [aeval_P156]; exact h3)
  · rintro rfl
    exact ⟨⟨lo_le_mstar, mstar_le_hi⟩, evalL_mstar⟩

theorem lo_gt : (2000 / 7359 : ℝ) < lo := by
  rw [lo_real]
  have hB : (0 : ℝ) < B300 := by exact_mod_cast B300_pos
  have h : (2000 : ℤ) * (B300 : ℤ) < 7359 * mloN := by decide +kernel
  have h' : (2000 : ℝ) * (B300 : ℝ) < 7359 * (mloN : ℝ) := by exact_mod_cast h
  rw [lt_div_iff₀ hB]
  linarith

theorem hi_lt : (hi : ℝ) < 2000 / 7358 := by
  rw [hi_real]
  have hB : (0 : ℝ) < B300 := by exact_mod_cast B300_pos
  have h : 7358 * mhiN < (2000 : ℤ) * (B300 : ℤ) := by decide +kernel
  have h' : 7358 * (mhiN : ℝ) < (2000 : ℝ) * (B300 : ℝ) := by exact_mod_cast h
  rw [div_lt_iff₀ hB]
  linarith

theorem mstar_pos : 0 < mstar := by linarith [lo_gt, lo_le_mstar]

theorem answer_bounds : (9358 / 1000 : ℝ) < answer ∧ answer < 9359 / 1000 := by
  have h1 := lo_gt
  have h2 := hi_lt
  have hl := lo_le_mstar
  have hh := mstar_le_hi
  have hm := mstar_pos
  unfold answer
  constructor
  · have : (7358 / 1000 : ℝ) < 2 / mstar := by rw [lt_div_iff₀ hm]; linarith
    linarith
  · have : 2 / mstar < (7359 / 1000 : ℝ) := by rw [div_lt_iff₀ hm]; linarith
    linarith

theorem answer_eq : answer = 2 + 2 / mstar := rfl

/-! ## Enclosures at `mstar` (for the assembler) -/

/-- Integer lower enclosure numerator of `B300 ^ len p * evalL p mstar`. -/
def encLo (p : List ℤ) : ℤ := hev mloN B300 (posL p) - hev mhiN B300 (negL p)

/-- Integer upper enclosure numerator of `B300 ^ len p * evalL p mstar`. -/
def encHi (p : List ℤ) : ℤ := hev mhiN B300 (posL p) - hev mloN B300 (negL p)

theorem mstar_enclosure (p : List ℤ) :
    (encLo p : ℝ) ≤ (B300 : ℝ) ^ p.length * evalL p mstar ∧
    (B300 : ℝ) ^ p.length * evalL p mstar ≤ (encHi p : ℝ) := by
  have h1 := lo_le_mstar
  have h2 := mstar_le_hi
  rw [lo_real] at h1
  rw [hi_real] at h2
  exact evalL_bounds p mloN mhiN B300 B300_pos mloN_nonneg mstar h1 h2

theorem evalL_mstar_pos (p : List ℤ)
    (h : 0 < hev mloN B300 (posL p) - hev mhiN B300 (negL p)) : 0 < evalL p mstar := by
  have h1 := lo_le_mstar
  have h2 := mstar_le_hi
  rw [lo_real] at h1
  rw [hi_real] at h2
  exact evalL_pos_of_bounds p mloN mhiN B300 B300_pos mloN_nonneg mstar h1 h2 h

theorem evalL_mstar_neg (p : List ℤ)
    (h : hev mhiN B300 (posL p) - hev mloN B300 (negL p) < 0) : evalL p mstar < 0 := by
  have h1 := lo_le_mstar
  have h2 := mstar_le_hi
  rw [lo_real] at h1
  rw [hi_real] at h2
  exact evalL_neg_of_bounds p mloN mhiN B300 B300_pos mloN_nonneg mstar h1 h2 h

end Sq21
