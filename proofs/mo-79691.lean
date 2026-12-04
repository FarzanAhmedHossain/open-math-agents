import OMAStatements.S_mo_79691
import Mathlib

/-!
Proof for mo-79691, following the route of Julien Berestycki's answer: the hitting time of `k`
is a continuity point of the stopping map, because right after hitting `k` a Brownian path
crosses to the other side of `k`.

1. (Weak Markov property, `IsPreBrownianReal.indepFun_shift`.) For rationals `0 < p < q`,
   `B_p` is independent of `M = sup_{r ∈ ℚ ∩ (0, q - p)} (B_{p+r} - B_p)`, and `B_p` has an
   atomless Gaussian law, so `P(B_p + M = k) = 0`. The same holds for `-B` and `-k`.
2. (Deterministic.) A continuous path `f` with `f 0 ≠ k` and the property of step 1 at all
   rationals satisfies one of countably many explicit criteria (`CritBase`), each giving a
   `δ = 1/(j+1)` such that every continuous `g` within `δ` of `f` on `[0, T+2]` has stopped path
   within `ε` of the stopped path of `f` on `[0, T]`.
3. The criteria only involve the path at rational times, so the corresponding events are null
   measurable; continuity from above and the ucp hypothesis finish the proof.
-/

namespace OMA.P_mo_79691

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open OMA.S_mo_79691

/-! ### Rational times -/

/-- A rational number as a time in `ℝ≥0`. -/
noncomputable def qt (r : ℚ) : ℝ≥0 := Real.toNNReal (r : ℝ)

lemma qt_coe {r : ℚ} (hr : 0 ≤ r) : ((qt r : ℝ≥0) : ℝ) = r :=
  Real.coe_toNNReal _ (by exact_mod_cast hr)

lemma qt_add {p r : ℚ} (hp : 0 ≤ p) (hr : 0 ≤ r) : qt (p + r) = qt p + qt r := by
  unfold qt
  rw [Rat.cast_add]
  exact Real.toNNReal_add (by exact_mod_cast hp) (by exact_mod_cast hr)

lemma qt_zero : qt 0 = 0 := by
  unfold qt
  simp

lemma z0 (x : ℝ≥0) : 0 ≤ x := by positivity

/-- A closed condition on a continuous path checked at the rational times of an open interval
holds on the closed interval. -/
lemma extend {f : ℝ≥0 → ℝ} (hf : Continuous f) {C : Set ℝ} (hC : IsClosed C) {x y : ℝ≥0}
    (hxy : x < y) (h : ∀ r : ℚ, x < qt r → qt r < y → f (qt r) ∈ C) :
    ∀ t : ℝ≥0, x ≤ t → t ≤ y → f t ∈ C := by
  intro t hxt hty
  have hG : Continuous (fun z : ℝ => f (Real.toNNReal z)) := hf.comp continuous_real_toNNReal
  have hxy' : (x : ℝ) < y := NNReal.coe_lt_coe.2 hxy
  have hmem : (t : ℝ) ∈ closure (Ioo (x : ℝ) y ∩ range ((↑) : ℚ → ℝ)) := by
    have h1 : (t : ℝ) ∈ closure (Ioo (x : ℝ) y) := by
      rw [closure_Ioo hxy'.ne]
      exact ⟨NNReal.coe_le_coe.2 hxt, NNReal.coe_le_coe.2 hty⟩
    exact closure_minimal ((Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter isOpen_Ioo)
      isClosed_closure h1
  have hmaps : MapsTo (fun z : ℝ => f (Real.toNNReal z)) (Ioo (x : ℝ) y ∩ range ((↑) : ℚ → ℝ))
      C := by
    rintro z ⟨⟨hz1, hz2⟩, r, rfl⟩
    exact h r (Real.lt_toNNReal_iff_coe_lt.2 hz1)
      ((Real.toNNReal_lt_iff_lt_coe (le_trans (NNReal.coe_nonneg x) hz1.le)).2 hz2)
  have := map_mem_closure hG hmem hmaps
  rw [hC.closure_eq] at this
  simpa [Real.toNNReal_coe] using this

/-! ### Stopped paths of continuous functions -/

lemma stop_hit {k : ℝ} {g : ℝ≥0 → ℝ} (hg : Continuous g) {t : ℝ≥0} (h : ∃ u ≤ t, g u = k) :
    stoppedPath k g t = k := by
  unfold stoppedPath
  rw [if_pos h]
  obtain ⟨u, -, hu⟩ := h
  have hc : IsClosed {u : ℝ≥0 | g u = k} := isClosed_eq hg continuous_const
  exact hc.csInf_mem ⟨u, hu⟩ (OrderBot.bddBelow _)

lemma stop_nohit {k : ℝ} {g : ℝ≥0 → ℝ} {t : ℝ≥0} (h : ¬ ∃ u ≤ t, g u = k) :
    stoppedPath k g t = g t := by
  unfold stoppedPath
  rw [if_neg h]

lemma stop_near {k : ℝ} {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    |stoppedPath k g t - k| ≤ |g t - k| := by
  by_cases h : ∃ u ≤ t, g u = k
  · rw [stop_hit hg h, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [stop_nohit h]

lemma stopped_zero {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (h : X 0 ω = 0) (t : ℝ≥0) :
    stopped 0 X t ω = 0 := by
  have h1 : ∃ u ≤ t, X u ω = 0 := ⟨0, z0 t, h⟩
  have h2 : sInf {u | X u ω = 0} = 0 :=
    le_antisymm (csInf_le (OrderBot.bddBelow {u : ℝ≥0 | X u ω = 0})
      (show (0 : ℝ≥0) ∈ {u : ℝ≥0 | X u ω = 0} from h)) (z0 _)
  show stoppedPath 0 (fun u => X u ω) t = 0
  unfold stoppedPath
  rw [if_pos h1]
  show X (sInf {u | X u ω = 0}) ω = 0
  rw [h2, h]

lemma hit_of_sign {k : ℝ} {g : ℝ≥0 → ℝ} (hg : Continuous g) {v : ℝ≥0}
    (h : (g 0 - k) * (g v - k) < 0) : ∃ u ≤ v, g u = k := by
  have hk : k ∈ uIcc (g 0) (g v) := by
    rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Set.mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
    · exact Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
  obtain ⟨u, hu, hgu⟩ := intermediate_value_uIcc (a := (0 : ℝ≥0)) (b := v) (f := g)
    hg.continuousOn hk
  rcases Set.mem_uIcc.1 hu with h' | h'
  · exact ⟨u, h'.2, hgu⟩
  · exact ⟨u, h'.2.trans (z0 v), hgu⟩

lemma sign_keep {a b a' b' k δ : ℝ} (ha : 2 * δ ≤ |a - k|) (hb : 2 * δ ≤ |b - k|)
    (haa : |a' - a| < δ) (hbb : |b' - b| < δ) (h : (a - k) * (b - k) < 0) :
    (a' - k) * (b' - k) < 0 := by
  rw [abs_lt] at haa hbb
  rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_pos h1] at ha
    rw [abs_of_neg h2] at hb
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · rw [abs_of_neg h1] at ha
    rw [abs_of_pos h2] at hb
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

lemma min_away {k : ℝ} {f : ℝ≥0 → ℝ} (hf : Continuous f) (b : ℝ≥0) (h : ∀ u ≤ b, f u ≠ k) :
    ∃ c > 0, ∀ u ≤ b, c ≤ |f u - k| := by
  have hcpt : IsCompact (Icc (0 : ℝ≥0) b) := isCompact_Icc
  obtain ⟨x, hx, hmin⟩ := hcpt.exists_isMinOn ⟨0, le_rfl, z0 b⟩
    ((continuous_abs.comp (hf.sub continuous_const)).continuousOn)
  refine ⟨|f x - k|, abs_pos.2 (sub_ne_zero.2 (h x hx.2)), fun u hu => ?_⟩
  exact (isMinOn_iff.1 hmin) u ⟨z0 u, hu⟩

/-! ### The two deterministic stability lemmas -/

/-- If `f` stays `2δ` away from `k` on `[0, T+1]`, then stopping changes nothing on `[0, T]`
for `f` and for every `g` within `δ` of `f`. -/
lemma works1 {k ε δ : ℝ} {T : ℝ≥0} {f g : ℝ≥0 → ℝ} (hδε : δ < ε)
    (hf : ∀ t ≤ T + 1, 2 * δ ≤ |f t - k|) (hg : ∀ t ≤ T + 2, |g t - f t| < δ) :
    ∀ t ≤ T, |stoppedPath k g t - stoppedPath k f t| < ε := by
  intro t ht
  have hδ0 : 0 < δ := lt_of_le_of_lt (abs_nonneg _) (hg 0 (z0 _))
  have hT1 : T ≤ T + 1 := NNReal.coe_le_coe.1 (by push_cast; linarith)
  have hT12 : T + 1 ≤ T + 2 := NNReal.coe_le_coe.1 (by push_cast; linarith)
  have nf : ¬ ∃ u ≤ t, f u = k := by
    rintro ⟨u, hu, hfu⟩
    have := hf u (hu.trans (ht.trans hT1))
    rw [hfu, sub_self, abs_zero] at this
    linarith
  have ng : ¬ ∃ u ≤ t, g u = k := by
    rintro ⟨u, hu, hgu⟩
    have h1 := hf u (hu.trans (ht.trans hT1))
    have h2 := hg u (hu.trans (ht.trans (hT1.trans hT12)))
    rw [hgu, abs_sub_comm] at h2
    linarith
  rw [stop_nohit ng, stop_nohit nf]
  have := hg t (ht.trans (hT1.trans hT12))
  linarith

/-- The crossing case: `f` stays `2δ` away from `k` on `[0, a]`, is on the other side of `k`
at time `v` (by at least `2δ`), and stays within `ε/4` of `k` on `[a, v]`. -/
lemma works2 {k ε δ : ℝ} {T a v : ℝ≥0} {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hδ : δ ≤ ε / 4) (hav : a < v) (hvT : v ≤ T + 2)
    (hA : ∀ t, 0 ≤ t → t ≤ a → 2 * δ ≤ |f t - k|) (hV : 2 * δ ≤ |f v - k|)
    (hsign : (f 0 - k) * (f v - k) < 0) (hU : ∀ t, a ≤ t → t ≤ v → |f t - k| ≤ ε / 4)
    (hgf : ∀ t ≤ T + 2, |g t - f t| < δ) :
    ∀ t ≤ T, |stoppedPath k g t - stoppedPath k f t| < ε := by
  intro t ht
  have hδ0 : 0 < δ := lt_of_le_of_lt (abs_nonneg _) (hgf 0 (z0 _))
  have hT : T ≤ T + 2 := NNReal.coe_le_coe.1 (by push_cast; linarith)
  have hav' : a ≤ T + 2 := hav.le.trans hvT
  have nf : ∀ u ≤ a, f u ≠ k := by
    intro u hu hfu
    have := hA u (z0 u) hu
    rw [hfu, sub_self, abs_zero] at this
    linarith
  have ng : ∀ u ≤ a, g u ≠ k := by
    intro u hu hgu
    have h1 := hA u (z0 u) hu
    have h2 := hgf u (hu.trans hav')
    rw [hgu, abs_sub_comm] at h2
    linarith
  have hf_hit : ∃ u ≤ v, f u = k := hit_of_sign hf hsign
  have hg_hit : ∃ u ≤ v, g u = k := by
    apply hit_of_sign hg
    exact sign_keep (hA 0 le_rfl (z0 a)) hV (hgf 0 (z0 _)) (hgf v hvT) hsign
  rcases le_or_gt t a with hta | hta
  · have ng' : ¬ ∃ u ≤ t, g u = k := fun ⟨u, hu, h⟩ => ng u (hu.trans hta) h
    have nf' : ¬ ∃ u ≤ t, f u = k := fun ⟨u, hu, h⟩ => nf u (hu.trans hta) h
    rw [stop_nohit ng', stop_nohit nf']
    have := hgf t (ht.trans hT)
    linarith
  rcases le_or_gt v t with hvt | hvt
  · obtain ⟨u, hu, hfu⟩ := hf_hit
    obtain ⟨u', hu', hgu'⟩ := hg_hit
    rw [stop_hit hg ⟨u', hu'.trans hvt, hgu'⟩, stop_hit hf ⟨u, hu.trans hvt, hfu⟩, sub_self,
      abs_zero]
    linarith
  · have h1 := stop_near (k := k) hf t
    have h2 := stop_near (k := k) hg t
    have h3 := hU t hta.le hvt.le
    have h4 := hgf t (ht.trans hT)
    have h5 : |g t - k| < ε / 2 := by
      have e1 := abs_lt.1 h4
      have e2 := abs_le.1 h3
      rw [abs_lt]
      constructor <;> linarith
    have a1 := abs_le.1 (h1.trans h3)
    have a2 := abs_lt.1 (lt_of_le_of_lt h2 h5)
    rw [abs_lt]
    constructor <;> linarith

/-! ### Criteria at rational times -/

/-- `δ_j = 1/(j+1)`. -/
noncomputable def dl (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

lemma dl_pos (j : ℕ) : 0 < dl j := by
  unfold dl
  positivity

lemma dl_anti {j m : ℕ} (h : j ≤ m) : dl m ≤ dl j := by
  unfold dl
  apply one_div_le_one_div_of_le (by positivity)
  have : (j : ℝ) ≤ m := by exact_mod_cast h
  linarith

/-- The criterion with parameter `j`, on the values `h r = f (qt r)` of a path at rational
times: either the path stays `2 δ_j` away from `k` on `[0, T+1]`, or there are rational times
`a < v` as in `works2`. -/
def CritBase (T : ℝ≥0) (ε k : ℝ) (j : ℕ) (h : ℚ → ℝ) : Prop :=
  (dl j < ε ∧ ∀ r : ℚ, 0 < qt r → qt r < T + 1 → 2 * dl j ≤ |h r - k|) ∨
  ∃ a v : ℚ, dl j ≤ ε / 4 ∧ 0 < qt a ∧ qt a < qt v ∧ qt v ≤ T + 2 ∧
    (∀ r : ℚ, 0 < qt r → qt r < qt a → 2 * dl j ≤ |h r - k|) ∧ 2 * dl j ≤ |h v - k| ∧
    (h 0 - k) * (h v - k) < 0 ∧ (∀ r : ℚ, qt a < qt r → qt r < qt v → |h r - k| ≤ ε / 4)

lemma measurable_critBase (T : ℝ≥0) (ε k : ℝ) (j : ℕ) :
    Measurable (fun h : ℚ → ℝ => CritBase T ε k j h) := by
  have hab : ∀ r : ℚ, Measurable (fun h : ℚ → ℝ => |h r - k|) := fun r =>
    (continuous_abs.comp ((continuous_apply r).sub continuous_const)).measurable
  have hlb : ∀ (P Q : ℚ → Prop) (c : ℝ),
      Measurable (fun h : ℚ → ℝ => ∀ r : ℚ, P r → Q r → c ≤ |h r - k|) :=
    fun P Q c => Measurable.forall fun r =>
      measurable_const.imp (measurable_const.imp (measurable_const.le' (hab r)))
  have hub : ∀ (P Q : ℚ → Prop) (c : ℝ),
      Measurable (fun h : ℚ → ℝ => ∀ r : ℚ, P r → Q r → |h r - k| ≤ c) :=
    fun P Q c => Measurable.forall fun r =>
      measurable_const.imp (measurable_const.imp ((hab r).le' measurable_const))
  have hsg : ∀ v : ℚ, Measurable (fun h : ℚ → ℝ => (h 0 - k) * (h v - k) < 0) := fun v =>
    measurableSet_setOfPred.1 (measurableSet_lt
      ((((continuous_apply (0 : ℚ)).sub continuous_const).mul
        ((continuous_apply v).sub continuous_const)).measurable) measurable_const)
  unfold CritBase
  exact (measurable_const.and (hlb _ _ _)).or (Measurable.exists fun a => Measurable.exists
    fun v => measurable_const.and (measurable_const.and (measurable_const.and
      (measurable_const.and ((hlb _ _ _).and ((measurable_const.le' (hab v)).and
        ((hsg v).and (hub _ _ _))))))))

lemma measurable_crit (T : ℝ≥0) (ε k : ℝ) (m : ℕ) :
    Measurable (fun h : ℚ → ℝ => ∃ j : ℕ, j ≤ m ∧ CritBase T ε k j h) :=
  Measurable.exists fun j => measurable_const.and (measurable_critBase T ε k j)

lemma crit_works {T : ℝ≥0} {ε k : ℝ} {j : ℕ} {f g : ℝ≥0 → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hc : CritBase T ε k j (fun r => f (qt r)))
    (hgf : ∀ t ≤ T + 2, |g t - f t| < dl j) :
    ∀ t ≤ T, |stoppedPath k g t - stoppedPath k f t| < ε := by
  rcases hc with ⟨hδε, hlb⟩ | ⟨a, v, hδ, ha0, hav, hvT, hA, hV, hsign, hU⟩
  · have hT : (0 : ℝ≥0) < T + 1 := by positivity
    have hlb' := extend hf (C := {y : ℝ | 2 * dl j ≤ |y - k|})
      (isClosed_le continuous_const (by fun_prop)) hT hlb
    exact works1 hδε (fun t ht => hlb' t (z0 t) ht) hgf
  · have hA' := extend hf (C := {y : ℝ | 2 * dl j ≤ |y - k|})
      (isClosed_le continuous_const (by fun_prop)) ha0 hA
    have hU' := extend hf (C := {y : ℝ | |y - k| ≤ ε / 4})
      (isClosed_le (by fun_prop) continuous_const) hav hU
    have hsign' : (f 0 - k) * (f (qt v) - k) < 0 := by
      have := hsign
      simp only [qt_zero] at this
      exact this
    exact works2 hf hg hδ hav hvT hA' hV hsign' hU' hgf

/-! ### Paths that do not touch `k` from one side -/

/-- `sup_{r ∈ ℚ, 0 < r < q - p} (f (p + r) - f p)`. -/
noncomputable def Vf (f : ℝ≥0 → ℝ) (p q : ℚ) : ℝ :=
  ⨆ r : {r : ℚ // 0 < r ∧ r < q - p}, (f (qt (p + r)) - f (qt p))

/-- The maximum of `f` over the rational times of `[p, q)` (with `0 < p < q`) is never `k`. -/
def NoTouch (k : ℝ) (f : ℝ≥0 → ℝ) : Prop :=
  ∀ p q : ℚ, 0 < p → p < q → f (qt p) + Vf f p q ≠ k

lemma touch {k : ℝ} {g : ℝ≥0 → ℝ} (hg : Continuous g) {τ : ℝ≥0} (hτ : g τ = k) {p q : ℚ}
    (hp : 0 < p) (hpτ : (p : ℝ) < τ) (hτq : (τ : ℝ) < q)
    (hle : ∀ r : ℚ, 0 < r → r < q - p → g (qt (p + r)) ≤ k) :
    g (qt p) + Vf g p q = k := by
  have hpq : p < q := by exact_mod_cast hpτ.trans hτq
  haveI : Nonempty {r : ℚ // 0 < r ∧ r < q - p} :=
    ⟨⟨(q - p) / 2, by linarith, by linarith⟩⟩
  have hub : ∀ r : {r : ℚ // 0 < r ∧ r < q - p}, g (qt (p + r)) - g (qt p) ≤ k - g (qt p) :=
    fun r => by linarith [hle r r.2.1 r.2.2]
  have hbdd : BddAbove (Set.range fun r : {r : ℚ // 0 < r ∧ r < q - p} =>
      g (qt (p + r)) - g (qt p)) :=
    ⟨k - g (qt p), by rintro _ ⟨r, rfl⟩; exact hub r⟩
  have h1 : Vf g p q ≤ k - g (qt p) := ciSup_le hub
  have h2 : k - g (qt p) ≤ Vf g p q := by
    by_contra hlt
    push_neg at hlt
    have hc : Vf g p q + g (qt p) < g τ := by rw [hτ]; linarith
    have hev : ∀ᶠ s in 𝓝 τ, Vf g p q + g (qt p) < g s :=
      (hg.tendsto τ).eventually (lt_mem_nhds hc)
    obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨r', hr1, hr2⟩ := exists_rat_btwn (show max (p : ℝ) ((τ : ℝ) - ρ) <
        min (q : ℝ) ((τ : ℝ) + ρ) by
      apply max_lt <;> apply lt_min <;> linarith)
    have hpr : (p : ℝ) < r' := lt_of_le_of_lt (le_max_left _ _) hr1
    have hr'q : (r' : ℝ) < q := lt_of_lt_of_le hr2 (min_le_left _ _)
    have hd1 : (τ : ℝ) - ρ < r' := lt_of_le_of_lt (le_max_right _ _) hr1
    have hd2 : (r' : ℝ) < τ + ρ := lt_of_lt_of_le hr2 (min_le_right _ _)
    have hpr' : p < r' := by exact_mod_cast hpr
    have hr'q' : r' < q := by exact_mod_cast hr'q
    have hr'0 : (0 : ℚ) ≤ r' := by linarith
    have hdist : dist (qt r') τ < ρ := by
      rw [NNReal.dist_eq, qt_coe hr'0, abs_sub_lt_iff]
      constructor <;> linarith
    have hgt := hρs hdist
    have hmem : 0 < r' - p ∧ r' - p < q - p := ⟨by linarith, by linarith⟩
    have hle' : g (qt r') - g (qt p) ≤ Vf g p q := by
      have := le_ciSup hbdd ⟨r' - p, hmem⟩
      have heq : p + (r' - p) = r' := by ring
      simp only [heq] at this
      exact this
    linarith
  linarith

/-- Right after its first hitting time of `k` from below, a path that touches no rational
maximum at level `k` goes strictly above `k`. -/
lemma find_v {k : ℝ} {g : ℝ≥0 → ℝ} (hg : Continuous g) (h0 : g 0 < k) {τ : ℝ≥0}
    (hτ : g τ = k) (hbefore : ∀ s < τ, g s ≠ k) (hN : NoTouch k g) {a : ℚ} (ha : 0 < a)
    (haτ : (a : ℝ) < τ) {η : ℝ} (hη : 0 < η) :
    ∃ v : ℚ, (τ : ℝ) < v ∧ (v : ℝ) < τ + η ∧ k < g (qt v) := by
  by_contra hcon
  push_neg at hcon
  have below : ∀ s < τ, g s < k := by
    intro s hs
    by_contra hge
    push_neg at hge
    obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc (z0 s) hg.continuousOn ⟨h0.le, hge⟩
    exact hbefore u (lt_of_le_of_lt hu.2 hs) hgu
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (τ : ℝ) < τ + η by linarith)
  have hpq : a < q := by exact_mod_cast haτ.trans hq1
  apply hN a q ha hpq
  apply touch hg hτ ha haτ hq1
  intro r hr hrq
  have hs0 : (0 : ℚ) ≤ a + r := by linarith
  rcases lt_trichotomy (((a + r : ℚ)) : ℝ) τ with hlt | heq | hgt
  · exact (below _ ((Real.toNNReal_lt_iff_lt_coe (by exact_mod_cast hs0)).2 hlt)).le
  · have : qt (a + r) = τ := by
      unfold qt
      rw [heq, Real.toNNReal_coe]
    rw [this, hτ]
  · apply hcon (a + r) hgt
    have : ((a + r : ℚ) : ℝ) < q := by exact_mod_cast (show a + r < q by linarith)
    linarith

/-- Every good path satisfies some criterion. -/
lemma exists_crit {k : ℝ} {f : ℝ≥0 → ℝ} (hf : Continuous f) (h0 : f 0 ≠ k)
    (hN1 : NoTouch k f) (hN2 : NoTouch (-k) (fun t => -f t)) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, CritBase T ε k j (fun r => f (qt r)) := by
  by_cases hhit : ∃ u ≤ T + 1, f u = k
  · obtain ⟨u0, hu0T, hu0⟩ := hhit
    have hHc : IsClosed {u : ℝ≥0 | f u = k} := isClosed_eq hf continuous_const
    obtain ⟨τ, hτ, hτT, hbefore⟩ : ∃ τ : ℝ≥0, f τ = k ∧ τ ≤ T + 1 ∧ ∀ s < τ, f s ≠ k :=
      ⟨sInf {u : ℝ≥0 | f u = k}, hHc.csInf_mem ⟨u0, hu0⟩ (OrderBot.bddBelow {u : ℝ≥0 | f u = k}),
        (csInf_le (OrderBot.bddBelow {u : ℝ≥0 | f u = k})
          (show u0 ∈ {u : ℝ≥0 | f u = k} from hu0)).trans hu0T,
        fun s hs => notMem_of_lt_csInf (s := {u : ℝ≥0 | f u = k}) hs (OrderBot.bddBelow _)⟩
    have hτpos : 0 < τ := by
      refine lt_of_le_of_ne (z0 τ) ?_
      intro h
      rw [← h] at hτ
      exact h0 hτ
    obtain ⟨η, hη, hηf⟩ := Metric.continuousAt_iff.1 (hf.continuousAt (x := τ)) (ε / 4) (by linarith)
    obtain ⟨η', hη'pos, hη'η, hη'1⟩ : ∃ η' : ℝ, 0 < η' ∧ η' ≤ η ∧ η' ≤ 1 :=
      ⟨min η 1, lt_min hη one_pos, min_le_left _ _, min_le_right _ _⟩
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show max 0 ((τ : ℝ) - η') < τ from
      max_lt (NNReal.coe_pos.2 hτpos) (by linarith))
    have ha0 : (0 : ℝ) < a := lt_of_le_of_lt (le_max_left _ _) ha1
    have haτ' : (τ : ℝ) - η' < a := lt_of_le_of_lt (le_max_right _ _) ha1
    have ha0q : (0 : ℚ) < a := by exact_mod_cast ha0
    have hv : ∃ v : ℚ, (τ : ℝ) < v ∧ (v : ℝ) < τ + η' ∧ (f 0 - k) * (f (qt v) - k) < 0 := by
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · obtain ⟨v, hv1, hv2, hv3⟩ := find_v hf hlt hτ hbefore hN1 ha0q ha2 hη'pos
        exact ⟨v, hv1, hv2, mul_neg_of_neg_of_pos (by linarith) (by linarith)⟩
      · have hc' : Continuous (fun t => -f t) := hf.neg
        obtain ⟨v, hv1, hv2, hv3⟩ := find_v (k := -k) hc' (by show -f 0 < -k; linarith)
          (by show -f τ = -k; rw [hτ]) (fun s hs h => hbefore s hs (neg_inj.1 h)) hN2 ha0q ha2
          hη'pos
        have hv3' : f (qt v) < k := by
          have := hv3
          simp only [neg_lt_neg_iff] at this
          exact this
        exact ⟨v, hv1, hv2, mul_neg_of_pos_of_neg (by linarith) (by linarith)⟩
    obtain ⟨v, hv1, hv2, hv3⟩ := hv
    have hv0 : (0 : ℚ) ≤ v := by
      have : (0 : ℝ) < v := lt_of_le_of_lt (NNReal.coe_nonneg τ) hv1
      exact_mod_cast this.le
    have hqv : ((qt v : ℝ≥0) : ℝ) = v := qt_coe hv0
    have hqa : ((qt a : ℝ≥0) : ℝ) = a := qt_coe ha0q.le
    have hA0 : ∀ u ≤ qt a, f u ≠ k := by
      intro u hu
      apply hbefore
      apply lt_of_le_of_lt hu
      rw [← NNReal.coe_lt_coe, hqa]
      exact ha2
    obtain ⟨c, hc, hcf⟩ := min_away hf (qt a) hA0
    have hfv : 0 < |f (qt v) - k| := by
      apply abs_pos.2
      intro h
      rw [h, mul_zero] at hv3
      exact lt_irrefl _ hv3
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt
      (lt_min (lt_min (by linarith : 0 < ε / 4) (half_pos hc)) (half_pos hfv))
    have hj1 : dl j < ε / 4 := lt_of_lt_of_le hj ((min_le_left _ _).trans (min_le_left _ _))
    have hj2 : dl j < c / 2 := lt_of_lt_of_le hj ((min_le_left _ _).trans (min_le_right _ _))
    have hj3 : dl j < |f (qt v) - k| / 2 := lt_of_lt_of_le hj (min_le_right _ _)
    have hτT' : (τ : ℝ) ≤ T + 1 := by exact_mod_cast hτT
    refine ⟨j, Or.inr ⟨a, v, hj1.le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact Real.toNNReal_pos.2 ha0
    · rw [← NNReal.coe_lt_coe, hqa, hqv]
      linarith
    · rw [← NNReal.coe_le_coe, hqv]
      push_cast
      linarith
    · intro r _ hr
      have := hcf (qt r) hr.le
      show 2 * dl j ≤ |f (qt r) - k|
      linarith
    · show 2 * dl j ≤ |f (qt v) - k|
      linarith
    · show (f (qt 0) - k) * (f (qt v) - k) < 0
      rw [qt_zero]
      exact hv3
    · intro r hr1 hr2
      show |f (qt r) - k| ≤ ε / 4
      rw [← NNReal.coe_lt_coe, hqa] at hr1
      rw [← NNReal.coe_lt_coe, hqv] at hr2
      have hd : dist (qt r) τ < η := by
        rw [NNReal.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith
      have := hηf hd
      rw [Real.dist_eq, hτ] at this
      exact this.le
  · push_neg at hhit
    obtain ⟨c, hc, hcf⟩ := min_away hf (T + 1) hhit
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (lt_min hε (half_pos hc))
    have h2 : dl j < c / 2 := lt_of_lt_of_le hj (min_le_right _ _)
    refine ⟨j, Or.inl ⟨lt_of_lt_of_le hj (min_le_left _ _), fun r _ hr => ?_⟩⟩
    have := hcf (qt r) hr.le
    show 2 * dl j ≤ |f (qt r) - k|
    linarith

/-! ### Probability -/

lemma add_null {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hU : HasLaw U (gaussianReal 0 v) P)
    (hV : AEMeasurable V P) (hind : IndepFun U V P) (k : ℝ) :
    P {ω | U ω + V ω = k} = 0 := by
  have hmeas : MeasurableSet {z : ℝ × ℝ | z.1 + z.2 = k} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have h1 : P {ω | U ω + V ω = k} =
      (P.map (fun ω => (U ω, V ω))) {z : ℝ × ℝ | z.1 + z.2 = k} := by
    rw [Measure.map_apply_of_aemeasurable (hU.aemeasurable.prodMk hV) hmeas]
    rfl
  rw [h1, (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV).1 hind, hU.map_eq,
    Measure.prod_apply_symm hmeas]
  have h2 : ∀ y : ℝ,
      gaussianReal 0 v ((fun x => (x, y)) ⁻¹' {z : ℝ × ℝ | z.1 + z.2 = k}) = 0 := by
    intro y
    have : (fun x => (x, y)) ⁻¹' {z : ℝ × ℝ | z.1 + z.2 = k} = {k - y} := by
      ext x
      simp [eq_sub_iff_add_eq]
    rw [this]
    exact gaussianReal_absolutelyContinuous 0 hv (measure_singleton _)
  simp only [h2, lintegral_zero]

/-- Step 1 (weak Markov property): `P(B_p + sup_{r} (B_{p+r} - B_p) = k) = 0`. -/
lemma touch_null {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (k : ℝ) {p q : ℚ} (hp : 0 < p) :
    P {ω | X (qt p) ω + Vf (fun t => X t ω) p q = k} = 0 := by
  have ht0 : qt p ≠ 0 := (Real.toNNReal_pos.2 (by exact_mod_cast hp)).ne'
  have hM : Measurable (fun x : ℝ≥0 → ℝ => ⨆ r : {r : ℚ // 0 < r ∧ r < q - p}, x (qt r)) :=
    Measurable.iSup (fun r => measurable_pi_apply _)
  have hE : Measurable (fun y : Set.Iic (qt p) → ℝ => y ⟨qt p, Set.mem_Iic.2 le_rfl⟩) :=
    measurable_pi_apply (⟨qt p, Set.mem_Iic.2 le_rfl⟩ : Set.Iic (qt p))
  have h2 := ((hX.indepFun_shift (qt p)).comp hM hE).symm
  have h3 : IndepFun (X (qt p))
      (fun ω => ⨆ r : {r : ℚ // 0 < r ∧ r < q - p}, (X (qt p + qt r) ω - X (qt p) ω)) P := h2
  have hpt : ∀ ω, Vf (fun t => X t ω) p q =
      ⨆ r : {r : ℚ // 0 < r ∧ r < q - p}, (X (qt p + qt r) ω - X (qt p) ω) := by
    intro ω
    unfold Vf
    refine iSup_congr fun r => ?_
    rw [qt_add hp.le r.2.1.le]
  have hVm : AEMeasurable
      (fun ω => ⨆ r : {r : ℚ // 0 < r ∧ r < q - p}, (X (qt p + qt r) ω - X (qt p) ω)) P :=
    AEMeasurable.iSup (fun r => (hX.aemeasurable _).sub (hX.aemeasurable _))
  simp only [hpt]
  exact add_null ht0 (hX.hasLaw_eval (qt p)) hVm h3 k

lemma ae_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (k : ℝ) :
    ∀ᵐ ω ∂P, NoTouch k (fun t => X t ω) := by
  unfold NoTouch
  refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ?_
  by_cases hp : 0 < p
  · have h := touch_null hX k (q := q) hp
    have h' : ∀ᵐ ω ∂P, X (qt p) ω + Vf (fun t => X t ω) p q ≠ k := by
      rw [ae_iff]
      simpa using h
    filter_upwards [h'] with ω hω using fun _ _ => hω
  · exact Eventually.of_forall fun ω h => absurd h hp

/-- The event that the path of `B` satisfies one of the criteria `0, ..., m`. -/
def Cset {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ε k : ℝ) (m : ℕ) : Set Ω :=
  {ω | ∃ j : ℕ, j ≤ m ∧ CritBase T ε k j (fun r => B (qt r) ω)}

end OMA.P_mo_79691

open MeasureTheory ProbabilityTheory Filter Topology Set OMA.P_mo_79691 OMA.S_mo_79691
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_79691.main := by
  intro Ω _ P _ B Bn k hB hBn hucp
  unfold UCPConv at hucp ⊢
  intro T ε hε
  by_cases hk : k = 0
  · subst hk
    have h0 : ∀ᵐ ω ∂P, B 0 ω = 0 ∧ ∀ n, Bn n 0 ω = 0 := by
      filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero,
        ae_all_iff.2 fun n => (hBn n).toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h1 h2
      exact ⟨h1, h2⟩
    have hnull : ∀ n, P {ω | ∃ t ≤ T, ε ≤ |stopped 0 (Bn n) t ω - stopped 0 B t ω|} = 0 := by
      intro n
      apply measure_mono_null _ (ae_iff.1 h0)
      intro ω hω hgood
      obtain ⟨t, -, ht⟩ := hω
      rw [stopped_zero hgood.1, stopped_zero (hgood.2 n), sub_self, abs_zero] at ht
      linarith
    have hfun : (fun n => P {ω | ∃ t ≤ T, ε ≤ |stopped 0 (Bn n) t ω - stopped 0 B t ω|}) =
        fun _ => 0 := funext hnull
    show Tendsto (fun n => P {ω | ∃ t ≤ T, ε ≤ |stopped 0 (Bn n) t ω - stopped 0 B t ω|})
      atTop (𝓝 0)
    rw [hfun]
    exact tendsto_const_nhds
  -- the good event for `B`
  have hgood : ∀ᵐ ω ∂P, Continuous (fun t => B t ω) ∧ B 0 ω = 0 ∧
      NoTouch k (fun t => B t ω) ∧ NoTouch (-k) (fun t => -B t ω) := by
    filter_upwards [hB.cont, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero,
      ae_good hB.toIsPreBrownianReal k, ae_good hB.toIsPreBrownianReal.neg (-k)]
      with ω h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hcont : ∀ᵐ ω ∂P, ∀ n, Continuous (fun t => Bn n t ω) :=
    ae_all_iff.2 fun n => (hBn n).cont
  have hZ0 : P {ω | ¬ (Continuous (fun t => B t ω) ∧ ∀ n, Continuous (fun t => Bn n t ω))} = 0 :=
    ae_iff.1 (hB.cont.and hcont)
  -- the criterion events
  have hΦ : AEMeasurable (fun ω (r : ℚ) => B (qt r) ω) P :=
    aemeasurable_pi_lambda _ (fun r => hB.toIsPreBrownianReal.aemeasurable (qt r))
  have hnm : ∀ m, NullMeasurableSet (Cset B T ε k m)ᶜ P := fun m =>
    (hΦ.nullMeasurableSet_preimage (measurable_crit T ε k m).setOf).compl
  have hanti : Antitone fun m => (Cset B T ε k m)ᶜ := by
    intro m m' hmm' ω hω hc
    apply hω
    obtain ⟨j, hj, hcj⟩ := hc
    exact ⟨j, hj.trans hmm', hcj⟩
  have hlim := tendsto_measure_iInter_atTop (μ := P) (s := fun m => (Cset B T ε k m)ᶜ) hnm hanti
    ⟨0, measure_ne_top P _⟩
  have hI : P (⋂ m, (Cset B T ε k m)ᶜ) = 0 := by
    apply measure_mono_null _ (ae_iff.1 hgood)
    intro ω hω hg
    have hf0 : (fun t => B t ω) 0 ≠ k := by
      show B 0 ω ≠ k
      rw [hg.2.1]
      exact fun h => hk h.symm
    obtain ⟨j, hj⟩ := exists_crit hg.1 hf0 hg.2.2.1 hg.2.2.2 T hε
    exact Set.mem_iInter.1 hω j ⟨j, le_rfl, hj⟩
  have hlim' : Tendsto (fun m => P (Cset B T ε k m)ᶜ) atTop (𝓝 0) := by
    have := hlim
    simp only [Function.comp_def] at this
    rw [hI] at this
    exact this
  -- the key inclusion
  have hincl : ∀ n m, {ω | ∃ t ≤ T, ε ≤ |stopped k (Bn n) t ω - stopped k B t ω|} ⊆
      {ω | ¬ (Continuous (fun t => B t ω) ∧ ∀ n, Continuous (fun t => Bn n t ω))} ∪
        (Cset B T ε k m)ᶜ ∪ {ω | ∃ t ≤ T + 2, dl m ≤ |Bn n t ω - B t ω|} := by
    intro n m ω hω
    by_cases hZ : Continuous (fun t => B t ω) ∧ ∀ n, Continuous (fun t => Bn n t ω)
    · by_cases hC : ω ∈ Cset B T ε k m
      · by_cases hF : ∃ t ≤ T + 2, dl m ≤ |Bn n t ω - B t ω|
        · exact Or.inr hF
        · exfalso
          obtain ⟨j, hjm, hcj⟩ := hC
          have hw := crit_works (f := fun t => B t ω) (g := fun t => Bn n t ω) hZ.1 (hZ.2 n) hcj
            (fun t ht => lt_of_lt_of_le (not_le.1 fun h => hF ⟨t, ht, h⟩) (dl_anti hjm))
          obtain ⟨t, ht, hte⟩ := hω
          exact absurd hte (not_le.2 (hw t ht))
      · exact Or.inl (Or.inr hC)
    · exact Or.inl (Or.inl hZ)
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  obtain ⟨m, hm⟩ := (ENNReal.tendsto_nhds_zero.1 hlim' (e / 2) (ENNReal.half_pos he.ne')).exists
  have hF := hucp (T + 2) (dl m) (dl_pos m)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hF (e / 2) (ENNReal.half_pos he.ne')] with n hn
  calc P {ω | ∃ t ≤ T, ε ≤ |stopped k (Bn n) t ω - stopped k B t ω|}
      ≤ P ({ω | ¬ (Continuous (fun t => B t ω) ∧ ∀ n, Continuous (fun t => Bn n t ω))} ∪
          (Cset B T ε k m)ᶜ ∪ {ω | ∃ t ≤ T + 2, dl m ≤ |Bn n t ω - B t ω|}) :=
        measure_mono (hincl n m)
    _ ≤ P ({ω | ¬ (Continuous (fun t => B t ω) ∧ ∀ n, Continuous (fun t => Bn n t ω))} ∪
          (Cset B T ε k m)ᶜ) + P {ω | ∃ t ≤ T + 2, dl m ≤ |Bn n t ω - B t ω|} :=
        measure_union_le _ _
    _ ≤ P {ω | ¬ (Continuous (fun t => B t ω) ∧ ∀ n, Continuous (fun t => Bn n t ω))} +
          P (Cset B T ε k m)ᶜ + P {ω | ∃ t ≤ T + 2, dl m ≤ |Bn n t ω - B t ω|} :=
        add_le_add (measure_union_le _ _) le_rfl
    _ ≤ 0 + e / 2 + e / 2 := add_le_add (add_le_add hZ0.le hm) hn
    _ = e := by rw [zero_add, ENNReal.add_halves]
