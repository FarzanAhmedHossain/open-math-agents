import H2Dev.Lift

/-! Li-Qiao, Section 5.1 (pp.27-33): Theorem 5.2, Propositions 5.3 and 5.4, and the comparison
`N`-series `(F_i)` of Section 5.2 (p.33), for every nilpotency class `c`.

Indexing is 0-based, as in the rest of the library: layer `i` is `lcs G i / lcs G (i+1)`, the
paper's `L_{i+1}`; the paper's degree `i` is our `i - 1`.

Setting (`S5Hyp p a g₀ g₁ ξ`). Two groups `G⁰`, `G¹` with Sims generating sets `g⁰`, `g¹`
(`SimsGenSet`) over the same `c`, `r`, relative orders `a`, the same power word array, class at
most `c` (`lcs G c = ⊥`), and the hypothesis of Theorem 5.2: the commutators
`⁅g⁰_{h₁}, g⁰_{h₂}⁆` and `⁅g¹_{h₁}, g¹_{h₂}⁆` of corresponding Sims generators have the same Sims
coordinates in every layer `n` with `h₁ + h₂ + 1 ≤ n < h₁ + h₂ + 1 + ξ` (excess `< ξ`).
Commutators are Mathlib's `⁅x, y⁆ = x y x⁻¹ y⁻¹`.

Matched pairs as a subgroup of `G⁰ × G¹`. For `k ≤ t`, `s5M g₀ g₁ k t` is the subgroup generated
by the pairs `(g⁰_h, g¹_h)` of the generators of the layers `k ≤ h < t` together with
`N_t = γ_{t+1}(G⁰) × γ_{t+1}(G¹)` (`s5N`). The paper's pairs matched below excess `ξ` in degree
`i` (60) are `s5F g₀ g₁ ξ i = s5M g₀ g₁ i (i + ξ)` (`mem_s5F_iff`, the coordinate form
`s5Matched`).

Main results (`p > 0`, finite groups):
* `s5_card_M_le` : `|s5M k t| ≤ p ^ (Σ_{k ≤ h < t} a h) |N_t|` for `t ≤ k + 1 + ξ` (the paper's
  `u ≤ k + ξ`), by adding the generator pairs in the order of the proof of Theorem 5.2, deepest
  layer first (`s5_card_step`: a subgroup normalised by `d` with `d ^ q` inside grows by a factor
  at most `q`);
* `s5_thm52_graph`, `s5_graph_iff` : Theorem 5.2(i) in graph form: `s5M k t` is the graph of an
  isomorphism `γ_{k+1}(G⁰)/γ_{t+1}(G⁰) ≅ γ_{k+1}(G¹)/γ_{t+1}(G¹)`;
  `s5_thm52_iso` : the coordinate-preserving isomorphism `φ_{k,u}` itself (62);
  `s5_thm52_coord` : coordinate preservation; `s5_mem_M_iff` : membership in `s5M k t` is
  agreement of Sims coordinates on the layers `k ≤ n < t`;
* `s5_thm52_conj` : Theorem 5.2(ii) (63): conjugation by corresponding Sims generators preserves
  the matched pairs;
* `s5_prop53_mul`, `s5_prop53_inv` and `s5Dlt`, `s5_dlt_mul`, `s5_dlt_inv`,
  `s5_dlt_eq_zero_iff`, `s5_dlt_coord` : Proposition 5.3 (products and inverses of matched pairs
  are matched; the first possible difference `∂_{i,ξ}` (61) is additive, its kernel consists of
  the pairs matched below excess `ξ + 1`, and it is the difference of the Sims coordinates);
* `s5_prop54`, `s5_prop54_matched` : Proposition 5.4: `⁅F_a, F_b⁆ ≤ F_{a+b+1}`;
* `s5F_anti`, `s5F_bot`, `s5F_nseries` : `(F_i)` is a terminating `N`-series in `F_0` (Sec 5.2),
  so the graded objects `GrL`, `grBr` of `Graded` apply to it. -/

namespace OMA.SimsLite

open scoped commutatorElement

section S5Abstract

variable {D : Type*} [Group D]

/-- In a finite group, a conjugation mapping a subgroup into itself maps it onto itself. -/
theorem s5_conj_inv_mem [Finite D] {H : Subgroup D} {d : D}
    (h : ∀ x ∈ H, d * x * d⁻¹ ∈ H) : ∀ x ∈ H, d⁻¹ * x * d ∈ H := by
  have hle : H.map (MulAut.conj d).toMonoidHom ≤ H := by
    rintro _ ⟨x, hx, rfl⟩
    show (MulAut.conj d) x ∈ H
    rw [MulAut.conj_apply]
    exact h x hx
  have heq : H.map (MulAut.conj d).toMonoidHom = H :=
    Subgroup.eq_of_le_of_card_ge hle
      (Subgroup.card_map_of_injective (f := (MulAut.conj d).toMonoidHom)
        (MulAut.conj d).injective).ge
  intro x hx
  rw [← heq] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have e : d⁻¹ * ((MulAut.conj d) y) * d = y := by
    rw [MulAut.conj_apply]
    group
  show d⁻¹ * ((MulAut.conj d) y) * d ∈ H
  rw [e]
  exact hy

/-- The elements conjugating `H` into itself; a subgroup in a finite group. -/
def s5Nz [Finite D] (H : Subgroup D) : Subgroup D where
  carrier := {d | ∀ x ∈ H, d * x * d⁻¹ ∈ H}
  one_mem' := fun x hx => by simpa using hx
  mul_mem' := by
    intro d₁ d₂ h₁ h₂ x hx
    have e : d₁ * d₂ * x * (d₁ * d₂)⁻¹ = d₁ * (d₂ * x * d₂⁻¹) * d₁⁻¹ := by group
    rw [e]
    exact h₁ _ (h₂ x hx)
  inv_mem' := by
    intro d h x hx
    have := s5_conj_inv_mem h x hx
    simpa using this

theorem s5_mem_Nz [Finite D] {H : Subgroup D} {d : D} :
    d ∈ s5Nz H ↔ ∀ x ∈ H, d * x * d⁻¹ ∈ H := Iff.rfl

/-- The counting step of the proof of Theorem 5.2(i): if `d` normalises `H` and `d ^ q ∈ H`,
`q > 0`, then some subgroup containing `H` and `d` (namely `⋃_{e < q} d ^ e H`) has order at most
`q |H|`. -/
theorem s5_card_step [Finite D] (H : Subgroup D) (d : D) (q : ℕ) (hq : 0 < q)
    (hpow : d ^ q ∈ H) (hconj : ∀ x ∈ H, d * x * d⁻¹ ∈ H) :
    ∃ K : Subgroup D, H ≤ K ∧ d ∈ K ∧ Nat.card K ≤ q * Nat.card H := by
  have hc' := s5_conj_inv_mem hconj
  have hpc : ∀ k : ℕ, ∀ x ∈ H, (d ^ k)⁻¹ * x * d ^ k ∈ H := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      have e : (d ^ (k + 1))⁻¹ * x * d ^ (k + 1) = d⁻¹ * ((d ^ k)⁻¹ * x * d ^ k) * d := by
        rw [pow_succ, mul_inv_rev]
        simp only [mul_assoc]
      rw [e]
      exact hc' _ (ih x hx)
  let K : Subgroup D :=
    { carrier := {y | ∃ e < q, ∃ z ∈ H, y = d ^ e * z}
      one_mem' := ⟨0, hq, 1, H.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨e1, _, z1, hz1, rfl⟩ ⟨e2, _, z2, hz2, rfl⟩
        refine ⟨(e1 + e2) % q, Nat.mod_lt _ hq,
          (d ^ q) ^ ((e1 + e2) / q) * ((d ^ e2)⁻¹ * z1 * d ^ e2 * z2),
          H.mul_mem (H.pow_mem hpow _) (H.mul_mem (hpc e2 z1 hz1) hz2), ?_⟩
        have hsplit : d ^ (e1 + e2) = d ^ ((e1 + e2) % q) * (d ^ q) ^ ((e1 + e2) / q) := by
          rw [← pow_mul, ← pow_add, Nat.mod_add_div]
        calc d ^ e1 * z1 * (d ^ e2 * z2)
            = d ^ (e1 + e2) * ((d ^ e2)⁻¹ * z1 * d ^ e2 * z2) := by
              rw [pow_add]
              simp only [mul_assoc, mul_inv_cancel_left]
          _ = _ := by rw [hsplit, mul_assoc]
      inv_mem' := by
        rintro _ ⟨e, he, z, hz, rfl⟩
        rcases Nat.eq_zero_or_pos e with h0 | hpos
        · subst h0
          exact ⟨0, hq, z⁻¹, H.inv_mem hz, by simp⟩
        · refine ⟨q - e, by omega, ((d ^ (q - e))⁻¹ * z⁻¹ * d ^ (q - e)) * (d ^ q)⁻¹,
            H.mul_mem (hpc _ _ (H.inv_mem hz)) (H.inv_mem hpow), ?_⟩
          have hq' : d ^ q = d ^ e * d ^ (q - e) := by
            rw [← pow_add]
            congr 1
            omega
          rw [hq']
          simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] }
  have hK : ∀ y, y ∈ K ↔ ∃ e < q, ∃ z ∈ H, y = d ^ e * z := fun y => Iff.rfl
  refine ⟨K, fun x hx => (hK x).2 ⟨0, hq, x, hx, by simp⟩, ?_, ?_⟩
  · rcases Nat.lt_or_ge 1 q with h1 | h1
    · exact (hK d).2 ⟨1, h1, 1, H.one_mem, by simp⟩
    · have hq1 : q = 1 := by omega
      subst hq1
      exact (hK d).2 ⟨0, hq, d, by simpa using hpow, by simp⟩
  · let f : Fin q × H → K := fun x =>
      ⟨d ^ (x.1 : ℕ) * x.2, (hK _).2 ⟨x.1, x.1.isLt, x.2, x.2.2, rfl⟩⟩
    have hf : Function.Surjective f := by
      rintro ⟨y, hy⟩
      obtain ⟨e, he, z, hz, rfl⟩ := (hK y).1 hy
      exact ⟨(⟨e, he⟩, ⟨z, hz⟩), rfl⟩
    calc Nat.card K ≤ Nat.card (Fin q × H) := Nat.card_le_card_of_surjective f hf
      _ = q * Nat.card H := by rw [Nat.card_prod, Nat.card_fin]

/-- Graph lemma (first factor): if `D ≤ A × B` projects onto `A'`, contains `1 × B'`, and
`|D| ≤ |A'| |B'|`, then `D ∩ (1 × B) = 1 × B'`. -/
theorem s5_graph_fst {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (Dg : Subgroup (A × B)) (A' : Subgroup A) (B' : Subgroup B)
    (hA : ∀ x ∈ A', ∃ y, (x, y) ∈ Dg) (hB : ∀ y ∈ B', ((1 : A), y) ∈ Dg)
    (hcard : Nat.card Dg ≤ Nat.card A' * Nat.card B') :
    ∀ y, ((1 : A), y) ∈ Dg → y ∈ B' := by
  classical
  let B2 : Subgroup B := Dg.comap (MonoidHom.inr A B)
  have hB2 : B' ≤ B2 := fun y hy => hB y hy
  choose s hs using hA
  let f : A' × B2 → Dg := fun q => ⟨(q.1.1, s q.1.1 q.1.2 * q.2.1), by
      have h1 := hs q.1.1 q.1.2
      have h2 : ((1 : A), q.2.1) ∈ Dg := q.2.2
      have h3 := Dg.mul_mem h1 h2
      simpa using h3⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ h
    have h' : (x, s x hx * y) = (x', s x' hx' * y') := congrArg Subtype.val h
    have hx1 : x = x' := congrArg Prod.fst h'
    subst hx1
    have h2 : s x hx * y = s x hx' * y' := congrArg Prod.snd h'
    have : y = y' := mul_left_cancel h2
    subst this
    rfl
  have hle : Nat.card A' * Nat.card B2 ≤ Nat.card Dg := by
    rw [← Nat.card_prod]
    exact Nat.card_le_card_of_injective f hf
  have hApos : 0 < Nat.card A' := Nat.card_pos
  have hc : Nat.card B2 ≤ Nat.card B' := Nat.le_of_mul_le_mul_left (hle.trans hcard) hApos
  have heq := Subgroup.eq_of_le_of_card_ge hB2 hc
  intro y hy
  have : y ∈ B2 := hy
  rw [← heq] at this
  exact this

/-- Graph lemma (second factor). -/
theorem s5_graph_snd {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (Dg : Subgroup (A × B)) (A' : Subgroup A) (B' : Subgroup B)
    (hB : ∀ y ∈ B', ∃ x, (x, y) ∈ Dg) (hA : ∀ x ∈ A', (x, (1 : B)) ∈ Dg)
    (hcard : Nat.card Dg ≤ Nat.card B' * Nat.card A') :
    ∀ x, (x, (1 : B)) ∈ Dg → x ∈ A' := by
  classical
  let A2 : Subgroup A := Dg.comap (MonoidHom.inl A B)
  have hA2 : A' ≤ A2 := fun x hx => hA x hx
  choose s hs using hB
  let f : B' × A2 → Dg := fun q => ⟨(s q.1.1 q.1.2 * q.2.1, q.1.1), by
      have h1 := hs q.1.1 q.1.2
      have h2 : (q.2.1, (1 : B)) ∈ Dg := q.2.2
      have h3 := Dg.mul_mem h1 h2
      simpa using h3⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩ ⟨⟨y', hy'⟩, ⟨x', hx'⟩⟩ h
    have h' : (s y hy * x, y) = (s y' hy' * x', y') := congrArg Subtype.val h
    have hy1 : y = y' := congrArg Prod.snd h'
    subst hy1
    have h2 : s y hy * x = s y hy' * x' := congrArg Prod.fst h'
    have : x = x' := mul_left_cancel h2
    subst this
    rfl
  have hle : Nat.card B' * Nat.card A2 ≤ Nat.card Dg := by
    rw [← Nat.card_prod]
    exact Nat.card_le_card_of_injective f hf
  have hBpos : 0 < Nat.card B' := Nat.card_pos
  have hc : Nat.card A2 ≤ Nat.card A' := Nat.le_of_mul_le_mul_left (hle.trans hcard) hBpos
  have heq := Subgroup.eq_of_le_of_card_ge hA2 hc
  intro x hx
  have : x ∈ A2 := hx
  rw [← heq] at this
  exact this

/-- `x M + v < y M + w` for `v < M` and `x < y`. -/
lemma s5_lt_of_lt {M x y v w : ℕ} (hv : v < M) (hxy : x < y) : x * M + v < y * M + w := by
  have h1 : (x + 1) * M ≤ y * M := Nat.mul_le_mul_right M (Nat.lt_iff_add_one_le.mp hxy)
  have h2 : (x + 1) * M = x * M + M := by ring
  omega

lemma s5_ofFn_prod_split {M : Type*} [Monoid M] : ∀ (n t : ℕ) (f₁ f₂ : Fin n → M),
    (∀ u : Fin n, t ≤ u.val → f₁ u = 1) → (∀ u : Fin n, u.val < t → f₂ u = 1) →
    (List.ofFn fun u => f₁ u * f₂ u).prod = (List.ofFn f₁).prod * (List.ofFn f₂).prod
  | 0, _, _, _, _, _ => by simp
  | n + 1, 0, f₁, f₂, h₁, _ => by
      have h : f₁ = fun _ => 1 := funext fun u => h₁ u (Nat.zero_le _)
      subst h
      simp
  | n + 1, t + 1, f₁, f₂, h₁, h₂ => by
      simp only [List.ofFn_succ, List.prod_cons]
      rw [s5_ofFn_prod_split n t _ _ (fun u hu => h₁ u.succ (by rw [Fin.val_succ]; omega))
        (fun u hu => h₂ u.succ (by rw [Fin.val_succ]; omega)), h₂ 0 (by simp)]
      simp only [one_mul, mul_one, mul_assoc]

end S5Abstract

section S5Single

variable {G : Type*} [Group G] {p c : ℕ} {r : Fin c → ℕ} {a : SimsIdx c r → ℕ}
  {g : SimsIdx c r → G}

lemma s5_blockProd_one (g : SimsIdx c r → G) {e : SimsIdx c r → ℕ} (u : Fin c)
    (h : ∀ v, e ⟨u, v⟩ = 0) : blockProd g e u = 1 := by
  unfold blockProd
  refine List.prod_eq_one fun z hz => ?_
  rw [List.mem_ofFn'] at hz
  obtain ⟨v, rfl⟩ := hz
  show g ⟨u, v⟩ ^ e ⟨u, v⟩ = 1
  rw [h v, pow_zero]

lemma s5_fullProd_zero (g : SimsIdx c r → G) {e : SimsIdx c r → ℕ} (he : ∀ h, e h = 0) :
    fullProd g e = 1 := by
  unfold fullProd
  refine List.prod_eq_one fun z hz => ?_
  rw [List.mem_ofFn'] at hz
  obtain ⟨u, rfl⟩ := hz
  exact s5_blockProd_one g u fun v => he _

/-- Splitting a Sims normal form word into its layers `< t` and its layers `≥ t`. -/
theorem s5_fullProd_split (g : SimsIdx c r → G) (e : SimsIdx c r → ℕ) (t : ℕ) :
    fullProd g e = fullProd g (fun h => if h.1.val < t then e h else 0) *
      fullProd g (fun h => if h.1.val < t then 0 else e h) := by
  unfold fullProd
  rw [← s5_ofFn_prod_split c t (fun u => blockProd g (fun h => if h.1.val < t then e h else 0) u)
    (fun u => blockProd g (fun h => if h.1.val < t then 0 else e h) u)
    (fun u hu => s5_blockProd_one g u fun v => by
      show (if u.val < t then e ⟨u, v⟩ else 0) = 0
      rw [if_neg (by omega)])
    (fun u hu => s5_blockProd_one g u fun v => by
      show (if u.val < t then 0 else e ⟨u, v⟩) = 0
      rw [if_pos hu])]
  refine congrArg List.prod (congrArg List.ofFn (funext fun u => ?_))
  show blockProd g e u = blockProd g (fun h => if h.1.val < t then e h else 0) u *
    blockProd g (fun h => if h.1.val < t then 0 else e h) u
  by_cases hu : u.val < t
  · have h1 : blockProd g (fun h => if h.1.val < t then 0 else e h) u = 1 :=
      s5_blockProd_one g u fun v => by
        show (if u.val < t then 0 else e ⟨u, v⟩) = 0
        rw [if_pos hu]
    rw [h1, mul_one]
    unfold blockProd
    refine congrArg List.prod (congrArg List.ofFn (funext fun v => ?_))
    show g ⟨u, v⟩ ^ e ⟨u, v⟩ = g ⟨u, v⟩ ^ (if u.val < t then e ⟨u, v⟩ else 0)
    rw [if_pos hu]
  · have h1 : blockProd g (fun h => if h.1.val < t then e h else 0) u = 1 :=
      s5_blockProd_one g u fun v => by
        show (if u.val < t then e ⟨u, v⟩ else 0) = 0
        rw [if_neg hu]
    rw [h1, one_mul]
    unfold blockProd
    refine congrArg List.prod (congrArg List.ofFn (funext fun v => ?_))
    show g ⟨u, v⟩ ^ e ⟨u, v⟩ = g ⟨u, v⟩ ^ (if u.val < t then 0 else e ⟨u, v⟩)
    rw [if_neg hu]

/-- A Sims word with no letters below layer `k` lies in `γ_{k+1}`. -/
lemma s5_fullProd_mem (hmem : ∀ k, g k ∈ lcs G k.1) {e : SimsIdx c r → ℕ} {k : ℕ}
    (he : ∀ h : SimsIdx c r, h.1.val < k → e h = 0) : fullProd g e ∈ lcs G k := by
  unfold fullProd
  refine Subgroup.list_prod_mem _ fun z hz => ?_
  rw [List.mem_ofFn'] at hz
  obtain ⟨u, rfl⟩ := hz
  show blockProd g e u ∈ lcs G k
  unfold blockProd
  refine Subgroup.list_prod_mem _ fun z hz => ?_
  rw [List.mem_ofFn'] at hz
  obtain ⟨v, rfl⟩ := hz
  show g ⟨u, v⟩ ^ e ⟨u, v⟩ ∈ lcs G k
  by_cases hu : u.val < k
  · rw [he ⟨u, v⟩ hu, pow_zero]
    exact Subgroup.one_mem _
  · exact Subgroup.pow_mem _ (lcs_antitone (not_lt.mp hu) (hmem ⟨u, v⟩)) _

/-- Every element is the Sims word of its coordinates (class at most `c`). -/
theorem s5_fullProd_coord (S : SimsGenSet p a g) (hbot : lcs G c = ⊥) (x : G) :
    fullProd g (fun h => (S.nf.coord x h : ℕ)) = x := by
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    have hx : x = 1 := by
      have h1 : x ∈ lcs G 0 := mem_lcs_zero x
      rw [hbot] at h1
      exact Subgroup.mem_bot.mp h1
    subst hx
    unfold fullProd
    simp
  · exact (S.nf.coord_spec ⟨0, hc⟩ (r ⟨0, hc⟩) x (S.lf_mem_relSub ⟨0, hc⟩ (mem_lcs_zero x))).2

theorem s5_coord_one (S : SimsGenSet p a g) (hp : 0 < p) (h : SimsIdx c r) :
    (S.nf.coord 1 h : ℕ) = 0 := by
  have h1 : fullProd g (fun h => ((⟨0, pow_pos hp (a h)⟩ : Fin (p ^ a h)) : ℕ)) = 1 :=
    s5_fullProd_zero g (fun _ => rfl)
  have hu := S.nf.uniq (fun h => ⟨0, pow_pos hp (a h)⟩)
  rw [h1] at hu
  rw [hu]

/-- The coordinates of an element of `γ_{k+1}` vanish below layer `k`. -/
theorem s5_coord_below (S : SimsGenSet p a g) (hp : 0 < p) (hbot : lcs G c = ⊥) {k : ℕ}
    {x : G} (hx : x ∈ lcs G k) (h : SimsIdx c r) (hh : h.1.val < k) :
    (S.nf.coord x h : ℕ) = 0 := by
  by_cases hk : k < c
  · exact (S.nf.coord_spec ⟨k, hk⟩ (r ⟨k, hk⟩) x (S.lf_mem_relSub ⟨k, hk⟩ hx)).1 h (Or.inl hh)
  · have hx1 : x = 1 := by
      have h1 : x ∈ lcs G c := lcs_antitone (not_lt.mp hk) hx
      rw [hbot] at h1
      exact Subgroup.mem_bot.mp h1
    subst hx1
    exact s5_coord_one S hp h

/-- Right multiplication by `z ∈ γ_{t+1}` does not change the coordinates in the layers `< t`. -/
theorem s5_coord_mul_deep (S : SimsGenSet p a g) (hp : 0 < p) (hbot : lcs G c = ⊥) {t : ℕ}
    (y : G) {z : G} (hz : z ∈ lcs G t) (h : SimsIdx c r) (hh : h.1.val < t) :
    S.nf.coord (y * z) h = S.nf.coord y h := by
  obtain ⟨B, hB⟩ : ∃ B, B = fullProd g (fun h => if h.1.val < t then 0 else (S.nf.coord y h : ℕ)) :=
    ⟨_, rfl⟩
  have hBmem : B * z ∈ lcs G t := by
    rw [hB]
    exact Subgroup.mul_mem _ (s5_fullProd_mem S.mem fun h hh => if_pos hh) hz
  obtain ⟨E, hE⟩ : ∃ E : (h : SimsIdx c r) → Fin (p ^ a h),
      E = fun h => if h.1.val < t then S.nf.coord y h else S.nf.coord (B * z) h := ⟨_, rfl⟩
  have hE1 : (fun h => if h.1.val < t then (E h : ℕ) else 0) =
      fun h => if h.1.val < t then (S.nf.coord y h : ℕ) else 0 := by
    funext h'
    by_cases h1 : h'.1.val < t
    · simp [hE, h1]
    · simp [h1]
  have hE2 : (fun h => if h.1.val < t then 0 else (E h : ℕ)) =
      fun h => (S.nf.coord (B * z) h : ℕ) := by
    funext h'
    by_cases h1 : h'.1.val < t
    · rw [if_pos h1]
      exact (s5_coord_below S hp hbot hBmem h' h1).symm
    · simp [hE, h1]
  have hfull : fullProd g (fun h => (E h : ℕ)) = y * z := by
    rw [s5_fullProd_split g _ t, hE1, hE2, s5_fullProd_coord S hbot, hB, ← mul_assoc,
      ← s5_fullProd_split g _ t, s5_fullProd_coord S hbot]
  have hu := S.nf.uniq E
  rw [hfull] at hu
  rw [hu, hE]
  simp [hh]

/-- The coordinates of the tail word `Π_{layers ≥ t} g ^ e` are those of `e` there. -/
theorem s5_coord_tail (S : SimsGenSet p a g) (hp : 0 < p) (t : ℕ)
    (e : (h : SimsIdx c r) → Fin (p ^ a h)) (h : SimsIdx c r) (hh : ¬ h.1.val < t) :
    (S.nf.coord (fullProd g (fun h => if h.1.val < t then 0 else (e h : ℕ))) h : ℕ) = e h := by
  have hv : (fun h => ((if h.1.val < t then (⟨0, pow_pos hp (a h)⟩ : Fin (p ^ a h)) else e h :
      Fin (p ^ a h)) : ℕ)) = fun h => if h.1.val < t then 0 else (e h : ℕ) := by
    funext h'
    by_cases h1 : h'.1.val < t <;> simp [h1]
  have hu := S.nf.uniq
    (fun h => if h.1.val < t then (⟨0, pow_pos hp (a h)⟩ : Fin (p ^ a h)) else e h)
  rw [hv] at hu
  rw [hu]
  simp [hh]

theorem s5_coord_tail_at (S : SimsGenSet p a g) (hp : 0 < p) (n : Fin c)
    (e : (h : SimsIdx c r) → Fin (p ^ a h)) (v : Fin (r n)) :
    (S.nf.coord (fullProd g (fun h => if h.1.val < n.val then 0 else (e h : ℕ))) ⟨n, v⟩ : ℕ) =
      e ⟨n, v⟩ :=
  s5_coord_tail S hp n.val e ⟨n, v⟩ (lt_irrefl _)

/-- `|γ_{k+1}| ≥ p ^ (Σ_{k ≤ h < t} a h) |γ_{t+1}|`, by the injectivity of Sims coordinates. -/
theorem s5_card_lcs_ge [Finite G] (S : SimsGenSet p a g) (hp : 0 < p) (hbot : lcs G c = ⊥)
    {k t : ℕ} (hkt : k ≤ t) :
    p ^ (∑ h ∈ Finset.univ.filter (fun h : SimsIdx c r => k ≤ h.1.val ∧ h.1.val < t), a h) *
      Nat.card (lcs G t) ≤ Nat.card (lcs G k) := by
  have hlt : ∀ (e : (h : SimsIdx c r) → Fin (p ^ (if k ≤ h.1.val ∧ h.1.val < t then a h else 0)))
      (h : SimsIdx c r), (k ≤ h.1.val ∧ h.1.val < t) → (e h : ℕ) < p ^ a h := by
    intro e h hh
    have h1 := (e h).isLt
    have h2 : p ^ (if k ≤ h.1.val ∧ h.1.val < t then a h else 0) = p ^ a h := by rw [if_pos hh]
    exact lt_of_lt_of_eq h1 h2
  obtain ⟨ext, hext⟩ : ∃ ext : ((h : SimsIdx c r) →
      Fin (p ^ (if k ≤ h.1.val ∧ h.1.val < t then a h else 0))) → SimsIdx c r → ℕ,
      ext = fun e h => if k ≤ h.1.val ∧ h.1.val < t then (e h : ℕ) else 0 := ⟨_, rfl⟩
  have hext_lt : ∀ e h, ext e h < p ^ a h := by
    intro e h
    rw [hext]
    by_cases hh : k ≤ h.1.val ∧ h.1.val < t
    · simp only [if_pos hh]
      exact hlt e h hh
    · simp only [if_neg hh]
      exact pow_pos hp _
  have hext_mem : ∀ e, fullProd g (ext e) ∈ lcs G k := fun e =>
    s5_fullProd_mem S.mem fun h hh => by
      rw [hext]
      exact if_neg (fun h' => absurd h'.1 (by omega))
  have hcoord : ∀ e h, (S.nf.coord (fullProd g (ext e)) h : ℕ) = ext e h := by
    intro e h
    have hu := S.nf.uniq (fun h => ⟨ext e h, hext_lt e h⟩)
    exact congrArg Fin.val (congrFun hu h)
  let Φ : ((h : SimsIdx c r) → Fin (p ^ (if k ≤ h.1.val ∧ h.1.val < t then a h else 0))) ×
      lcs G t → lcs G k := fun q =>
    ⟨fullProd g (ext q.1) * (q.2 : G), Subgroup.mul_mem _ (hext_mem q.1) (lcs_antitone hkt q.2.2)⟩
  have hΦ : Function.Injective Φ := by
    rintro ⟨e, z⟩ ⟨e', z'⟩ hq
    have hq' : fullProd g (ext e) * (z : G) = fullProd g (ext e') * (z' : G) :=
      congrArg Subtype.val hq
    have hee : e = e' := by
      funext h
      apply Fin.ext
      by_cases hh : k ≤ h.1.val ∧ h.1.val < t
      · have h1 := congrArg (fun x => (S.nf.coord x h : ℕ)) hq'
        rw [s5_coord_mul_deep S hp hbot _ z.2 h hh.2, s5_coord_mul_deep S hp hbot _ z'.2 h hh.2,
          hcoord e h, hcoord e' h, hext] at h1
        simpa [hh] using h1
      · have h1 := (e h).isLt
        have h2 := (e' h).isLt
        have h3 : p ^ (if k ≤ h.1.val ∧ h.1.val < t then a h else 0) = 1 := by
          rw [if_neg hh, pow_zero]
        omega
    subst hee
    have hzz : z = z' := Subtype.ext (mul_left_cancel hq')
    rw [hzz]
  have hcard := Nat.card_le_card_of_injective Φ hΦ
  rw [Nat.card_prod, Nat.card_pi] at hcard
  simp only [Nat.card_fin] at hcard
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_filter] at hcard
  exact hcard

end S5Single

section S5Pair

variable {G₀ G₁ : Type*} [Group G₀] [Group G₁] {p c : ℕ} {r : Fin c → ℕ}
  {a : SimsIdx c r → ℕ} {g₀ : SimsIdx c r → G₀} {g₁ : SimsIdx c r → G₁} {ξ : ℕ}

/-- The pair `(g⁰_h, g¹_h)` of corresponding Sims generators. -/
def s5Pair (g₀ : SimsIdx c r → G₀) (g₁ : SimsIdx c r → G₁) (h : SimsIdx c r) : G₀ × G₁ :=
  (g₀ h, g₁ h)

/-- `N_t = γ_{t+1}(G⁰) × γ_{t+1}(G¹)`. -/
def s5N (A B : Type*) [Group A] [Group B] (t : ℕ) : Subgroup (A × B) := (lcs A t).prod (lcs B t)

/-- The subgroup generated by the generator pairs selected by `P` and `N_t`. -/
def s5H (g₀ : SimsIdx c r → G₀) (g₁ : SimsIdx c r → G₁) (P : SimsIdx c r → Prop) (t : ℕ) :
    Subgroup (G₀ × G₁) :=
  Subgroup.closure ({x | ∃ h, P h ∧ s5Pair g₀ g₁ h = x} ∪ (s5N G₀ G₁ t : Set (G₀ × G₁)))

/-- The pairs matched on the layers `k ≤ n < t`: generated by the generator pairs of these layers
and `N_t` (the graph of `φ_{k,t-1}` of Theorem 5.2). -/
def s5M (g₀ : SimsIdx c r → G₀) (g₁ : SimsIdx c r → G₁) (k t : ℕ) : Subgroup (G₀ × G₁) :=
  s5H g₀ g₁ (fun h => k ≤ h.1.val ∧ h.1.val < t) t

/-- The comparison series of Section 5.2: `F_i` = pairs matched below excess `ξ` in degree `i`. -/
def s5F (g₀ : SimsIdx c r → G₀) (g₁ : SimsIdx c r → G₁) (ξ i : ℕ) : Subgroup (G₀ × G₁) :=
  s5M g₀ g₁ i (i + ξ)

/-- The hypotheses of Theorem 5.2 (0-based). -/
structure S5Hyp (p : ℕ) (a : SimsIdx c r → ℕ) (g₀ : SimsIdx c r → G₀) (g₁ : SimsIdx c r → G₁)
    (ξ : ℕ) where
  S₀ : SimsGenSet p a g₀
  S₁ : SimsGenSet p a g₁
  bot₀ : lcs G₀ c = ⊥
  bot₁ : lcs G₁ c = ⊥
  pw : ∀ k h, (S₀.powerWords k h : ℕ) = S₁.powerWords k h
  comm : ∀ (h₁ h₂ : SimsIdx c r) (n : Fin c), h₁.1.val + h₂.1.val + 1 ≤ n.val →
    n.val < h₁.1.val + h₂.1.val + 1 + ξ → ∀ v : Fin (r n),
      (S₀.nf.coord ⁅g₀ h₁, g₀ h₂⁆ ⟨n, v⟩ : ℕ) = S₁.nf.coord ⁅g₁ h₁, g₁ h₂⁆ ⟨n, v⟩

/-- The paper's (60): `(x⁰, x¹)` is matched below excess `ξ` in degree `i`. -/
def s5Matched (S₀ : SimsGenSet p a g₀) (S₁ : SimsGenSet p a g₁) (ξ i : ℕ) (x₀ : G₀) (x₁ : G₁) :
    Prop :=
  x₀ ∈ lcs G₀ i ∧ x₁ ∈ lcs G₁ i ∧ ∀ h : SimsIdx c r, i ≤ h.1.val → h.1.val < i + ξ →
    (S₀.nf.coord x₀ h : ℕ) = S₁.nf.coord x₁ h

lemma s5N_le_H (P : SimsIdx c r → Prop) (t : ℕ) : s5N G₀ G₁ t ≤ s5H g₀ g₁ P t :=
  fun _ hx => Subgroup.subset_closure (Or.inr hx)

lemma s5Pair_mem_H {P : SimsIdx c r → Prop} {t : ℕ} {h : SimsIdx c r} (hh : P h) :
    s5Pair g₀ g₁ h ∈ s5H g₀ g₁ P t :=
  Subgroup.subset_closure (Or.inl ⟨h, hh, rfl⟩)

lemma s5H_le {P : SimsIdx c r → Prop} {t : ℕ} {K : Subgroup (G₀ × G₁)}
    (h1 : ∀ h, P h → s5Pair g₀ g₁ h ∈ K) (h2 : s5N G₀ G₁ t ≤ K) : s5H g₀ g₁ P t ≤ K := by
  unfold s5H
  rw [Subgroup.closure_le]
  rintro x (⟨h, hh, rfl⟩ | hx)
  · exact h1 h hh
  · exact h2 hx

lemma s5M_le {k t : ℕ} {K : Subgroup (G₀ × G₁)}
    (h1 : ∀ h : SimsIdx c r, k ≤ h.1.val → h.1.val < t → s5Pair g₀ g₁ h ∈ K)
    (h2 : s5N G₀ G₁ t ≤ K) : s5M g₀ g₁ k t ≤ K :=
  s5H_le (fun h hh => h1 h hh.1 hh.2) h2

lemma s5Pair_mem_M {k t : ℕ} {h : SimsIdx c r} (h1 : k ≤ h.1.val) (h2 : h.1.val < t) :
    s5Pair g₀ g₁ h ∈ s5M g₀ g₁ k t :=
  s5Pair_mem_H (P := fun h => k ≤ h.1.val ∧ h.1.val < t) ⟨h1, h2⟩

lemma s5N_le_M (k t : ℕ) : s5N G₀ G₁ t ≤ s5M g₀ g₁ k t :=
  s5N_le_H (fun h => k ≤ h.1.val ∧ h.1.val < t) t

lemma s5H_mono {P Q : SimsIdx c r → Prop} {t : ℕ} (hPQ : ∀ h, P h → Q h) :
    s5H g₀ g₁ P t ≤ s5H g₀ g₁ Q t :=
  s5H_le (fun _ hh => s5Pair_mem_H (hPQ _ hh)) (s5N_le_H Q t)

lemma s5_mem_N {t : ℕ} {x : G₀ × G₁} : x ∈ s5N G₀ G₁ t ↔ x.1 ∈ lcs G₀ t ∧ x.2 ∈ lcs G₁ t :=
  Subgroup.mem_prod

lemma s5_card_N (t : ℕ) :
    Nat.card (s5N G₀ G₁ t) = Nat.card (lcs G₀ t) * Nat.card (lcs G₁ t) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv

lemma s5_comm_pair (x y : G₀ × G₁) : ⁅x, y⁆ = (⁅x.1, y.1⁆, ⁅x.2, y.2⁆) := by
  ext <;> simp [commutatorElement_def]

lemma s5_comm_N {α β t : ℕ} (ht : t ≤ α + β + 1) {x y : G₀ × G₁}
    (hx : x ∈ (lcs G₀ α).prod (lcs G₁ α)) (hy : y ∈ (lcs G₀ β).prod (lcs G₁ β)) :
    ⁅x, y⁆ ∈ s5N G₀ G₁ t := by
  rw [Subgroup.mem_prod] at hx hy
  rw [s5_comm_pair, s5_mem_N]
  exact ⟨lcs_antitone ht (commElem_mem_lcs_add hx.1 hy.1),
    lcs_antitone ht (commElem_mem_lcs_add hx.2 hy.2)⟩

lemma s5_prod_ofFn_pair : ∀ (n : ℕ) (f₀ : Fin n → G₀) (f₁ : Fin n → G₁),
    ((List.ofFn f₀).prod, (List.ofFn f₁).prod) = (List.ofFn fun u => (f₀ u, f₁ u)).prod
  | 0, _, _ => by simp
  | n + 1, f₀, f₁ => by
    simp only [List.ofFn_succ, List.prod_cons]
    rw [← s5_prod_ofFn_pair n (fun u => f₀ u.succ) (fun u => f₁ u.succ)]
    rfl

/-- A pair of Sims words with the same coordinates, all on generators selected by `P` or in
layers `≥ t`, lies in `s5H P t`. -/
theorem s5_pairFull_mem (hmem₀ : ∀ k, g₀ k ∈ lcs G₀ k.1) (hmem₁ : ∀ k, g₁ k ∈ lcs G₁ k.1)
    {P : SimsIdx c r → Prop} {t : ℕ} (e : SimsIdx c r → ℕ)
    (he : ∀ h, e h ≠ 0 → P h ∨ t ≤ h.1.val) :
    (fullProd g₀ e, fullProd g₁ e) ∈ s5H g₀ g₁ P t := by
  unfold fullProd
  rw [s5_prod_ofFn_pair]
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  rw [List.mem_ofFn'] at hx
  obtain ⟨u, rfl⟩ := hx
  show (blockProd g₀ e u, blockProd g₁ e u) ∈ _
  unfold blockProd
  rw [s5_prod_ofFn_pair]
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  rw [List.mem_ofFn'] at hx
  obtain ⟨v, rfl⟩ := hx
  show (g₀ ⟨u, v⟩ ^ e ⟨u, v⟩, g₁ ⟨u, v⟩ ^ e ⟨u, v⟩) ∈ _
  by_cases h0 : e ⟨u, v⟩ = 0
  · rw [h0, pow_zero, pow_zero]
    exact Subgroup.one_mem _
  · rcases he ⟨u, v⟩ h0 with hP | ht
    · have e1 : (g₀ ⟨u, v⟩ ^ e ⟨u, v⟩, g₁ ⟨u, v⟩ ^ e ⟨u, v⟩) =
          s5Pair g₀ g₁ ⟨u, v⟩ ^ e ⟨u, v⟩ := (Prod.pow_mk _ _ _).symm
      rw [e1]
      exact Subgroup.pow_mem _ (s5Pair_mem_H hP) _
    · refine s5N_le_H _ _ (s5_mem_N.mpr ⟨?_, ?_⟩)
      · exact Subgroup.pow_mem _ (lcs_antitone ht (hmem₀ ⟨u, v⟩)) _
      · exact Subgroup.pow_mem _ (lcs_antitone ht (hmem₁ ⟨u, v⟩)) _

/-- Coordinate agreement on the layers `k ≤ n < t` gives membership (one direction of (60)). -/
theorem s5_mem_of_agree (S₀ : SimsGenSet p a g₀) (S₁ : SimsGenSet p a g₁) (hp : 0 < p)
    (hbot₀ : lcs G₀ c = ⊥) (hbot₁ : lcs G₁ c = ⊥) {P : SimsIdx c r → Prop} {k t : ℕ}
    (hP : ∀ h : SimsIdx c r, k ≤ h.1.val → h.1.val < t → P h)
    {x₀ : G₀} {x₁ : G₁} (hx₀ : x₀ ∈ lcs G₀ k) (hx₁ : x₁ ∈ lcs G₁ k)
    (hag : ∀ h : SimsIdx c r, k ≤ h.1.val → h.1.val < t →
      (S₀.nf.coord x₀ h : ℕ) = S₁.nf.coord x₁ h) :
    (x₀, x₁) ∈ s5H g₀ g₁ P t := by
  have he : (fun h => if h.1.val < t then (S₁.nf.coord x₁ h : ℕ) else 0) =
      fun h => if h.1.val < t then (S₀.nf.coord x₀ h : ℕ) else 0 := by
    funext h
    by_cases h1 : h.1.val < t
    · rw [if_pos h1, if_pos h1]
      by_cases h2 : k ≤ h.1.val
      · exact (hag h h2 h1).symm
      · rw [s5_coord_below S₀ hp hbot₀ hx₀ h (by omega),
          s5_coord_below S₁ hp hbot₁ hx₁ h (by omega)]
    · rw [if_neg h1, if_neg h1]
  have hx₀' : x₀ = fullProd g₀ (fun h => if h.1.val < t then (S₀.nf.coord x₀ h : ℕ) else 0) *
      fullProd g₀ (fun h => if h.1.val < t then 0 else (S₀.nf.coord x₀ h : ℕ)) := by
    rw [← s5_fullProd_split, s5_fullProd_coord S₀ hbot₀]
  have hx₁' : x₁ = fullProd g₁ (fun h => if h.1.val < t then (S₀.nf.coord x₀ h : ℕ) else 0) *
      fullProd g₁ (fun h => if h.1.val < t then 0 else (S₁.nf.coord x₁ h : ℕ)) := by
    rw [← he, ← s5_fullProd_split, s5_fullProd_coord S₁ hbot₁]
  rw [hx₀', hx₁', ← Prod.mk_mul_mk]
  refine Subgroup.mul_mem _ (s5_pairFull_mem S₀.mem S₁.mem _ fun h hne => ?_)
    (s5N_le_H _ _ (s5_mem_N.mpr ⟨s5_fullProd_mem S₀.mem fun h hh => if_pos hh,
      s5_fullProd_mem S₁.mem fun h hh => if_pos hh⟩))
  have hne' : (if h.1.val < t then (S₀.nf.coord x₀ h : ℕ) else 0) ≠ 0 := hne
  clear hne
  by_cases h1 : h.1.val < t
  · rw [if_pos h1] at hne'
    left
    refine hP h ?_ h1
    by_contra h2
    exact hne' (s5_coord_below S₀ hp hbot₀ hx₀ h (by omega))
  · rw [if_neg h1] at hne'
    exact absurd rfl hne'

/-- Conjugation by a generator pair preserves `s5H P t` when `P` is closed upward under the
commutator layers and the excess range is covered (the core of Theorem 5.2(ii)). -/
theorem s5_conj_mem (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p) {P : SimsIdx c r → Prop} {t : ℕ}
    (h₀ : SimsIdx c r)
    (hP : ∀ h', P h' → ∀ h : SimsIdx c r, h₀.1.val + h'.1.val + 1 ≤ h.1.val → h.1.val < t → P h)
    (ht : ∀ h', P h' → t ≤ h₀.1.val + h'.1.val + 1 + ξ) :
    ∀ x ∈ s5H g₀ g₁ P t, s5Pair g₀ g₁ h₀ * x * (s5Pair g₀ g₁ h₀)⁻¹ ∈ s5H g₀ g₁ P t := by
  have hle : s5H g₀ g₁ P t ≤
      (s5H g₀ g₁ P t).comap (MulAut.conj (s5Pair g₀ g₁ h₀)).toMonoidHom := by
    refine s5H_le (fun h' hh' => ?_) (fun x hx => ?_)
    · rw [Subgroup.mem_comap]
      show (MulAut.conj (s5Pair g₀ g₁ h₀)) (s5Pair g₀ g₁ h') ∈ _
      rw [MulAut.conj_apply]
      have e : s5Pair g₀ g₁ h₀ * s5Pair g₀ g₁ h' * (s5Pair g₀ g₁ h₀)⁻¹ =
          ⁅s5Pair g₀ g₁ h₀, s5Pair g₀ g₁ h'⁆ * s5Pair g₀ g₁ h' := by
        simp only [commutatorElement_def]
        group
      rw [e, s5_comm_pair]
      refine Subgroup.mul_mem _ (s5_mem_of_agree Hy.S₀ Hy.S₁ hp Hy.bot₀ Hy.bot₁
        (k := h₀.1.val + h'.1.val + 1) (fun h h1 h2 => hP h' hh' h h1 h2)
        (commElem_mem_lcs_add (Hy.S₀.mem h₀) (Hy.S₀.mem h'))
        (commElem_mem_lcs_add (Hy.S₁.mem h₀) (Hy.S₁.mem h'))
        (fun h h1 h2 => Hy.comm h₀ h' h.1 h1 (by have := ht h' hh'; omega) h.2))
        (s5Pair_mem_H hh')
    · rw [Subgroup.mem_comap]
      show (MulAut.conj (s5Pair g₀ g₁ h₀)) x ∈ _
      rw [MulAut.conj_apply]
      apply s5N_le_H
      rw [s5_mem_N] at hx ⊢
      exact ⟨((nseries_lcs (G := G₀)).normal t).conj_mem _ hx.1 _,
        ((nseries_lcs (G := G₁)).normal t).conj_mem _ hx.2 _⟩
  intro x hx
  have h1 := hle hx
  rw [Subgroup.mem_comap] at h1
  have e : (MulAut.conj (s5Pair g₀ g₁ h₀)).toMonoidHom x =
      s5Pair g₀ g₁ h₀ * x * (s5Pair g₀ g₁ h₀)⁻¹ := by
    show (MulAut.conj (s5Pair g₀ g₁ h₀)) x = _
    exact MulAut.conj_apply _ _
  rwa [e] at h1

/-- The power of a generator pair is the pair of its (common) power words. -/
theorem s5_pow_mem (Hy : S5Hyp p a g₀ g₁ ξ) {P : SimsIdx c r → Prop} {t : ℕ} (h₀ : SimsIdx c r)
    (hP : ∀ h : SimsIdx c r, ((h.1 = h₀.1 ∧ h.2.val < h₀.2.val) ∨ (h₀.1 < h.1 ∧ h.1.val < t)) →
      P h) :
    s5Pair g₀ g₁ h₀ ^ p ^ a h₀ ∈ s5H g₀ g₁ P t := by
  have h1 : fullProd g₀ (fun h => (Hy.S₀.powerWords h₀ h : ℕ)) = g₀ h₀ ^ p ^ a h₀ :=
    s5_fullProd_coord Hy.S₀ Hy.bot₀ _
  have h2 : fullProd g₁ (fun h => (Hy.S₀.powerWords h₀ h : ℕ)) = g₁ h₀ ^ p ^ a h₀ := by
    rw [show (fun h => (Hy.S₀.powerWords h₀ h : ℕ)) = fun h => (Hy.S₁.powerWords h₀ h : ℕ) from
      funext fun h => Hy.pw h₀ h]
    exact s5_fullProd_coord Hy.S₁ Hy.bot₁ _
  have e : s5Pair g₀ g₁ h₀ ^ p ^ a h₀ = (fullProd g₀ (fun h => (Hy.S₀.powerWords h₀ h : ℕ)),
      fullProd g₁ (fun h => (Hy.S₀.powerWords h₀ h : ℕ))) := by
    rw [h1, h2]
    exact Prod.pow_mk _ _ _
  rw [e]
  refine s5_pairFull_mem Hy.S₀.mem Hy.S₁.mem _ fun h hne => ?_
  have hs := Hy.S₀.powerData.supp h₀ h
  by_cases h1 : h₀.1 < h.1
  · by_cases h2 : h.1.val < t
    · exact Or.inl (hP h (Or.inr ⟨h1, h2⟩))
    · exact Or.inr (not_lt.mp h2)
  · by_cases h2 : h.1 = h₀.1 ∧ h.2.val < h₀.2.val
    · exact Or.inl (hP h (Or.inl h2))
    · exact absurd (hs h1 h2) hne

/-- The order in which the proof of Theorem 5.2 adds generator cosets: deepest layer first,
increasing second index. -/
def s5Rank (M t : ℕ) (h : SimsIdx c r) : ℕ := (t - 1 - h.1.val) * M + h.2.val

lemma s5Rank_inj {M t : ℕ} (hv : ∀ h : SimsIdx c r, h.2.val < M) {h h' : SimsIdx c r}
    (ht : h.1.val < t) (ht' : h'.1.val < t) (he : s5Rank M t h = s5Rank M t h') : h = h' := by
  unfold s5Rank at he
  have hx : t - 1 - h.1.val = t - 1 - h'.1.val := by
    rcases lt_trichotomy (t - 1 - h.1.val) (t - 1 - h'.1.val) with h1 | h1 | h1
    · exact absurd he (ne_of_lt (s5_lt_of_lt (hv h) h1))
    · exact h1
    · exact absurd he (ne_of_gt (s5_lt_of_lt (hv h') h1))
  rw [hx] at he
  have h2 : h.2.val = h'.2.val := by omega
  have h1 : h.1 = h'.1 := Fin.ext (by omega)
  obtain ⟨i, v⟩ := h
  obtain ⟨i', v'⟩ := h'
  simp only at h1 h2
  subst h1
  exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))

/-- Theorem 5.2(i), counting form: `|s5M k t| ≤ p ^ (Σ_{k ≤ h < t} a h) |N_t|` when
`t ≤ k + 1 + ξ`. -/
theorem s5_card_M_le [Finite G₀] [Finite G₁] (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p) {k t : ℕ}
    (htk : t ≤ k + 1 + ξ) :
    Nat.card (s5M g₀ g₁ k t) ≤
      p ^ (∑ h ∈ Finset.univ.filter (fun h : SimsIdx c r => k ≤ h.1.val ∧ h.1.val < t), a h) *
        Nat.card (s5N G₀ G₁ t) := by
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ i : Fin c, r i + 1 := ⟨_, rfl⟩
  have hv : ∀ h : SimsIdx c r, h.2.val < M := fun h => by
    have h1 : r h.1 ≤ ∑ i : Fin c, r i :=
      Finset.single_le_sum (f := r) (fun i _ => Nat.zero_le _) (Finset.mem_univ h.1)
    have h2 := h.2.isLt
    omega
  have key : ∀ n : ℕ, Nat.card (s5H g₀ g₁
      (fun h => k ≤ h.1.val ∧ h.1.val < t ∧ s5Rank M t h < n) t) ≤
      p ^ (∑ h ∈ Finset.univ.filter
        (fun h : SimsIdx c r => k ≤ h.1.val ∧ h.1.val < t ∧ s5Rank M t h < n), a h) *
        Nat.card (s5N G₀ G₁ t) := by
    intro n
    induction n with
    | zero =>
      have h0 : ∑ h ∈ Finset.univ.filter
          (fun h : SimsIdx c r => k ≤ h.1.val ∧ h.1.val < t ∧ s5Rank M t h < 0), a h = 0 :=
        Finset.sum_eq_zero fun h hh => absurd (Finset.mem_filter.mp hh).2.2.2 (Nat.not_lt_zero _)
      rw [h0, pow_zero, one_mul]
      exact Subgroup.card_le_of_le
        (s5H_le (fun h hh => absurd hh.2.2 (Nat.not_lt_zero _)) le_rfl)
    | succ n ih =>
      by_cases hex : ∃ h₀ : SimsIdx c r, k ≤ h₀.1.val ∧ h₀.1.val < t ∧ s5Rank M t h₀ = n
      · obtain ⟨h₀, hk0, ht0, hr0⟩ := hex
        have huniq : ∀ h : SimsIdx c r, h.1.val < t → s5Rank M t h = n → h = h₀ :=
          fun h ht hr => s5Rank_inj hv ht ht0 (hr.trans hr0.symm)
        have hpos : 0 < p ^ a h₀ := pow_pos hp _
        have hpow := s5_pow_mem Hy (P := fun h => k ≤ h.1.val ∧ h.1.val < t ∧ s5Rank M t h < n)
          (t := t) h₀ (by
            rintro h (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · have h1' : h.1.val = h₀.1.val := congrArg Fin.val h1
              refine ⟨by omega, by omega, ?_⟩
              rw [← hr0]
              unfold s5Rank
              rw [h1']
              omega
            · have h1' : h₀.1.val < h.1.val := h1
              refine ⟨by omega, h2, ?_⟩
              rw [← hr0]
              unfold s5Rank
              exact s5_lt_of_lt (hv h) (by omega))
        have hconj := s5_conj_mem Hy hp
          (P := fun h => k ≤ h.1.val ∧ h.1.val < t ∧ s5Rank M t h < n) (t := t) h₀
          (fun h' hh' h h1 h2 => ⟨by omega, h2, by
            rw [← hr0]
            unfold s5Rank
            exact s5_lt_of_lt (hv h) (by omega)⟩)
          (fun h' hh' => by omega)
        obtain ⟨K, hHK, hdK, hcK⟩ := s5_card_step _ _ _ hpos hpow hconj
        have hle : s5H g₀ g₁ (fun h => k ≤ h.1.val ∧ h.1.val < t ∧ s5Rank M t h < n + 1) t ≤ K :=
          s5H_le (fun h hh => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hh.2.2 with h1 | h1
            · exact hHK (s5Pair_mem_H ⟨hh.1, hh.2.1, h1⟩)
            · rw [huniq h hh.2.1 h1]
              exact hdK) (le_trans (s5N_le_H _ _) hHK)
        have hfil : Finset.univ.filter
            (fun h : SimsIdx c r => k ≤ h.1.val ∧ h.1.val < t ∧ s5Rank M t h < n + 1) =
            insert h₀ (Finset.univ.filter
              (fun h : SimsIdx c r => k ≤ h.1.val ∧ h.1.val < t ∧ s5Rank M t h < n)) := by
          ext h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2, h3⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp h3 with h4 | h4
            · exact Or.inr ⟨h1, h2, h4⟩
            · exact Or.inl (huniq h h2 h4)
          · rintro (rfl | ⟨h1, h2, h3⟩)
            · exact ⟨hk0, ht0, by omega⟩
            · exact ⟨h1, h2, by omega⟩
        have hnot : h₀ ∉ Finset.univ.filter
            (fun h : SimsIdx c r => k ≤ h.1.val ∧ h.1.val < t ∧ s5Rank M t h < n) := by
          simp [hr0]
        rw [hfil, Finset.sum_insert hnot, pow_add, mul_assoc]
        calc Nat.card (s5H g₀ g₁ (fun h => k ≤ h.1.val ∧ h.1.val < t ∧ s5Rank M t h < n + 1) t)
            ≤ Nat.card K := Subgroup.card_le_of_le hle
          _ ≤ p ^ a h₀ * Nat.card (s5H g₀ g₁
              (fun h => k ≤ h.1.val ∧ h.1.val < t ∧ s5Rank M t h < n) t) := hcK
          _ ≤ _ := Nat.mul_le_mul_left _ ih
      · have hiff : ∀ h : SimsIdx c r, (k ≤ h.1.val ∧ h.1.val < t ∧ s5Rank M t h < n + 1) ↔
            (k ≤ h.1.val ∧ h.1.val < t ∧ s5Rank M t h < n) := by
          intro h
          constructor
          · rintro ⟨h1, h2, h3⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp h3 with h4 | h4
            · exact ⟨h1, h2, h4⟩
            · exact absurd ⟨h, h1, h2, h4⟩ hex
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h1, h2, by omega⟩
        have e1 : s5H g₀ g₁ (fun h => k ≤ h.1.val ∧ h.1.val < t ∧ s5Rank M t h < n + 1) t =
            s5H g₀ g₁ (fun h => k ≤ h.1.val ∧ h.1.val < t ∧ s5Rank M t h < n) t :=
          congrArg (fun P => s5H g₀ g₁ P t) (funext fun h => propext (hiff h))
        rw [e1, Finset.filter_congr (fun h _ => hiff h)]
        exact ih
  have hiff : ∀ h : SimsIdx c r, (k ≤ h.1.val ∧ h.1.val < t ∧ s5Rank M t h < t * M) ↔
      (k ≤ h.1.val ∧ h.1.val < t) := by
    intro h
    constructor
    · rintro ⟨h1, h2, _⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, h2, ?_⟩
      unfold s5Rank
      have := s5_lt_of_lt (w := 0) (hv h) (show t - 1 - h.1.val < t by omega)
      omega
  have e1 : s5H g₀ g₁ (fun h => k ≤ h.1.val ∧ h.1.val < t ∧ s5Rank M t h < t * M) t =
      s5M g₀ g₁ k t :=
    congrArg (fun P => s5H g₀ g₁ P t) (funext fun h => propext (hiff h))
  have := key (t * M)
  rw [e1, Finset.filter_congr (fun h _ => hiff h)] at this
  exact this

/-- The generator-pair subgroup lies in `γ_{k+1} × γ_{k+1}`. -/
lemma s5M_le_prod {k t : ℕ} (hkt : k ≤ t) (hmem₀ : ∀ k, g₀ k ∈ lcs G₀ k.1)
    (hmem₁ : ∀ k, g₁ k ∈ lcs G₁ k.1) : s5M g₀ g₁ k t ≤ (lcs G₀ k).prod (lcs G₁ k) :=
  s5M_le (fun h h1 _ => Subgroup.mem_prod.mpr ⟨lcs_antitone h1 (hmem₀ h),
    lcs_antitone h1 (hmem₁ h)⟩)
    (fun x hx => Subgroup.mem_prod.mpr ⟨lcs_antitone hkt (s5_mem_N.mp hx).1,
      lcs_antitone hkt (s5_mem_N.mp hx).2⟩)

lemma s5M_mono_k {k k' t : ℕ} (hk : k ≤ k') : s5M g₀ g₁ k' t ≤ s5M g₀ g₁ k t :=
  s5H_mono fun _ hh => ⟨le_trans hk hh.1, hh.2⟩

lemma s5M_succ_le {k t : ℕ} (hmem₀ : ∀ k, g₀ k ∈ lcs G₀ k.1) (hmem₁ : ∀ k, g₁ k ∈ lcs G₁ k.1) :
    s5M g₀ g₁ k (t + 1) ≤ s5M g₀ g₁ k t := by
  refine s5M_le (fun h hk ht => ?_) (fun x hx => s5N_le_M _ _ ?_)
  · by_cases h1 : h.1.val < t
    · exact s5Pair_mem_M hk h1
    · have h2 : h.1.val = t := by omega
      refine s5N_le_M _ _ (s5_mem_N.mpr ⟨?_, ?_⟩)
      · have := hmem₀ h
        rw [h2] at this
        exact this
      · have := hmem₁ h
        rw [h2] at this
        exact this
  · exact s5_mem_N.mpr ⟨lcs_antitone (Nat.le_succ t) (s5_mem_N.mp hx).1,
      lcs_antitone (Nat.le_succ t) (s5_mem_N.mp hx).2⟩

/-- A partner of `x ∈ γ_{k+1}(G⁰)`: the Sims word in `G¹` with the coordinates of `x`. -/
theorem s5_partner (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p) {k t : ℕ} {x : G₀}
    (hx : x ∈ lcs G₀ k) :
    (x, fullProd g₁ (fun h => (Hy.S₀.nf.coord x h : ℕ))) ∈ s5M g₀ g₁ k t := by
  have hu := Hy.S₁.nf.uniq (Hy.S₀.nf.coord x)
  refine s5_mem_of_agree Hy.S₀ Hy.S₁ hp Hy.bot₀ Hy.bot₁ (fun h h1 h2 => ⟨h1, h2⟩) hx
    (s5_fullProd_mem Hy.S₁.mem fun h hh => s5_coord_below Hy.S₀ hp Hy.bot₀ hx h hh)
    (fun h _ _ => ?_)
  rw [hu]

theorem s5_partner' (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p) {k t : ℕ} {y : G₁}
    (hy : y ∈ lcs G₁ k) :
    (fullProd g₀ (fun h => (Hy.S₁.nf.coord y h : ℕ)), y) ∈ s5M g₀ g₁ k t := by
  have hu := Hy.S₀.nf.uniq (Hy.S₁.nf.coord y)
  refine s5_mem_of_agree Hy.S₀ Hy.S₁ hp Hy.bot₀ Hy.bot₁ (fun h h1 h2 => ⟨h1, h2⟩)
    (s5_fullProd_mem Hy.S₀.mem fun h hh => s5_coord_below Hy.S₁ hp Hy.bot₁ hy h hh) hy
    (fun h _ _ => ?_)
  rw [hu]

/-- Theorem 5.2(i), graph form: for `k ≤ t ≤ k + 1 + ξ`, a matched pair with one trivial entry
has its other entry in `γ_{t+1}`. -/
theorem s5_thm52_graph [Finite G₀] [Finite G₁] (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p) {k t : ℕ}
    (hkt : k ≤ t) (htk : t ≤ k + 1 + ξ) :
    (∀ y : G₁, ((1 : G₀), y) ∈ s5M g₀ g₁ k t → y ∈ lcs G₁ t) ∧
      ∀ x : G₀, (x, (1 : G₁)) ∈ s5M g₀ g₁ k t → x ∈ lcs G₀ t := by
  have hc := s5_card_M_le Hy hp htk
  rw [s5_card_N] at hc
  have h0 := s5_card_lcs_ge Hy.S₀ hp Hy.bot₀ hkt
  have h1 := s5_card_lcs_ge Hy.S₁ hp Hy.bot₁ hkt
  constructor
  · refine s5_graph_fst _ (lcs G₀ k) (lcs G₁ t) (fun x hx => ⟨_, s5_partner Hy hp hx⟩)
      (fun y hy => s5N_le_M _ _ (s5_mem_N.mpr ⟨Subgroup.one_mem _, hy⟩)) ?_
    calc Nat.card (s5M g₀ g₁ k t) ≤ _ := hc
      _ = (p ^ (∑ h ∈ Finset.univ.filter (fun h : SimsIdx c r => k ≤ h.1.val ∧ h.1.val < t),
          a h) * Nat.card (lcs G₀ t)) * Nat.card (lcs G₁ t) := by ring
      _ ≤ Nat.card (lcs G₀ k) * Nat.card (lcs G₁ t) := Nat.mul_le_mul_right _ h0
  · refine s5_graph_snd _ (lcs G₀ t) (lcs G₁ k) (fun y hy => ⟨_, s5_partner' Hy hp hy⟩)
      (fun x hx => s5N_le_M _ _ (s5_mem_N.mpr ⟨hx, Subgroup.one_mem _⟩)) ?_
    calc Nat.card (s5M g₀ g₁ k t) ≤ _ := hc
      _ = (p ^ (∑ h ∈ Finset.univ.filter (fun h : SimsIdx c r => k ≤ h.1.val ∧ h.1.val < t),
          a h) * Nat.card (lcs G₁ t)) * Nat.card (lcs G₀ t) := by ring
      _ ≤ Nat.card (lcs G₁ k) * Nat.card (lcs G₀ t) := Nat.mul_le_mul_right _ h1

/-- Theorem 5.2(i): for matched pairs `x, y`, `x⁰ ≡ y⁰ (mod γ_{t+1})` iff `x¹ ≡ y¹`. -/
theorem s5_graph_iff [Finite G₀] [Finite G₁] (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p) {k t : ℕ}
    (hkt : k ≤ t) (htk : t ≤ k + 1 + ξ) {x y : G₀ × G₁} (hx : x ∈ s5M g₀ g₁ k t)
    (hy : y ∈ s5M g₀ g₁ k t) : x.1⁻¹ * y.1 ∈ lcs G₀ t ↔ x.2⁻¹ * y.2 ∈ lcs G₁ t := by
  obtain ⟨gr1, gr2⟩ := s5_thm52_graph Hy hp hkt htk
  obtain ⟨z, hz⟩ : ∃ z, z = x⁻¹ * y := ⟨_, rfl⟩
  have hzm : z ∈ s5M g₀ g₁ k t := by
    rw [hz]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hx) hy
  have hz1 : x.1⁻¹ * y.1 = z.1 := by rw [hz]; rfl
  have hz2 : x.2⁻¹ * y.2 = z.2 := by rw [hz]; rfl
  rw [hz1, hz2]
  constructor
  · intro h
    have hn : (z.1⁻¹, (1 : G₁)) ∈ s5M g₀ g₁ k t :=
      s5N_le_M _ _ (s5_mem_N.mpr ⟨Subgroup.inv_mem _ h, Subgroup.one_mem _⟩)
    have h3 := Subgroup.mul_mem _ hn hzm
    have e : (z.1⁻¹, (1 : G₁)) * z = ((1 : G₀), z.2) :=
      Prod.ext (inv_mul_cancel z.1) (one_mul z.2)
    rw [e] at h3
    exact gr1 _ h3
  · intro h
    have hn : ((1 : G₀), z.2⁻¹) ∈ s5M g₀ g₁ k t :=
      s5N_le_M _ _ (s5_mem_N.mpr ⟨Subgroup.one_mem _, Subgroup.inv_mem _ h⟩)
    have h3 := Subgroup.mul_mem _ hn hzm
    have e : ((1 : G₀), z.2⁻¹) * z = (z.1, (1 : G₁)) :=
      Prod.ext (one_mul z.1) (inv_mul_cancel z.2)
    rw [e] at h3
    exact gr2 _ h3

/-- Theorem 5.2(i): the coordinate-preserving isomorphism
`φ_{k,t-1} : γ_{k+1}(G⁰)/γ_{t+1}(G⁰) ≅ γ_{k+1}(G¹)/γ_{t+1}(G¹)` (62), whose graph is `s5M k t`. -/
theorem s5_thm52_iso [Finite G₀] [Finite G₁] (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p) {k t : ℕ}
    (hkt : k ≤ t) (htk : t ≤ k + 1 + ξ) :
    ∃ φ : (lcs G₀ k ⧸ (lcs G₀ t).subgroupOf (lcs G₀ k)) ≃*
        (lcs G₁ k ⧸ (lcs G₁ t).subgroupOf (lcs G₁ k)),
      ∀ (x : lcs G₀ k) (y : lcs G₁ k), ((x : G₀), (y : G₁)) ∈ s5M g₀ g₁ k t →
        φ (QuotientGroup.mk x) = QuotientGroup.mk y := by
  have hle := s5M_le_prod (g₀ := g₀) (g₁ := g₁) hkt Hy.S₀.mem Hy.S₁.mem
  let ρ₀ : s5M g₀ g₁ k t →* lcs G₀ k :=
    MonoidHom.codRestrict ((MonoidHom.fst G₀ G₁).comp (s5M g₀ g₁ k t).subtype) (lcs G₀ k)
      (fun m => (Subgroup.mem_prod.mp (hle m.2)).1)
  let ρ₁ : s5M g₀ g₁ k t →* lcs G₁ k :=
    MonoidHom.codRestrict ((MonoidHom.snd G₀ G₁).comp (s5M g₀ g₁ k t).subtype) (lcs G₁ k)
      (fun m => (Subgroup.mem_prod.mp (hle m.2)).2)
  let ψ₀ := (QuotientGroup.mk' ((lcs G₀ t).subgroupOf (lcs G₀ k))).comp ρ₀
  let ψ₁ := (QuotientGroup.mk' ((lcs G₁ t).subgroupOf (lcs G₁ k))).comp ρ₁
  have hs₀ : Function.Surjective ψ₀ := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨⟨_, s5_partner Hy hp (t := t) x.2⟩, rfl⟩
  have hs₁ : Function.Surjective ψ₁ := by
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨⟨_, s5_partner' Hy hp (t := t) y.2⟩, rfl⟩
  have hker : ψ₀.ker = ψ₁.ker := by
    ext m
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    show (QuotientGroup.mk (ρ₀ m) : lcs G₀ k ⧸ (lcs G₀ t).subgroupOf (lcs G₀ k)) = 1 ↔
      (QuotientGroup.mk (ρ₁ m) : lcs G₁ k ⧸ (lcs G₁ t).subgroupOf (lcs G₁ k)) = 1
    rw [QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
      Subgroup.mem_subgroupOf]
    have h := s5_graph_iff Hy hp hkt htk (Subgroup.one_mem _) m.2
    simp only [Prod.fst_one, Prod.snd_one, inv_one, one_mul] at h
    exact h
  refine ⟨(QuotientGroup.quotientKerEquivOfSurjective ψ₀ hs₀).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ₁ hs₁)), fun x y hxy => ?_⟩
  have h0 : ψ₀ ⟨((x : G₀), (y : G₁)), hxy⟩ = QuotientGroup.mk x := rfl
  have h1 : ψ₁ ⟨((x : G₀), (y : G₁)), hxy⟩ = QuotientGroup.mk y := rfl
  have h2 : (QuotientGroup.quotientKerEquivOfSurjective ψ₀ hs₀).symm (QuotientGroup.mk x) =
      QuotientGroup.mk ⟨((x : G₀), (y : G₁)), hxy⟩ := by
    rw [MulEquiv.symm_apply_eq, ← h0]
    rfl
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, h2, ← h1]
  rfl

/-- Theorem 5.2(i), coordinate preservation: the pair of Sims words with the same coordinates
(supported on layers `≥ k`) is matched. -/
theorem s5_thm52_coord (Hy : S5Hyp p a g₀ g₁ ξ) {k t : ℕ} (e : SimsIdx c r → ℕ)
    (he : ∀ h : SimsIdx c r, h.1.val < k → e h = 0) :
    (fullProd g₀ e, fullProd g₁ e) ∈ s5M g₀ g₁ k t := by
  refine s5_pairFull_mem Hy.S₀.mem Hy.S₁.mem e fun h hne => ?_
  by_cases h1 : h.1.val < k
  · exact absurd (he h h1) hne
  · by_cases h2 : h.1.val < t
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr (by omega)

/-- Theorem 5.2(ii) (63): conjugation by corresponding Sims generators (of any weight) preserves
the matched pairs. -/
theorem s5_thm52_conj (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p) {k t : ℕ} (htk : t ≤ k + 1 + ξ)
    (h₀ : SimsIdx c r) {x : G₀ × G₁} (hx : x ∈ s5M g₀ g₁ k t) :
    s5Pair g₀ g₁ h₀ * x * (s5Pair g₀ g₁ h₀)⁻¹ ∈ s5M g₀ g₁ k t :=
  s5_conj_mem Hy hp (P := fun h => k ≤ h.1.val ∧ h.1.val < t) (t := t) h₀
    (fun h' hh' h h1 h2 => ⟨by have := hh'.1; omega, h2⟩)
    (fun h' hh' => by have := hh'.1; omega) x hx

/-- (60) as membership: `(x⁰, x¹) ∈ s5M k t` iff both lie in `γ_{k+1}` and their Sims
coordinates agree on the layers `k ≤ n < t`. -/
theorem s5_mem_M_iff [Finite G₀] [Finite G₁] (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p) {k t : ℕ}
    (hkt : k ≤ t) (htk : t ≤ k + 1 + ξ) (x₀ : G₀) (x₁ : G₁) :
    (x₀, x₁) ∈ s5M g₀ g₁ k t ↔ x₀ ∈ lcs G₀ k ∧ x₁ ∈ lcs G₁ k ∧
      ∀ h : SimsIdx c r, k ≤ h.1.val → h.1.val < t →
        (Hy.S₀.nf.coord x₀ h : ℕ) = Hy.S₁.nf.coord x₁ h := by
  constructor
  · intro hx
    have hm := Subgroup.mem_prod.mp (s5M_le_prod hkt Hy.S₀.mem Hy.S₁.mem hx)
    refine ⟨hm.1, hm.2, fun h h1 h2 => ?_⟩
    have hw := s5_partner Hy hp (t := t) hm.1
    have hz : (fullProd g₁ (fun h => (Hy.S₀.nf.coord x₀ h : ℕ)))⁻¹ * x₁ ∈ lcs G₁ t :=
      (s5_graph_iff Hy hp hkt htk hw hx).mp (by
        show x₀⁻¹ * x₀ ∈ lcs G₀ t
        rw [inv_mul_cancel]
        exact Subgroup.one_mem _)
    have e : x₁ = fullProd g₁ (fun h => (Hy.S₀.nf.coord x₀ h : ℕ)) *
        ((fullProd g₁ (fun h => (Hy.S₀.nf.coord x₀ h : ℕ)))⁻¹ * x₁) := by group
    have hu := Hy.S₁.nf.uniq (Hy.S₀.nf.coord x₀)
    rw [e, s5_coord_mul_deep Hy.S₁ hp Hy.bot₁ _ hz h h2, hu]
  · rintro ⟨h0, h1, h2⟩
    exact s5_mem_of_agree Hy.S₀ Hy.S₁ hp Hy.bot₀ Hy.bot₁ (fun h h1 h2 => ⟨h1, h2⟩) h0 h1 h2

/-- The paper's matched pairs (60) are the members of `F_i = s5F ξ i`. -/
theorem mem_s5F_iff [Finite G₀] [Finite G₁] (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p) (i : ℕ)
    (x₀ : G₀) (x₁ : G₁) :
    (x₀, x₁) ∈ s5F g₀ g₁ ξ i ↔ s5Matched Hy.S₀ Hy.S₁ ξ i x₀ x₁ :=
  s5_mem_M_iff Hy hp (k := i) (t := i + ξ) (by omega) (by omega) x₀ x₁

/-- Proposition 5.3, products. -/
theorem s5_prop53_mul [Finite G₀] [Finite G₁] (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p) {i : ℕ}
    {x₀ y₀ : G₀} {x₁ y₁ : G₁} (hx : s5Matched Hy.S₀ Hy.S₁ ξ i x₀ x₁)
    (hy : s5Matched Hy.S₀ Hy.S₁ ξ i y₀ y₁) : s5Matched Hy.S₀ Hy.S₁ ξ i (x₀ * y₀) (x₁ * y₁) := by
  rw [← mem_s5F_iff Hy hp] at hx hy ⊢
  exact Subgroup.mul_mem _ hx hy

/-- Proposition 5.3, inverses. -/
theorem s5_prop53_inv [Finite G₀] [Finite G₁] (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p) {i : ℕ}
    {x₀ : G₀} {x₁ : G₁} (hx : s5Matched Hy.S₀ Hy.S₁ ξ i x₀ x₁) :
    s5Matched Hy.S₀ Hy.S₁ ξ i x₀⁻¹ x₁⁻¹ := by
  rw [← mem_s5F_iff Hy hp] at hx ⊢
  exact Subgroup.inv_mem _ hx

/-- `F_{i+1} ≤ F_i`. -/
theorem s5F_anti (Hy : S5Hyp p a g₀ g₁ ξ) (i : ℕ) : s5F g₀ g₁ ξ (i + 1) ≤ s5F g₀ g₁ ξ i := by
  unfold s5F
  rw [show i + 1 + ξ = i + ξ + 1 by omega]
  exact (s5M_succ_le Hy.S₀.mem Hy.S₁.mem).trans (s5M_mono_k (Nat.le_succ i))

theorem s5F_antitone (Hy : S5Hyp p a g₀ g₁ ξ) {i j : ℕ} (hij : i ≤ j) :
    s5F g₀ g₁ ξ j ≤ s5F g₀ g₁ ξ i :=
  antitone_nat_of_succ_le (s5F_anti Hy) hij

/-- `F_i = 1` for `i ≥ c` (0-based; the paper's `F_i = 1` for `i ≥ c + 1`). -/
theorem s5F_bot (Hy : S5Hyp p a g₀ g₁ ξ) {i : ℕ} (hi : c ≤ i) : s5F g₀ g₁ ξ i = ⊥ := by
  refine le_bot_iff.mp (s5M_le (fun h h1 _ => absurd h1 (by have := h.1.isLt; omega))
    (fun x hx => ?_))
  have h1 := s5_mem_N.mp hx
  have e0 : lcs G₀ (i + ξ) = ⊥ := by
    rw [eq_bot_iff, ← Hy.bot₀]
    exact lcs_antitone (by omega)
  have e1 : lcs G₁ (i + ξ) = ⊥ := by
    rw [eq_bot_iff, ← Hy.bot₁]
    exact lcs_antitone (by omega)
  rw [e0] at h1
  rw [e1] at h1
  rw [Subgroup.mem_bot]
  exact Prod.ext (Subgroup.mem_bot.mp h1.1) (Subgroup.mem_bot.mp h1.2)

/-- Every `F_j` normalises `F_n`. -/
theorem s5F_le_Nz [Finite G₀] [Finite G₁] (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p)
    (j n : ℕ) : s5F g₀ g₁ ξ j ≤ s5Nz (s5F g₀ g₁ ξ n) := by
  refine s5M_le (fun h _ _ => s5_mem_Nz.mpr fun x hx =>
    s5_thm52_conj Hy hp (k := n) (t := n + ξ) (by omega) h hx)
    (fun y hy => s5_mem_Nz.mpr fun x hx => ?_)
  have e : y * x * y⁻¹ = ⁅y, x⁆ * x := by
    simp only [commutatorElement_def]
    group
  rw [e]
  refine Subgroup.mul_mem _ (s5N_le_M (g₀ := g₀) (g₁ := g₁) n (n + ξ) ?_) hx
  refine s5_comm_N (α := j + ξ) (β := n) (by omega) ?_
    (s5M_le_prod (k := n) (t := n + ξ) (by omega) Hy.S₀.mem Hy.S₁.mem hx)
  exact Subgroup.mem_prod.mpr (s5_mem_N.mp hy)

/-- Proposition 5.4: `⁅F_a, F_b⁆ ≤ F_{a+b+1}` (0-based; the paper's `[F_i, F_j] ≤ F_{i+j}`). -/
theorem s5_prop54 [Finite G₀] [Finite G₁] (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p) (α β : ℕ) :
    ⁅s5F g₀ g₁ ξ α, s5F g₀ g₁ ξ β⁆ ≤ s5F g₀ g₁ ξ (α + β + 1) := by
  have hNA := s5F_le_Nz Hy hp α (α + β + 1)
  have hNB := s5F_le_Nz Hy hp β (α + β + 1)
  -- `T y` : the `x` normalising `F_{α+β+1}` with `⁅x, y⁆ ∈ F_{α+β+1}`
  let T : G₀ × G₁ → Subgroup (G₀ × G₁) := fun y =>
    { carrier := {x | x ∈ s5Nz (s5F g₀ g₁ ξ (α + β + 1)) ∧
        ⁅x, y⁆ ∈ s5F g₀ g₁ ξ (α + β + 1)}
      one_mem' := ⟨Subgroup.one_mem _, by simp⟩
      mul_mem' := by
        rintro x1 x2 ⟨hx1, hc1⟩ ⟨hx2, hc2⟩
        refine ⟨Subgroup.mul_mem _ hx1 hx2, ?_⟩
        have e : ⁅x1 * x2, y⁆ = x1 * ⁅x2, y⁆ * x1⁻¹ * ⁅x1, y⁆ := by
          simp only [commutatorElement_def]
          group
        rw [e]
        exact Subgroup.mul_mem _ (s5_mem_Nz.mp hx1 _ hc2) hc1
      inv_mem' := by
        rintro x ⟨hx, hc⟩
        refine ⟨Subgroup.inv_mem _ hx, ?_⟩
        have e : ⁅x⁻¹, y⁆ = x⁻¹ * ⁅x, y⁆⁻¹ * x⁻¹⁻¹ := by
          simp only [commutatorElement_def]
          group
        rw [e]
        exact s5_mem_Nz.mp (Subgroup.inv_mem _ hx) _ (Subgroup.inv_mem _ hc) }
  have hT : ∀ x y, x ∈ T y ↔ x ∈ s5Nz (s5F g₀ g₁ ξ (α + β + 1)) ∧
      ⁅x, y⁆ ∈ s5F g₀ g₁ ξ (α + β + 1) := fun _ _ => Iff.rfl
  let U : G₀ × G₁ → Subgroup (G₀ × G₁) := fun x =>
    { carrier := {y | y ∈ s5Nz (s5F g₀ g₁ ξ (α + β + 1)) ∧
        ⁅x, y⁆ ∈ s5F g₀ g₁ ξ (α + β + 1)}
      one_mem' := ⟨Subgroup.one_mem _, by simp⟩
      mul_mem' := by
        rintro y1 y2 ⟨hy1, hc1⟩ ⟨hy2, hc2⟩
        refine ⟨Subgroup.mul_mem _ hy1 hy2, ?_⟩
        have e : ⁅x, y1 * y2⁆ = ⁅x, y1⁆ * (y1 * ⁅x, y2⁆ * y1⁻¹) := by
          simp only [commutatorElement_def]
          group
        rw [e]
        exact Subgroup.mul_mem _ hc1 (s5_mem_Nz.mp hy1 _ hc2)
      inv_mem' := by
        rintro y ⟨hy, hc⟩
        refine ⟨Subgroup.inv_mem _ hy, ?_⟩
        have e : ⁅x, y⁻¹⁆ = y⁻¹ * ⁅x, y⁆⁻¹ * y⁻¹⁻¹ := by
          simp only [commutatorElement_def]
          group
        rw [e]
        exact s5_mem_Nz.mp (Subgroup.inv_mem _ hy) _ (Subgroup.inv_mem _ hc) }
  have hU : ∀ x y, y ∈ U x ↔ y ∈ s5Nz (s5F g₀ g₁ ξ (α + β + 1)) ∧
      ⁅x, y⁆ ∈ s5F g₀ g₁ ξ (α + β + 1) := fun _ _ => Iff.rfl
  have hprodA := s5M_le_prod (g₀ := g₀) (g₁ := g₁) (k := α) (t := α + ξ) (by omega)
    Hy.S₀.mem Hy.S₁.mem
  have hprodB := s5M_le_prod (g₀ := g₀) (g₁ := g₁) (k := β) (t := β + ξ) (by omega)
    Hy.S₀.mem Hy.S₁.mem
  -- stage 1: `⁅x, y⁆ ∈ F_{α+β+1}` for `x ∈ F_α` and `y` a generator of `F_β`
  have stage1 : ∀ y : G₀ × G₁, ((∃ h' : SimsIdx c r, β ≤ h'.1.val ∧ h'.1.val < β + ξ ∧
      s5Pair g₀ g₁ h' = y) ∨ y ∈ s5N G₀ G₁ (β + ξ)) → s5F g₀ g₁ ξ α ≤ T y := by
    intro y hy
    refine s5M_le (fun h h1 h2 => (hT _ _).2 ⟨hNA (s5Pair_mem_M h1 h2), ?_⟩)
      (fun x hx => (hT _ _).2 ⟨hNA (s5N_le_M _ _ hx), ?_⟩)
    · rcases hy with ⟨h', hh1, hh2, rfl⟩ | hy
      · rw [s5_comm_pair]
        exact s5_mem_of_agree Hy.S₀ Hy.S₁ hp Hy.bot₀ Hy.bot₁
          (P := fun h => α + β + 1 ≤ h.1.val ∧ h.1.val < α + β + 1 + ξ)
          (k := h.1.val + h'.1.val + 1) (t := α + β + 1 + ξ) (fun h'' j1 j2 => ⟨by omega, j2⟩)
          (commElem_mem_lcs_add (Hy.S₀.mem h) (Hy.S₀.mem h'))
          (commElem_mem_lcs_add (Hy.S₁.mem h) (Hy.S₁.mem h'))
          (fun h'' j1 j2 => Hy.comm h h' h''.1 j1 (by omega) h''.2)
      · refine s5N_le_M _ _ (s5_comm_N (α := α) (β := β + ξ) (by omega) ?_
          (Subgroup.mem_prod.mpr (s5_mem_N.mp hy)))
        exact hprodA (s5Pair_mem_M h1 h2)
    · refine s5N_le_M _ _ (s5_comm_N (α := α + ξ) (β := β) (by omega)
        (Subgroup.mem_prod.mpr (s5_mem_N.mp hx)) ?_)
      rcases hy with ⟨h', hh1, hh2, rfl⟩ | hy
      · exact hprodB (s5Pair_mem_M hh1 hh2)
      · exact hprodB (s5N_le_M _ _ hy)
  -- stage 2
  have stage2 : ∀ x ∈ s5F g₀ g₁ ξ α, s5F g₀ g₁ ξ β ≤ U x := by
    intro x hx
    refine s5M_le (fun h h1 h2 => (hU _ _).2 ⟨hNB (s5Pair_mem_M h1 h2), ?_⟩)
      (fun y hy => (hU _ _).2 ⟨hNB (s5N_le_M _ _ hy), ?_⟩)
    · exact ((hT _ _).1 (stage1 _ (Or.inl ⟨h, h1, h2, rfl⟩) hx)).2
    · exact ((hT _ _).1 (stage1 _ (Or.inr hy) hx)).2
  rw [Subgroup.commutator_le]
  intro x hx y hy
  exact ((hU _ _).1 (stage2 x hx hy)).2

/-- Proposition 5.4, element form: commutators of matched pairs are matched. -/
theorem s5_prop54_matched [Finite G₀] [Finite G₁] (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p)
    {i j : ℕ} {x₀ y₀ : G₀} {x₁ y₁ : G₁} (hx : s5Matched Hy.S₀ Hy.S₁ ξ i x₀ x₁)
    (hy : s5Matched Hy.S₀ Hy.S₁ ξ j y₀ y₁) :
    s5Matched Hy.S₀ Hy.S₁ ξ (i + j + 1) ⁅x₀, y₀⁆ ⁅x₁, y₁⁆ := by
  rw [← mem_s5F_iff Hy hp] at hx hy ⊢
  have := s5_prop54 Hy hp i j (Subgroup.commutator_mem_commutator hx hy)
  rwa [s5_comm_pair] at this

/-- Section 5.2: `(F_i)` is an `N`-series of the group `F_0`. -/
theorem s5F_nseries [Finite G₀] [Finite G₁] (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p) :
    NSeries (fun i => (s5F g₀ g₁ ξ i).subgroupOf (s5F g₀ g₁ ξ 0)) where
  normal i := by
    constructor
    intro n hn g
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    have e : ((g * n * g⁻¹ : s5F g₀ g₁ ξ 0) : G₀ × G₁) =
        ⁅(g : G₀ × G₁), (n : G₀ × G₁)⁆ * (n : G₀ × G₁) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, commutatorElement_def]
      group
    rw [e]
    refine Subgroup.mul_mem _ ?_ hn
    have h1 := s5_prop54 Hy hp 0 i (Subgroup.commutator_mem_commutator g.2 hn)
    exact s5F_antitone Hy (by omega) h1
  succ_le i := fun x hx => by
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    exact s5F_anti Hy i hx
  comm_le α β := by
    rw [Subgroup.commutator_le]
    intro x hx y hy
    rw [Subgroup.mem_subgroupOf] at hx hy ⊢
    have e : ((⁅x, y⁆ : s5F g₀ g₁ ξ 0) : G₀ × G₁) = ⁅(x : G₀ × G₁), (y : G₀ × G₁)⁆ := by
      simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [e]
    exact s5_prop54 Hy hp α β (Subgroup.commutator_mem_commutator hx hy)

/-! The first possible difference `∂_{i,ξ}` (61). -/

/-- `∂(x⁰, x¹) = [w⁻¹ x¹] ∈ L¹_n`, `w` the Sims word in `G¹` with the coordinates of `x⁰`;
for a pair matched below excess `ξ` in degree `i` and `n = i + ξ` this is
`π_n(x¹) - π_n(x⁰)` under the identification (57) (`s5_dlt_coord`). -/
noncomputable def s5Dlt (g₁ : SimsIdx c r → G₁) (S₀ : SimsGenSet p a g₀) (n : ℕ) (x : G₀ × G₁) :
    GrL (lcs G₁) n :=
  grOf (lcs G₁) n ((fullProd g₁ (fun h => (S₀.nf.coord x.1 h : ℕ)))⁻¹ * x.2)

/-- Any partner matched through layer `n` computes `∂`. -/
theorem s5_dlt_witness [Finite G₀] [Finite G₁] (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p) {i : ℕ}
    {x : G₀ × G₁} (hx : x ∈ s5F g₀ g₁ ξ i) {w : G₁}
    (hw : (x.1, w) ∈ s5M g₀ g₁ i (i + ξ + 1)) :
    s5Dlt g₁ Hy.S₀ (i + ξ) x = grOf (lcs G₁) (i + ξ) (w⁻¹ * x.2) := by
  have hm := Subgroup.mem_prod.mp (s5M_le_prod (by omega) Hy.S₀.mem Hy.S₁.mem hx)
  have hw0 := s5_partner Hy hp (t := i + ξ + 1) hm.1
  have h1 : (fullProd g₁ (fun h => (Hy.S₀.nf.coord x.1 h : ℕ)))⁻¹ * w ∈ lcs G₁ (i + ξ + 1) :=
    (s5_graph_iff Hy hp (by omega) (by omega) hw0 hw).mp (by
      show x.1⁻¹ * x.1 ∈ _
      rw [inv_mul_cancel]
      exact Subgroup.one_mem _)
  have hwF : (x.1, w) ∈ s5F g₀ g₁ ξ i := s5M_succ_le Hy.S₀.mem Hy.S₁.mem hw
  have h2 := (s5_graph_iff Hy hp (k := i) (t := i + ξ) (by omega) (by omega) hwF hx).mp (by
    show x.1⁻¹ * x.1 ∈ _
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _)
  have h2' : w⁻¹ * x.2 ∈ lcs G₁ (i + ξ) := h2
  have e : (fullProd g₁ (fun h => (Hy.S₀.nf.coord x.1 h : ℕ)))⁻¹ * x.2 =
      ((fullProd g₁ (fun h => (Hy.S₀.nf.coord x.1 h : ℕ)))⁻¹ * w) * (w⁻¹ * x.2) := by group
  unfold s5Dlt
  rw [e, grOf_mul (lcs_antitone (Nat.le_succ _) h1) h2',
    grOf_of_mem_succ nseries_lcs h1, zero_add]

theorem s5_dlt_one [Finite G₀] [Finite G₁] (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p) (i : ℕ) :
    s5Dlt g₁ Hy.S₀ (i + ξ) (1 : G₀ × G₁) = 0 := by
  rw [s5_dlt_witness Hy hp (i := i) (Subgroup.one_mem _) (w := 1) (Subgroup.one_mem _)]
  simp [grOf_one]

/-- Proposition 5.3: `∂_{i,ξ}` is additive on `F_i`. -/
theorem s5_dlt_mul [Finite G₀] [Finite G₁] (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p) {i : ℕ}
    {x y : G₀ × G₁} (hx : x ∈ s5F g₀ g₁ ξ i) (hy : y ∈ s5F g₀ g₁ ξ i) :
    s5Dlt g₁ Hy.S₀ (i + ξ) (x * y) = s5Dlt g₁ Hy.S₀ (i + ξ) x + s5Dlt g₁ Hy.S₀ (i + ξ) y := by
  have hmx := Subgroup.mem_prod.mp (s5M_le_prod (by omega) Hy.S₀.mem Hy.S₁.mem hx)
  have hmy := Subgroup.mem_prod.mp (s5M_le_prod (by omega) Hy.S₀.mem Hy.S₁.mem hy)
  obtain ⟨wx, hwx⟩ : ∃ w, w = fullProd g₁ (fun h => (Hy.S₀.nf.coord x.1 h : ℕ)) := ⟨_, rfl⟩
  obtain ⟨wy, hwy⟩ : ∃ w, w = fullProd g₁ (fun h => (Hy.S₀.nf.coord y.1 h : ℕ)) := ⟨_, rfl⟩
  have hpx : (x.1, wx) ∈ s5M g₀ g₁ i (i + ξ + 1) := by
    rw [hwx]
    exact s5_partner Hy hp hmx.1
  have hpy : (y.1, wy) ∈ s5M g₀ g₁ i (i + ξ + 1) := by
    rw [hwy]
    exact s5_partner Hy hp hmy.1
  have hzx : wx⁻¹ * x.2 ∈ lcs G₁ (i + ξ) :=
    (s5_graph_iff Hy hp (k := i) (t := i + ξ) (by omega) (by omega)
      (s5M_succ_le Hy.S₀.mem Hy.S₁.mem hpx) hx).mp (by
        show x.1⁻¹ * x.1 ∈ _
        rw [inv_mul_cancel]
        exact Subgroup.one_mem _)
  have hzy : wy⁻¹ * y.2 ∈ lcs G₁ (i + ξ) :=
    (s5_graph_iff Hy hp (k := i) (t := i + ξ) (by omega) (by omega)
      (s5M_succ_le Hy.S₀.mem Hy.S₁.mem hpy) hy).mp (by
        show y.1⁻¹ * y.1 ∈ _
        rw [inv_mul_cancel]
        exact Subgroup.one_mem _)
  have hpxy : ((x * y).1, wx * wy) ∈ s5M g₀ g₁ i (i + ξ + 1) := by
    have := Subgroup.mul_mem _ hpx hpy
    exact this
  rw [s5_dlt_witness Hy hp (Subgroup.mul_mem _ hx hy) hpxy,
    s5_dlt_witness Hy hp hx hpx, s5_dlt_witness Hy hp hy hpy]
  have e : (wx * wy)⁻¹ * (x * y).2 = wy⁻¹ * (wx⁻¹ * x.2) * wy⁻¹⁻¹ * (wy⁻¹ * y.2) := by
    show (wx * wy)⁻¹ * (x.2 * y.2) = _
    group
  rw [e, grOf_mul (((nseries_lcs (G := G₁)).normal (i + ξ)).conj_mem _ hzx wy⁻¹) hzy,
    grOf_conj nseries_lcs (a := 0) hzx (mem_lcs_zero wy⁻¹)]

/-- Proposition 5.3: `∂_{i,ξ}` maps inverses to negatives. -/
theorem s5_dlt_inv [Finite G₀] [Finite G₁] (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p) {i : ℕ}
    {x : G₀ × G₁} (hx : x ∈ s5F g₀ g₁ ξ i) :
    s5Dlt g₁ Hy.S₀ (i + ξ) x⁻¹ = - s5Dlt g₁ Hy.S₀ (i + ξ) x := by
  have h := s5_dlt_mul Hy hp (Subgroup.inv_mem _ hx) hx
  rw [inv_mul_cancel, s5_dlt_one Hy hp i] at h
  exact (neg_eq_of_add_eq_zero_left h.symm).symm

/-- The kernel of `∂_{i,ξ}` consists of the pairs matched below excess `ξ + 1`. -/
theorem s5_dlt_eq_zero_iff [Finite G₀] [Finite G₁] (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p) {i : ℕ}
    {x : G₀ × G₁} (hx : x ∈ s5F g₀ g₁ ξ i) :
    s5Dlt g₁ Hy.S₀ (i + ξ) x = 0 ↔ x ∈ s5F g₀ g₁ (ξ + 1) i := by
  have hm := Subgroup.mem_prod.mp (s5M_le_prod (by omega) Hy.S₀.mem Hy.S₁.mem hx)
  have hp0 := s5_partner Hy hp (t := i + ξ + 1) hm.1
  have hz : (fullProd g₁ (fun h => (Hy.S₀.nf.coord x.1 h : ℕ)))⁻¹ * x.2 ∈ lcs G₁ (i + ξ) :=
    (s5_graph_iff Hy hp (k := i) (t := i + ξ) (by omega) (by omega)
      (s5M_succ_le Hy.S₀.mem Hy.S₁.mem hp0) hx).mp (by
        show x.1⁻¹ * x.1 ∈ _
        rw [inv_mul_cancel]
        exact Subgroup.one_mem _)
  unfold s5Dlt
  rw [grOf_eq_zero_iff nseries_lcs hz]
  unfold s5F
  rw [show i + (ξ + 1) = i + ξ + 1 by omega]
  constructor
  · intro h1
    have h2 : ((1 : G₀), (fullProd g₁ (fun h => (Hy.S₀.nf.coord x.1 h : ℕ)))⁻¹ * x.2) ∈
        s5M g₀ g₁ i (i + ξ + 1) := s5N_le_M _ _ (s5_mem_N.mpr ⟨Subgroup.one_mem _, h1⟩)
    have h3 := Subgroup.mul_mem _ hp0 h2
    convert h3 using 1
    ext
    · simp
    · simp
  · intro h1
    exact (s5_graph_iff Hy hp (by omega) (by omega) hp0 h1).mp (by
      show x.1⁻¹ * x.1 ∈ _
      rw [inv_mul_cancel]
      exact Subgroup.one_mem _)

/-- The first possible difference in Sims coordinates (61):
`∂_{i,ξ}(x⁰, x¹) = Σ_v (e¹(n, v) - e⁰(n, v)) ḡ_{n,v}` in `L_n = γ_{n+1}(G¹)/γ_{n+2}(G¹)`, `n = i + ξ`,
where `e⁰`, `e¹` are the Sims coordinates of `x⁰`, `x¹` (the identification (57) of `L_n` with the
coordinate group sends `π_n(x¹) - π_n(x⁰)` to this element). -/
theorem s5_dlt_coord [Finite G₀] [Finite G₁] (Hy : S5Hyp p a g₀ g₁ ξ) (hp : 0 < p) {i : ℕ}
    {x : G₀ × G₁} (hx : x ∈ s5F g₀ g₁ ξ i) (n : Fin c) (hn : (n : ℕ) = i + ξ) :
    s5Dlt g₁ Hy.S₀ (i + ξ) x =
      ∑ v : Fin (r n), (Hy.S₁.nf.coord x.2 ⟨n, v⟩ : ℕ) • grOf (lcs G₁) (i + ξ) (g₁ ⟨n, v⟩) -
      ∑ v : Fin (r n), (Hy.S₀.nf.coord x.1 ⟨n, v⟩ : ℕ) • grOf (lcs G₁) (i + ξ) (g₁ ⟨n, v⟩) := by
  obtain ⟨hx1, hx2, hag⟩ :=
    (s5_mem_M_iff Hy hp (k := i) (t := i + ξ) (by omega) (by omega) x.1 x.2).mp hx
  rw [← hn] at hag ⊢
  have hA : (fun h => if h.1.val < (n : ℕ) then (Hy.S₁.nf.coord x.2 h : ℕ) else 0) =
      fun h => if h.1.val < (n : ℕ) then (Hy.S₀.nf.coord x.1 h : ℕ) else 0 := by
    funext h
    by_cases h1 : h.1.val < (n : ℕ)
    · rw [if_pos h1, if_pos h1]
      by_cases h2 : i ≤ h.1.val
      · exact (hag h h2 h1).symm
      · rw [s5_coord_below Hy.S₀ hp Hy.bot₀ hx1 h (by omega),
          s5_coord_below Hy.S₁ hp Hy.bot₁ hx2 h (by omega)]
    · rw [if_neg h1, if_neg h1]
  have hx2' := s5_fullProd_split g₁ (fun h => (Hy.S₁.nf.coord x.2 h : ℕ)) n
  rw [s5_fullProd_coord Hy.S₁ Hy.bot₁, hA] at hx2'
  have hw' := s5_fullProd_split g₁ (fun h => (Hy.S₀.nf.coord x.1 h : ℕ)) n
  have hB2 : fullProd g₁ (fun h => if h.1.val < (n : ℕ) then 0 else (Hy.S₁.nf.coord x.2 h : ℕ)) ∈
      lcs G₁ n := s5_fullProd_mem Hy.S₁.mem fun h hh => if_pos hh
  have hBw : fullProd g₁ (fun h => if h.1.val < (n : ℕ) then 0 else (Hy.S₀.nf.coord x.1 h : ℕ)) ∈
      lcs G₁ n := s5_fullProd_mem Hy.S₁.mem fun h hh => if_pos hh
  have e : (fullProd g₁ (fun h => (Hy.S₀.nf.coord x.1 h : ℕ)))⁻¹ * x.2 =
      (fullProd g₁ (fun h => if h.1.val < (n : ℕ) then 0 else (Hy.S₀.nf.coord x.1 h : ℕ)))⁻¹ *
        fullProd g₁ (fun h => if h.1.val < (n : ℕ) then 0 else (Hy.S₁.nf.coord x.2 h : ℕ)) := by
    conv_lhs => rw [hw', hx2']
    group
  unfold s5Dlt
  rw [e, grOf_mul (Subgroup.inv_mem _ hBw) hB2, grOf_inv hBw, Hy.S₁.lf_grOf_coord n hB2,
    Hy.S₁.lf_grOf_coord n hBw]
  simp only [s5_coord_tail_at Hy.S₁ hp n]
  rw [neg_add_eq_sub]

end S5Pair

#print axioms s5_thm52_iso
#print axioms s5_prop54
#print axioms s5F_nseries
#print axioms s5_dlt_coord
#print axioms s5_dlt_mul
#print axioms s5_dlt_eq_zero_iff
#print axioms s5_thm52_conj


end OMA.SimsLite
