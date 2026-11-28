import Mathlib
-- MULT3 (Li-Qiao Prop 13.1-13.2, class 3, delta = 0): the H2Dev library closure in one file; comments
-- stripped, unused declarations pruned, local names shortened (Q*), Mathlib aliases (Z*), whitespace compacted.
open Subgroup renaming closure → ZA, subset_closure → ZD, closure_le → ZE, mem_sup_left → ZL, mem_sup_right → ZO, mem_top → ZQ, mem_subgroupOf → ZU, closure_mono → ZW, mem_comap → Ze, mem_map → Zp, card_mul_index → Zr, commutator_mem_commutator → Zu, commutator_le → YD, card_subgroup_dvd_card → YI, card_le_of_le → YK, zpowers → YZ, eq_of_le_of_card_ge → Yb, nilpotent_iff_lowerCentralSeries → Yl, one_mem → Yn, card_top → Yv, mul_mem → Yz, commutator_mono → XI, subgroupOfEquivOfLe → XO, card_eq_card_quotient_mul_card_subgroup → Xg, mem_zpowers → Xl, pow_mem → Xy, closure_univ → WJ, mem_bot → WX, index_comap_of_surjective → Wz, card_dvd_of_le → W2, list_prod_mem → W8, card_bot → VA, mul_mem_cancel_right → VN, mul_mem_sup → VO, mem_zpowers_iff → Vw, mem_map_of_mem → V8, comap_map_eq → UK, coe_subtype → UU, closure_eq → Ur, zpowers_le → Ut, index_ne_zero_of_finite → Te, relIndex_mul_index → SX, card_le_card_group → SZ, commutator_comm → S9, map_commutator → RG, subgroupOf_inj → RH, closure_empty → RU, closure_union → RY, rank_congr → PL, zpow_mem → PX, inv_mem → Pt, mem_sup → P6, mem_inf → P8
open Nat renaming card → ZB, mul_le_mul_right → Zi, pow_right_injective → Zj, prime_two → Zk, pow_le_pow_right → Zq, mul_le_mul → Zw, zero_le → Z4, card_le_card_of_injective → Z8, card_congr → YA, card_eq_fintype_card → YF, eq_of_mul_eq_mul_right → YS, card_le_card_of_surjective → YW, log → Yj, add_sub_cancel_left → Yk, eq_zero_or_pos → Ym, dvd_prime_pow → Yw, card_pos → XM, zero_add → XN, pow_le_pow_left → XT, lt_or_ge → XZ, le_succ → Xb, card_zmod → Xc, lt_succ_self → Xf, add_sub_cancel → Xh, pos_of_ne_zero → Xj, eq_of_mul_eq_mul_left → Xp, not_lt_zero → Xq, card_fin → Xv, card_fun → Xx, card_coe_set_eq → WB, mod_eq_of_lt → WD, pow_dvd_pow_iff_le_right → WS, Prime → WU, sInf_le → Wj, sInf_mem → Ww, card_prod → W3, div_add_mod → W7, cast_nonneg → VB, lt_succ_of_le → VK, add_sub_of_le → VL, div_lt_iff_lt_mul → VS, mod_lt → VT, le_add_right → VY, add_lt_add_left → Vk, mul_le_mul_left → Vm, cast_sub → Vt, sub_add_cancel → V5, lt_pow_succ_log_self → UJ, strong_induction_on → UL, cast_smul_eq_nsmul → Ue, sub_zero → Uh, choose_succ_succ' → U9, choose_one_right → TP, bijective_iff_surjective_and_card → Tf, add_le_add_left → Tk, add_zero → SY, le_induction → Sl, findGreatest → S6, sub_le → Ra, le_of_mul_le_mul_right → Rj, exists_eq_add_of_le → PV, cast_one → PY, zero_mul → Pk, findGreatest_spec → Pw, card_pi → OE, div_mul_cancel → OW, gcd_eq_gcd_ab → OZ, lt_succ_of_lt → Oa, card_zpowers → Os
open Additive renaming ofMul → ZC, toMul → ZK
open Set renaming range → ZF, Iio → ZJ, toFinite → Zb, ncard_eq_toFinset_card → YG, ncard_le_ncard_of_injOn → YL, ncard_le_ncard → YY, mem_Iio → Y5, ncard_empty → XH, ncard_coe_finset → Xw, InjOn → WT, range_comp → Wi, mem_singleton_iff → VR, mem_iUnion₂ → Vg, singleton_subset_iff → UH, mem_empty_iff_false → UN, mem_setOf_eq → UO, mem_insert_of_mem → U7, image_mono → TE, ncard_union_le → SG, mem_range_self → SH, ncard_image_le → SI, mem_singleton → SO, mk_mem_prod → RO, mem_insert → Rb, image_univ → Rg, univ → Rh, ncard_prod → Rq, mem_Ici → OC, ncard_singleton → OP, mem_insert_iff → OV, finite_range → Ow, image_empty → O0
open QuotientGroup renaming mk' → ZG, mk_surjective → Z1, mk → YC, mk'_surjective → YP, eq_one_iff → Yc, ker_mk' → Yd, mk'_apply → Yh, quotientKerEquivOfSurjective → Xt, eq → W5, mk_pow → VE
open Abelianization renaming of → ZH, lift → YV, ker_of → X4, hom_ext → SN
open Finset renaming mem_filter → ZI, range → ZR, univ → Za, mem_univ → Zd, mem_range → Zz, sum_congr → Z5, sum_le_sum → Z7, sum_const → Yt, mem_coe → Yx, card_univ → Y9, prod_pow_eq_pow_sum → XF, card_image_of_injective → XK, mem_product → XL, card_sdiff_add_card_eq_card → Xd, sum_filter → Xn, card_range → Xo, induction_on → Xz, mem_of_mem_erase → X5, mem_image → X6, mem_sdiff → X7, ne_of_mem_erase → WE, sum_add_distrib → WG, filter_eq_empty_iff → WZ, mem_erase → Wh, card_le_card → Ws, card_eq_sum_card_fiberwise → W9, coe_univ → Vc, range_orderEmbOfFin → Vi, coe_insert → V0, mem_image_of_mem → UB, exists_max_image → UC, mul_prod_erase → UR, card_image_le → Uv, prod_le_prod' → Uw, sum_eq_single → Uz, disjoint_left → U3, card_filter_add_card_filter_not → U4, sum_mul → U5, prod_congr → Tw, sum_insert → Ty, mem_sigma → SJ, coe_image → SM, card_pos → Sb, card_insert_eq_ite → RJ, set_biUnion_insert → RK, card_erase_of_mem → RQ, exists_min_image → Rd, sum_sub_distrib → R5, card_filter_le → R9, card_eq_zero → Pa, filter_congr → Pd, card_biUnion → Pe, finite_toSet → Ph, card_filter → Pz, Ico → P7, mem_insert → OD, card_sigma → OF, card_empty → OL, sum_apply → ON, sum_empty → OT, sum_comm → OX, mul_sum → Ob, mem_Ico → Oe, le_sup → Ot
open CategoryTheory renaming isIsomorphicSetoid → ZM
open Group renaming rank → ZP, IsNilpotent → XP, rank_spec → S5
open QuotientAddGroup renaming mk → ZS, mk_surjective → UZ, eq → O2, lift → O3, mk_zero → O4, mk_add → O5, mk_zsmul → O6
open Submodule renaming span → ZT, subset_span → Z6, span_le → YQ, finrank_sup_add_finrank_inf_eq → Yr, mem_top → XD, mem_map → Xi, zero_mem → X9, mem_bot → WL, mem_inf → WM, mem_map_of_mem → Wl, exists_isCompl → Wn, finrank_add_eq_of_isCompl → Wq, smul_mem → Ve, mem_sup → TQ, map_subtype_top → Se, map_eq_top_iff → S7, mem_sup_left → RM, finrank_le → Rk, map_span → PI, add_mem → PN, neg_mem → PO, map → OM
open List renaming ofFn → ZV, mem_ofFn' → XG, prod_eq_one → WC, map_ofFn → UE, ofFn_succ → TB, prod_cons → RV, ofFn_zero → RW, ofFn_injective → OH, prod_append → Oc, prod_ofFn → O1
open Finite renaming of_surjective → Zl, of_injective → YM, equivFin → WI, of_equiv → Sj
open Subtype renaming ext → Zm, val → Y4
open MonoidHom renaming mem_ker → Zn, flip_apply → YH, comp_apply → Y7, mul_apply → XE, eq_of_eqOn_dense → XU, map_closure → XV, mk' → Wm, mem_range → Uj, one_apply → Uk, fst → Sm, snd → Sz, comap_ker → Rw
open Multiplicative renaming ofAdd → Zo, toAdd → V9
open Function renaming Surjective → Zt, Injective → Zv, Bijective → TA, comp_def → TW
open Fintype renaming card → Zy, card_fin → Z3, card_coe → Wf, card_sigma → TK, sum_sigma → Tj, card_prod → Tm, ofFinite → SF, card_le_of_injective → SU, card_subtype → PH, card_pi → OQ
open IsPGroup renaming of_card → Z9
open Module renaming natCard_eq_pow_finrank → YO, Finite → Yy, finrank → WV, finBasisOfFinrankEq → Wa, finrank_fin_fun → VF
open Fin renaming ext → YU, sum_univ_eq_sum_range → XJ, lt_def → XQ, sum_univ_three → V7, succ_lt_succ_iff → TI, cast → TN, le_def → T8, val → SP, castLE → Rm, sum_univ_castSucc → Py, sum_univ_zero → Od, coe_castSucc → Ou, not_lt_zero → Oz
open Classical renaming choose_spec → Yp, choose → XR, epsilon_spec → RI, epsilon → PS
open Quotient renaming mk → Yq, sound → Sd
open DFunLike renaming coe_injective → Y0
open MulEquiv renaming symm_apply_apply → Y3, toGrpIso → TZ, ofBijective → Ry
open Pi renaming single → Y6, add_apply → Vz, basisFun → UG, single_apply → U8, smul_apply → SD, sub_apply → Sh, basisFun_apply → Ov
open Or renaming inl → XC, inr → XS
open SetLike renaming mem_coe → Xk, coe_injective → WR
open CategoryTheory.InducedCategory renaming isoMk → Xm
open Real renaming rpow_natCast → Xr, rpow_le_rpow_of_exponent_le → VJ, rpow_add → UF, rpow_sub → R6, logb → Oi
open LinearMap renaming ker → WH, mem_ker → WK, add_apply → Wg, smul_apply → Ro, mem_range → R7, range → P9, mk₂ → OO
open LinearEquiv renaming finrank_map_eq → VZ, range → Rz
open Prod renaming fst → Vd, ext → Vv, mk → SK, snd → P5
open AddCommGroup renaming zmodModule → Vh
open Iff renaming rfl → Vr
open SubgroupClass renaming coe_pow → V6
open Equiv renaming symm_apply_apply → UQ, range_eq_univ → TJ, ofBijective → T9, apply_symm_apply → R8
open And renaming intro → TY
open Subgroup.Normal renaming conj_mem → Tn
open Nat.Prime renaming coprime_iff_not_dvd → Tu
open Module.Free renaming of_divisionRing → Tv
open AddSubgroup renaming toZModSubmodule → Tx
open Set.Finite renaming mem_toFinset → S8
open Subgroup.NormalizerCondition renaming normal_of_coatom → RP
open OneMemClass renaming coe_one → RZ
open Composition renaming blocks → Ri
open AddMonoidHom renaming mk' → R4
open ZMod renaming natCast_zmod_val → PZ
open Sigma renaming mk → Pq
open RingHom renaming id_apply → OI
open Matrix renaming mulVec_add → OJ
open Int renaming emod_lt_of_pos → OU, emod_nonneg → Oy
alias YB:=le_sup_right
alias YJ:=le_rfl
alias YN:=map_mul
alias Yf:=map_commutatorElement
alias Yo:=eq_top_iff
alias Y8:=pow_pos
alias XB:=pow_zero
alias XX:=pow_add
alias X8:=pow_succ
alias WA:=map_inv
alias WO:=map_one
alias WP:=pow_mul
alias Wb:=commutator_def
alias Wd:=mul_right_cancel
alias Wr:=le_sup_left
alias Wt:=zpow_natCast
alias W0:=le_trans
alias W6:=one_mul
alias VG:=le_of_eq
alias Vf:=pow_succ'
alias Vq:=lt_of_le_of_lt
alias UA:=lt_trichotomy
alias Ud:=mul_one
alias Um:=lt_irrefl
alias Uq:=mul_assoc
alias U6:=lt_trans
alias TD:=eq_inv_of_mul_eq_one_left
alias TU:=finrank_top
alias TV:=le_refl
alias Tz:=zpow_mul
alias T7:=pow_card_eq_one'
alias Sa:=sup_le_sup_left
alias RA:=mul_inv_eq_one
alias RB:=pow_ne_zero
alias RD:=inv_mul_cancel_right
alias Rr:=map_list_prod
alias Ru:=coe_basisOfTopLeSpanOfCardEqFinrank
alias OY:=mul_pow
alias Oj:=zpow_add
alias Ol:=zpow_mem
alias Om:=inv_mul_cancel
alias Oo:=top_sup_eq
alias Oq:=add_dotProduct
alias Ox:=mul_le_mul_of_nonneg_left
namespace OMA.SimsLite
universe u v
section NF
variable {G:Type u} [Group G] {H:Type v} [Group H]
def nf:List G→(ℕ→ℕ)→G
  | [],_=>1
  | b::l,e=>nf l (λk=>e (k+1))*b^(e 0)
@[simp] lemma afI (e:ℕ→ℕ):nf ([]:List G) e=1:=rfl
@[simp] lemma afG (b:G) (l:List G) (e:ℕ→ℕ):
    nf (b::l) e=nf l (λk=>e (k+1))*b^(e 0):=rfl
end NF
section Suffix
variable {G:Type u} [Group G]
end Suffix
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section Comm
variable {D:Type u} [Group D]
abbrev lcs (D:Type u) [Group D] (n:ℕ):Subgroup D:=(⊤:Subgroup D).lowerCentralSeries n
lemma lcs_zero:lcs D 0=⊤:=rfl
lemma lcs_succ (n:ℕ):lcs D (n+1)=⁅lcs D n,⊤⁆:=rfl
lemma Mb (n:ℕ):lcs D (n+1)=⁅(⊤:Subgroup D),lcs D n⁆:=by rw[lcs_succ,S9]
lemma bC {a b:ℕ} (h:a≤b):lcs D b≤lcs D a:=
  Subgroup.lowerCentralSeries_antitone (⊤:Subgroup D) h
lemma a9 {n:ℕ} {x:D} (hx:x∈lcs D n) (g:D):
    ⁅x,g⁆∈lcs D (n+1):=by
 rw[lcs_succ]
 exact Zu hx (ZQ g)
lemma bF {n:ℕ} (g:D) {x:D} (hx:x∈lcs D n):
    ⁅g,x⁆∈lcs D (n+1):=by
 rw[Mb]
 exact Zu (ZQ g) hx
def zn (N:Subgroup D) [N.Normal] (x:D):Subgroup D where
  carrier :={g | ⁅x,g⁆∈N}
  one_mem':=by show ⁅x,(1:D)⁆∈N;rw[commutatorElement_one_right];exact N.one_mem
  mul_mem':=by
    intro g h hg hh;show ⁅x,g*h⁆∈N
    have e:⁅x,g*h⁆=⁅x,g⁆*(g*⁅x,h⁆*g⁻¹):=by simp only[commutatorElement_def];group
    rw[e];exact N.mul_mem hg (‹N.Normal›.conj_mem _ hh g)
  inv_mem':=by
    intro g hg;show ⁅x,g⁻¹⁆∈N
    have e:⁅x,g⁻¹⁆=g⁻¹*⁅x,g⁆⁻¹*g⁻¹⁻¹:=by simp only[commutatorElement_def];group
    rw[e];exact ‹N.Normal›.conj_mem _ (N.inv_mem hg) g⁻¹
lemma nD {N:Subgroup D} [N.Normal] {x g:D}:g∈zn N x↔⁅x,g⁆∈N:=Vr
lemma cO {N:Subgroup D} {x g:D} (h:⁅x,g⁆∈N):⁅g,x⁆∈N:=by rw[← commutatorElement_inv];exact N.inv_mem h
lemma je {N:Subgroup D} [N.Normal] {A B:Set D}
    (h:∀ a∈A,∀ b∈B,⁅a,b⁆∈N):
    ⁅ZA A,ZA B⁆≤N:=by
 have hB:∀ a∈A,ZA B≤zn N a:=λa ha=>
   (ZE (zn N a)).mpr λb hb=>h a ha b hb
 rw[YD]
 intro x hx y hy
 have hA:ZA A≤zn N y:=
   (ZE (zn N y)).mpr λa ha=>cO (hB a ha hy)
 exact cO (hA hx)
lemma eo {K:Subgroup D} {n:ℕ} (h1:lcs D (n+1)≤K) (h2:K≤lcs D n):
    K.Normal:=by
 constructor
 intro k hk g
 have e:g*k*g⁻¹=⁅g,k⁆*k:=by simp only[commutatorElement_def];group
 rw[e]
 exact K.mul_mem (h1 (bF g (h2 hk))) hk
lemma q9 {K:Subgroup D} (h1:lcs D 1≤K):K.Normal:=
  eo (n:=0) h1 le_top
lemma uu (N:Subgroup D) [N.Normal] {A B C:Subgroup D}
    (h1:⁅⁅B,C⁆,A⁆≤N) (h2:⁅⁅C,A⁆,B⁆≤N):⁅⁅A,B⁆,C⁆≤N:=by
 have key:∀ X Y Z:Subgroup D,⁅⁅X,Y⁆,Z⁆≤N↔
     ⁅⁅X.map (ZG N),Y.map (ZG N)⁆,
       Z.map (ZG N)⁆=⊥:=by
  intro X Y Z
  rw [← RG, ← RG,Subgroup.map_eq_bot_iff,
    Yd]
 rw[key]at h1 h2⊢
 exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2
lemma zF:∀ (b a:ℕ),⁅lcs D a,lcs D b⁆≤lcs D (a+b+1)
  | 0,a=>by rw[lcs_zero, ← lcs_succ]
  | b +1,a=>by
    rw[lcs_succ b,S9]
    have h1:⁅⁅(⊤:Subgroup D),lcs D a⁆,lcs D b⁆≤lcs D (a+(b+1)+1):=by rw[← Mb];have:=zF b (a+1);rwa[show a+1+b+1=a+(b+1)+1 by omega]at this
    have h2:⁅⁅lcs D a,lcs D b⁆,(⊤:Subgroup D)⁆≤lcs D (a+(b+1)+1):=by
     rw[show a+(b+1)+1=a+b+1+1 by omega,lcs_succ]
     exact XI (zF b a) YJ
    exact uu _ h1 h2
lemma d8 {a b:ℕ} {x y:D} (hx:x∈lcs D a) (hy:y∈lcs D b):
    ⁅x,y⁆∈lcs D (a+b+1):=
  zF b a (Zu hx hy)
lemma jS (x y z:D):⁅x,y *z⁆=⁅x,y⁆*⁅y,⁅x,z⁆⁆*⁅x,z⁆:=by simp only[commutatorElement_def];group
lemma g6 (x y z:D):⁅y *z,x⁆=⁅y,⁅z,x⁆⁆*⁅z,x⁆*⁅y,x⁆:=by simp only[commutatorElement_def];group
lemma x7 {W:Subgroup D} (hW:lcs D 2≤W) {x y z:D} (hxz:⁅x,z⁆∈W):
    ⁅x,y *z⁆∈W↔⁅x,y⁆∈W:=by
 have h3:⁅y,⁅x,z⁆⁆∈W:=
   hW (bF y (bF (n:=0) x (ZQ z)))
 rw [jS,VN W hxz,
   VN W h3]
lemma Ak {W:Subgroup D} (hW:lcs D 2≤W) {x y z:D} (hyx:⁅y,x⁆∈W):
    ⁅y *z,x⁆∈W↔⁅z,x⁆∈W:=by
 have h3:⁅y,⁅z,x⁆⁆∈W:=
   hW (bF y (bF (n:=0) z (ZQ x)))
 rw [g6,VN W hyx,
   Subgroup.mul_mem_cancel_left W h3]
end Comm
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section Code
abbrev Shape (m:ℕ):Type:=
  (Fin m→Fin (m+1))×(Fin m→Option (Option (Fin m×Fin m)))×
    (Fin m→Option (Fin m))×(Fin m→Fin m)
variable {m:ℕ}
def Shape.lv (s:Shape m) (i:Fin m):ℕ:=s.1 i
def Shape.df (s:Shape m) (i:Fin m):Option (Option (Fin m×Fin m)):=s.2.1 i
def Shape.cidx (s:Shape m) (i:Fin m):Option (Fin m):=s.2.2.1 i
def Shape.st (s:Shape m) (i:Fin m):ℕ:=s.2.2.2 i
noncomputable def Shape.abd (s:Shape m):ℕ:=ZB {i:Fin m//(s.cidx i).isSome}
structure Shape.Valid (s:Shape m):Prop where
  mono:∀ i j:Fin m,i≤j→s.lv i≤ s.lv j
  free:∀ i,s.df i=none→s.lv i=0
  pow:∀ i,s.df i=some none→∃ h:0< i.val,
    s.lv ⟨i.val - 1,Vq (Ra _ _) i.isLt⟩=s.lv i∧(s.lv i=1→s.st i=s.st ⟨i.val - 1,Vq (Ra _ _) i.isLt⟩)
  comm : ∀ i a b,s.df i=some (some (a,b))→
    a < i∧b< i∧(s.cidx b).isSome∧s.lv i=s.lv a+1∧
      (s.lv i=1→∃ ka kb:Fin m,s.cidx a=some ka∧s.cidx b=some kb∧ka<kb∧
        kb.val=s.st i)
  core:∀ i (k:Fin m),s.cidx i=some k→s.df i=none∧k.val<s.abd
  aeD:∀ i j (k:Fin m),s.cidx i=some k→s.cidx j=some k→i=j
  steps:∀ β,1≤β→β<s.abd→∃ i,s.lv i=1∧s.st i=β
  afy:∀ i,s.lv i=1→1≤ s.st i∧s.st i<s.abd
def Shape.ae0 (s:Shape m):Fin 4×Fin m×Fin m×Fin m→Prop
  | (κ,i,k,j)=>
    (κ.val=0∧k=i∧i<j)∨
    (κ.val=1∧s.lv i=0∧s.lv k=0∧i<k∧1≤ s.lv j)∨
    (κ.val=2∧s.lv i=1∧(∃ c:Fin m,s.cidx k=some c∧c.val≤ s.st i)∧2≤ s.lv j)∨
    (κ.val=3∧2≤ s.lv i∧(s.cidx k).isSome∧s.lv i+1≤ s.lv j)
def Shape.Idx (s:Shape m):Type:={q:Fin 4×Fin m×Fin m×Fin m//s.ae0 q}
instance (s:Shape m):Finite s.Idx:=Subtype.finite
def Code (p m:ℕ):Type:=Σ s:{s:Shape m//s.Valid},(s.1.Idx→Fin p)
instance (p m:ℕ):Finite (Code p m):=by unfold Code;infer_instance
end Code
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section Lie
variable {D:Type u} [Group D]
abbrev i6 (E:ℕ→ Set D) (l:ℕ):Subgroup D:=ZA (E l)⊔lcs D (l+1)
lemma jE {E:ℕ→ Set D} {l:ℕ} {x:D} (h:x∈lcs D (l+1)):
    x∈i6 E l:=
  ZO h
lemma ada {E:ℕ→ Set D} (KO:∀ w,1≤w→ZA (E w)≤lcs D w)
    {l:ℕ} (hl:1≤l):i6 E l≤lcs D l:=
  sup_le (KO l hl) (bC (Xb l))
lemma Q4 {E:ℕ→ Set D} (KO:∀ w,1≤w→ZA (E w)≤lcs D w)
    {l:ℕ} (hl:1≤l):(i6 E l).Normal:=
  eo (n:=l) YB (ada KO hl)
lemma kN {N:Subgroup D} [N.Normal] {S:Set D} {L:Subgroup D} {g:D}
    (hS:∀ x∈S,⁅x,g⁆∈N) (hL:∀ x∈L,⁅x,g⁆∈N):
    ∀ x∈ZA S⊔L,⁅x,g⁆∈N:=by
 have cT:ZA S⊔L≤zn N g:=
   sup_le ((ZE (zn N g)).mpr λy hy=>nD.mpr (cO (hS y hy)))
     λy hy=>nD.mpr (cO (hL y hy))
 intro x hx
 exact cO (nD.mp (cT hx))
lemma u7 {N:Subgroup D} [N.Normal] {S:Set D} {L:Subgroup D} {x:D}
    (hS:∀ g∈S,⁅x,g⁆∈N) (hL:∀ g∈L,⁅x,g⁆∈N):
    ∀ g∈ZA S⊔L,⁅x,g⁆∈N:=λg hg=>
  cO (kN (N:=N) (S:=S) (L:=L) (g:=x)
    (λy hy=>cO (hS y hy)) (λy hy=>cO (hL y hy)) g hg)
lemma s7 {N:Subgroup D} [N.Normal] {K:Subgroup D} {S:Set D}
    (h:∀ x∈K,∀ s∈S,⁅x,s⁆∈N):⁅K,ZA S⁆≤N:=by
 have h':=je (N:=N) (A:=(K:Set D)) (B:=S)
   (λx hx s hs=>h x (Xk.mp hx) s hs)
 rwa[Ur]at h'
lemma vk (N K K':Subgroup D) [N.Normal] [K.Normal] [K'.Normal] {a b c:D}
    (hbc:⁅b,c⁆∈K) (hKa:∀ z∈K,⁅z,a⁆∈N) (hca:⁅c,a⁆∈K')
    (aeP:∀ z∈K',⁅z,b⁆∈N):⁅⁅a,b⁆,c⁆∈N:=by
 have hBC:⁅ZA ({b}:Set D),ZA ({c}:Set D)⁆≤K:=
   je λx hx y hy=>by rw[VR]at hx hy;rw[hx,hy];exact hbc
 have hCA:⁅ZA ({c}:Set D),ZA ({a}:Set D)⁆≤K':=
   je λx hx y hy=>by rw[VR]at hx hy;rw[hx,hy];exact hca
 have h1:⁅⁅ZA ({b}:Set D),ZA ({c}:Set D)⁆,
     ZA ({a}:Set D)⁆≤N:=
   (XI hBC YJ).trans (s7 λz hz s hs=>by
     rw[VR]at hs;rw[hs]
     exact hKa z hz)
 have h2:⁅⁅ZA ({c}:Set D),ZA ({a}:Set D)⁆,
     ZA ({b}:Set D)⁆≤N:=
   (XI hCA YJ).trans (s7 λz hz s hs=>by
     rw[VR]at hs;rw[hs]
     exact aeP z hz)
 have h3:=uu N h1 h2
 exact h3 (Zu
   (Zu (ZD (SO a))
     (ZD (SO b)))
   (ZD (SO c)))
lemma Qn (t:ℕ) (u:ℕ→D) (P:Set (ℕ×ℕ)) (E:ℕ→ Set D)
    (Gv:E 1=(λab:ℕ×ℕ=> ⁅u ab.1,u ab.2⁆) '' P)
    (lU:∀ w,1≤w→∀ x∈E (w+1),∃ y∈ZA (E w),∃ b<t,x =⁅y,u b⁆):
    ∀ w,1≤w→ZA (E w)≤lcs D w:=by
  intro w hw
  induction w,hw using Sl with
  | base=>
    refine (ZE (lcs D 1)).mpr ?_
    intro x hx
    rw[Gv]at hx
    obtain ⟨ab, -,rfl⟩:=hx
    exact a9 (n:=0) (ZQ (u ab.1)) (u ab.2)
  | succ w hw ih=>
    refine (ZE (lcs D (w+1))).mpr ?_
    intro x hx
    obtain ⟨y,hy,b, -,rfl⟩:=lU w hw x hx
    exact a9 (ih hy) (u b)
lemma LW (t:ℕ) (u:ℕ→D) (H1:Set D) (P:Set (ℕ×ℕ)) (E:ℕ→ Set D)
    (hP:∀ ab∈P,ab.1<ab.2∧ab.2<t)
    (Gv:E 1=(λab:ℕ×ℕ=> ⁅u ab.1,u ab.2⁆) '' P)
    (lU:∀ w,1≤w→∀ x∈E (w+1),∃ y∈ZA (E w),∃ b<t,x =⁅y,u b⁆)
    (Bp:ZA H1⊔lcs D 1=⊤)
    (hH1:∀ x∈H1,∀ y∈H1,⁅x,y⁆∈ZA (E 1)⊔lcs D 2)
    (hH2:∀ ab∈P,∀ k≤ab.2,⁅⁅u ab.1,u ab.2⁆,u k⁆∈ZA (E 2)⊔lcs D 3)
    (hH3:∀ w,2≤w→∀ x∈E w,∀ k<t,
      ⁅x,u k⁆∈ZA (E (w+1))⊔lcs D (w+2)):
    ∀ w,1≤w→lcs D w≤ZA (E w)⊔lcs D (w+1):=by
  have KO:=Qn t u P E Gv lU
  have FQ:∀ l,1≤l→(i6 E l).Normal:=λl hl=>Q4 KO hl
  have l9:∀ a b:D,⁅a,b⁆∈lcs D 1:=λa b=>
    a9 (n:=0) (ZQ a) b
  have hg:∀ g:D,g∈ZA H1⊔lcs D 1:=λg=>by rw[Bp];exact ZQ g
  have C5:lcs D 1≤ i6 E 1:=by
   have:=FQ 1 YJ;rw[show lcs D 1=⁅(⊤:Subgroup D),⊤⁆ from lcs_succ 0,YD]
   intro x _ g _;refine kN ?_ ?_ x (hg x)
   · intro y hy
     refine u7 ?_ ?_ g (hg g)
     · intro h hh
       exact hH1 y hy h hh
     · intro h hh
       exact jE (bF y hh)
   · intro y hy
     exact jE (a9 hy g)
  have hB1 :∀ k,k<t→∀ x∈i6 E 1,⁅x,u k⁆∈i6 E 2:=by
   have:=FQ 1 YJ;have:=FQ 2 (by omega)
   intro k;induction k using UL with
   | _ k ih =>
     intro hk
     refine kN ?_ ?_
     · intro z hz
       rw[Gv]at hz
       obtain ⟨ab,hab,rfl⟩:=hz
       obtain ⟨aeG,adu⟩:=hP ab hab
       show ⁅⁅u ab.1,u ab.2⁆,u k⁆∈i6 E 2
       by_cases hkb:k≤ab.2
       · exact hH2 ab hab k hkb
       · exact vk (i6 E 2) (i6 E 1) (i6 E 1) (a:=u ab.1) (b:=u ab.2) (c:=u k)
           (C5 (l9 _ _)) (ih ab.1 (by omega) (by omega)) (C5 (l9 _ _))
           (ih ab.2 (by omega) (by omega))
     · intro z hz
       exact jE (a9 hz (u k))
  have hB:∀ l,1≤l→∀ k,k<t→∀ x∈i6 E l,⁅x,u k⁆∈i6 E (l+1):=by
   intro l hl k hk;rcases XZ l 2 with h | h
   · have JR:l=1:=by omega
     subst JR
     exact hB1 k hk
   · have:=FQ (l+1) (by omega)
     refine kN ?_ ?_
     · intro z hz
       exact hH3 l h z hz k hk
     · intro z hz
       exact jE (a9 hz (u k))
  have adI:∀ l,1≤l→(∀ x∈E l,∀ h∈H1,⁅x,h⁆∈i6 E (l+1))→
      ∀ x∈i6 E l,∀ g:D,⁅x,g⁆∈i6 E (l+1):=by
   intro l hl d6 x hx g
   have:=FQ (l+1) (by omega)
   refine kN ?_ ?_ x hx
   · intro y hy
     refine u7 ?_ ?_ g (hg g)
     · intro h hh
       exact d6 y hy h hh
     · intro h hh
       exact jE (d8 (KO l hl (ZD hy)) hh)
   · intro y hy
     exact jE (a9 hy g)
  have hA :∀ l,1≤l→∀ x∈i6 E l,∀ g:D,⁅x,g⁆∈i6 E (l+1):=by
   intro l hl;induction l,hl using Sl with
   | base=>
     refine adI 1 YJ ?_
     have:=FQ 1 YJ
     have:=FQ 2 (by omega)
     intro x hx h _
     rw[Gv]at hx
     obtain ⟨ab,hab,rfl⟩:=hx
     obtain ⟨aeG,adu⟩:=hP ab hab
     exact vk (i6 E 2) (i6 E 1) (i6 E 1) (a:=u ab.1) (b:=u ab.2) (c:=h)
       (C5 (l9 _ _)) (hB 1 YJ ab.1 (by omega)) (C5 (l9 _ _)) (hB 1 YJ ab.2 adu)
   | succ j hj ih=>
     refine adI (j+1) (by omega) ?_
     have:=FQ 1 YJ
     have:=FQ (j+1) (by omega)
     have:=FQ (j+1+1) (by omega)
     intro x hx h _
     obtain ⟨y,hy,bi,hbi,rfl⟩:=lU j hj x hx
     have hyM:y∈i6 E j:=ZL hy
     have hyl:y∈lcs D j:=KO j hj hy
     have h5b:∀ z∈i6 E 1,⁅z,y⁆∈i6 E (j+1+1):=by
      refine kN ?_ ?_
      · intro z hz
        rw[Gv]at hz
        obtain ⟨cd,hcd,rfl⟩:=hz
        obtain ⟨afQ,adf⟩:=hP cd hcd
        exact vk (i6 E (j+1+1)) (i6 E (j+1)) (i6 E (j+1))
          (a:=u cd.1) (b:=u cd.2) (c:=y)
          (cO (hB j hj cd.2 adf y hyM)) (hB (j+1) (by omega) cd.1 (by omega))
          (hB j hj cd.1 (by omega) y hyM) (hB (j+1) (by omega) cd.2 adf)
      · intro z hz
        exact jE (bC (by omega) (d8 hz hyl))
     exact vk (i6 E (j+1+1)) (i6 E 1) (i6 E (j+1)) (a:=y) (b:=u bi) (c:=h)
       (C5 (l9 _ _)) h5b (cO (ih y hyM h)) (hB (j+1) (by omega) bi hbi)
  have Cv:∀ l,1≤l→lcs D l≤ i6 E l:=by
   intro l hl;induction l,hl using Sl with
   | base=>exact C5
   | succ j hj ih=>
     rw[lcs_succ,YD]
     intro x hx g _
     exact hA j hj x (ih hx) g
  exact Cv
lemma KT (t:ℕ) (u:ℕ→D) (H1:Set D) (P:Set (ℕ×ℕ)) (E:ℕ→ Set D)
    (hP:∀ ab∈P,ab.1<ab.2∧ab.2<t)
    (Gv:E 1=(λab:ℕ×ℕ=> ⁅u ab.1,u ab.2⁆) '' P)
    (lU:∀ w,1≤w→∀ x∈E (w+1),∃ y∈ZA (E w),∃ b<t,x =⁅y,u b⁆)
    (Bp:ZA H1⊔lcs D 1=⊤)
    (hH1:∀ x∈H1,∀ y∈H1,⁅x,y⁆∈ZA (E 1)⊔lcs D 2)
    (hH2:∀ ab∈P,∀ k≤ab.2,⁅⁅u ab.1,u ab.2⁆,u k⁆∈ZA (E 2)⊔lcs D 3)
    (hH3:∀ w,2≤w→∀ x∈E w,∀ k<t,
      ⁅x,u k⁆∈ZA (E (w+1))⊔lcs D (w+2))
    (N:ℕ) (hN:lcs D N=⊥):
    ∀ w,1≤w→lcs D w≤ZA (⋃ v∈Set.Ici w,E v):=by
  have hL:=LW t u H1 P E hP Gv lU Bp hH1 hH2 hH3
  have key:∀ d w,1≤w→N≤w+d→
      lcs D w≤ZA (⋃ v∈Set.Ici w,E v):=by
   intro d
   induction d with
   | zero=>
     intro w _ hw
     calc lcs D w≤lcs D N:=bC (by omega)
       _=⊥:=hN
       _≤_:=bot_le
   | succ d ih=>
     intro w hw hwd
     have h1:=ih (w+1) (by omega) (by omega)
     refine (hL w hw).trans (sup_le ?_ (h1.trans ?_))
     · exact ZW (Set.subset_biUnion_of_mem (u:=E) (OC.mpr YJ))
     · refine ZW (Set.biUnion_subset_biUnion_left ?_)
       intro v hv
       rw[OC]at hv⊢
       omega
  intro w hw
  exact key N w hw (by omega)
end Lie
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section StrictStmt
variable {G:Type u} [Group G]
def Wk (u:ℕ→G) (k:ℕ):Subgroup G:=
  ZA {x | ∃ a b,a<b∧b<k∧x =⁅u a,u b⁆}⊔lcs G 2
def FU (u:ℕ→G) (t:ℕ):Prop:=∀ k,2≤k→k≤t→ Wk u (k - 1)≠Wk u k
lemma FU.s9 {u:ℕ→G} {t:ℕ} (h:FU u t) {k:ℕ} (hk:1≤k)
    (qV:k+1≤t):Wk u k≠Wk u (k+1):=by
 have:=h (k+1) (by omega) qV
 rw[Xh]at this
 exact this
end StrictStmt
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section RigidityAux
lemma Lb {m:ℕ} {C:Fin m→Prop}
    (h:∀ i:Fin m,(∀ j:Fin m,j.val< i.val→ C j)→ C i):∀ i,C i:=by
 have key:∀ n,∀ i:Fin m,i.val=n→ C i:=by
  intro n;induction n using UL with
  | _ n ih=>
    intro i hi
    exact h i (λj hj=>ih j.val (by omega) j rfl)
 exact λi=>key _ i rfl
variable {D:Type u} [Group D]
end RigidityAux
section Diag
variable {G G':Type u} [Group G] [Group G'] {m:ℕ}
abbrev diagSub (X:Fin m→G) (X':Fin m→G'):Subgroup (G×G'):=
  ZA (ZF λi=> (X i,X' i))
def jG (X:Fin m→G) (X':Fin m→G') (i:Fin m):diagSub X X':=
  ⟨(X i,X' i),ZD ⟨i,rfl⟩⟩
def qQ (X:Fin m→G) (X':Fin m→G'):diagSub X X'→*G:=
  (Sm G G').comp (diagSub X X').subtype
def qI (X:Fin m→G) (X':Fin m→G'):diagSub X X'→*G':=
  (Sz G G').comp (diagSub X X').subtype
lemma pG (X:Fin m→G) (X':Fin m→G') (i:Fin m):
    qQ X X' (jG X X' i)=X i:=rfl
lemma p9 (X:Fin m→G) (X':Fin m→G') (i:Fin m):
    qI X X' (jG X X' i)=X' i:=rfl
lemma Qy (X:Fin m→G) (X':Fin m→G') {x y:diagSub X X'}
    (h1:qQ X X' x =qQ X X' y) (h2:qI X X' x =qI X X' y):x =y:=
  Zm (Vv h1 h2)
lemma Ja (X:Fin m→G) (X':Fin m→G'):
    ZA (ZF (jG X X'))=⊤:=by
 have afw:ZF (jG X X')=
     ((↑):diagSub X X'→G×G') ⁻¹' (ZF λi=> (X i,X' i)):=by
   ext x
   constructor
   · rintro ⟨i,rfl⟩
     exact Set.mem_preimage.mpr ⟨i,rfl⟩
   · rintro ⟨i,hi⟩
     exact ⟨i,Zm hi⟩
 rw[afw]
 exact Subgroup.closure_closure_coe_preimage
lemma NG (X:Fin m→G) (X':Fin m→G')
    (hX:ZA (ZF X)=⊤):Zt (qQ X X'):=by
 intro y
 have hy:y∈(diagSub X X').map (Sm G G'):=by
  rw[XV, ← Wi];have hr :(⇑(Sm G G')∘λi=> (X i,X' i))=X:=rfl
  rw[hr,hX];exact ZQ y
 obtain ⟨z,hz,rfl⟩:=Zp.mp hy
 exact ⟨⟨z,hz⟩,rfl⟩
lemma Qk (X:Fin m→G) (X':Fin m→G')
    (hX:ZA (ZF X')=⊤):Zt (qI X X'):=by
 intro y
 have hy:y∈(diagSub X X').map (Sz G G'):=by
  rw[XV, ← Wi];have hr :(⇑(Sz G G')∘λi=> (X i,X' i))=X':=rfl
  rw[hr,hX];exact ZQ y
 obtain ⟨z,hz,rfl⟩:=Zp.mp hy
 exact ⟨⟨z,hz⟩,rfl⟩
end Diag
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section CoreFlag
variable {G:Type u} [Group G]
def d5 (N:Subgroup G) (u:ℕ→G) (k:ℕ):Subgroup G:=
  ZA {x | ∃ a b,a<b∧b<k∧x =⁅u a,u b⁆}⊔N
def cW (N:Subgroup G) (u:ℕ→G) (t:ℕ):Prop:=
  ∀ k,2≤k→k≤t→d5 N u (k - 1)≠d5 N u k
lemma kO (N:Subgroup G) (u:ℕ→G) (k:ℕ):N≤d5 N u k:=by unfold d5;exact YB
lemma gO (N:Subgroup G) (u:ℕ→G) {a b k:ℕ} (hab:a<b) (pL:b<k):
    ⁅u a,u b⁆∈d5 N u k:=by
 unfold d5
 exact ZL (ZD ⟨a,b,hab,pL,rfl⟩)
lemma q7 (N:Subgroup G) {u:ℕ→G} {k:ℕ} {H:Subgroup G} (h3:N≤H)
    (h:∀ a b,a<b→ b<k→⁅u a,u b⁆∈H):d5 N u k≤H:=by
 unfold d5
 refine sup_le ?_ h3
 rw[ZE]
 rintro _ ⟨a,b,hab,pL,rfl⟩
 exact h a b hab pL
lemma Cr (N:Subgroup G) (u:ℕ→G) {k l:ℕ} (hkl:k≤l):
    d5 N u k≤d5 N u l:=
  q7 N (kO N u l) λa b hab pL=>gO N u hab (by omega)
lemma tK (N:Subgroup G) (Ec:N≤lcs G 1) (u:ℕ→G) (k:ℕ):
    d5 N u k≤lcs G 1:=
  q7 N Ec λa b _ _=>a9 (n:=0) (ZQ (u a)) (u b)
lemma aaV (N:Subgroup G) (Jb:lcs G 2≤N) (Ec:N≤lcs G 1) (u:ℕ→G)
    (k:ℕ):(d5 N u k).Normal:=
  eo (n:=1) (Jb.trans (kO N u k)) (tK N Ec u k)
lemma DO (N:Subgroup G) {u v:ℕ→G} {k:ℕ} (h:∀ i<k,u i=v i):
    d5 N u k≤d5 N v k:=
  q7 N (kO N v k) λa b hab pL=>by
    rw[h a (by omega),h b pL]
    exact gO N v hab pL
lemma Mt (N:Subgroup G) {u v:ℕ→G} {k:ℕ} (h:∀ i<k,u i=v i):
    d5 N u k=d5 N v k:=
  le_antisymm (DO N h) (DO N λi hi=> (h i hi).symm)
lemma zP (N:Subgroup G) {u:ℕ→G} {k:ℕ} (h:∀ a<k,⁅u a,u k⁆∈d5 N u k):
    d5 N u (k+1)≤d5 N u k:=by
 refine q7 N (kO N u k) ?_
 intro a b hab pL
 by_cases hb:b<k
 · exact gO N u hab hb
 · rw[show b=k by omega]
   exact h a (by omega)
lemma wP (N:Subgroup G) {u:ℕ→G} {k:ℕ}
    (h:d5 N u k≠d5 N u (k+1)):∃ a<k,⁅u a,u k⁆∉d5 N u k:=by
 by_contra hc
 apply h
 refine le_antisymm (Cr N u (show k≤k+1 by omega)) (zP N ?_)
 intro a ha
 by_contra hn
 exact hc ⟨a,ha,hn⟩
lemma Q5 (N:Subgroup G) (v:ℕ→G) (t:ℕ):
    d5 N v t≤⁅ZA (v '' ZJ t),ZA (v '' ZJ t)⁆⊔N:=
  q7 N YB λa b hab hbt=>
    ZL (Zu
      (ZD ⟨a,Y5.mpr (by omega),rfl⟩)
      (ZD ⟨b,Y5.mpr hbt,rfl⟩))
lemma r6 (N:Subgroup G) {u:ℕ→G} {t:ℕ}
    (h:∀ k,1≤k→k+1≤t→d5 N u k≠d5 N u (k+1)):cW N u t:=by
 intro k hk qV
 obtain ⟨j,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
 rw[Xh]
 exact h j (by omega) qV
lemma cW.s9 {N:Subgroup G} {u:ℕ→G} {t:ℕ} (h:cW N u t) {k:ℕ}
    (hk:1≤k) (qV:k+1≤t):d5 N u k≠d5 N u (k+1):=by
 have:=h (k+1) (by omega) qV
 rw[Xh]at this
 exact this
lemma Fk (N:Subgroup G) (u:ℕ→G):cW N u 0:=by intro k hk qV;omega
lemma qg {A B:Subgroup G} {z:G} (hB:z∈B) (hA:z∉A):A≠B:=by rintro rfl;exact hA hB
lemma Q1 (N:Subgroup G) {u:ℕ→G} {x y:G} (e0:u 0=x) (e1:u 1=y)
    (Bl:⁅x,y⁆∉N):cW N u 2:=by
 apply r6
 intro k hk qV
 rw[show k=1 by omega]
 have hm:⁅u 0,u 1⁆∈d5 N u (1+1):=gO N u (by norm_num) (by norm_num)
 have h1:d5 N u 1≤N:=q7 N YJ λa b hab hb=>by exfalso;omega
 rw[e0,e1]at hm
 exact qg hm λh=>Bl (h1 h)
lemma Lr (N:Subgroup G) {u u':ℕ→G} {t a:ℕ} {v:G}
    (hu:cW N u t) (ha:a<t)
    (e1:∀ i<t,u' i=u i) (e2:u' t=v) (hv:⁅u a,v⁆∉d5 N u t):
    cW N u' (t+1):=by
 have hW:∀ k≤t,d5 N u' k=d5 N u k:=λk hk=>
   Mt N λi hi=>e1 i (by omega)
 apply r6
 intro k hk qV
 rcases XZ k t with afx | afx
 · rw[hW k (by omega),hW (k+1) (by omega)]
   exact hu.s9 hk (by omega)
 · rw[show k=t by omega,hW t YJ]
   have hm:⁅u' a,u' t⁆∈d5 N u' (t+1):=gO N u' ha (by omega)
   rw[e1 a ha,e2]at hm
   exact qg hm hv
lemma HW (N:Subgroup G) {u u':ℕ→G} {s:ℕ} {w y:G}
    (hu:cW N u (s+1))
    (hcw:∀ a<s,⁅u a,w⁆∈d5 N u (s+1))
    (e1:∀ i<s,u' i=u i) (e2:u' s=w) (e3:u' (s+1)=y)
    (Gk:∃ a<s,⁅u a,w⁆∉d5 N u s) (KM:⁅w,y⁆∉d5 N u (s+1)):
    cW N u' (s+1+1):=by
 have hW:∀ k≤ s,d5 N u' k=d5 N u k:=λk hk=>
   Mt N λi hi=>e1 i (by omega)
 have cT:d5 N u' (s+1)≤d5 N u (s+1):=by
  refine q7 N (kO N u (s+1)) ?_;intro a b hab hb;by_cases LR:b<s
  · rw[e1 a (by omega),e1 b LR]
    exact gO N u hab (by omega)
  · rw[show b=s by omega,e1 a (by omega),e2]
    exact hcw a (by omega)
 apply r6
 intro k hk qV
 by_cases CX:k<s
 · rw[hW k (by omega),hW (k+1) (by omega)]
   exact hu.s9 hk (by omega)
 · by_cases kW:k=s
   · rw[kW]
     obtain ⟨a,ha,wZ⟩:=Gk
     have hm:⁅u' a,u' s⁆∈d5 N u' (s+1):=gO N u' ha (by omega)
     rw[e1 a ha,e2]at hm
     rw[hW s YJ]
     exact qg hm wZ
   · rw [show k=s+1 by omega]
     have hm:⁅u' s,u' (s+1)⁆∈d5 N u' (s+1+1):=
       gO N u' (by omega) (by omega)
     rw[e2,e3]at hm
     exact qg hm λh=>KM (cT h)
lemma AN (N:Subgroup G) (hN:lcs G 2≤N) {H:Subgroup G} {u:ℕ→G} {t:ℕ}
    (ht:2≤t) (hu:cW N u t) (Eo:∀ i<t,u i∈H) {x y:G}
    (hx:x∈H) (hy:y∈H) (Bl:⁅x,y⁆∉d5 N u t):
    ∃ u':ℕ→G,cW N u' (t+1)∧∀ i<t+1,u' i∈H:=by
 by_cases hc:∃ a<t,∃ v∈H,⁅u a,v⁆∉d5 N u t
 · obtain ⟨a,ha,v,hv,hav⟩:=hc
   refine ⟨λi=>if i<t then u i else v,?_,?_⟩
   · refine Lr N (u':=λi=>if i<t then u i else v) hu ha ?_ ?_ hav
     · intro i hi
       exact if_pos hi
     · show (if t<t then u t else v)=v
       exact if_neg (Um t)
   · intro i hi
     show (if i<t then u i else v)∈H
     by_cases h:i<t
     · rw[if_pos h]
       exact Eo i h
     · rw[if_neg h]
       exact hv
 · have hc':∀ a<t,∀ v∈H,⁅u a,v⁆∈d5 N u t:=λa ha v hv=>by by_contra hn;exact hc ⟨a,ha,v,hv,hn⟩
   obtain ⟨s,rfl⟩:∃ s,t=s+1:=⟨t - 1,by omega⟩
   obtain ⟨a0,Qe,acj⟩:=
     wP N (hu.s9 (k:=s) (by omega) YJ)
   have hw:∃ w∈H,(∃ a<s,⁅u a,w⁆∉d5 N u s)∧⁅w,y⁆∉d5 N u (s+1):=by
    by_cases p8:∃ a<s,⁅u a,x⁆∉d5 N u s
    · exact ⟨x,hx,p8,Bl⟩
    · refine ⟨u s*x,H.mul_mem (Eo s (by omega)) hx,⟨a0,Qe,?_⟩,?_⟩
      · have hax:⁅u a0,x⁆∈d5 N u s:=by by_contra hn;exact p8 ⟨a0,Qe,hn⟩
        rw[x7 (hN.trans (kO N u s)) hax]
        exact acj
      · rw[Ak (hN.trans (kO N u (s+1))) (hc' s (by omega) y hy)]
        exact Bl
   obtain ⟨w,hwH,Gk,KM⟩:=hw
   refine ⟨λi=>if i<s then u i else if i=s then w else y,?_,?_⟩
   · refine HW N (u':=λi=>if i<s then u i else if i=s then w else y)
       hu (λa ha=>hc' a (by omega) w hwH) ?_ ?_ ?_ Gk KM
     · intro i hi
       exact if_pos hi
     · show (if s<s then u s else if s=s then w else y)=w
       rw[if_neg (Um s),if_pos rfl]
     · show (if s+1<s then u (s+1) else if s+1=s then w else y)=y
       rw[if_neg (show ¬ (s+1<s) by omega),if_neg (show ¬ (s+1=s) by omega)]
   · intro i hi
     show (if i<s then u i else if i=s then w else y)∈H
     by_cases h1:i<s
     · rw[if_pos h1]
       exact Eo i (by omega)
     · rw [if_neg h1]
       by_cases h2:i=s
       · rw[if_pos h2]
         exact hwH
       · rw[if_neg h2]
         exact hy
lemma CQ (N M:Subgroup G) (Jb:lcs G 2≤N) (Ec:N≤lcs G 1)
    (hMN:∀ g m:G,m∈M→⁅g,m⁆∈N) (u:ℕ→G) (t:ℕ) (h:cW N u t)
    (ht:2≤t):∀ k<t,u k∉ZA (u '' ZJ k)⊔M:=by
 intro k hk cQ
 rcases Ym k with C4 | C4
 · subst C4
   have cT:ZA (u '' ZJ 0)⊔M≤M:=by refine sup_le ?_ YJ;rw[ZE];rintro _ ⟨i,hi,rfl⟩;exact absurd (Y5.mp hi) (Xq i)
   have h0:u 0∈M:= cT cQ
   refine h.s9 (k:=1) YJ (by omega)
     (le_antisymm (Cr N u (show 1≤1+1 by omega)) (zP N ?_))
   intro a ha
   obtain rfl:a=0:=by omega
   exact kO N u 1 (cO (hMN (u 1) (u 0) h0))
 · haveI :=aaV N Jb Ec u k
   refine h.s9 (k:=k) (by omega) (by omega)
     (le_antisymm (Cr N u (show k≤k+1 by omega)) (zP N ?_))
   intro a ha
   have cT:ZA (u '' ZJ k)⊔M≤zn (d5 N u k) (u a):=by
    refine sup_le ?_ ?_
    · rw [ZE]
      rintro _ ⟨b,hb,rfl⟩
      rw[Xk,nD]
      rcases UA a b with hab | hab | hab
      · exact gO N u hab (Y5.mp hb)
      · rw[hab,commutatorElement_self]
        exact (d5 N u k).one_mem
      · exact cO (gO N u hab ha)
    · intro z hz
      exact nD.mpr (kO N u k (hMN (u a) z hz))
   exact nD.mp (cT cQ)
lemma Nm (a b k k':G):a*k*(b*k')=a*b*(b⁻¹*k*b⁻¹⁻¹*k'):=by group
lemma N9 (a k:G):(a*k)⁻¹=a⁻¹*(a*k⁻¹*a⁻¹):=by group
def adA (K:Subgroup G) [hK:K.Normal] (x:G):Subgroup G where
  carrier :={g | ∃ e:ℤ,∃ k∈K,g=x^e *k}
  one_mem':=by show ∃ e:ℤ,∃ k∈K,(1:G)=x^e *k;exact ⟨0,1,K.one_mem,by simp⟩
  mul_mem':=by
    rintro _ _ ⟨e,k,hk,rfl⟩ ⟨f,k',kW,rfl⟩;show ∃ e':ℤ,∃ k''∈K,x^e *k*(x^f*k')=x^e'*k''
    refine ⟨e+f,(x^f)⁻¹*k*(x^f)⁻¹⁻¹*k',
      K.mul_mem (hK.conj_mem k hk _) kW,?_⟩
    rw[Oj];exact Nm _ _ _ _
  inv_mem':=by rintro _ ⟨e,k,hk,rfl⟩;show ∃ e':ℤ,∃ k''∈K,(x^e *k)⁻¹=x^e'*k'';refine ⟨-e,x^e *k⁻¹*(x^e)⁻¹,hK.conj_mem _ (K.inv_mem hk) _,?_⟩;rw[zpow_neg];exact N9 _ _
lemma IT {K:Subgroup G} [K.Normal] {x g:G}:
    g∈adA K x↔∃ e:ℤ,∃ k∈K,g=x^e *k:=Vr
lemma zK {K:Subgroup G} [K.Normal] {x:G} {p:ℕ} (hp:0<p)
    (hx:x^p∈K) {g:G} (hg:g∈K⊔YZ x):
    ∃ e:ℕ,e<p∧∃ k∈K,g=x^e *k:=by
 have cT:K⊔YZ x≤adA K x:=by
  refine sup_le (λk hk=>IT.mpr ⟨0,k,hk,by simp⟩) ?_
  rw[Ut];exact IT.mpr ⟨1,1,K.one_mem,by simp⟩
 obtain ⟨e,k,hk,rfl⟩:=IT.mp (cT hg)
 have hp':(0:ℤ)<p:=by exact_mod_cast hp
 obtain ⟨r,hr⟩:=Int.eq_ofNat_of_zero_le (Oy e hp'.ne')
 have hrp:r<p:=by have:= OU e hp';rw[hr]at this;exact_mod_cast this
 refine ⟨r,hrp,(x^p)^(e/(p:ℤ))*k,K.mul_mem (Ol hx _) hk,?_⟩
 have he:e=(r :ℤ)+(p:ℤ)*(e/(p:ℤ)):=by rw[← hr];have:=Int.emod_add_mul_ediv e (p:ℤ);linarith
 calc x^e *k=x^((r :ℤ)+(p:ℤ)*(e/(p:ℤ)))*k:=by rw[← he]
   _=x^r*((x^p)^(e/(p:ℤ))*k):=by rw[Oj,Tz,Wt,Wt,Uq]
variable [Finite G]
lemma sI {K:Subgroup G} [K.Normal] {x:G} {p:ℕ} (hp:0<p)
    (hx:x^p∈K):ZB (K⊔YZ x:Subgroup G)≤p*ZB K:=by
 have cQ:∀ q:Fin p×K,x^(q.1:ℕ)*(q.2:G)∈K⊔YZ x:=
   fun q=>mul_mem (pow_mem (ZO (Xl x)) _)
     (ZL q.2.2)
 let f:Fin p×K→(K⊔YZ x:Subgroup G):=λq=> ⟨_,cQ q⟩
 have hf:Zt f:=by rintro ⟨g,hg⟩;obtain ⟨e,he,k,hk,rfl⟩:=zK hp hx hg;exact ⟨(⟨e,he⟩,⟨k,hk⟩),rfl⟩
 have h:=YW f hf
 rwa[W3,(YF:ZB (Fin p)=Zy (Fin p)),
   Z3]at h
variable {p n:ℕ}
lemma CS (hp:p.Prime) (hG:ZB G=p^n) {K L:Subgroup G} (cT:K≤L)
    (dY:K≠L):p*ZB K≤ZB L:=by
 have h2:ZB L∣p^n:=by rw[← hG];exact YI L
 have h1:ZB K∣ZB L:=W2 cT
 obtain ⟨b, -,hb⟩:=(Yw hp).mp h2
 obtain ⟨a, -,ha⟩:=(Yw hp).mp (h1.trans h2)
 have hab:a≤b:=by rw[ha,hb]at h1;exact (WS hp.one_lt).mp h1
 have afS:a≠b:=by rintro rfl;exact dY (Yb cT (by rw[ha,hb]))
 rw[ha,hb, ← Vf]
 exact Zq hp.pos (by omega)
lemma s4 (hp:0<p) {M:Subgroup G} (hM2:lcs G 1≤M)
    (Mr :∀ g:G,g^p∈M) (x:ℕ→G):
    ∀ j,ZB (ZA (x '' ZJ j)⊔M:Subgroup G)≤p^j*ZB M:=by
 intro j
 induction j with
 | zero=>
   have cT:ZA (x '' ZJ 0)⊔M≤M:=by refine sup_le ?_ YJ;rw[ZE];rintro _ ⟨i,hi,rfl⟩;exact absurd (Y5.mp hi) (Xq i)
   rw[XB,W6]
   exact YK cT
 | succ j ih=>
   have:(ZA (x '' ZJ j)⊔M).Normal:=
     q9 (hM2.trans YB)
   have cT:ZA (x '' ZJ (j+1))⊔M≤
       (ZA (x '' ZJ j)⊔M)⊔YZ (x j):=by
    refine sup_le ?_ (YB.trans Wr)
    rw[ZE]
    rintro _ ⟨i,hi,rfl⟩
    have gI:i<j+1:=Y5.mp hi
    by_cases hij:i<j
    · exact ZL (ZL
        (ZD ⟨i,Y5.mpr hij,rfl⟩))
    · rw[show i=j by omega]
      exact ZO (Xl (x j))
   have h1:=YK cT
   have h2:=sI (K:=ZA (x '' ZJ j)⊔M) hp
     (ZO (Mr (x j)))
   have h3:p*ZB (ZA (x '' ZJ j)⊔M:Subgroup G)≤
       p*(p^j*ZB M):=Zw YJ ih
   have e:p*(p^j*ZB M)=p^(j+1)*ZB M:=by rw[X8];ring
   rw[← e]
   exact h1.trans (h2.trans h3)
lemma tQ (hp:p.Prime) (hG:ZB G=p^n) (M:Subgroup G) {v:ℕ→G}:
    ∀ t,(∀ k<t,v k∉ZA (v '' ZJ k)⊔M)→
      p^t *ZB M≤ZB (ZA (v '' ZJ t)⊔M:Subgroup G):=by
 intro t
 induction t with
 | zero=>
   intro _
   rw[XB,W6]
   exact YK YB
 | succ t ih=>
   intro i8
   have h1:=ih λk hk=>i8 k (by omega)
   have cT:ZA (v '' ZJ t)⊔M≤ZA (v '' ZJ (t+1))⊔M:=
     sup_le_sup_right (ZW
       (TE (Set.Iio_subset_Iio (Xb t)))) M
   have dY:ZA (v '' ZJ t)⊔M≠
       ZA (v '' ZJ (t+1))⊔M:=by
    intro h
    apply i8 t (Xf t)
    rw[h]
    exact ZL
      (ZD ⟨t,Y5.mpr (Xf t),rfl⟩)
   have h2:=CS hp hG cT dY
   have h3:p*(p^t *ZB M)≤
       p*ZB (ZA (v '' ZJ t)⊔M:Subgroup G):=Zw YJ h1
   have e:p*(p^t *ZB M)=p^(t+1)*ZB M:=by rw[X8];ring
   rw[← e]
   exact h3.trans h2
lemma I8 (hp:p.Prime) (hG:ZB G=p^n) {M:Subgroup G}
    (hM2:lcs G 1≤M) (Mr :∀ g:G,g^p∈M) (x:ℕ→G) (s:ℕ) {v:ℕ→G} {t:ℕ}
    (i8:∀ k<t,v k∉ZA (v '' ZJ k)⊔M)
    (hvH:∀ i<t,v i∈ZA (x '' ZJ s)):t≤ s:=by
 have h1:=tQ hp hG M t i8
 have h2:ZB (ZA (v '' ZJ t)⊔M:Subgroup G)≤
     ZB (ZA (x '' ZJ s)⊔M:Subgroup G):=by
  refine YK (sup_le ?_ YB)
  rw[ZE]
  rintro _ ⟨i,hi,rfl⟩
  exact ZL (hvH i (Y5.mp hi))
 have h3:=s4 hp.pos hM2 Mr x s
 have hc:0<ZB M:=XM
 by_contra hts
 have h4:p^(s+1)≤p^t:=Zq hp.pos (by omega)
 have h6:0<p^s:=Y8 hp.pos s
 rw[X8]at h4
 have h7:p^s*p*ZB M≤p^t *ZB M:=Zw h4 YJ
 have h8:p^s*2*ZB M≤p^s*p*ZB M:=
   Zw (Zw YJ hp.two_le) YJ
 have h9:0<p^s*ZB M:=Nat.mul_pos h6 hc
 linarith
lemma Kq (hp:p.Prime) (hG:ZB G=p^n) (N:Subgroup G) {u:ℕ→G}
    {t:ℕ} (hu:cW N u t):
    ∀ k,1≤k→k≤t→p^(k - 1)*ZB N≤ZB (d5 N u k):=by
 intro k
 induction k with
 | zero=>intro hk _; omega
 | succ j ih=>
   intro _ qV
   rcases Ym j with hj | hj
   · subst hj
     rw[show 0+1 - 1=0 by omega,XB,W6]
     exact YK (kO N u 1)
   · obtain ⟨i,rfl⟩:∃ i,j=i+1:=⟨j - 1,by omega⟩
     have h1:=ih (by omega) (by omega)
     rw[show i+1 - 1=i by omega]at h1
     have h2:=CS hp hG (Cr N u (show i+1≤ i+1+1 by omega))
       (hu.s9 (k:=i+1) (by omega) qV)
     rw[show i+1+1 - 1=i+1 by omega,Vf]
     have h3:p*(p^i*ZB N)≤p*ZB (d5 N u (i+1)):=
       Zw YJ h1
     rw[Uq]
     exact h3.trans h2
omit [Finite G] in
lemma nQ {N H W:Subgroup G} (dC:lcs G 1≤⁅H,H⁆⊔N) (hNW:N≤W)
    (hW:¬ lcs G 1≤W):∃ x∈H,∃ y∈H,⁅x,y⁆∉W:=by
 by_contra hc
 apply hW
 refine dC.trans (sup_le ?_ hNW)
 rw[YD]
 intro x hx y hy
 by_contra hn
 exact hc ⟨x,hx,y,hy,hn⟩
lemma abO (hp:p.Prime) (hG:ZB G=p^n) (N M:Subgroup G)
    (Jb:lcs G 2≤N) (Ec:N≤lcs G 1) (hM2:lcs G 1≤M) (Mr :∀ g:G,g^p∈M)
    (hMN:∀ g m:G,m∈M→⁅g,m⁆∈N) (s:ℕ) (x:ℕ→G)
    (dC:lcs G 1≤
      ⁅ZA (x '' ZJ s),ZA (x '' ZJ s)⁆⊔N)
    (og:∀ t<s,∀ v:ℕ→G,(∀ i<t,v i∈ZA (x '' ZJ s))→
      ¬ lcs G 1≤⁅ZA (v '' ZJ t),ZA (v '' ZJ t)⁆⊔N):
    ∃ u:ℕ→G,(∀ i<s,u i∈ZA (x '' ZJ s))∧
      cW N u s∧d5 N u s=lcs G 1∧
      (∀ k<s,u k∉ZA (u '' ZJ k)⊔M)∧
      ZA (u '' ZJ s)⊔M=ZA (x '' ZJ s)⊔M∧
      (∀ k,1≤k→k≤ s→p^(k - 1)*ZB N≤ZB (d5 N u k)):=by
 have Qt:s≤1→
     ⁅ZA (x '' ZJ s),ZA (x '' ZJ s)⁆≤N:=by
  intro hs1
  have:=eo (n:=1) Jb Ec
  apply je
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  have gI:i<s:=Y5.mp hi
  have m_:j<s:=Y5.mp hj
  obtain rfl:i=0:=by omega
  obtain rfl:j=0:=by omega
  rw[commutatorElement_self]
  exact N.one_mem
 rcases (show s=0∨s=1∨2≤ s by omega) with hs | hs | hs
 · subst hs
   refine ⟨x,λi hi=>absurd hi (Xq i),Fk N x,?_,
     λk hk=>absurd hk (Xq k),rfl,λk hk CX=>absurd CX (by omega)⟩
   exact le_antisymm (tK N Ec x 0)
     (dC.trans (sup_le ((Qt (by omega)).trans (kO N x 0)) (kO N x 0)))
 · subst hs
   exfalso
   exact og 0 (by omega) x (λi hi=>absurd hi (Xq i))
     ((dC.trans (sup_le (Qt YJ) YJ)).trans YB)
 · have stepA:∀ j,j+2≤ s→∃ u:ℕ→G,cW N u (j+2)∧
       ∀ i<j+2,u i∈ZA (x '' ZJ s):=by
     intro j
     induction j with
     | zero =>
       intro bU
       have h0:¬ lcs G 1≤N:=λh=>
         og 0 (by omega) x (λi hi=>absurd hi (Xq i)) (h.trans YB)
       obtain ⟨a,ha,b,hb,hab⟩:=nQ dC YJ h0
       refine ⟨λi=>if i=0 then a else b,?_,?_⟩
       · refine Q1 N (u:=λi=>if i=0 then a else b) ?_ ?_ hab
         · show (if (0:ℕ)=0 then a else b)=a
           exact if_pos rfl
         · show (if (1:ℕ)=0 then a else b)=b
           exact if_neg (by norm_num)
       · intro i hi
         show (if i=0 then a else b)∈ZA (x '' ZJ s)
         by_cases h:i=0
         · rw[if_pos h]
           exact ha
         · rw[if_neg h]
           exact hb
     | succ j ih=>
       intro bU
       obtain ⟨u,hu,Eo⟩:=ih (by omega)
       have hnc:¬ lcs G 1≤d5 N u (j+2):=λh=>
         og (j+2) (by omega) u Eo (h.trans (Q5 N u (j+2)))
       obtain ⟨a,ha,b,hb,hab⟩:=nQ dC (kO N u _) hnc
       obtain ⟨u',pj,ab2⟩:=AN N Jb (by omega) hu Eo ha hb hab
       rw[show j+1+2=j+2+1 by omega]
       exact ⟨u',pj,ab2⟩
   obtain ⟨u,hu,Eo⟩:=stepA (s - 2) (by omega)
   rw[show s - 2+2=s by omega]at hu Eo
   have F8:lcs G 1≤d5 N u s:=by
    by_contra hc;obtain ⟨a,ha,b,hb,hab⟩:=nQ dC (kO N u s) hc;obtain ⟨u',pj,ab2⟩:=AN N Jb (by omega) hu Eo ha hb hab
    have:=I8 hp hG hM2 Mr x s
      (CQ N M Jb Ec hMN u' (s+1) pj (by omega)) ab2
    omega
   have i8:=CQ N M Jb Ec hMN u s hu (by omega)
   refine ⟨u,Eo,hu,le_antisymm (tK N Ec u s) F8,i8,?_,
     Kq hp hG N hu⟩
   have cT:ZA (u '' ZJ s)⊔M≤ZA (x '' ZJ s)⊔M:=by refine sup_le ?_ YB;rw[ZE];rintro _ ⟨i,hi,rfl⟩;exact ZL (Eo i (Y5.mp hi))
   refine Yb cT ?_
   exact (s4 hp.pos hM2 Mr x s).trans (tQ hp hG M s i8)
end CoreFlag
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section CommForm
variable {G:Type u} [Group G]
abbrev cD (p:ℕ) (G:Type u) [Group G]:Subgroup G:=
  ZA (ZF (λg:G=>g^p))⊔commutator G
abbrev pN (p:ℕ) (G:Type u) [Group G]:Subgroup G:=
  lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p))
lemma dE:commutator G=lcs G 1:=by rw[Wb];rfl
lemma cE (x y:G):⁅x,y⁆∈lcs G 1:=
  a9 (n:=0) (ZQ x) y
lemma ez (p:ℕ):lcs G 2≤pN p G:=Wr
lemma k9 (p:ℕ):pN p G≤lcs G 1:=by
 refine sup_le (bC (by norm_num)) ?_
 rw[ZE];rintro _ ⟨g,rfl⟩;exact Xy _ g.2 p
lemma uq (p:ℕ):(pN p G).Normal:=
  eo (n:=1) (ez p) (k9 p)
lemma Az (g y:G) (n:ℕ):⁅g^n,y⁆*(⁅g,y⁆^n)⁻¹∈lcs G 2:=by
 induction n with
 | zero=>simp
 | succ n ih=>
   have hc:⁅g,⁅g^n,y⁆⁆∈lcs G 2:=
     bF (n:=1) g (cE _ _)
   have e:⁅g^(n+1),y⁆*(⁅g,y⁆^(n+1))⁻¹=
       ⁅g,⁅g^n,y⁆⁆*(⁅g^n,y⁆*(⁅g,y⁆^n)⁻¹):=by
    rw[Vf g n,g6,X8]
    group
   rw[e]
   exact Yz _ hc ih
lemma xT (p:ℕ) (g y:G):⁅g^p,y⁆∈pN p G:=by
 have h1:=ez p (Az g y p)
 have h2:⁅g,y⁆^p∈pN p G:=by refine (YB:_≤pN p G) (ZD ?_);exact ⟨⟨⁅g,y⁆,cE g y⟩,rfl⟩
 have e:⁅g^p,y⁆=⁅g^p,y⁆*(⁅g,y⁆^p)⁻¹*⁅g,y⁆^p:=by group
 rw[e];exact Yz _ h1 h2
lemma vZ (p:ℕ) {φ:G} (hφ:φ∈cD p G) (y:G):⁅φ,y⁆∈pN p G:=by
 haveI:=uq (G:=G) p;suffices h:cD p G≤zn (pN p G) y from cO (h hφ)
 refine sup_le ?_ ?_
 · rw[ZE]
   rintro _ ⟨g,rfl⟩
   exact cO (xT p g y)
 · intro c hc
   rw[dE]at hc
   exact ez p (bF (n:=1) y hc)
lemma xd (p:ℕ) (x x' y:G)
    (h:x'*x⁻¹∈ZA (ZF (λg:G=>g^p))⊔commutator G):
    ⁅x',y⁆*⁅x,y⁆⁻¹∈
      lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p)):=by
  haveI:=uq (G:=G) p
  obtain ⟨φ,hφ,rfl⟩:∃ φ∈cD p G,x'=φ*x:=⟨x'*x⁻¹,h,by group⟩
  have h1:⁅φ,⁅x,y⁆⁆∈pN p G:=
    ez p (bF (n:=1) φ (cE _ _))
  have h2:⁅x,y⁆*⁅φ,y⁆*⁅x,y⁆⁻¹∈pN p G:=
    (uq (G:=G) p).conj_mem _ (vZ p hφ y) _
  have e:⁅φ*x,y⁆*⁅x,y⁆⁻¹=⁅φ,⁅x,y⁆⁆*(⁅x,y⁆*⁅φ,y⁆*⁅x,y⁆⁻¹):=by rw[g6];group
  rw[e]
  exact Yz _ h1 h2
lemma Fd (p:ℕ) (x y y':G)
    (h:y'*y⁻¹∈ZA (ZF (λg:G=>g^p))⊔commutator G):
    ⁅x,y'⁆*⁅x,y⁆⁻¹∈
      lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p)):=by
  have hu:=xd p y y' x h
  have e:⁅x,y'⁆*⁅x,y⁆⁻¹=⁅y',x⁆⁻¹*(⁅y',x⁆*⁅y,x⁆⁻¹)⁻¹*⁅y',x⁆⁻¹⁻¹:=by rw[← commutatorElement_inv y' x, ← commutatorElement_inv y x];group
  rw[e]
  exact (uq (G:=G) p).conj_mem _ (Pt _ hu) _
lemma Fz (p:ℕ) (x x' y:G):
    ⁅x *x',y⁆*(⁅x,y⁆*⁅x',y⁆)⁻¹∈
      lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p)):=by
  have h1:⁅x,⁅x',y⁆⁆∈lcs G 2:=
    bF (n:=1) x (cE _ _)
  have h2:⁅⁅x',y⁆,⁅x,y⁆⁆∈lcs G 2:=
    a9 (n:=1) (cE _ _) _
  have e:⁅x*x',y⁆*(⁅x,y⁆*⁅x',y⁆)⁻¹=⁅x,⁅x',y⁆⁆*⁅⁅x',y⁆,⁅x,y⁆⁆:=by rw[g6];simp only[commutatorElement_def];group
  rw[e]
  exact ez p (Yz _ h1 h2)
lemma D7 (p:ℕ) (x y y':G):
    ⁅x,y *y'⁆*(⁅x,y⁆*⁅x,y'⁆)⁻¹∈
      lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p)):=by
  have h1:⁅y,⁅x,y'⁆⁆∈lcs G 2:=
    bF (n:=1) y (cE _ _)
  have e:⁅x,y *y'⁆*(⁅x,y⁆*⁅x,y'⁆)⁻¹=
      ⁅x,y⁆*⁅y,⁅x,y'⁆⁆*⁅x,y⁆⁻¹:=by
   rw[jS]
   group
  rw[e]
  exact (uq (G:=G) p).conj_mem _ (ez p h1) _
lemma My (p:ℕ):
    lcs G 1≤ZA (ZF (λxy:G×G=> ⁅xy.1,xy.2⁆))⊔
      (lcs G 2⊔ZA (ZF (λg:lcs G 1=> (g:G)^p))):=by
  show ⁅lcs G 0,⊤⁆≤_
  rw[YD]
  intro a _ b _
  exact ZL (ZD ⟨(a,b),rfl⟩)
end CommForm
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section BurnsideGeneral
variable {G:Type u} [Group G]
lemma o8 {H:Subgroup G} (h:commutator G≤H):H.Normal:=
  ⟨fun n hn g=>by
    have hc:⁅g,n⁆∈H:=h (by
     rw[Wb]
     exact Zu (ZQ g) (ZQ n))
    have e:g*n*g⁻¹=⁅g,n⁆*n:=by rw[commutatorElement_def];group
    rw[e]
    exact H.mul_mem hc hn⟩
lemma Dj {M:Subgroup G} [M.Normal] (hM:IsCoatom M) (x:G⧸M):
    x =1∨YZ x =⊤:=by
 obtain ⟨g,rfl⟩:=Z1 x
 obtain ⟨K,hK⟩:∃ K:Subgroup G,
     K=Subgroup.comap (ZG M) (YZ (g:G⧸M)):=⟨_,rfl⟩
 have hMK:M≤K:=by intro m hm;rw[hK,Ze,Yh,(Yc m).mpr hm];exact Yn _
 have Qv:g∈K:=by rw[hK,Ze,Yh];exact Xl _
 rcases eq_or_lt_of_le hMK with h | h
 · left
   rw[Yc,h]
   exact Qv
 · right
   have hKt:=hM.2 K h
   rw[Yo]
   intro y _
   obtain ⟨y,rfl⟩:=Z1 y
   have hy:y∈K:=by rw[hKt];exact ZQ y
   rw[hK,Ze,Yh]at hy
   exact hy
lemma gP (p:ℕ) (y:G):y^p∈cD p G:=
  ZL (ZD ⟨y,rfl⟩)
abbrev abJ (G:Type u) [Group G]:Subgroup (Abelianization G):=
  (frattini G).map ZH
abbrev jq (G:Type u) [Group G]:Type u:=Abelianization G⧸abJ G
def dN (G:Type u) [Group G]:G→*jq G:=
  (ZG (abJ G)).comp ZH
lemma kd:Zt (dN G):=by intro x;obtain ⟨a,rfl⟩:=Z1 x;obtain ⟨g,hg⟩:=Z1 (a:G⧸commutator G);refine ⟨g,?_⟩;rw[← hg];rfl
end BurnsideGeneral
section Burnside
variable {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Group G] [Finite G]
lemma MU (hG:IsPGroup p G) {M:Subgroup G} (hM:IsCoatom M):M.Normal:=by have:=hG.isNilpotent;exact RP M Group.normalizerCondition_of_isNilpotent hM
lemma Lg (hG:IsPGroup p G) {M:Subgroup G} (hM:IsCoatom M):
    cD p G≤M:=by
 have:=MU hG hM
 have hQ:IsPGroup p (G⧸M):=hG.to_quotient M
 have hnt:ZB (G⧸M)≠1:=by intro h1;apply hM.1;rw[← Subgroup.index_eq_one];exact h1
 have xP:p∣ZB (G⧸M):=hQ.card_eq_or_dvd.resolve_left hnt
 obtain ⟨x,hx⟩:=exists_prime_orderOf_dvd_card' p xP
 have Mj:x≠1:=by intro h;rw[h,orderOf_one]at hx;exact hp.out.one_lt.ne hx
 have hxt:YZ x =⊤:=(Dj hM x).resolve_left Mj
 have c_:ZB (G⧸M)=p:=by rw[← hx, ← Os,hxt,Yv]
 have wc:∀ a b:G⧸M,a*b=b*a:=by
  intro a b
  have ha:a∈YZ x:=by rw[hxt];exact ZQ a
  have hb:b∈YZ x:=by rw[hxt];exact ZQ b
  obtain ⟨i,rfl⟩:=Vw.mp ha;obtain ⟨j,rfl⟩:=Vw.mp hb;exact (Commute.zpow_zpow_self x i j).eq
 refine sup_le ?_ ?_
 · rw[ZE]
   rintro _ ⟨g,rfl⟩
   rw[Xk, ← Yc,VE, ← c_]
   exact T7
 · rw[Wb,YD]
   intro a _ b _
   have e:=Yf (ZG M) a b
   simp only[Yh]at e
   rw[← Yc,e,commutatorElement_eq_one_iff_mul_comm]
   exact wc _ _
lemma z9 {g:G} (hg:g∉cD p G):
    ∃ H:Subgroup G,IsCoatom H∧g∉H:=by
 have:Finite (Subgroup G):=
   YM (λH:Subgroup G=> (H:Set G)) WR
 obtain ⟨H,⟨hPH,hgH⟩,GU⟩:=(wellFounded_gt (α:=Subgroup G)).has_min
   {H:Subgroup G | cD p G≤H∧g∉H} ⟨cD p G,YJ,hg⟩
 have key:∀ K:Subgroup G,H<K→ g∈K:=by intro K hK;by_contra Qv;exact GU K ⟨hPH.trans hK.le,Qv⟩ hK
 have:H.Normal:= o8 (YB.trans hPH)
 refine ⟨H,⟨λh=>hgH (by rw[h]; exact ZQ g),λK hK=>?_⟩,hgH⟩
 rw[Yo]
 intro y _
 by_cases hyH:y∈H
 · exact hK.le hyH
 · have f8:H<H⊔YZ y:=by
     refine lt_of_le_of_ne Wr (λh=>hyH ?_)
     rw[h];exact ZO (Xl y)
   have hgs:=key _ f8
   rw[Subgroup.mem_sup_of_normal_left]at hgs
   obtain ⟨h,hh,z,hz,hhz⟩:=hgs
   obtain ⟨k,rfl⟩:=Vw.mp hz
   have Qv:=key K hK
   by_cases hpk:(p:ℤ)∣k
   · exfalso
     obtain ⟨m,rfl⟩:=hpk
     apply hgH
     rw[← hhz]
     refine H.mul_mem hh (hPH ?_)
     rw[Tz,Wt]
     exact PX _ (gP p y) m
   · have hyk:y^k∈K:=by
       have e:y^k=h⁻¹*g:=by rw[← hhz];group
       rw[e];exact K.mul_mem (K.inv_mem (hK.le hh)) Qv
     have hyp:y^(p:ℤ)∈K:=by rw[Wt];exact hK.le (hPH (gP p y))
     have acC:Int.gcd k (p:ℤ)=1:=by
      have hnd:¬ p∣k.natAbs:=λh'=>hpk (Int.ofNat_dvd_left.mpr h')
      have hc:Nat.Coprime p k.natAbs:=(Tu hp.out).mpr hnd;exact hc.symm
     have e:y=(y^k)^(Int.gcdA k (p:ℤ))*(y^(p:ℤ))^(Int.gcdB k (p:ℤ)):=by rw[← Tz, ← Tz, ← Oj, ← Int.gcd_eq_gcd_ab,acC,PY,zpow_one]
     rw[e]
     exact K.mul_mem (K.zpow_mem hyk _) (K.zpow_mem hyp _)
lemma eD (hG:IsPGroup p G):frattini G= cD p G:=by
 apply le_antisymm
 · intro g hg
   by_contra hgn
   obtain ⟨H,hH,hgH⟩:=z9 hgn
   exact hgH (frattini_le_coatom hH hg)
 · show cD p G≤ ⨅ a∈{H:Subgroup G | IsCoatom H},a
   exact le_iInf₂ λM hM=>Lg hG hM
lemma Kd (hG:IsPGroup p G):(dN G).ker= frattini G:=by
 have hc:commutator G≤frattini G:=by rw[eD hG];exact YB
 rw [dN, ← Rw,Yd,UK,
   X4,sup_eq_left.mpr hc]
lemma e8 {s:Set G}
    (h:ZA s⊔frattini G=⊤):ZA s=⊤:=by
 have:Finite (Subgroup G):=
   YM (λH:Subgroup G=> (H:Set G)) WR
 exact frattini_nongenerating h
lemma lK (hG:IsPGroup p G):
    ZB (G⧸frattini G)=p^ZP G:=by
 classical
 have:NeZero p:=⟨hp.out.ne_zero⟩
 have kB:=Kd hG
 have hpow:∀ x:Additive (jq G),p•x =0:=by
  intro x;obtain ⟨g,hg⟩:=kd (ZK x)
  have h1:ZK x^p=1:=by rw[← hg, ← map_pow, ← Zn,kB,eD hG];exact gP p g
  show ZC (ZK x^p)=ZC 1;rw[h1]
 have:Module (ZMod p) (Additive (jq G)):=Vh hpow
 have:Finite (jq G):=Zl (dN G) kd
 have:Finite (Additive (jq G)):=inferInstance
 have:Module.Free (ZMod p) (Additive (jq G)):=
   Tv (ZMod p) (Additive (jq G))
 have:Yy (ZMod p) (Additive (jq G)):=inferInstance
 have adS:ZB (G⧸frattini G)=ZB (Additive (jq G)):=by
  have e:=YA
    (Xt (dN G) kd).toEquiv
  rw[kB]at e;exact e
 have c_:ZB (Additive (jq G))=
     p^WV (ZMod p) (Additive (jq G)):=by
  rw[YO (K:=ZMod p) (V:=Additive (jq G)),Xc]
 rw[adS,c_]
 congr 1
 apply le_antisymm
 ·
   obtain ⟨S,hSc,hS⟩:=S5 G
   let T:Finset (Additive (jq G)):=S.image (λg=>ZC (dN G g))
   have rV : ZT (ZMod p) (T:Set (Additive (jq G)))=⊤:=by
    rw[Submodule.eq_top_iff'];intro v;obtain ⟨g,hg⟩:=kd (ZK v)
    let K : Subgroup G:=
      { carrier :={x | ZC (dN G x)∈
          ZT (ZMod p) (T:Set (Additive (jq G)))}
        mul_mem':=λ{a b} ha hb=>by
          show ZC (dN G (a*b))∈
            ZT (ZMod p) (T:Set (Additive (jq G)))
          rw[YN,ofMul_mul];exact PN _ ha hb
        one_mem':=by
          show ZC (dN G 1)∈
            ZT (ZMod p) (T:Set (Additive (jq G)))
          rw[WO,ofMul_one];exact X9 _
        inv_mem':=λ{a} ha=>by
          show ZC (dN G a⁻¹)∈
            ZT (ZMod p) (T:Set (Additive (jq G)))
          rw[WA,ofMul_inv]
          exact PO _ ha }
    have hK:ZA (S:Set G)≤K:=by
     rw[ZE];intro x hx
     exact Z6 (Yx.mpr
       (UB (λg:G=>ZC (dN G g)) hx))
    have Qv:g∈K:=hK (by rw[hS]; exact ZQ g)
    have hv:v=ZC (dN G g):=by rw[hg,ofMul_toMul]
    rw[hv];exact Qv
   have h1:(T:Set (Additive (jq G))).finrank (ZMod p)≤T.card:=
     finrank_span_finset_le_card T
   unfold Set.finrank at h1
   rw[rV,TU]at h1
   exact h1.trans (Uv.trans hSc.le)
 ·
   let b:=Module.finBasis (ZMod p) (Additive (jq G))
   choose lift hlift using λi=>kd (G:=G) (ZK (b i))
   let S:Finset G:=Za.image lift
   have d6 :ZA (S:Set G)=⊤:=by
    apply e8;rw[Yo];intro x _
    let W :Submodule (ZMod p) (Additive (jq G)):=
      { carrier :={v | ∃ y∈ZA (S:Set G)⊔frattini G,
          ZC (dN G y)=v}
        add_mem':=by rintro _ _ ⟨y1,h1,rfl⟩ ⟨y2,h2,rfl⟩;exact ⟨y1*y2,Yz _ h1 h2,by rw[YN,ofMul_mul]⟩
        zero_mem':=⟨1,Yn _,by rw[WO,ofMul_one]⟩
        smul_mem':=by
          rintro c _ ⟨y,hy,rfl⟩;refine ⟨y^c.val,Xy _ hy _,?_⟩;conv_rhs=>rw[← PZ c]
          rw[Ue,map_pow,ofMul_pow] }
    have hW:(⊤:Submodule (ZMod p) (Additive (jq G)))≤W:=by
     rw[← b.span_eq,YQ];rintro _ ⟨i,rfl⟩
     show ∃ y∈ZA (S:Set G)⊔frattini G,
       ZC (dN G y)=b i
     refine ⟨lift i,ZL (ZD ?_),?_⟩
     · exact Yx.mpr (UB lift (Zd i))
     · rw[hlift i,ofMul_toMul]
    have cQ:∃ y∈ZA (S:Set G)⊔frattini G,
        ZC (dN G y)=ZC (dN G x):=
      hW (XD (x:=ZC (dN G x)))
    obtain ⟨y,hy,hyx⟩:= cQ;have afr :dN G y=dN G x:=ZC.injective hyx
    have hk:y⁻¹*x∈(dN G).ker :=by rw[Zn,YN,WA,afr,Om]
    rw[kB]at hk;have e:x =y *(y⁻¹*x):=by group
    rw[e];exact Yz _ hy (ZO hk)
   calc Group.rank G≤S.card:=Group.rank_le d6
     _≤ (Za :Finset (Fin (WV (ZMod p)
           (Additive (jq G))))).card:=Uv
     _=_:=by rw[Y9,Z3]
lemma o4 (hG:IsPGroup p G):
    ZB (G⧸cD p G)=p^ZP G:=by
 rw[← lK hG,eD hG]
end Burnside
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u v
section SProd
variable {D:Type u} [Group D]
def sprod:(n:ℕ)→(Fin n→D)→D
  | 0,_=>1
  | n+1,f=>f 0*sprod n (λi=>f i.succ)
lemma Md (K:Subgroup D):∀ (n:ℕ) (f:Fin n→D),(∀ i,f i∈K)→sprod n f∈K
  | 0,_,_=>by show (1:D)∈K;exact K.one_mem
  | n+1,f,h=>by
    show f 0*sprod n (λi=>f i.succ)∈K
    exact K.mul_mem (h 0) (Md K n _ (λi=>h i.succ))
lemma LV {E:Type v} [Group E] (φ:D→*E):∀ (n:ℕ) (f:Fin n→D),
    φ (sprod n f)=sprod n (λi=>φ (f i))
  | 0,_=>by show φ 1=1;exact WO φ
  | n+1,f=>by
    show φ (f 0*sprod n (λi=>f i.succ))=φ (f 0)*sprod n (λi=>φ (f i.succ))
    rw[YN,LV φ n]
def gQ {n:ℕ} (X:Fin n→D) (e:Fin n→ℕ):D:=sprod n (λt=>X t^e t)
lemma aac {E:Type v} [Group E] (φ:D→*E) {n:ℕ} (X:Fin n→D) (e:Fin n→ℕ):
    φ (gQ X e)=gQ (λt=>φ (X t)) e:=by
  unfold gQ
  rw[LV]
  simp only[map_pow]
lemma wO {n:ℕ} (X:Fin n→D) (e:Fin n→ℕ) (T:Set (Fin n))
    (h:∀ t,e t≠0→t∈T):gQ X e∈ZA (X '' T):=by
 unfold gQ
 apply Md
 intro t
 show X t^e t∈_
 by_cases ht:e t=0
 · rw[ht,XB]
   exact one_mem _
 · have cQ:X t∈ZA (X '' T):=ZD ⟨t,h t ht,rfl⟩
   exact pow_mem cQ _
lemma zg:∀ (n:ℕ) (f:Fin n→D),(∀ i,f i=1)→sprod n f=1
  | 0,_,_=>rfl
  | n+1,f,h=>by
    show f 0*sprod n (λi=>f i.succ)=1
    rw[h 0,zg n _ (λi=>h i.succ),W6]
lemma DY:∀ (n:ℕ) (f:Fin n→D) (t:Fin n),(∀ i,i≠t→ f i=1)→
    sprod n f= f t
  | 0,_,t,_=>t.elim0
  | n +1,f,t,h=>by
    show f 0*sprod n (λi=>f i.succ)= f t
    by_cases ht:t=0
    · rw[zg n _ (λi=>h i.succ (by rw[ht]; exact Fin.succ_ne_zero i)),Ud,ht]
    · obtain ⟨t',rfl⟩:=Fin.exists_succ_eq.mpr ht
      rw[h 0 (λh0=>ht h0.symm),W6]
      exact DY n _ t' (λi hi=>h i.succ (λh'=>hi (Fin.succ_injective _ h')))
lemma LY:∀ (n:ℕ) (f g:Fin n→D),(∀ i j,f i≠1→ g j≠1→i<j)→
    sprod n f*sprod n g=sprod n (λi=>f i*g i)
  | 0,_,_,_=>by show (1:D)*1=1;rw[W6]
  | n +1,f,g,h=>by
    show f 0*sprod n (λi=>f i.succ)*(g 0*sprod n (λi=>g i.succ))=
      f 0*g 0*sprod n (λi=>f i.succ*g i.succ)
    by_cases hg:g 0=1
    · rw[hg,W6,Ud,Uq]
      congr 1
      exact LY n _ _ (λi j hi hj=>TI.mp (h _ _ hi hj))
    · have hf:∀ i,f i=1:=by intro i;by_contra hi;exact absurd (h i 0 hi hg) (Oz i)
      rw[zg n _ (λi=>hf i.succ),hf 0]
      simp only[W6]
      congr 1
      congr 1
      funext i
      rw[hf i.succ,W6]
lemma Lv {n:ℕ} (X:Fin n→D) (e1 e2:Fin n→ℕ)
    (h:∀ u v,e1 u≠0→e2 v≠0→u<v):gQ X e1*gQ X e2=gQ X (e1+e2):=by
 unfold gQ
 rw[LY]
 · congr 1
   funext i
   rw[Vz,XX]
 · intro i j hi hj
   refine h i j (λh0=>hi ?_) (λh0=>hj ?_)
   · simp only[h0,XB]
   · simp only[h0,XB]
def delta {n:ℕ} (t:Fin n) (k:ℕ):Fin n→ℕ:=λu=>if u=t then k else 0
lemma Ml {n:ℕ} (X:Fin n→D) (t:Fin n) (k:ℕ):gQ X (delta t k)=X t^k:=by
 unfold gQ;rw[DY n _ t]
 · show X t^(if t=t then k else 0)=X t^k
   rw[if_pos rfl]
 · intro i hi
   show X i^(if i=t then k else 0)=1
   rw[if_neg hi,XB]
lemma acE {n:ℕ} (X:Fin n→D):gQ X (λ_=> 0)=1:=by unfold gQ;exact zg n _ (λi=>XB _)
end SProd
section CardLe
variable {D:Type u} [Group D]
lemma qL (K:Subgroup D) (x:D) (q:ℕ) (hq:0<q)
    (tZ:∀ y∈K,x*y *x⁻¹∈K) (hpow:x^q∈K) (S:Set D)
    (hS:S⊆insert x (K:Set D)):
    ∀ z∈ZA S,∃ y∈K,∃ k:ℕ,z=y *x^k:=by
 have ade:∀ m:ℕ,∀ y∈K,x^m*y *(x^m)⁻¹∈K:=by
  intro m;induction m with
  | zero=>intro y hy; simpa using hy
  | succ m ih=>
    intro y hy
    have:=tZ _ (ih y hy)
    convert this using 1
    group
 intro z hz
 induction hz using Subgroup.closure_induction_left with
 | one=>exact ⟨1,one_mem _,0,by simp⟩
 | mul_left g hg z hz ih=>
   obtain ⟨y,hy,k,rfl⟩:=ih
   rcases OV.mp (hS hg) with rfl | hg'
   · exact ⟨g*y *g⁻¹,tZ y hy,k+1,by group⟩
   · exact ⟨g*y,mul_mem hg' hy,k,by group⟩
 | inv_mul_cancel g hg z hz ih=>
   obtain ⟨y,hy,k,rfl⟩:=ih
   rcases OV.mp (hS hg) with rfl | hg'
   · obtain ⟨q',rfl⟩:∃ q',q=q'+1:=⟨q - 1,by omega⟩
     refine ⟨g^q'*((g^(q'+1))⁻¹*y)*(g^q')⁻¹,
       ade q' _ (mul_mem (inv_mem hpow) hy),q'+k,?_⟩
     group
   · exact ⟨g⁻¹*y,mul_mem (inv_mem hg') hy,k,by group⟩
lemma Ds [Finite D] (K:Subgroup D) (x:D) (q:ℕ) (hq:0<q)
    (tZ:∀ y∈K,x*y *x⁻¹∈K) (hpow:x^q∈K) (S:Set D)
    (hS:S⊆insert x (K:Set D)):
    ZB (ZA S)≤ZB K*q:=by
 have key:∀ z∈ZA S,∃ yk:K×Fin q,z=(yk.1:D)*x^(yk.2:ℕ):=by intro z hz;obtain ⟨y,hy,k,rfl⟩:=qL K x q hq tZ hpow S hS z hz;refine ⟨(⟨y *(x^q)^(k/q),mul_mem hy (pow_mem hpow _)⟩,⟨k % q,VT _ hq⟩),?_⟩;show y *x^k=y *(x^q)^(k/q)*x^(k % q);rw[Uq, ← WP, ← XX,W7]
 choose F hF using key
 have eW:Zv (λz:ZA S=>F z.1 z.2):=by
   intro z z' h;have h':F z.1 z.2=F z'.1 z'.2:=h;apply Zm
   calc z.1=((F z.1 z.2).1:D)*x^((F z.1 z.2).2:ℕ):=hF _ _
     _=((F z'.1 z'.2).1:D)*x^((F z'.1 z'.2).2:ℕ):=by rw[h']
     _=z'.1:=(hF _ _).symm
 have hc:=Z8 _ eW
 rwa[W3,Xv]at hc
lemma J6 (T:Set D) (x:D) (h:∀ z∈T,x*z*x⁻¹∈ZA T):
    ∀ y∈ZA T,x*y *x⁻¹∈ZA T:=by
 intro y hy
 have cT:ZA T≤(ZA T).comap (MulAut.conj x).toMonoidHom:=by rw[ZE];intro z hz;exact h z hz
 simpa using cT hy
lemma zj [Finite D] {n:ℕ} (X:Fin n→D) (q:Fin n→ℕ)
    (hq:∀ t,0<q t) (prec:Fin n→Fin n→Prop)
    (O8:∀ t,¬ prec t t) (N7:∀ t u,prec t u→¬ prec u t)
    (og:∀ S:Finset (Fin n),S.Nonempty→∃ t∈S,∀ u∈S,u≠t→prec t u)
    (hpow:∀ t,X t^q t∈ZA (X '' {u | prec t u}))
    (tZ:∀ t u,prec t u→X t *X u*(X t)⁻¹∈ZA (X '' {u | prec t u})):
    ∀ S:Finset (Fin n),(∀ t∈S,∀ u,prec t u→u∈S)→
      ZB (ZA (X '' (S:Set (Fin n))))≤∏ t∈S,q t:=by
  suffices h:∀ k,∀ S:Finset (Fin n),S.card=k→(∀ t∈S,∀ u,prec t u→u∈S)→
      ZB (ZA (X '' (S:Set (Fin n))))≤∏ t∈S,q t from
    λS hS=>h _ S rfl hS
  intro k
  induction k with
  | zero=>
    intro S hS _
    rw[Pa.mp hS]
    simp
  | succ k ih=>
    intro S hS hup
    have dY:S.Nonempty:=Sb.mp (by omega)
    obtain ⟨t,KJ,JQ⟩:= og S dY
    have ab7:∀ t'∈S.erase t,∀ u,prec t' u→u∈S.erase t:=by intro t' jc u hu;have Nv:=X5 jc;have acy:=WE jc;refine Wh.mpr ⟨?_,hup t' Nv u hu⟩;rintro rfl;exact N7 _ _ (JQ t' Nv acy) hu
    have c_:(S.erase t).card=k:=by rw[RQ KJ];omega
    have hK:=ih (S.erase t) c_ ab7
    have acR:ZA (X '' {u | prec t u})≤
        ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))):=by
      apply ZW
      rintro _ ⟨u,hu,rfl⟩
      have pj:prec t u:=hu
      refine ⟨u,?_,rfl⟩
      rw[Yx]
      refine Wh.mpr ⟨?_,hup t KJ u pj⟩
      rintro rfl
      exact O8 _ pj
    have adZ:=J6 (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))) (X t) (by
     rintro _ ⟨u,hu,rfl⟩;rw[Yx]at hu;have qM:=WE hu;have huS:=X5 hu
     exact acR (tZ t u (JQ u huS qM)))
    have hS':X '' (S:Set (Fin n))⊆
        insert (X t) ((ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))):
          Subgroup D):Set D):=by
     rintro _ ⟨u,hu,rfl⟩
     rw[Yx]at hu
     by_cases qM:u=t
     · rw[qM]
       exact Rb _ _
     · refine U7 _ (ZD ⟨u,?_,rfl⟩)
       rw[Yx]
       exact Wh.mpr ⟨qM,hu⟩
    have ad5:=Ds _ (X t) (q t) (hq t) adZ (acR (hpow t)) _ hS'
    calc ZB (ZA (X '' (S:Set (Fin n))))
        ≤ ZB (ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))))*q t:=
          ad5
      _≤(∏ u∈S.erase t,q u)*q t:=Zi _ hK
      _=∏ u∈S,q u:=by rw[mul_comm,UR S q KJ]
lemma Ky [Finite D] {n:ℕ} (X:Fin n→D) (q:Fin n→ℕ)
    (prec:Fin n→Fin n→Prop) (N7:∀ t u,prec t u→¬ prec u t)
    (og:∀ S:Finset (Fin n),S.Nonempty→∃ t∈S,∀ u∈S,u≠t→prec t u)
    (hnot:∀ t k,0<k→k<q t→X t^k∉ZA (X '' {u | prec t u})):
    ∀ S:Finset (Fin n),(∀ t∈S,∀ u,prec t u→u∈S)→
      ∏ t∈S,q t≤ZB (ZA (X '' (S:Set (Fin n)))):=by
  suffices h:∀ k,∀ S:Finset (Fin n),S.card=k→(∀ t∈S,∀ u,prec t u→u∈S)→
      ∏ t∈S,q t≤ZB (ZA (X '' (S:Set (Fin n)))) from
    λS hS=>h _ S rfl hS
  intro k
  induction k with
  | zero=>
    intro S hS _
    rw[Pa.mp hS]
    simp
  | succ k ih =>
    intro S hS hup
    have dY:S.Nonempty:=Sb.mp (by omega)
    obtain ⟨t,KJ,JQ⟩:= og S dY
    have ab7:∀ t'∈S.erase t,∀ u,prec t' u→u∈S.erase t:=by intro t' jc u hu;have Nv:=X5 jc;have acy:=WE jc;refine Wh.mpr ⟨?_,hup t' Nv u hu⟩;rintro rfl;exact N7 _ _ (JQ t' Nv acy) hu
    have c_:(S.erase t).card=k:=by rw[RQ KJ];omega
    have hK:=ih (S.erase t) c_ ab7
    have hKL:ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n)))≤
        ZA (X '' (S:Set (Fin n))):=by
     apply ZW
     rintro _ ⟨u,hu,rfl⟩
     exact ⟨u,Yx.mpr (X5 (Yx.mp hu)),rfl⟩
    have hKs:ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n)))≤
        ZA (X '' {u | prec t u}):=by
      apply ZW
      rintro _ ⟨u,hu,rfl⟩
      have pj:=Yx.mp hu
      exact ⟨u,JQ u (X5 pj) (WE pj),rfl⟩
    have hxL:X t∈ZA (X '' (S:Set (Fin n))):=
      ZD ⟨t,Yx.mpr KJ,rfl⟩
    have eW : Zv
        (fun yk:ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n)))×
            Fin (q t)=>
          (⟨(yk.1:D)*X t^(yk.2:ℕ),mul_mem (hKL yk.1.2) (pow_mem hxL _)⟩:
            ZA (X '' (S:Set (Fin n))))):=by
      intro a b h
      have heq:(a.1:D)*X t^(a.2:ℕ)=(b.1:D)*X t^(b.2:ℕ):=
        congrArg Y4 h
      have hkk:(a.2:ℕ)=b.2:=by
       by_contra dY;rcases Nat.lt_or_gt_of_ne dY with f8 | f8
       · have e1:X t^((b.2:ℕ) - a.2)=(b.1:D)⁻¹*a.1:=by rw[pow_sub _ f8.le,eq_mul_inv_of_mul_eq heq];group
         have cQ:X t^((b.2:ℕ) - a.2)∈
             ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))):=by
          rw[e1]
          exact mul_mem (inv_mem b.1.2) a.1.2
         have vT:=b.2.isLt
         exact hnot t _ (by omega) (by omega) (hKs cQ)
       · have e1:X t^((a.2:ℕ) - b.2)=(a.1:D)⁻¹*b.1:=by rw[pow_sub _ f8.le,eq_mul_inv_of_mul_eq heq.symm];group
         have cQ:X t^((a.2:ℕ) - b.2)∈
             ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))):=by
          rw[e1]
          exact mul_mem (inv_mem a.1.2) b.1.2
         have ha2:=a.2.isLt
         exact hnot t _ (by omega) (by omega) (hKs cQ)
      have hy:(a.1:D)=b.1:=by rw[hkk]at heq;exact Wd heq
      exact Vv (Zm hy) (YU hkk)
    have hc:=Z8 _ eW
    rw[W3,Xv]at hc
    calc ∏ u∈S,q u=(∏ u∈S.erase t,q u)*q t:=by rw[mul_comm,UR S q KJ]
      _ ≤ ZB (ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))))*q t:=
          Zi _ hK
      _≤_:=hc
end CardLe
section Data
structure aO where
  n:ℕ
  s:ℕ
  lv:Fin n→ℕ
  df:Fin n→Fin n×Fin n
  a:Fin n→ℕ
  b:Fin n→Fin n→ℕ
  c:Fin n→Fin n→Fin n→ℕ
namespace aO
def prec (d:aO) (t u:Fin d.n):Prop:=
  d.lv t<d.lv u∨(d.lv t=d.lv u∧u.val<t.val)
def sK (d:aO) (t k:Fin d.n):Prop:=
  (d.lv t=0∧d.lv k=0∧t<k)∨(d.lv t=1∧k.val≤(d.df t).2.val)∨
    (2≤d.lv t∧k.val<d.s)
structure rD (d:aO):Prop where
  mono:∀ t u:Fin d.n,t≤u→d.lv t≤d.lv u
  zO:d.s≤d.n
  core:∀ t:Fin d.n,t.val<d.s→d.lv t=0
  yW:∀ t,1≤d.lv t→d.lv (d.df t).1+1=d.lv t
  k6:∀ t,1≤d.lv t→(d.df t).2.val<d.s
  pW:∀ t,d.lv t=1→(d.df t).1< (d.df t).2
structure Valid (d:aO):Prop extends rD d where
  Jj:∀ t u,d.b t u≠0→d.prec t u
  Aa:∀ t k u,d.c t k u≠0→d.lv t<d.lv u
def Bounded (p:ℕ) (d:aO):Prop:=
  (∀ t u,d.b t u<p^d.a u)∧(∀ t k u,d.c t k u<p^d.a u)
lemma FL (d:aO) (t:Fin d.n):¬ d.prec t t:=by unfold prec;omega
lemma BT (d:aO) (t u:Fin d.n) (h:d.prec t u):¬ d.prec u t:=by unfold prec at *;omega
lemma GO (d:aO) (S:Finset (Fin d.n)) (hS:S.Nonempty):
    ∃ t∈S,∀ u∈S,u≠t→d.prec t u:=by
 obtain ⟨t0,ht0,aed⟩:=Rd S d.lv hS
 have hT:(S.filter (λu=>d.lv u=d.lv t0)).Nonempty:=
   ⟨t0,ZI.mpr ⟨ht0,rfl⟩⟩
 obtain ⟨t,htT,GU⟩:=UC _ (λu:Fin d.n=>u.val) hT
 obtain ⟨KJ,htl⟩:=ZI.mp htT
 refine ⟨t,KJ,λu huS qM=>?_⟩
 have h1:=aed u huS
 unfold prec
 by_cases hl:d.lv u=d.lv t0
 · have h2:=GU u (ZI.mpr ⟨huS,hl⟩)
   have h3:u.val≠t.val:=λh=>qM (YU h)
   right
   constructor
   · omega
   · have jO:u.val≤t.val:=h2
     omega
 · left
   omega
end aO
structure iE (p:ℕ) (d:aO) {G:Type u} [Group G] (X:Fin d.n→G):Prop where
  card:ZB G=p^(∑ t,d.a t)
  gen:ZA (ZF X)=⊤
  G9:∀ t,1≤d.lv t→X t=⁅X (d.df t).1,X (d.df t).2⁆
  pow:∀ t,X t^(p^d.a t)=gQ X (d.b t)
  E0:∀ t k,d.lv t=0→d.lv k=0→t<k→⁅X t,X k⁆=gQ X (d.c t k)
  Kp:∀ t k:Fin d.n,d.lv t=1→k.val≤(d.df t).2.val→⁅X t,X k⁆=gQ X (d.c t k)
  JP:∀ t k:Fin d.n,2≤d.lv t→k.val<d.s→⁅X t,X k⁆=gQ X (d.c t k)
end Data
section CardData
variable {D:Type u} [Group D]
abbrev i9 (d:aO) (Z:Fin d.n→D) (v:ℕ):Set D:=Z '' {t | d.lv t=v}
def dL (d:aO) (Z:Fin d.n→D) (k:ℕ):D:=if h:k<d.n then Z ⟨k,h⟩ else 1
lemma tP (d:aO) (Z:Fin d.n→D) {k:ℕ} (h:k<d.n):
    dL d Z k=Z ⟨k,h⟩:=by
 unfold dL
 rw[dif_pos h]
lemma Mo (d:aO) (Z:Fin d.n→D) (k:Fin d.n):dL d Z k.val=Z k:=
  tP d Z k.isLt
def JM (d:aO):Set (ℕ×ℕ):=
  {ab | ∃ t,d.lv t=1∧ab=((d.df t).1.val,(d.df t).2.val)}
lemma y6 (d:aO) {ab:ℕ×ℕ}:
    ab∈JM d↔∃ t,d.lv t=1∧ab=((d.df t).1.val,(d.df t).2.val):=Vr
lemma abG (d:aO) (hd:d.rD) (t:Fin d.n) (ht:1≤d.lv t):
    (d.df t).1.val<t.val:=by
 have h1:=hd.yW t ht
 by_contra afX
 have h2:=hd.mono t (d.df t).1 (T8.mpr (by omega))
 omega
lemma oZ (d:aO) (hd:d.rD) (Z:Fin d.n→D)
    (l5:∀ t,1≤d.lv t→Z t=⁅Z (d.df t).1,Z (d.df t).2⁆):
    ∀ t,Z t∈lcs D (d.lv t):=by
 refine Lb ?_
 intro t ih
 by_cases h0:d.lv t=0
 · rw[h0,lcs_zero]
   exact ZQ _
 · have h1:1≤d.lv t:=by omega
   have aep:=ih (d.df t).1 (abG d hd t h1)
   rw[← hd.yW t h1,l5 t h1]
   exact a9 aep _
lemma C9 (d:aO) (hd:d.rD) (Z:Fin d.n→D)
    (d6:ZA (ZF Z)=⊤) (hN:∃ N,lcs D N=⊥)
    (l5:∀ t,1≤d.lv t→Z t=⁅Z (d.df t).1,Z (d.df t).2⁆)
    (abS:∀ i k,d.lv i=0→d.lv k=0→
      ⁅Z i,Z k⁆∈ZA (i9 d Z 1)⊔lcs D 2)
    (acH:∀ t k:Fin d.n,d.lv t=1→k.val≤(d.df t).2.val→
      ⁅Z t,Z k⁆∈ZA (i9 d Z 2)⊔lcs D 3)
    (ab0:∀ t k:Fin d.n,2≤d.lv t→k.val<d.s→
      ⁅Z t,Z k⁆∈ZA (i9 d Z (d.lv t+1))⊔lcs D (d.lv t+2)):
    ∀ w,1≤w→lcs D w≤ZA (Z '' {u | w≤d.lv u}):=by
  have j8:= oZ d hd Z l5
  have hu:∀ k:Fin d.n,dL d Z k.val=Z k:=Mo d Z
  have hP:∀ ab∈JM d,ab.1<ab.2∧ab.2<d.s:=by intro ab hab;obtain ⟨t,ht,rfl⟩:=(y6 d).mp hab;exact ⟨XQ.mp (hd.pW t ht),hd.k6 t (by omega)⟩
  have Gv:i9 d Z 1=(λab:ℕ×ℕ=> ⁅dL d Z ab.1,dL d Z ab.2⁆) '' JM d:=by
    ext x;constructor
    · rintro ⟨t,ht,rfl⟩
      have jc:d.lv t=1:=ht
      refine ⟨((d.df t).1.val,(d.df t).2.val),(y6 d).mpr ⟨t,jc,rfl⟩,?_⟩
      show ⁅dL d Z (d.df t).1.val,dL d Z (d.df t).2.val⁆=Z t
      rw[hu,hu,l5 t (by omega)]
    · rintro ⟨ab,hab,rfl⟩
      obtain ⟨t,ht,rfl⟩:=(y6 d).mp hab
      refine ⟨t,ht,?_⟩
      show Z t=⁅dL d Z (d.df t).1.val,dL d Z (d.df t).2.val⁆
      rw[hu,hu]
      exact l5 t (by omega)
  have lU:∀ w,1≤w→∀ x∈i9 d Z (w+1),∃ y∈ZA (i9 d Z w),
      ∃ b<d.s,x =⁅y,dL d Z b⁆:=by
   intro w hw x hx
   obtain ⟨t,ht,rfl⟩:=hx
   have jc:d.lv t=w+1:=ht
   have h1:1≤d.lv t:=by omega
   have ha:d.lv (d.df t).1=w:=by have:=hd.yW t h1; omega
   refine ⟨Z (d.df t).1,ZD ⟨(d.df t).1,ha,rfl⟩,(d.df t).2.val,
     hd.k6 t h1,?_⟩
   rw[hu]
   exact l5 t h1
  have Bp:ZA (i9 d Z 0)⊔lcs D 1=⊤:=by
   rw[Yo, ← d6,ZE];rintro _ ⟨t,rfl⟩;by_cases h0:d.lv t=0
   · exact ZL (ZD ⟨t,h0,rfl⟩)
   · exact ZO (bC (D:=D) (show 1≤d.lv t by omega) (j8 t))
  have hH1:∀ x∈i9 d Z 0,∀ y∈i9 d Z 0,
      ⁅x,y⁆∈ZA (i9 d Z 1)⊔lcs D 2:=by
   rintro _ ⟨i,hi,rfl⟩ _ ⟨k,hk,rfl⟩
   exact abS i k hi hk
  have hH2:∀ ab∈JM d,∀ k≤ab.2,⁅⁅dL d Z ab.1,dL d Z ab.2⁆,dL d Z k⁆∈
      ZA (i9 d Z 2)⊔lcs D 3:=by
   intro ab hab k hk
   obtain ⟨t,ht,rfl⟩:=(y6 d).mp hab
   have kW:k≤(d.df t).2.val:=hk
   have CX:k<d.n:=by
    have:=hd.k6 t (by omega)
    have:=hd.zO;omega
   show ⁅⁅dL d Z (d.df t).1.val,dL d Z (d.df t).2.val⁆,dL d Z k⁆∈_
   rw[hu,hu, ← l5 t (by omega),tP d Z CX]
   exact acH t ⟨k,CX⟩ ht kW
  have hH3:∀ w,2≤w→∀ x∈i9 d Z w,∀ k<d.s,
      ⁅x,dL d Z k⁆∈ZA (i9 d Z (w+1))⊔lcs D (w+2):=by
   rintro w hw _ ⟨t,ht,rfl⟩ k hk
   have jc:d.lv t=w:=ht
   have CX:k<d.n:=lt_of_lt_of_le hk hd.zO
   rw[tP d Z CX]
   have acd:=ab0 t ⟨k,CX⟩ (by omega) hk
   rwa[jc]at acd
  obtain ⟨N,hN⟩:=hN
  have Nj:=KT d.s (dL d Z) (i9 d Z 0) (JM d) (i9 d Z) hP Gv lU Bp hH1 hH2 hH3 N hN
  intro w hw
  refine W0 (Nj w hw) ?_
  rw[ZE]
  intro x hx
  simp only[Set.mem_iUnion,OC,exists_prop]at hx
  obtain ⟨v,hv,t,ht,rfl⟩:=hx
  have jc:d.lv t=v:=ht
  exact ZD ⟨t,(show w≤d.lv t by omega),rfl⟩
lemma Jm [Finite D] {p:ℕ} (hp:0<p) (d:aO) (hd:d.Valid)
    (Z:Fin d.n→D) (d6:ZA (ZF Z)=⊤) (hN:∃ N,lcs D N=⊥)
    (l5:∀ t,1≤d.lv t→Z t=⁅Z (d.df t).1,Z (d.df t).2⁆)
    (hpow:∀ t,Z t^(p^d.a t)∈ZA (Z '' {u | d.prec t u}))
    (hc0:∀ t k,d.lv t=0→d.lv k=0→t<k→
      ⁅Z t,Z k⁆∈ZA (Z '' {u | d.lv t<d.lv u}))
    (l9:∀ t k:Fin d.n,d.lv t=1→k.val≤(d.df t).2.val→
      ⁅Z t,Z k⁆∈ZA (Z '' {u | d.lv t<d.lv u}))
    (vQ:∀ t k:Fin d.n,2≤d.lv t→k.val<d.s→
      ⁅Z t,Z k⁆∈ZA (Z '' {u | d.lv t<d.lv u})):
    ZB D ≤p^(∑ t,d.a t):=by
  have j8:= oZ d hd.torD Z l5
  have qo:∀ (P Q:Fin d.n→Prop),(∀ u,P u→Q u)→
      ZA (Z '' {u | P u})≤ZA (Z '' {u | Q u}):=
    λP Q h=>ZW (by rintro _ ⟨u,hu,rfl⟩; exact ⟨u,h u hu,rfl⟩)
  have Nk:∀ w,1≤w→ZA (Z '' {u | w≤d.lv u})≤
      ZA (i9 d Z w)⊔lcs D (w+1):=by
    intro w hw
    rw[ZE]
    rintro _ ⟨t,ht,rfl⟩
    have jc:w≤d.lv t:=ht
    rcases XZ w (d.lv t) with afY | F8
    · exact ZO (bC (D:=D) (show w+1≤d.lv t by omega) (j8 t))
    · exact ZL (ZD ⟨t,le_antisymm F8 jc,rfl⟩)
  have abS:∀ i k,d.lv i=0→d.lv k=0→
      ⁅Z i,Z k⁆∈ZA (i9 d Z 1)⊔lcs D 2:=by
   intro i k gI kW
   rcases UA i k with hik | rfl | hki
   · exact Nk 1 YJ (qo _ _ (λu hu=>by omega) (hc0 i k gI kW hik))
   · rw[commutatorElement_self]
     exact one_mem _
   · rw[← commutatorElement_inv]
     exact inv_mem (Nk 1 YJ (qo _ _ (λu hu=>by omega) (hc0 k i kW gI hki)))
  have acH:∀ t k:Fin d.n,d.lv t=1→k.val≤(d.df t).2.val→
      ⁅Z t,Z k⁆∈ZA (i9 d Z 2)⊔lcs D 3:=λt k ht hk=>
    Nk 2 (by omega) (qo _ _ (λu hu=>by omega) (l9 t k ht hk))
  have ab0:∀ t k:Fin d.n,2≤d.lv t→k.val<d.s→
      ⁅Z t,Z k⁆∈ZA (i9 d Z (d.lv t+1))⊔lcs D (d.lv t+2):=by
   intro t k ht hk
   have acd:=Nk (d.lv t+1) (by omega)
     (qo _ _ (λu hu=>by omega) (vQ t k ht hk))
   rwa[show d.lv t+1+1=d.lv t+2 by omega]at acd
  have f9:=C9 d hd.torD Z d6 hN l5 abS acH ab0
  have tZ:∀ t u,d.prec t u→
      Z t *Z u*(Z t)⁻¹∈ZA (Z '' {u | d.prec t u}):=by
    intro t u htu
    have he:Z t *Z u*(Z t)⁻¹=⁅Z t,Z u⁆*Z u:=by simp only[commutatorElement_def];group
    rw[he]
    refine mul_mem ?_ (ZD ⟨u,htu,rfl⟩)
    have h1:= f9 (d.lv u+1) (by omega) (bF (Z t) (j8 u))
    refine qo _ _ (λu' pj=>?_) h1
    have aeI:d.lv u+1≤d.lv u':=pj
    have ae2:d.lv t<d.lv u∨(d.lv t=d.lv u∧u.val<t.val):=htu
    exact XC (by omega)
  have c_:=zj Z (λt=>p^d.a t) (λt=>Y8 hp _) d.prec
    d.FL d.BT d.GO hpow tZ Za (λ_ _ _ _=>Zd _)
  have qu:∏ t∈(Za:Finset (Fin d.n)),(λt=>p^d.a t) t=
      p^(∑ t,d.a t):=XF _ _ _
  rw[Vc,Rg,d6,Yv]at c_
  exact c_.trans (VG qu)
end CardData
section Rigid
variable {G G':Type u} [Group G] [Group G']
lemma Fo [Finite G] [Finite G'] [XP G] [XP G']
    {p:ℕ} (hp:0<p) (d:aO) (hd:d.Valid) (X:Fin d.n→G) (X':Fin d.n→G')
    (h:iE p d X) (h':iE p d X'):
    ZB (diagSub X X')≤p^(∑ t,d.a t):=by
 have hF:∀ e,qQ X X' (gQ (jG X X') e)=gQ X e:=λe=>aac _ _ _
 have hS:∀ e,qI X X' (gQ (jG X X') e)=gQ X' e:=λe=>aac _ _ _
 have nV:∀ (x:diagSub X X') (e:Fin d.n→ℕ),qQ X X' x =gQ X e→
     qI X X' x =gQ X' e→x =gQ (jG X X') e:=by
  intro x e h1 h2
  apply Qy X X'
  · rw[h1,hF]
  · rw[h2,hS]
 refine Jm hp d hd (jG X X') (Ja X X') ?_ ?_ ?_ ?_ ?_ ?_
 · exact Yl.mp inferInstance
 · intro t ht
   apply Qy X X'
   · simp only[Yf,pG]
     exact h.G9 t ht
   · simp only[Yf,p9]
     exact h'.G9 t ht
 · intro t
   rw [nV (jG X X' t^(p^d.a t)) (d.b t) (by simp only[map_pow,pG]; exact h.pow t)
     (by simp only[map_pow,p9]; exact h'.pow t)]
   exact wO _ _ _ (λu hu=>hd.Jj t u hu)
 · intro t k ht hk Qg
   rw [nV ⁅jG X X' t,jG X X' k⁆ (d.c t k) (by simp only[Yf,pG]; exact h.E0 t k ht hk Qg)
     (by simp only[Yf,p9]; exact h'.E0 t k ht hk Qg)]
   exact wO _ _ _ (λu hu=>hd.Aa t k u hu)
 · intro t k ht hk
   rw [nV ⁅jG X X' t,jG X X' k⁆ (d.c t k) (by simp only[Yf,pG]; exact h.Kp t k ht hk)
     (by simp only[Yf,p9]; exact h'.Kp t k ht hk)]
   exact wO _ _ _ (λu hu=>hd.Aa t k u hu)
 · intro t k ht hk
   rw [nV ⁅jG X X' t,jG X X' k⁆ (d.c t k) (by simp only[Yf,pG]; exact h.JP t k ht hk)
     (by simp only[Yf,p9]; exact h'.JP t k ht hk)]
   exact wO _ _ _ (λu hu=>hd.Aa t k u hu)
lemma Mx {p:ℕ} (hp:p.Prime) [Finite G] [Finite G'] (d:aO)
    (hd:d.Valid) (X:Fin d.n→G) (X':Fin d.n→G') (h:iE p d X)
    (h':iE p d X'):Nonempty (G≃*G'):=by
 have:Fact p.Prime:=⟨hp⟩
 have:XP G:=(Z9 h.card).isNilpotent
 have:XP G':=(Z9 h'.card).isNilpotent
 have hK:=Fo hp.pos d hd X X' h h'
 have uZ:TA (qQ X X'):=
   (NG X X' h.gen).bijective_of_nat_card_le (by rw[h.card]; exact hK)
 have vT:TA (qI X X'):=
   (Qk X X' h'.gen).bijective_of_nat_card_le (by rw[h'.card]; exact hK)
 exact ⟨(Ry (qQ X X') uZ).symm.trans
   (Ry (qI X X') vT)⟩
end Rigid
section Layers
variable {G:Type u} [Group G]
def jF (d:aO) (w j:ℕ):Set (Fin d.n):=
  {u | w<d.lv u∨(w=d.lv u∧u.val<j)}
lemma d7 (d:aO) {w j:ℕ} {u:Fin d.n}:
    u∈jF d w j↔w<d.lv u∨(w=d.lv u∧u.val<j):=Vr
noncomputable def fo (p:ℕ) (d:aO) (X:Fin d.n→G) (t:Fin d.n):ℕ:=
  sInf {a:ℕ | X t^(p^a)∈ZA (X '' jF d (d.lv t) t.val)}
def CR (p:ℕ) (d:aO) (X:Fin d.n→G) (w j:ℕ):Prop:=
  ∀ z∈ZA (X '' jF d w j),∃ e:Fin d.n→ℕ,
    (∀ u,e u≠0→u∈jF d w j)∧(∀ u,e u<p^fo p d X u)∧z=gQ X e
variable {p m:ℕ} (d:aO) (X:Fin d.n→G)
lemma pZ [Finite G] (hG:ZB G=p^m) (t:Fin d.n):
    X t^(p^fo p d X t)∈ZA (X '' jF d (d.lv t) t.val):=by
 have dY:{a:ℕ | X t^(p^a)∈ZA (X '' jF d (d.lv t) t.val)}.Nonempty:=by refine ⟨m,?_⟩;show X t^(p^m)∈ZA (X '' jF d (d.lv t) t.val);rw[← hG,T7];exact one_mem _
 exact Ww dY
lemma aaq [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (t:Fin d.n) (k:ℕ)
    (C4:0<k) (hk:k<p^fo p d X t):
    X t^k∉ZA (X '' jF d (d.lv t) t.val):=by
 intro cQ
 have h2:X t^(p^m)∈ZA (X '' jF d (d.lv t) t.val):=by rw[← hG,T7];exact one_mem _
 obtain ⟨e, -,he⟩:=(Yw hp).mp (Nat.gcd_dvd_right k (p^m))
 have h3:X t^(Nat.gcd k (p^m))∈ZA (X '' jF d (d.lv t) t.val):=by
  have h4:X t^((Nat.gcd k (p^m):ℕ):ℤ)∈
      ZA (X '' jF d (d.lv t) t.val):=by
   rw[OZ,Oj,Tz,Tz,Wt,Wt]
   exact mul_mem (Ol cQ _) (Ol h2 _)
  rwa[Wt]at h4
 rw[he]at h3
 have cT:fo p d X t≤e:=Wj h3
 have xP:p^e∣k:=by rw[← he];exact Nat.gcd_dvd_left k (p^m)
 have h5:p^e≤k:=Nat.le_of_dvd C4 xP
 have h6:p^fo p d X t≤p^e:=Zq hp.pos cT
 exact absurd (lt_of_lt_of_le (Vq h5 hk) h6) (Um _)
lemma F7 (j8:∀ t,X t∈lcs G (d.lv t))
    (f9:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})) (w j:ℕ):
    (ZA (X '' jF d w j)).Normal:=by
  refine eo (n:=w) ?_ ?_
  · refine (f9 (w+1) (by omega)).trans (ZW ?_)
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨u,XC hu,rfl⟩
  · rw[ZE]
    rintro _ ⟨u,hu,rfl⟩
    have pj:=(d7 d).mp hu
    exact bC (D:=G) (show w≤d.lv u by omega) (j8 u)
lemma L9 {w j w' j':ℕ} (h:jF d w j=jF d w' j') (H:CR p d X w' j'):
    CR p d X w j:=by
 unfold CR at *
 rw[h]
 exact H
lemma abl (hp:0<p) {w:ℕ} (j:ℕ) (h:∀ u:Fin d.n,d.lv u<w):
    CR p d X w j:=by
 intro z hz
 have adh:jF d w j= ∅ :=by ext u;simp only[d7,UN,iff_false];have:=h u;omega
 rw[adh,O0,RU,WX]at hz
 refine ⟨λ_=> 0,λu hu=> (hu rfl).elim,λu=>Y8 hp _,?_⟩
 rw[hz,acE]
lemma acs {w:ℕ} (H:CR p d X (w+1) d.n):CR p d X w 0:=by
 refine L9 d X ?_ H;ext u;simp only[d7];have:=u.isLt;constructor
 · intro h
   omega
 · intro h
   omega
lemma abV [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (hd:d.rD)
    (j8:∀ t,X t∈lcs G (d.lv t))
    (f9:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})) {w j:ℕ}
    (hj:CR p d X w j) (h0:CR p d X w 0):CR p d X w (j+1):=by
  have f8:∀ u v:Fin d.n,d.lv u<d.lv v→u<v:=by intro u v h;by_contra hc;have:=hd.mono v u (not_lt.mp hc);omega
  by_cases nW:∃ t:Fin d.n,t.val=j∧d.lv t=w
  swap
  · refine L9 d X ?_ hj
    ext u
    simp only[d7]
    constructor
    · rintro (h | ⟨h1,h2⟩)
      · exact XC h
      · refine XS ⟨h1,?_⟩
        rcases XZ u.val j with h3 | h3
        · exact h3
        · exact absurd ⟨u,by omega,h1.symm⟩ nW
    · rintro (h | ⟨h1,h2⟩)
      · exact XC h
      · exact XS ⟨h1,by omega⟩
  obtain ⟨t,rfl,rfl⟩:=nW
  intro z hz
  have hq:0<p^fo p d X t:=Y8 hp.pos _
  have hK:=F7 d X j8 f9 (d.lv t) t.val
  have hS:X '' jF d (d.lv t) (t.val+1)⊆
      insert (X t) ((ZA (X '' jF d (d.lv t) t.val):Subgroup G):Set G):=by
   rintro _ ⟨u,hu,rfl⟩
   by_cases qM:u=t
   · rw[qM]
     exact Rb _ _
   · refine U7 _ (ZD ⟨u,?_,rfl⟩)
     have pj:=(d7 d).mp hu
     have dY:u.val≠t.val:=λh=>qM (YU h)
     exact (d7 d).mpr (by omega)
  obtain ⟨y,hy,k,rfl⟩:=qL _ (X t) _ hq (λy hy=>hK.conj_mem y hy (X t))
    (pZ d X hG t) _ hS z hz
  obtain ⟨y',JJ,k',kW,hyk⟩:∃ y'∈ZA (X '' jF d (d.lv t) t.val),
      ∃ k'<p^fo p d X t,y *X t^k=y'*X t^k':=
    ⟨y *(X t^(p^fo p d X t))^(k/p^fo p d X t),
      mul_mem hy (pow_mem (pZ d X hG t) _),k % p^fo p d X t,VT _ hq,
      by rw[Uq, ← WP, ← XX,W7]⟩
  rw[hyk]
  obtain ⟨e',NC,aeE,rfl⟩:=hj y' JJ
  have oC :gQ X e'=gQ X (λu=>if d.lv u=d.lv t then e' u else 0)*
      gQ X (λu=>if d.lv u=d.lv t then 0 else e' u):=by
    rw[Lv]
    · congr 1
      funext u
      simp only[Vz]
      split_ifs<;>simp
    · intro u v hu hv
      apply f8
      have hu1:d.lv u=d.lv t:=by
       by_contra hc;apply hu;show (if d.lv u=d.lv t then e' u else 0)=0
       rw[if_neg hc]
      have Qj:d.lv v≠d.lv t∧e' v≠0:=by
       by_cases hc:d.lv v=d.lv t
       · exfalso
         apply hv
         show (if d.lv v=d.lv t then 0 else e' v)=0
         rw[if_pos hc]
       · refine ⟨hc,λh0=>hv ?_⟩
         show (if d.lv v=d.lv t then 0 else e' v)=0
         rw[if_neg hc,h0]
      have:=(d7 d).mp (NC v Qj.2)
      omega
  have ad9:gQ X (λu=>if d.lv u=d.lv t then 0 else e' u)∈
      ZA (X '' jF d (d.lv t) 0):=by
    refine wO X _ _ (λv hv=>?_)
    have Qj:d.lv v≠d.lv t∧e' v≠0:=by
     by_cases hc:d.lv v=d.lv t
     · exfalso
       apply hv
       show (if d.lv v=d.lv t then 0 else e' v)=0
       rw[if_pos hc]
     · refine ⟨hc,λh0=>hv ?_⟩
       show (if d.lv v=d.lv t then 0 else e' v)=0
       rw[if_neg hc,h0]
    have:=(d7 d).mp (NC v Qj.2)
    exact (d7 d).mpr (by omega)
  have hh:(X t^k')⁻¹*gQ X (λu=>if d.lv u=d.lv t then 0 else e' u)*X t^k'∈
      ZA (X '' jF d (d.lv t) 0):=by
    have:=(F7 d X j8 f9 (d.lv t) 0).conj_mem _ ad9 (X t^k')⁻¹
    rwa[inv_inv]at this
  obtain ⟨eH,hHS,hHb,hH⟩:=h0 _ hh
  have h1:∀ u v,(λu=>if d.lv u=d.lv t then e' u else 0) u≠0→delta t k' v≠0→
      u<v:=by
    intro u v hu hv
    have hvt:v=t:=by
     by_contra hc;apply hv;show (if v=t then k' else 0)=0
     rw[if_neg hc]
    have hu1:d.lv u=d.lv t∧e' u≠0:=by
     by_cases hc:d.lv u=d.lv t
     · refine ⟨hc,λh0=>hu ?_⟩
       show (if d.lv u=d.lv t then e' u else 0)=0
       rw[if_pos hc,h0]
     · exfalso
       apply hu
       show (if d.lv u=d.lv t then e' u else 0)=0
       rw[if_neg hc]
    have:=(d7 d).mp (NC u hu1.2)
    rw[hvt,XQ]
    omega
  have h2:∀ u v,((λu=>if d.lv u=d.lv t then e' u else 0)+delta t k') u≠0→
      eH v≠0→u<v:=by
    intro u v hu hv
    apply f8
    have Me:=(d7 d).mp (hHS v hv)
    have pj:d.lv u=d.lv t:=by
     by_contra hc;have qM:u≠t:=λh=>hc (by rw[h])
     apply hu;simp only[Vz,delta,if_neg hc,if_neg qM,add_zero]
    omega
  refine ⟨(λu=>if d.lv u=d.lv t then e' u else 0)+delta t k'+eH,?_,?_,?_⟩
  · intro u hu
    rw[d7]
    by_cases h3:eH u=0
    · by_cases qM:u=t
      · right
        rw[qM]
        exact ⟨rfl,by omega⟩
      · have hL:(if d.lv u=d.lv t then e' u else 0)≠0:=by intro h0;apply hu;simp only[Vz,delta,if_neg qM,h3,add_zero,h0]
        by_cases hc:d.lv u=d.lv t
        · rw[if_pos hc]at hL
          have:=(d7 d).mp (NC u hL)
          omega
        · rw[if_neg hc]at hL
          exact absurd rfl hL
    · have:=(d7 d).mp (hHS u h3)
      omega
  · intro u
    show (if d.lv u=d.lv t then e' u else 0)+delta t k' u+eH u<p^fo p d X u
    by_cases hc:d.lv u=d.lv t
    · have hH0:eH u=0:=by by_contra dY;have:=(d7 d).mp (hHS u dY);omega
      by_cases qM:u=t
      · have he0:e' u=0:=by by_contra dY;have:=(d7 d).mp (NC u dY);rw[qM]at this;omega
        rw[if_pos hc,he0,hH0,qM]
        simpa[delta] using kW
      · rw[if_pos hc,hH0]
        simpa[delta,qM] using aeE u
    · have qM:u≠t:=λh=>hc (by rw[h])
      rw[if_neg hc]
      simpa[delta,qM] using hHb u
  · rw[← Lv X _ eH h2, ← Lv X _ (delta t k') h1,Ml, ← hH,oC]
    group
lemma KY [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (hd:d.rD)
    (j8:∀ t,X t∈lcs G (d.lv t))
    (f9:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})):
    ∀ w j,CR p d X w j:=by
  obtain ⟨M,hM⟩:∃ M,∀ u:Fin d.n,d.lv u<M:=
    ⟨Za.sup d.lv+1,λu=>VK (Ot (Zd u))⟩
  have key:∀ k w,M≤w+k→∀ j,CR p d X w j:=by
   intro k;induction k with
   | zero=>
     intro w hw j
     exact abl d X hp.pos j (λu=>lt_of_lt_of_le (hM u) (by omega))
   | succ k ih=>
     intro w hw
     have h0:CR p d X w 0:=acs d X (ih (w+1) (by omega) d.n)
     intro j
     induction j with
     | zero=>exact h0
     | succ j ihj=>exact abV d X hp hG hd j8 f9 ihj h0
  exact λw j=>key M w (by omega) j
lemma Lm [Finite G] (hp:p.Prime) (hG:ZB G=p^m)
    (d6:ZA (ZF X)=⊤) (j8:∀ t,X t∈lcs G (d.lv t))
    (f9:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})):
    ZB G=p^(∑ t,fo p d X t):=by
  have qu:∏ t∈(Za:Finset (Fin d.n)),(λt=>p^fo p d X t) t=
      p^(∑ t,fo p d X t):=XF _ _ _
  have tZ:∀ t u,d.prec t u→
      X t *X u*(X t)⁻¹∈ZA (X '' {u | d.prec t u}):=by
    intro t u htu
    have he:X t *X u*(X t)⁻¹=⁅X t,X u⁆*X u:=by simp only[commutatorElement_def];group
    rw[he]
    refine mul_mem ?_ (ZD ⟨u,htu,rfl⟩)
    have h1:= f9 (d.lv u+1) (by omega) (bF (X t) (j8 u))
    refine ZW ?_ h1
    rintro _ ⟨u',pj,rfl⟩
    refine ⟨u',?_,rfl⟩
    have aeI:d.lv u+1≤d.lv u':=pj
    have ae2:d.lv t<d.lv u∨(d.lv t=d.lv u∧u.val<t.val):=htu
    exact XC (by omega)
  have cT:=zj X (λt=>p^fo p d X t) (λt=>Y8 hp.pos _) d.prec
    d.FL d.BT d.GO (λt=>pZ d X hG t) tZ Za
    (λ_ _ _ _=>Zd _)
  have F8:=Ky X (λt=>p^fo p d X t) d.prec d.BT d.GO
    (λt k C4 hk=>aaq d X hp hG t k C4 hk) Za
    (λ_ _ _ _=>Zd _)
  rw[Vc,Rg,d6,Yv]at cT F8
  rw[← qu]
  exact le_antisymm cT F8
lemma MY [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (hd:d.rD)
    (d6:ZA (ZF X)=⊤)
    (l5:∀ t,1≤d.lv t→X t=⁅X (d.df t).1,X (d.df t).2⁆)
    (f9:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})):
    ∃ (b:Fin d.n→Fin d.n→ℕ) (c:Fin d.n→Fin d.n→Fin d.n→ℕ),
      ({ d with a:= fo p d X,b:=b,c:= c }:aO).Valid∧
      ({ d with a:= fo p d X,b:=b,c:= c }:aO).Bounded p∧
      iE p ({ d with a:= fo p d X,b:=b,c:= c }:aO) X:=by
  have j8:= oZ d hd X l5
  have hnf:=KY d X hp hG hd j8 f9
  have hb:∀ t,∃ e:Fin d.n→ℕ,(∀ u,e u≠0→d.prec t u)∧
      (∀ u,e u<p^fo p d X u)∧X t^(p^fo p d X t)=gQ X e:=
    λt=>hnf (d.lv t) t.val _ (pZ d X hG t)
  have hc:∀ t k,∃ e:Fin d.n→ℕ,(∀ u,e u≠0→d.lv t<d.lv u)∧
      (∀ u,e u<p^fo p d X u)∧⁅X t,X k⁆=gQ X e:=by
   intro t k
   have cQ:⁅X t,X k⁆∈ZA (X '' jF d (d.lv t) 0):=by
    have h1:= f9 (d.lv t+1) (by omega) (a9 (j8 t) (X k))
    refine ZW ?_ h1;rintro _ ⟨u,hu,rfl⟩;exact ⟨u,XC hu,rfl⟩
   obtain ⟨e,he1,he2,he3⟩:=hnf _ _ _ cQ
   refine ⟨e,λu hu=>?_,he2,he3⟩
   have:=(d7 d).mp (he1 u hu)
   omega
  choose b hb using hb
  choose c hc using hc
  refine ⟨b,c,?_,⟨λt u=> (hb t).2.1 u,λt k u=> (hc t k).2.1 u⟩,?_⟩
  · exact ⟨⟨hd.mono,hd.zO,hd.core,hd.yW,hd.k6,hd.pW⟩,
      λt u h=> (hb t).1 u h,λt k u h=> (hc t k).1 u h⟩
  · exact ⟨Lm d X hp hG d6 j8 f9,d6,l5,λt=> (hb t).2.2,
      λt k _ _ _=> (hc t k).2.2,λt k _ _=> (hc t k).2.2,λt k _ _=> (hc t k).2.2⟩
end Layers
section Frattini
variable {G:Type u} [Group G]
def adz (A B:Subgroup G) [B.Normal] (p:ℕ)
    (hc:∀ x∈A,∀ y∈A,ZG B x*ZG B y=
      ZG B y *ZG B x):Subgroup (G⧸B) where
  carrier :={z | ∃ a∈A,z=ZG B a^p}
  mul_mem':=by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    show ∃ c∈A,ZG B a^p*ZG B b^p=
      ZG B c^p
    refine ⟨a*b,A.mul_mem ha hb,?_⟩;rw[YN,Commute.mul_pow (hc a ha b hb) p]
  one_mem':=by show ∃ c∈A,(1:G⧸B)=ZG B c^p;exact ⟨1,A.one_mem,by rw[WO,one_pow]⟩
  inv_mem':=by rintro _ ⟨a,ha,rfl⟩;show ∃ c∈A,(ZG B a^p)⁻¹=ZG B c^p;exact ⟨a⁻¹,A.inv_mem ha,by rw[WA,inv_pow]⟩
lemma D9 [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m)
    (A B:Subgroup G) [B.Normal] (ND:∀ x∈A,∀ y∈A,⁅x,y⁆∈B)
    (h:A≤B⊔ZA (ZF (λg:A=> (g:G)^p))):A≤B:=by
  classical
  have:Fact p.Prime:=⟨hp⟩
  have:Finite (G⧸B):=Zl _ (YP B)
  have kB:∀ g:G,ZG B g=1↔g∈B:=λg=>by rw[← Zn,Yd]
  have hc:∀ x∈A,∀ y∈A,ZG B x*ZG B y=
      ZG B y *ZG B x:=by
   intro x hx y hy
   have h1:ZG B ⁅x,y⁆=1:=(kB _).mpr (ND x hx y hy)
   rw[Yf]at h1
   exact commutatorElement_eq_one_iff_mul_comm.mp h1
  have cT:A≤(adz A B p hc).comap (ZG B):=by
   refine h.trans (sup_le ?_ ?_)
   · intro b hb
     show ∃ a'∈A,ZG B b=ZG B a' ^p
     exact ⟨1,A.one_mem,by rw[WO,one_pow,(kB b).mpr hb]⟩
   · rw[ZE]
     rintro _ ⟨g,rfl⟩
     show ∃ a'∈A,ZG B ((g:G)^p)=ZG B a' ^p
     exact ⟨g,g.2,by rw[map_pow]⟩
  have hAQ:∀ a∈A,∃ a'∈A,ZG B a=ZG B a' ^p:=
    λa ha=>cT ha
  have kq:Zt (λz:A.map (ZG B)=>
      (⟨(z:G⧸B)^p,pow_mem z.2 p⟩:A.map (ZG B))):=by
    rintro ⟨y,hy⟩
    obtain ⟨a,ha,rfl⟩:=Zp.mp hy
    obtain ⟨a',v8,he⟩:=hAQ a ha
    exact ⟨⟨ZG B a',V8 _ v8⟩,Zm he.symm⟩
  have eW:=Finite.injective_iff_surjective.mpr kq
  intro a ha
  rw[← kB]
  by_contra dY
  obtain ⟨k,hk⟩:=(Z9 hG).to_quotient B (ZG B a)
  have nW:∃ k,ZG B a^p^k=1:=⟨k,hk⟩
  obtain ⟨k0,nY,og⟩:∃ k0,ZG B a^p^k0=1∧
      ∀ j<k0,ZG B a^p^j≠1:=
    ⟨Nat.find nW,Nat.find_spec nW,λj hj=>Nat.find_min nW hj⟩
  have C4:k0≠0:=by rintro rfl;rw[XB,pow_one]at nY;exact dY nY
  have hz:(ZG B a^p^(k0 - 1))^p=1:=by rw[← WP, ← X8,show k0 - 1+1=k0 by omega,nY]
  have hzA:ZG B a^p^(k0 - 1)∈A.map (ZG B):=
    pow_mem (V8 _ ha) _
  have heq:(⟨_,hzA⟩:A.map (ZG B))=⟨1,one_mem _⟩:=by apply eW;apply Zm;show (ZG B a^p^(k0 - 1))^p=(1:G⧸B)^p;rw[hz,one_pow]
  exact og (k0 - 1) (by omega) (congrArg Y4 heq)
def dH (p:ℕ) (G:Type u) [Group G]:ℕ→ Subgroup G
  | 0=>cD p G
  | w+1=>lcs G (w+2)⊔ZA (ZF (λg:lcs G (w+1)=> (g:G)^p))
lemma dK (p:ℕ):∀ w,lcs G (w+1)≤dH p G w
  | 0=>by show lcs G 1≤ cD p G;rw[← dE];exact YB
  | _+1=>Wr
lemma pU (p:ℕ) (w:ℕ):dH p G (w+1)≤lcs G (w+1):=by
 show lcs G (w+2)⊔ZA (ZF (λg:lcs G (w+1)=> (g:G)^p))≤
   lcs G (w+1)
 refine sup_le (bC (by omega)) ?_
 rw[ZE];rintro _ ⟨g,rfl⟩;exact pow_mem g.2 p
lemma rP (p:ℕ):∀ (w:ℕ) (x:G),x∈lcs G w→x^p∈dH p G w
  | 0,x,_=>gP p x
  | w+1,x,hx =>ZO (ZD ⟨⟨x,hx⟩,rfl⟩)
lemma jX (p:ℕ) (w:ℕ) (T:Set G) (hT:T⊆lcs G w):
    (ZA T⊔dH p G w).Normal:=by
 rcases w with _ | w
 · exact q9 ((dK p 0).trans YB)
 · exact eo (n:=w+1) ((dK p (w+1)).trans YB)
     (sup_le ((ZE _).mpr hT) (pU p w))
lemma BU [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) (w:ℕ)
    (T:Set G) (hT:T⊆lcs G (w+1))
    (h:lcs G (w+1)≤ZA T⊔dH p G (w+1)):
    lcs G (w+1)≤ZA T⊔lcs G (w+2):=by
 have hN:(ZA T⊔lcs G (w+2)).Normal:=
   eo (n:=w+1) YB
     (sup_le ((ZE _).mpr hT) (bC (by omega)))
 refine D9 hp hG (lcs G (w+1)) _ ?_ ?_
 · intro x hx y hy
   have h1:=d8 hx hy
   exact ZO
     (bC (D:=G) (show w+2≤w+1+(w+1)+1 by omega) h1)
 · rw[sup_assoc]
   exact h
lemma lP [Finite G] {p:ℕ} (hp:0<p) (M:Subgroup G) (x:ℕ→G)
    (hN:∀ j,(ZA (x '' ZJ j)⊔M).Normal) (Mr :∀ j,x j^p∈M):
    ∀ j,ZB (ZA (x '' ZJ j)⊔M:Subgroup G)≤p^j*ZB M:=by
 intro j
 induction j with
 | zero=>
   have cT:ZA (x '' ZJ 0)⊔M≤M:=by refine sup_le ?_ YJ;rw[ZE];rintro _ ⟨i,hi,rfl⟩;exact absurd (Y5.mp hi) (Xq i)
   rw[XB,W6]
   exact YK cT
 | succ j ih=>
   have:=hN j
   have cT:ZA (x '' ZJ (j+1))⊔M≤
       (ZA (x '' ZJ j)⊔M)⊔YZ (x j):=by
    refine sup_le ?_ (YB.trans Wr)
    rw[ZE]
    rintro _ ⟨i,hi,rfl⟩
    have gI:i<j+1:=Y5.mp hi
    by_cases hij:i<j
    · exact ZL (ZL
        (ZD ⟨i,Y5.mpr hij,rfl⟩))
    · rw[show i=j by omega]
      exact ZO (Xl (x j))
   have h1:=YK cT
   have h2:=sI (K:=ZA (x '' ZJ j)⊔M) hp
     (ZO (Mr j))
   have h3:p*ZB (ZA (x '' ZJ j)⊔M:Subgroup G)≤
       p*(p^j*ZB M):=Zw YJ ih
   have e:p*(p^j*ZB M)=p^(j+1)*ZB M:=by rw[X8];ring
   rw[← e]
   exact h1.trans (h2.trans h3)
end Frattini
section Greedy
variable {G:Type u} [Group G]
open Classical in
noncomputable def dD (c:ℕ→G) (K:Subgroup G):ℕ→Finset ℕ
  | 0=> ∅
  | j +1=>if c j∈ZA (c '' (dD c K j:Set ℕ))⊔K then dD c K j
      else insert j (dD c K j)
lemma q6 (c:ℕ→G) (K:Subgroup G) (j:ℕ):
    (dD c K (j+1)=dD c K j∧
      c j∈ZA (c '' (dD c K j:Set ℕ))⊔K)∨
    (dD c K (j+1)=insert j (dD c K j)∧
      c j∉ZA (c '' (dD c K j:Set ℕ))⊔K):=by
 by_cases h:c j∈ZA (c '' (dD c K j:Set ℕ))⊔K
 · left
   refine ⟨?_,h⟩
   simp only[dD,if_pos h]
 · right
   refine ⟨?_,h⟩
   simp only[dD,if_neg h]
lemma qC (c:ℕ→G) (K:Subgroup G):∀ j,∀ i∈dD c K j,i<j
  | 0,i,hi=>by simp[dD]at hi
  | j +1,i,hi=>by
    rcases q6 c K j with ⟨h, -⟩ | ⟨h, -⟩
    · rw[h]at hi
      exact Oa (qC c K j i hi)
    · rw[h,OD]at hi
      rcases hi with rfl | hi
      · exact Xf _
      · exact Oa (qC c K j i hi)
lemma qU (c:ℕ→G) (K:Subgroup G):
    ∀ d j i,i<j→(i∈dD c K (j+d)↔i∈dD c K j)
  | 0,_,_,_=>Vr
  | d + 1,j,i,hij=>by
    rw[← qU c K d j i hij,show j+(d+1)=j+d+1 by omega]
    rcases q6 c K (j+d) with ⟨h, -⟩ | ⟨h, -⟩
    · rw[h]
    · rw [h,OD]
      constructor
      · rintro (h' | h')
        · exact absurd h' (by omega)
        · exact h'
      · exact XS
lemma Mc (c:ℕ→G) (K:Subgroup G):
    ∀ j,∀ i<j,c i∈ZA (c '' (dD c K j:Set ℕ))⊔K
  | 0,i,hi=>absurd hi (Xq i)
  | j + 1,i,hi=>by
    have qo:ZA (c '' (dD c K j:Set ℕ))⊔K≤
        ZA (c '' (dD c K (j+1):Set ℕ))⊔K:=by
     refine sup_le_sup_right (ZW (TE ?_)) K
     intro x hx
     rcases q6 c K j with ⟨h, -⟩ | ⟨h, -⟩
     · rw[h]
       exact hx
     · rw[h,V0]
       exact U7 _ hx
    by_cases hij:i<j
    · exact qo (Mc c K j i hij)
    · have aam:i=j:=by omega
      subst aam
      rcases q6 c K i with ⟨-,h'⟩ | ⟨h, -⟩
      · exact qo h'
      · refine ZL (ZD ⟨i,?_,rfl⟩)
        rw[h,V0]
        exact Rb _ _
lemma aar (c:ℕ→G) (K:Subgroup G) {j i:ℕ} (hi:i∈dD c K j):
    c i∉ZA (c '' (dD c K i:Set ℕ))⊔K:=by
 have hij:=qC c K j i hi
 obtain ⟨d,rfl⟩:∃ d,j=i+1+d:=⟨j - (i+1),by omega⟩
 have h1:i∈dD c K (i+1):=
   (qU c K d (i+1) i (Xf i)).mp hi
 rcases q6 c K i with ⟨h, -⟩ | ⟨-,h'⟩
 · rw[h]at h1
   exact absurd (qC c K i i h1) (Um i)
 · exact h'
noncomputable def ew (S:Finset ℕ) (i:ℕ):ℕ:=
  if h:i<S.card then S.orderEmbOfFin rfl ⟨i,h⟩ else 0
lemma yZ (S:Finset ℕ) {i:ℕ} (h:i<S.card):ew S i∈S:=by unfold ew;rw[dif_pos h];exact Finset.orderEmbOfFin_mem S rfl _
lemma B9 (S:Finset ℕ) {i j:ℕ} (hij:i<j) (hj:j<S.card):
    ew S i<ew S j:=by
 unfold ew
 rw[dif_pos (U6 hij hj),dif_pos hj]
 exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)
lemma ace (S:Finset ℕ) {i j:ℕ} (hij:i≤j) (hj:j<S.card):
    ew S i≤ew S j:=by
 rcases XZ i j with h | h
 · exact (B9 S h hj).le
 · have aam:i=j:=by omega
   subst aam
   exact YJ
lemma abn (S:Finset ℕ) {i j:ℕ} (hi:i<S.card) (hj:j<S.card)
    (h:ew S i=ew S j):i=j:=by
 rcases UA i j with h' | h' | h'
 · exact absurd h (B9 S h' hj).ne
 · exact h'
 · exact absurd h (B9 S h' hi).ne'
lemma aau (S:Finset ℕ) {x:ℕ} (hx:x∈S):∃ i<S.card,ew S i=x:=by
 have hr :x∈ZF (S.orderEmbOfFin rfl):=by rw[Vi];exact hx
 obtain ⟨⟨i,hi⟩,rfl⟩:=hr;refine ⟨i,hi,?_⟩;unfold ew;rw[dif_pos hi]
structure lR (G:Type u) where
  r :ℕ
  x:ℕ→G
  l4:ℕ→ℕ
  gJ:ℕ→ℕ
noncomputable def jU (c:ℕ→G) (K:Subgroup G) (N:ℕ) (pa co:ℕ→ℕ):lR G where
  r :=(dD c K N).card
  x:=λi=>if i< (dD c K N).card then c (ew (dD c K N) i) else 1
  l4:=λi=>pa (ew (dD c K N) i)
  gJ:=λi=>co (ew (dD c K N) i)
variable (c:ℕ→G) (K:Subgroup G) (N:ℕ) (pa co:ℕ→ℕ)
lemma Eh {i:ℕ} (hi:i< (dD c K N).card):
    (jU c K N pa co).x i= c (ew (dD c K N) i):=if_pos hi
lemma N6 (i:ℕ):
    (jU c K N pa co).x i= c (ew (dD c K N) i)∨(jU c K N pa co).x i=1:=by
 by_cases hi:i< (dD c K N).card
 · exact XC (if_pos hi)
 · exact XS (if_neg hi)
lemma DX {i i':ℕ} (hi:i< (dD c K N).card) (gI:i'< i):
    ew (dD c K N) i'∈dD c K (ew (dD c K N) i):=by
 have h1:=B9 (dD c K N) gI hi
 have h2:=qC c K N _ (yZ _ hi)
 have h3:=yZ (dD c K N) (U6 gI hi)
 have h4:=qU c K (N - ew (dD c K N) i) (ew (dD c K N) i) _ h1
 rw[show ew (dD c K N) i+(N - ew (dD c K N) i)=N by omega]at h4
 exact h4.mp h3
lemma wA {i:ℕ} (hi:i< (jU c K N pa co).r):
    (jU c K N pa co).x i∉ZA ((jU c K N pa co).x '' ZJ i)⊔K:=by
 intro cQ
 have gI:i< (dD c K N).card:=hi
 rw[Eh c K N pa co gI]at cQ
 apply aar c K (yZ (dD c K N) gI)
 refine (sup_le_sup_right (ZW ?_) K) cQ
 rintro _ ⟨i',Nw,rfl⟩
 have aap:i'< i:=Nw
 refine ⟨ew (dD c K N) i',DX c K N gI aap,?_⟩
 exact (Eh c K N pa co (U6 aap gI)).symm
lemma En {J:ℕ} (hJ:J≤N) {j:ℕ} (hj:j<J):
    c j∈ZA ((jU c K N pa co).x ''
      {i | i< (dD c K N).card∧ew (dD c K N) i<J})⊔K:=by
  refine (sup_le_sup_right (ZW ?_) K) (Mc c K J j hj)
  rintro _ ⟨y,hy,rfl⟩
  have hyJ:y<J:=qC c K J y hy
  have hyS:y∈dD c K N:=by
   have h1:=qU c K (N - J) J y hyJ;rw[show J+(N - J)=N by omega]at h1
   exact h1.mpr hy
  obtain ⟨i,hi,rfl⟩:=aau _ hyS
  exact ⟨i,⟨hi,hyJ⟩,Eh c K N pa co hi⟩
lemma Nd {j:ℕ} (hj:j<N):
    c j∈ZA ((jU c K N pa co).x '' ZJ (jU c K N pa co).r)⊔K:=by
 refine (sup_le_sup_right (ZW ?_) K) (En c K N pa co YJ hj)
 rintro _ ⟨i,⟨hi, -⟩,rfl⟩
 exact ⟨i,hi,rfl⟩
end Greedy
section TheoremL
variable {G:Type u} [Group G]
def wX (s:ℕ) (u:ℕ→G):ℕ→ Set G
  | 0=> ∅
  | 1=> (λab:ℕ×ℕ=> ⁅u ab.1,u ab.2⁆) '' {ab | ab.1<ab.2∧ab.2<s}
  | w+2=> {x | ∃ y∈ZA (wX s u (w+1)),∃ b<s,x =⁅y,u b⁆}
lemma GF (s:ℕ) (u:ℕ→G):∀ w,wX s u (w+1)⊆(lcs G (w+1):Set G)
  | 0=>by rintro _ ⟨ab, -,rfl⟩;exact cE _ _
  | w+1=>by rintro _ ⟨y,hy,b, -,rfl⟩;have JJ:y∈lcs G (w+1):=(ZE _).mpr (GF s u w) hy;exact a9 JJ _
lemma acw (s:ℕ) (u:ℕ→G) (H1:Set G)
    (Bp:ZA H1⊔lcs G 1=⊤)
    (dC:lcs G 1≤ZA (wX s u 1)⊔lcs G 2):
    ∀ w,1≤w→lcs G w≤ZA (wX s u w)⊔lcs G (w+1):=by
 refine LW s u H1 {ab | ab.1<ab.2∧ab.2<s} (wX s u) (λab hab=>hab) rfl
   ?_ Bp ?_ ?_ ?_
 · intro w hw x hx
   obtain ⟨w',rfl⟩:∃ w',w=w'+1:=⟨w - 1,by omega⟩
   exact hx
 · intro x _ y _
   exact dC (cE x y)
 · intro ab hab k hk
   have kW:k<s:=Vq hk hab.2
   refine ZL (ZD ?_)
   show ⁅⁅u ab.1,u ab.2⁆,u k⁆∈wX s u (0+2)
   exact ⟨⁅u ab.1,u ab.2⁆,ZD ⟨ab,hab,rfl⟩,k,kW,rfl⟩
 · intro w hw x hx k hk
   obtain ⟨w',rfl⟩:∃ w',w=w'+1:=⟨w - 1,by omega⟩
   refine ZL (ZD ?_)
   show ⁅x,u k⁆∈wX s u (w'+2)
   exact ⟨x,ZD hx,k,hk,rfl⟩
end TheoremL
section Layers2
variable {G:Type u} [Group G]
def f6 (s w j:ℕ):ℕ:=if w=0 then j % s else j/s
def fO (s w j:ℕ):ℕ:=if w=0 then j/s else j % s
def dV (s:ℕ) (u:ℕ→G) (w:ℕ) (L:lR G) (j:ℕ):G:=
  if (w=0∧¬ f6 s w j<fO s w j)∨(w=1∧L.gJ (f6 s w j)<fO s w j) then 1
  else ⁅L.x (f6 s w j),u (fO s w j)⁆
def cN (s w:ℕ) (L:lR G):ℕ:=if w=0 then s*s else L.r*s
lemma u6 {s j:ℕ}:f6 s 0 j=j % s:=if_pos rfl
lemma t9 {s j:ℕ}:fO s 0 j=j/s:=if_pos rfl
lemma ED {s:ℕ} {L:lR G}:cN s 0 L=s*s:=if_pos rfl
lemma KW {s w j:ℕ} (hw:w≠0):f6 s w j=j/s:=if_neg hw
lemma Lh {s w j:ℕ} (hw:w≠0):fO s w j=j % s:=if_neg hw
lemma acZ {s w:ℕ} {L:lR G} (hw:w≠0):cN s w L=L.r*s:=if_neg hw
lemma abh (s:ℕ) (u:ℕ→G) (w:ℕ) (L:lR G) (j:ℕ)
    (h:¬ (w=0∧L.gJ (j/s)<j % s)):
    dV s u (w+1) L j=⁅L.x (j/s),u (j % s)⁆:=by
 unfold dV
 have hn:¬ ((w+1=0∧¬ f6 s (w+1) j<fO s (w+1) j)∨
     (w+1=1∧L.gJ (f6 s (w+1) j)<fO s (w+1) j)):=by
  rintro (h' | h')
  · exact absurd h'.1 (by omega)
  · rw[KW (show w+1≠0 by omega),Lh (show w+1≠0 by omega)]at h'
    obtain ⟨n5,jO⟩:=h'
    exact h ⟨by omega,jO⟩
 rw[if_neg hn,KW (show w+1≠0 by omega),Lh (show w+1≠0 by omega)]
lemma Jy (s:ℕ) (u:ℕ→G) (L:lR G) {j:ℕ} (h:j % s<j/s):
    dV s u 0 L j=⁅L.x (j % s),u (j/s)⁆:=by
 unfold dV
 have hn:¬ (((0:ℕ)=0∧¬ f6 s 0 j<fO s 0 j)∨
     ((0:ℕ)=1∧L.gJ (f6 s 0 j)<fO s 0 j)):=by
  rintro (h' | h')
  · exact h'.2 (by rw[u6,t9]; exact h)
  · exact Nat.zero_ne_one h'.1
 rw[if_neg hn,u6,t9]
lemma aag {s A a b:ℕ} (ha:a<A) (hb:b<s):a*s+b<A*s:=
  lt_of_lt_of_le (Vk hb _)
    (by rw[← Nat.succ_mul]; exact Zi _ ha)
lemma BZ {s a b:ℕ} (hb:b<s):(a*s+b)/s=a:=by rw[add_comm,Nat.add_mul_div_right _ _ (by omega:0<s),Nat.div_eq_of_lt hb,zero_add]
lemma BW {s a b:ℕ} (hb:b<s):(a*s+b) % s=b:=by rw[add_comm,Nat.add_mul_mod_self_right,WD hb]
lemma M6 (s:ℕ) (u:ℕ→G) (hs:0<s) (w:ℕ) (L:lR G)
    (hr :w=0→s≤L.r) (K:Subgroup G) {i:ℕ}
    (hi:i< (jU (dV s u w L) K (cN s w L) (f6 s w) (fO s w)).r):
    (jU (dV s u w L) K (cN s w L) (f6 s w) (fO s w)).l4 i<L.r∧
    (jU (dV s u w L) K (cN s w L) (f6 s w) (fO s w)).gJ i<s∧
    (w =0→(jU (dV s u w L) K (cN s w L) (f6 s w) (fO s w)).l4 i<
      (jU (dV s u w L) K (cN s w L) (f6 s w) (fO s w)).gJ i)∧
    (jU (dV s u w L) K (cN s w L) (f6 s w) (fO s w)).x i=
      ⁅L.x ((jU (dV s u w L) K (cN s w L) (f6 s w) (fO s w)).l4 i),
        u ((jU (dV s u w L) K (cN s w L) (f6 s w) (fO s w)).gJ i)⁆:=by
 have i8:=wA (dV s u w L) K (cN s w L) (f6 s w) (fO s w) hi
 have gI:i< (dD (dV s u w L) K (cN s w L)).card:=hi
 have hj:=qC (dV s u w L) K (cN s w L) _ (yZ _ gI)
 have hx:=Eh (dV s u w L) K (cN s w L) (f6 s w) (fO s w) gI
 have dY:dV s u w L (ew (dD (dV s u w L) K (cN s w L)) i)≠1:=by intro h1;apply i8;rw[hx,h1];exact one_mem _
 have e1:(jU (dV s u w L) K (cN s w L) (f6 s w) (fO s w)).l4 i=
     f6 s w (ew (dD (dV s u w L) K (cN s w L)) i):=rfl
 have e2:(jU (dV s u w L) K (cN s w L) (f6 s w) (fO s w)).gJ i=
     fO s w (ew (dD (dV s u w L) K (cN s w L)) i):=rfl
 rw[e1,e2,hx]
 generalize ew (dD (dV s u w L) K (cN s w L)) i=j at hj dY⊢
 have adD:¬ ((w=0∧¬ f6 s w j<fO s w j)∨
     (w=1∧L.gJ (f6 s w j)<fO s w j)):=by
  intro hc
  apply dY
  unfold dV
  rw[if_pos hc]
 have hcv:¬ (w=0∧¬ f6 s w j<fO s w j):=λhc=>adD (XC hc)
 have aeL:dV s u w L j=⁅L.x (f6 s w j),u (fO s w j)⁆:=by unfold dV;rw[if_neg adD]
 refine ⟨?_,?_,?_,aeL⟩
 · by_cases hw:w=0
   · subst hw
     rw[u6]
     have h1:j % s<s:=VT _ hs
     have h2:=hr rfl
     omega
   · rw[acZ hw]at hj
     rw[KW hw]
     exact (VS hs).mpr hj
 · by_cases hw:w=0
   · subst hw
     rw[ED]at hj
     rw[t9]
     exact (VS hs).mpr hj
   · rw[Lh hw]
     exact VT _ hs
 · intro hw
   by_contra hc
   exact hcv ⟨hw,hc⟩
lemma NY (s:ℕ) (u:ℕ→G) (L:lR G) (K:Subgroup G) {i:ℕ}
    (hi:i< (jU (dV s u 1 L) K (cN s 1 L) (f6 s 1) (fO s 1)).r):
    ¬ L.gJ ((jU (dV s u 1 L) K (cN s 1 L) (f6 s 1) (fO s 1)).l4 i)<
      (jU (dV s u 1 L) K (cN s 1 L) (f6 s 1) (fO s 1)).gJ i:=by
 have i8:=wA (dV s u 1 L) K (cN s 1 L) (f6 s 1) (fO s 1) hi
 have gI:i< (dD (dV s u 1 L) K (cN s 1 L)).card:=hi
 have hx:=Eh (dV s u 1 L) K (cN s 1 L) (f6 s 1) (fO s 1) gI
 intro f8
 apply i8
 rw[hx]
 have hc:((1:ℕ)=0∧¬ f6 s 1 (ew (dD (dV s u 1 L) K (cN s 1 L)) i)<
     fO s 1 (ew (dD (dV s u 1 L) K (cN s 1 L)) i))∨
     ((1:ℕ)=1∧L.gJ (f6 s 1 (ew (dD (dV s u 1 L) K (cN s 1 L)) i))<
       fO s 1 (ew (dD (dV s u 1 L) K (cN s 1 L)) i)):=XS ⟨rfl,f8⟩
 have h1:dV s u 1 L (ew (dD (dV s u 1 L) K (cN s 1 L)) i)=1:=if_pos hc
 rw[h1]
 exact one_mem _
lemma zX (g y:G) (hg:g∈lcs G 1) (n:ℕ):
    ⁅g^n,y⁆*(⁅g,y⁆^n)⁻¹∈lcs G 3:=by
 induction n with
 | zero=>simp
 | succ n ih=>
   have hc:⁅g,⁅g^n,y⁆⁆∈lcs G 3:=
     bC (show 3≤1+(1+1)+1 by omega)
       (d8 hg (a9 (pow_mem hg n) y))
   have e:⁅g^(n+1),y⁆*(⁅g,y⁆^(n+1))⁻¹=
       ⁅g,⁅g^n,y⁆⁆*(⁅g^n,y⁆*(⁅g,y⁆^n)⁻¹):=by
    rw[Vf g n,g6,X8]
    group
   rw[e]
   exact Yz _ hc ih
lemma M8 (p:ℕ) (z:G) (hz:z∈dH p G 1) (g:G):⁅z,g⁆∈dH p G 2:=by
 haveI:(dH p G 2).Normal:=
   eo (n:=2) (dK p 2) (pU p 1)
 have cT:dH p G 1≤zn (dH p G 2) g:=by
  show lcs G 2⊔ZA (ZF (λy:lcs G 1=> (y:G)^p))≤_
  refine sup_le ?_ ?_
  · intro x hx
    exact nD.mpr (dK p 2 (bF g hx))
  · rw [ZE]
    rintro _ ⟨y,rfl⟩
    apply nD.mpr
    apply cO
    have h1:=zX (y:G) g y.2 p
    have h2:⁅(y:G),g⁆^p∈dH p G 2:=
      rP p 2 _ (a9 y.2 g)
    have e:⁅(y:G)^p,g⁆=⁅(y:G)^p,g⁆*(⁅(y:G),g⁆^p)⁻¹*⁅(y:G),g⁆^p:=by group
    rw[e]
    exact Yz _ (dK p 2 h1) h2
 exact cO (nD.mp (cT hz))
noncomputable def a7 (p s:ℕ) (u:ℕ→G) (L0:lR G):ℕ→lR G
  | 0=>L0
  | w +1=>jU (dV s u w (a7 p s u L0 w)) (dH p G (w+1)) (cN s w (a7 p s u L0 w))
      (f6 s w) (fO s w)
variable (p s:ℕ) (u:ℕ→G) (L0:lR G)
lemma qN (w:ℕ):
    a7 p s u L0 (w+1)=jU (dV s u w (a7 p s u L0 w)) (dH p G (w+1))
      (cN s w (a7 p s u L0 w)) (f6 s w) (fO s w):=rfl
lemma xG:
    a7 p s u L0 1=jU (dV s u 0 L0) (dH p G 1) (cN s 0 L0) (f6 s 0) (fO s 0):=rfl
lemma oO :∀ w i,(a7 p s u L0 w).x i∈lcs G w
  | 0,i=>by rw[lcs_zero];exact ZQ _
  | w + 1,i=>by
    rw[qN]
    rcases N6 (dV s u w (a7 p s u L0 w)) (dH p G (w+1))
        (cN s w (a7 p s u L0 w)) (f6 s w) (fO s w) i with h | h
    · rw[h]
      unfold dV
      split_ifs
      · exact one_mem _
      · exact a9 (oO w _) _
    · rw[h]
      exact one_mem _
lemma JE (w:ℕ) {i:ℕ} (hi:i< (a7 p s u L0 (w+1)).r):
    (a7 p s u L0 (w+1)).x i∉
      ZA ((a7 p s u L0 (w+1)).x '' ZJ i)⊔dH p G (w+1):=by
 rw[qN]at hi⊢
 exact wA _ _ _ _ _ hi
lemma mL (hs:0<s) (kG:s≤L0.r) (w:ℕ) {i:ℕ}
    (hi:i< (a7 p s u L0 (w+1)).r):
    (a7 p s u L0 (w+1)).l4 i< (a7 p s u L0 w).r∧(a7 p s u L0 (w+1)).gJ i<s∧
    (w=0→(a7 p s u L0 (w+1)).l4 i< (a7 p s u L0 (w+1)).gJ i)∧
    (a7 p s u L0 (w+1)).x i=⁅(a7 p s u L0 w).x ((a7 p s u L0 (w+1)).l4 i),
      u ((a7 p s u L0 (w+1)).gJ i)⁆:=by
 rw[qN]at hi⊢
 exact M6 s u hs w (a7 p s u L0 w) (λhw=>by subst hw; exact kG) _ hi
lemma AQ (hs:0<s) (w:ℕ) {a b:ℕ} (ha:a< (a7 p s u L0 (w+1)).r)
    (hb:b<s) (hw:¬ (w=0∧(a7 p s u L0 (w+1)).gJ a<b)):
    ⁅(a7 p s u L0 (w+1)).x a,u b⁆∈ZA ((a7 p s u L0 (w+1+1)).x ''
      ZJ (a7 p s u L0 (w+1+1)).r)⊔dH p G (w+1+1):=by
 have hj:a*s+b<cN s (w+1) (a7 p s u L0 (w+1)):=by
  rw[acZ (show w+1≠0 by omega)]
  exact aag ha hb
 have hv:dV s u (w+1) (a7 p s u L0 (w+1)) (a*s+b)=
     ⁅(a7 p s u L0 (w+1)).x a,u b⁆:=by
  have Gi:¬ (w=0∧(a7 p s u L0 (w+1)).gJ ((a*s+b)/s)< (a*s+b) % s):=by rw[BZ hb,BW hb];exact hw
  rw[abh s u w _ _ Gi,BZ hb,BW hb]
 rw[← hv,qN p s u L0 (w+1)]
 exact Nd _ _ _ _ _ hj
lemma U_ {i:ℕ} (hi:i< (a7 p s u L0 2).r):
    (a7 p s u L0 2).gJ i≤(a7 p s u L0 1).gJ ((a7 p s u L0 2).l4 i):=
  not_lt.mp (NY s u (a7 p s u L0 1) (dH p G 2) (i:=i) hi)
lemma m8 (hs:0<s) (kV:∀ a<s,L0.x a=u a) {k:ℕ} (hk:k≤ s)
    {a b:ℕ} (hab:a<b) (hb:b<k):
    ⁅u a,u b⁆∈ZA ((a7 p s u L0 1).x ''
      {i | i< (a7 p s u L0 1).r∧(a7 p s u L0 1).gJ i<k})⊔dH p G 1:=by
  have LR:b<s:=lt_of_lt_of_le hb hk
  have has:a<s:=U6 hab LR
  have hJ:k*s≤ cN s 0 L0:=by rw[ED];exact Zi s hk
  have hj:b*s+a<k*s:=aag hb has
  have hv:dV s u 0 L0 (b*s+a)=⁅u a,u b⁆:=by
   rw [Jy s u L0 (j:=b*s+a) (by rw[BW has,BZ has]; exact hab),
     BW has,
     BZ has,kV a has]
  rw[← hv,xG]
  refine (sup_le_sup_right (ZW ?_) _)
    (En (dV s u 0 L0) (dH p G 1) (cN s 0 L0) (f6 s 0) (fO s 0) hJ hj)
  rintro _ ⟨i,⟨hi,hik⟩,rfl⟩
  refine ⟨i,⟨hi,?_⟩,rfl⟩
  show fO s 0 (ew _ i)<k
  rw[t9]
  exact (VS hs).mpr hik
lemma MH (hs:0<s) (kG:s≤L0.r) (kV:∀ a<s,L0.x a=u a):
    ∀ b,b<s→∀ a,a< (a7 p s u L0 1).r→⁅(a7 p s u L0 1).x a,u b⁆∈
      ZA ((a7 p s u L0 2).x '' ZJ (a7 p s u L0 2).r)⊔dH p G 2:=by
 intro b
 induction b using UL with
 | _ b ih =>
   intro hb a ha
   have hN:(ZA ((a7 p s u L0 2).x '' ZJ (a7 p s u L0 2).r)⊔
       dH p G 2).Normal:=
     jX p 2 _ (by rintro _ ⟨i, -,rfl⟩; exact oO p s u L0 2 i)
   by_cases hab:(a7 p s u L0 1).gJ a<b
   · have hg:=mL p s u L0 hs kG 0 ha
     have hk:(a7 p s u L0 1).gJ a<s:=hg.2.1
     have hfk:(a7 p s u L0 1).l4 a< (a7 p s u L0 1).gJ a:=hg.2.2.1 rfl
     have hxa:(a7 p s u L0 1).x a=
         ⁅L0.x ((a7 p s u L0 1).l4 a),u ((a7 p s u L0 1).gJ a)⁆:=hg.2.2.2
     rw[kV ((a7 p s u L0 1).l4 a) (by omega)]at hxa
     rw[hxa]
     have hKn:(ZA ((a7 p s u L0 1).x '' {i | i< (a7 p s u L0 1).r∧
         (a7 p s u L0 1).gJ i<b+1})⊔dH p G 1).Normal:=
       jX p 1 _ (by rintro _ ⟨i, -,rfl⟩; exact oO p s u L0 1 i)
     have hKM:∀ c,c<b→∀ z∈ZA ((a7 p s u L0 1).x '' {i |
         i< (a7 p s u L0 1).r∧(a7 p s u L0 1).gJ i<b+1})⊔dH p G 1,
         ⁅z,u c⁆∈ZA ((a7 p s u L0 2).x '' ZJ (a7 p s u L0 2).r)⊔
           dH p G 2:=by
       intro c hc
       haveI:=hN
       refine kN ?_ ?_
       · rintro _ ⟨i,⟨hi, -⟩,rfl⟩
         exact ih c hc (by omega) i hi
       · intro z hz
         exact ZO (M8 p z hz (u c))
     haveI:=hN
     haveI:=hKn
     exact vk _ _ _
       (m8 p s u L0 hs kV (show b+1≤ s by omega) hab (Xf b))
       (hKM _ (by omega))
       (cO (m8 p s u L0 hs kV (show b+1≤ s by omega)
         (show (a7 p s u L0 1).l4 a<b by omega) (Xf b)))
       (hKM _ hab)
   · exact AQ p s u L0 hs 0 ha hb (λh=>hab h.2)
lemma NV [Finite G] {m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) (hs:0<s)
    (kV:∀ a<s,L0.x a=u a)
    (Bp:ZA (L0.x '' ZJ L0.r)⊔lcs G 1=⊤)
    (dC:lcs G 1≤ZA (wX s u 1)⊔lcs G 2) (kG:s≤L0.r):
    ∀ w,lcs G (w+1)≤ZA ((a7 p s u L0 (w+1)).x ''
      ZJ (a7 p s u L0 (w+1)).r)⊔lcs G (w+2):=by
 have hT:=acw s u (L0.x '' ZJ L0.r) Bp dC
 have gG:∀ w,(a7 p s u L0 (w+1)).x '' ZJ (a7 p s u L0 (w+1)).r⊆
     (lcs G (w+1):Set G):=by
  rintro w _ ⟨i, -,rfl⟩
  exact oO p s u L0 (w+1) i
 intro w
 induction w with
 | zero=>
   apply BU hp hG 0 _ (gG 0)
   refine (hT 1 YJ).trans (sup_le ?_ ((dK p 1).trans YB))
   rw[ZE]
   rintro _ ⟨ab,hab,rfl⟩
   have h1:=m8 p s u L0 hs kV YJ hab.1 hab.2
   exact (sup_le_sup_right (ZW (TE (λi hi=>hi.1))) _) h1
 | succ w ih =>
   apply BU hp hG (w+1) _ (gG (w+1))
   have hN:=jX p (w+1+1)
     ((a7 p s u L0 (w+1+1)).x '' ZJ (a7 p s u L0 (w+1+1)).r) (gG (w+1))
   refine (hT (w+1+1) (by omega)).trans
     (sup_le ?_ ((dK p (w+1+1)).trans YB))
   rw[ZE]
   rintro _ ⟨y,hy,b,hb,rfl⟩
   have hy1:=ih ((ZE _).mpr (GF s u w) hy)
   have cT : ZA ((a7 p s u L0 (w+1)).x '' ZJ (a7 p s u L0 (w+1)).r)⊔
       lcs G (w+2)≤zn (ZA ((a7 p s u L0 (w+1+1)).x ''
         ZJ (a7 p s u L0 (w+1+1)).r)⊔dH p G (w+1+1)) (u b):=by
    refine sup_le ?_ ?_
    · rw [ZE]
      rintro _ ⟨a,ha,rfl⟩
      have rV:⁅(a7 p s u L0 (w+1)).x a,u b⁆∈ZA
          ((a7 p s u L0 (w+1+1)).x '' ZJ (a7 p s u L0 (w+1+1)).r)⊔
            dH p G (w+1+1):=by
       rcases Ym w with hw | hw
       · subst hw
         exact MH p s u L0 hs kG kV b hb a ha
       · exact AQ p s u L0 hs w ha hb (λh=>by omega)
      exact nD.mpr (cO rV)
    · intro g hg
      exact nD.mpr (ZO
        ((dK p (w+1+1)) (bF (u b) hg)))
   exact cO (nD.mp (cT hy1))
end Layers2
section Layer0
noncomputable def JN (G:Type u) [Group G] [Finite G] (j:ℕ):G:=
  if h:j<ZB G then (WI G).symm ⟨j,h⟩ else 1
variable {G:Type u} [Group G] [Finite G]
lemma Q0 (g:G):∃ j<ZB G,JN G j=g:=by refine ⟨(WI G g).val,(WI G g).isLt,?_⟩;unfold JN;rw[dif_pos (WI G g).isLt];simp
noncomputable abbrev wI (p s:ℕ) (u:ℕ→G):lR G:=
  jU (JN G) (ZA (u '' ZJ s)⊔cD p G) (ZB G) id id
noncomputable def gz (p s:ℕ) (u:ℕ→G):lR G where
  r :=s+(wI p s u).r
  x:=λi=>if i<s then u i else (wI p s u).x (i - s)
  l4:=id
  gJ:=id
variable (p s:ℕ) (u:ℕ→G)
lemma oc {i:ℕ} (h:i<s):(gz p s u).x i=u i:=if_pos h
lemma Ep {i:ℕ} (h:¬ i<s):(gz p s u).x i=(wI p s u).x (i - s):=if_neg h
lemma aas (hu:∀ k<s,u k∉ZA (u '' ZJ k)⊔cD p G) {i:ℕ}
    (hi:i< (gz p s u).r):
    (gz p s u).x i∉ZA ((gz p s u).x '' ZJ i)⊔cD p G:=by
 by_cases LX:i<s
 · rw[oc p s u LX]
   intro cQ
   apply hu i LX
   refine (sup_le_sup_right (ZW ?_) _) cQ
   rintro _ ⟨i',gI,rfl⟩
   have Nw:i'< i:=gI
   exact ⟨i',gI,(oc p s u (U6 Nw LX)).symm⟩
 · rw [Ep p s u LX]
   intro cQ
   have gI:i - s< (wI p s u).r :=by have h1:i<s+(wI p s u).r :=hi;omega
   apply wA _ _ _ _ _ gI
   refine (sup_le ?_ ?_:_≤ZA ((wI p s u).x '' ZJ (i - s))⊔
     (ZA (u '' ZJ s)⊔cD p G)) cQ
   · rw [ZE]
     rintro _ ⟨i',Nw,rfl⟩
     have aap:i'< i:=Nw
     by_cases h':i'<s
     · rw [oc p s u h']
       exact ZO
         (ZL (ZD ⟨i',h',rfl⟩))
     · rw [Ep p s u h']
       exact ZL
         (ZD ⟨i' - s,show i' - s< i - s by omega,rfl⟩)
   · exact YB.trans YB
lemma abQ (g:G):
    g∈ZA ((gz p s u).x '' ZJ (gz p s u).r)⊔cD p G:=by
 obtain ⟨j,hj,rfl⟩:=Q0 g
 have h1:=En (JN G) (ZA (u '' ZJ s)⊔cD p G) (ZB G)
   id id YJ hj
 refine (sup_le ?_ ?_:_≤ZA ((gz p s u).x '' ZJ (gz p s u).r)⊔
   cD p G) h1
 · rw [ZE]
   rintro _ ⟨i,⟨hi, -⟩,rfl⟩
   have gI:i< (wI p s u).r :=hi
   refine ZL (ZD ⟨s+i,?_,?_⟩)
   · show s+i<s+(wI p s u).r
     omega
   · rw[Ep p s u (by omega),show s+i - s=i by omega]
 · refine sup_le ?_ YB
   refine (ZW ?_).trans Wr
   rintro _ ⟨k,hk,rfl⟩
   have kW:k<s:=hk
   exact ⟨k,show k<s+(wI p s u).r by omega,oc p s u kW⟩
end Layer0
section Flat
variable {G:Type u} [Group G]
def aD (ℓ:ℕ→ℕ):ℕ→ℕ
  | 0=> 0
  | w+1=>aD ℓ w+ℓ w
lemma dO (ℓ:ℕ→ℕ) (w:ℕ):aD ℓ (w+1)=aD ℓ w+ℓ w:=rfl
lemma h_ (ℓ:ℕ→ℕ) {a b:ℕ} (h:a≤b):aD ℓ a≤aD ℓ b:=by
 induction b with
 | zero=>
   obtain rfl:a=0:=by omega
   exact YJ
 | succ b ih=>
   rcases XZ a (b+1) with h' | h'
   · rw[dO]
     exact W0 (ih (by omega)) (VY _ _)
   · obtain rfl:a=b+1:=by omega
     exact YJ
def e9 (ℓ:ℕ→ℕ) (L t:ℕ):ℕ:=S6 (λw=>aD ℓ w≤t) L
lemma Dv {ℓ:ℕ→ℕ} {L t w:ℕ} (hw:w≤L) (h1:aD ℓ w≤t) (h2:t<aD ℓ (w+1)):
    e9 ℓ L t=w:=by
 unfold e9
 have cT:=Nat.le_findGreatest (P:=λw=>aD ℓ w≤t) hw h1
 have nY:aD ℓ (S6 (λw=>aD ℓ w≤t) L)≤t:=
   Pw (P:=λw=>aD ℓ w≤t) hw h1
 by_contra dY
 have hgt:w+1≤S6 (λw=>aD ℓ w≤t) L:=by omega
 have:=h_ ℓ hgt
 omega
lemma B4 {ℓ:ℕ→ℕ} {L t:ℕ} (ht:t<aD ℓ (L+1)):
    aD ℓ (e9 ℓ L t)≤t∧t<aD ℓ (e9 ℓ L t+1)∧e9 ℓ L t≤L:=by
 have h1:aD ℓ (e9 ℓ L t)≤t:=
   Pw (P:=λw=>aD ℓ w≤t) (Z4 L) (Z4 t)
 have h3:e9 ℓ L t≤L:=Nat.findGreatest_le L
 refine ⟨h1,?_,h3⟩
 by_cases hL:e9 ℓ L t=L
 · rw[hL]
   exact ht
 · have h4:=Nat.findGreatest_is_greatest (P:=λw=>aD ℓ w≤t)
     (n:=L) (k:=e9 ℓ L t+1) (by unfold e9; omega) (by omega)
   exact not_le.mp h4
lemma acp {ℓ:ℕ→ℕ} {L t t':ℕ} (jc:t'<aD ℓ (L+1)) (h:t≤t'):
    e9 ℓ L t≤e9 ℓ L t':=by
 have ht:t<aD ℓ (L+1):=Vq h jc
 obtain ⟨h1, -, -⟩:=B4 ht
 obtain ⟨-,jO, -⟩:=B4 jc
 by_contra hc
 have:=h_ ℓ (show e9 ℓ L t'+1≤e9 ℓ L t by omega)
 omega
def LJ (n k:ℕ) (dflt:Fin n):Fin n:=if h:k<n then ⟨k,h⟩ else dflt
lemma NU {n k:ℕ} (dflt:Fin n) (h:k<n):(LJ n k dflt).val=k:=by unfold LJ;rw[dif_pos h]
def bR (L:ℕ) (r :ℕ→ℕ) (w:ℕ):ℕ:=if w≤L then r w else 0
lemma lL {L:ℕ} {r :ℕ→ℕ} {w:ℕ} (h:w≤L):bR L r w=r w:=if_pos h
lemma aa6 {L:ℕ} {r :ℕ→ℕ} {w:ℕ} (h:¬ w≤L):bR L r w=0:=if_neg h
lemma qE (L:ℕ) (r :ℕ→ℕ):aD (bR L r) 1=r 0:=by show aD (bR L r) 0+bR L r 0=r 0;rw[lL (Z4 L)];show 0+r 0=r 0;omega
lemma qK {L:ℕ} {r :ℕ→ℕ} {w i:ℕ} (hw:w≤L) (hi:i< r w):
    aD (bR L r) w+i<aD (bR L r) (L+1):=by
 have h1:aD (bR L r) (w+1)=aD (bR L r) w+r w:=by rw[dO,lL hw]
 have h2:=h_ (bR L r) (show w+1≤L+1 by omega)
 omega
lemma wN {L:ℕ} {r :ℕ→ℕ} {w i:ℕ} (hw:w≤L) (hi:i< r w):
    e9 (bR L r) L (aD (bR L r) w+i)=w:=by
 apply Dv hw (VY _ _)
 rw[dO,lL hw]
 omega
lemma EY {L:ℕ} {r :ℕ→ℕ} {t:ℕ} (ht:t<aD (bR L r) (L+1)):
    e9 (bR L r) L t≤L∧aD (bR L r) (e9 (bR L r) L t)≤t∧
      t - aD (bR L r) (e9 (bR L r) L t)< r (e9 (bR L r) L t):=by
 obtain ⟨h1,h2,h3⟩:=B4 ht
 refine ⟨h3,h1,?_⟩
 rw[dO,lL h3]at h2
 omega
def kT (L:ℕ) (r :ℕ→ℕ) (pa co:ℕ→ℕ→ℕ) (t:Fin (aD (bR L r) (L+1))):
    Fin (aD (bR L r) (L+1))×Fin (aD (bR L r) (L+1)):=
  match e9 (bR L r) L t.val with
  | 0=> (t,t)
  | w +1=> (LJ _ (aD (bR L r) w+pa (w+1) (t.val - aD (bR L r) (w+1))) t,
      LJ _ (co (w+1) (t.val - aD (bR L r) (w+1))) t)
lemma Nt (L:ℕ) (r :ℕ→ℕ) (pa co:ℕ→ℕ→ℕ) (t:Fin (aD (bR L r) (L+1)))
    {w:ℕ} (h:e9 (bR L r) L t.val=w+1):
    kT L r pa co t=(LJ _ (aD (bR L r) w+pa (w+1) (t.val - aD (bR L r) (w+1))) t,
      LJ _ (co (w+1) (t.val - aD (bR L r) (w+1))) t):=by
 unfold kT
 rw[h]
def fX (L:ℕ) (r :ℕ→ℕ) (xs:ℕ→ℕ→G) (t:Fin (aD (bR L r) (L+1))):G:=
  xs (e9 (bR L r) L t.val) (t.val - aD (bR L r) (e9 (bR L r) L t.val))
lemma Ck (L:ℕ) (r :ℕ→ℕ) (xs:ℕ→ℕ→G) (t:Fin (aD (bR L r) (L+1))) {w:ℕ}
    (h:e9 (bR L r) L t.val=w):fX L r xs t=xs w (t.val - aD (bR L r) w):=by
 unfold fX
 rw[h]
lemma DU {L:ℕ} {r :ℕ→ℕ} (xs:ℕ→ℕ→G) {w i:ℕ} (hw:w≤L) (hi:i< r w):
    fX L r xs ⟨aD (bR L r) w+i,qK hw hi⟩=xs w i:=by
 rw[Ck L r xs ⟨aD (bR L r) w+i,qK hw hi⟩ (wN hw hi)]
 show xs w (aD (bR L r) w+i - aD (bR L r) w)=xs w i
 rw[Yk]
def c9 (s L:ℕ) (r :ℕ→ℕ) (pa co:ℕ→ℕ→ℕ):aO where
  n:=aD (bR L r) (L+1)
  s:=s
  lv:=λt=>e9 (bR L r) L t.val
  df:=kT L r pa co
  a:=λ_=> 0
  b:=λ_ _=> 0
  c:=λ_ _ _=> 0
variable {s L:ℕ} {r :ℕ→ℕ} {xs:ℕ→ℕ→G} {pa co:ℕ→ℕ→ℕ}
lemma Jk (H0:s≤ r 0):s≤aD (bR L r) (L+1):=by
 have h1:=qE L r;have h2:=h_ (bR L r) (show 1≤L+1 by omega)
 omega
lemma qB (H0:s≤ r 0) (jC:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jB:∀ w i,i< r (w+1)→ co (w+1) i<s)
    (t:Fin (aD (bR L r) (L+1))) {w:ℕ} (hw:e9 (bR L r) L t.val=w+1):
    w+1≤L∧t.val - aD (bR L r) (w+1)< r (w+1)∧
    ((kT L r pa co t).1).val=
      aD (bR L r) w+pa (w+1) (t.val - aD (bR L r) (w+1))∧
    ((kT L r pa co t).2).val= co (w+1) (t.val - aD (bR L r) (w+1)):=by
 obtain ⟨hL, -,hi⟩:=EY (r :=r) t.isLt
 rw[hw]at hL hi
 have hp:=jC w _ hi
 have hc:=jB w _ hi
 refine ⟨hL,hi,?_,?_⟩
 · rw[Nt L r pa co t hw]
   exact NU t (qK (show w≤L by omega) hp)
 · rw[Nt L r pa co t hw]
   exact NU t (lt_of_lt_of_le hc (Jk (L:=L) H0))
lemma xQ (H0:s≤ r 0) (jC:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jB:∀ w i,i< r (w+1)→ co (w+1) i<s)
    (H1:∀ i,i< r 1→pa 1 i<co 1 i):(c9 s L r pa co).rD:=by
 refine ⟨?_,Jk H0,?_,?_,?_,?_⟩
 · intro t v htv
   exact acp v.isLt (T8.mp htv)
 · intro t ht
   have jc:t.val<aD (bR L r) (0+1):=by have h1:aD (bR L r) (0+1)=r 0:=qE L r;have h2:t.val<s:=ht;omega
   exact Dv (Z4 L) (Z4 _) jc
 · intro t ht
   obtain ⟨w,hw⟩:∃ w,e9 (bR L r) L t.val=w+1:=
     ⟨e9 (bR L r) L t.val - 1,by have:1≤e9 (bR L r) L t.val:=ht; omega⟩
   obtain ⟨hL,hi,h1, -⟩:=qB (pa:=pa) (co:= co) H0 jC jB t hw
   show e9 (bR L r) L ((kT L r pa co t).1).val+1=e9 (bR L r) L t.val
   rw[h1,hw,wN (show w≤L by omega) (jC w _ hi)]
 · intro t ht
   obtain ⟨w,hw⟩:∃ w,e9 (bR L r) L t.val=w+1:=
     ⟨e9 (bR L r) L t.val - 1,by have:1≤e9 (bR L r) L t.val:=ht; omega⟩
   obtain ⟨-,hi, -,h2⟩:=qB (pa:=pa) (co:= co) H0 jC jB t hw
   show ((kT L r pa co t).2).val<s
   rw[h2]
   exact jB w _ hi
 · intro t ht
   have hw:e9 (bR L r) L t.val=0+1:=ht
   obtain ⟨-,hi,h1,h2⟩:=qB (pa:=pa) (co:= co) H0 jC jB t hw
   show (kT L r pa co t).1< (kT L r pa co t).2
   rw[XQ,h1,h2]
   have h3:pa 1 (t.val - aD (bR L r) (0+1))<co 1 (t.val - aD (bR L r) (0+1)):=
     H1 _ hi
   show 0+pa 1 (t.val - aD (bR L r) (0+1))<co 1 (t.val - aD (bR L r) (0+1))
   omega
lemma aa7 (H0:s≤ r 0) (jC:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jB:∀ w i,i< r (w+1)→ co (w+1) i<s)
    (Hx:∀ w i,i< r (w+1)→xs (w+1) i=⁅xs w (pa (w+1) i),xs 0 (co (w+1) i)⁆)
    (t:Fin (aD (bR L r) (L+1))) (ht:1≤e9 (bR L r) L t.val):
    fX L r xs t=⁅fX L r xs (kT L r pa co t).1,fX L r xs (kT L r pa co t).2⁆:=by
 obtain ⟨w,hw⟩:∃ w,e9 (bR L r) L t.val=w+1:=⟨e9 (bR L r) L t.val - 1,by omega⟩
 obtain ⟨hL,hi,h1,h2⟩:=qB (pa:=pa) (co:= co) H0 jC jB t hw
 have hp:=jC w _ hi
 have hc:=jB w _ hi
 have e1:e9 (bR L r) L ((kT L r pa co t).1).val=w:=by rw[h1];exact wN (show w≤L by omega) hp
 have e2:e9 (bR L r) L ((kT L r pa co t).2).val=0:=by rw[h2];have h3:aD (bR L r) (0+1)=r 0:=qE L r;exact Dv (Z4 L) (Z4 _) (by omega)
 have e0:aD (bR L r) 0=0:=rfl
 rw [Ck L r xs t hw,Ck L r xs _ e1,Ck L r xs _ e2,Hx w _ hi,h1,h2,
   Yk,e0,Uh]
lemma Qc (h0:ZA (xs 0 '' ZJ (r 0))=⊤):
    ZA (ZF (fX L r xs))=⊤:=by
 rw[Yo, ← h0,ZE]
 rintro _ ⟨i,hi,rfl⟩
 exact ZD ⟨⟨_,qK (Z4 L) hi⟩,DU xs (Z4 L) hi⟩
lemma BK
    (HU:∀ w,w+1≤L→lcs G (w+1)≤
      ZA (xs (w+1) '' ZJ (r (w+1)))⊔lcs G (w+2))
    (HL:lcs G (L+1)=⊥) (w:ℕ):
    lcs G (w+1)≤ZA (i9 (c9 s L r pa co) (fX L r xs) (w+1))⊔
      lcs G (w+2):=by
 by_cases hw:w+1≤L
 · refine (HU w hw).trans (sup_le_sup_right (ZW ?_) _)
   rintro _ ⟨i,hi,rfl⟩
   exact ⟨⟨_,qK hw hi⟩,wN hw hi,DU xs hw hi⟩
 · exact ((bC (D:=G) (show L+1≤w+1 by omega)).trans (VG HL)).trans
     bot_le
lemma abi (H0:s≤ r 0) (jC:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jB:∀ w i,i< r (w+1)→ co (w+1) i<s)
    (H1:∀ i,i< r 1→pa 1 i<co 1 i)
    (Hx:∀ w i,i< r (w+1)→xs (w+1) i=⁅xs w (pa (w+1) i),xs 0 (co (w+1) i)⁆)
    (h0:ZA (xs 0 '' ZJ (r 0))=⊤)
    (HU:∀ w,w+1≤L→lcs G (w+1)≤
      ZA (xs (w+1) '' ZJ (r (w+1)))⊔lcs G (w+2))
    (HL:lcs G (L+1)=⊥):
    ∀ w,1≤w→lcs G w≤ZA (fX L r xs '' {v | w≤(c9 s L r pa co).lv v}):=by
  have hd:=xQ (L:=L) H0 jC jB H1
  have l5:∀ t,1≤(c9 s L r pa co).lv t→ fX L r xs t=
      ⁅fX L r xs ((c9 s L r pa co).df t).1,fX L r xs ((c9 s L r pa co).df t).2⁆:=
    λt ht=>aa7 H0 jC jB Hx t ht
  have j8:= oZ (c9 s L r pa co) hd (fX L r xs) l5
  refine C9 (c9 s L r pa co) hd (fX L r xs) (Qc h0) ⟨L+1,HL⟩ l5 ?_ ?_ ?_
  · intro i k _ _
    exact BK HU HL 0 (cE _ _)
  · intro t k ht _
    have h1:=a9 (j8 t) (fX L r xs k)
    rw[ht]at h1
    exact BK HU HL 1 h1
  · intro t k _ _
    exact BK HU HL ((c9 s L r pa co).lv t) (a9 (j8 t) _)
lemma aaU (p:ℕ)
    (BX:∀ w i,i< r w→xs w i∉ZA (xs w '' ZJ i)⊔dH p G w)
    (t:Fin (aD (bR L r) (L+1))):
    fX L r xs t∉ZA (fX L r xs '' {v | (c9 s L r pa co).lv v=
      (c9 s L r pa co).lv t∧v<t})⊔dH p G ((c9 s L r pa co).lv t):=by
  obtain ⟨-, -,hi⟩:=EY (r :=r) t.isLt
  intro cQ
  apply BX _ _ hi
  rw[← Ck L r xs t rfl]
  refine (sup_le_sup_right (ZW ?_) _) cQ
  rintro _ ⟨v,⟨Qj,hv2⟩,rfl⟩
  have adP:e9 (bR L r) L v.val=e9 (bR L r) L t.val:=Qj
  obtain ⟨-,hv3, -⟩:=EY (r :=r) v.isLt
  rw[adP]at hv3
  have afW:v.val<t.val:=hv2
  refine ⟨v.val - aD (bR L r) (e9 (bR L r) L t.val),?_,(Ck L r xs v adP).symm⟩
  show v.val - aD (bR L r) (e9 (bR L r) L t.val)<
    t.val - aD (bR L r) (e9 (bR L r) L t.val)
  omega
lemma Eb (u:ℕ→G) (H0:s≤ r 0) (Qw:∀ i<s,xs 0 i=u i)
    (t:Fin (aD (bR L r) (L+1))) (ht:t.val<s):fX L r xs t=u t.val:=by
 have h1:aD (bR L r) (0+1)=r 0:=qE L r
 have h0:e9 (bR L r) L t.val=0:=
   Dv (Z4 L) (Z4 _) (by omega)
 rw[Ck L r xs t h0]
 show xs 0 (t.val - 0)=u t.val
 rw[Uh]
 exact Qw _ ht
lemma xW (H0:s≤ r 0) (jC:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jB:∀ w i,i< r (w+1)→ co (w+1) i<s)
    (t:Fin (aD (bR L r) (L+1))) (ht:e9 (bR L r) L t.val=1):
    1 ≤L∧r 0≤t.val∧t.val - r 0< r 1∧
      ((kT L r pa co t).1).val=pa 1 (t.val - r 0)∧
      ((kT L r pa co t).2).val= co 1 (t.val - r 0):=by
 have hw:e9 (bR L r) L t.val=0+1:=ht
 obtain ⟨hL,hi,h1,h2⟩:=qB (pa:=pa) (co:= co) H0 jC jB t hw
 obtain ⟨-,h3, -⟩:=EY (r :=r) t.isLt
 rw[hw]at h3
 have e:aD (bR L r) (0+1)=r 0:=qE L r
 rw[e]at hi h1 h2 h3
 refine ⟨hL,h3,hi,?_,h2⟩
 rw[h1]
 show 0+pa 1 (t.val - r 0)=pa 1 (t.val - r 0)
 omega
lemma abj (H0:s≤ r 0) (jC:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jB:∀ w i,i< r (w+1)→ co (w+1) i<s)
    (Cc:∀ i i',i≤ i'→i'< r 1→ co 1 i≤ co 1 i')
    (t t':Fin (aD (bR L r) (L+1))) (ht:e9 (bR L r) L t.val=1)
    (jc:e9 (bR L r) L t'.val=1) (L8:t≤t'):
    (kT L r pa co t).2≤(kT L r pa co t').2:=by
 obtain ⟨-,h3, -, -,h2⟩:=xW (pa:=pa) (co:= co) H0 jC jB t ht
 obtain ⟨-,h3',gI, -,jO⟩:=xW (pa:=pa) (co:= co) H0 jC jB t' jc
 rw[T8,h2,jO]
 have h4:t.val≤t'.val:=T8.mp L8
 exact Cc _ _ (by omega) gI
lemma ab1 (H0:s≤ r 0) (jC:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jB:∀ w i,i< r (w+1)→ co (w+1) i<s)
    (G7:∀ i i',i< r 1→i'< r 1→pa 1 i=pa 1 i'→ co 1 i= co 1 i'→i=i')
    (t t':Fin (aD (bR L r) (L+1))) (ht:e9 (bR L r) L t.val=1)
    (jc:e9 (bR L r) L t'.val=1) (h1:(kT L r pa co t).1=(kT L r pa co t').1)
    (h2:(kT L r pa co t).2=(kT L r pa co t').2):t=t':=by
 obtain ⟨-,h3,hi,e1,e2⟩:=xW (pa:=pa) (co:= co) H0 jC jB t ht
 obtain ⟨-,h3',gI,e1',e2'⟩:=xW (pa:=pa) (co:= co) H0 jC jB t' jc
 have hp:pa 1 (t.val - r 0)=pa 1 (t'.val - r 0):=by rw[← e1, ← e1',h1]
 have hc:co 1 (t.val - r 0)= co 1 (t'.val - r 0):=by rw[← e2, ← e2',h2]
 have h4:=G7 _ _ hi gI hp hc
 exact YU (by omega)
lemma ac3 (p:ℕ) (u:ℕ→G) (H0:s≤ r 0)
    (jC:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jB:∀ w i,i< r (w+1)→ co (w+1) i<s) (H1:∀ i,i< r 1→pa 1 i<co 1 i)
    (Hx:∀ w i,i< r (w+1)→xs (w+1) i=⁅xs w (pa (w+1) i),xs 0 (co (w+1) i)⁆)
    (Qw:∀ i<s,xs 0 i=u i) (hL1:1≤L)
    (Qr :∀ k≤ s,∀ a b,a<b→ b<k→
      ⁅u a,u b⁆∈ZA (xs 1 '' {i | i< r 1∧co 1 i<k})⊔pN p G)
    {k:ℕ} (hk:k≤ s):
    d5 (pN p G) u k=ZA (fX L r xs '' {t | (c9 s L r pa co).lv t=1∧
      ((c9 s L r pa co).df t).2.val<k})⊔pN p G:=by
  apply le_antisymm
  · refine q7 (pN p G) YB ?_
    intro a b hab hb
    refine (sup_le_sup_right (ZW ?_) _) (Qr k hk a b hab hb)
    rintro _ ⟨i,⟨hi,hik⟩,rfl⟩
    have mC:=qK (L:=L) hL1 hi
    have j8:=wN (L:=L) hL1 hi
    refine ⟨⟨_,mC⟩,⟨j8,?_⟩,DU xs hL1 hi⟩
    obtain ⟨-, -, -, -,h2⟩:=xW (pa:=pa) (co:= co) H0 jC jB ⟨_,mC⟩ j8
    show ((kT L r pa co ⟨_,mC⟩).2).val<k
    rw[h2]
    show co 1 (aD (bR L r) 1+i - r 0)<k
    have e:aD (bR L r) 1+i - r 0=i:=by rw[qE];omega
    rw[e]
    exact hik
  · refine sup_le ?_ (kO _ u k)
    rw[ZE]
    rintro _ ⟨t,⟨ht1,Qg⟩,rfl⟩
    have afR:e9 (bR L r) L t.val=1:=ht1
    have hd:=xQ (L:=L) H0 jC jB H1
    have f8:((kT L r pa co t).1).val< ((kT L r pa co t).2).val:=
      XQ.mp (hd.pW t ht1)
    have LO:((kT L r pa co t).2).val<s:=
      hd.k6 t (show 1≤e9 (bR L r) L t.val by omega)
    rw [aa7 H0 jC jB Hx t (by omega),Eb u H0 Qw _ (U6 f8 LO),
      Eb u H0 Qw _ LO]
    exact gO _ u f8 Qg
lemma Q2 (p:ℕ) (u:ℕ→G) (gN:cW (pN p G) u s)
    (hWk:∀ k≤ s,d5 (pN p G) u k=ZA (fX L r xs '' {t |
      (c9 s L r pa co).lv t=1∧((c9 s L r pa co).df t).2.val<k})⊔pN p G)
    {k:ℕ} (C8:1≤k) (CX:k<s):
    ∃ t,(c9 s L r pa co).lv t=1∧((c9 s L r pa co).df t).2.val=k:=by
  by_contra hno
  push_neg at hno
  have acF:{t:Fin (aD (bR L r) (L+1)) | (c9 s L r pa co).lv t=1∧
      ((c9 s L r pa co).df t).2.val<k}={t | (c9 s L r pa co).lv t=1∧
      ((c9 s L r pa co).df t).2.val<k+1}:=by
    ext t
    simp only[UO]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨h1,by omega⟩
    · rintro ⟨h1,h2⟩
      have h3:=hno t h1
      exact ⟨h1,by omega⟩
  apply gN (k+1) (by omega) (by omega)
  rw[Xh,hWk k (by omega),hWk (k+1) (by omega),acF]
  rfl
end Flat
section NormalForm
variable {G:Type u} [Group G]
lemma Nz [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m)
    (d:aO) (hd:d.rD) (X:Fin d.n→G)
    (d6:ZA (ZF X)=⊤) (j8:∀ t,X t∈lcs G (d.lv t))
    (f9:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})):
    ∀ g:G,∃ e:Fin d.n→ℕ,(∀ t,e t<p^fo p d X t)∧g=gQ X e:=by
  intro g
  have hnf:=KY d X hp hG hd j8 f9 0 d.n
  have cQ:g∈ZA (X '' jF d 0 d.n):=by
   have cT:ZA (ZF X)≤ZA (X '' jF d 0 d.n):=by
    apply ZW;rintro _ ⟨v,rfl⟩;refine ⟨v,?_,rfl⟩;rw[d7];rcases Ym (d.lv v) with h | h
    · exact XS ⟨h.symm,v.isLt⟩
    · exact XC h
   rw[d6]at cT;exact cT (ZQ g)
  obtain ⟨e, -,he,rfl⟩:=hnf g cQ
  exact ⟨e,he,rfl⟩
lemma aaI [Finite G] {p:ℕ} (d:aO) (X:Fin d.n→G)
    (c_:ZB G=p^(∑ t,d.a t))
    (nW:∀ g:G,∃ e:Fin d.n→ℕ,(∀ t,e t<p^d.a t)∧g=gQ X e)
    (e e':Fin d.n→ℕ) (he:∀ t,e t<p^d.a t) (he':∀ t,e' t<p^d.a t)
    (h:gQ X e=gQ X e'):e=e':=by
 have kq:Zt
     (λf:(t:Fin d.n)→Fin (p^d.a t)=>gQ X (λt=> (f t:ℕ))):=by
   intro g
   obtain ⟨e0,he0,rfl⟩:=nW g
   exact ⟨λt=> ⟨e0 t,he0 t⟩,rfl⟩
 have hc:ZB ((t:Fin d.n)→Fin (p^d.a t))=ZB G:=by rw[OE,c_];simp only[Xv];exact XF _ _ _
 have eW:=(kq.bijective_of_nat_card_le (VG hc)).1
 have h2:= @eW (λt=> ⟨e t,he t⟩) (λt=> ⟨e' t,he' t⟩) h
 funext t
 exact congrArg (λf:(t:Fin d.n)→Fin (p^d.a t)=> ((f t:Fin _):ℕ)) h2
end NormalForm
section SimsCore
variable {G:Type u} [Group G]
noncomputable def bD (G:Type u) [Group G]:ℕ:=
  sInf {k | ∃ u:Fin k→G,
    lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2}
def Ll {k:ℕ} (x:Fin k→G) (i:ℕ):G:=if h:i<k then x ⟨i,h⟩ else 1
lemma Q9 {k:ℕ} (x:Fin k→G) {i:ℕ} (h:i<k):Ll x i=x ⟨i,h⟩:=dif_pos h
lemma Kw {k:ℕ} (x:Fin k→G):ZF x =Ll x '' ZJ k:=by
 ext y;constructor
 · rintro ⟨i,rfl⟩
   exact ⟨i.val,i.isLt,Q9 x i.isLt⟩
 · rintro ⟨i,hi,rfl⟩
   exact ⟨⟨i,hi⟩,(Q9 x hi).symm⟩
lemma acz [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) {t:ℕ}
    (ht:t<bD G) (v:ℕ→G):
    ¬ lcs G 1≤⁅ZA (v '' ZJ t),ZA (v '' ZJ t)⁆⊔
      pN p G:=by
 intro h
 have hB:(⁅ZA (v '' ZJ t),ZA (v '' ZJ t)⁆⊔
     lcs G 2).Normal:=by
  refine eo (n:=1) YB (sup_le ?_ (bC (by omega)))
  exact YD.mpr (λx _ y _=>cE x y)
 have h2:lcs G 1≤⁅ZA (v '' ZJ t),ZA (v '' ZJ t)⁆⊔
     lcs G 2:=by
  refine D9 hp hG (lcs G 1) _ ?_ ?_
  · intro x hx y hy
    exact ZO
      (bC (D:=G) (show 2≤1+1+1 by omega) (d8 hx hy))
  · rw[sup_assoc]
    exact h
 have cT:bD G≤t:=by
  apply Wj;refine ⟨λi=>v i,?_⟩
  have e:ZF (λi:Fin t=>v i)=v '' ZJ t:=by
    ext x;constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.isLt,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  rw[e];exact h2
 omega
lemma DQ [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) {s:ℕ}
    {u:ℕ→G} (hW:d5 (pN p G) u s=lcs G 1):
    lcs G 1≤ZA (wX s u 1)⊔lcs G 2:=by
 apply BU hp hG 0 (wX s u 1) (GF s u 0)
 refine (VG hW.symm).trans ?_
 refine q7 (pN p G) YB ?_
 intro a b hab hb
 exact ZL (ZD ⟨(a,b),⟨hab,hb⟩,rfl⟩)
lemma Gz [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m)
    (wZ:lcs G 1≠⊥):
    2 ≤ bD G∧∃ u:ℕ→G,cW (pN p G) u (bD G)∧
      d5 (pN p G) u (bD G)=lcs G 1∧
      (∀ k<bD G,u k∉ZA (u '' ZJ k)⊔cD p G)∧
      lcs G 1≤⁅ZA (u '' ZJ (bD G)),
        ZA (u '' ZJ (bD G))⁆⊔lcs G 2:=by
 have:Fact p.Prime:=⟨hp⟩
 have:XP G:=(Z9 hG).isNilpotent
 obtain ⟨N,hN⟩:∃ N,lcs G N=⊥:=Yl.mp inferInstance
 let e:Fin (ZB G)→G:=(WI G).symm
 have he:ZF e=Rh:=TJ _
 have dY:{k | ∃ u:Fin k→G,
     lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
       lcs G 2}.Nonempty:=by
   refine ⟨ZB G,e,?_⟩
   rw[he,WJ]
   exact Wr
 obtain ⟨x,hx⟩:∃ x:Fin (bD G)→G,
     lcs G 1≤⁅ZA (ZF x),ZA (ZF x)⁆⊔lcs G 2:=
   Ww dY
 have hs:2≤bD G:=by
  by_contra f8;have hk:bD G≤1:=by omega
  have Qt:⁅ZA (ZF x),ZA (ZF x)⁆≤⊥:=by
   refine je ?_;rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩;have hij:i=j:=YU (by have:=i.isLt; have:=j.isLt; omega)
   rw[hij,commutatorElement_self];exact one_mem _
  have h12:lcs G 1≤lcs G 2:=W0 hx (sup_le (W0 Qt bot_le) YJ)
  have ab6:∀ n,lcs G 1≤lcs G (n+1):=by
   intro n;induction n with
   | zero=>exact YJ
   | succ n ih=>
     refine W0 h12 ?_
     rw[lcs_succ 1,lcs_succ (n+1)]
     exact XI ih YJ
  have tB:lcs G 1≤⊥:=by rw[← hN];exact W0 (ab6 N) (bC (by omega))
  exact wZ (le_bot_iff.mp tB)
 have adK:lcs G 1≤⁅ZA (Ll x '' ZJ (bD G)),
     ZA (Ll x '' ZJ (bD G))⁆⊔pN p G:=by
  rw[← Kw]
  exact hx.trans (Sa (ez p) _)
 obtain ⟨u, -,gN,hW,i8, -, -⟩:=abO hp hG (pN p G) (cD p G)
   (ez p) (k9 p) (dK p 0) (gP p)
   (λg m hm=>cO (vZ p hm g)) (bD G) (Ll x) adK
   (λt ht v _=>acz hp hG ht v)
 have dC:=DQ hp hG hW
 have wc:ZA (wX (bD G) u 1)≤
     ⁅ZA (u '' ZJ (bD G)),
       ZA (u '' ZJ (bD G))⁆:=by
  rw[ZE]
  rintro _ ⟨ab,hab,rfl⟩
  exact Zu
    (ZD ⟨ab.1,U6 hab.1 hab.2,rfl⟩)
    (ZD ⟨ab.2,hab.2,rfl⟩)
 exact ⟨hs,u,gN,hW,i8,dC.trans (sup_le_sup_right wc _)⟩
end SimsCore
section aZ
variable {G:Type u} [Group G]
structure aE (p:ℕ) (u:ℕ→G) (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ):Prop where
  core:∀ t:Fin d.n,t.val<d.s→X t=u t.val
  valid:d.Valid
  bounded:d.Bounded p
  fq:iE p d X
  a_pos:∀ t,1≤d.a t
  GC:d.n≤∑ t,d.a t
  f4:∀ (t:Fin d.n) (w:ℕ),d.lv t=w↔aD r w≤t.val∧t.val<aD r w+r w
  lM:∀ w,p^r w*ZB (dH p G w)=ZB (lcs G w)
  F9 :∀ t,X t∉ZA (X '' {v | d.lv v=d.lv t∧v<t})⊔
    dH p G (d.lv t)
  y5:∀ w,lcs G w≤ZA (X '' {t | d.lv t=w})⊔lcs G (w+1)
  Jq:∀ t t',d.lv t=1→d.lv t'=1→t≤t'→(d.df t).2≤(d.df t').2
  Mh :∀ t t',d.lv t=1→d.lv t'=1→(d.df t).1=(d.df t').1→
    (d.df t).2=(d.df t').2→t=t'
  flag:∀ k≤d.s,d5 (pN p G) u k=
    ZA (X '' {t | d.lv t=1∧(d.df t).2.val<k})⊔pN p G
  Iq:∀ k,1≤k→k<d.s→∃ t,d.lv t=1∧(d.df t).2.val=k
  lO:∀ g:G,∃ e:Fin d.n→ℕ,(∀ t,e t<p^d.a t)∧g=gQ X e
  u8 :∀ e e':Fin d.n→ℕ,(∀ t,e t<p^d.a t)→(∀ t,e' t<p^d.a t)→
    gQ X e=gQ X e'→e=e'
  Lc:∀ w,1≤w→lcs G w≤ZA (X '' {t | w≤d.lv t})
  abp:∀ (w j:ℕ),∀ z∈ZA (X '' jF d w j),∃ e:Fin d.n→ℕ,
    (∀ t,e t≠0→t∈jF d w j)∧(∀ t,e t<p^d.a t)∧z=gQ X e
  ado:∃ c,d.n=aD r c
  w3:∀ t,d.lv t=2→(d.df t).2.val≤(d.df (d.df t).1).2.val
lemma JI [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) {s L:ℕ}
    {r :ℕ→ℕ} {xs:ℕ→ℕ→G} {pa co:ℕ→ℕ→ℕ} (u:ℕ→G)
    (H0:s≤ r 0) (jC:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jB:∀ w i,i< r (w+1)→ co (w+1) i<s) (H1:∀ i,i< r 1→pa 1 i<co 1 i)
    (Hx:∀ w i,i< r (w+1)→xs (w+1) i=⁅xs w (pa (w+1) i),xs 0 (co (w+1) i)⁆)
    (Qw:∀ i<s,xs 0 i=u i) (h0:ZA (xs 0 '' ZJ (r 0))=⊤)
    (HU:∀ w,w+1≤L→lcs G (w+1)≤
      ZA (xs (w+1) '' ZJ (r (w+1)))⊔lcs G (w+2))
    (HL:lcs G (L+1)=⊥) (hL1:1≤L)
    (BX:∀ w i,i< r w→xs w i∉ZA (xs w '' ZJ i)⊔dH p G w)
    (EW:∀ w≤L,p^r w*ZB (dH p G w)=ZB (lcs G w))
    (Qr :∀ k≤ s,∀ a b,a<b→ b<k→
      ⁅u a,u b⁆∈ZA (xs 1 '' {i | i< r 1∧co 1 i<k})⊔pN p G)
    (Cc:∀ i i',i≤ i'→i'< r 1→ co 1 i≤ co 1 i')
    (G7:∀ i i',i< r 1→i'< r 1→pa 1 i=pa 1 i'→ co 1 i= co 1 i'→i=i')
    (gN:cW (pN p G) u s) (Hw3:∀ i,i< r 2→ co 2 i≤ co 1 (pa 2 i)):
    ∃ (d:aO) (X:Fin d.n→G),d.s=s∧aE p u d X (bR L r)∧
      ∀ w i,w≤L→i< r w→dL d X (aD (bR L r) w+i)=xs w i:=by
  have hd:=xQ (s:=s) (L:=L) H0 jC jB H1
  have l5:∀ t,1≤(c9 s L r pa co).lv t→ fX L r xs t=
      ⁅fX L r xs ((c9 s L r pa co).df t).1,fX L r xs ((c9 s L r pa co).df t).2⁆:=
    λt ht=>aa7 H0 jC jB Hx t ht
  have d6:=Qc (L:=L) h0
  have f9:=abi (s:=s) (pa:=pa) (co:= co) H0 jC jB H1 Hx h0 HU HL
  have j8:= oZ (c9 s L r pa co) hd (fX L r xs) l5
  obtain ⟨b,c,hv,hb,hr⟩:=
    MY (c9 s L r pa co) (fX L r xs) hp hG hd d6 l5 f9
  have i8:=aaU (s:=s) (L:=L) (pa:=pa) (co:= co) p BX
  have ha1:∀ t,1≤fo p (c9 s L r pa co) (fX L r xs) t:=by
   intro t;by_contra h0';have hz:fo p (c9 s L r pa co) (fX L r xs) t=0:=by omega
   have cQ:=pZ (c9 s L r pa co) (fX L r xs) hG t;rw[hz,XB,pow_one]at cQ;apply i8 t;refine (ZE _).mpr ?_ cQ;rintro _ ⟨v,Me,rfl⟩;rcases (d7 (c9 s L r pa co)).mp Me with h | ⟨h1,h2⟩
   · exact ZO (dK p _
       (bC (D:=G) (show (c9 s L r pa co).lv t+1≤(c9 s L r pa co).lv v
         from h) (j8 v)))
   · exact ZL (ZD ⟨v,⟨h1.symm,XQ.mpr h2⟩,rfl⟩)
  have hWk:∀ k≤ s,d5 (pN p G) u k=ZA (fX L r xs '' {t |
      (c9 s L r pa co).lv t=1∧((c9 s L r pa co).df t).2.val<k})⊔pN p G:=
    λk hk=>ac3 p u H0 jC jB H1 Hx Qw hL1 Qr hk
  have nW:=Nz hp hG (c9 s L r pa co) hd (fX L r xs) d6 j8 f9
  have aeT:=KY (c9 s L r pa co) (fX L r xs) hp hG hd j8 f9
  have hw3:∀ t:Fin (c9 s L r pa co).n,(c9 s L r pa co).lv t=2→
      ((c9 s L r pa co).df t).2.val≤
        ((c9 s L r pa co).df ((c9 s L r pa co).df t).1).2.val:=by
   intro t ht
   have jc:e9 (bR L r) L t.val=1+1:=ht
   obtain ⟨-,hi,h1,h2⟩:=qB (L:=L) (pa:=pa) (co:= co) H0 jC jB t jc
   have JR:(c9 s L r pa co).lv ((c9 s L r pa co).df t).1+1=
       (c9 s L r pa co).lv t:=hd.yW t (by omega)
   have ht1:e9 (bR L r) L ((kT L r pa co t).1).val=0+1:=by
    have e:(c9 s L r pa co).lv ((c9 s L r pa co).df t).1=1:=by omega
    exact e
   obtain ⟨-, -, -,h4⟩:=qB (L:=L) (pa:=pa) (co:= co) H0 jC jB _ ht1
   have h5:((kT L r pa co t).1).val - aD (bR L r) (0+1)=
       pa (1+1) (t.val - aD (bR L r) (1+1)):=by
    rw[h1]
    exact Yk _ _
   show ((kT L r pa co t).2).val≤((kT L r pa co (kT L r pa co t).1).2).val
   rw[h4,h2,h5]
   exact Hw3 _ hi
  refine ⟨⟨(c9 s L r pa co).n,(c9 s L r pa co).s,(c9 s L r pa co).lv,
    (c9 s L r pa co).df,fo p (c9 s L r pa co) (fX L r xs),b,c⟩,fX L r xs,rfl,?_,
    λw i hw hi=>?_⟩
  refine
    { core:=λt ht=>Eb u H0 Qw t ht
      valid:=hv
      bounded:=hb
      fq:=hr
      a_pos:=ha1
      GC:=?_
      f4:=?_
      lM:=?_
      F9:=i8
      y5:=?_
      Jq:=λt t' ht jc L8=>abj H0 jC jB Cc t t' ht jc L8
      Mh:=λt t' ht jc h1 h2=>ab1 H0 jC jB G7 t t' ht jc h1 h2
      flag:=hWk
      Iq:=λk C8 CX=>Q2 p u gN hWk C8 CX
      lO:=nW
      u8:=λe e' he he' h=>aaI _ (fX L r xs) hr.card nW e e' he he' h
      Lc:= f9
      abp:=λw j=>aeT w j
      ado:=⟨L+1,rfl⟩
      w3:=hw3 }
  · calc aD (bR L r) (L+1)=∑ _t:Fin (aD (bR L r) (L+1)),1:=by simp
      _ ≤∑ t,fo p (c9 s L r pa co) (fX L r xs) t:=
        Z7 (λt _=>ha1 t)
  · intro t w
    constructor
    · intro h
      have h':e9 (bR L r) L t.val=w:=h
      obtain ⟨h1,h2, -⟩:=B4 (ℓ:=bR L r) t.isLt
      rw[h']at h1 h2
      rw[dO]at h2
      exact ⟨h1,h2⟩
    · rintro ⟨h1,h2⟩
      by_cases hw:w≤L
      · exact Dv hw h1 (lt_of_lt_of_eq h2 (dO (bR L r) w).symm)
      · exfalso
        have h3:=h_ (bR L r) (show L+1≤w by omega)
        have h4:t.val<aD (bR L r) (L+1):=t.isLt
        omega
  · intro w
    by_cases hw:w≤L
    · rw[lL hw]
      exact EW w hw
    · rw [aa6 hw,XB,W6]
      obtain ⟨w',rfl⟩:∃ w',w=w'+1:=⟨w - 1,by omega⟩
      have h1:lcs G (w'+1)=⊥:=le_bot_iff.mp
        ((bC (D:=G) (show L+1≤w'+1 by omega)).trans (VG HL))
      have h2:dH p G (w'+1)=⊥:=le_bot_iff.mp ((pU p w').trans (VG h1))
      rw[h1,h2]
  · intro w
    rcases w with _ | w
    · rw [lcs_zero, ← h0]
      refine le_sup_of_le_left (ZW ?_)
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨⟨_,qK (Z4 L) hi⟩,wN (Z4 L) hi,
        DU xs (Z4 L) hi⟩
    · exact BK (s:=s) (pa:=pa) (co:= co) HU HL w
  · show (if h:aD (bR L r) w+i<aD (bR L r) (L+1) then
        fX L r xs ⟨aD (bR L r) w+i,h⟩ else 1)=xs w i
    rw[dif_pos (qK hw hi)]
    exact DU xs hw hi
noncomputable def gR [Finite G] (p s:ℕ) (u:ℕ→G) (w:ℕ):ℕ:=
  (a7 p s u (gz p s u) w).r
noncomputable def AR [Finite G] (p s:ℕ) (u:ℕ→G) (w i:ℕ):G:=
  (a7 p s u (gz p s u) w).x i
noncomputable def QE [Finite G] (p s:ℕ) (u:ℕ→G) (w i:ℕ):ℕ:=
  (a7 p s u (gz p s u) w).l4 i
noncomputable def Bn [Finite G] (p s:ℕ) (u:ℕ→G) (w i:ℕ):ℕ:=
  (a7 p s u (gz p s u) w).gJ i
lemma rO (p s:ℕ) (u:ℕ→G) (L0:lR G) (i:ℕ):
    (a7 p s u L0 1).gJ i=ew (dD (dV s u 0 L0) (dH p G 1) (cN s 0 L0)) i/s:=by
 rw[xG]
 exact t9
lemma D3 (p s:ℕ) (u:ℕ→G) (L0:lR G) (i:ℕ):
    (a7 p s u L0 1).l4 i=ew (dD (dV s u 0 L0) (dH p G 1) (cN s 0 L0)) i % s:=by
 rw[xG]
 exact u6
lemma vX (p s:ℕ) (u:ℕ→G) (L0:lR G) {i i':ℕ} (h:i≤ i')
    (gI:i'< (a7 p s u L0 1).r):(a7 p s u L0 1).gJ i≤(a7 p s u L0 1).gJ i':=by
 rw[rO,rO]
 have h1:i'< (dD (dV s u 0 L0) (dH p G 1) (cN s 0 L0)).card:=gI
 exact Nat.div_le_div_right (ace _ h h1)
lemma Ej (p s:ℕ) (u:ℕ→G) (L0:lR G) {i i':ℕ}
    (hi:i< (a7 p s u L0 1).r) (gI:i'< (a7 p s u L0 1).r)
    (hp:(a7 p s u L0 1).l4 i=(a7 p s u L0 1).l4 i')
    (hc:(a7 p s u L0 1).gJ i=(a7 p s u L0 1).gJ i'):i=i':=by
 rw[D3,D3]at hp
 rw[rO,rO]at hc
 have h1:=W7 (ew (dD (dV s u 0 L0) (dH p G 1) (cN s 0 L0)) i) s
 have h2:=W7 (ew (dD (dV s u 0 L0) (dH p G 1) (cN s 0 L0)) i') s
 rw[hp,hc]at h1
 exact abn _ hi gI (h1.symm.trans h2)
lemma Iw [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) {s:ℕ}
    (hs:2≤ s) (u:ℕ→G) (gN:cW (pN p G) u s)
    (hW:d5 (pN p G) u s=lcs G 1)
    (i8:∀ k<s,u k∉ZA (u '' ZJ k)⊔cD p G):
    ∃ (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ),d.s=s∧d.n≤ m∧
      r 0=ZP G∧aE p u d X r :=by
 have:Fact p.Prime:=⟨hp⟩
 have nZ:IsPGroup p G:=Z9 hG
 have:XP G:=nZ.isNilpotent
 have lN:0<s:=by omega
 have kV:∀ a<s,(gz p s u).x a=u a:=λa ha=>oc p s u ha
 have kG:s≤(gz p s u).r :=VY s _
 have wJ:ZA ((gz p s u).x '' ZJ (gz p s u).r)=⊤:=by apply e8;rw[eD nZ,Yo];intro g _;exact abQ p s u g
 have dC:=DQ hp hG hW
 have hU:=NV p s u (gz p s u) hp hG lN kV (by rw[wJ,Oo]) dC kG
 obtain ⟨N,hN⟩:∃ N,lcs G N=⊥:=Yl.mp inferInstance
 have hL:lcs G (N+1+1)=⊥:=
   le_bot_iff.mp (hN▸bC (D:=G) (show N≤N+1+1 by omega))
 have BX:∀ w i,i<gR p s u w→
     AR p s u w i∉ZA (AR p s u w '' ZJ i)⊔dH p G w:=by
  intro w i hi
  rcases w with _ | w
  · exact aas p s u i8 hi
  · exact JE p s u (gz p s u) w hi
 have Heq:∀ w,ZA (AR p s u w '' ZJ (gR p s u w))⊔dH p G w=
     lcs G w:=by
  intro w
  rcases w with _ | w
  · show ZA ((gz p s u).x '' ZJ (gz p s u).r)⊔cD p G=lcs G 0
    rw[wJ,Oo,lcs_zero]
  · apply le_antisymm
    · refine sup_le ?_ (pU p w)
      rw[ZE]
      rintro _ ⟨i, -,rfl⟩
      exact oO p s u (gz p s u) (w+1) i
    · exact (hU w).trans (Sa (dK p (w+1)) _)
 have EW:∀ w,p^gR p s u w*ZB (dH p G w)=ZB (lcs G w):=by
  intro w;have cQ:∀ i,AR p s u w i∈lcs G w:=λi=>oO p s u (gz p s u) w i
  have hN':∀ j,(ZA (AR p s u w '' ZJ j)⊔dH p G w).Normal:=
    λj=>jX p w _ (by rintro _ ⟨i, -,rfl⟩; exact cQ i)
  have h1:=tQ hp hG (dH p G w) (v:=AR p s u w) (gR p s u w)
    (λk hk=>BX w k hk)
  have h2:=lP hp.pos (dH p G w) (AR p s u w) hN'
    (λj=>rP p w _ (cQ j)) (gR p s u w)
  rw[Heq w]at h1 h2;exact le_antisymm h1 h2
 have aer :gR p s u 0=ZP G:=by
  have h1:p^gR p s u 0*ZB (cD p G)=ZB (lcs G 0):=EW 0;have h2:=Xg (frattini G);rw[lK nZ,eD nZ]at h2;have h3:ZB (lcs G 0)=ZB G:=by rw[lcs_zero,Yv]
  have h4:0<ZB (cD p G):=XM
  have h6:p^gR p s u 0*ZB (cD p G)=p^ZP G*ZB (cD p G):=by rw[← h2, ← h3,h1]
  exact Zj hp.two_le (YS h4 h6)
 have jC:∀ w i,i<gR p s u (w+1)→QE p s u (w+1) i<gR p s u w:=
   λw i hi=> (mL p s u (gz p s u) lN kG w hi).1
 have jB:∀ w i,i<gR p s u (w+1)→Bn p s u (w+1) i<s:=
   λw i hi=> (mL p s u (gz p s u) lN kG w hi).2.1
 have H1:∀ i,i<gR p s u 1→QE p s u 1 i<Bn p s u 1 i:=
   λi hi=> (mL p s u (gz p s u) lN kG 0 hi).2.2.1 rfl
 have Hx:∀ w i,i<gR p s u (w+1)→ AR p s u (w+1) i=
     ⁅AR p s u w (QE p s u (w+1) i),AR p s u 0 (Bn p s u (w+1) i)⁆:=by
  intro w i hi
  obtain ⟨-,hc, -,he⟩:=mL p s u (gz p s u) lN kG w hi
  have e0:AR p s u 0 (Bn p s u (w+1) i)=u (Bn p s u (w+1) i):= oc p s u hc
  rw[e0]
  exact he
 have Qr :∀ k≤ s,∀ a b,a<b→ b<k→⁅u a,u b⁆∈
     ZA (AR p s u 1 '' {i | i<gR p s u 1∧Bn p s u 1 i<k})⊔pN p G:=
   λk hk a b hab hb=>m8 p s u (gz p s u) lN kV hk hab hb
 have Cc:∀ i i',i≤ i'→i'<gR p s u 1→Bn p s u 1 i≤Bn p s u 1 i':=
   λi i' h gI=>vX p s u (gz p s u) h gI
 have G7:∀ i i',i<gR p s u 1→i'<gR p s u 1→QE p s u 1 i=QE p s u 1 i'→
     Bn p s u 1 i=Bn p s u 1 i'→i=i':=
   λi i' hi gI hp' hc=>Ej p s u (gz p s u) hi gI hp' hc
 have Hw3:∀ i,i<gR p s u 2→Bn p s u 2 i≤Bn p s u 1 (QE p s u 2 i):=
   λi hi=>U_ p s u (gz p s u) hi
 obtain ⟨d,X,pH,nY, -⟩:=JI (L:=N+1) (r :=gR p s u) (xs:=AR p s u)
   (pa:=QE p s u) (co:=Bn p s u) hp hG u kG jC jB H1 Hx kV wJ (λw _=>hU w) hL
   (by omega) BX (λw _=>EW w) Qr Cc G7 gN Hw3
 refine ⟨d,X,bR (N+1) (gR p s u),pH,?_,?_,nY⟩
 · have h1:=nY.fq.card
   rw[hG]at h1
   have h2:=Zj hp.two_le h1
   rw[h2]
   exact nY.GC
 · rw[lL (Z4 _)]
   exact aer
lemma r8 [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m)
    (wZ:lcs G 1≠⊥):
    ∃ (u :ℕ→G) (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ),
      2≤bD G∧d.s=bD G∧
      lcs G 1≤⁅ZA (u '' ZJ d.s),ZA (u '' ZJ d.s)⁆⊔
        lcs G 2∧
      cW (pN p G) u d.s∧d5 (pN p G) u d.s=lcs G 1∧
      (∀ k<d.s,u k∉ZA (u '' ZJ k)⊔cD p G)∧
      d.n≤ m∧r 0=ZP G∧aE p u d X r :=by
 obtain ⟨bU,u,gN,hW,i8,dC⟩:=Gz hp hG wZ
 obtain ⟨d,X,r,pH,b8,ad2,nY⟩:=Iw hp hG bU u gN hW i8
 refine ⟨u,d,X,r,bU,pH,?_,?_,?_,?_,b8,ad2,nY⟩
 · rw[pH]
   exact dC
 · rw[pH]
   exact gN
 · rw[pH]
   exact hW
 · rw[pH]
   exact i8
end aZ
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
abbrev aR (c:ℕ) (r :Fin c→ℕ):Type:=Σ i:Fin c,Fin (r i)
abbrev kL (p c:ℕ) (r :Fin c→ℕ) (a:aR c r→ℕ):Type:=
  (k:aR c r)→(h:aR c r)→Fin (p^a h)
section PowerWordCount
variable (p:ℕ) {c:ℕ} {r :Fin c→ℕ} (a:aR c r→ℕ)
def kv (k h:aR c r) (x:ℕ):Prop:=
  k.1<h.1∨(h.1=k.1∧h.2.val<k.2.val∧p∣x)∨x =0
def oH (B:kL p c r a):Prop:=∀ k h,kv p k h (B k h).val
def BV (k h:aR c r):ℕ:=
  (if k.1<h.1 then a h else 0)+(if h.1=k.1∧h.2.val<k.2.val then a h - 1 else 0)
def sL (i:Fin c):ℕ:=∑ v:Fin (r i),a ⟨i,v⟩
def oa (i:Fin c):ℕ:=∑ u∈Za.filter (λu=>i<u),sL a u
def qw:ℕ:=
  ∑ i:Fin c,(r i* oa a i+∑ v:Fin (r i),(r i - 1 - v.val)*(a ⟨i,v⟩ - 1))
def kM:ℕ:=
  ∑ i:Fin c,(r i* oa a i+(r i - 1)*(sL a i - r i))
lemma QY (k h:aR c r):
    ZB {x:Fin (p^a h)//kv p k h x.val}≤p^BV a k h:=by
 unfold BV
 by_cases h1:k.1<h.1
 · have h2:¬ (h.1=k.1∧h.2.val<k.2.val):=by intro h';rw[h'.1]at h1;exact Um _ h1
   rw[if_pos h1,if_neg h2,add_zero]
   calc ZB {x:Fin (p^a h)//kv p k h x.val}≤ZB (Fin (p^a h)):=
         Finite.card_subtype_le _
     _=p^a h:=Xv _
 · by_cases h2:h.1=k.1∧h.2.val<k.2.val
   · rw [if_neg h1,if_pos h2,zero_add]
     have xP:∀ x:{x:Fin (p^a h)//kv p k h x.val},p∣x.1.val:=by
      intro x;have hx:=x.2;unfold kv at hx;rcases hx with h' | ⟨_,_,hd⟩ | h0
      · exact absurd h' h1
      · exact hd
      · rw[h0]
        exact dvd_zero p
     have f8:∀ x:{x:Fin (p^a h)//kv p k h x.val},x.1.val/p<p^(a h - 1):=by
      intro x;have hx:x.1.val<p^a h:=x.1.isLt;rcases Ym (a h) with ha | ha
      · have hp1:p^a h=1:=by rw[ha,XB]
        have kV:x.1.val=0:=by omega
        have e:a h - 1=0:=by omega
        rw[e,kV,Nat.zero_div,XB]
        exact Nat.one_pos
      · obtain ⟨n,hn⟩:∃ n,a h=n+1:=⟨a h - 1,by omega⟩
        have p8:x.1.val<p*p^n:=by rw[← Vf, ← hn];exact hx
        have e:a h - 1=n:=by omega
        rw[e]
        exact Nat.div_lt_of_lt_mul p8
     let f:{x:Fin (p^a h)//kv p k h x.val}→Fin (p^(a h - 1)):=
       λx => ⟨x.1.val/p,f8 x⟩
     have hf:Zv f:=by
      intro x y Bl;have e:x.1.val/p=y.1.val/p:= congrArg SP Bl;apply Zm;apply YU
      calc x.1.val=x.1.val/p*p:=(OW (xP x)).symm
        _=y.1.val/p*p:=by rw[e]
        _=y.1.val:= OW (xP y)
     calc ZB {x:Fin (p^a h)//kv p k h x.val}≤ZB (Fin (p^(a h - 1))):=
           Z8 f hf
       _=p^(a h - 1):=Xv _
   · rw [if_neg h1,if_neg h2,add_zero,XB]
     have h0:∀ x:{x:Fin (p^a h)//kv p k h x.val},x.1.val=0:=by
      intro x;have hx:=x.2;unfold kv at hx;rcases hx with h' | ⟨e1,e2,_⟩ | h0
      · exact absurd h' h1
      · exact (h2 ⟨e1,e2⟩).elim
      · exact h0
     have hf:Zv (λ_:{x:Fin (p^a h)//kv p k h x.val}=> ()):=by intro x y _;apply Zm;apply YU;rw[h0 x,h0 y]
     calc ZB {x:Fin (p^a h)//kv p k h x.val}≤ZB Unit:=
           Z8 _ hf
       _=1:=Nat.card_unique
lemma Fw:
    ZB {B:kL p c r a//oH p a B}≤p^(∑ k,∑ h,BV a k h):=by
 have e1:{B:kL p c r a//oH p a B}≃
     ((k:aR c r)→{row:(h:aR c r)→Fin (p^a h)//
       ∀ h,kv p k h (row h).val}):=
   @Equiv.subtypePiEquivPi (aR c r) (λ_=> (h:aR c r)→Fin (p^a h))
     (λk row=> ∀ h,kv p k h (row h).val)
 have e2:∀ k:aR c r,{row:(h:aR c r)→Fin (p^a h)//
     ∀ h,kv p k h (row h).val}≃
     ((h:aR c r)→{x:Fin (p^a h)//kv p k h x.val}):=
   fun k=> @Equiv.subtypePiEquivPi (aR c r) (λh=>Fin (p^a h))
     (λh x =>kv p k h x.val)
 rw[YA e1,OE]
 calc ∏ k,ZB {row:(h:aR c r)→Fin (p^a h)//∀ h,kv p k h (row h).val}
       = ∏ k,∏ h,ZB {x:Fin (p^a h)//kv p k h x.val}:=by
         refine Tw rfl λk _=>?_
         rw[YA (e2 k),OE]
   _ ≤ ∏ k,∏ h,p^BV a k h:=
         Uw λk _=>Uw λh _=>QY p a k h
   _=p^(∑ k,∑ h,BV a k h):=by simp only[XF]
lemma abx:∑ k,∑ h,BV a k h=qw a:=by
 unfold qw;rw[Tj];refine Z5 rfl λi _=>?_
 have hA:∑ h:aR c r,(if i<h.1 then a h else 0)= oa a i:=by
   rw[Tj];unfold oa sL;rw[Xn];refine Z5 rfl λu _=>?_
   by_cases hu:i<u
   · simp[hu]
   · simp[hu]
 have hB:∀ j:Fin (r i),
     ∑ h:aR c r,(if h.1=i∧h.2.val<j.val then a h - 1 else 0)=
       ∑ v:Fin (r i),(if v.val<j.val then a ⟨i,v⟩ - 1 else 0):=by
   intro j
   rw[Tj,Fintype.sum_eq_single i]
   · simp
   · intro u hu
     simp[hu]
 have afl:∀ j:Fin (r i),∑ h,BV a ⟨i,j⟩ h=
     oa a i+∑ v:Fin (r i),(if v.val<j.val then a ⟨i,v⟩ - 1 else 0):=by
   intro j
   rw[← hA, ← hB j, ← WG]
   rfl
 rw [Z5 rfl λj _=>afl j,WG,Yt,
   Y9,Z3,smul_eq_mul,OX]
 congr 1;refine Z5 rfl λv _=>?_
 rw[← Xn,Yt,smul_eq_mul];congr 1;rw[← Fin.card_Ioi (a:=v)];congr 1;ext j;simp
lemma Cj (ha:∀ k,1≤a k):qw a≤kM a:=by
 unfold qw kM;refine Z7 λi _=>?_
 have hs:∑ v:Fin (r i),(a ⟨i,v⟩ - 1)=sL a i - r i:=by
  have h1:∑ v:Fin (r i),(a ⟨i,v⟩ - 1+1)=sL a i:=
    Z5 rfl λv _=>V5 (ha _)
  rw [WG,Yt,Y9,Z3,
    smul_eq_mul,Ud]at h1
  omega
 have h2:∑ v:Fin (r i),(r i - 1 - v.val)*(a ⟨i,v⟩ - 1)≤
     ∑ v:Fin (r i),(r i - 1)*(a ⟨i,v⟩ - 1):=
   Z7 λv _=>Zw (Ra _ _) YJ
 rw[← Ob,hs]at h2;exact Tk h2 _
lemma KG:
    ZB {B:kL p c r a//oH p a B}≤p^qw a:=by
 rw[← abx]
 exact Fw p a
end PowerWordCount
section PowerWordGroup
variable {p:ℕ} [hp:Fact p.Prime]
lemma xO {Q:Type u} [Group Q] [Finite Q] (hQ:IsPGroup p Q)
    {n:ℕ} (y:Fin n→Q) (d6:ZA (ZF y)=⊤)
    (O8:∀ v,ZA (y '' {w | w≠v})≠⊤) (e:Fin n→ℕ)
    (he:(ZV λv=>y v^e v).prod∈frattini Q) (v:Fin n):p∣e v:=by
  by_contra hv
  have kB:(dN Q).ker= frattini Q:=Kd hQ
  have qu:∏ w,(dN Q) (y w)^e w=1:=by
   have h1:(dN Q) (ZV λv=>y v^e v).prod=1:=by rw[← Zn,kB];exact he
   rw[Rr,UE,O1]at h1;simp only[TW,map_pow]at h1;exact h1
  have hM:(dN Q) (y v)^e v∈(ZA (y '' {w | w≠v})).map (dN Q):=by
    have h2:(dN Q) (y v)^e v*
        ∏ w∈Za.erase v,(dN Q) (y w)^e w=1:=by
     rw [UR Za (λw=> (dN Q) (y w)^e w)
       (Zd v)]
     exact qu
    have h3:∏ w∈Za.erase v,(dN Q) (y w)^e w∈
        (ZA (y '' {w | w≠v})).map (dN Q):=by
      refine prod_mem λw hw=>?_
      have cQ:y w∈y '' {w | w≠v}:=⟨w,WE hw,rfl⟩
      exact pow_mem (V8 (dN Q) (ZD cQ)) _
    rw[TD h2];exact inv_mem h3
  have aeq:(dN Q) (y v)^p=1:=by rw[← map_pow, ← Zn,kB,eD hQ];exact gP p (y v)
  have acC:Nat.Coprime (e v) p:=
    Nat.Coprime.symm ((Tu hp.out).mpr hv)
  have hyM:(dN Q) (y v)∈(ZA (y '' {w | w≠v})).map (dN Q):=by
    have e1:(dN Q) (y v)=((dN Q) (y v)^(e v:ℤ))^(Nat.gcdA (e v) p)*
        ((dN Q) (y v)^(p:ℤ))^(Nat.gcdB (e v) p):=by
     rw [← Tz, ← Tz, ← Oj, ← OZ,Nat.Coprime.gcd_eq_one acC,
       PY,zpow_one]
    rw[e1];refine mul_mem (Ol ?_ _) (Ol ?_ _)
    · rw[Wt]
      exact hM
    · rw[Wt,aeq]
      exact one_mem _
  obtain ⟨s,hs,hsy⟩:=Zp.mp hyM
  have hyK:y v∈ZA (y '' {w | w≠v})⊔frattini Q:=by
    have hk:s⁻¹*y v∈frattini Q:=by rw[← kB,Zn,YN,WA,hsy,Om]
    have oC:y v=s*(s⁻¹*y v):=by group
    rw[oC];exact VO hs hk
  have qy:ZA (y '' {w | w≠v})⊔frattini Q=⊤:=by
    rw[Yo, ← d6,ZE];rintro _ ⟨w,rfl⟩;by_cases hw:w=v
    · rw[hw]
      exact hyK
    · have cQ:y w∈y '' {w | w≠v}:=⟨w,hw,rfl⟩
      exact ZL (ZD cQ)
  exact O8 v (e8 qy)
lemma A9 {H:Type u} [Group H] (N:Subgroup H) [N.Normal]
    [Finite (H⧸N)] (hQ:IsPGroup p (H⧸N)) {n:ℕ} (x:Fin n→H)
    (d6:ZA (ZF λv=> (x v:H⧸N))=⊤)
    (O8:∀ v,ZA ((λw=> (x w:H⧸N)) '' {w | w≠v})≠⊤)
    (j:Fin n) (A:ℕ) (hA:1≤A) (b:Fin n→ℕ) (z:H) (hz:z∈N)
    (nV:x j^p^A=(ZV λv=>x v^b v).prod*z) (v:Fin n):p∣b v:=by
  refine xO hQ (λv=> (x v:H⧸N)) d6 O8 b ?_ v
  show (ZV λv=> (x v:H⧸N)^b v).prod∈frattini (H⧸N)
  have h1:((x j^p^A:H):H⧸N)=(((ZV λv=>x v^b v).prod:H):H⧸N):=by rw[nV,QuotientGroup.mk_mul,(Yc z).mpr hz,Ud]
  have h2:(((ZV λv=>x v^b v).prod:H):H⧸N)=
      (ZV λv=> (x v:H⧸N)^b v).prod:=by
    rw[← Yh,Rr,UE]
    simp only[TW,Yh,VE]
  rw[← h2, ← h1,VE,eD hQ]
  obtain ⟨A',rfl⟩:∃ A',A=A'+1:=⟨A - 1,by omega⟩
  rw[show p^(A'+1)=p*p^A' from Vf p A',WP]
  exact pow_mem (gP p _) _
abbrev fD (G:Type u) [Group G] (i:ℕ):Type u:=
  ↥(lcs G i)⧸(lcs G (i+1)).subgroupOf (lcs G i)
structure k8 (p:ℕ) {G:Type u} [Group G] {c:ℕ} {r :Fin c→ℕ}
    (a:aR c r→ℕ) (g:aR c r→G) (B:kL p c r a):Prop where
  mem:∀ k,g k∈lcs G k.1
  gen :∀ i:Fin c,ZA (ZF λv:Fin (r i)=>
      (YC (⟨g ⟨i,v⟩,mem ⟨i,v⟩⟩:lcs G i):fD G i))=⊤
  irr :∀ (i:Fin c) (v:Fin (r i)),ZA ((λw:Fin (r i)=>
      (YC (⟨g ⟨i,w⟩,mem ⟨i,w⟩⟩:lcs G i):fD G i)) '' {w | w≠v})≠⊤
  pos:∀ k,1≤a k
  supp:∀ k h,¬ k.1<h.1→¬ (h.1=k.1∧h.2.val<k.2.val)→(B k h).val=0
  pow : ∀ (i:Fin c) (j:Fin (r i)),g ⟨i,j⟩^p^a ⟨i,j⟩=
      (ZV λv:Fin (r i)=>g ⟨i,v⟩^(B ⟨i,j⟩ ⟨i,v⟩).val).prod*
      (ZV λu:Fin c=>if i<u then
        (ZV λv:Fin (r u)=>g ⟨u,v⟩^(B ⟨i,j⟩ ⟨u,v⟩).val).prod else 1).prod
lemma mD {G:Type u} [Group G] {c:ℕ} {r :Fin c→ℕ} (g:aR c r→G)
    (cQ:∀ k,g k∈lcs G k.1) (b:aR c r→ℕ) (i:Fin c):
    (List.ofFn λu:Fin c=>if i<u then
      (ZV λv:Fin (r u)=>g ⟨u,v⟩^b ⟨u,v⟩).prod else 1).prod∈
        lcs G ((i:ℕ)+1):=by
  refine W8 _ λx hx =>?_
  rw[XG]at hx
  obtain ⟨u,rfl⟩:=hx
  dsimp only
  split_ifs with hu
  · refine W8 _ λy hy=>?_
    rw[XG]at hy
    obtain ⟨v,rfl⟩:=hy
    exact Xy _ (bC (Nat.succ_le_of_lt (hu:(i:ℕ)<u))
      (cQ ⟨u,v⟩)) _
  · exact Yn _
lemma k8.Ln {G:Type u} [Group G] [Finite G] (hG:IsPGroup p G)
    {c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} {B:kL p c r a}
    (hd:k8 p a g B) (i:Fin c) (j v:Fin (r i)):
    p∣(B ⟨i,j⟩ ⟨i,v⟩).val:=by
 have hQ:IsPGroup p (fD G i):=(hG.to_subgroup _).to_quotient _
 have f9:=mD g hd.mem (λh=> (B ⟨i,j⟩ h).val) i
 have Nj:(ZV λu:Fin c=>if i<u then
     (ZV λv:Fin (r u)=>g ⟨u,v⟩^(B ⟨i,j⟩ ⟨u,v⟩).val).prod else 1).prod∈
       lcs G i:=bC (Xb _) f9
 have hz:(⟨_,Nj⟩:lcs G i)∈(lcs G ((i:ℕ)+1)).subgroupOf (lcs G i):=
   ZU.mpr f9
 have nV:(⟨g ⟨i,j⟩,hd.mem ⟨i,j⟩⟩:lcs G i)^p^a ⟨i,j⟩=
     (ZV λw:Fin (r i)=>
       (⟨g ⟨i,w⟩,hd.mem ⟨i,w⟩⟩:lcs G i)^(B ⟨i,j⟩ ⟨i,w⟩).val).prod*⟨_,Nj⟩:=by
   apply (lcs G i).subtype_injective
   rw[YN,map_pow,Rr,UE]
   simp only[TW,map_pow,UU]
   exact hd.pow i j
 exact A9 ((lcs G ((i:ℕ)+1)).subgroupOf (lcs G i)) hQ
   (λw=> (⟨g ⟨i,w⟩,hd.mem ⟨i,w⟩⟩:lcs G i)) (hd.gen i) (hd.irr i) j (a ⟨i,j⟩)
   (hd.pos _) (λw=> (B ⟨i,j⟩ ⟨i,w⟩).val) _ hz nV v
lemma k8.ac8 {G:Type u} [Group G] [Finite G] (hG:IsPGroup p G)
    {c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} {B:kL p c r a}
    (hd:k8 p a g B):oH p a B:=by
 rintro ⟨i,j⟩ ⟨u,v⟩
 by_cases h1:i<u
 · exact XC h1
 by_cases h2:u=i∧v.val<j.val
 · obtain ⟨hu,hv⟩:=h2
   subst hu
   exact XS (XC ⟨rfl,hv,hd.Ln hG _ _ _⟩)
 · exact XS (XS (hd.supp ⟨i,j⟩ ⟨u,v⟩ h1 h2))
def lB (p c:ℕ) (r :Fin c→ℕ) (a:aR c r→ℕ):Set (kL p c r a):=
  {B | ∃ (G:Type) (_:Group G) (_:Finite G) (g:aR c r→G),
    IsPGroup p G∧k8 p a g B}
lemma z8 (c:ℕ) (r :Fin c→ℕ) (a:aR c r→ℕ):
    (lB p c r a).ncard≤p^qw a:=by
 have gG:lB p c r a⊆{B | oH p a B}:=by rintro B ⟨G,_,_,g,hG,hd⟩;exact hd.ac8 hG
 calc (lB p c r a).ncard≤{B | oH p a B}.ncard:=
       YY gG (Zb _)
   _=ZB {B:kL p c r a//oH p a B}:=(WB _).symm
   _≤p^qw a:=KG p a
lemma Bb (c:ℕ) (r :Fin c→ℕ) (a:aR c r→ℕ) (ha:∀ k,1≤a k):
    (lB p c r a).ncard≤p^kM a:=
  (z8 c r a).trans
    (Zq hp.out.pos (Cj a ha))
lemma zR {Q:Type u} [Group Q] {n:ℕ} (y:Fin n→Q)
    (og:∀ (m:ℕ) (z:Fin m→Q),ZA (ZF z)=⊤→n≤ m)
    (v:Fin n):ZA (y '' {w | w≠v})≠⊤:=by
  intro qy
  obtain ⟨m,rfl⟩:∃ m,n=m+1:=⟨n - 1,by have:=v.isLt; omega⟩
  have hr :ZF (y∘v.succAbove)=y '' {w | w≠v}:=by rw[Wi,Fin.range_succAbove];ext w;simp
  have h:= og m (y∘v.succAbove) (by rw[hr]; exact qy)
  omega
lemma kC {M:Type*} [Monoid M] (n:ℕ):∀ (f:Fin n→M) (i:Fin n),
    (∀ u,u< i→ f u=1)→
    (ZV f).prod= f i*(ZV λu=>if i<u then f u else 1).prod:=by
  induction n with
  | zero=>intro f i; exact i.elim0
  | succ n ih=>
    intro f i hf
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i',rfl⟩
    · simp[TB,Fin.succ_pos]
    · have hf0:f 0=1:=hf 0 (Fin.succ_pos i')
      have hrec:=ih (λu=>f u.succ) i'
        (λu hu=>hf u.succ (TI.mpr hu))
      rw[TB,RV,hf0,W6,hrec]
      conv_rhs=>rw[TB,RV]
      simp[TI,Oz]
section Bridge
variable {G:Type u} [Group G] {c:ℕ} {r :Fin c→ℕ}
def cZ (g:aR c r→G) (e:aR c r→ℕ) (u:Fin c):G:=
  (ZV λv:Fin (r u)=>g ⟨u,v⟩^e ⟨u,v⟩).prod
def jI (g:aR c r→G) (e:aR c r→ℕ):G:=
  (ZV λu:Fin c=>cZ g e u).prod
def A7 (g:aR c r→G) (i:Fin c) (j:ℕ):Subgroup G:=
  ZA {x | ∃ v:Fin (r i),v.val<j∧g ⟨i,v⟩=x}⊔lcs G ((i:ℕ)+1)
def Gq (i:Fin c) (j:ℕ) (e:aR c r→ℕ):Prop:=
  ∀ h:aR c r,(h.1< i∨(h.1=i∧j≤h.2.val))→e h=0
structure oW (p:ℕ) (a:aR c r→ℕ) (g:aR c r→G) where
  coord:G→(h:aR c r)→Fin (p^a h)
  uniq:∀ e:(h:aR c r)→Fin (p^a h),coord (jI g λh=> (e h).val)=e
  sub :∀ (i:Fin c) (j:ℕ) (x:G),x∈A7 g i j→
    ∃ e:(h:aR c r)→Fin (p^a h),
      Gq i j (λh=> (e h).val)∧jI g (λh=> (e h).val)=x
lemma oW.rS {p:ℕ} {a:aR c r→ℕ} {g:aR c r→G}
    (nf:oW p a g) (i:Fin c) (j:ℕ) (x:G) (hx:x∈A7 g i j):
    Gq i j (λh=> (nf.coord x h).val)∧
      jI g (λh=> (nf.coord x h).val)=x:=by
  obtain ⟨e,he,qu⟩:=nf.sub i j x hx
  have hc:nf.coord x =e:=by rw[← qu];exact nf.uniq e
  rw[hc]
  exact ⟨he,qu⟩
structure aZ (p:ℕ) (a:aR c r→ℕ) (g:aR c r→G) where
  mem:∀ k,g k∈lcs G k.1
  gen :∀ i:Fin c,ZA (ZF λv:Fin (r i)=>
      (YC (⟨g ⟨i,v⟩,mem ⟨i,v⟩⟩:lcs G i):fD G i))=⊤
  minimum:∀ (i:Fin c) (n:ℕ) (y:Fin n→ fD G i),
    ZA (ZF y)=⊤→ r i≤n
  pos:∀ k,1≤a k
  rel:∀ (i:Fin c) (j:Fin (r i)),g ⟨i,j⟩^p^a ⟨i,j⟩∈A7 g i j.val
  nf:oW p a g
def aZ.dG {p:ℕ} {a:aR c r→ℕ} {g:aR c r→G}
    (S:aZ p a g):kL p c r a:=
  λk=>S.nf.coord (g k^p^a k)
lemma aZ.Dx {p:ℕ} {a:aR c r→ℕ} {g:aR c r→G}
    (S:aZ p a g):k8 p a g S.dG where
  mem:=S.mem
  gen:=S.gen
  irr :=λi v=>zR _ (S.minimum i) v
  pos:=S.pos
  supp :=by
    rintro ⟨i,j⟩ ⟨u,v⟩ h1 h2;have hs:=(S.nf.rS i j.val _ (S.rel i j)).1;refine hs ⟨u,v⟩ ?_;have n5:u≤ i:=not_lt.mp h1;rcases lt_or_eq_of_le n5 with hu | hu
    · exact XC hu
    · subst hu
      exact XS ⟨rfl,not_lt.mp λhv=>h2 ⟨rfl,hv⟩⟩
  pow := by
    intro i j;obtain ⟨hs,qu⟩:=S.nf.rS i j.val _ (S.rel i j)
    show g ⟨i,j⟩^p^a ⟨i,j⟩=
      (ZV λv:Fin (r i)=>
        g ⟨i,v⟩^(S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) ⟨i,v⟩).val).prod*
      (List.ofFn λu:Fin c=>if i<u then
        (ZV λv:Fin (r u)=>
          g ⟨u,v⟩^(S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) ⟨u,v⟩).val).prod else 1).prod
    have hf:∀ u,u< i→
        cZ g (λh=> (S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) h).val) u=1:=by
      intro u hu
      unfold cZ
      refine WC λx hx =>?_
      rw[XG]at hx
      obtain ⟨v,rfl⟩:=hx
      have h0:(S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) ⟨u,v⟩).val=0:=
        hs ⟨u,v⟩ (XC hu)
      show g ⟨u,v⟩^(S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) ⟨u,v⟩).val=1
      rw[h0,XB]
    have oC:=kC _
      (λu=>cZ g (λh=> (S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) h).val) u) i hf
    conv_lhs=>rw[← qu]
    exact oC
end Bridge
lemma aZ.KX {G:Type} [Group G] [Finite G] (hG:IsPGroup p G)
    {c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G}
    (S:aZ p a g):S.dG∈lB p c r a:=
  ⟨G,inferInstance,inferInstance,g,hG,S.Dx⟩
end PowerWordGroup
end OMA.SimsLite
namespace OMA.SimsLite
section DataCount
lemma zS {α β:Type*} {S:Set α} (D:Finset β) (F:α→β)
    (hF:∀ s∈S,F s∈D) (eW:WT F S):S.ncard≤D.card:=by
 have h:=YL (t:=(D:Set β)) F
   (λs hs=>Yx.2 (hF s hs)) eW D.finite_toSet
 rwa[Xw]at h
lemma BJ {α β:Type*} {S:Set α} (D:Finset β) (P:α→β→Prop)
    (nW:∀ s∈S,∃ d∈D,P s d)
    (aa0:∀ s₁∈S,∀ s₂∈S,∀ d,P s₁ d→P s₂ d→s₁=s₂):S.ncard≤D.card:=by
 classical
 rcases D.eq_empty_or_nonempty with hD | ⟨d₀, -⟩
 · have hS:S= ∅ :=by ext s;simp only[UN,iff_false];intro hs;obtain ⟨d,hd, -⟩:=nW s hs;simp[hD]at hd
   simp[hS]
 · let F:α→β:=λs=>if h:∃ d∈D,P s d then h.choose else d₀
   have hF:∀ s∈S,F s∈D ∧P s (F s):=by intro s hs;have h:=nW s hs;simp only[F,dif_pos h];exact h.choose_spec
   refine zS D F (λs hs=> (hF s hs).1) ?_
   intro s₁ h₁ s₂ h₂ heq
   have h₂':P s₂ (F s₁):=by rw[heq];exact (hF s₂ h₂).2
   exact aa0 s₁ h₁ s₂ h₂ (F s₁) (hF s₁ h₁).2 h₂'
lemma Dq {ι α:Type*} {β:ι→Type*} {S:Set α} (I:Finset ι)
    (D:∀ i,Finset (β i)) (P:∀ i,α→β i→Prop)
    (nW:∀ s∈S,∃ i∈I,∃ d∈D i,P i s d)
    (aa0:∀ s₁∈S,∀ s₂∈S,∀ i d,P i s₁ d→P i s₂ d→s₁=s₂):
    S.ncard≤∑ i∈I,(D i).card:=by
 rw[← OF]
 refine BJ (I.sigma D) (λs x =>P x.1 s x.2) ?_ ?_
 · intro s hs
   obtain ⟨i,hi,d,hd,h⟩:=nW s hs
   exact ⟨⟨i,d⟩,SJ.2 ⟨hi,hd⟩,h⟩
 · rintro s₁ h₁ s₂ h₂ ⟨i,d⟩ hP₁ hP₂
   exact aa0 s₁ h₁ s₂ h₂ i d hP₁ hP₂
abbrev oM (k n:ℕ):Type:=
  {a:Fin k→Fin (n+1)//(∀ i,0< (a i).val)∧∑ i,(a i).val=n}
def oM.toComp {k n:ℕ} (a:oM k n):Composition n where
  blocks:=ZV (λi=> (a.1 i).val)
  blocks_pos:=by intro x hx;rw[List.mem_ofFn]at hx;obtain ⟨i,rfl⟩:=hx;exact a.2.1 i
  blocks_sum:=by rw[List.sum_ofFn];exact a.2.2
lemma oM.qA (k n:ℕ):Zv (@oM.toComp k n):=by
 intro a b h
 have h2:ZV (λi=> (a.1 i).val)=ZV (λi=> (b.1 i).val):=
   congrArg Ri h
 have h3:= OH h2;apply Zm;funext i;exact YU (congrFun h3 i)
lemma A5 (k n:ℕ):Zy (oM k n)≤2^(n - 1):=
  (SU _ (oM.qA k n)).trans_eq (composition_card n)
abbrev f5 (m c:ℕ):Type:=
  {r :Fin c→Fin (m+1)//(∀ i,0< (r i).val)∧∑ i,(r i).val≤ m}
def f5.toComp {m c:ℕ} (r :f5 m c):Composition (m+1) where
  blocks:=ZV (λi=> (r.1 i).val) ++[m+1 - ∑ i,(r.1 i).val]
  blocks_pos:=by
    intro x hx;rw[List.mem_append,List.mem_ofFn,List.mem_singleton]at hx;rcases hx with ⟨i,rfl⟩ | rfl
    · exact r.2.1 i
    · have:=r.2.2
      omega
  blocks_sum:=by rw[List.sum_append,List.sum_ofFn,List.sum_singleton];have:=r.2.2;omega
lemma f5.qA (m c:ℕ):Zv (@f5.toComp m c):=by
 intro a b h
 have h2:ZV (λi=> (a.1 i).val) ++[m+1 - ∑ i,(a.1 i).val]
     =ZV (λi=> (b.1 i).val) ++[m+1 - ∑ i,(b.1 i).val]:=
   congrArg Ri h
 have h3:ZV (λi=> (a.1 i).val)=ZV (λi=> (b.1 i).val):=
   List.append_inj_left' h2 (by simp)
 have h4:= OH h3;apply Zm;funext i;exact YU (congrFun h4 i)
lemma KE (m c:ℕ):Zy (f5 m c)≤2^m:=by have h:=SU _ (f5.qA m c);rw[composition_card,Xh]at h;exact h
def f5.tot {m c:ℕ} (r :f5 m c):ℕ:=∑ i,(r.1 i).val
def f5.r2 {m c:ℕ} (r :f5 m c):ℕ:=
  ∑ i∈Za.filter (λi:Fin c=>i.val=1),(r.1 i).val
def f5.r3 {m c:ℕ} (r :f5 m c):ℕ:=
  ∑ i∈Za.filter (λi:Fin c=>2≤ i.val),(r.1 i).val
lemma f5.Qz {m c:ℕ} (r :f5 m c):r.r2+r.r3≤ m:=by
 have wM:Disjoint (Za.filter (λi:Fin c=>i.val=1))
     (Za.filter (λi:Fin c=>2≤ i.val)):=by
   rw[Finset.disjoint_filter]
   intro i _ h1 h2
   omega
 unfold f5.r2 f5.r3;rw[← Finset.sum_union wM];exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans r.2.2
lemma rH {ι:Type*} [Fintype ι] (f:ι→ℕ) (A B:ℕ)
    (hA:Zy ι≤A) (hB:∀ i,f i≤B):∑ i,f i≤A*B:=by
 calc ∑ i,f i≤∑ _i:ι,B:=Z7 (λi _=>hB i)
   _=Zy ι*B:=by simp
   _≤A*B:=Zw hA YJ
abbrev LG (m s r₂ R₃:ℕ):Type:=(Fin r₂→Fin (s - 1))×(Fin R₃→Fin m×Fin m)
lemma Qo (m s r₂ R₃:ℕ):
    Zy (LG m s r₂ R₃)=(s - 1)^r₂*(m*m)^R₃:=by
 simp only[Tm,Fintype.card_fun,Z3]
lemma Kz (m s r₂ R₃:ℕ) (hs:s≤ m+1) (hr :r₂+R₃≤ m):
    Zy (LG m s r₂ R₃)≤ m^(2*m):=by
 rw[Qo]
 rcases Ym m with rfl | hm
 · have h1:r₂=0:=by omega
   have h2:R₃=0:=by omega
   subst h1
   subst h2
   simp
 · calc (s - 1)^r₂*(m*m)^R₃≤ m^r₂*(m*m)^R₃:=
         Zw (XT (by omega) _) YJ
     _=m^(r₂+2*R₃):=by ring
     _≤ m^(2*m):=Zq hm (by omega)
lemma IZ (R m:ℕ):Zy (oM R m)≤2^(m - 1):=
  A5 R m
abbrev a8 (m:ℕ):Type:=
  Σ c:Fin (m+1),Σ s:Fin (m+1),Σ r :f5 m c.val,
    oM (s.val - 1) r.r2×LG m s.val r.r2 r.r3×oM r.tot m
lemma Jg (m:ℕ):
    Zy (a8 m)≤
      (m+1)*((m+1)*(2^m*(2^(m - 1)*(m^(2*m)*2^(m - 1))))):=by
 rw[TK]
 refine rH _ _ _ (by simp) (λc=>?_)
 rw[TK]
 refine rH _ _ _ (by simp) (λs=>?_)
 rw[TK]
 refine rH _ _ _ (KE m c.val) (λr=>?_)
 have hr :=r.Qz
 rw[Tm,Tm]
 refine Zw ?_ (Zw ?_ ?_)
 · exact (A5 _ _).trans (Zq (by norm_num) (by omega))
 · exact Kz m s.val r.r2 r.r3 (by omega) hr
 · exact IZ r.tot m
lemma Db (m:ℕ) (hm:1≤ m):
    Zy (a8 m)≤(m+1)^(5*m+2):=by
 refine (Jg m).trans ?_
 have h1:2^(m - 1)≤2^m:=Zq (by norm_num) (Ra m 1)
 have h2:m^(2*m)≤(m+1)^(2*m):=XT (Xb m) _
 have h8:(8:ℕ)≤(m+1)^3:=by
  calc (8:ℕ)=2^3:=by norm_num
    _≤(m+1)^3:=XT (by omega) 3
 have h3:2^m*2^m*2^m≤(m+1)^(3*m):=by
  calc 2^m*2^m*2^m=(2*2*2)^m:=by rw[OY,OY]
    _=8^m:=by norm_num
    _≤((m+1)^3)^m:=XT h8 m
    _=(m+1)^(3*m):=by rw[← WP]
 calc (m +1)*((m+1)*(2^m*(2^(m - 1)*(m^(2*m)*2^(m - 1)))))
     ≤ (m +1)*((m+1)*(2^m*(2^m*((m+1)^(2*m)*2^m)))):=
       Zw YJ (Zw YJ
         (Zw YJ (Zw h1 (Zw h2 h1))))
   _=(m+1)^2*(2^m*2^m*2^m)*(m+1)^(2*m):=by ring
   _ ≤ (m+1)^2*(m+1)^(3*m)*(m+1)^(2*m):=
       Zw (Zw YJ h3) YJ
   _=(m+1)^(5*m+2):=by ring
end DataCount
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section ListProd
lemma t7 {D:Type u} [Group D]:∀ (n:ℕ) (f:Fin n→D),
    sprod n f=(ZV f).prod
  | 0,f=>by show (1:D)=(ZV f).prod;rw[RW,List.prod_nil]
  | n+1,f=>by
    show f 0*sprod n (λi=>f i.succ)=_
    rw[t7 n,TB,RV]
lemma K8 {D:Type u} {n n':ℕ} (h:n=n') (F:ℕ→D):
    ZV (λt:Fin n=>F t.val)=ZV (λt:Fin n'=>F t.val):=by
  subst h
  rfl
lemma Bw {D:Type u} [Monoid D] (r :ℕ→ℕ) (F:ℕ→D):∀ c:ℕ,
    (List.ofFn λt:Fin (aD r c)=>F t.val).prod=
      (ZV λi:Fin c=>
        (ZV λv:Fin (r i.val)=>F (aD r i.val+v.val)).prod).prod
  | 0 => by
    show (ZV λt:Fin 0=>F t.val).prod=
      (ZV λi:Fin 0=>
        (ZV λv:Fin (r i.val)=>F (aD r i.val+v.val)).prod).prod
    rw[RW,RW]
  | c + 1 =>by
    have hL:(ZV λt:Fin (aD r c+r c)=>F t.val)=
        (ZV λt:Fin (aD r c)=>F t.val) ++
          (ZV λv:Fin (r c)=>F (aD r c+v.val)):=by
      rw[List.ofFn_add]<;>rfl
    have hR:(ZV λi:Fin (c+1)=>
        (ZV λv:Fin (r i.val)=>F (aD r i.val+v.val)).prod)=
        (ZV λi:Fin c=>
          (ZV λv:Fin (r i.val)=>F (aD r i.val+v.val)).prod) ++
          [(ZV λv:Fin (r c)=>F (aD r c+v.val)).prod]:=by
      rw[List.ofFn_add]<;>rfl
    show (ZV λt:Fin (aD r c+r c)=>F t.val).prod=_
    rw[hL,hR,Oc,Oc,Bw r F c,List.prod_singleton]
def tO {D:Type u} [One D] {n:ℕ} (f:Fin n→D) (k:ℕ):D:=
  if h:k<n then f ⟨k,h⟩ else 1
lemma DE {D:Type u} [One D] {n:ℕ} (f:Fin n→D) (t:Fin n):
    tO f t.val= f t:=by
 unfold tO
 exact dif_pos t.isLt
end ListProd
section LayerQuot
variable {G:Type u} [Group G]
lemma Bk (i:ℕ) {N:ℕ} (x:Fin N→G) (hx:∀ v,x v∈lcs G i)
    (h:lcs G i≤ZA (ZF x)⊔lcs G (i+1)):
    ZA (ZF λv=>
      (YC (⟨x v,hx v⟩:lcs G i):fD G i))=⊤:=by
  set Y:=ZA (ZF λv=>
      (YC (⟨x v,hx v⟩:lcs G i):fD G i)) with hY
  have hK:lcs G i≤(Y.comap (ZG ((lcs G (i+1)).subgroupOf (lcs G i)))).map
      (lcs G i).subtype:=by
   refine h.trans (sup_le ?_ ?_)
   · rw[ZE]
     rintro _ ⟨v,rfl⟩
     exact ⟨⟨x v,hx v⟩,ZD ⟨v,rfl⟩,rfl⟩
   · intro z hz
     have F5:z∈lcs G i:=bC (Xb i) hz
     refine ⟨⟨z,F5⟩,?_,rfl⟩
     show ZG ((lcs G (i+1)).subgroupOf (lcs G i)) ⟨z,F5⟩∈Y
     have h1:ZG ((lcs G (i+1)).subgroupOf (lcs G i)) ⟨z,F5⟩=1:=
       (Yc _).mpr (ZU.mpr hz)
     rw[h1]
     exact Y.one_mem
  rw[Yo]
  rintro q -
  obtain ⟨z,rfl⟩:=Z1 q
  obtain ⟨z',F5,hzz⟩:=hK z.2
  have hz2:z'=z:=Zm hzz
  rw[hz2]at F5
  exact F5
lemma vq (i:ℕ) {N:ℕ} (x:Fin N→lcs G i)
    (h:ZA (ZF λv=> (YC (x v):fD G i))=⊤):
    lcs G i≤ZA (ZF λv=> (x v:G))⊔lcs G (i+1):=by
  intro z hz
  set M:=ZA (ZF λv=> (x v:G))⊔lcs G (i+1) with hM
  have cT:ZA (ZF λv=> (YC (x v):fD G i))≤
      (M.subgroupOf (lcs G i)).map
        (ZG ((lcs G (i+1)).subgroupOf (lcs G i))):=by
    rw[ZE]
    rintro _ ⟨v,rfl⟩
    exact ⟨x v,ZU.mpr
      (ZL (ZD ⟨v,rfl⟩)),rfl⟩
  rw[h]at cT
  obtain ⟨z',F5,hzz⟩:=
    cT (ZQ (YC (⟨z,hz⟩:lcs G i):fD G i))
  have aeB:(YC z':fD G i)=YC ⟨z,hz⟩:=hzz
  have h2:z'⁻¹*⟨z,hz⟩∈(lcs G (i+1)).subgroupOf (lcs G i):=W5.mp aeB
  have jO:((z'⁻¹*⟨z,hz⟩:lcs G i):G)∈lcs G (i+1):=ZU.mp h2
  have afj:(z':G)∈M:=ZU.mp F5
  have h3:z=(z':G)*((z'⁻¹*⟨z,hz⟩:lcs G i):G):=by simp
  rw[h3]
  exact M.mul_mem afj (ZO jO)
lemma M9 [Finite G] {p:ℕ} (hp:p.Prime) (i R:ℕ)
    (c_:p^R*ZB (dH p G i)=ZB (lcs G i))
    (N:ℕ) (y:Fin N→ fD G i) (hy:ZA (ZF y)=⊤):R≤N:=by
 choose x hx using λv=>Z1 (y v)
 have JJ:ZA (ZF λv=> (YC (x v):fD G i))=⊤:=by
   have e:(λv=> (YC (x v):fD G i))=y:= funext hx
   rw[e];exact hy
 have h1:=vq i x JJ
 have hxN:∀ j,tO (λv=> (x v:G)) j∈lcs G i:=by
   intro j;unfold tO;split_ifs
   · exact (x _).2
   · exact one_mem _
 have w8:ZF (λv=> (x v:G))⊆tO (λv=> (x v:G)) '' ZJ N:=by rintro _ ⟨v,rfl⟩;exact ⟨v.val,v.isLt,DE _ v⟩
 have h2:lcs G i≤ZA (tO (λv=> (x v:G)) '' ZJ N)⊔dH p G i:=
   h1.trans (sup_le_sup (ZW w8) (dK p i))
 have hN:∀ j,(ZA (tO (λv=> (x v:G)) '' ZJ j)⊔
     dH p G i).Normal:=λj=>
   jX p i _ (by rintro _ ⟨k, -,rfl⟩; exact hxN k)
 have h3:=lP hp.pos (dH p G i) (tO (λv=> (x v:G))) hN
   (λj=>rP p i _ (hxN j)) N
 have h4:ZB (lcs G i)≤p^N*ZB (dH p G i):=
   (YK h2).trans h3
 have h5:0<ZB (dH p G i):=XM
 rw[← c_]at h4
 have h6:p^R≤p^N:=Rj h4 h5
 by_contra hRN
 have e3:p^(N+1)≤p^R:=Zq hp.pos (by omega)
 have e1:p^(N+1)=p^N*p:=X8 p N
 have e2:p^N*2≤p^N*p:=Vm _ hp.two_le
 have e4:0<p^N:=Y8 hp.pos N
 rw[e1]at e3
 linarith
end LayerQuot
section Reindex
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G}
  {r :ℕ→ℕ}
abbrev nF (r :ℕ→ℕ) (c:ℕ):Fin c→ℕ:=λi=>r i.val
lemma QF {n:ℕ} (r :ℕ→ℕ) {c:ℕ} (hn:n=aD r c) (i:Fin c)
    (v:Fin (r i.val)):aD r i.val+v.val<n:=by
 have h1:=h_ r (show i.val+1≤ c from i.isLt)
 rw[dO]at h1
 have h2:=v.isLt
 omega
def CJ {n:ℕ} (r :ℕ→ℕ) {c:ℕ} (hn:n=aD r c) (k:aR c (nF r c)):Fin n:=
  ⟨aD r k.1.val+k.2.val,QF r hn k.1 k.2⟩
lemma aE.IG (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (k:aR c (nF r c)):d.lv (CJ r hn k)=k.1.val:=
  (hS.f4 (CJ r hn k) k.1.val).mpr
    ⟨VY _ _,Vk k.2.isLt _⟩
lemma aE.JK (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (t:Fin d.n):
    d.lv t<c:=by
 by_contra h
 have h1:=h_ r (not_lt.mp h)
 have h2:=((hS.f4 t (d.lv t)).mp rfl).1
 have h3:=t.isLt
 omega
lemma aE.abK (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c):
    Zv (CJ r hn):=by
 rintro ⟨i,v⟩ ⟨i',v'⟩ h
 have e1:d.lv (CJ r hn ⟨i,v⟩)=i.val:=hS.IG hn ⟨i,v⟩
 have e2:d.lv (CJ r hn ⟨i',v'⟩)=i'.val:=hS.IG hn ⟨i',v'⟩
 rw[h]at e1
 have h1:i=i':=YU (e1.symm.trans e2)
 subst h1
 have h3:aD r i.val+v.val=aD r i.val+v'.val:= congrArg SP h
 have h2:v=v':=YU (by omega)
 subst h2
 rfl
lemma aE.aaB (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c):
    Zt (CJ r hn):=by
 intro t
 obtain ⟨h1,h2⟩:=(hS.f4 t (d.lv t)).mp rfl
 refine ⟨⟨⟨d.lv t,hS.JK hn t⟩,⟨t.val - aD r (d.lv t),
   show t.val - aD r (d.lv t)< r (d.lv t) by omega⟩⟩,?_⟩
 apply YU
 show aD r (d.lv t)+(t.val - aD r (d.lv t))=t.val
 omega
noncomputable def aE.aV (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c):
    aR c (nF r c)≃Fin d.n:=
  T9 (CJ r hn) ⟨hS.abK hn,hS.aaB hn⟩
lemma aE.kA (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (k:aR c (nF r c)):d.lv (hS.aV hn k)=k.1.val:=
  hS.IG hn k
lemma aE.pI (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (k:aR c (nF r c)):(hS.aV hn k).val=aD r k.1.val+k.2.val:=rfl
lemma aE.Lx (hS:aE p u d X r) (t:Fin d.n):X t∈lcs G (d.lv t):=
  oZ d hS.valid.torD X hS.fq.G9 t
lemma aE.adR (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (k:aR c (nF r c)):X (hS.aV hn k)∈lcs G k.1:=by
 have h:=hS.Lx (hS.aV hn k)
 rwa[hS.kA hn k]at h
lemma aE.yT (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (e:aR c (nF r c)→ℕ):
    jI (λk=>X (hS.aV hn k)) e=gQ X (λt=>e ((hS.aV hn).symm t)):=by
  have h1:gQ X (λt=>e ((hS.aV hn).symm t))=
      (ZV λt:Fin d.n=>
        tO (λt=>X t^e ((hS.aV hn).symm t)) t.val).prod:=by
    unfold gQ
    rw[t7]
    simp only[DE]
  have key:∀ (i:Fin c) (v:Fin (r i.val)),
      tO (λt=>X t^e ((hS.aV hn).symm t)) (aD r i.val+v.val)=
        X (hS.aV hn ⟨i,v⟩)^e ⟨i,v⟩:=by
    intro i v
    have h:=DE (λt=>X t^e ((hS.aV hn).symm t)) (hS.aV hn ⟨i,v⟩)
    refine h.trans ?_
    show X (hS.aV hn ⟨i,v⟩)^e ((hS.aV hn).symm (hS.aV hn ⟨i,v⟩))=_
    rw[UQ]
  rw[h1,K8 hn,Bw r _ c]
  unfold jI cZ
  simp only[key]
lemma aE.Kb (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (i:Fin c) (j:ℕ):
    ZA (X '' jF d i.val (aD r i.val+j))≤
      A7 (λk=>X (hS.aV hn k)) i j:=by
  rw[ZE]
  rintro _ ⟨t,ht,rfl⟩
  rcases (d7 d).mp ht with h | ⟨h1,h2⟩
  · exact ZO
      (bC (show i.val+1≤d.lv t by omega) (hS.Lx t))
  · apply ZL
    apply ZD
    obtain ⟨⟨i',v'⟩,rfl⟩:=(hS.aV hn).surjective t
    have hk:d.lv (hS.aV hn ⟨i',v'⟩)=i'.val:=hS.kA hn _
    have hii:i'=i:=YU (by omega)
    subst hii
    have h3:aD r i'.val+v'.val<aD r i'.val+j:=h2
    exact ⟨v',by omega,rfl⟩
lemma aE.abz (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (i:Fin c) (j:ℕ):
    A7 (λk=>X (hS.aV hn k)) i j≤
      ZA (X '' jF d i.val (aD r i.val+j)):=by
  refine sup_le ?_ ?_
  · rw[ZE]
    rintro _ ⟨v,hv,rfl⟩
    apply ZD
    refine ⟨hS.aV hn ⟨i,v⟩,?_,rfl⟩
    refine (d7 d).mpr (XS ⟨(hS.kA hn ⟨i,v⟩).symm,?_⟩)
    show aD r i.val+v.val<aD r i.val+j
    omega
  · refine (hS.Lc (i.val+1) (by omega)).trans (ZW ?_)
    rintro _ ⟨t,ht,rfl⟩
    have jc:i.val+1≤d.lv t:=ht
    exact ⟨t,(d7 d).mpr (XC (by omega)),rfl⟩
noncomputable def aE.toNF (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c):
    oW p (λk=>d.a (hS.aV hn k)) (λk=>X (hS.aV hn k)) where
  coord x h:=⟨XR (hS.lO x) (hS.aV hn h),
    (Yp (hS.lO x)).1 _⟩
  uniq e:=by
    funext h;apply YU
    obtain ⟨hb,hx⟩:=Yp
      (hS.lO (jI (λk=>X (hS.aV hn k)) λh=> (e h).val))
    have KI:∀ t,(e ((hS.aV hn).symm t)).val<p^d.a t:=by intro t;have h0:=(e ((hS.aV hn).symm t)).isLt;simpa only[R8] using h0
    have h2:=hS.u8 _ (λt=> (e ((hS.aV hn).symm t)).val) hb KI
      (hx.symm.trans (hS.yT hn _))
    show XR (hS.lO (jI (λk=>X (hS.aV hn k))
      λh=> (e h).val)) (hS.aV hn h)=(e h).val
    rw[h2];show (e ((hS.aV hn).symm (hS.aV hn h))).val=(e h).val;rw[UQ]
  sub := by
    intro i j x hx
    obtain ⟨e0,Ni,hbd,kV⟩:=
      hS.abp i.val (aD r i.val+j) x (hS.abz hn i j hx)
    refine ⟨λh=> ⟨e0 (hS.aV hn h),hbd (hS.aV hn h)⟩,?_,?_⟩
    · rintro ⟨i',v'⟩ hh
      show e0 (hS.aV hn ⟨i',v'⟩)=0
      by_contra dY
      have hm:=(d7 d).mp (Ni _ dY)
      have hk:d.lv (hS.aV hn ⟨i',v'⟩)=i'.val:=hS.kA hn _
      have hv:(hS.aV hn ⟨i',v'⟩).val=aD r i'.val+v'.val:=rfl
      rcases hh with h1 | ⟨h1,h2⟩
      · have n5:i'.val< i.val:=h1
        omega
      · have n5:i'=i:=h1
        subst n5
        have jO:j≤v'.val:=h2
        omega
    · rw[hS.yT hn,kV]
      refine congrArg (gQ X) (funext λt=>?_)
      show e0 (hS.aV hn ((hS.aV hn).symm t))=e0 t
      rw[R8]
noncomputable def aE.toaZ [Finite G] (hp:p.Prime) (hS:aE p u d X r)
    {c:ℕ} (hn:d.n=aD r c):
    aZ p (λk=>d.a (hS.aV hn k)) (λk=>X (hS.aV hn k)) where
  mem:=hS.adR hn
  gen :=by
    intro i
    refine Bk i.val (λv=>X (hS.aV hn ⟨i,v⟩))
      (λv=>hS.adR hn ⟨i,v⟩) ?_
    refine (hS.y5 i.val).trans (sup_le_sup_right (ZW ?_) _);rintro _ ⟨t,ht,rfl⟩;obtain ⟨⟨i',v'⟩,rfl⟩:=(hS.aV hn).surjective t;have hk:d.lv (hS.aV hn ⟨i',v'⟩)=i'.val:=hS.kA hn _;have jc:d.lv (hS.aV hn ⟨i',v'⟩)=i.val:=ht;have hii:i'=i:=YU (by omega)
    subst hii;exact ⟨v',rfl⟩
  minimum:=λi N y hy=>M9 hp i.val (r i.val) (hS.lM i.val) N y hy
  pos:=λk=>hS.a_pos _
  rel:=by
    intro i j;show X (hS.aV hn ⟨i,j⟩)^p^d.a (hS.aV hn ⟨i,j⟩)∈_;rw[hS.fq.pow (hS.aV hn ⟨i,j⟩)];refine hS.Kb hn i j.val (wO X _ _ λt ht=>?_)
    have hpr :=hS.valid.Jj _ t ht;have hk:d.lv (hS.aV hn ⟨i,j⟩)=i.val:=hS.kA hn _;have hv:(hS.aV hn ⟨i,j⟩).val=aD r i.val+j.val:=rfl;unfold aO.prec at hpr;refine (d7 d).mpr ?_;omega
  nf:=hS.toNF hn
end Reindex
section NatLemmas
lemma aaf (r :ℕ→ℕ):∀ c,(∀ w<c,1≤ r w)→ c≤aD r c
  | 0,_=>Z4 _
  | c+1,h=>by
    have h1:=aaf r c (λw hw=>h w (by omega))
    have h2:=h c (by omega)
    rw[dO];omega
lemma lG {r r':ℕ→ℕ} {c:ℕ} (h:∀ w<c,r w=r' w):
    ∀ w≤ c,aD r w=aD r' w
  | 0,_=>rfl
  | w+1,hw=>by rw[dO,dO,lG h w (by omega),h w (by omega)]
lemma n9 (r :ℕ→ℕ):∀ c,∑ i:Fin c,r i.val=aD r c
  | 0=>by rw[Od];rfl
  | c+1=>by rw[Py];simp only[Ou,Fin.val_last];rw[n9 r c,dO]
lemma yQ (r :ℕ→ℕ) (k:ℕ):∀ c,k≤ c→
    ∑ i:Fin c,(if k≤ i.val then r i.val else 0)=aD r c - aD r k
  | 0,hk=>by
    rw[Od];have C4:k=0:=by omega
    subst C4;rfl
  | c + 1,hk=>by
    rcases XZ k (c+1) with f8 | F8
    · rw[Py]
      simp only[Ou,Fin.val_last]
      rw[yQ r k c (by omega),if_pos (show k≤ c by omega),dO]
      have:=h_ r (show k≤ c by omega)
      omega
    · have kW:k= c+1:=by omega
      subst kW
      have hz:∀ i:Fin (c+1),(if c+1≤ i.val then r i.val else 0)=0:=
        λi=>if_neg (by have:=i.isLt; omega)
      rw[Finset.sum_eq_zero (λi _=>hz i),Nat.sub_self]
lemma j3 (f:ℕ→ℕ) (R:ℕ) (hf:∀ i j,i≤j→j<R→ f i≤f j)
    (k j:ℕ) (hj:j<R):
    f j<k↔j< ((ZR R).filter (λi=>f i<k)).card:=by
  constructor
  · intro h
    have gG:ZR (j+1)⊆(ZR R).filter (λi=>f i<k):=by intro i hi;rw[Zz]at hi;rw[ZI,Zz];exact ⟨by omega,Vq (hf i j (by omega) hj) h⟩
    have h1:=Ws gG
    rw[Xo]at h1
    omega
  · intro h
    by_contra hk
    have kW:k≤f j:=not_lt.mp hk
    have gG:(ZR R).filter (λi=>f i<k)⊆ZR j:=by
      intro i hi;rw[ZI,Zz]at hi;rw[Zz];by_contra hij;have h2:=hf j i (by omega) hi.1
      omega
    have h1:=Ws gG
    rw[Xo]at h1
    omega
lemma qO (f:ℕ→ℕ) (R k:ℕ):
    ((ZR R).filter (λi=>f i<k)).card=
      ∑ b∈ZR k,((ZR R).filter (λi=>f i=b)).card:=by
  have oY:∀ i∈(ZR R).filter (λi=>f i<k),f i∈ZR k:=by intro i hi;rw[ZI]at hi;exact Zz.mpr hi.2
  rw[W9 oY]
  refine Z5 rfl λb hb=>?_
  rw[Finset.filter_filter]
  congr 1
  apply Pd
  intro i _
  rw[Zz]at hb
  constructor
  · rintro ⟨-,h⟩
    exact h
  · intro h
    exact ⟨by omega,h⟩
lemma wY (f g:ℕ→ℕ) (R:ℕ) (hf:∀ i j,i≤j→j<R→ f i≤f j)
    (hg:∀ i j,i≤j→j<R→ g i≤g j)
    (oD:∀ k,((ZR R).filter (λi=>f i=k)).card=
      ((ZR R).filter (λi=>g i=k)).card)
    (j:ℕ) (hj:j<R):f j=g j:=by
  have hA:∀ k,((ZR R).filter (λi=>f i<k)).card=
      ((ZR R).filter (λi=>g i<k)).card:=by
    intro k
    rw[qO,qO]
    exact Z5 rfl λb _=>oD b
  have h1:=(j3 f R hf (f j+1) j hj).mp (Xf _)
  rw[hA]at h1
  have n5:=(j3 g R hg (f j+1) j hj).mpr h1
  have h2:=(j3 g R hg (g j+1) j hj).mp (Xf _)
  rw[← hA]at h2
  have jO:=(j3 f R hf (g j+1) j hj).mpr h2
  omega
end NatLemmas
section DataBridge
instance Nq (d:aO) (t k:Fin d.n):Decidable (d.sK t k):=by unfold aO.sK;infer_instance
def aO.normalize (d:aO):aO where
  n:=d.n
  s:=d.s
  lv:=d.lv
  df:=λt=>if 1≤d.lv t then d.df t else (t,t)
  a:=d.a
  b:=d.b
  c:=λt k v=>if d.sK t k then d.c t k v else 0
lemma aO.Io {d:aO} (hd:d.Valid) (t k v:Fin d.n)
    (h:(if d.sK t k then d.c t k v else 0)≠0):d.lv t<d.lv v:=by
  split_ifs at h with hr
  · exact hd.Aa t k v h
  · exact absurd rfl h
lemma aO.J7 {d:aO} (hd:d.Valid):d.normalize.Valid where
  mono:=hd.mono
  zO:=hd.zO
  core:=hd.core
  yW:=λt ht=>by have e:d.normalize.df t=d.df t:=if_pos ht;rw[e];exact hd.yW t ht
  k6:=λt ht=>by have e:d.normalize.df t=d.df t:=if_pos ht;rw[e];exact hd.k6 t ht
  pW :=λt ht=>by
    have jc:d.lv t=1:=ht;have e:d.normalize.df t=d.df t:=if_pos (show 1≤d.lv t by omega)
    rw[e];exact hd.pW t ht
  Jj:=hd.Jj
  Aa:=λt k v h=>aO.Io hd t k v h
lemma aO.uL {G:Type u} [Group G] {p:ℕ} {d:aO}
    {X:Fin d.n→G} (h:iE p d X):iE p d.normalize X where
  card:=h.card
  gen:=h.gen
  G9:=λt ht=>by have e:d.normalize.df t=d.df t:=if_pos ht;rw[e];exact h.G9 t ht
  pow:=h.pow
  E0 :=λt k ht hk Qg=>by
    have hrec:d.sK t k:=XC ⟨ht,hk,Qg⟩;have e2:d.normalize.c t k=d.c t k:= funext λv=>if_pos hrec
    rw[e2];exact h.E0 t k ht hk Qg
  Kp :=λt k ht hk=>by
    have jc:d.lv t=1:=ht;have e:d.normalize.df t=d.df t:=if_pos (show 1≤d.lv t by omega)
    rw[e]at hk;have hrec:d.sK t k:=XS (XC ⟨ht,hk⟩);have e2:d.normalize.c t k=d.c t k:= funext λv=>if_pos hrec
    rw[e2];exact h.Kp t k ht hk
  JP :=λt k ht hk=>by
    have hrec:d.sK t k:=XS (XS ⟨ht,hk⟩);have e2:d.normalize.c t k=d.c t k:= funext λv=>if_pos hrec
    rw[e2];exact h.JP t k ht hk
lemma aO.normalize_eq {d1 d2:aO} (hn:d1.n=d2.n) (hs:d1.s=d2.s)
    (j8:∀ i (h1:i<d1.n) (h2:i<d2.n),d1.lv ⟨i,h1⟩=d2.lv ⟨i,h2⟩)
    (l5 :∀ i (h1:i<d1.n) (h2:i<d2.n),1≤d1.lv ⟨i,h1⟩→
      (d1.df ⟨i,h1⟩).1.val=(d2.df ⟨i,h2⟩).1.val∧
        (d1.df ⟨i,h1⟩).2.val=(d2.df ⟨i,h2⟩).2.val)
    (ha:∀ i (h1:i<d1.n) (h2:i<d2.n),d1.a ⟨i,h1⟩=d2.a ⟨i,h2⟩)
    (hb:∀ i j (h1:i<d1.n) (n5:j<d1.n) (h2:i<d2.n) (jO:j<d2.n),
      d1.b ⟨i,h1⟩ ⟨j,n5⟩=d2.b ⟨i,h2⟩ ⟨j,jO⟩)
    (hc :∀ i j k (h1:i<d1.n) (n5:j<d1.n) (acg:k<d1.n) (h2:i<d2.n)
      (jO:j<d2.n) (acl:k<d2.n),
      (if d1.sK ⟨i,h1⟩ ⟨j,n5⟩ then d1.c ⟨i,h1⟩ ⟨j,n5⟩ ⟨k,acg⟩ else 0)=
        (if d2.sK ⟨i,h2⟩ ⟨j,jO⟩ then d2.c ⟨i,h2⟩ ⟨j,jO⟩ ⟨k,acl⟩ else 0)):
    d1.normalize=d2.normalize:=by
  obtain ⟨n1,s1,lv1,df1,a1,b1,c1⟩:=d1
  obtain ⟨n2,s2,lv2,df2,a2,b2,c2⟩:=d2
  have hn':n1=n2:=hn
  subst hn'
  have hs':s1=s2:=hs
  subst hs'
  have elv:lv1=lv2:= funext λt=>j8 t.val t.isLt t.isLt
  subst elv
  have ea:a1=a2:= funext λt=>ha t.val t.isLt t.isLt
  subst ea
  have eb:b1=b2:= funext λt=>funext λk=>hb t.val k.val t.isLt k.isLt t.isLt k.isLt
  subst eb
  have edf:(λt=>if 1≤lv1 t then df1 t else (t,t))=
      (λt=>if 1≤lv1 t then df2 t else (t,t)):=by
    funext t
    by_cases h:1≤lv1 t
    · rw[if_pos h,if_pos h]
      have h':=l5 t.val t.isLt t.isLt h
      exact Vv (YU h'.1) (YU h'.2)
    · rw[if_neg h,if_neg h]
  have ec:(λt k v=>if aO.sK ⟨n1,s1,lv1,df1,a1,b1,c1⟩ t k then c1 t k v
      else 0)=(λt k v=>if aO.sK ⟨n1,s1,lv1,df2,a1,b1,c2⟩ t k then c2 t k v
      else 0):=by
    funext t k v
    exact hc t.val k.val v.val t.isLt k.isLt v.isLt t.isLt k.isLt v.isLt
  show aO.mk n1 s1 lv1 (λt=>if 1≤lv1 t then df1 t else (t,t)) a1 b1
      (λt k v=>if aO.sK ⟨n1,s1,lv1,df1,a1,b1,c1⟩ t k then c1 t k v else 0)=
    aO.mk n1 s1 lv1 (λt=>if 1≤lv1 t then df2 t else (t,t)) a1 b1
      (λt k v=>if aO.sK ⟨n1,s1,lv1,df2,a1,b1,c2⟩ t k then c2 t k v else 0)
  rw[edf,ec]
lemma Q8 {G H:Type u} [Group G] [Group H] [Finite G] [Finite H] {p:ℕ}
    (hp:p.Prime) (D1 D2:aO) (e:D1=D2) (hv:D1.Valid) (Y1:Fin D1.n→G)
    (Y2:Fin D2.n→H) (k1:iE p D1 Y1) (k2:iE p D2 Y2):
    Nonempty (G≃*H):=by
 subst e
 exact Mx hp D1 hv Y1 Y2 k1 k2
def cP (d:aO) (r :ℕ→ℕ) (j:ℕ):ℕ:=
  if h:aD r 1+j<d.n then (d.df ⟨aD r 1+j,h⟩).2.val else 0
def vI (d:aO) (r :ℕ→ℕ) (j:ℕ):ℕ:=
  if h:aD r 1+j<d.n then (d.df ⟨aD r 1+j,h⟩).1.val else 0
def tD (d:aO) (r :ℕ→ℕ) (j:ℕ):ℕ×ℕ:=
  if h:aD r 2+j<d.n then ((d.df ⟨aD r 2+j,h⟩).1.val,(d.df ⟨aD r 2+j,h⟩).2.val)
  else (0,0)
def l7 (d:aO) (j:ℕ):ℕ:=if h:j<d.n then d.a ⟨j,h⟩ else 0
def vh (d:aO) (i j:ℕ):ℕ:=
  if h:i<d.n∧j<d.n then d.b ⟨i,h.1⟩ ⟨j,h.2⟩ else 0
def jt (d:aO) (i j k:ℕ):ℕ:=
  if h:i<d.n∧j<d.n∧k<d.n then
    (if d.sK ⟨i,h.1⟩ ⟨j,h.2.1⟩ then d.c ⟨i,h.1⟩ ⟨j,h.2.1⟩ ⟨k,h.2.2⟩ else 0)
  else 0
def o5 (d:aO) (r :ℕ→ℕ) (k:ℕ):ℕ:=
  ((ZR (r 1)).filter (λj=>cP d r j=k+1)).card
lemma k5 (d:aO) (r :ℕ→ℕ) (t:Fin d.n) (j:ℕ) (hj:aD r 1+j=t.val):
    cP d r j=(d.df t).2.val:=by
 have h:aD r 1+j<d.n:=by have:=t.isLt; omega
 unfold cP
 rw[dif_pos h]
 have e:(⟨aD r 1+j,h⟩:Fin d.n)=t:=YU hj
 rw[e]
lemma tJ (d:aO) (r :ℕ→ℕ) (t:Fin d.n) (j:ℕ) (hj:aD r 1+j=t.val):
    vI d r j=(d.df t).1.val:=by
 have h:aD r 1+j<d.n:=by have:=t.isLt; omega
 unfold vI
 rw[dif_pos h]
 have e:(⟨aD r 1+j,h⟩:Fin d.n)=t:=YU hj
 rw[e]
lemma aae (d:aO) (r :ℕ→ℕ) (t:Fin d.n) (j:ℕ) (hj:aD r 2+j=t.val):
    tD d r j=((d.df t).1.val,(d.df t).2.val):=by
 have h:aD r 2+j<d.n:=by have:=t.isLt; omega
 unfold tD
 rw[dif_pos h]
 have e:(⟨aD r 2+j,h⟩:Fin d.n)=t:=YU hj
 rw[e]
lemma zY {d:aO} {m:ℕ} (hsum:∑ t,d.a t=m) (t:Fin d.n):d.a t≤ m:=by rw[← hsum];exact Finset.single_le_sum (f:=d.a) (λt _=>Z4 _) (Zd t)
lemma adc {d:aO} {m:ℕ} (hsum:∑ t,d.a t=m) (j:ℕ):l7 d j≤ m:=by
 unfold l7;split_ifs with h
 · exact zY hsum _
 · exact Z4 _
lemma adg {d:aO} {p m:ℕ} (hp:0<p) (hb:d.Bounded p) (hsum:∑ t,d.a t=m)
    (i j:ℕ):vh d i j<p^m:=by
 unfold vh
 split_ifs with h
 · exact lt_of_lt_of_le (hb.1 _ _) (Zq hp (zY hsum _))
 · exact Y8 hp m
lemma ac_ {d:aO} {p m:ℕ} (hp:0<p) (hb:d.Bounded p) (hsum:∑ t,d.a t=m)
    (i j k:ℕ):jt d i j k<p^m:=by
 unfold jt
 split_ifs
 · exact lt_of_lt_of_le (hb.2 _ _ _) (Zq hp (zY hsum _))
 · exact Y8 hp m
 · exact Y8 hp m
lemma aal (d:aO) (r :ℕ→ℕ) {m:ℕ} (b8:d.n≤ m) (hm:0< m) (j:ℕ):
    (tD d r j).1< m∧(tD d r j).2< m:=by
 unfold tD
 split_ifs with h
 · exact ⟨lt_of_lt_of_le (d.df ⟨aD r 2+j,h⟩).1.isLt b8,
     lt_of_lt_of_le (d.df ⟨aD r 2+j,h⟩).2.isLt b8⟩
 · exact ⟨hm,hm⟩
abbrev b7 (p m:ℕ):Type:=
  Σ D:a8 m,(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))×
    (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))
def rdC {p m:ℕ} (D:b7 p m):ℕ:=D.1.1.val
def rdS {p m:ℕ} (D:b7 p m):ℕ:=D.1.2.1.val
def rdR {p m:ℕ} (D:b7 p m) (i:ℕ):ℕ:=
  if h:i<D.1.1.val then (D.1.2.2.1.1 ⟨i,h⟩).val else 0
def aaM {p m:ℕ} (D:b7 p m) (k:ℕ):ℕ:=
  if h:k<D.1.2.1.val - 1 then (D.1.2.2.2.1.1 ⟨k,h⟩).val else 0
def rdF {p m:ℕ} (D:b7 p m) (j:ℕ):ℕ:=
  if h:j<D.1.2.2.1.r2 then (D.1.2.2.2.2.1.1 ⟨j,h⟩).val else 0
def rdP {p m:ℕ} (D:b7 p m) (j:ℕ):ℕ×ℕ:=
  if h:j<D.1.2.2.1.r3 then
    ((D.1.2.2.2.2.1.2 ⟨j,h⟩).1.val,(D.1.2.2.2.2.1.2 ⟨j,h⟩).2.val)
  else (0,0)
def rdA {p m:ℕ} (D:b7 p m) (j:ℕ):ℕ:=
  if h:j<D.1.2.2.1.tot then (D.1.2.2.2.2.2.1 ⟨j,h⟩).val else 0
def rdB {p m:ℕ} (D:b7 p m) (i j:ℕ):ℕ:=
  if h:i<D.1.2.2.1.tot∧j<D.1.2.2.1.tot then (D.2.1 ⟨i,h.1⟩ ⟨j,h.2⟩).val else 0
def aaF {p m:ℕ} (D:b7 p m) (i j k:ℕ):ℕ:=
  if h:i<D.1.2.2.1.tot∧j<D.1.2.2.1.tot∧k<D.1.2.2.1.tot then
    (D.2.2 ⟨i,h.1⟩ ⟨j,h.2.1⟩ ⟨k,h.2.2⟩).val
  else 0
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G}
  {r :ℕ→ℕ}
lemma aE.abg (hS:aE p u d X r):∃ c,aD r c=d.n:=by obtain ⟨c,hc⟩:=hS.ado;exact ⟨c,hc.symm⟩
noncomputable def aE.nL (hS:aE p u d X r):ℕ:=Nat.find hS.abg
lemma aE.iw (hS:aE p u d X r):aD r hS.nL=d.n:=Nat.find_spec hS.abg
lemma aE.adq (hS:aE p u d X r) {w:ℕ} (hw:w<hS.nL):aD r w≠d.n:=
  Nat.find_min hS.abg hw
lemma aE.O9 [Finite G] (hp:p.Prime) (hS:aE p u d X r):
    ∀ w<hS.nL,0< r w:=by
 intro w hw
 by_contra h0
 have kG:r w=0:=by omega
 have f8:aD r w<d.n:=by have h1:=h_ r hw.le;have h2:=hS.adq hw;rw[hS.iw]at h1;omega
 have h4:(⟨aD r w,f8⟩:Fin d.n).val=aD r w:=rfl
 have hw0:w<d.lv ⟨aD r w,f8⟩:=by
  obtain ⟨h1,h2⟩:=(hS.f4 ⟨aD r w,f8⟩ (d.lv ⟨aD r w,f8⟩)).mp rfl;by_contra cT;have aeM:d.lv ⟨aD r w,f8⟩≤w:=not_lt.mp cT;rcases lt_or_eq_of_le aeM with hl | he
  · have h3:=h_ r (show d.lv ⟨aD r w,f8⟩+1≤w by omega)
    rw[dO]at h3
    omega
  · rw[he,kG]at h2
    omega
 have gG:lcs G w≤lcs G (w+1):=by refine (hS.y5 w).trans (sup_le ?_ YJ);rw[ZE];rintro _ ⟨t,ht,rfl⟩;exfalso;have:=(hS.f4 t w).mp ht;omega
 have aef:∀ k,lcs G (w+k)=lcs G w:=by
  intro k;induction k with
  | zero=>rfl
  | succ k ih=>
    rw[show w+(k+1)=(w+k)+1 from rfl,lcs_succ,ih, ← lcs_succ]
    exact le_antisymm (bC (Xb w)) gG
 have:Fact p.Prime:=⟨hp⟩
 have nZ:IsPGroup p G:=Z9 hS.fq.card
 have:XP G:=nZ.isNilpotent
 obtain ⟨N,hN⟩:∃ N,lcs G N=⊥:=
   Yl.mp inferInstance
 have tB:lcs G w=⊥:=by rw[← aef N];exact le_bot_iff.mp ((bC (Nat.le_add_left N w)).trans (VG hN))
 have hX:X ⟨aD r w,f8⟩=1:=by have h:=bC hw0.le (hS.Lx ⟨aD r w,f8⟩);rw[tB]at h;exact WX.mp h
 apply hS.F9 ⟨aD r w,f8⟩
 rw[hX]
 exact one_mem _
lemma aE.adV (hS:aE p u d X r) (w:ℕ) (hw:w<hS.nL):r w≤d.n:=by
 have h1:=h_ r (show w+1≤hS.nL from hw)
 rw[dO,hS.iw]at h1;omega
lemma aE.ac4 [Finite G] (hp:p.Prime) (hS:aE p u d X r):hS.nL≤d.n:=by
 have h:=aaf r hS.nL (λw hw=>hS.O9 hp w hw)
 rw[hS.iw]at h;exact h
lemma aE.t6 (hS:aE p u d X r) (bU:2≤d.s):1<hS.nL:=by
 obtain ⟨t,ht, -⟩:=hS.Iq 1 YJ (by omega)
 have:=hS.JK hS.iw.symm t;omega
lemma aE.FN (hS:aE p u d X r) (bU:2≤d.s):aD r 2≤d.n:=by
 have h:=h_ r (show 2≤hS.nL from hS.t6 bU)
 rw[hS.iw]at h;exact h
lemma aE.qP (hS:aE p u d X r) (bU:2≤d.s) (j:ℕ) (hj:j< r 1):
    ∃ h:aD r 1+j<d.n,d.lv ⟨aD r 1+j,h⟩=1:=by
 have h2:=hS.FN bU
 have e:aD r 2=aD r 1+r 1:=dO r 1
 exact ⟨by omega,(hS.f4 _ 1).mpr ⟨VY _ _,Vk hj _⟩⟩
lemma aE.jN (hS:aE p u d X r) (bU:2≤d.s) (j:ℕ) (hj:j< r 1):
    1≤ cP d r j∧cP d r j<d.s:=by
 obtain ⟨h,hl⟩:=hS.qP bU j hj
 rw[k5 d r ⟨aD r 1+j,h⟩ j rfl]
 have h1:(d.df ⟨aD r 1+j,h⟩).1.val< (d.df ⟨aD r 1+j,h⟩).2.val:=
   hS.valid.pW _ hl
 exact ⟨by omega,hS.valid.k6 _ (by omega)⟩
lemma aE.Ez (hS:aE p u d X r) (bU:2≤d.s) (j:ℕ) (hj:j< r 1):
    vI d r j<d.s - 1:=by
 obtain ⟨h,hl⟩:=hS.qP bU j hj
 rw[tJ d r ⟨aD r 1+j,h⟩ j rfl]
 have h1:(d.df ⟨aD r 1+j,h⟩).1.val< (d.df ⟨aD r 1+j,h⟩).2.val:=
   hS.valid.pW _ hl
 have h2:=hS.valid.k6 ⟨aD r 1+j,h⟩ (by omega)
 omega
lemma aE.yJ (hS:aE p u d X r) (bU:2≤d.s) (i j:ℕ) (hij:i≤j)
    (hj:j< r 1):cP d r i≤ cP d r j:=by
 obtain ⟨h1,JR⟩:=hS.qP bU i (by omega)
 obtain ⟨h2,hl2⟩:=hS.qP bU j hj
 rw[k5 d r ⟨aD r 1+i,h1⟩ i rfl,k5 d r ⟨aD r 1+j,h2⟩ j rfl]
 exact hS.Jq _ _ JR hl2 (show aD r 1+i≤aD r 1+j by omega)
lemma aE.abA (hS:aE p u d X r) (k:ℕ) (hk:k<d.s - 1):
    0<o5 d r k:=by
 obtain ⟨t,ht,Gd⟩:=hS.Iq (k+1) (by omega) (by omega)
 obtain ⟨a1,a2⟩:=(hS.f4 t 1).mp ht
 apply Sb.mpr
 refine ⟨t.val - aD r 1,ZI.mpr ⟨Zz.mpr (by omega),?_⟩⟩
 rw[k5 d r t (t.val - aD r 1) (by omega)]
 exact Gd
lemma acn (d:aO) (r :ℕ→ℕ) (k:ℕ):o5 d r k≤ r 1:=
  (R9 _ _).trans (Xo _).le
lemma aE.abk (hS:aE p u d X r) (bU:2≤d.s):
    ∑ k∈ZR (d.s - 1),o5 d r k=r 1:=by
 have oY:∀ j∈ZR (r 1),cP d r j - 1∈ZR (d.s - 1):=by intro j hj;rw[Zz]at hj⊢;have:=hS.jN bU j hj;omega
 have h:=W9 oY
 rw[Xo]at h
 rw[h]
 refine Z5 rfl λk _=>?_
 unfold o5
 congr 1
 apply Pd
 intro j hj
 have:=hS.jN bU j (Zz.mp hj)
 constructor
 · intro e
   omega
 · intro e
   omega
noncomputable def aE.gd [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (b8:d.n≤ m):f5 m hS.nL:=
  ⟨fun i=> ⟨r i.val,by have:=hS.adV i.val i.isLt; omega⟩,
    fun i=>hS.O9 hp i.val i.isLt,by
      show ∑ i:Fin hS.nL,r i.val≤ m;rw[n9,hS.iw]
      exact b8⟩
lemma aE.nO [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (b8:d.n≤ m):(hS.gd hp b8).tot=d.n:=by
 unfold f5.tot
 show ∑ i:Fin hS.nL,r i.val=d.n
 rw[n9,hS.iw]
lemma aE.oX [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (b8:d.n≤ m) (bU:2≤d.s):(hS.gd hp b8).r2=r 1:=by
 unfold f5.r2
 show ∑ i∈Za.filter (λi:Fin hS.nL=>i.val=1),r i.val=r 1
 have cQ:(⟨1,hS.t6 bU⟩:Fin hS.nL)∈
     Za.filter (λi:Fin hS.nL=>i.val=1):=
   ZI.mpr ⟨Zd _,rfl⟩
 exact Finset.sum_eq_single_of_mem _ cQ
   (λb hb dY=>absurd (YU (ZI.mp hb).2) dY)
lemma aE.aaW [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (b8:d.n≤ m) (bU:2≤d.s):(hS.gd hp b8).r3=d.n - aD r 2:=by
 unfold f5.r3
 show ∑ i∈Za.filter (λi:Fin hS.nL=>2≤ i.val),r i.val=d.n - aD r 2
 rw[Xn,yQ r 2 hS.nL (hS.t6 bU),hS.iw]
noncomputable def aE.ac7 [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (b8:d.n≤ m) (bU:2≤d.s):oM (d.s - 1) (hS.gd hp b8).r2:=
  ⟨fun k=> ⟨o5 d r k.val,by
      rw[hS.oX hp b8 bU]
      exact VK (acn d r k.val)⟩,
    fun k=>hS.abA k.val k.isLt,by
      show ∑ k:Fin (d.s - 1),o5 d r k.val=_;rw[hS.oX hp b8 bU,XJ (λk=>o5 d r k) (d.s - 1)]
      exact hS.abk bU⟩
noncomputable def aE.afd [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (b8:d.n≤ m) (bU:2≤d.s):Fin (hS.gd hp b8).r2→Fin (d.s - 1):=
  fun j=> ⟨vI d r j.val,hS.Ez bU j.val
    (lt_of_lt_of_eq j.isLt (hS.oX hp b8 bU))⟩
noncomputable def aE.aeY [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (b8:d.n≤ m) (bU:2≤d.s):Fin (hS.gd hp b8).r3→Fin m×Fin m:=
  fun j=> (⟨(tD d r j.val).1,(aal d r b8 (by have:=hS.valid.zO; omega) j.val).1⟩,
    ⟨(tD d r j.val).2,(aal d r b8 (by have:=hS.valid.zO; omega) j.val).2⟩)
noncomputable def aE.ae_ [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (b8:d.n≤ m) (hsum:∑ t,d.a t=m):oM (hS.gd hp b8).tot m:=
  ⟨fun j => ⟨l7 d j.val,VK (adc hsum j.val)⟩,λj=>by
      have hj:j.val<d.n:=lt_of_lt_of_eq j.isLt (hS.nO hp b8);show 0<l7 d j.val;unfold l7;rw[dif_pos hj];exact hS.a_pos _,by
      show ∑ j:Fin (hS.gd hp b8).tot,l7 d j.val=m
      rw [XJ (λj=>l7 d j),hS.nO hp b8,
        ← XJ (λj=>l7 d j)]
      have e:∀ t:Fin d.n,l7 d t.val=d.a t:=λt=>by unfold l7;exact dif_pos t.isLt
      simp only[e]
      exact hsum⟩
noncomputable def aE.lA [Finite G] (hp:p.Prime) (hS:aE p u d X r) (m:ℕ) (b8:d.n≤ m)
    (bU:2≤d.s) (hsum:∑ t,d.a t=m):b7 p m:=
  ⟨⟨⟨hS.nL,by have:=hS.ac4 hp; omega⟩,⟨d.s,by have:=hS.valid.zO; omega⟩,
      hS.gd hp b8,hS.ac7 hp b8 bU,(hS.afd hp b8 bU,hS.aeY hp b8 bU),
      hS.ae_ hp b8 hsum⟩,
    (fun i j=> ⟨vh d i.val j.val,adg hp.pos hS.bounded hsum _ _⟩,
      λi j k=> ⟨jt d i.val j.val k.val,ac_ hp.pos hS.bounded hsum _ _ _⟩)⟩
section Readback
variable [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (b8:d.n≤ m)
  (bU:2≤d.s) (hsum:∑ t,d.a t=m)
lemma aE.Lq:rdC (hS.lA hp m b8 bU hsum)=hS.nL:=rfl
lemma aE.La:rdS (hS.lA hp m b8 bU hsum)=d.s:=rfl
lemma aE.Et (i:ℕ):
    rdR (hS.lA hp m b8 bU hsum) i=dite (i<hS.nL) (λ_=>r i) (λ_=> 0):=rfl
lemma aE.Ek (k:ℕ):
    aaM (hS.lA hp m b8 bU hsum) k=
      dite (k<d.s - 1) (λ_=>o5 d r k) (λ_=> 0):=rfl
lemma aE.Lj (j:ℕ):
    rdF (hS.lA hp m b8 bU hsum) j=
      dite (j< (hS.gd hp b8).r2) (λ_=>vI d r j) (λ_=> 0):=rfl
lemma aE.aak (j:ℕ):rdP (hS.lA hp m b8 bU hsum) j=tD d r j:=by
 have e:rdP (hS.lA hp m b8 bU hsum) j=dite (j< (hS.gd hp b8).r3)
     (λ_=> ((tD d r j).1,(tD d r j).2)) (λ_=> (0,0)):=rfl
 rw[e,hS.aaW hp b8 bU];have h2:=hS.FN bU;split_ifs with h
 · rfl
 · have h':¬ (aD r 2+j<d.n):=by omega
   unfold tD
   rw[dif_neg h']
lemma aE.EK (j:ℕ):rdA (hS.lA hp m b8 bU hsum) j=l7 d j:=by
 have e:rdA (hS.lA hp m b8 bU hsum) j=
     dite (j< (hS.gd hp b8).tot) (λ_=>l7 d j) (λ_=> 0):=rfl
 rw[e,hS.nO hp b8];split_ifs with h
 · rfl
 · unfold l7
   rw[dif_neg h]
lemma aE.E3 (i j:ℕ):rdB (hS.lA hp m b8 bU hsum) i j=vh d i j:=by
 have e :rdB (hS.lA hp m b8 bU hsum) i j=
     dite (i< (hS.gd hp b8).tot∧j< (hS.gd hp b8).tot)
       (λ_=>vh d i j) (λ_=> 0):=rfl
 rw[e,hS.nO hp b8];split_ifs with h
 · rfl
 · unfold vh
   rw[dif_neg h]
lemma aE.GK (i j k:ℕ):
    aaF (hS.lA hp m b8 bU hsum) i j k=jt d i j k:=by
 have e :aaF (hS.lA hp m b8 bU hsum) i j k=
     dite (i< (hS.gd hp b8).tot∧j< (hS.gd hp b8).tot∧
       k< (hS.gd hp b8).tot) (λ_=>jt d i j k) (λ_=> 0):=rfl
 rw[e,hS.nO hp b8]
 split_ifs with h
 · rfl
 · unfold jt
   rw[dif_neg h]
end Readback
lemma aE.Dd {G₁ G₂:Type u} [Group G₁] [Group G₂] [Finite G₁]
    [Finite G₂] {p m:ℕ} (hp:p.Prime) {u₁:ℕ→G₁} {d₁:aO} {X₁:Fin d₁.n→G₁}
    {r₁:ℕ→ℕ} {u₂:ℕ→G₂} {d₂:aO} {X₂:Fin d₂.n→G₂} {r₂:ℕ→ℕ}
    (jP:aE p u₁ d₁ X₁ r₁) (l6:aE p u₂ d₂ X₂ r₂)
    (oL:d₁.n≤ m) (o9:2≤d₁.s) (m6:∑ t,d₁.a t=m)
    (oz:d₂.n≤ m) (pQ:2≤d₂.s) (mJ:∑ t,d₂.a t=m)
    (heq:jP.lA hp m oL o9 m6=l6.lA hp m oz pQ mJ):
    d₁.normalize=d₂.normalize:=by
 have hc:jP.nL=l6.nL:=by have h:= congrArg rdC heq;rwa[jP.Lq hp oL o9 m6,l6.Lq hp oz pQ mJ]at h
 have hs:d₁.s=d₂.s:=by have h:= congrArg rdS heq;rwa[jP.La hp oL o9 m6,l6.La hp oz pQ mJ]at h
 have hr :∀ i<jP.nL,r₁ i=r₂ i:=by
  intro i hi;have hi2:i<l6.nL:=by rw[← hc]; exact hi
  have h:= congrFun (congrArg rdR heq) i
  rw [jP.Et hp oL o9 m6,l6.Et hp oz pQ mJ,dif_pos hi,
    dif_pos hi2]at h
  exact h
 have zC:∀ w≤jP.nL,aD r₁ w=aD r₂ w:=lG hr
 have hn:d₁.n=d₂.n:=by rw[← jP.iw, ← l6.iw, ← hc];exact zC _ YJ
 have h1c:1<jP.nL:=jP.t6 o9
 have gY:r₁ 1=r₂ 1:=hr 1 h1c
 have hf1:aD r₁ 1=aD r₂ 1:=zC 1 h1c.le
 have hf2:aD r₁ 2=aD r₂ 2:=zC 2 h1c
 have j8:∀ i (h1:i<d₁.n) (h2:i<d₂.n),d₁.lv ⟨i,h1⟩=d₂.lv ⟨i,h2⟩:=by intro i h1 h2;have hw:=jP.JK jP.iw.symm ⟨i,h1⟩;obtain ⟨e1,e2⟩:=(jP.f4 ⟨i,h1⟩ (d₁.lv ⟨i,h1⟩)).mp rfl;rw[zC _ hw.le,hr _ hw]at e2;rw[zC _ hw.le]at e1;exact ((l6.f4 ⟨i,h2⟩ (d₁.lv ⟨i,h1⟩)).mpr ⟨e1,e2⟩).symm
 have hA:l7 d₁=l7 d₂:=by funext j;have h:= congrFun (congrArg rdA heq) j;rwa[jP.EK hp oL o9 m6,l6.EK hp oz pQ mJ]at h
 have hB:vh d₁=vh d₂:=by funext i j;have h:= congrFun (congrFun (congrArg rdB heq) i) j;rwa[jP.E3 hp oL o9 m6,l6.E3 hp oz pQ mJ]at h
 have hCm:jt d₁=jt d₂:=by funext i j k;have h:= congrFun (congrFun (congrFun (congrArg aaF heq) i) j) k;rwa[jP.GK hp oL o9 m6,l6.GK hp oz pQ mJ]at h
 have hP:tD d₁ r₁=tD d₂ r₂:=by funext j;have h:= congrFun (congrArg rdP heq) j;rwa[jP.aak hp oL o9 m6,l6.aak hp oz pQ mJ]at h
 have hPa:∀ j< r₁ 1,vI d₁ r₁ j=vI d₂ r₂ j:=by
  intro j hj;have uO:j< (jP.gd hp oL).r2:=by rw[jP.oX hp oL o9]; exact hj
  have Aw:j< (l6.gd hp oz).r2:=by rw[l6.oX hp oz pQ, ← gY]; exact hj
  have h:= congrFun (congrArg rdF heq) j
  rw [jP.Lj hp oL o9 m6,l6.Lj hp oz pQ mJ,dif_pos uO,
    dif_pos Aw]at h
  exact h
 have oD :∀ k,((ZR (r₁ 1)).filter (λj=>cP d₁ r₁ j=k)).card=
     ((ZR (r₁ 1)).filter (λj=>cP d₂ r₂ j=k)).card:=by
   intro k
   by_cases hk:1≤k∧k<d₁.s
   · have C8:k - 1<d₁.s - 1:=by omega
     have hk2:k - 1<d₂.s - 1:=by omega
     have h:= congrFun (congrArg aaM heq) (k - 1)
     rw [jP.Ek hp oL o9 m6,l6.Ek hp oz pQ mJ,dif_pos C8,
       dif_pos hk2]at h
     unfold o5 at h
     rw[← gY,show k - 1+1=k by omega]at h
     exact h
   · have e1:(ZR (r₁ 1)).filter (λj=>cP d₁ r₁ j=k)= ∅ :=
       WZ.mpr λj hj=>by have:=jP.jN o9 j (Zz.mp hj);omega
     have e2:(ZR (r₁ 1)).filter (λj=>cP d₂ r₂ j=k)= ∅ :=
       WZ.mpr λj hj=>by
         have m_:j< r₂ 1:=by rw[← gY]; exact Zz.mp hj
         have:=l6.jN pQ j m_;omega
     rw[e1,e2]
 have adr :∀ i j,i≤j→j< r₁ 1→ cP d₂ r₂ i≤ cP d₂ r₂ j:=
   λi j hij hj=>l6.yJ pQ i j hij (by rw[← gY]; exact hj)
 have Gd:∀ j< r₁ 1,cP d₁ r₁ j= cP d₂ r₂ j:=λj hj=>
   wY _ _ _ (λi j hij hj=>jP.yJ o9 i j hij hj) adr oD j hj
 have l5:∀ i (h1:i<d₁.n) (h2:i<d₂.n),1≤d₁.lv ⟨i,h1⟩→
     (d₁.df ⟨i,h1⟩).1.val=(d₂.df ⟨i,h2⟩).1.val∧
       (d₁.df ⟨i,h1⟩).2.val=(d₂.df ⟨i,h2⟩).2.val:=by
  intro i h1 h2 hl
  by_cases hw:d₁.lv ⟨i,h1⟩=1
  · obtain ⟨a1,a2⟩:=(jP.f4 ⟨i,h1⟩ 1).mp hw
    have a1':aD r₁ 1≤ i:=a1
    have a2':i<aD r₁ 1+r₁ 1:=a2
    have ej1:aD r₁ 1+(i - aD r₁ 1)=(⟨i,h1⟩:Fin d₁.n).val:=by show aD r₁ 1+(i - aD r₁ 1)=i;omega
    have ej2:aD r₂ 1+(i - aD r₁ 1)=(⟨i,h2⟩:Fin d₂.n).val:=by show aD r₂ 1+(i - aD r₁ 1)=i;omega
    have hj:i - aD r₁ 1< r₁ 1:=by omega
    constructor
    · rw[← tJ d₁ r₁ ⟨i,h1⟩ _ ej1, ← tJ d₂ r₂ ⟨i,h2⟩ _ ej2]
      exact hPa _ hj
    · rw[← k5 d₁ r₁ ⟨i,h1⟩ _ ej1, ← k5 d₂ r₂ ⟨i,h2⟩ _ ej2]
      exact Gd _ hj
  · have F8:2≤d₁.lv ⟨i,h1⟩:=by omega
    have a1:=((jP.f4 ⟨i,h1⟩ (d₁.lv ⟨i,h1⟩)).mp rfl).1
    have a1':aD r₁ (d₁.lv ⟨i,h1⟩)≤ i:=a1
    have a3:=h_ r₁ F8
    have ej1:aD r₁ 2+(i - aD r₁ 2)=(⟨i,h1⟩:Fin d₁.n).val:=by show aD r₁ 2+(i - aD r₁ 2)=i;omega
    have ej2:aD r₂ 2+(i - aD r₁ 2)=(⟨i,h2⟩:Fin d₂.n).val:=by show aD r₂ 2+(i - aD r₁ 2)=i;omega
    have e:= congrFun hP (i - aD r₁ 2)
    rw[aae d₁ r₁ ⟨i,h1⟩ _ ej1,aae d₂ r₂ ⟨i,h2⟩ _ ej2]at e
    exact SK.inj e
 refine aO.normalize_eq hn hs j8 l5 ?_ ?_ ?_
 · intro i h1 h2
   have e:= congrFun hA i
   unfold l7 at e
   rwa[dif_pos h1,dif_pos h2]at e
 · intro i j h1 n5 h2 jO
   have e:= congrFun (congrFun hB i) j
   unfold vh at e
   rwa[dif_pos (TY h1 n5),dif_pos (TY h2 jO)]at e
 · intro i j k h1 n5 acg h2 jO acl
   have e:= congrFun (congrFun (congrFun hCm i) j) k
   unfold jt at e
   rwa[dif_pos (TY h1 (TY n5 acg)),
     dif_pos (TY h2 (TY jO acl))]at e
def dS {p:ℕ} (hp:p.Prime) (m:ℕ) (G:Type u) [Group G] [Finite G]
    (D:b7 p m):Prop:=
  ∃ (u:ℕ→G) (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ) (hS:aE p u d X r)
    (b8:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m),hS.lA hp m b8 bU hsum=D
lemma Jn {G:Type u} [Group G] [Finite G] {p m:ℕ} (hp:p.Prime)
    (hG:ZB G=p^m) (wZ:lcs G 1≠⊥):∃ D:b7 p m,dS hp m G D:=by
 obtain ⟨u,d,X,r,bU,pH, -, -, -, -,b8, -,hS⟩:=r8 hp hG wZ
 have hsum:∑ t,d.a t=m:=by have h1:=hS.fq.card;rw[hG]at h1;exact (Zj hp.two_le h1).symm
 have Ly:2≤d.s:=by rw[pH]; exact bU
 exact ⟨_,u,d,X,r,hS,b8,Ly,hsum,rfl⟩
lemma tq {G H:Type u} [Group G] [Finite G] [Group H] [Finite H] {p m:ℕ}
    (hp:p.Prime) {D:b7 p m} (hG:dS hp m G D) (hH:dS hp m H D):
    Nonempty (G≃*H):=by
 obtain ⟨u₁,d₁,X₁,r₁,jP,oL,o9,m6,e₁⟩:=hG
 obtain ⟨u₂,d₂,X₂,r₂,l6,oz,pQ,mJ,e₂⟩:=hH
 exact Q8 hp d₁.normalize d₂.normalize
   (aE.Dd hp jP l6 oL o9 m6 oz pQ mJ (e₁.trans e₂.symm))
   (aO.J7 jP.valid) X₁ X₂ (aO.uL jP.fq)
   (aO.uL l6.fq)
end DataBridge
section FiberCount
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G}
  {r :ℕ→ℕ}
lemma aE.tL (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (k:aR c (nF r c)):l7 d (aD r k.1.val+k.2.val)=d.a (hS.aV hn k):=by
 unfold l7
 exact dif_pos (hS.aV hn k).isLt
lemma aE.F6 (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (k k':aR c (nF r c)):
    vh d (aD r k.1.val+k.2.val) (aD r k'.1.val+k'.2.val)=
      d.b (hS.aV hn k) (hS.aV hn k'):=by
 unfold vh
 exact dif_pos ⟨(hS.aV hn k).isLt,(hS.aV hn k').isLt⟩
lemma aE.o_ [Finite G] (hp:p.Prime) (hS:aE p u d X r)
    {c:ℕ} (hn:d.n=aD r c) (k k':aR c (nF r c)):
    ((hS.toaZ hp hn).dG k k').val=d.b (hS.aV hn k) (hS.aV hn k'):=by
 have hx:=Yp
   (hS.lO (X (hS.aV hn k)^p^d.a (hS.aV hn k)))
 have h2:=hS.u8 _ (d.b (hS.aV hn k)) hx.1 (λt=>hS.bounded.1 _ t)
   (hx.2.symm.trans (hS.fq.pow _))
 show XR (hS.lO (X (hS.aV hn k)^p^d.a (hS.aV hn k)))
   (hS.aV hn k')=_
 rw[h2]
lemma aE.vP [Finite G] (hp:p.Prime) (hS:aE p u d X r)
    {c:ℕ} (hn:d.n=aD r c) (k k':aR c (nF r c)):
    vh d (hS.aV hn k).val (hS.aV hn k').val=
      ((hS.toaZ hp hn).dG k k').val:=by
 rw[hS.o_ hp hn]
 exact hS.F6 hn k k'
lemma vO (r :ℕ→ℕ):∀ c i,i<aD r c→∃ w<c,∃ v< r w,i=aD r w+v
  | 0,i,h=>absurd h (by show ¬ i<0; omega)
  | c +1,i,h=>by
    by_cases hi:i<aD r c
    · obtain ⟨w,hw,v,hv,e⟩:=vO r c i hi
      exact ⟨w,by omega,v,hv,e⟩
    · rw[dO]at h
      exact ⟨c,by omega,i - aD r c,by omega,by omega⟩
def qd {n q:ℕ} (B:Fin n→Fin n→Fin q) (i j:ℕ):ℕ:=
  if h:i<n∧j<n then (B ⟨i,h.1⟩ ⟨j,h.2⟩).val else 0
lemma LQ {n q:ℕ} (B:Fin n→Fin n→Fin q) (i j:Fin n):
    qd B i.val j.val=(B i j).val:=by
 unfold qd
 rw[dif_pos ⟨i.isLt,j.isLt⟩]
def aY {m:ℕ} (D:a8 m) (i:ℕ):ℕ:=
  if h:i<D.1.val then (D.2.2.1.1 ⟨i,h⟩).val else 0
def qZ {m:ℕ} (D:a8 m) (j:ℕ):ℕ:=
  if h:j<D.2.2.1.tot then (D.2.2.2.2.2.1 ⟨j,h⟩).val else 0
abbrev aF {m:ℕ} (D:a8 m):Fin D.1.val→ℕ:=nF (aY D) D.1.val
def bT {m:ℕ} (D:a8 m):aR D.1.val (aF D)→ℕ:=
  λk=>qZ D (aD (aY D) k.1.val+k.2.val)
lemma Np {m:ℕ} (D:a8 m):D.2.2.1.tot=aD (aY D) D.1.val:=by
 unfold f5.tot;rw[← n9];refine Z5 rfl λi _=>?_
 unfold aY;rw[dif_pos i.isLt]
lemma Mm {m:ℕ} (D:a8 m) (k:aR D.1.val (aF D)):
    aD (aY D) k.1.val+k.2.val<D.2.2.1.tot:=
  QF (aY D) (Np D) k.1 k.2
lemma y7 {m:ℕ} (D:a8 m) (k:aR D.1.val (aF D)):1≤bT D k:=by show 1≤qZ D (aD (aY D) k.1.val+k.2.val);unfold qZ;rw[dif_pos (Mm D k)];exact D.2.2.2.2.2.2.1 _
def oF {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:a8 m):
    Set (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):=
  {B | ∃ G∈T,∃ C,dS hp m G (⟨D,(B,C)⟩:b7 p m)}
lemma KV {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0})
    (hT:∀ G∈T,ZB G=p^m∧lcs G 1≠⊥):
    (Yq (ZM FiniteGrp.{0}) '' T).Finite:=by
 have gG:∀ D:b7 p m,Set.Subsingleton {s | ∃ G∈T,
     Yq (ZM FiniteGrp.{0}) G=s∧
       dS hp m G D}:=by
   intro D
   rintro s₁ ⟨G₁,hG₁,rfl,h₁⟩ s₂ ⟨G₂,hG₂,rfl,h₂⟩
   obtain ⟨e⟩:=tq hp h₁ h₂
   exact Sd ⟨Xm (TZ e)⟩
 refine Set.Finite.subset (Set.finite_iUnion λD:b7 p m=> (gG D).finite) ?_
 rintro s ⟨G,hG,rfl⟩
 obtain ⟨D,hD⟩:=Jn hp (hT G hG).1 (hT G hG).2
 exact Set.mem_iUnion.mpr ⟨D,G,hG,rfl,hD⟩
lemma Ka {m:ℕ} (hp:p.Prime) {H:Type u} [Group H] [Finite H] {D:a8 m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (hc:dS hp m H (⟨D,(B,C)⟩:b7 p m)):
    ∃ (u :ℕ→H) (d:aO) (X:Fin d.n→H) (r :ℕ→ℕ) (hS:aE p u d X r),
      D.1.val=hS.nL∧(∀ i<hS.nL,aY D i=r i)∧(∀ j,qZ D j=l7 d j)∧
        D.2.2.1.tot=d.n∧(∀ i j,qd B i j=vh d i j):=by
 obtain ⟨u,d,X,r,hS,b8,bU,hsum,e⟩:=hc
 refine ⟨u,d,X,r,hS,(congrArg rdC e).symm,?_,?_,?_,?_⟩
 · intro i hi
   have h:= congrFun (congrArg rdR e) i
   rw[hS.Et hp b8 bU hsum,dif_pos hi]at h
   exact h.symm
 · intro j
   have h:= congrFun (congrArg rdA e) j
   rw[hS.EK hp b8 bU hsum]at h
   exact h.symm
 · have h:(hS.gd hp b8).tot=D.2.2.1.tot:=
     congrArg (λE:b7 p m=>E.1.2.2.1.tot) e
   exact h.symm.trans (hS.nO hp b8)
 · intro i j
   have h:= congrFun (congrFun (congrArg rdB e) i) j
   rw[hS.E3 hp b8 bU hsum]at h
   exact h.symm
lemma HR {m:ℕ} (hp:p.Prime) {H:Type u} [Group H] [Finite H]
    {D:a8 m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (hc:dS hp m H (⟨D,(B,C)⟩:b7 p m)) (i j:ℕ) (hj:j<D.2.2.1.tot):
    qd B i j<p^qZ D j:=by
 obtain ⟨u,d,X,r,hS, -, -,hA,aex,hB⟩:=Ka hp hc
 rw[hB,hA]
 rw[aex]at hj
 unfold vh l7
 rw[dif_pos hj]
 split_ifs with h
 · exact hS.bounded.1 _ _
 · exact Y8 hp.pos _
def aaQ {m:ℕ} (oA:0<p) (D:a8 m)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):
    kL p D.1.val (aF D) (bT D):=
  fun k h=>if f8:qd B (aD (aY D) k.1.val+k.2.val)
      (aD (aY D) h.1.val+h.2.val)<p^bT D h then ⟨_,f8⟩
    else ⟨0,Y8 oA _⟩
lemma pC {m:ℕ} (hp:p.Prime) {H:Type u} [Group H] [Finite H]
    {D:a8 m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (hc:dS hp m H (⟨D,(B,C)⟩:b7 p m)) (k h:aR D.1.val (aF D)):
    (aaQ hp.pos D B k h).val=
      qd B (aD (aY D) k.1.val+k.2.val) (aD (aY D) h.1.val+h.2.val):=by
 have f8:qd B (aD (aY D) k.1.val+k.2.val) (aD (aY D) h.1.val+h.2.val)<
     p^bT D h:=HR hp hc _ _ (Mm D h)
 simp only[aaQ,dif_pos f8]
lemma Ij {c c':ℕ} {r :Fin c→ℕ} {r':Fin c'→ℕ} {a:aR c r→ℕ}
    {a':aR c' r'→ℕ} {B:kL p c r a} {B':kL p c' r' a'} (hc:c= c')
    (hr :∀ i:Fin c,r i=r' (TN hc i))
    (ha:∀ (i:Fin c) (v:Fin (r i)),a ⟨i,v⟩=a' ⟨TN hc i,TN (hr i) v⟩)
    (hB :∀ (i:Fin c) (v:Fin (r i)) (i':Fin c) (v':Fin (r i')),
      (B ⟨i,v⟩ ⟨i',v'⟩).val=
        (B' ⟨TN hc i,TN (hr i) v⟩ ⟨TN hc i',TN (hr i') v'⟩).val)
    (h:B∈lB p c r a):B'∈lB p c' r' a':=by
 subst hc
 have er :r=r':= funext hr
 subst er
 have ea:a=a':= funext λk=>ha k.1 k.2
 subst ea
 have eB:B=B':= funext λk=>funext λk'=>YU (hB k.1 k.2 k'.1 k'.2)
 subst eB
 exact h
lemma uh {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:a8 m):
    (oF hp T D).ncard≤(lB p D.1.val (aF D) (bT D)).ncard:=by
 have:Fact p.Prime:=⟨hp⟩
 refine YL (aaQ hp.pos D) ?_ ?_ (Zb _)
 · rintro B ⟨G, -,C,hc⟩
   obtain ⟨u,d,X,r,hS,l9,hR,hA, -,hBf⟩:=Ka hp hc
   have hn:d.n=aD r hS.nL:=hS.iw.symm
   have hG:IsPGroup p G:=Z9 hS.fq.card
   have cQ:=(hS.toaZ hp hn).KX hG
   refine Ij l9.symm ?_ ?_ ?_ cQ
   · intro i
     exact (hR i.val i.isLt).symm
   · intro i v
     show d.a (hS.aV hn ⟨i,v⟩)=qZ D (aD (aY D) i.val+v.val)
     rw[hA,lG hR i.val i.isLt.le]
     exact (hS.tL hn ⟨i,v⟩).symm
   · intro i v i' v'
     rw[hS.o_ hp hn,pC hp hc]
     show _=qd B (aD (aY D) i.val+v.val) (aD (aY D) i'.val+v'.val)
     rw[hBf,lG hR i.val i.isLt.le,lG hR i'.val i'.isLt.le]
     exact (hS.F6 hn ⟨i,v⟩ ⟨i',v'⟩).symm
 · rintro B₁ ⟨G₁, -,C₁,hc₁⟩ B₂ ⟨G₂, -,C₂,hc₂⟩ heq
   have ab6:∀ k k':aR D.1.val (aF D),
       qd B₁ (aD (aY D) k.1.val+k.2.val) (aD (aY D) k'.1.val+k'.2.val)=
         qd B₂ (aD (aY D) k.1.val+k.2.val) (aD (aY D) k'.1.val+k'.2.val):=by
    intro k k'
    have h:= congrArg SP (congrFun (congrFun heq k) k')
    rw[pC hp hc₁,pC hp hc₂]at h
    exact h
   funext i j
   apply YU
   obtain ⟨w,hw,v,hv,ei⟩:=
     vO (aY D) D.1.val i.val (lt_of_lt_of_eq i.isLt (Np D))
   obtain ⟨w',Gi,v',Me,ej⟩:=
     vO (aY D) D.1.val j.val (lt_of_lt_of_eq j.isLt (Np D))
   have h2:qd B₁ (aD (aY D) w+v) (aD (aY D) w'+v')=
       qd B₂ (aD (aY D) w+v) (aD (aY D) w'+v'):=
     ab6 ⟨⟨w,hw⟩,⟨v,hv⟩⟩ ⟨⟨w',Gi⟩,⟨v',Me⟩⟩
   rw[← ei, ← ej,LQ,LQ]at h2
   exact h2
end FiberCount
end OMA.SimsLite
namespace OMA.SimsLite.Alt2
open Module Matrix
section Defs
variable {F:Type*} [Field F] {R M:ℕ}
def kP (A:Matrix (Fin R) (Fin R) F):Prop:=
  (∀ i,A i i=0)∧∀ i j,A j i= -A i j
variable (R) in
abbrev uj:Type:={p:Fin R×Fin R//p.1<p.2}
lemma Q6 (R:ℕ):Zy (uj R)=R.choose 2:=by
 have h1:Zy (uj R)=
     ∑ j:Fin R,∑ i:Fin R,if i<j then 1 else 0:=by
   rw[PH,Pz,Fintype.sum_prod_type,OX]
 have h2:∀ j:Fin R,(∑ i:Fin R,if i<j then 1 else 0)=(j:ℕ):=by intro j;rw[← Pz,Finset.filter_gt_eq_Iio,Fin.card_Iio]
 have h3:∑ j:Fin R,(j:ℕ)=∑ i∈ZR R,i:=
   XJ (λi=>i) R
 rw [h1,Z5 rfl (λj _=>h2 j),h3,Nat.choose_two_right,
   ← Finset.sum_range_id_mul_two,Nat.mul_div_cancel _ (by norm_num)]
def JY (x y:Fin R→F):Matrix (Fin R) (Fin R) F→ₗ[F] F where
  toFun A:=x ⬝ᵥ (A*ᵥ y)
  map_add' A B:=by rw[Matrix.add_mulVec,dotProduct_add]
  map_smul' c A:=by rw[Matrix.smul_mulVec,dotProduct_smul,OI]
lemma lw (x y:Fin R→F) (A:Matrix (Fin R) (Fin R) F):
    JY x y A=x ⬝ᵥ (A*ᵥ y):=rfl
lemma aa5 (A:Matrix (Fin R) (Fin R) F) (i j:Fin R):
    JY (Y6 i 1) (Y6 j 1) A=A i j:=by
 simp[JY,dotProduct,Matrix.mulVec,U8]
lemma m5 {A:Matrix (Fin R) (Fin R) F} (hA:kP A) (x:Fin R→F):
    JY x x A=0:=by
 rw[lw,Matrix.dot_mulVec_eq_sum_sum]
 have e:∑ j,∑ i,x i*A i j*x j=∑ p:Fin R×Fin R,x p.2*A p.2 p.1*x p.1:=
   (Fintype.sum_prod_type' (λj i=>x i*A i j*x j)).symm
 rw[e]
 apply Finset.sum_ninvolution (λp=> (p.2,p.1))
 · rintro ⟨j,i⟩
   show x i*A i j*x j+x j*A j i*x i=0
   rw[hA.2 i j]
   ring
 · rintro ⟨j,i⟩ dY heq
   have hij:i=j:= congrArg Vd heq
   apply dY
   show x i*A i j*x j=0
   rw[hij,hA.1 j]
   ring
 · intro p
   exact Zd _
 · intro p
   rfl
def aaX (β:Fin M→Matrix (Fin R) (Fin R) F) (U:Submodule F (Fin R→F)):
    Set (Fin M→F):=
  {w | ∃ x∈U,∃ y∈U,w=λk=>JY x y (β k)}
def gW (β:Fin M→Matrix (Fin R) (Fin R) F) (U:Submodule F (Fin R→F)):Prop:=
  ZT F (aaX β U)=⊤
noncomputable def kQ (β:Fin M→Matrix (Fin R) (Fin R) F):ℕ:=
  sInf {d | ∃ U:Submodule F (Fin R→F),finrank F U=d∧gW β U}
end Defs
section Duality
variable {F:Type*} [Field F] {R M:ℕ}
lemma w_ (β:Fin M→Matrix (Fin R) (Fin R) F) {U:Submodule F (Fin R→F)} {d:ℕ}
    (hU:finrank F U=d) (hg:gW β U):kQ β≤d:=
  Wj ⟨U,hU,hg⟩
lemma QO (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:gW β ⊤):kQ β≤R:=
  w_ β (by rw[TU,VF]) hg
lemma A4 (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:gW β ⊤):
    ∃ U:Submodule F (Fin R→F),finrank F U=kQ β∧gW β U:=
  Ww (s:={d | ∃ U:Submodule F (Fin R→F),finrank F U=d∧gW β U})
    ⟨R,⊤,by rw[TU,VF],hg⟩
end Duality
section N2
open Classical in
noncomputable def N2 (r1 r2 s:ℕ):ℕ:=
  (Za.filter (λβ:Fin r2→Matrix (Fin r1) (Fin r1) (ZMod 2)=>
    (∀ k,kP (β k))∧gW β ⊤∧kQ β=s)).card
end N2
section Lemma27
variable {F:Type*} [Field F]
lemma D8 (n k:ℕ):
    {U :Submodule F (Fin n→F) | finrank F U=k}⊆
      ZF (λv:Fin k→(Fin n→F)=>ZT F (ZF v)):=by
  intro U hU
  let B:=Wa F U hU
  refine ⟨λi=> (B i:Fin n→F),?_⟩
  have h:= congrArg (OM U.subtype) B.span_eq
  rw[PI,Se, ← Wi]at h
  exact h
end Lemma27
section Grass
variable {F:Type*} [Field F] {n:ℕ}
lemma C7 (U:Submodule F (Fin n→F)):
    ∃ S:Finset (Fin n),S.card= finrank F U∧
      (∀ v∈U,(∀ i∈S,v i=0)→v=0)∧
      (∀ w:S→F,∃ v∈U,∀ i:S,v i=w i):=by
 classical
 let P:Finset (Fin n)→Prop:=λS=> ∀ v∈U,(∀ i∈S,v i=0)→v=0
 have dY:(Za.filter P).Nonempty:=
   ⟨Za,ZI.2 ⟨Zd _,
     λv _ hv=>funext λi=>hv i (Zd i)⟩⟩
 obtain ⟨S,hS,og⟩:=Rd (Za.filter P) Finset.card dY
 have hPS:P S:=(ZI.1 hS).2
 let L:U→ₗ[F] (S→F):=(LinearMap.funLeft F F (λi:S=> (i:Fin n))).comp U.subtype
 have eW:Zv L:=by rw[← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'];intro v hv;apply Zm;exact hPS v v.2 (λi hi=>congrFun hv ⟨i,hi⟩)
 have kq:Zt L:=by
  rw[← LinearMap.range_eq_top];by_contra acx;obtain ⟨φ,hφ0,hφ⟩:=Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 acx)
  obtain ⟨c,key⟩:∃ c:S→F,∀ w,φ w=∑ i,c i*w i:=
    ⟨fun i=>φ (λj=>if i=j then 1 else 0),λw=>by
      rw[LinearMap.pi_apply_eq_sum_univ φ w]
      exact Z5 rfl (λi _=>by rw[smul_eq_mul,mul_comm])⟩
  have hc:c≠0:=by intro h0;apply hφ0;exact LinearMap.ext λw=>by rw[key w,h0]; simp
  obtain ⟨i0,hi0⟩:∃ i0,c i0≠0:=by by_contra h;push_neg at h;exact hc (funext h)
  have nV:∀ v∈U,∑ i:S,c i*v i=0:=by intro v hv;have:=WK.1 (hφ (LinearMap.mem_range_self L ⟨v,hv⟩));rw[key]at this;exact this
  have hP':P (S.erase (i0:Fin n)):=by
   intro v hv hz;apply hPS v hv
   have hv0:v i0=0:=by
    have h1:=nV v hv;rw[Uz i0]at h1
    · exact (mul_eq_zero.1 h1).resolve_left hi0
    · intro b _ hb
      rw[hz b (Wh.2 ⟨λh=>hb (Zm h),b.2⟩),mul_zero]
    · intro h
      exact absurd (Zd _) h
   intro i hi;by_cases h:i=(i0:Fin n)
   · rw[h]
     exact hv0
   · exact hz i (Wh.2 ⟨h,hi⟩)
  have h1:= og (S.erase (i0:Fin n)) (ZI.2 ⟨Zd _,hP'⟩);have h2:=Finset.card_erase_lt_of_mem i0.2;omega
 refine ⟨S,?_,hPS,λw=>?_⟩
 · have e:=(LinearEquiv.ofBijective L ⟨eW,kq⟩).finrank_eq
   rw[Module.finrank_fintype_fun_eq_card,Wf]at e
   exact e.symm
 · obtain ⟨v,hv⟩:=kq w
   exact ⟨v,v.2,λi=>congrFun hv i⟩
lemma Cd [Finite F] (k:ℕ):
    {U :Submodule F (Fin n→F) | finrank F U=k}.ncard≤
      2^n*ZB F^(k*(n - k)):=by
  classical
  have aea:∀ U:{U:Submodule F (Fin n→F)//finrank F U=k},
      ∃ S:Finset (Fin n),∃ _:S.card=k,∃ u:Fin n→(Fin n→F),
        (∀ i,u i∈U.1)∧(∀ i∈S,∀ j∈S,u i j=if j=i then 1 else 0)∧
        (∀ v∈U.1,(∀ i∈S,v i=0)→v=0):=by
    intro U
    obtain ⟨S,hS,eW,kq⟩:=C7 U.1
    choose u' aeV pj using λi:S=>kq (Y6 i 1)
    refine ⟨S,hS.trans U.2,λi=>if h:i∈S then u' ⟨i,h⟩ else 0,?_,?_,eW⟩
    · intro i
      by_cases h:i∈S
      · dsimp only
        rw[dif_pos h]
        exact aeV _
      · dsimp only
        rw[dif_neg h]
        exact U.1.zero_mem
    · intro i hi j hj
      dsimp only
      rw[dif_pos hi,pj ⟨i,hi⟩ ⟨j,hj⟩]
      simp[U8]
  choose S hS u hu acD eW using aea
  have hc:∀ U,((S U)ᶜ).card=n - k:=λU=>by rw[Finset.card_compl,Z3,hS U]
  let code:{U:Submodule F (Fin n→F)//finrank F U=k}→
      Finset (Fin n)×(Fin k→Fin (n - k)→F):=λU=>
    (S U,λa b=>u U ((S U).orderEmbOfFin (hS U) a) (((S U)ᶜ).orderEmbOfFin (hc U) b))
  have adn:∀ (T T':Finset (Fin n)) {m:ℕ} (h:T.card=m) (h':T'.card=m),T=T'→
      ∀ a,T.orderEmbOfFin h a=T'.orderEmbOfFin h' a:=by
   rintro T _ m h h' rfl a
   rfl
  have cT:∀ U U',code U= code U'→U.1≤U'.1:=by
   intro U U' h;have hSS:S U=S U':= congrArg Vd h;have h2:= congrArg P5 h
   have huu:∀ i∈S U,u U i=u U' i:=by
    intro i hi;funext j;by_cases hj:j∈S U
    · rw[acD U i hi j hj,acD U' i (hSS▸hi) j (hSS▸hj)]
    · have hjc:j∈(S U)ᶜ:=Finset.mem_compl.2 hj
      obtain ⟨b,hb⟩:j∈ZF ((S U)ᶜ.orderEmbOfFin (hc U)):=by rw[Vi];exact hjc
      obtain ⟨a,ha⟩:i∈ZF ((S U).orderEmbOfFin (hS U)):=by rw[Vi];exact hi
      have h3:= congrFun (congrFun h2 a) b
      simp only[code]at h3
      rw [← adn _ _ (hS U) (hS U') hSS a, ← adn _ _ (hc U) (hc U') (by rw[hSS]) b,ha,
        hb]at h3
      exact h3
   intro v hv
   have hw:v - ∑ i∈S U,v i•u U i=0:=by
    apply eW U _ (sub_mem hv (sum_mem (λi _=>Ve _ _ (hu U i))))
    intro j hj
    have hsum:∑ i∈S U,v i*u U i j=∑ i∈S U,if j=i then v i else 0:=
      Z5 rfl (λi hi=>by rw[acD U i hi j hj]; split_ifs<;>simp)
    simp only[Sh,ON,SD,smul_eq_mul];rw[hsum,Finset.sum_ite_eq,if_pos hj,sub_self]
   have Me:v=∑ i∈S U,v i•u U i:=sub_eq_zero.1 hw;rw[Me];exact sum_mem (λi hi=>by rw[huu i hi]; exact Ve _ _ (hu U' i))
  have aeb:Zv code:=by intro U U' h;exact Zm (le_antisymm (cT U U' h) (cT U' U h.symm))
  rw[← WB]
  calc Nat.card {U:Submodule F (Fin n→F) | finrank F U=k}
      =ZB {U:Submodule F (Fin n→F)//finrank F U=k}:=rfl
    _ ≤ ZB (Finset (Fin n)×(Fin k→Fin (n - k)→F)):=
        Z8 code aeb
    _ = 2 ^n*ZB F^(k*(n - k)):=by
        rw [W3,Xx,Xx,Xv,Xv,
          YF (α:=Finset (Fin n)),Fintype.card_finset,Z3,
          ← WP,mul_comm (n - k) k]
end Grass
section Lemma27ii
variable {F:Type*} [Field F] {R:ℕ}
lemma abW {A:Matrix (Fin R) (Fin R) F} (hA:kP A) (x y:Fin R→F):
    JY x y A= -JY y x A:=by
 have h:=m5 hA (x+y)
 have hx:=m5 hA x
 have hy:=m5 hA y
 rw[lw,OJ,dotProduct_add,Oq,Oq]at h
 rw[lw]at hx hy
 rw[lw,lw]
 linear_combination h - hx - hy
end Lemma27ii
section Lemma81
variable {F:Type*} [Field F] {R:ℕ}
end Lemma81
section SimsBounds
variable {F:Type*} [Field F] {R M:ℕ}
def jw (β:Fin M→Matrix (Fin R) (Fin R) F):
    (Fin R→F)→ₗ[F] (Fin R→F)→ₗ[F] (Fin M→F):=
  OO F (λx y k=>JY x y (β k))
    (λx x' y=>by funext k; simp[lw,Oq])
    (λc x y=>by funext k; simp[lw,smul_dotProduct])
    (λx y y'=>by funext k; simp[lw,OJ,dotProduct_add])
    (λc x y=>by funext k; simp[lw,Matrix.mulVec_smul,dotProduct_smul])
lemma aaT (β:Fin M→Matrix (Fin R) (Fin R) F) (x y:Fin R→F):
    jw β x y=λk=>JY x y (β k):=rfl
lemma ME (β:Fin M→Matrix (Fin R) (Fin R) F) {U:Submodule F (Fin R→F)}
    {x y:Fin R→F} (hx:x∈U) (hy:y∈U):jw β x y∈aaX β U:=
  ⟨x,hx,y,hy,rfl⟩
lemma abC (β:Fin M→Matrix (Fin R) (Fin R) F) (hA:∀ k,kP (β k))
    (x:Fin R→F):jw β x x =0:=by
 funext k
 exact m5 (hA k) x
lemma abD (β:Fin M→Matrix (Fin R) (Fin R) F) (hA:∀ k,kP (β k))
    (x y:Fin R→F):jw β y x = -jw β x y:=by
 funext k
 exact abW (hA k) y x
lemma zD (β:Fin M→Matrix (Fin R) (Fin R) F) (hA:∀ k,kP (β k))
    {s:ℕ} (v:Fin s→(Fin R→F)):
    aaX β (ZT F (ZF v))⊆
      ZT F (ZF (λq:uj s=>jw β (v q.1.1) (v q.1.2))):=by
  set S:=ZT F (ZF (λq:uj s=>jw β (v q.1.1) (v q.1.2)))
  have h1:∀ i j,jw β (v i) (v j)∈S:=by
   intro i j;rcases UA i j with h | h | h
   · exact Z6 ⟨⟨(i,j),h⟩,rfl⟩
   · rw[h,abC β hA]
     exact S.zero_mem
   · rw[abD β hA]
     exact S.neg_mem (Z6 ⟨⟨(j,i),h⟩,rfl⟩)
  have h2:∀ j,∀ x∈ZT F (ZF v),jw β x (v j)∈S:=by
   intro j x hx
   have cT:ZT F (ZF v)≤S.comap ((jw β).flip (v j)):=by rw[YQ];rintro _ ⟨i,rfl⟩;exact h1 i j
   exact cT hx
  rintro w ⟨x,hx,y,hy,rfl⟩
  have cT:ZT F (ZF v)≤S.comap (jw β x):=by rw[YQ];rintro _ ⟨j,rfl⟩;exact h2 j x hx
  exact cT hy
lemma AO (β:Fin M→Matrix (Fin R) (Fin R) F) (hA:∀ k,kP (β k))
    (hg:gW β ⊤):M≤(kQ β).choose 2:=by
 obtain ⟨U,hU,hgU⟩:=A4 β hg
 obtain ⟨v,hv⟩:=D8 (F:=F) R (kQ β) hU
 have Me:ZT F (ZF v)=U:=hv
 have gG:=zD β hA v
 rw[Me]at gG
 have qy:ZT F
     (ZF (λq:uj (kQ β)=>jw β (v q.1.1) (v q.1.2)))=⊤:=by
   apply top_unique
   unfold gW at hgU
   rw[← hgU]
   exact YQ.2 gG
 have h1:finrank F (ZT F
     (ZF (λq:uj (kQ β)=>jw β (v q.1.1) (v q.1.2))))≤
     Zy (uj (kQ β)):=
   finrank_range_le_card (λq:uj (kQ β)=>jw β (v q.1.1) (v q.1.2))
 rw[qy,TU,VF,Q6]at h1
 exact h1
def d9 (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)) (k:ℕ):
    Submodule F (Fin M→F):=
  ZT F {w | ∃ a b,a<b∧b<k∧w=jw β (u a) (u b)}
def kH (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)) (t:ℕ):
    Prop:=
  ∀ k,1≤k→k<t→d9 β u k≠d9 β u (k+1)
lemma lH (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)) {a b k:ℕ}
    (hab:a<b) (pL:b<k):jw β (u a) (u b)∈d9 β u k:=
  Z6 ⟨a,b,hab,pL,rfl⟩
lemma Gw (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)) {k l:ℕ}
    (hkl:k≤l):d9 β u k≤d9 β u l:=by
 apply Submodule.span_mono
 rintro _ ⟨a,b,hab,pL,rfl⟩
 exact ⟨a,b,hab,by omega,rfl⟩
lemma qH (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {k:ℕ}
    {S:Submodule F (Fin M→F)} (h:∀ a b,a<b→ b<k→jw β (u a) (u b)∈S):
    d9 β u k≤S:=by
 rw[d9,YQ]
 rintro _ ⟨a,b,hab,pL,rfl⟩
 exact h a b hab pL
lemma DM (β:Fin M→Matrix (Fin R) (Fin R) F) {u u':ℕ→(Fin R→F)} {k:ℕ}
    (h:∀ i<k,u i=u' i):d9 β u k=d9 β u' k:=by
 apply le_antisymm
 · refine qH β λa b hab pL=>?_
   rw[h a (by omega),h b pL]
   exact lH β u' hab pL
 · refine qH β λa b hab pL=>?_
   rw[← h a (by omega), ← h b pL]
   exact lH β u hab pL
lemma aaY (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)):
    d9 β u 1=⊥:=by
 refine le_antisymm ?_ bot_le
 refine qH β λa b hab hb=>?_
 exact absurd hab (by omega)
lemma AH (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)}
    {s:ℕ} (h:d9 β u s≠d9 β u (s+1)):
    ∃ a<s,jw β (u a) (u s)∉d9 β u s:=by
 by_contra hc
 push_neg at hc
 apply h
 apply le_antisymm (Gw β u (Xb s))
 refine qH β λa b hab hb=>?_
 by_cases LR:b<s
 · exact lH β u hab LR
 · rw[show b=s by omega]
   exact hc a (by omega)
lemma FH (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {t:ℕ}
    (hu:kH β u t):∀ k,1≤k→k≤t→k - 1≤finrank F (d9 β u k):=by
 intro k
 induction k with
 | zero=>intro h; exact absurd h (by norm_num)
 | succ k ih=>
   intro _ qV
   rcases Ym k with hk | hk
   · subst hk
     simp
   · have h1:=ih hk (by omega)
     have f8:d9 β u k<d9 β u (k+1):=
       lt_of_le_of_ne (Gw β u (Xb k)) (hu k hk (by omega))
     have h2:=Submodule.finrank_lt_finrank_of_lt f8
     omega
lemma xB (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {t:ℕ}
    (hu:kH β u t) (ht:1≤t):t≤M+1:=by
 have h1:=FH β hu t ht YJ
 have h2:=Rk (d9 β u t)
 rw[VF]at h2
 omega
lemma K7 (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {t:ℕ}
    (ht:2≤t) (hu:kH β u t) {x y:Fin R→F}
    (Bl:jw β x y∉d9 β u t):∃ u':ℕ→(Fin R→F),kH β u' (t+1):=by
 by_cases hc:∃ a<t,∃ v,jw β (u a) v∉d9 β u t
 · obtain ⟨a,ha,v,hv⟩:=hc
   set u':ℕ→(Fin R→F):=λi=>if i<t then u i else v with pj
   have hW:∀ k≤t,d9 β u' k=d9 β u k:=λk hk=>
     DM β λi hi=> (if_pos (show i<t by omega):u' i=u i)
   refine ⟨u',λk C8 qV=>?_⟩
   rcases XZ k t with hk | hk
   · rw[hW k hk.le,hW (k+1) (by omega)]
     exact hu k C8 hk
   · rw[show k=t by omega,hW t YJ]
     intro heq
     apply hv
     have hm:=lH β u' ha (show t<t+1 by omega)
     have e1:u' a=u a:=if_pos ha
     have e2:u' t=v:=if_neg (Um t)
     rw[e1,e2, ← heq]at hm
     exact hm
 · have hc':∀ a<t,∀ v,jw β (u a) v∈d9 β u t:=λa ha v=>by by_contra hn;exact hc ⟨a,ha,v,hn⟩
   obtain ⟨s,rfl⟩:∃ s,t=s+1:=⟨t - 1,by omega⟩
   obtain ⟨a0,Qe,acj⟩:=AH β (hu s (by omega) (by omega))
   have hw :∃ w,(∃ a<s,jw β (u a) w∉d9 β u s)∧
       jw β w y∉d9 β u (s+1):=by
    by_cases p8:∃ a<s,jw β (u a) x∉d9 β u s
    · exact ⟨x,p8,Bl⟩
    · push_neg at p8
      refine ⟨u s+x,⟨a0,Qe,?_⟩,?_⟩
      · rw[map_add,Submodule.add_mem_iff_left _ (p8 a0 Qe)]
        exact acj
      · rw [map_add,Wg,
          Submodule.add_mem_iff_right _ (hc' s (by omega) y)]
        exact Bl
   obtain ⟨w,Gk,KM⟩:=hw
   set u':ℕ→(Fin R→F):=λi=>if i<s then u i else if i=s then w else y with pj
   have e1:∀ i<s,u' i=u i:=λi hi=>if_pos hi
   have e2:u' s=w:=by
    show (if s<s then u s else if s=s then w else y)=w
    rw[if_neg (Um s),if_pos rfl]
   have e3:u' (s+1)=y:=by
    show (if s+1<s then u (s+1) else if s+1=s then w else y)=y
    rw[if_neg (show ¬ (s+1<s) by omega),if_neg (show ¬ (s+1=s) by omega)]
   have hW:∀ k≤ s,d9 β u' k=d9 β u k:=λk hk=>
     DM β λi hi=>e1 i (by omega)
   have cT:d9 β u' (s+1)≤d9 β u (s+1):=by
    refine qH β λa b hab hb=>?_
    by_cases LR:b<s
    · rw[e1 a (by omega),e1 b LR]
      exact lH β u hab (by omega)
    · rw[show b=s by omega,e1 a (by omega),e2]
      exact hc' a (by omega) w
   refine ⟨u',λk C8 qV=>?_⟩
   by_cases CX:k<s
   · rw[hW k (by omega),hW (k+1) (by omega)]
     exact hu k C8 (by omega)
   · by_cases kW:k=s
     · rw[kW,hW s YJ]
       obtain ⟨a,ha,wZ⟩:=Gk
       intro heq
       apply wZ
       have hm:=lH β u' ha (show s<s+1 by omega)
       rw[e1 a ha,e2, ← heq]at hm
       exact hm
     · rw[show k=s+1 by omega]
       intro heq
       apply KM
       have hm:=lH β u' (show s<s+1 by omega) (show s+1<s+1+1 by omega)
       rw[e2,e3, ← heq]at hm
       exact cT hm
lemma u9 (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:gW β ⊤)
    {S:Submodule F (Fin M→F)} (hS:S≠⊤):∃ x y,jw β x y∉S:=by
 by_contra hc
 push_neg at hc
 apply hS
 apply top_unique
 unfold gW at hg
 rw[← hg,YQ]
 rintro _ ⟨x, -,y, -,rfl⟩
 exact hc x y
lemma E4 (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:gW β ⊤)
    (hM:1≤M):∃ u:ℕ→(Fin R→F),∃ t,kH β u t∧2≤t∧
      d9 β u t=⊤:=by
 have dY:(⊥:Submodule F (Fin M→F))≠⊤:=by
  intro h
  have cQ:(Y6 (⟨0,hM⟩:Fin M) (1:F):Fin M→F)∈
      (⊥:Submodule F (Fin M→F)):=by
   rw[h]
   exact XD
  rw[WL]at cQ;have:= congrFun cQ ⟨0,hM⟩;simp at this
 obtain ⟨x0,y0,h0⟩:=u9 β hg dY
 have step:∀ j,∃ u:ℕ→(Fin R→F),∃ t,kH β u t∧2≤t∧
     (d9 β u t=⊤∨j+2≤t):=by
  intro j
  induction j with
  | zero=>
    set u:ℕ→(Fin R→F):=λi=>if i=0 then x0 else y0 with hu
    refine ⟨u,2,λk C8 hk2=>?_,YJ,XS (by norm_num)⟩
    rw[show k=1 by omega,aaY]
    intro heq
    apply h0
    have hm:=lH β u (show 0<1 by norm_num) (show 1<1+1 by norm_num)
    have e0:u 0=x0:=if_pos rfl
    have e1:u 1=y0:=if_neg (by norm_num)
    rw[e0,e1, ← heq]at hm
    exact hm
  | succ j ih=>
    obtain ⟨u,t,hu,ht,hor⟩:=ih
    by_cases qy:d9 β u t=⊤
    · exact ⟨u,t,hu,ht,XC qy⟩
    · have hj:j+2≤t:=hor.resolve_left qy
      obtain ⟨x,y,Bl⟩:=u9 β hg qy
      obtain ⟨u',pj⟩:=K7 β ht hu Bl
      exact ⟨u',t+1,pj,by omega,XS (by omega)⟩
 obtain ⟨u,t,hu,ht,hor⟩:=step M
 rcases hor with h | h
 · exact ⟨u,t,hu,ht,h⟩
 · have:=xB β hu (by omega)
   omega
lemma K5 (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:gW β ⊤):
    kQ β≤M+1:=by
 rcases Ym M with hM | hM
 · subst hM
   have tB:gW β ⊥:=by unfold gW;apply Yo.2;intro w _;rw[Subsingleton.elim w 0];exact X9 _
   have:=w_ β (U:=⊥) (d:=0) (by simp) tB
   omega
 · obtain ⟨u,t,hu,ht,qy⟩:=E4 β hg hM
   set U:Submodule F (Fin R→F):=ZT F (ZF (λi:Fin t=>u i))
   have acK:∀ i<t,u i∈U:=λi hi=>
     Z6 ⟨⟨i,hi⟩,rfl⟩
   have hgU:gW β U:=by
    unfold gW;apply top_unique;rw[← qy];refine qH β λa b hab hb=>?_
    exact Z6 (ME β (acK a (by omega)) (acK b hb))
   have h1:=w_ β rfl hgU
   have h2:finrank F U≤Zy (Fin t):=
     finrank_range_le_card (λi:Fin t=>u i)
   have h3:=xB β hu (by omega)
   rw[Z3]at h2
   omega
end SimsBounds
section GrassLower
variable {F:Type*} [Field F] {n k:ℕ}
end GrassLower
section SubgroupCount
variable {G:Type*} [Group G]
end SubgroupCount
section Transport
variable {F V W:Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  {r1 r2:ℕ}
def ju (B:V→ₗ[F] V→ₗ[F] W) (U:Submodule F V):Prop:=
  ZT F {w | ∃ x∈U,∃ y∈U,w=B x y}=⊤
noncomputable def zB (B:V→ₗ[F] V→ₗ[F] W):ℕ:=
  sInf {d | ∃ U:Submodule F V,finrank F U=d∧ju B U}
noncomputable def g4 (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V) (bW:Basis (Fin r2) F W):
    Fin r2→Matrix (Fin r1) (Fin r1) F:=
  λk i j=>bW.repr (B (bV i) (bV j)) k
lemma equivFun_symm_single (b:Basis (Fin r1) F V) (i:Fin r1):
    b.equivFun.symm (Y6 i 1)=b i:=by
 rw[Basis.equivFun_symm_apply]
 simp[U8]
lemma C6 (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V)
    (bW:Basis (Fin r2) F W) (x y:Fin r1→F):
    jw (g4 B bV bW) x y=
      bW.equivFun (B (bV.equivFun.symm x) (bV.equivFun.symm y)):=by
 have h :jw (g4 B bV bW)=
     (B.compl₁₂ bV.equivFun.symm.toLinearMap bV.equivFun.symm.toLinearMap).compr₂
       bW.equivFun.toLinearMap:=by
  refine LinearMap.ext_basis (UG F (Fin r1)) (UG F (Fin r1)) λi j=>?_
  show jw (g4 B bV bW) (UG F (Fin r1) i) (UG F (Fin r1) j)=
    bW.equivFun (B (bV.equivFun.symm (UG F (Fin r1) i))
      (bV.equivFun.symm (UG F (Fin r1) j)))
  rw [Ov,Ov,equivFun_symm_single,equivFun_symm_single,
    aaT]
  funext k
  rw[aa5,Basis.equivFun_apply]
  rfl
 rw[h]
 rfl
lemma Ls (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) (bV:Basis (Fin r1) F V)
    (bW:Basis (Fin r2) F W) (k:Fin r2):kP (g4 B bV bW k):=by
 refine ⟨λi=>?_,λi j=>?_⟩
 · show bW.repr (B (bV i) (bV i)) k=0
   rw[hB,map_zero,Finsupp.zero_apply]
 · have h2:B (bV j) (bV i)= -B (bV i) (bV j):=by
     have:=hB (bV i+bV j);simp only[map_add,Wg,hB,zero_add,add_zero]at this;rw[eq_neg_iff_add_eq_zero]
     first
       | exact this
       | exact (add_comm _ _).trans this
   show bW.repr (B (bV j) (bV i)) k= -bW.repr (B (bV i) (bV j)) k
   rw[h2,map_neg,Finsupp.neg_apply]
lemma GI (bV:Basis (Fin r1) F V) (U:Submodule F V):
    (U.map bV.equivFun.toLinearMap).map bV.equivFun.symm.toLinearMap=U:=by
 rw[← Submodule.map_comp]
 convert Submodule.map_id U
 ext v
 simp
lemma nU (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V)
    (bW:Basis (Fin r2) F W) (U:Submodule F (Fin r1→F)):
    gW (g4 B bV bW) U↔ju B (U.map bV.equivFun.symm.toLinearMap):=by
 set U':=U.map bV.equivFun.symm.toLinearMap with Jw
 set S:Set W:={w | ∃ x∈U',∃ y∈U',w=B x y} with hS
 have hv:aaX (g4 B bV bW) U=bW.equivFun.toLinearMap '' S:=by
  ext w;constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    refine ⟨B (bV.equivFun.symm x) (bV.equivFun.symm y),
      ⟨_,Wl hx,_,Wl hy,rfl⟩,?_⟩
    exact (C6 B bV bW x y).symm
  · rintro ⟨_,⟨x',p8,y',JJ,rfl⟩,rfl⟩
    obtain ⟨x,hx,rfl⟩:=Xi.1 p8
    obtain ⟨y,hy,rfl⟩:=Xi.1 JJ
    exact ⟨x,hx,y,hy,(C6 B bV bW x y).symm⟩
 unfold gW ju
 rw[hv,Submodule.span_image]
 first
   | exact S7
   | rw[S7 (Rz _),LinearEquiv.ker,sup_bot_eq]
lemma KD (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V)
    (bW:Basis (Fin r2) F W):kQ (g4 B bV bW)=zB B:=by
 unfold kQ zB
 congr 1
 ext d
 constructor
 · rintro ⟨U,hU,hg⟩
   exact ⟨U.map bV.equivFun.symm.toLinearMap,by rw[VZ,hU],
     (nU B bV bW U).1 hg⟩
 · rintro ⟨U',Jw,hg⟩
   refine ⟨U'.map bV.equivFun.toLinearMap,by rw[VZ,Jw],?_⟩
   rw[nU,GI]
   exact hg
lemma x6 (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V)
    (bW:Basis (Fin r2) F W):gW (g4 B bV bW) ⊤↔ju B ⊤:=by
 rw[nU,Submodule.map_top,Rz]
end Transport
end OMA.SimsLite.Alt2
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section jM
variable {p:ℕ} {H:Type u} [Group H]
abbrev kS (p:ℕ) (H:Type u) [Group H] (K:Subgroup H):Subgroup (Abelianization H):=
  K.map ZH⊔(powMonoidHom p:Abelianization H→*Abelianization H).range
abbrev jM (p:ℕ) (H:Type u) [Group H] (K:Subgroup H):Type u:=
  Abelianization H⧸kS p H K
def Ac (p:ℕ) (H:Type u) [Group H] (K:Subgroup H):H→*jM p H K:=
  (ZG (kS p H K)).comp ZH
lemma j9 (K:Subgroup H):Zt (Ac p H K):=by intro x;obtain ⟨a,rfl⟩:=Z1 x;obtain ⟨g,hg⟩:=Z1 (a:H⧸commutator H);refine ⟨g,?_⟩;rw[← hg];rfl
lemma abH (K:Subgroup H) (x:jM p H K):x^p=1:=by obtain ⟨a,rfl⟩:=Z1 x;rw[← VE,Yc];exact ZO (Uj.mpr ⟨a,rfl⟩)
lemma B8 {K:Subgroup H} (h1:commutator H≤K) (h2:∀ g:H,g^p∈K):
    (Ac p H K).ker=K:=by
 have cT:(powMonoidHom p:Abelianization H→*Abelianization H).range≤
     K.map ZH:=by
  rintro _ ⟨a,rfl⟩
  obtain ⟨g,hg⟩:=Z1 (a:H⧸commutator H)
  refine Zp.mpr ⟨g^p,h2 g,?_⟩
  rw[map_pow]
  rw[← hg]
  rfl
 have hK:kS p H K=K.map ZH:=sup_eq_left.mpr cT
 rw [Ac, ← Rw,Yd,hK,UK,
   X4,sup_eq_left.mpr h1]
lemma Ku {K:Subgroup H} (h1:commutator H≤K) (h2:∀ g:H,g^p∈K):
    ZB (jM p H K)=K.index:=by
 have e:=YA
   (Xt (Ac p H K) (j9 K)).toEquiv
 rw[B8 h1 h2]at e
 exact e.symm
variable [hp:Fact p.Prime]
lemma QQ (K:Subgroup H) (x:Additive (jM p H K)):p•x =0:=by show ZC (ZK x^p)=ZC 1;rw[abH]
instance adN (K:Subgroup H):Module (ZMod p) (Additive (jM p H K)):=
  letI:NeZero p:=⟨hp.out.ne_zero⟩
  Vh (QQ K)
lemma jz (K:Subgroup H) (c:ZMod p) (x:Additive (jM p H K)):
    c•x = c.val•x:=by
 have:NeZero p:=⟨hp.out.ne_zero⟩
 conv_lhs=>rw[← PZ c]
 exact Ue (ZMod p) c.val x
lemma jo [Finite H] (K:Subgroup H):
    ZB (jM p H K)=p^WV (ZMod p) (Additive (jM p H K)):=by
 have:Finite (jM p H K):=Zl _ (j9 K)
 have:Finite (Additive (jM p H K)):=inferInstance
 have:Module.Free (ZMod p) (Additive (jM p H K)):=
   Tv (ZMod p) (Additive (jM p H K))
 have:Yy (ZMod p) (Additive (jM p H K)):=inferInstance
 have h:=YO (K:=ZMod p) (V:=Additive (jM p H K))
 rw[Xc]at h
 exact h
end jM
section Frame0
variable (p:ℕ) (G:Type u) [Group G]
abbrev VQ:Type u:=jM p G (cD p G)
abbrev WQ:Type u:=jM p (lcs G 1) ((pN p G).subgroupOf (lcs G 1))
def cI:G→*VQ p G:=Ac p G (cD p G)
def jA:lcs G 1→*WQ p G:=Ac p (lcs G 1) ((pN p G).subgroupOf (lcs G 1))
def cw {G:Type u} [Group G] (g h:G):lcs G 1:=⟨⁅g,h⁆,cE g h⟩
variable {p G}
lemma cV:Zt (cI p G):=j9 _
lemma lV:Zt (jA p G):=j9 _
lemma oK:commutator G≤ cD p G:=YB
lemma lW:
    commutator (lcs G 1)≤(pN p G).subgroupOf (lcs G 1):=by
 rw[Wb,YD]
 intro a _ b _
 rw[ZU]
 show ⁅(a:G),(b:G)⁆∈pN p G
 exact ez p (a9 (n:=1) a.2 (b:G))
lemma lZ (g:lcs G 1):g^p∈(pN p G).subgroupOf (lcs G 1):=by rw[ZU];have e:((g^p:lcs G 1):G)=(g:G)^p:=map_pow (lcs G 1).subtype g p;rw[e];exact ZO (ZD ⟨g,rfl⟩)
lemma EO:(cI p G).ker= cD p G:=
  B8 oK (gP p)
lemma EI:(jA p G).ker=(pN p G).subgroupOf (lcs G 1):=
  B8 lW lZ
lemma wL {g g':G}:cI p G g= cI p G g'↔g*g'⁻¹∈cD p G:=by rw[← RA, ← WA, ← YN, ← Zn,EO]
lemma D6 {a b:lcs G 1} (h:(a:G)*(b:G)⁻¹∈pN p G):
    jA p G a=jA p G b:=by
 have hk:a*b⁻¹∈(jA p G).ker :=by rw[EI,ZU];exact h
 rw[Zn,YN,WA,RA]at hk
 exact hk
lemma qv {a:lcs G 1} (h:(a:G)∈pN p G):jA p G a=1:=by rw[← Zn,EI,ZU];exact h
lemma y8:ZB (VQ p G)=(cD p G).index:=
  Ku oK (gP p)
lemma x9:ZB (WQ p G)=((pN p G).subgroupOf (lcs G 1)).index:=
  Ku lW lZ
noncomputable def o3 (v:VQ p G):G:=Function.surjInv cV v
lemma y4 (v:VQ p G):cI p G (o3 v)=v:=Function.surjInv_eq cV v
noncomputable def lQ (v w:VQ p G):WQ p G:=jA p G (cw (o3 v) (o3 w))
lemma o6 (g h:G):lQ (cI p G g) (cI p G h)=jA p G (cw g h):=by show jA p G (cw (o3 (cI p G g)) (o3 (cI p G h)))=jA p G (cw g h);apply D6;have hg:o3 (cI p G g)*g⁻¹∈cD p G:=wL.mp (y4 _);have hh:o3 (cI p G h)*h⁻¹∈cD p G:=wL.mp (y4 _);have e1:=xd p g (o3 (cI p G g)) (o3 (cI p G h)) hg;have e2:=Fd p g h (o3 (cI p G h)) hh;have e3:=Yz _ e1 e2;rw[Uq,inv_mul_cancel_left]at e3;exact e3
lemma MO (v v' w:VQ p G):lQ (v*v') w=lQ v w*lQ v' w:=by obtain ⟨g,rfl⟩:= cV v;obtain ⟨g',rfl⟩:= cV v';obtain ⟨h,rfl⟩:= cV w;have e:cI p G g*cI p G g'= cI p G (g*g'):=(YN _ _ _).symm;rw[e,o6,o6,o6, ← YN];apply D6;exact Fz p g g' h
lemma LL (v w w':VQ p G):lQ v (w*w')=lQ v w*lQ v w':=by obtain ⟨g,rfl⟩:= cV v;obtain ⟨h,rfl⟩:= cV w;obtain ⟨h',rfl⟩:= cV w';have e:cI p G h*cI p G h'= cI p G (h*h'):=(YN _ _ _).symm;rw[e,o6,o6,o6, ← YN];apply D6;exact D7 p g h h'
lemma abL (v:VQ p G):lQ v v=1:=by obtain ⟨g,rfl⟩:= cV v;have e:cw g g=1:=Zm (commutatorElement_self g);rw[o6,e,WO]
lemma Nu:
    ZA (ZF (λvw:VQ p G×VQ p G=>lQ vw.1 vw.2))=⊤:=by
  have h1:ZA (ZF (λxy:G×G=> ⁅xy.1,xy.2⁆))≤
      ((ZA (ZF (λvw:VQ p G×VQ p G=>lQ vw.1 vw.2))).comap
        (jA p G)).map (lcs G 1).subtype:=by
    rw[ZE]
    rintro _ ⟨⟨x,y⟩,rfl⟩
    refine Zp.mpr ⟨cw x y,?_,rfl⟩
    rw[Ze, ← o6]
    exact ZD ⟨(cI p G x,cI p G y),rfl⟩
  have h2:pN p G≤
      ((ZA (ZF (λvw:VQ p G×VQ p G=>lQ vw.1 vw.2))).comap
        (jA p G)).map (lcs G 1).subtype:=by
    intro n hn
    refine Zp.mpr ⟨⟨n,k9 p hn⟩,?_,rfl⟩
    rw[Ze,qv (a:=⟨n,k9 p hn⟩) hn]
    exact Yn _
  have h3:=(My (G:=G) p).trans (sup_le h1 h2)
  rw[Yo]
  intro w _
  obtain ⟨a,rfl⟩:=lV w
  obtain ⟨b,hb,hba⟩:=Zp.mp (h3 a.2)
  have e:b=a:=Zm hba
  rw[← e]
  exact hb
section Lin
variable [hp:Fact p.Prime]
noncomputable def l8 (v w:Additive (VQ p G)):Additive (WQ p G):=
  ZC (lQ (ZK v) (ZK w))
lemma y9 (v v' w:Additive (VQ p G)):
    l8 (v+v') w=l8 v w+l8 v' w:=by
 show ZC (lQ (ZK v*ZK v') (ZK w))=
   ZC (lQ (ZK v) (ZK w)*
     lQ (ZK v') (ZK w))
 rw[MO]
lemma wQ (v w w':Additive (VQ p G)):
    l8 v (w+w')=l8 v w+l8 v w':=by
 show ZC (lQ (ZK v) (ZK w*ZK w'))=
   ZC (lQ (ZK v) (ZK w)*
     lQ (ZK v) (ZK w'))
 rw[LL]
lemma Ho (c:ZMod p) (v w:Additive (VQ p G)):
    l8 (c•v) w= c•l8 v w:=by
 rw[jz,jz]
 exact map_nsmul (R4 (λv=>l8 v w) (λa b=>y9 a b w))
   c.val v
lemma Fe (c:ZMod p) (v w:Additive (VQ p G)):
    l8 v (c•w)= c•l8 v w:=by
 rw[jz,jz]
 exact map_nsmul (R4 (λw=>l8 v w) (λa b=>wQ v a b))
   c.val w
noncomputable def b9:
    Additive (VQ p G)→ₗ[ZMod p] Additive (VQ p G)→ₗ[ZMod p] Additive (WQ p G):=
  OO (ZMod p) l8 y9 Ho wQ
    Fe
lemma DG (v w:Additive (VQ p G)):
    b9 v w=ZC (lQ (ZK v) (ZK w)):=rfl
lemma uW (g h:G):
    b9 (ZC (cI p G g)) (ZC (cI p G h))=
      ZC (jA p G (cw g h)):=by
 rw[DG]
 exact congrArg ZC (o6 g h)
lemma Gh (v:Additive (VQ p G)):b9 v v=0:=by rw[DG,abL];rfl
lemma QN:
    ZT (ZMod p)
      (ZF (λvw:Additive (VQ p G)×Additive (VQ p G)=>b9 vw.1 vw.2))=⊤:=by
  let T:Submodule (ZMod p) (Additive (WQ p G)):=ZT (ZMod p)
    (ZF (λvw:Additive (VQ p G)×Additive (VQ p G)=>b9 vw.1 vw.2))
  let K :Subgroup (WQ p G):=
    { carrier :={w | ZC w∈T}
      mul_mem':=λ{a b} ha hb=>by have v8:ZC a∈T:=ha;have KI:ZC b∈T:=hb;exact PN T v8 KI
      one_mem':=by have h0:(0:Additive (WQ p G))∈T:=X9 T;exact h0
      inv_mem':=λ{a} ha=>by
        have v8:ZC a∈T:=ha;have h1: - ZC a∈T:=PO T v8
        exact h1 }
  have cT:ZA (ZF (λvw:VQ p G×VQ p G=>lQ vw.1 vw.2))≤K:=by
    rw[ZE];rintro _ ⟨⟨v,w⟩,rfl⟩
    show ZC (lQ v w)∈ZT (ZMod p)
      (ZF (λvw:Additive (VQ p G)×Additive (VQ p G)=>b9 vw.1 vw.2))
    exact Z6 ⟨(ZC v,ZC w),rfl⟩
  rw[Yo]
  intro x _
  have hx:ZK x∈K:= cT (by rw[Nu]; exact ZQ _)
  exact hx
noncomputable def r2 (p:ℕ) [Fact p.Prime] (G:Type u) [Group G]:ℕ:=
  WV (ZMod p) (Additive (WQ p G))
end Lin
end Frame0
section Frame
variable {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Group G] [Finite G]
lemma g5 {a b:ℕ} (hp2:2≤p) (h:p^a≤p^b):a≤b:=by
 by_contra hc;push_neg at hc;have h1:p^(b+1)≤p^a:=Zq (by omega) hc
 have h2:0<p^b:=Xj (RB _ (by omega))
 rw[X8]at h1;nlinarith
lemma Bd (hG:IsPGroup p G):ZB (VQ p G)=p^ZP G:=by rw[y8];exact o4 hG
lemma L7 (hG:IsPGroup p G):
    WV (ZMod p) (Additive (VQ p G))=ZP G:=by
 have h1:=jo (p:=p) (cD p G)
 rw[Bd hG]at h1
 exact (Zj hp.out.two_le h1).symm
lemma abN:ZB (WQ p G)=p^r2 p G:=
  jo _
lemma zo:ZB (lcs G 1)=ZB (pN p G)*p^r2 p G:=by
 have h1:=Zr ((pN p G).subgroupOf (lcs G 1));have h2:=YA (XO (k9 (G:=G) p)).toEquiv
 have h3:((pN p G).subgroupOf (lcs G 1)).index =p^r2 p G:=by rw[← abN (p:=p) (G:=G)];exact x9.symm
 rw[h3,h2]at h1;exact h1.symm
lemma Dr :
    (cD p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))).comap
      (ZG ((lcs G 2).subgroupOf (lcs G 1)))=(pN p G).subgroupOf (lcs G 1):=by
 have hKN:(lcs G 2).subgroupOf (lcs G 1)≤(pN p G).subgroupOf (lcs G 1):=by intro a ha;rw[ZU]at ha⊢;exact ez p ha
 apply le_antisymm
 · have h1:cD p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))≤
       ((pN p G).subgroupOf (lcs G 1)).map
         (ZG ((lcs G 2).subgroupOf (lcs G 1))):=by
     refine sup_le ?_ ?_
     · rw[ZE]
       rintro _ ⟨q,rfl⟩
       obtain ⟨a,rfl⟩:=YP ((lcs G 2).subgroupOf (lcs G 1)) q
       exact Zp.mpr ⟨a^p,lZ a,map_pow _ a p⟩
     · rw [Wb,YD]
       intro q1 _ q2 _
       obtain ⟨a,rfl⟩:=YP ((lcs G 2).subgroupOf (lcs G 1)) q1
       obtain ⟨b,rfl⟩:=YP ((lcs G 2).subgroupOf (lcs G 1)) q2
       refine Zp.mpr ⟨⁅a,b⁆,?_,Yf _ a b⟩
       exact lW
         (Zu (ZQ a) (ZQ b))
   refine (Subgroup.comap_mono h1).trans ?_
   rw[UK,Yd]
   exact sup_le YJ hKN
 · intro a ha
   rw[ZU]at ha
   have h2:pN p G≤((cD p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))).comap
       (ZG ((lcs G 2).subgroupOf (lcs G 1)))).map (lcs G 1).subtype:=by
    refine sup_le ?_ ?_
    · intro n hn
      have hn1:n∈lcs G 1:=bC (by norm_num) hn
      refine Zp.mpr ⟨⟨n,hn1⟩,?_,rfl⟩
      rw[Ze]
      have e:ZG ((lcs G 2).subgroupOf (lcs G 1)) ⟨n,hn1⟩=1:=by rw[Yh,Yc,ZU];exact hn
      rw[e]
      exact Yn _
    · rw[ZE]
      rintro _ ⟨g,rfl⟩
      refine Zp.mpr ⟨g^p,?_,map_pow (lcs G 1).subtype g p⟩
      rw[Ze,map_pow]
      exact gP p _
   obtain ⟨b,hb,hba⟩:=Zp.mp (h2 ha)
   have e:b=a:=Zm hba
   rw[← e]
   exact hb
lemma nP (hG:IsPGroup p G):
    ZP (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))=r2 p G:=by
 have hQ:IsPGroup p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1)):=
   (hG.to_subgroup (lcs G 1)).to_quotient _
 have h1:(cD p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))).index =
     p^ZP (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1)):= o4 hQ
 have h2:((pN p G).subgroupOf (lcs G 1)).index =p^r2 p G:=by rw[← x9,abN]
 rw [← Dr,Wz _
   (YP _),h1]at h2
 exact Zj hp.out.two_le h2
lemma abB (hG:IsPGroup p G):lcs G 1≤frattini G:=by rw[eD hG, ← dE (G:=G)];exact YB
lemma N5 (hG:IsPGroup p G) (H:Subgroup G):
    lcs G 1≤⁅H,H⁆⊔pN p G↔⁅H,H⁆⊔lcs G 2=lcs G 1:=by
 have Qt:⁅H,H⁆≤lcs G 1:=XI le_top le_top
 have h21:lcs G 2≤lcs G 1:=bC (by norm_num)
 constructor
 · intro h
   refine le_antisymm (sup_le Qt h21) ?_
   have hP:IsPGroup p (lcs G 1):=hG.to_subgroup (lcs G 1)
   have hS:lcs G 1≤((⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1)⊔
       frattini (lcs G 1)).map (lcs G 1).subtype:=by
    rw[eD hP]
    refine h.trans (sup_le ?_ (sup_le ?_ ?_))
    · intro x hx
      refine Zp.mpr ⟨⟨x,Qt hx⟩,ZL ?_,rfl⟩
      rw[ZU]
      exact ZL hx
    · intro x hx
      refine Zp.mpr ⟨⟨x,h21 hx⟩,ZL ?_,rfl⟩
      rw[ZU]
      exact ZO hx
    · rw [ZE]
      rintro _ ⟨g,rfl⟩
      exact Zp.mpr ⟨g^p,ZO (gP p g),
        map_pow (lcs G 1).subtype g p⟩
   have hL:(⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1)⊔frattini (lcs G 1)=⊤:=by rw[Yo];intro a _;obtain ⟨b,hb,hba⟩:=Zp.mp (hS a.2);have e:b=a:=Zm hba;rw[← e];exact hb
   have hLt:(⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1)=⊤:=by
    have h3:=e8
      (s :=(((⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1):Subgroup (lcs G 1)):
        Set (lcs G 1))) (by rw[Ur]; exact hL)
    rwa[Ur]at h3
   intro x hx
   have cQ:(⟨x,hx⟩:lcs G 1)∈(⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1):=by rw[hLt];exact ZQ _
   exact ZU.mp cQ
 · intro h
   calc lcs G 1=⁅H,H⁆⊔lcs G 2:=h.symm
     _≤⁅H,H⁆⊔pN p G:=Sa (ez p) _
lemma DB (T:Finset G):∃ x:ℕ→G,x '' ZJ T.card=(T:Set G):=by
 refine ⟨λi=>if h:i<T.card then ((T.equivFin.symm ⟨i,h⟩:T):G) else 1,?_⟩
 ext y;constructor
 · rintro ⟨i,hi,rfl⟩
   have gI:i<T.card:=hi
   dsimp only
   rw[dif_pos gI]
   exact (T.equivFin.symm ⟨i,gI⟩).2
 · intro hy
   have hj:=(T.equivFin ⟨y,hy⟩).2
   refine ⟨(T.equivFin ⟨y,hy⟩:ℕ),hj,?_⟩
   dsimp only
   rw[dif_pos hj,Fin.eta,UQ]
lemma nS (H:Subgroup G):
    ∃ x:ℕ→G,ZA (x '' ZJ (ZP H))=H:=by
 classical
 obtain ⟨T,Jt,hTg⟩:=S5 H
 have c_:(T.image Y4).card=ZP H:=by rw[XK T Subtype.val_injective,Jt]
 obtain ⟨x,hx⟩:=DB (T.image Y4)
 refine ⟨x,?_⟩
 rw[← c_,hx]
 apply le_antisymm
 · rw[ZE]
   intro y hy
   obtain ⟨z, -,rfl⟩:=X6.mp hy
   exact z.2
 · intro h hh
   have h1:ZA (T:Set H)≤
       (ZA ((T.image Y4:Finset G):Set G)).comap H.subtype:=by
    rw[ZE]
    intro z hz
    exact ZD (Yx.mpr (UB Y4 hz))
   have h2:(⟨h,hh⟩:H)∈ZA (T:Set H):=by rw[hTg];exact ZQ _
   exact h1 h2
lemma wB (v:ℕ→G) (t:ℕ):
    ZP (ZA (v '' ZJ t))≤t:=by
 classical
 have e:v '' ZJ t=(((ZR t).image v:Finset G):Set G):=by rw[SM,Finset.coe_range]
 rw[PL (congrArg ZA e)]
 exact (Subgroup.rank_closure_finset_le_card _).trans
   (Uv.trans (Xo t).le)
noncomputable def s1 (p:ℕ) (G:Type u) [Group G]:ℕ:=Yj p (lcs G 1).index
noncomputable def kD (p:ℕ) (G:Type u) [Group G] [Finite G]:ℕ:=
  s1 p G - ZP G
lemma o7 (hG:IsPGroup p G):(lcs G 1).index =p^s1 p G:=by
 obtain ⟨n,hn⟩:=IsPGroup.iff_card.mp hG
 have hd:(lcs G 1).index∣p^n:=by rw[← hn];exact Subgroup.index_dvd_card (lcs G 1)
 obtain ⟨k, -,hk⟩:=(Yw hp.out).mp hd;rw[s1,hk,Nat.log_pow hp.out.one_lt]
lemma aaO (hG:IsPGroup p G):ZP G≤ s1 p G:=by
 have hd:(frattini G).index∣(lcs G 1).index:=Subgroup.index_dvd_of_le (abB hG);have hi:(frattini G).index =p^ZP G:=lK hG;rw[hi,o7 hG]at hd
 exact g5 hp.out.two_le
   (Nat.le_of_dvd (Xj (RB _ hp.out.ne_zero)) hd)
lemma qG (hG:IsPGroup p G):
    (lcs G 1).index =p^(ZP G+kD p G):=by
 rw[o7 hG,kD,VL (aaO hG)]
end Frame
end OMA.SimsLite
namespace OMA.SimsLite.Alt2
open Module
universe u
section Bridge
variable {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Group G]
def NL (H:Subgroup G):AddSubgroup (Additive (VQ p G)) where
  carrier :={x | ∃ h∈H,ZC (cI p G h)=x}
  add_mem':=by rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩;exact ⟨a*b,H.mul_mem ha hb,by rw[YN]; rfl⟩
  zero_mem':=⟨1,H.one_mem,by rw[WO]; rfl⟩
  neg_mem':=by rintro _ ⟨a,ha,rfl⟩;exact ⟨a⁻¹,H.inv_mem ha,by rw[WA]; rfl⟩
def abw (K:Subgroup G):AddSubgroup (Additive (WQ p G)) where
  carrier :={w | ∃ a:lcs G 1,(a:G)∈K∧ZC (jA p G a)=w}
  add_mem':=by rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩;exact ⟨a*b,K.mul_mem ha hb,by rw[YN]; rfl⟩
  zero_mem':=⟨1,K.one_mem,by rw[WO]; rfl⟩
  neg_mem':=by rintro _ ⟨a,ha,rfl⟩;exact ⟨a⁻¹,K.inv_mem ha,by rw[WA]; rfl⟩
def aci (U:Submodule (ZMod p) (Additive (VQ p G))):Subgroup G where
  carrier :={g | ZC (cI p G g)∈U}
  mul_mem':=by intro a b ha hb;show ZC (cI p G (a*b))∈U;rw[YN];exact U.add_mem ha hb
  one_mem':=by show ZC (cI p G 1)∈U;rw[WO];exact U.zero_mem
  inv_mem':=by intro a ha;show ZC (cI p G a⁻¹)∈U;rw[WA];exact U.neg_mem ha
def aeR (S:Submodule (ZMod p) (Additive (WQ p G))):Subgroup G where
  carrier :={g | ∃ hg:g∈lcs G 1,ZC (jA p G ⟨g,hg⟩)∈S}
  mul_mem':=by rintro a b ⟨ha,hSa⟩ ⟨hb,hSb⟩;refine ⟨(lcs G 1).mul_mem ha hb,?_⟩;show ZC (jA p G (⟨a,ha⟩*⟨b,hb⟩))∈S;rw[YN];exact S.add_mem hSa hSb
  one_mem':=by refine ⟨(lcs G 1).one_mem,?_⟩;show ZC (jA p G 1)∈S;rw[WO];exact S.zero_mem
  inv_mem':=by rintro a ⟨ha,hSa⟩;refine ⟨(lcs G 1).inv_mem ha,?_⟩;show ZC (jA p G (⟨a,ha⟩⁻¹))∈S;rw[WA];exact S.neg_mem hSa
lemma zz {k:ℕ} (u:Fin k→G)
    (dC:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
      lcs G 2):
    ju (b9 (p:=p) (G:=G))
      (ZT (ZMod p) (ZF (λi=>ZC (cI p G (u i))))):=by
  set U:=ZT (ZMod p) (ZF (λi=>ZC (cI p G (u i))))
  set S:=ZT (ZMod p) {w | ∃ x∈U,∃ y∈U,w=b9 (p:=p) (G:=G) x y}
  have hHU:ZA (ZF u)≤aci U:=by rw[ZE];rintro _ ⟨i,rfl⟩;exact Z6 ⟨i,rfl⟩
  have cT:⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2≤
      aeR S:=by
   refine sup_le ?_ ?_
   · rw [YD]
     intro g hg h hh
     refine ⟨cE g h,?_⟩
     show ZC (jA p G (cw g h))∈S
     rw[← uW]
     exact Z6 ⟨ZC (cI p G g),hHU hg,
       ZC (cI p G h),hHU hh,rfl⟩
   · intro g hg
     have hg1:g∈lcs G 1:=(ez p).trans (k9 p) hg
     refine ⟨hg1,?_⟩
     rw[qv (a:=⟨g,hg1⟩) (ez p hg)]
     exact S.zero_mem
  show S=⊤
  rw[Yo]
  intro w _
  obtain ⟨a,ha⟩:=lV (p:=p) (G:=G) (ZK w)
  obtain ⟨h,hS⟩:= cT (dC a.2)
  have e:w=ZC (jA p G a):=by rw[ha];rfl
  rw[e]
  exact hS
lemma zV [Finite G] (hG:IsPGroup p G) {d:ℕ}
    (v:Fin d→ Additive (VQ p G))
    (hU:ju (b9 (p:=p) (G:=G)) (ZT (ZMod p) (ZF v))):
    bD G≤d:=by
 set U:=ZT (ZMod p) (ZF v)
 set x:Fin d→G:=λi=>o3 (ZK (v i))
 set H:=ZA (ZF x)
 set K:=⁅H,H⁆⊔pN p G
 have hUP:U≤Tx p (NL (p:=p) H):=by rw[YQ];rintro _ ⟨i,rfl⟩;refine ⟨x i,ZD ⟨i,rfl⟩,?_⟩;show ZC (cI p G (o3 (ZK (v i))))=v i;rw[y4];rfl
 have hT:(⊤:Submodule (ZMod p) (Additive (WQ p G)))≤
     Tx p (abw (p:=p) K):=by
  unfold ju at hU
  rw[← hU,YQ]
  rintro _ ⟨a,ha,b,hb,rfl⟩
  have v8:a∈NL (p:=p) H:=hUP ha
  have KI:b∈NL (p:=p) H:=hUP hb
  obtain ⟨g,hg,rfl⟩:=v8
  obtain ⟨h,hh,rfl⟩:=KI
  exact ⟨cw g h,ZL (Zu hg hh),
    (uW g h).symm⟩
 have dC:lcs G 1≤K:=by
  intro g hg
  have hw:ZC (jA p G ⟨g,hg⟩)∈abw (p:=p) K:=
    hT XD
  obtain ⟨a,haK,heq⟩:=hw;have aey:jA p G a=jA p G ⟨g,hg⟩:= congrArg ZK heq
  have hk:(⟨g,hg⟩*a⁻¹:lcs G 1)∈(jA p G).ker :=by rw[Zn,YN,WA, ← aey,mul_inv_cancel]
  rw[EI,ZU]at hk;have kW:g*(a:G)⁻¹∈pN p G:=hk;have e:g=g*(a:G)⁻¹*a:=by group
  rw[e];exact K.mul_mem (ZO kW) haK
 apply Wj
 exact ⟨x,((N5 hG H).1 dC).ge⟩
lemma t5:ju (b9 (p:=p) (G:=G)) ⊤:=by
 have e :ZF (λvw:Additive (VQ p G)×Additive (VQ p G)=>b9 vw.1 vw.2)=
     {w | ∃ x∈(⊤:Submodule (ZMod p) (Additive (VQ p G))),
       ∃ y∈(⊤:Submodule (ZMod p) (Additive (VQ p G))),w=b9 (p:=p) (G:=G) x y}:=by
   ext w
   constructor
   · rintro ⟨⟨x,y⟩,rfl⟩
     exact ⟨x,XD,y,XD,rfl⟩
   · rintro ⟨x, -,y, -,rfl⟩
     exact ⟨(x,y),rfl⟩
 have h:=QN (p:=p) (G:=G);rw[e]at h;exact h
lemma K4 [Finite G] (U:Submodule (ZMod p) (Additive (VQ p G))):
    ∃ v:Fin (finrank (ZMod p) U)→ Additive (VQ p G),ZT (ZMod p) (ZF v)=U:=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Finite U:=inferInstance
 have:Yy (ZMod p) U:=inferInstance
 let B:=Wa (ZMod p) U rfl
 refine ⟨λi=> (B i:Additive (VQ p G)),?_⟩
 have h:= congrArg (OM U.subtype) B.span_eq
 rw[PI,Se, ← Wi]at h
 exact h
lemma w6 [Finite G] (hG:IsPGroup p G):
    zB (b9 (p:=p) (G:=G))=bD G:=by
 apply le_antisymm
 · have dY:{k | ∃ u:Fin k→G,
       lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
         lcs G 2}.Nonempty:=by
     let e:Fin (ZB G)→G:=(WI G).symm
     have he:ZF e=Rh:=TJ _
     refine ⟨ZB G,e,?_⟩
     rw[he,WJ]
     exact Wr
   obtain ⟨u,hu⟩:=Ww dY
   have hg:=zz (p:=p) u hu
   have h1:zB (b9 (p:=p) (G:=G))≤finrank (ZMod p)
       (ZT (ZMod p) (ZF (λi=>ZC (cI p G (u i))))):=
     Wj ⟨_,rfl,hg⟩
   have h2:finrank (ZMod p)
       (ZT (ZMod p) (ZF (λi=>ZC (cI p G (u i)))))≤
       Zy (Fin (bD G)):=
     finrank_range_le_card (λi=>ZC (cI p G (u i)))
   rw[Z3]at h2
   exact h1.trans h2
 · have qy:ju (b9 (p:=p) (G:=G)) ⊤:=t5
   have dY:{d | ∃ U:Submodule (ZMod p) (Additive (VQ p G)),finrank (ZMod p) U=d∧
       ju (b9 (p:=p) (G:=G)) U}.Nonempty:=⟨_,⊤,rfl,qy⟩
   obtain ⟨U,hU,hg⟩:=Ww dY
   obtain ⟨v,hv⟩:=K4 (p:=p) U
   rw[← hv]at hg
   have:=zV hG v hg
   exact this.trans hU.le
lemma sW [Finite G] (hG:IsPGroup p G) {r1 r2:ℕ}
    (bV:Basis (Fin r1) (ZMod p) (Additive (VQ p G)))
    (bW:Basis (Fin r2) (ZMod p) (Additive (WQ p G))):
    (∀ k,kP (g4 (b9 (p:=p) (G:=G)) bV bW k))∧
      gW (g4 (b9 (p:=p) (G:=G)) bV bW) ⊤∧
      kQ (g4 (b9 (p:=p) (G:=G)) bV bW)=bD G:=by
 refine ⟨Ls _ (λx =>Gh (p:=p) (G:=G) x) bV bW,?_,?_⟩
 · rw[x6]
   exact t5
 · rw[KD,w6 hG]
lemma A3 [Finite G] (hG:IsPGroup p G):
    ∃ β:Fin (r2 p G)→Matrix (Fin (ZP G)) (Fin (ZP G)) (ZMod p),
      (∀ k,kP (β k))∧gW β ⊤∧kQ β=bD G:=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yy (ZMod p) (Additive (VQ p G)):=inferInstance
 have:Finite (WQ p G):=Zl _ lV
 have:Finite (Additive (WQ p G)):=inferInstance
 have:Yy (ZMod p) (Additive (WQ p G)):=inferInstance
 let bV:=Wa (ZMod p) (Additive (VQ p G)) (L7 (p:=p) (G:=G) hG)
 let bW:=Wa (ZMod p) (Additive (WQ p G)) (rfl:finrank (ZMod p)
   (Additive (WQ p G))=r2 p G)
 exact ⟨_,sW hG bV bW⟩
lemma JL [Finite G] (hG:IsPGroup p G):
    bD G≤ r2 p G+1∧r2 p G≤(bD G).choose 2∧bD G≤ZP G:=by
 obtain ⟨β,hA,hg,hs⟩:=A3 hG
 refine ⟨?_,?_,?_⟩
 · rw[← hs]
   exact K5 β hg
 · rw[← hs]
   exact AO β hA hg
 · rw[← hs]
   exact QO β hg
end Bridge
end OMA.SimsLite.Alt2
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section BrCount
lemma Km {α β:Type*} [Finite β] (S:Set α) (f:α→β) (M:ℕ)
    (hM:∀ b,(S∩f ⁻¹' {b}).ncard≤M):S.ncard≤ZB β *M:=by
 classical
 have:=SF β
 rcases S.finite_or_infinite with hS | hS
 · rw [Set.ncard_eq_toFinset_card S hS,
     W9 (f:= f) (t:=Za) (by intro x _; simp)]
   calc ∑ b : β,(hS.toFinset.filter (λa=>f a=b)).card≤∑ _b:β,M:=by
         refine Z7 λb _=>?_
         have h1:((hS.toFinset.filter (λa=>f a=b):Finset α):Set α)=
             S∩f ⁻¹' {b}:=by
           ext a
           simp
         rw[← Xw,h1];exact hM b
     _=ZB β *M:=by simp
 · rw[hS.ncard]
   exact Z4 _
lemma j5 {α β:Type*} (S:Set α) (f:α→β) (M:ℕ)
    (hM:∀ b,(S∩f ⁻¹' {b}).ncard≤M):S.ncard≤(f '' S).ncard*M:=by
 classical
 rcases S.finite_or_infinite with hS | hS
 · rw [Set.ncard_eq_toFinset_card S hS,Finset.card_eq_sum_card_image f hS.toFinset]
   have rG:(f '' S).ncard=(hS.toFinset.image f).card:=by rw[← Xw,SM,Set.Finite.coe_toFinset]
   rw[rG]
   calc ∑ b ∈ hS.toFinset.image f,(hS.toFinset.filter (λa=>f a=b)).card
       ≤ ∑ _b ∈hS.toFinset.image f,M:=by
         refine Z7 λb _=>?_
         have h1:((hS.toFinset.filter (λa=>f a=b):Finset α):Set α)=
             S∩f ⁻¹' {b}:=by
           ext a
           simp
         rw[← Xw,h1];exact hM b
     _=(hS.toFinset.image f).card*M:=by simp
 · rw[hS.ncard]
   exact Z4 _
lemma jg {α β:Type*} [Finite β] (S:Set α) (f:α→β)
    (hf:WT f S):S.ncard≤ZB β:=by
 have h:=YL (t:=(Rh:Set β)) f
   (λ_ _=>Set.mem_univ _) hf
 rwa[Set.ncard_univ]at h
lemma i7 {p a b:ℕ} (hp:1<p) (h:p^a≤p^b):a≤b:=by
 by_contra hc;push_neg at hc;have h1:p^(b+1)≤p^a:=Zq (by omega) hc
 have h2:0<p^b:=Xj (RB _ (by omega))
 rw[X8]at h1;nlinarith
lemma v9 {p n a c:ℕ} (hp:p.Prime) (ha:a∣p^n) (hc:c∣p^n)
    (hac:a∣c) (dY:a≠c):p*a≤ c:=by
 obtain ⟨i, -,rfl⟩:=(Yw hp).1 ha
 obtain ⟨j, -,rfl⟩:=(Yw hp).1 hc
 have hij:i≤j:=(WS hp.one_lt).1 hac
 have aam:i≠j:=λh=>dY (by rw[h])
 rw[← Vf]
 exact Zq hp.pos (by omega)
lemma Lk {M N:Type*} [Group M] [Group N] [Finite M] {p s b:ℕ} (hp:p.Prime)
    (f:M→*N) (hM:ZB M=p^s) (hb:p^b≤ZB f.range):
    ZB f.ker≤p^(s - b):=by
 have h1:ZB f.ker*ZB f.range=p^s:=by have e:=YA (QuotientGroup.quotientKerEquivRange f).toEquiv;rw[← e, ← hM];exact Zr f.ker
 obtain ⟨k, -,hk⟩:=(Yw hp).1 (⟨_,h1.symm⟩:ZB f.ker∣p^s)
 obtain ⟨j, -,hj⟩:=(Yw hp).1
   (⟨ZB f.ker,by rw[mul_comm]; exact h1.symm⟩:ZB f.range∣p^s)
 rw[hk,hj, ← XX]at h1
 have hkj:k+j=s:=Zj hp.two_le h1
 rw[hj]at hb
 have hbj:b≤j:=i7 hp.one_lt hb
 rw[hk]
 exact Zq hp.pos (by omega)
end BrCount
section BrSub
variable {L:Type*} [CommGroup L]
lemma tA [Finite L] (H K:Subgroup L):
    ZB ↥(H⊔K)≤ZB H*ZB K:=by
 rw[← W3]
 refine YW
   (λq:H×K=> (⟨(q.1:L)*q.2,VO q.1.2 q.2.2⟩:↥(H⊔K))) ?_
 rintro ⟨x,hx⟩
 obtain ⟨y,hy,z,hz,rfl⟩:=P6.mp hx
 exact ⟨(⟨y,hy⟩,⟨z,hz⟩),rfl⟩
end BrSub
section BrSubCount
lemma p7 {L:Type*} [Group L] [Finite L]:
    {H:Subgroup L | ZB H=1}.ncard≤1:=by
  have gG:{H:Subgroup L | ZB H=1}⊆{⊥}:=by intro H hH;exact Subgroup.eq_bot_of_card_eq H hH
  calc _≤({⊥}:Set (Subgroup L)).ncard:=YY gG (Set.finite_singleton _)
    _=1:= OP _
lemma pJ {L:Type*} [Group L] [Finite L] {p e b:ℕ} (hp:p.Prime)
    (hL:ZB L=p^e) (hb:e<b):{H:Subgroup L | ZB H=p^b}.ncard=0:=by
  have he:{H:Subgroup L | ZB H=p^b}= ∅ :=by ext H;simp only[UO,UN,iff_false];intro hH;have h:=YI H;rw[hH,hL]at h;have:=(WS hp.one_lt).1 h;omega
  rw[he,XH]
lemma BH {p:ℕ} (hp:p.Prime) (e:ℕ):
    ∀ (L:Type u) [CommGroup L] [Finite L],ZB L=p^e→∀ b:ℕ,
      {H:Subgroup L | ZB H=p^b}.ncard≤p^(b*(e+1 - b)):=by
  haveI:=Fact.mk hp
  induction e with
  | zero=>
    intro L _ _ hL b
    rcases Ym b with rfl | hb
    · simpa using p7 (L:=L)
    · rw[pJ hp hL hb]
      exact Z4 _
  | succ e ih=>
    intro L _ _ hL b
    rcases Ym b with rfl | Gb
    · simpa using p7 (L:=L)
    rcases XZ (e+1) b with hbe | hbe
    · rw[pJ hp hL hbe]
      exact Z4 _
    obtain ⟨c,rfl⟩:∃ c,b= c+1:=⟨b - 1,by omega⟩
    obtain ⟨d,rfl⟩:∃ d,e= c+d:=⟨e - c,by omega⟩
    classical
    haveI:Finite (Subgroup L):=
      YM (λH:Subgroup L=> (H:Set L)) WR
    obtain ⟨M,hM⟩:=Sylow.exists_subgroup_card_pow_prime p
      (show p^(c+d)∣ZB L by rw[hL]; exact pow_dvd_pow p (Xb _))
    haveI:Finite (Subgroup M):=
      YM (λH:Subgroup M=> (H:Set M)) WR
    have hMi:M.index =p:=by have h:=Zr M;rw[hM,hL,X8]at h;exact Xp (Y8 hp.pos _) h
    have aei:M≠⊤:=by intro h;rw[h,Subgroup.index_top]at hMi;exact hp.one_lt.ne hMi
    obtain ⟨t,htM⟩:∃ t,t∉M:=by by_contra dY;push_neg at dY;exact aei (Yo.2 λx _=>dY x)
    set S1:={H:Subgroup L | ZB H=p^(c+1)∧H≤M} with N8
    set S2:={H:Subgroup L | ZB H=p^(c+1)∧¬ H≤M} with QD
    have oC:{H:Subgroup L | ZB H=p^(c+1)}=S1∪S2:=by ext H;simp only[N8,QD,Set.mem_union,UO];tauto
    have h1:S1.ncard≤p^((c+1)*(c+d+1 - (c+1))):=by
     refine W0 ?_ (ih M hM (c+1));refine YL (λH=>H.subgroupOf M) ?_ ?_ (Zb _)
     · rintro H ⟨hH,NZ⟩
       show ZB (H.subgroupOf M)=p^(c+1)
       rw[← hH]
       exact YA (XO NZ).toEquiv
     · rintro H ⟨-,NZ⟩ H' ⟨-,ae8⟩ he
       have:=RH.1 he
       rwa[inf_of_le_left NZ,inf_of_le_left ae8]at this
    have aaj:∀ H∈S2,ZB ↥(M⊓H)=p^c:=by
     rintro H ⟨hH,NZ⟩;have xP:M.relIndex H∣p:=hMi▸Subgroup.relIndex_dvd_index_of_normal (H:=M) (K:=H);have dY:M.relIndex H≠1:=λh1=>NZ (Subgroup.relIndex_eq_one.1 h1)
     have nV:M.relIndex H=p:=((Nat.dvd_prime hp).1 xP).resolve_left dY;have l9:=Zr (M⊓H);have vQ:=SX (inf_le_right:M⊓H≤H);rw[Subgroup.inf_relIndex_right (H:=M) (K:=H),nV]at vQ;have hc3:=Zr H;rw[hH]at hc3;rw[← vQ,hL]at l9;have hi:H.index≠0:=Te
     have e1:(ZB ↥(M⊓H)*p)*H.index =(p^c*p)*H.index:=by rw[← X8,hc3,hL, ← l9];ring
     have e2:=YS (Xj hi) e1;exact YS hp.pos e2
    have nW:∀ H∈S2,∃ y,y∈H∧t⁻¹*y∈M:=by
     rintro H ⟨hH,NZ⟩;have cT:M≤H⊔M:=YB;have dY:M≠H⊔M:=λh=>NZ (Wr.trans h.symm.le)
     have ae3:ZB M≠ZB ↥(H⊔M):=λh=>
       dY (Yb cT h.symm.le)
     have hp1:=v9 hp (n:= c+d+1)
       (by rw[← hL]; exact YI _)
       (by rw[← hL]; exact YI _) (W2 cT) ae3
     have qy:H⊔M=⊤:=by refine Yb le_top ?_;rw[Yv,hL,X8, ← hM,mul_comm];exact hp1
     have ht:t∈H⊔M:=by rw[qy];exact ZQ t
     obtain ⟨y,hy,z,hz,hyz⟩:=P6.1 ht;refine ⟨y,hy,?_⟩
     have e:t⁻¹*y=z⁻¹:=by rw[← hyz];group
     rw[e];exact inv_mem hz
    let ch:Subgroup L→ L:=λH=>PS (λy=>y∈H∧t⁻¹*y∈M)
    have hch:∀ H∈S2,ch H∈H∧t⁻¹*ch H∈M:=λH hH=>
      RI (nW H hH)
    let f:Subgroup L→ Subgroup M:=λH=> (M⊓H).subgroupOf M
    have oD :∀ a:Subgroup M,(S2∩f ⁻¹' {a}).ncard≤p^d:=by
     intro a;rcases (S2∩f ⁻¹' {a}).eq_empty_or_nonempty with he | ⟨H0,hH0,ae1⟩
     · rw[he,XH]
       exact Z4 _
     obtain ⟨K,hK⟩:∃ K:Subgroup L,K=M⊓H0:=⟨_,rfl⟩
     have hKc:ZB K=p^c:=by rw[hK];exact aaj H0 hH0
     have hKM:K≤M:=by rw[hK];exact inf_le_left
     have hfK:∀ H∈S2∩f ⁻¹' {a},M⊓H=K:=by
      rintro H ⟨-,hHa⟩;have e:f H= f H0:=(show f H=a from hHa).trans (show f H0=a from ae1).symm
      have e2:=RH.1 e;rw[inf_of_le_left inf_le_left,inf_of_le_left inf_le_left]at e2;rw[hK];exact e2
     have N4:ZB ↥(M.map (ZG K))=p^d:=by
      have e:=Subgroup.relIndex_ker (K:=M) (f:=ZG K);rw[Yd]at e;have vQ:=SX hKM;rw[e,hMi]at vQ;have l9:=Zr K;rw[hKc, ← vQ,hL]at l9
      have h3:p^c*(ZB ↥(M.map (ZG K))*p)=p^c*(p^d*p):=by rw[l9];ring
      exact YS hp.pos (Xp (Y8 hp.pos c) h3)
     let Φ:Subgroup L→ L⧸K:=λH=> ((t⁻¹*ch H:L):L⧸K)
     have oY:∀ H∈S2∩f ⁻¹' {a},
         Φ H∈((M.map (ZG K):Subgroup (L⧸K)):Set (L⧸K)):=by
      intro H hH
      exact Zp.2 ⟨t⁻¹*ch H,(hch H hH.1).2,rfl⟩
     have eW:WT Φ (S2∩f ⁻¹' {a}):=by
      intro H hH H' hH' hΦ;obtain ⟨hy1, -⟩:=hch H hH.1;obtain ⟨aeC,aeK⟩:=hch H' hH'.1;have adx:ZB H=p^(c+1):=hH.1.1;have Z_:ZB H'=p^(c+1):=hH'.1.1
      have hKH:K≤H:=by rw[← hfK H hH];exact inf_le_right
      have aeF:K≤H':=by rw[← hfK H' hH'];exact inf_le_right
      have hq:(ch H)⁻¹*ch H'∈K:=by
       have h0:=W5.1 hΦ;have e:(t⁻¹*ch H)⁻¹*(t⁻¹*ch H')=(ch H)⁻¹*ch H':=by group
       rwa[e]at h0
      have hcH:ch H'∈H:=by
       have e:ch H'= ch H*((ch H)⁻¹*ch H'):=by group
       rw[e];exact mul_mem hy1 (hKH hq)
      have ad6:ch H'∉K:=by
       intro hc;have hcM:ch H'∈M:=hKM hc;apply htM;have e:t= ch H'*(t⁻¹*ch H')⁻¹:=by group
       rw[e];exact mul_mem hcM (inv_mem aeK)
      obtain ⟨J,hJ⟩:∃ J:Subgroup L,J=K⊔YZ (ch H'):=⟨_,rfl⟩
      have hJH:J≤H:=by rw[hJ];exact sup_le hKH (Ut.2 hcH)
      have ae9:J≤H':=by rw[hJ];exact sup_le aeF (Ut.2 aeC)
      have hKJ:K≤J:=by rw[hJ];exact Wr
      have afa:ZB K≠ZB J:=by intro h;have h':=Yb hKJ h.symm.le;apply ad6;rw[h',hJ];exact ZO (Xl _)
      have hpJ:=v9 hp (n:= c+d+1)
        (by rw[← hL]; exact YI _)
        (by rw[← hL]; exact YI _) (W2 hKJ) afa
      have aew:J=H':=by refine Yb ae9 ?_;rw[Z_,X8, ← hKc,mul_comm];exact hpJ
      have aez:H'≤H:=by rw[← aew];exact hJH
      exact (Yb aez (by rw[adx,Z_])).symm
     calc (S2∩f ⁻¹' {a}).ncard
         ≤ ((M.map (ZG K):Subgroup (L⧸K)):Set (L⧸K)).ncard:=
           YL Φ oY eW (Zb _)
       _=p^d:=by rw[← WB]; exact N4
    have rG:(f '' S2).ncard≤p^(c*(c+d+1 - c)):=by refine W0 (YY ?_ (Zb _)) (ih M hM c);rintro _ ⟨H,hH,rfl⟩;show ZB ((M⊓H).subgroupOf M)=p^c;rw[← aaj H hH];exact YA (XO inf_le_left).toEquiv
    have h2:S2.ncard≤(f '' S2).ncard*p^d:=j5 S2 f _ oD
    have e1:c+d+1 - (c+1)=d:=by omega
    have e2:c+d+1 - c=d+1:=by omega
    have e3:c+d+1+1 - (c+1)=d+1:=by omega
    rw[e1]at h1
    rw[e2]at rG
    rw[e3,oC]
    calc (S1 ∪S2).ncard≤S1.ncard+S2.ncard:=SG _ _
      _ ≤ p^((c+1)*d)+p^(c*(d+1))*p^d:=
          Nat.add_le_add h1 (h2.trans (Zi _ rG))
      _ ≤ p ^(c*d+ c+d)+p^(c*d+ c+d):=by
          refine Nat.add_le_add (Zq hp.pos ?_) (VG ?_)
          · rw[add_mul,W6]
            omega
          · rw[← XX]
            congr 1<;>ring
      _=2*p^(c*d+ c+d):=by ring
      _≤p*p^(c*d+ c+d):=Zi _ hp.two_le
      _=p^((c+1)*(d+1)):=by rw[← Vf];congr 1;ring
end BrSubCount
section BrProp42
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
lemma Er {X:Type*} [Finite X] (T:Set X) (x0:X) (kV:x0∈T) (s:ℕ):
    {κ:Fin s→X | ∀ k,κ k∈T}.ncard≤T.ncard^s:=by
  classical
  let F:(Fin s→X)→(Fin s→T):=λκ k=>if h:κ k∈T then ⟨κ k,h⟩ else ⟨x0,kV⟩
  have eW:WT F {κ:Fin s→X | ∀ k,κ k∈T}:=by
    intro κ hκ κ' hκ' he;funext k;have C8:κ k∈T:=hκ k;have hk2:κ' k∈T:=hκ' k;have e:= congrArg Y4 (congrFun he k)
    have e1:((F κ k:T):X)=κ k:=by
     show ((if h:κ k∈T then (⟨κ k,h⟩:T) else ⟨x0,kV⟩:T):X)=κ k
     rw[dif_pos C8]
    have e2:((F κ' k:T):X)=κ' k:=by
     show ((if h:κ' k∈T then (⟨κ' k,h⟩:T) else ⟨x0,kV⟩:T):X)=κ' k
     rw[dif_pos hk2]
    rw[← e1, ← e2];exact e
  calc _≤ZB (Fin s→T):=jg _ F eW
    _=T.ncard^s:=by rw[Xx,Xv,WB]
lemma A8 [Finite L2] [Finite L3] {p s3 n b:ℕ} (hp:p.Prime)
    (jQ:ZB L3=p^s3) (hb:b≤ s3) (y:Fin n→ L2)
    (hy:ZA (ZF y)=⊤):
    {φ:L2→*L3 | ZB φ.range≤p^b}.ncard≤p^(b*(n+s3+1 - b)):=by
  classical
  haveI:=Fact.mk hp
  haveI:Finite (Subgroup L3):=
    YM (λH:Subgroup L3=> (H:Set L3)) WR
  set S:={φ:L2→*L3 | ZB φ.range≤p^b} with abe
  have hext:∀ φ∈S,∃ K:Subgroup L3,ZB K=p^b∧φ.range≤K:=by
   intro φ hφ;have hφ':ZB φ.range≤p^b:=hφ
   obtain ⟨k, -,hk⟩:=(Yw hp).1
     (show ZB φ.range∣p^s3 by rw[← jQ]; exact YI _)
   rw[hk]at hφ';have hkb:k≤b:=i7 hp.one_lt hφ'
   exact Sylow.exists_subgroup_card_pow_prime_le p
     (show p^b∣ZB L3 by rw[jQ]; exact pow_dvd_pow p hb) φ.range hk hkb
  let f:(L2→*L3)→ Subgroup L3:=λφ=>
    PS (λK:Subgroup L3=>ZB K=p^b∧φ.range≤K)
  have hf:∀ φ∈S,ZB (f φ)=p^b∧φ.range≤f φ:=λφ hφ=>
    RI (hext φ hφ)
  have hM:∀ K:Subgroup L3,(S∩f ⁻¹' {K}).ncard≤(p^b)^n:=by
   intro K;rcases (S∩f ⁻¹' {K}).eq_empty_or_nonempty with he | ⟨φ0,hφ0S,hφ0K⟩
   · rw[he,XH]
     exact Z4 _
   · have hK:ZB K=p^b:=by have h0:=(hf φ0 hφ0S).1;rwa[show f φ0=K from hφ0K]at h0
     have cQ:∀ φ∈S∩f ⁻¹' {K},∀ i,φ (y i)∈K:=by rintro φ ⟨hφS,hφK⟩ i;have hφK':f φ=K:=hφK;rw[← hφK'];exact (hf φ hφS).2 ⟨y i,rfl⟩
     let F:(L2→*L3)→(Fin n→K):=λφ i=>
       if h:φ (y i)∈K then ⟨φ (y i),h⟩ else 1
     have eW:WT F (S∩f ⁻¹' {K}):=by
      intro φ hφ ψ hψ afu;apply XU hy;rintro _ ⟨i,rfl⟩;have h1:= congrFun afu i
      have h2:((F φ i:K):L3)=φ (y i):=by
       show ((if h:φ (y i)∈K then (⟨φ (y i),h⟩:K) else 1:K):L3)=φ (y i)
       rw[dif_pos (cQ φ hφ i)]
      have h3:((F ψ i:K):L3)=ψ (y i):=by
       show ((if h:ψ (y i)∈K then (⟨ψ (y i),h⟩:K) else 1:K):L3)=ψ (y i)
       rw[dif_pos (cQ ψ hψ i)]
      rw[← h2, ← h3,h1]
     calc (S∩f ⁻¹' {K}).ncard≤ZB (Fin n→K):=jg _ F eW
       _=ZB K^n:=by rw[Xx,Xv]
       _=(p^b)^n:=by rw[hK]
  have rG:(f '' S).ncard≤p^(b*(s3+1 - b)):=by refine W0 (YY ?_ (Zb _)) (BH hp s3 L3 jQ b);rintro _ ⟨φ,hφ,rfl⟩;exact (hf φ hφ).1
  calc S.ncard≤(f '' S).ncard*(p^b)^n:=j5 S f _ hM
    _≤p^(b*(s3+1 - b))*(p^b)^n:=Zi _ rG
    _ =p^(b*(n+s3+1 - b)):=by
      rw[← WP, ← XX];congr 1;obtain ⟨d,rfl⟩:∃ d,s3=b+d:=⟨s3 - b,by omega⟩
      rw[show b+d+1 - b=d+1 by omega,show n+(b+d)+1 - b=n+d+1 by omega]
      ring
lemma abP [Finite L2] [Finite L3] {p s3 n b:ℕ} (hp:p.Prime)
    (jQ:ZB L3=p^s3) (hb:b≤ s3) (y:Fin n→ L2)
    (hy:ZA (ZF y)=⊤) (s:ℕ):
    {κ :Fin s→(L2→*L3) | ∀ k,ZB (κ k).range≤p^b}.ncard≤
      p^(s*(b*(n+s3+1 - b))):=by
  haveI:Finite (L2→*L3):=
    YM (λf:L2→*L3=> (f:L2→ L3)) Y0
  have h1:(1:L2→*L3)∈{φ:L2→*L3 | ZB φ.range≤p^b}:=by show ZB (1:L2→*L3).range≤p^b;rw[MonoidHom.range_one,VA];exact Nat.one_le_pow _ _ hp.pos
  calc _ ≤{φ:L2→*L3 | ZB φ.range≤p^b}.ncard^s:=
        Er {φ:L2→*L3 | ZB φ.range≤p^b} 1 h1 s
    _ ≤ (p^(b*(n+s3+1 - b)))^s:=
        XT (A8 hp jQ hb y hy) s
    _=p^(s*(b*(n+s3+1 - b))):=by rw[← WP,mul_comm]
end BrProp42
section BrBracket
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
abbrev g9 (β:L1→*L1→*L2):Prop:=∀ x,β x x =1
abbrev f7 (β1:L1→*L1→*L2) (β2:L2→*L1→*L3):Prop:=
  ∀ x y z,β2 (β1 x y) z*β2 (β1 y z) x*β2 (β1 z x) y=1
lemma iQ {β:L1→*L1→*L2} (hA:g9 β) (x y:L1):β y x =(β x y)⁻¹:=by have h:=hA (x*y);simp only[YN,XE,hA x,hA y,W6,Ud]at h;exact TD h
lemma n8 (β:L1→*L1→*L2) (x y:L1) (n:ℕ):
    β (x^n) y=(β x y)^n:=by
 have h:=map_pow (β.flip y) x n
 simpa[YH] using h
lemma Kt (C:Subgroup L1) {β1 β1':L1→*L1→*L2} {β2 β2':L2→*L1→*L3}
    (hA:g9 β1) (CZ:g9 β1') (hJ:f7 β1 β2) (hJ':f7 β1' β2')
    (d6:ZA {w | ∃ u∈C,∃ v∈C,β1 u v=w}=⊤)
    (h1:∀ x,∀ u∈C,β1 x u=β1' x u) (h2:∀ z,∀ u∈C,β2 z u=β2' z u):
    β2=β2':=by
  have key:∀ w∈{w | ∃ u∈C,∃ v∈C,β1 u v=w},β2 w=β2' w:=by
    rintro _ ⟨u,hu,v,hv,rfl⟩;ext x;have e1:=hJ u v x;have e2:=hJ' u v x
    have a1:β1 v x =β1' v x:=by rw[iQ hA x v,iQ CZ x v,h1 x v hv]
    have a2:β2 (β1 v x) u=β2' (β1' v x) u:=by rw[a1,h2 _ u hu]
    have a3:β2 (β1 x u) v=β2' (β1' x u) v:=by rw[h1 x u hu,h2 _ v hv]
    have a4:β1' u v=β1 u v:=(h1 u v hv).symm;rw[a2,a3]at e1;rw[a4]at e2;exact Wd (Wd (e1.trans e2.symm))
  exact XU d6 key
lemma IQ (C:Subgroup L1) {κ:L2→*L1→*L3} {β β0:L1→*L1→*L2}
    {β2 β20:L2→*L1→*L3} (hA:g9 β) (C5:g9 β0) (hJ:f7 β β2)
    (hJ0:f7 β0 β20) (d6:ZA {w | ∃ u∈C,∃ v∈C,β u v=w}=⊤)
    (hκ:∀ z,∀ u∈C,β2 z u=κ z u) (hκ0:∀ z,∀ u∈C,β20 z u=κ z u)
    (QG:∀ x,∀ u∈C,β x u=β0 x u) {h:L1} (hh:h∈C) (x y:L1):
    κ (β x y) h=κ (β0 x y) h:=by
  have h22:β2=β20:=Kt C hA C5 hJ hJ0 d6 QG
    (λz u hu=> (hκ z u hu).trans (hκ0 z u hu).symm)
  have e1:=hJ x y h
  have e2:=hJ0 x y h
  have b1:β y h=β0 y h:=QG y h hh
  have b2:β h x =β0 h x:=by rw[iQ hA x h,iQ C5 x h,QG x h hh]
  rw[b1,b2,h22]at e1
  rw[← hκ _ h hh, ← hκ0 _ h hh,h22]
  exact Wd (Wd (e1.trans e2.symm))
lemma MG {ι:Type*} {g:ι→ L1} (hg:ZA (ZF g)=⊤)
    {Cidx:Set ι} {β β':L1→*L1→*L2} (hA:g9 β) (CZ:g9 β')
    (Pc:Finset (ι×ι)) (B6:∀ i,∀ j∈Cidx,i=j∨(i,j)∈Pc∨(j,i)∈Pc)
    (hP:∀ q∈Pc,β (g q.1) (g q.2)=β' (g q.1) (g q.2)):
    ∀ x,∀ u∈ZA (g '' Cidx),β x u=β' x u:=by
 have d6:∀ j∈Cidx,β.flip (g j)=β'.flip (g j):=by
  intro j hj;apply XU hg;rintro _ ⟨i,rfl⟩;simp only[YH];rcases B6 i j hj with rfl | h | h
  · exact (hA _).trans (CZ _).symm
  · exact hP _ h
  · rw[iQ hA (g j) (g i),iQ CZ (g j) (g i),hP _ h]
 intro x u hu
 have cT:ZA (g '' Cidx)≤(β x).eqLocus (β' x):=by
  rw[ZE];rintro _ ⟨j,hj,rfl⟩;show β x (g j)=β' x (g j);have:= congrArg (λφ:L1→*L2=>φ x) (d6 j hj)
  simpa[YH] using this
 exact cT hu
lemma J8 {ι:Type*} {g:ι→ L1} (hg:ZA (ZF g)=⊤)
    {Cidx:Set ι} {β β':L1→*L1→*L2} (hA:g9 β) (CZ:g9 β')
    (Po:Finset (ι×ι))
    (Cz:∀ i j,i∉Cidx→j∉Cidx→i=j∨(i,j)∈Po∨(j,i)∈Po)
    (hC:∀ x,∀ u∈ZA (g '' Cidx),β x u=β' x u)
    (FJ:∀ q∈Po,β (g q.1) (g q.2)=β' (g q.1) (g q.2)):β=β':=by
 have hgi:∀ i,β (g i)=β' (g i):=by
  intro i;apply XU hg;rintro _ ⟨j,rfl⟩;by_cases hj:j∈Cidx
  · exact hC _ _ (ZD ⟨j,hj,rfl⟩)
  · by_cases hi:i∈Cidx
    · rw [iQ hA (g j) (g i),iQ CZ (g j) (g i),
        hC _ _ (ZD ⟨i,hi,rfl⟩)]
    · rcases Cz i j hi hj with rfl | h | h
      · exact (hA _).trans (CZ _).symm
      · exact FJ _ h
      · rw[iQ hA (g j) (g i),iQ CZ (g j) (g i),FJ _ h]
 apply XU hg
 rintro _ ⟨i,rfl⟩
 exact hgi i
lemma QX {L:Type*} [Group L] {K:Subgroup L} {x:L} [Decidable (x∈K)]
    (h:x∈K):((if hp:x∈K then (⟨x,hp⟩:K) else 1:K):L)=x:=by
  rw[dif_pos h]
lemma M5 [Finite L2] {ι:Type*} [DecidableEq ι] (g:ι→ L1)
    (hg:ZA (ZF g)=⊤) (Cidx:Set ι) (κ:L2→*L1→*L3) {h:L1}
    (hh:h∈ZA (g '' Cidx)) (Pc Po D:Finset (ι×ι))
    (B6:∀ i,∀ j∈Cidx,i=j∨(i,j)∈Pc∨(j,i)∈Pc)
    (Cz:∀ i j,i∉Cidx→j∉Cidx→i=j∨(i,j)∈Po∨(j,i)∈Po)
    (v:ι×ι→ L2):
    {β1 : L1→*L1→*L2 | g9 β1∧
        ZA {w | ∃ u∈ZA (g '' Cidx),
          ∃ u'∈ZA (g '' Cidx),β1 u u'=w}=⊤∧
        (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈ZA (g '' Cidx),β2 z u=κ z u)∧
          f7 β1 β2)∧
        ∀ q∈D,β1 (g q.1) (g q.2)=v q}.ncard≤
      ZB L2^(Pc \ D).card*ZB (κ.flip h).ker^Po.card:=by
  classical
  set C:=ZA (g '' Cidx) with acT
  set S :={β1:L1→*L1→*L2 | g9 β1∧
        ZA {w | ∃ u∈C,∃ u'∈C,β1 u u'=w}=⊤∧
        (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈C,β2 z u=κ z u)∧f7 β1 β2)∧
        ∀ q∈D,β1 (g q.1) (g q.2)=v q} with abe
  let fc:(L1→*L1→*L2)→(↥(Pc \ D)→ L2):=λβ q=>β (g q.1.1) (g q.1.2)
  have oD : ∀ a,(S∩fc ⁻¹' {a}).ncard≤ZB (κ.flip h).ker^Po.card:=by
   intro a;rcases (S∩fc ⁻¹' {a}).eq_empty_or_nonempty with he | ⟨β0,hβ0S,hβ0a⟩
   · rw[he,XH]
     exact Z4 _
   · obtain ⟨C5, -,⟨β20,hκ0,hJ0⟩,hD0⟩:=hβ0S
     have hβ0a':fc β0=a:=hβ0a
     have JX:∀ β∈S∩fc ⁻¹' {a},∀ x,∀ u∈C,β x u=β0 x u:=by
      rintro β ⟨⟨hA, -, -,hD⟩,hβa⟩;have hβa':fc β=a:=hβa;apply MG hg hA C5 Pc B6;intro q hq;by_cases hqD:q∈D
      · rw[hD q hqD,hD0 q hqD]
      · have hq':q∈Pc \ D:=X7.2 ⟨hq,hqD⟩
        exact congrFun (hβa'.trans hβ0a'.symm) ⟨q,hq'⟩
     have kB:∀ β∈S∩fc ⁻¹' {a},∀ x y,
         β x y/β0 x y∈(κ.flip h).ker :=by
      intro β hβ x y
      obtain ⟨⟨hA,d6,⟨β2,hκ,hJ⟩, -⟩, -⟩:=id hβ
      rw [Zn,map_div,YH,YH,
        IQ C hA C5 hJ hJ0 d6 hκ hκ0 (JX β hβ) hh x y,div_self']
     let F:(L1→*L1→*L2)→(↥Po→(κ.flip h).ker):=λβ q=>
       if hq:β (g q.1.1) (g q.1.2)/β0 (g q.1.1) (g q.1.2)∈(κ.flip h).ker then
         ⟨_,hq⟩ else 1
     have hv:∀ β∈S∩fc ⁻¹' {a},∀ q:↥Po,((F β q:(κ.flip h).ker):L2)=
         β (g q.1.1) (g q.1.2)/β0 (g q.1.1) (g q.1.2):=by
      intro β hβ q
      exact QX (kB β hβ _ _)
     have eW:WT F (S∩fc ⁻¹' {a}):=by
      intro β hβ β' hβ' hF
      have hpo:∀ q∈Po,β (g q.1) (g q.2)=β' (g q.1) (g q.2):=by intro q hq;have e:= congrArg Y4 (congrFun hF ⟨q,hq⟩);rw[hv β hβ ⟨q,hq⟩,hv β' hβ' ⟨q,hq⟩]at e;exact div_left_inj.mp e
      obtain ⟨⟨hA, -⟩, -⟩:=id hβ;obtain ⟨⟨CZ, -⟩, -⟩:=id hβ'
      exact J8 hg hA CZ Po Cz
        (λx u hu=> (JX β hβ x u hu).trans (JX β' hβ' x u hu).symm) hpo
     calc (S∩fc ⁻¹' {a}).ncard≤ZB (↥Po→(κ.flip h).ker):=
           jg _ F eW
       _=ZB (κ.flip h).ker^Po.card:=by rw[Xx,YF (α:=↥Po),Wf]
  calc S.ncard≤ZB (↥(Pc \ D)→ L2)*ZB (κ.flip h).ker^Po.card:=
        Km S fc _ oD
    _=ZB L2^(Pc \ D).card*ZB (κ.flip h).ker^Po.card:=by rw[Xx,YF (α:=↥(Pc \ D)),Wf]
lemma abo [Finite L2] {ι:Type*} [DecidableEq ι] {p s2 b:ℕ} (hp:p.Prime)
    (lU:ZB L2=p^s2) (g:ι→ L1)
    (hg:ZA (ZF g)=⊤) (Cidx:Set ι) (κ:L2→*L1→*L3) {h:L1}
    (hh:h∈ZA (g '' Cidx)) (hb:p^b≤ZB (κ.flip h).range)
    (Pc Po D:Finset (ι×ι))
    (B6:∀ i,∀ j∈Cidx,i=j∨(i,j)∈Pc∨(j,i)∈Pc)
    (Cz:∀ i j,i∉Cidx→j∉Cidx→i=j∨(i,j)∈Po∨(j,i)∈Po)
    (v:ι×ι→ L2):
    {β1 : L1→*L1→*L2 | g9 β1∧
        ZA {w | ∃ u∈ZA (g '' Cidx),
          ∃ u'∈ZA (g '' Cidx),β1 u u'=w}=⊤∧
        (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈ZA (g '' Cidx),β2 z u=κ z u)∧
          f7 β1 β2)∧
        ∀ q∈D,β1 (g q.1) (g q.2)=v q}.ncard≤
      p^(s2*(Pc \ D).card+(s2 - b)*Po.card):=by
  refine W0 (M5 g hg Cidx κ hh Pc Po D B6 Cz v) ?_
  rw[lU,XX,WP,WP]
  exact Vm _ (XT (Lk hp _ lU hb) _)
lemma v6 (s:ℕ):∀ r :ℕ,
    ((ZR r×ˢ ZR r).filter (λq:ℕ×ℕ=>q.1<q.2∧s≤q.1)).card=
      (r - s).choose 2
  | 0=>by simp
  | r + 1 =>by
    classical
    have oC:(ZR (r+1)×ˢ ZR (r+1)).filter
          (λq:ℕ×ℕ=>q.1<q.2∧s≤q.1)=
        (ZR r×ˢ ZR r).filter (λq:ℕ×ℕ=>q.1<q.2∧s≤q.1)∪
          (P7 s r).image (λi=> (i,r)):=by
      ext ⟨i,j⟩
      simp only[ZI,XL,Zz,Finset.mem_union,
        X6,Oe,SK.injEq]
      constructor
      · rintro ⟨⟨hi,hj⟩,hij,hsi⟩
        by_cases ko:j< r
        · exact XC ⟨⟨by omega,ko⟩,hij,hsi⟩
        · exact XS ⟨i,⟨hsi,by omega⟩,rfl,by omega⟩
      · rintro (⟨⟨hi,hj⟩,hij,hsi⟩ | ⟨a,⟨hsa,har⟩,rfl,rfl⟩)
        · exact ⟨⟨by omega,by omega⟩,hij,hsi⟩
        · exact ⟨⟨by omega,by omega⟩,har,hsa⟩
    have wM:Disjoint ((ZR r×ˢ ZR r).filter
        (λq:ℕ×ℕ=>q.1<q.2∧s≤q.1)) ((P7 s r).image (λi=> (i,r))):=by
      rw[U3]
      rintro ⟨i,j⟩ h1 h2
      simp only[ZI,XL,Zz,X6,
        Oe,SK.injEq]at h1 h2
      obtain ⟨a, -, -,hj⟩:=h2
      omega
    have eW:Zv (λi:ℕ=> (i,r)):=λa b h=> (SK.inj h).1
    have hu:=Finset.card_union_add_card_inter
      ((ZR r×ˢ ZR r).filter (λq:ℕ×ℕ=>q.1<q.2∧s≤q.1))
      ((P7 s r).image (λi=> (i,r)))
    rw[Finset.disjoint_iff_inter_eq_empty.1 wM,OL,add_zero]at hu;rw[oC,hu,v6 s r,XK _ eW,Nat.card_Ico];rcases XZ r s with h | h
    · rw[show r - s=0 by omega,show r+1 - s=0 by omega,SY]
    · rw [show r+1 - s=(r - s)+1 by omega,U9,TP,
        Nat.add_comm]
lemma j_ (r s:ℕ):
    ((Za:Finset (Fin r×Fin r)).filter
      (λq=>q.1<q.2∧¬ (q.1:ℕ)<s)).card=(r - s).choose 2:=by
  classical
  rw[← v6 s r]
  have eW:Zv (λq:Fin r×Fin r=> ((q.1:ℕ),(q.2:ℕ))):=by intro q1 q2 h;simp only[SK.injEq]at h;exact Vv (YU h.1) (YU h.2)
  rw[← XK _ eW]
  congr 1
  ext ⟨i,j⟩
  simp only[X6,ZI,Zd,true_and,XL,
    Zz,SK.injEq]
  constructor
  · rintro ⟨q,⟨h1,h2⟩,rfl,rfl⟩
    exact ⟨⟨q.1.2,q.2.2⟩,h1,not_lt.1 h2⟩
  · rintro ⟨⟨hi,hj⟩,hij,hsi⟩
    exact ⟨(⟨i,hi⟩,⟨j,hj⟩),⟨hij,not_lt.2 hsi⟩,rfl,rfl⟩
lemma ML [Finite L2] {p r s s2 b:ℕ} (hp:p.Prime)
    (lU:ZB L2=p^s2) (g:Fin r→ L1)
    (hg:ZA (ZF g)=⊤) (κ:L2→*L1→*L3) {h:L1}
    (hh:h∈ZA (g '' {j | (j:ℕ)<s}))
    (hb:p^b≤ZB (κ.flip h).range) (D:Finset (Fin r×Fin r))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s) (v:Fin r×Fin r→ L2):
    {β1 : L1→*L1→*L2 | g9 β1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β1 u u'=w}=⊤∧
        (∃ β2:L2→*L1→*L3,
          (∀ z,∀ u∈ZA (g '' {j | (j:ℕ)<s}),β2 z u=κ z u)∧
          f7 β1 β2)∧
        ∀ q∈D,β1 (g q.1) (g q.2)=v q}.ncard≤
      p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
  classical
  set T:=(Za:Finset (Fin r×Fin r)).filter (λq=>q.1<q.2) with sw
  set Pc:=T.filter (λq=> (q.1:ℕ)<s) with Dz
  set Po:=T.filter (λq=> ¬ (q.1:ℕ)<s) with JO
  have B6:∀ i,∀ j∈{j:Fin r | (j:ℕ)<s},i=j∨(i,j)∈Pc∨(j,i)∈Pc:=by
    intro i j hj;have m_:(j:ℕ)<s:=hj;rcases UA i j with hij | hij | hij
    · refine XS (XC ?_)
      rw[Dz,sw,ZI,ZI]
      exact ⟨⟨Zd _,hij⟩,Nat.lt_trans (show (i:ℕ)<j from hij) m_⟩
    · exact XC hij
    · refine XS (XS ?_)
      rw[Dz,sw,ZI,ZI]
      exact ⟨⟨Zd _,hij⟩,m_⟩
  have Cz:∀ i j,i∉{j:Fin r | (j:ℕ)<s}→j∉{j:Fin r | (j:ℕ)<s}→
      i=j∨(i,j)∈Po∨(j,i)∈Po:=by
    intro i j hi hj
    have gI:¬ (i:ℕ)<s:=hi
    have m_:¬ (j:ℕ)<s:=hj
    rcases UA i j with hij | hij | hij
    · refine XS (XC ?_)
      rw[JO,sw,ZI,ZI]
      exact ⟨⟨Zd _,hij⟩,gI⟩
    · exact XC hij
    · refine XS (XS ?_)
      rw[JO,sw,ZI,ZI]
      exact ⟨⟨Zd _,hij⟩,m_⟩
  have main:=abo hp lU g hg {j:Fin r | (j:ℕ)<s} κ hh hb Pc Po D B6 Cz v
  refine W0 main (Zq hp.pos ?_)
  have Jt:T.card=r.choose 2:=by have h0:=j_ r 0;rw[Uh]at h0;rw[← h0,sw];congr 1;ext q;simp
  have hT:Pc.card+Po.card=r.choose 2:=by rw[Dz,JO,U4,Jt]
  have FJ:Po.card=(r - s).choose 2:=by rw[← j_ r s,JO,sw];congr 1;ext q;simp
  have abb:D⊆Pc:=by intro q hq;rw[Dz,sw,ZI,ZI];exact ⟨⟨Zd _,(hD q hq).1⟩,(hD q hq).2⟩
  have hsd:(Pc \ D).card+D.card=Pc.card:=Xd abb
  have w8:ZB (κ.flip h).range≤ZB L2:=
    YW _ (κ.flip h).rangeRestrict_surjective
  have LR:b≤ s2:=i7 hp.one_lt (hb.trans (w8.trans lU.le))
  have key:∀ a o b c:ℕ,(b+ c)*a+ c* o≤(a+ o)*(b+ c) - o*b:=by
   intro a o b c;have e:(a+ o)*(b+ c)= o*b+((b+ c)*a+ c* o):=by ring
   rw[e,Yk]
  have e1:r.choose 2 - D.card=(Pc \ D).card+Po.card:=by omega
  rw[e1, ← FJ]
  obtain ⟨c,hc⟩:∃ c,s2=b+ c:=⟨s2 - b,by omega⟩
  rw[hc,Yk]
  exact key _ _ _ _
lemma ac5 [Finite L1] [Finite L2] [Finite L3] {p r s s2 s3 n b:ℕ} (hp:p.Prime)
    (kF:s≤ r) (lU:ZB L2=p^s2) (jQ:ZB L3=p^s3) (y:Fin n→ L2)
    (hy:ZA (ZF y)=⊤) (g:Fin r→ L1)
    (hg:ZA (ZF g)=⊤) (D:Finset (Fin r×Fin r))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s) (v:Fin r×Fin r→ L2):
    {β : (L1→*L1→*L2)×(L2→*L1→*L3) | g9 β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f7 β.1 β.2∧
        (∀ j:Fin r,(j:ℕ)<s→ZB (β.2.flip (g j)).range≤p^b)∧
        (∃ h∈ZA (g '' {j | (j:ℕ)<s}),p^b≤ZB (β.2.flip h).range)∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}.ncard≤
      p ^(s*(b*(n+s3+1 - b)))*
        p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
  classical
  haveI:Finite (L2→*L3):=
    YM (λf:L2→*L3=> (f:L2→ L3)) Y0
  haveI:Finite (L1→*L2):=
    YM (λf:L1→*L2=> (f:L1→ L2)) Y0
  haveI:Finite (L1→*L1→*L2):=
    YM (λf:L1→*L1→*L2=> (f:L1→(L1→*L2))) Y0
  set C:=ZA (g '' {j | (j:ℕ)<s}) with acT
  let c:Fin s→ L1:=λk=>g (Rm kF k)
  set BR :={β:(L1→*L1→*L2)×(L2→*L1→*L3) | g9 β.1∧
        ZA {w | ∃ u∈C,∃ u'∈C,β.1 u u'=w}=⊤∧
        f7 β.1 β.2∧
        (∀ j:Fin r,(j:ℕ)<s→ZB (β.2.flip (g j)).range≤p^b)∧
        (∃ h∈C,p^b≤ZB (β.2.flip h).range)∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q} with hBR
  rcases BR.eq_empty_or_nonempty with hBe | ⟨β1,hβ1⟩
  · rw[hBe,XH]
    exact Z4 _
  have aeN:b≤ s3:=by
   obtain ⟨-, -, -, -,⟨h1, -,uZ⟩, -⟩:=id hβ1
   have hr :ZB (β1.2.flip h1).range≤ZB L3:=
     SZ (H:=(β1.2.flip h1).range)
   exact i7 hp.one_lt (uZ.trans (hr.trans jQ.le))
  let ρ:(L1→*L1→*L2)×(L2→*L1→*L3)→(Fin s→(L2→*L3)):=
    λβ k=>β.2.flip (c k)
  have rG:(ρ '' BR).ncard≤p^(s*(b*(n+s3+1 - b))):=by
   refine W0 (YY ?_ (Zb _))
     (abP hp jQ aeN y hy s (b:=b))
   rintro _ ⟨β,hβ,rfl⟩ k;obtain ⟨-, -, -,afs, -⟩:=id hβ;exact afs (Rm kF k) (by simp)
  have oD : ∀ a,(BR∩ρ ⁻¹' {a}).ncard≤
      p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
   intro a
   rcases (BR∩ρ ⁻¹' {a}).eq_empty_or_nonempty with he | ⟨β0,hβ0,hβ0a⟩
   · rw[he,XH]
     exact Z4 _
   · obtain ⟨-, -, -, -,⟨h0,hh0,Gb⟩, -⟩:=id hβ0
     have hβ0a':ρ β0=a:=hβ0a
     have hsl:∀ β∈BR∩ρ ⁻¹' {a},∀ z,∀ u∈C,β.2 z u=β0.2 z u:=by
      rintro β ⟨-,hβa⟩ z u hu;have hβa':ρ β=a:=hβa
      have d6:∀ j:Fin r,(j:ℕ)<s→β.2.flip (g j)=β0.2.flip (g j):=by intro j hj;have e:= congrFun (hβa'.trans hβ0a'.symm) ⟨(j:ℕ),hj⟩;change β.2.flip (c ⟨(j:ℕ),hj⟩)=β0.2.flip (c ⟨(j:ℕ),hj⟩) at e;have e2:c ⟨(j:ℕ),hj⟩=g j:= congrArg g (YU rfl);rw[e2]at e;exact e
      have cT:C≤(β.2 z).eqLocus (β0.2 z):=by
       rw[acT,ZE];rintro _ ⟨j,hj,rfl⟩;show β.2 z (g j)=β0.2 z (g j);have:= congrArg (λφ:L2→*L3=>φ z) (d6 j hj)
       simpa[YH] using this
      exact cT hu
     let S43:Set (L1→*L1→*L2):={β1 | g9 β1∧
       ZA {w | ∃ u∈C,∃ u'∈C,β1 u u'=w}=⊤∧
       (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈C,β2 z u=β0.2 z u)∧f7 β1 β2)∧
       ∀ q∈D,β1 (g q.1) (g q.2)=v q}
     have oY:∀ β∈BR∩ρ ⁻¹' {a},Vd β∈S43:=by intro β hβ;obtain ⟨⟨hA,d6,hJ, -, -,hDv⟩, -⟩:=id hβ;exact ⟨hA,d6,⟨β.2,hsl β hβ,hJ⟩,hDv⟩
     have eW:WT Vd (BR∩ρ ⁻¹' {a}):=by
      intro β hβ β' hβ' h1;obtain ⟨⟨hA,d6,hJ, -⟩, -⟩:=id hβ;obtain ⟨⟨CZ, -,hJ', -⟩, -⟩:=id hβ';have n5:β.1=β'.1:=h1
      have h2:β.2=β'.2:=Kt C hA CZ hJ hJ' d6 (λx u _=>by rw[n5])
        (λz u hu=> (hsl β hβ z u hu).trans (hsl β' hβ' z u hu).symm)
      exact Vv n5 h2
     calc (BR∩ρ ⁻¹' {a}).ncard≤S43.ncard:=
           YL Vd oY eW (Zb _)
       _≤_:=ML hp lU g hg β0.2 hh0 Gb D hD v
  calc BR.ncard≤(ρ '' BR).ncard*p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=
        j5 BR ρ _ oD
    _ ≤ p ^(s*(b*(n+s3+1 - b)))*
          p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=
        Zi _ rG
end BrBracket
section BrBreadth
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
noncomputable def jv (p:ℕ) (κ:L2→*L1→*L3) (C:Subgroup L1):ℕ:=
  sSup {k | ∃ u∈C,p^k≤ZB (κ.flip u).range}
lemma t8 [Finite L3] (p:ℕ) (κ:L2→*L1→*L3) (C:Subgroup L1):
    {k | ∃ u∈C,p^k≤ZB (κ.flip u).range}.Nonempty:=
  ⟨0,show ∃ u∈C,p^0≤ZB (κ.flip u).range from
    ⟨1,C.one_mem,by rw[XB]; exact XM⟩⟩
lemma vE [Finite L3] {p s3:ℕ} (hp:p.Prime) (jQ:ZB L3=p^s3)
    (κ:L2→*L1→*L3) (C:Subgroup L1):
    ∀ k∈{k | ∃ u∈C,p^k≤ZB (κ.flip u).range},k≤ s3:=by
  rintro k ⟨u, -,hk⟩
  exact i7 hp.one_lt
    (hk.trans ((SZ (H:=(κ.flip u).range)).trans jQ.le))
lemma Bv [Finite L3] {p s3:ℕ} (hp:p.Prime) (jQ:ZB L3=p^s3)
    (κ:L2→*L1→*L3) (C:Subgroup L1):
    ∃ h∈C,p^jv p κ C≤ZB (κ.flip h).range:=
  Nat.sSup_mem (t8 p κ C) ⟨s3,vE hp jQ κ C⟩
lemma J4 [Finite L3] {p s3:ℕ} (hp:p.Prime) (jQ:ZB L3=p^s3)
    (κ:L2→*L1→*L3) (C:Subgroup L1):jv p κ C≤ s3:=
  csSup_le (t8 p κ C) (vE hp jQ κ C)
lemma oq [Finite L3] {p s3:ℕ} (hp:p.Prime)
    (jQ:ZB L3=p^s3) (κ:L2→*L1→*L3) (C:Subgroup L1) {u:L1} (hu:u∈C):
    ZB (κ.flip u).range≤p^jv p κ C:=by
 obtain ⟨k, -,hk⟩:=(Yw hp).1
   (show ZB (κ.flip u).range∣p^s3 by
     rw[← jQ]; exact YI _)
 rw[hk]
 exact Zq hp.pos
   (le_csSup ⟨s3,vE hp jQ κ C⟩
     (show ∃ v∈C,p^k≤ZB (κ.flip v).range from ⟨u,hu,hk.ge⟩))
lemma J9 [Finite L2] [Finite L3] {p s2 s3:ℕ} (hp:p.Prime)
    (lU:ZB L2=p^s2) (jQ:ZB L3=p^s3) (κ:L2→*L1→*L3)
    (C:Subgroup L1):jv p κ C≤ s2:=by
 obtain ⟨h, -,hh⟩:=Bv hp jQ κ C
 have hr :ZB (κ.flip h).range≤ZB L2:=
   YW _ (κ.flip h).rangeRestrict_surjective
 exact i7 hp.one_lt (hh.trans (hr.trans lU.le))
lemma Br {L:Type*} [CommGroup L] [Finite L] {ι:Type*}
    (H:ι→ Subgroup L) (M:ℕ):
    ∀ I:Finset ι,(∀ i∈I,ZB (H i)≤M)→ZB ↥(I.sup H)≤M^I.card:=by
 classical
 intro I
 refine Xz I ?_ ?_
 · intro _
   rw[Finset.sup_empty,VA,OL,XB]
 · intro a I ha ih hM
   rw[Finset.sup_insert,RJ,if_neg ha,X8,mul_comm]
   exact (tA _ _).trans (Zw (hM a (Finset.mem_insert_self a I))
     (ih λi hi=>hM i (Finset.mem_insert_of_mem hi)))
lemma Iz [Finite L3] {p r s s3:ℕ} (hp:p.Prime) (kF:s≤ r)
    (jQ:ZB L3=p^s3) (κ:L2→*L1→*L3) (g:Fin r→ L1)
    (B7:ZA
      {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),κ z u=w}=⊤):
    s3≤ s*jv p κ (ZA (g '' {j | (j:ℕ)<s})):=by
  classical
  let c:Fin s→ L1:=λk=>g (Rm kF k)
  have hc:∀ j:Fin r,∀ hj:(j:ℕ)<s,c ⟨(j:ℕ),hj⟩=g j:=λj hj=>
    congrArg g (YU rfl)
  have r9:(⊤:Subgroup L3)≤Za.sup (λk=> (κ.flip (c k)).range):=by
    rw[← B7,ZE];rintro _ ⟨z,u,hu,rfl⟩
    have cT:ZA (g '' {j | (j:ℕ)<s})≤
        (Za.sup (λk=> (κ.flip (c k)).range)).comap (κ z):=by
      rw[ZE]
      rintro _ ⟨j,hj,rfl⟩
      rw[Xk,Ze]
      have m_:(j:ℕ)<s:=hj
      have cQ:κ z (g j)∈(κ.flip (c ⟨(j:ℕ),m_⟩)).range:=by rw[hc j m_];exact ⟨z,YH _ _ _⟩
      exact Ot (f:=λk=> (κ.flip (c k)).range) (b:=⟨(j:ℕ),m_⟩)
        (Zd _) cQ
    exact cT hu
  have c_:ZB L3≤
      (p^jv p κ (ZA (g '' {j | (j:ℕ)<s})))^s:=by
    have h1:=Br (λk=> (κ.flip (c k)).range)
      (p^jv p κ (ZA (g '' {j | (j:ℕ)<s}))) Za
      (fun k _=>oq hp jQ κ _
        (ZD ⟨Rm kF k,by simp,rfl⟩))
    rw[Y9,Z3]at h1
    rw[← Yv (G:=L3)]
    exact (YK r9).trans h1
  rw[jQ, ← WP]at c_
  have h2:=i7 hp.one_lt c_
  rw[mul_comm]at h2
  exact h2
lemma GS [Finite L2] [Finite L3] {p r s s2 s3:ℕ} (hp:p.Prime) (kF:s≤ r)
    (lU:ZB L2=p^s2) (jQ:ZB L3=p^s3) (κ:L2→*L1→*L3)
    (g:Fin r→ L1)
    (B7:ZA
      {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),κ z u=w}=⊤):
    s3 ≤ s*jv p κ (ZA (g '' {j | (j:ℕ)<s}))∧
      jv p κ (ZA (g '' {j | (j:ℕ)<s}))≤ min s2 s3:=
  ⟨Iz hp kF jQ κ g B7,
    le_min (J9 hp lU jQ κ _) (J4 hp jQ κ _)⟩
lemma qW [Finite L1] [Finite L2] [Finite L3]:
    Finite ((L1→*L1→*L2)×(L2→*L1→*L3)):=by
 haveI:Finite (L1→*L2):=
   YM (λf:L1→*L2=> (f:L1→ L2)) Y0
 haveI:Finite (L1→*L3):=
   YM (λf:L1→*L3=> (f:L1→ L3)) Y0
 haveI:Finite (L1→*L1→*L2):=
   YM (λf:L1→*L1→*L2=> (f:L1→(L1→*L2))) Y0
 haveI:Finite (L2→*L1→*L3):=
   YM (λf:L2→*L1→*L3=> (f:L2→(L1→*L3))) Y0
 infer_instance
lemma I9 [Finite L1] [Finite L2] [Finite L3] {p r s s2 s3 n b:ℕ}
    (hp:p.Prime) (kF:s≤ r) (lU:ZB L2=p^s2) (jQ:ZB L3=p^s3)
    (y:Fin n→ L2) (hy:ZA (ZF y)=⊤) (g:Fin r→ L1)
    (hg:ZA (ZF g)=⊤) (D:Finset (Fin r×Fin r))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s) (v:Fin r×Fin r→ L2):
    {β : (L1→*L1→*L2)×(L2→*L1→*L3) | g9 β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f7 β.1 β.2∧
        jv p β.2 (ZA (g '' {j | (j:ℕ)<s}))=b∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}.ncard≤
      p ^(s*(b*(n+s3+1 - b)))*
        p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
  have:=qW (L1:=L1) (L2:=L2) (L3:=L3)
  refine W0 (YY ?_ (Zb _))
    (ac5 hp kF lU jQ y hy g hg D hD v)
  rintro β ⟨hA,d6,hJ,hb,hDv⟩
  refine ⟨hA,d6,hJ,?_,?_,hDv⟩
  · intro j hj
    rw[← hb]
    exact oq hp jQ β.2 _ (ZD ⟨j,hj,rfl⟩)
  · rw[← hb]
    exact Bv hp jQ β.2 _
lemma nT {ι α:Type*} [DecidableEq ι] (I:Finset ι) (T:ι→ Set α):
    (⋃ i∈I,T i).ncard≤∑ i∈I,(T i).ncard:=by
 refine Xz I ?_ ?_
 · simp
 · intro a J ha ih
   rw[RK,Ty ha]
   exact (SG _ _).trans (Tk ih _)
lemma QI [Finite L1] [Finite L2] [Finite L3] {p r s s2 s3 n:ℕ}
    (hp:p.Prime) (kF:s≤ r) (lU:ZB L2=p^s2) (jQ:ZB L3=p^s3)
    (y:Fin n→ L2) (hy:ZA (ZF y)=⊤) (g:Fin r→ L1)
    (hg:ZA (ZF g)=⊤) (D:Finset (Fin r×Fin r))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s) (v:Fin r×Fin r→ L2):
    {β : (L1→*L1→*L2)×(L2→*L1→*L3) | g9 β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f7 β.1 β.2∧
        ZA
          {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),β.2 z u=w}=⊤∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}.ncard≤
      ∑ b ∈(ZR (min s2 s3+1)).filter (λb=>s3≤ s*b),
        p ^(s*(b*(n+s3+1 - b)))*
          p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
  classical
  have:=qW (L1:=L1) (L2:=L2) (L3:=L3)
  set I:=(ZR (min s2 s3+1)).filter (λb=>s3≤ s*b) with hI
  obtain ⟨T,hT⟩:∃ T:ℕ→ Set ((L1→*L1→*L2)×(L2→*L1→*L3)),T=λb=>
    {β | g9 β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f7 β.1 β.2∧
        jv p β.2 (ZA (g '' {j | (j:ℕ)<s}))=b∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}:=⟨_,rfl⟩
  have gG :{β:(L1→*L1→*L2)×(L2→*L1→*L3) | g9 β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f7 β.1 β.2∧
        ZA
          {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),β.2 z u=w}=⊤∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}⊆ ⋃ b∈I,T b:=by
    rintro β ⟨hA,d6,hJ,B7,hDv⟩
    obtain ⟨h51,og⟩:=GS hp kF lU jQ β.2 g B7
    refine Vg.2 ⟨jv p β.2 (ZA (g '' {j | (j:ℕ)<s})),?_,?_⟩
    · rw[hI,ZI,Zz]
      exact ⟨VK og,h51⟩
    · rw[hT]
      exact ⟨hA,d6,hJ,rfl,hDv⟩
  calc _≤(⋃ b∈I,T b).ncard:=YY gG (Zb _)
    _≤∑ b∈I,(T b).ncard:=nT I T
    _≤_:=Z7 λb _=>by rw[hT];exact I9 hp kF lU jQ y hy g hg D hD v
lemma JH {Γ:Type*} [Finite Γ] {ι:Type*} [DecidableEq ι] {p m3:ℕ}
    (hΓ:ZB Γ=p^m3) (P D:Finset (ι×ι)) (hDP:D⊆P) (c0:ι×ι→Γ):
    {c:ι×ι→Γ | ∀ q,q∉P \ D→ c q= c0 q}.ncard≤p^((P.card - D.card)*m3):=by
  classical
  let F:(ι×ι→Γ)→(↥(P \ D)→Γ):=λc q=>c q.1
  have eW:WT F {c:ι×ι→Γ | ∀ q,q∉P \ D→ c q= c0 q}:=by
    intro c hc c' hc' he;funext q;by_cases hq:q∈P \ D
    · exact congrFun he ⟨q,hq⟩
    · rw[hc q hq,hc' q hq]
  have hk:(P \ D).card=P.card - D.card:=by have:=Xd hDP;omega
  calc _ ≤ZB (↥(P \ D)→Γ):=jg _ F eW
    _ = p^((P.card - D.card)*m3):=by
      rw [Xx,YF (α:=↥(P \ D)),Wf,hk,hΓ,
        ← WP]
      ring
lemma s6 {Γ:Type*} [Finite Γ] {p r m3:ℕ} (hΓ:ZB Γ=p^m3)
    (D:Finset (Fin r×Fin r)) (hD:∀ q∈D,q.1<q.2) (c0:Fin r×Fin r→Γ):
    {c :Fin r×Fin r→Γ | ∀ q,q∉(Za.filter (λq:Fin r×Fin r=>q.1<q.2)) \ D→
      c q= c0 q}.ncard≤p^((r.choose 2 - D.card)*m3):=by
  classical
  have Jt:(Za.filter (λq:Fin r×Fin r=>q.1<q.2)).card=r.choose 2:=by have h0:=j_ r 0;rw[Uh]at h0;rw[← h0];congr 1;ext q;simp
  have hDP:D⊆Za.filter (λq:Fin r×Fin r=>q.1<q.2):=by intro q hq;rw[ZI];exact ⟨Zd _,hD q hq⟩
  have h:=JH hΓ _ D hDP c0
  rwa[Jt]at h
end BrBreadth
section BrLemma61
variable {L1 L2:Type*} [CommGroup L1] [CommGroup L2]
def zG {A B:Type*} [CommGroup A] [CommGroup B] (γ:A→*A→*B) (S:Subgroup A):
    Subgroup B:=
  ZA {w | ∃ a∈S,∃ b∈S,γ a b=w}
lemma Dh {A B:Type*} [CommGroup A] [CommGroup B] [Finite A] [Finite B]
    {p k:ℕ} (hp:p.Prime) (γ:A→*A→*B) (hA:g9 γ) (hk:ZB A=p^k):
    ZB (ZA {w | ∃ a b:A,γ a b=w})≤p^k.choose 2:=by
  classical
  haveI:=SF A
  have main : ∀ T:Finset A,∀ j,ZB (ZA (T:Set A))=p^j→
      ZB (zG γ (ZA (T:Set A)))≤p^j.choose 2:=by
   intro T
   refine Xz T ?_ ?_
   · intro j _
     have tB:zG γ (ZA ((∅ :Finset A):Set A))=⊥:=by rw[eq_bot_iff,zG,ZE];rintro _ ⟨a,ha,b, -,rfl⟩;simp only[Finset.coe_empty,RU,WX]at ha;rw[ha,WO,Uk];exact Yn _
     rw[tB,VA]
     exact Nat.one_le_pow _ _ hp.pos
   · intro x T _ ih j hj
     set S':=ZA (T:Set A) with afJ
     set S:=ZA ((insert x T:Finset A):Set A) with abe
     have hS:S=ZA {x}⊔S':=by rw[abe,V0,Set.insert_eq,RY]
     have afg:ZB S'∣p^k:=by rw[← hk];exact YI S'
     obtain ⟨j', -,m_⟩:=(Yw hp).1 afg
     have IH:=ih j' m_
     have cT:S'≤S:=by rw[hS]; exact YB
     by_cases heq:S'=S
     · rw[← heq,m_]at hj
       have F3:j'=j:=Zj hp.two_le hj
       rw[← heq, ← F3]
       exact IH
     · have dY:ZB S'≠ZB S:=λh'=>
         heq (Yb cT h'.symm.le)
       have xP:=W2 cT
       rw[m_,hj]at xP
       rw[m_,hj]at dY
       have h1:j'≤j:=(WS hp.one_lt).1 xP
       have h2:j'≠j:=λh'=>dY (by rw[h'])
       have f8:j'+1≤j:=by omega
       let R:=S'.map (γ.flip x)
       set Qs:=zG γ S'⊔R with hQs
       have f1:∀ b∈S,γ x b∈Qs:=by
        have hc:S≤Qs.comap (γ x):=by
         rw[hS];refine sup_le ?_ ?_
         · rw[ZE,UH]
           show γ x x∈Qs
           rw[hA x]
           exact Yn _
         · intro b' KI
           show γ x b'∈Qs
           rw[iQ hA b' x]
           exact ZO (Pt _
             (Zp.2 ⟨b',KI,YH _ _ _⟩))
        exact λb hb=>hc hb
       have f2:∀ a'∈S',∀ b∈S,γ a' b∈Qs:=by
        intro a' v8
        have hc:S≤Qs.comap (γ a'):=by
         rw[hS];refine sup_le ?_ ?_
         · rw [ZE,UH]
           show γ a' x∈Qs
           exact ZO
             (Zp.2 ⟨a',v8,YH _ _ _⟩)
         · intro b' KI
           show γ a' b'∈Qs
           exact ZL (ZD ⟨a',v8,b',KI,rfl⟩)
        exact λb hb=>hc hb
       have f3:∀ b∈S,S≤Qs.comap (γ.flip b):=by
        intro b hb;rw[hS];refine sup_le ?_ ?_
        · rw[ZE,UH]
          show γ.flip b x∈Qs
          rw[YH]
          exact f1 b hb
        · intro a' v8
          show γ.flip b a'∈Qs
          rw[YH]
          exact f2 a' v8 b hb
       have gG:zG γ S≤Qs:=by rw[zG,ZE];rintro _ ⟨a,ha,b,hb,rfl⟩;have:= f3 b hb ha;rw[Ze,YH]at this;exact this
       have hR:ZB R≤ZB S':=
         YW _ (MonoidHom.subgroupMap_surjective (γ.flip x) S')
       calc ZB (zG γ S)≤ZB ↥Qs:=YK gG
         _≤ZB (zG γ S')*ZB R:=tA _ _
         _≤p^j'.choose 2*p^j':=Zw IH (hR.trans m_.le)
         _=p^(j'+1).choose 2:=by rw[U9,TP,XX,mul_comm]
         _≤p^j.choose 2:=Zq hp.pos (Nat.choose_le_choose 2 f8)
  have key:=main Za k (by rw[Vc,WJ,
    Yv,hk])
  have e:zG γ (ZA ((Za:Finset A):Set A))=
      ZA {w | ∃ a b:A,γ a b=w}:=by
    rw[Vc,WJ,zG]
    congr 1
    ext w
    simp
  rw[← e]
  exact key
lemma aav [Finite L1] [Finite L2] {p δ:ℕ} (hp:p.Prime) (β:L1→*L1→*L2)
    (hA:g9 β) (d6:ZA (ZF (λq:L1×L1=>β q.1 q.2))=⊤)
    (hd:ZB (powMonoidHom p:L1→*L1).range=p^δ):
    ZB (powMonoidHom p:L2→*L2).range≤p^δ.choose 2:=by
  classical
  set P:=(powMonoidHom p:L1→*L1).range with hP
  have aaD:∀ a:P,∃ x:L1,x^p=(a:L1):=λa=>by obtain ⟨x,hx⟩:=Uj.1 a.2;exact ⟨x,hx⟩
  let r :P→ L1:=λa=>XR (aaD a)
  have hr :∀ a,r a^p=(a:L1):=λa=>Yp (aaD a)
  have aeA:∀ k:L1,k^p=1→∀ b:P,β k (b:L1)=1:=by intro k hk b;obtain ⟨y,hy⟩:=aaD b;rw[← hy,map_pow, ← n8,hk,WO,Uk]
  let γ:P→*P→*L2:=Wm (λa=> (β (r a)).comp P.subtype) (by
    intro a a';ext b;simp only[Y7,UU,XE]
    have hk:(r (a*a')*(r a*r a')⁻¹)^p=1:=by rw[OY,inv_pow,OY,hr,hr,hr];simp
    have h0:=aeA _ hk b;simp only[YN,WA,XE,MonoidHom.inv_apply]at h0
    exact RA.mp h0)
  have hγ:∀ a b:P,γ a b=β (r a) (b:L1):=λa b=>rfl
  have hAγ:g9 γ:=by
   intro a;rw[hγ];conv_lhs=>rw[← hr a]
   rw[map_pow,hA (r a),one_pow]
  have hQ:(powMonoidHom p:L2→*L2).range≤ZA {w | ∃ a b:P,γ a b=w}:=by
    have h1:ZA (ZF (λq:L1×L1=>β q.1 q.2))≤
        (ZA {w | ∃ a b:P,γ a b=w}).comap (powMonoidHom p):=by
      rw[ZE]
      rintro _ ⟨⟨x,y⟩,rfl⟩
      show powMonoidHom p (β x y)∈ZA {w | ∃ a b:P,γ a b=w}
      rw[powMonoidHom_apply]
      apply ZD
      let ax:P:=⟨x^p,x,rfl⟩
      let ay:P:=⟨y^p,y,rfl⟩
      refine ⟨ax,ay,?_⟩
      have e1:r ax^p=x^p:=hr ax
      calc γ ax ay=β (r ax) (y^p):=rfl
        _=(β (r ax) y)^p:=map_pow _ _ _
        _=β (r ax^p) y:=(n8 β _ y p).symm
        _=β (x^p) y:=by rw[e1]
        _=(β x y)^p:=n8 β x y p
    rw[d6]at h1;rintro _ ⟨z,rfl⟩;exact h1 (ZQ z)
  calc ZB (powMonoidHom p:L2→*L2).range
      ≤ZB (ZA {w | ∃ a b:P,γ a b=w}):=YK hQ
    _≤p^δ.choose 2:=Dh hp γ hAγ hd
lemma FI {L:Type*} [CommGroup L] [Finite L] {n:ℕ} (hn:0<n)
    (abR:∀ z:L,z^n=1) (T:Finset L) (hT:ZA (T:Set L)=⊤):
    ZB L≤n^T.card:=by
 classical
 have main:∀ T:Finset L,ZB (ZA (T:Set L))≤n^T.card:=by
  intro T;refine Xz T ?_ ?_
  · simp
  · intro x T hx ih
    rw [V0,Set.insert_eq,RY,RJ,
      if_neg hx,X8,mul_comm]
    refine W0 (tA _ _) (Zw ?_ ih)
    rw[← Subgroup.zpowers_eq_closure,Os]
    exact orderOf_le_of_pow_eq_one hn (abR x)
 have h:=main T
 rwa[hT,Yv]at h
lemma acv [Finite L1] [Finite L2] {p δ:ℕ} (hp:p.Prime) (β:L1→*L1→*L2)
    (d6:ZA (ZF (λq:L1×L1=>β q.1 q.2))=⊤)
    (hd:ZB (powMonoidHom p:L1→*L1).range=p^δ) (T:Finset L2)
    (hT:ZA (T:Set L2)=⊤):
    ZB L2≤p^((δ+1)*T.card):=by
  have hx:∀ x:L1,x^(p^(δ+1))=1:=by
   intro x
   have h1:(⟨x^p,x,rfl⟩:(powMonoidHom p:L1→*L1).range)^
       ZB (powMonoidHom p:L1→*L1).range=1:=T7
   rw[hd]at h1;have h2:= congrArg Y4 h1;simp only[V6,RZ]at h2;rw[Vf,WP];exact h2
  have hz:∀ z:L2,z^(p^(δ+1))=1:=by
   have cT:ZA (ZF (λq:L1×L1=>β q.1 q.2))≤
       (powMonoidHom (p^(δ+1)):L2→*L2).ker :=by
     rw[ZE]
     rintro _ ⟨⟨x,y⟩,rfl⟩
     show (β x y)^(p^(δ+1))=1
     rw[← n8,hx,WO,Uk]
   rw[d6]at cT;intro z;exact (Zn).1 (cT (ZQ z))
  have h:=FI (Xj (RB _ hp.ne_zero)) hz T hT
  rwa[← WP]at h
end BrLemma61
section BrGroup
variable {G:Type u} [Group G]
lemma yA {H:Type*} [Group H] (N:Subgroup H) [N.Normal] {x y:H}
    (h:x*y⁻¹∈N):ZG N x =ZG N y:=by
 have h1:ZG N (x*y⁻¹)=1:=by rw[← Zn,Yd];exact h
 rw[YN,WA]at h1
 exact RA.mp h1
lemma DN {A B:Subgroup G} [(B.subgroupOf A).Normal]
    (h:∀ x∈A,∀ y∈A,⁅x,y⁆∈B) (a b:A⧸B.subgroupOf A):a*b=b*a:=by
 obtain ⟨x,rfl⟩:=YP (B.subgroupOf A) a
 obtain ⟨y,rfl⟩:=YP (B.subgroupOf A) b
 rw[← YN, ← YN]
 apply yA
 rw[ZU]
 show (x:G)*(y:G)*((y:G)*(x:G))⁻¹∈B
 have e:(x:G)*(y:G)*((y:G)*(x:G))⁻¹=⁅(x:G),(y:G)⁆:=by simp only[commutatorElement_def];group
 rw[e]
 exact h _ x.2 _ y.2
variable (G) in
def g8:Type u:=lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1)
variable (G) in
def po:Type u:=lcs G 2⧸(lcs G 3).subgroupOf (lcs G 2)
noncomputable instance g8.instCommGroup:CommGroup (g8 G):=
  { (inferInstance:Group (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))) with
    mul_comm:=DN (A:=lcs G 1) (B:=lcs G 2) (λx hx y hy=>
      bC (by norm_num) (d8 hx hy)) }
noncomputable instance po.instCommGroup:CommGroup (po G):=
  { (inferInstance:Group (lcs G 2⧸(lcs G 3).subgroupOf (lcs G 2))) with
    mul_comm:=DN (A:=lcs G 2) (B:=lcs G 3) (λx hx y hy=>
      bC (by norm_num) (d8 hx hy)) }
instance g8.instFinite [Finite G]:Finite (g8 G):=
  inferInstanceAs (Finite (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1)))
instance po.instFinite [Finite G]:Finite (po G):=
  inferInstanceAs (Finite (lcs G 2⧸(lcs G 3).subgroupOf (lcs G 2)))
variable (G) in
noncomputable def gC:lcs G 1→*g8 G:=ZG ((lcs G 2).subgroupOf (lcs G 1))
variable (G) in
noncomputable def jT:lcs G 2→*po G:=ZG ((lcs G 3).subgroupOf (lcs G 2))
lemma n6:Zt (gC G):=
  YP ((lcs G 2).subgroupOf (lcs G 1))
lemma j6 (w:lcs G 1):gC G w=1↔(w:G)∈lcs G 2:=by
 have hk:(gC G).ker=(lcs G 2).subgroupOf (lcs G 1):=
   Yd ((lcs G 2).subgroupOf (lcs G 1))
 rw[← Zn,hk,ZU]
lemma jZ (w:lcs G 2):jT G w=1↔(w:G)∈lcs G 3:=by
 have hk:(jT G).ker=(lcs G 3).subgroupOf (lcs G 2):=
   Yd ((lcs G 3).subgroupOf (lcs G 2))
 rw[← Zn,hk,ZU]
lemma Je {a b:lcs G 1} (h:(a:G)*(b:G)⁻¹∈lcs G 2):
    gC G a=gC G b:=by
 have h1:gC G (a*b⁻¹)=1:=(j6 _).2 h
 rw[YN,WA]at h1
 exact RA.mp h1
lemma JT {a b:lcs G 2} (h:(a:G)*(b:G)⁻¹∈lcs G 3):
    jT G a=jT G b:=by
 have h1:jT G (a*b⁻¹)=1:=(jZ _).2 h
 rw[YN,WA]at h1
 exact RA.mp h1
def vV (w:lcs G 1) (y:G):lcs G 2:=⟨⁅(w:G),y⁆,a9 w.2 y⟩
lemma E5 (x y z:G):
    gC G (cw x (y *z))=gC G (cw x y)*gC G (cw x z):=by
 rw[← YN]
 apply Je
 show ⁅x,y *z⁆*(⁅x,y⁆*⁅x,z⁆)⁻¹∈lcs G 2
 rw[jS]
 have hc:⁅y,⁅x,z⁆⁆∈lcs G 2:=
   bF y (bF (n:=0) x (ZQ z))
 have e:⁅x,y⁆*⁅y,⁅x,z⁆⁆*⁅x,z⁆*(⁅x,y⁆*⁅x,z⁆)⁻¹=
     ⁅x,y⁆*⁅y,⁅x,z⁆⁆*⁅x,y⁆⁻¹:=by group
 rw[e]
 exact Tn inferInstance _ hc _
lemma IU (x x' y:G):
    gC G (cw (x*x') y)=gC G (cw x y)*gC G (cw x' y):=by
 rw[mul_comm (gC G (cw x y)), ← YN]
 apply Je
 show ⁅x*x',y⁆*(⁅x',y⁆*⁅x,y⁆)⁻¹∈lcs G 2
 rw[g6]
 have e:⁅x,⁅x',y⁆⁆*⁅x',y⁆*⁅x,y⁆*(⁅x',y⁆*⁅x,y⁆)⁻¹=⁅x,⁅x',y⁆⁆:=by group
 rw[e]
 exact bF x (bF (n:=0) x' (ZQ y))
lemma DH (w:lcs G 1) (y z:G):
    jT G (vV w (y *z))=jT G (vV w y)*jT G (vV w z):=by
 rw[← YN]
 apply JT
 show ⁅(w:G),y *z⁆*(⁅(w:G),y⁆*⁅(w:G),z⁆)⁻¹∈lcs G 3
 rw[jS]
 have hc:⁅y,⁅(w:G),z⁆⁆∈lcs G 3:=
   bF y (a9 w.2 z)
 have e:⁅(w:G),y⁆*⁅y,⁅(w:G),z⁆⁆*⁅(w:G),z⁆*(⁅(w:G),y⁆*⁅(w:G),z⁆)⁻¹=
     ⁅(w:G),y⁆*⁅y,⁅(w:G),z⁆⁆*⁅(w:G),y⁆⁻¹:=by group
 rw[e]
 exact Tn inferInstance _ hc _
lemma Fn (w w':lcs G 1) (y:G):
    jT G (vV (w*w') y)=jT G (vV w y)*jT G (vV w' y):=by
 rw[mul_comm (jT G (vV w y)), ← YN]
 apply JT
 show ⁅(w:G)*(w':G),y⁆*(⁅(w':G),y⁆*⁅(w:G),y⁆)⁻¹∈lcs G 3
 rw[g6]
 have e:⁅(w:G),⁅(w':G),y⁆⁆*⁅(w':G),y⁆*⁅(w:G),y⁆*
     (⁅(w':G),y⁆*⁅(w:G),y⁆)⁻¹=⁅(w:G),⁅(w':G),y⁆⁆:=by group
 rw[e]
 exact bF (w:G) (a9 w'.2 y)
noncomputable def w7 (x:G):G→*g8 G:=
  Wm (λy=>gC G (cw x y)) (λy z=>E5 x y z)
noncomputable def wR (w:lcs G 1):G→*po G:=
  Wm (λy=>jT G (vV w y)) (λy z=>DH w y z)
lemma aaG (x x':G):w7 (x*x')=w7 x*w7 x':=by ext y;rw[XE];exact IU x x' y
lemma aa9 (w w':lcs G 1):wR (w*w')=wR w*wR w':=by ext y;rw[XE];exact Fn w w' y
lemma Gp {A:Type*} [CommGroup A] (f f':G→*A):
    YV (f*f')=YV f*YV f':=by
 apply SN
 ext y
 simp only[Y7,XE,Abelianization.lift_apply_of]
variable (G) in
noncomputable def Cu:Abelianization G→*Abelianization G→*g8 G:=
  Abelianization.lift (Wm (λx =>YV (w7 x))
    (fun x x'=>by
      show YV (w7 (x*x'))=
        YV (w7 x)*YV (w7 x')
      rw[aaG,Gp]))
variable (G) in
noncomputable def GR:g8 G→*Abelianization G→*po G:=
  QuotientGroup.lift ((lcs G 2).subgroupOf (lcs G 1))
    (MonoidHom.mk' (λw=>YV (wR w))
      (fun w w'=>by
        show YV (wR (w*w'))=
          YV (wR w)*YV (wR w')
        rw[aa9,Gp]))
    (by
      intro w hw;rw[Zn];apply SN;ext y;show jT G (vV w y)=1;rw[jZ];rw[ZU]at hw
      exact a9 hw y)
lemma Ao (x y:G):
    Cu G (ZH x) (ZH y)=gC G (cw x y):=rfl
lemma rT (w:lcs G 1) (z:G):
    GR G (gC G w) (ZH z)=jT G (vV w z):=rfl
lemma jD:Zt (ZH:G→*Abelianization G):=
  λa=>QuotientGroup.induction_on a λx => ⟨x,rfl⟩
instance ac6 [Finite G]:Finite (Abelianization G):=
  Zl _ jD
lemma Qm:g9 (Cu G):=by intro a;obtain ⟨x,rfl⟩:=jD a;rw[Ao,j6];show ⁅x,x⁆∈lcs G 2;rw[commutatorElement_self];exact Yn _
lemma DJ:
    ZA (ZF (λq:Abelianization G×Abelianization G=>
      Cu G q.1 q.2))=⊤:=by
  set K:=ZA (ZF (λq:Abelianization G×Abelianization G=>
      Cu G q.1 q.2)) with hK
  have hcw:∀ a b:G,cw a b∈K.comap (gC G):=by intro a b;rw[Ze];exact ZD ⟨(ZH a,ZH b),rfl⟩
  have cT:commutator G≤(K.comap (gC G)).map (lcs G 1).subtype:=by rw[commutator_eq_closure,ZE];rintro _ ⟨a,b,rfl⟩;exact Zp.2 ⟨cw a b,hcw a b,rfl⟩
  rw[Yo]
  intro q _
  obtain ⟨w,rfl⟩:=n6 q
  have hw:(w:G)∈commutator G:=by rw[dE];exact w.2
  obtain ⟨w',Gi,hww⟩:=Zp.1 (cT hw)
  have:w'=w:=Zm hww
  rw[← this]
  exact Gi
lemma Ny (a b c:G):
    ⁅⁅a,b⁆,b*c*b⁻¹⁆*⁅⁅b,c⁆,c*a*c⁻¹⁆*⁅⁅c,a⁆,a*b*a⁻¹⁆=1:=by
 simp only[commutatorElement_def]
 group
lemma qz {w:G} (hw:w∈lcs G 1) (y z:G):
    ⁅w,z⁆*⁅w,y *z*y⁻¹⁆⁻¹∈lcs G 3:=by
 have e:y *z*y⁻¹=⁅y,z⁆*z:=by simp only[commutatorElement_def];group
 rw[e,jS]
 have h1:⁅w,⁅y,z⁆⁆∈lcs G 3:=
   d8 (a:=1) (b:=1) hw (cE y z)
 have h2:⁅⁅y,z⁆,⁅w,z⁆⁆∈lcs G 3:=
   bC (show 3≤1+2+1 by norm_num) (d8 (a:=1) (b:=2)
     (cE y z) (a9 hw z))
 have e2:⁅w,z⁆*(⁅w,⁅y,z⁆⁆*⁅⁅y,z⁆,⁅w,z⁆⁆*⁅w,z⁆)⁻¹=
     ⁅⁅y,z⁆,⁅w,z⁆⁆⁻¹*⁅w,⁅y,z⁆⁆⁻¹:=by group
 rw[e2]
 exact mul_mem (inv_mem h2) (inv_mem h1)
lemma aaH:f7 (Cu G) (GR G):=by
 intro a b c;obtain ⟨x,rfl⟩:=jD a;obtain ⟨y,rfl⟩:=jD b;obtain ⟨z,rfl⟩:=jD c
 rw [Ao,Ao,Ao,rT,rT,rT, ← YN, ← YN,
   jZ]
 show ⁅⁅x,y⁆,z⁆*⁅⁅y,z⁆,x⁆*⁅⁅z,x⁆,y⁆∈lcs G 3;have h1:=qz (cE x y) y z;have h2:=qz (cE y z) z x;have h3:=qz (cE z x) x y
 have key:ZG (lcs G 3) (⁅⁅x,y⁆,z⁆*⁅⁅y,z⁆,x⁆*⁅⁅z,x⁆,y⁆)=1:=by
  rw [YN,YN,yA _ h1,yA _ h2,yA _ h3, ← YN, ← YN,
    Ny,WO]
 rwa[← Zn,Yd]at key
variable {p:ℕ} [hp:Fact p.Prime] [Finite G]
lemma yF:ZB (lcs G 1)=ZB (lcs G 2)*ZB (g8 G):=by
 have h1:=Zr ((lcs G 2).subgroupOf (lcs G 1))
 have h2:=YA (XO
   (bC (D:=G) (show 1≤2 by norm_num))).toEquiv
 rw[h2]at h1;exact h1.symm
lemma aat (hG:IsPGroup p G):
    ZB (powMonoidHom p:g8 G→*g8 G).range *p^r2 p G=ZB (g8 G):=by
 have hQ:IsPGroup p (g8 G):=(hG.to_subgroup (lcs G 1)).to_quotient _
 have h1:(cD p (g8 G)).index =p^ZP (g8 G):= o4 hQ
 have h2:ZP (g8 G)=r2 p G:=nP hG
 have h3:cD p (g8 G)=(powMonoidHom p:g8 G→*g8 G).range:=by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw[ZE]
      rintro _ ⟨g,rfl⟩
      exact ⟨g,rfl⟩
    · rw[Wb,YD]
      intro g1 _ g2 _
      rw[commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm g1 g2)]
      exact Yn _
  · rintro _ ⟨g,rfl⟩
    exact ZL (ZD ⟨g,rfl⟩)
 rw[h3,h2]at h1
 rw[← h1]
 exact Zr _
lemma Gm (hG:IsPGroup p G):
    ZB (powMonoidHom p:Abelianization G→*Abelianization G).range=
      p^kD p G:=by
 have hK:kS p G (cD p G)=(powMonoidHom p:Abelianization G→*Abelianization G).range:=by
  apply le_antisymm _ YB;refine sup_le ?_ YJ;rw[Subgroup.map_sup];refine sup_le ?_ ?_
  · rw[XV,ZE]
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨ZH g,(map_pow ZH g p).symm⟩
  · rw[Subgroup.map_le_iff_le_comap]
    intro x hx
    rw[Ze]
    have h1:ZH x =1:=by rw[← Zn,X4];exact hx
    rw[h1]
    exact Yn _
 have hV:(kS p G (cD p G)).index =p^ZP G:=Bd hG
 have hAb:ZB (Abelianization G)=p^(ZP G+kD p G):=by rw[← qG hG, ← dE];rfl
 have h1:=Zr (kS p G (cD p G))
 rw[hV,hAb,hK,XX,mul_comm (p^ZP G)]at h1
 exact YS (Xj (RB _ hp.out.ne_zero)) h1
lemma G8 (hG:IsPGroup p G):
    ZB (lcs G 1)≤ZB (lcs G 2)*p^(r2 p G+(kD p G).choose 2):=by
 have h61:=aav hp.out (Cu G) Qm DJ (Gm hG)
 rw[yF, ← aat hG,XX,mul_comm (p^r2 p G)]
 exact Vm _ (Zi _ h61)
lemma LI (hG:IsPGroup p G):
    ZB (lcs G 1)≤ZB (lcs G 2)*p^(r2 p G*(kD p G+1)):=by
 obtain ⟨T,Jt,hT⟩:=S5 (g8 G)
 have h:=acv hp.out (Cu G) DJ (Gm hG) T hT
 have hr :ZP (g8 G)=r2 p G:=nP hG
 rw[Jt,hr,mul_comm]at h
 rw[yF]
 exact Vm _ h
end BrGroup
section BrTransport
variable {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
noncomputable def rF (e1:Abelianization G≃*L1) (e2:g8 G≃*L2):L1→*L1→*L2:=
  MonoidHom.mk' (λx => (e2.toMonoidHom.comp (Cu G (e1.symm x))).comp e1.symm.toMonoidHom)
    (fun x x'=>by
      ext z
      simp[Y7,XE,YN])
noncomputable def vN (e1:Abelianization G≃*L1) (e2:g8 G≃*L2) (e3:po G≃*L3):
    L2→*L1→*L3:=
  MonoidHom.mk' (λx => (e3.toMonoidHom.comp (GR G (e2.symm x))).comp e1.symm.toMonoidHom)
    (fun x x'=>by
      ext z
      simp[Y7,XE,YN])
variable (e1:Abelianization G≃*L1) (e2:g8 G≃*L2) (e3:po G≃*L3)
lemma rW (x y:L1):rF e1 e2 x y=e2 (Cu G (e1.symm x) (e1.symm y)):=rfl
lemma q5 (z:L2) (x:L1):vN e1 e2 e3 z x =e3 (GR G (e2.symm z) (e1.symm x)):=
  rfl
lemma EZ (a b:G):
    rF e1 e2 (e1 (ZH a)) (e1 (ZH b))=e2 (gC G (cw a b)):=by
 rw[rW,Y3,Y3,Ao]
lemma aab (w:lcs G 1) (c:G):
    vN e1 e2 e3 (e2 (gC G w)) (e1 (ZH c))=e3 (jT G (vV w c)):=by
 rw[q5,Y3,Y3,rT]
lemma acA:g9 (rF e1 e2):=by intro x;rw[rW,Qm,WO]
lemma Kk:f7 (rF e1 e2) (vN e1 e2 e3):=by
 intro x y z
 rw [rW,rW,rW,q5,q5,q5,
   Y3,Y3,Y3,
   ← YN e3, ← YN e3,aaH (G:=G) (e1.symm x) (e1.symm y) (e1.symm z),WO]
lemma Nh {G':Type u} [Group G'] (e1':Abelianization G'≃*L1)
    (e2':g8 G'≃*L2) (hT:rF e1 e2=rF e1' e2') {ι:Type*} (a:ι→G) (a':ι→G')
    (ha:∀ i,e1 (ZH (a i))=e1' (ZH (a' i))) (j k:ι):
    e2 (gC G (cw (a j) (a k)))=e2' (gC G' (cw (a' j) (a' k))):=by
 rw[← EZ e1 e2, ← EZ e1' e2',hT,ha j,ha k]
lemma MS {G':Type u} [Group G'] (e1':Abelianization G'≃*L1)
    (e2':g8 G'≃*L2) (e3':po G'≃*L3) (hT:vN e1 e2 e3=vN e1' e2' e3')
    (w:lcs G 1) (w':lcs G' 1) (hw:e2 (gC G w)=e2' (gC G' w')) (c:G) (c':G')
    (hc:e1 (ZH c)=e1' (ZH c')):
    e3 (jT G (vV w c))=e3' (jT G' (vV w' c')):=by
 rw[← aab e1 e2 e3, ← aab e1' e2' e3',hT,hw,hc]
end BrTransport
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section CNT3Defs
def eO (m r1 r2 s lam m2 m3 r3:ℕ):Set FiniteGrp.{0}:=
  {G | ZB G=2^m∧
    (⊤:Subgroup G).lowerCentralSeries 2≠⊥∧
    (⊤:Subgroup G).lowerCentralSeries 3=⊥∧
    ZP G=r1∧
    Group.rank ((⊤:Subgroup G).lowerCentralSeries 1⧸
      ((⊤:Subgroup G).lowerCentralSeries 2).subgroupOf
        ((⊤:Subgroup G).lowerCentralSeries 1))=r2∧
    sInf {k | ∃ H:Subgroup G,(⊤:Subgroup G).lowerCentralSeries 1=
      ⁅H,H⁆⊔(⊤:Subgroup G).lowerCentralSeries 2∧ZP H=k}=s∧
    ((⊤:Subgroup G).lowerCentralSeries 1).index =2^(r1+lam)∧
    ZB ((⊤:Subgroup G).lowerCentralSeries 1)=2^m2∧
    ZB ((⊤:Subgroup G).lowerCentralSeries 2)=2^m3∧
    ZP ((⊤:Subgroup G).lowerCentralSeries 2)=r3}
def fG (m r1 r2 s lam m2 m3 r3:ℕ):
    Set (Quotient (ZM FiniteGrp.{0})):=
  Yq (ZM FiniteGrp.{0}) '' eO m r1 r2 s lam m2 m3 r3
def lC (r1 r2 r3 lam m2 m3:ℕ):ℕ:=
  (r1*m2+(r1 - 1)*lam)+(r2*m3+(r2 - 1)*(m2 - m3 - r2))+(r3 - 1)*(m3 - r3)
noncomputable def lJ (r1 r2 s m2 m3 b2:ℕ):ℝ:=
  ((r1.choose 2:ℝ) - r2)*m2+
    (b2:ℝ)*((s:ℝ)*((r2:ℝ)+m3 - b2+1) - ((r1 - s).choose 2:ℝ))
def zA (r1 r2 s lam m2 m3:ℕ):Prop:=
  2 ≤ s∧s≤ r1∧s - 1≤ r2∧r2≤ s.choose 2∧m2 - m3 - r2≤lam.choose 2∧
    m2 - m3≤ r2*(lam+1)
def LZ:Prop:=
  ∀ m r1 r2 s lam m2 m3 r3:ℕ,¬ zA r1 r2 s lam m2 m3→
    fG m r1 r2 s lam m2 m3 r3= ∅
end CNT3Defs
section CNT3Bridge
variable (G:Type u) [Group G] [Finite G]
noncomputable def z7:ℕ:=
  sInf {k | ∃ H:Subgroup G,lcs G 1=⁅H,H⁆⊔lcs G 2∧ZP H=k}
lemma IL (H:Subgroup G):⁅H,H⁆⊔lcs G 2≤lcs G 1:=by
 refine sup_le ?_ (bC (by norm_num))
 rw[← dE,Wb];exact XI le_top le_top
lemma A6:z7 G=bD G:=by
 apply le_antisymm
 · have dY:{k | ∃ u:Fin k→G,
       lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
         lcs G 2}.Nonempty:=by
     let e:Fin (ZB G)→G:=(WI G).symm
     have he:ZF e=Rh:=TJ _
     refine ⟨ZB G,e,?_⟩
     rw[he,WJ]
     exact Wr
   obtain ⟨u,hu⟩:=Ww dY
   have cQ:ZP (ZA (ZF u))∈
       {k | ∃ H:Subgroup G,lcs G 1=⁅H,H⁆⊔lcs G 2∧ZP H=k}:=
     ⟨_,le_antisymm hu (IL G _),rfl⟩
   have h1:=Wj cQ
   have h2:=(PL (congrArg ZA (Kw u))).le.trans
     (wB (Ll u) _)
   unfold z7 bD
   exact h1.trans h2
 · have afz:{k | ∃ H:Subgroup G,lcs G 1=⁅H,H⁆⊔lcs G 2∧ZP H=k}.Nonempty:=
     ⟨_,⊤,(sup_eq_left.mpr (bC (by norm_num):lcs G 2≤lcs G 1)).symm,rfl⟩
   obtain ⟨H,hH,hk⟩:=Ww afz
   obtain ⟨x,hx⟩:=nS H
   unfold z7 bD
   apply Wj
   refine ⟨λi=>x i.val,?_⟩
   have e:ZF (λi:Fin (sInf {k | ∃ H:Subgroup G,
       lcs G 1=⁅H,H⁆⊔lcs G 2∧ZP H=k})=>x i.val)=
       x '' ZJ (ZP H):=by
     rw[hk]
     ext y
     constructor
     · rintro ⟨i,rfl⟩
       exact ⟨i.val,i.isLt,rfl⟩
     · rintro ⟨i,hi,rfl⟩
       exact ⟨⟨i,hi⟩,rfl⟩
   rw[e,hx]
   exact hH.le
variable {G}
lemma Bm [Fact (WU 2)] (hG:IsPGroup 2 G):
    ZP (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))=r2 2 G:=
  nP hG
lemma w9 [Fact (WU 2)] (hG:IsPGroup 2 G) (lam:ℕ):
    (lcs G 1).index =2^(ZP G+lam)↔kD 2 G=lam:=by
 constructor
 · intro h
   have h':=(qG hG).symm.trans h
   have:=Zj (TV 2) h'
   omega
 · rintro rfl
   exact qG hG
end CNT3Bridge
section CNT3Mem
variable {m r1 r2 s lam m2 m3 r3:ℕ}
lemma jY [Fact (WU 2)] (G:FiniteGrp.{0}):
    G ∈ eO m r1 r2 s lam m2 m3 r3↔
      ZB G=2^m∧lcs G 2≠⊥∧lcs G 3=⊥∧ZP G=r1∧OMA.SimsLite.r2 2 G=r2∧
        bD G=s∧kD 2 G=lam∧ZB (lcs G 1)=2^m2∧
        ZB (lcs G 2)=2^m3∧ZP (lcs G 2)=r3:=by
 unfold eO
 constructor
 · rintro ⟨hc,h3,h4,gY,s5,hs,GJ,sO,FK,hr3⟩
   have hp:IsPGroup 2 G:=Z9 hc
   refine ⟨hc,h3,h4,gY,(Bm hp).symm.trans s5,
     (A6 G).symm.trans hs,?_,sO,FK,hr3⟩
   have h:(lcs G 1).index =2^(ZP G+lam):=by rw[gY];exact GJ
   exact (w9 hp lam).mp h
 · rintro ⟨hc,h3,h4,gY,s5,hs,hl,sO,FK,hr3⟩
   have hp:IsPGroup 2 G:=Z9 hc
   refine ⟨hc,h3,h4,gY,(Bm hp).trans s5,(A6 G).trans hs,?_,
     sO,FK,hr3⟩
   have h:=(w9 hp lam).mpr hl
   rw[gY]at h
   exact h
lemma Dw {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s lam m2 m3 r3):
    m=r1+lam+m2:=by
 obtain ⟨hc, -, -, -, -, -,GJ,sO, -, -⟩:=hG
 have h:=Zr ((⊤:Subgroup G).lowerCentralSeries 1)
 rw[GJ,sO,hc, ← XX]at h
 have:=Zj (TV 2) h
 omega
lemma oE:(fG m r1 r2 s lam m2 m3 r3).Finite:=by unfold fG;refine KV (m:=m) Zk _ ?_;intro G hG;refine ⟨hG.1,?_⟩;intro h;apply hG.2.1;rw[eq_bot_iff, ← h];exact bC (by norm_num)
end CNT3Mem
section LZ
lemma zQ [Fact (WU 2)] {G:Type u} [Group G] [Finite G] {m:ℕ}
    (c_:ZB G=2^m) (h3:lcs G 2≠⊥):
    2 ≤bD G∧bD G≤ZP G∧bD G - 1≤ r2 2 G∧
      r2 2 G≤(bD G).choose 2∧
      ZB (lcs G 1)≤ZB (lcs G 2)*2^(r2 2 G+(kD 2 G).choose 2)∧
      ZB (lcs G 1)≤ZB (lcs G 2)*2^(r2 2 G*(kD 2 G+1)):=by
 have hG:IsPGroup 2 G:=Z9 c_
 have wZ:lcs G 1≠⊥:=by intro h;apply h3;rw[eq_bot_iff, ← h];exact bC (by norm_num)
 obtain ⟨u,d,X,r,bU, -⟩:=r8 Zk c_ wZ
 obtain ⟨h1,h2,h3'⟩:=Alt2.JL (p:=2) hG
 exact ⟨bU,h3',by omega,h2,G8 hG,LI hG⟩
variable {m r1 r2 s lam m2 m3 r3:ℕ}
lemma x5 {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s lam m2 m3 r3):
    zA r1 r2 s lam m2 m3:=by
 have:Fact (WU 2):=⟨Zk⟩
 have hG':=(jY G).mp hG
 obtain ⟨hc,h3, -,gY,s5,hs,hl,sO,FK, -⟩:=hG'
 obtain ⟨c1,c2,c3,c4,c5,c6⟩:=zQ hc h3
 rw[hs]at c1 c2 c3 c4
 rw[gY]at c2
 rw[s5]at c3 c4 c5 c6
 rw[hl]at c5 c6
 rw[sO,FK, ← XX]at c5 c6
 have e5:= OMA.SimsLite.g5 (p:=2) (TV 2) c5
 have e6:= OMA.SimsLite.g5 (p:=2) (TV 2) c6
 refine ⟨c1,c2,c3,c4,?_,?_⟩<;>omega
end LZ
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section Mult3Defs
def fF (m r1 r2 s lam m2 m3 r3 z k:ℕ):Set FiniteGrp.{0}:=
  {G | G ∈ eO m r1 r2 s lam m2 m3 r3∧
    ∃ H : Subgroup G,(⊤:Subgroup G).lowerCentralSeries 1=
        ⁅H,H⁆⊔(⊤:Subgroup G).lowerCentralSeries 2∧ZP H=s∧
      Nat.card {g:G//∀ h∈H,⁅g,h⁆∈(⊤:Subgroup G).lowerCentralSeries 2⊔
          ZA (ZF (λx:(⊤:Subgroup G).lowerCentralSeries 1=>
            (x:G)^2))}*2^r1=2^k*ZB G∧
      ∃ A B:Subgroup G,(⊤:Subgroup G).lowerCentralSeries 1≤A∧
        (⊤:Subgroup G).lowerCentralSeries 1≤B∧
        A⊓B=(⊤:Subgroup G).lowerCentralSeries 1∧A⊔B=⊤∧H≤B∧
        (∀ a∈A,a^2∈(⊤:Subgroup G).lowerCentralSeries 1)∧
        ZB A=2^z*2^m2}
def iz (m r1 r2 s lam m2 m3 r3 z k:ℕ):
    Set (Quotient (ZM FiniteGrp.{0})):=
  Yq (ZM FiniteGrp.{0}) ''
    fF m r1 r2 s lam m2 m3 r3 z k
end Mult3Defs
section Mult3Bridge
variable {m r1 r2 s lam m2 m3 r3 z k:ℕ}
lemma yD:fF m r1 r2 s lam m2 m3 r3 z k⊆eO m r1 r2 s lam m2 m3 r3:=
  λ_ hG=>hG.1
lemma sP:
    iz m r1 r2 s lam m2 m3 r3 z k⊆fG m r1 r2 s lam m2 m3 r3:=
  TE yD
lemma Dl:(iz m r1 r2 s lam m2 m3 r3 z k).Finite:=
  oE.subset sP
end Mult3Bridge
namespace Mult3
open Module
section CoreCent
variable {F V W:Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
def dQ (B:V→ₗ[F] V→ₗ[F] W) (U:Submodule F V):Submodule F V where
  carrier :={v | ∀ u∈U,B v u=0}
  add_mem':=by intro a b ha hb u hu;rw[map_add,Wg,ha u hu,hb u hu,add_zero]
  zero_mem':=by intro u _;rw[map_zero,LinearMap.zero_apply]
  smul_mem':=by intro c a ha u hu;rw[map_smul,Ro,ha u hu,smul_zero]
lemma oQ {B:V→ₗ[F] V→ₗ[F] W} {U:Submodule F V} {v:V}:
    v∈dQ B U↔∀ u∈U,B v u=0:=Vr
lemma zW (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) (x y:V):
    B x y= - B y x:=by
 have h:=hB (x+y)
 simp only[map_add,Wg,hB,zero_add,add_zero]at h
 exact eq_neg_of_add_eq_zero_right h
lemma Dm [FiniteDimensional F V] (B:V→ₗ[F] V→ₗ[F] W)
    (hB:∀ x,B x x =0) (U:Submodule F V) (hU:Alt2.ju B U)
    (og:∀ U':Submodule F V,Alt2.ju B U'→ finrank F U≤finrank F U'):
    dQ B U⊓U=⊥:=by
 rw[eq_bot_iff]
 intro v hv
 rw[WL]
 by_contra hv0
 obtain ⟨hvK,hvU⟩:=WM.mp hv
 have ads:= oQ.mp hvK
 have aes:(⟨v,hvU⟩:U)≠0:=by intro h;apply hv0;have:= congrArg Y4 h;exact this
 obtain ⟨C,hC⟩:=Wn (F ∙ (⟨v,hvU⟩:U))
 have CH:finrank F (F ∙ (⟨v,hvU⟩:U))+finrank F C= finrank F U:=
   Wq hC
 rw[finrank_span_singleton aes]at CH
 have Jw:finrank F (C.map U.subtype)= finrank F C:=Submodule.finrank_map_subtype_eq U C
 have acV:∀ c∈C.map U.subtype,c∈U:=by intro c hc;obtain ⟨c', -,rfl⟩:=Xi.mp hc;exact c'.2
 have adb:∀ x∈U,∃ a:F,∃ c∈C.map U.subtype,x =a•v+ c:=by
  intro x hx
  have cQ:(⟨x,hx⟩:U)∈(F ∙ (⟨v,hvU⟩:U))⊔C:=by rw[hC.sup_eq_top];exact XD
  obtain ⟨y,hy,c,hc,hyc⟩:=TQ.mp cQ;obtain ⟨a,rfl⟩:=Submodule.mem_span_singleton.mp hy;refine ⟨a,(c:V),Wl hc,?_⟩;have:= congrArg Y4 hyc;rw[Submodule.coe_add,Submodule.coe_smul]at this;exact this.symm
 have hsk:∀ y∈U,B y v=0:=by intro y hy;rw[zW B hB y v,ads y hy,neg_zero]
 have hG':Alt2.ju B (C.map U.subtype):=by
  unfold Alt2.ju at hU⊢;rw[Yo, ← hU,YQ];rintro w ⟨x,hx,y,hy,rfl⟩;obtain ⟨a,c1,l9,rfl⟩:=adb x hx;obtain ⟨b,c2,vQ,rfl⟩:=adb y hy
  have e:B (a•v+ c1) (b•v+ c2)=B c1 c2:=by
   simp only[map_add,map_smul,Wg,Ro,hB v,
     ads c2 (acV c2 vQ),hsk c1 (acV c1 l9),smul_zero,zero_add,add_zero]
  rw[e];exact Z6 ⟨c1,l9,c2,vQ,rfl⟩
 have:= og _ hG'
 omega
end CoreCent
section Prop131
variable {F V W:Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
def AS (B:V→ₗ[F] V→ₗ[F] W) {s z:ℕ} (u:Fin s→V) (x:Fin z→V):
    Fin z→Fin s→ W:=
  λl j=>B (u j) (x l)
lemma z5 (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) {s z:ℕ}
    (u:Fin s→V) {x y:Fin z→V} (h:AS B u x =AS B u y) (l:Fin z):
    x l - y l∈dQ B (ZT F (ZF u)):=by
 rw[oQ]
 have cT:ZT F (ZF u)≤WH (B (x l - y l)):=by rw[YQ];rintro _ ⟨j,rfl⟩;have hj:B (u j) (x l)=B (u j) (y l):= congrFun (congrFun h l) j;show B (x l - y l) (u j)=0;rw[zW B hB (x l - y l) (u j),map_sub,hj,sub_self,neg_zero]
 intro w hw
 exact WK.mp (cT hw)
lemma jL {α β:Type*} [Finite α] (f:α→β) (M:ℕ)
    (h:∀ a:α,ZB {a':α//f a'= f a}≤M):
    ZB α≤ZB (ZF f)*M:=by
 classical
 have:=SF α
 have h1:=Finset.card_le_mul_card_image (f:= f) (Za:Finset α) M (by
  intro b hb;obtain ⟨a, -,rfl⟩:=X6.mp hb
  have e:(Za.filter λx =>f x = f a).card=ZB {a':α//f a'= f a}:=by rw[YF,PH]
  rw[e]
  exact h a)
 have e2:ZB (ZF f)=(Za.image f).card:=by
  rw [show ZF f=((Za.image f:Finset β):Set β) by
    rw[SM,Vc,Rg],WB,
    Xw]
 rw[Y9, ← YF]at h1
 rw[e2,mul_comm]
 exact h1
lemma K9 {q:ℕ} (hq:2≤q) (z:ℕ):
    q^(z*(z - 1))≤∏ i:Fin z,(q^z - q^(i:ℕ)):=by
 have key:∀ A B X:ℕ,2*X≤A→B≤X→X≤A - B:=by intro A B X h1 h2;omega
 have hi:∀ i∈(Za:Finset (Fin z)),q^(z - 1)≤q^z - q^(i:ℕ):=by
  intro i _;have h1:q^(i:ℕ)≤q^(z - 1):=Zq (by omega) (by omega)
  have h2:q^z=q*q^(z - 1):=by rw[← Vf];congr 1;have:=i.2;omega
  have h3:2*q^(z - 1)≤q*q^(z - 1):=Zi _ hq;exact key _ _ _ (h2▸h3) h1
 calc q^(z*(z - 1))=∏ _i:Fin z,q^(z - 1):=by rw[Finset.prod_const,Y9,Z3, ← WP,mul_comm]
   _≤∏ i:Fin z,(q^z - q^(i:ℕ)):=Uw hi
lemma M4 [Fintype F] [Finite V] (Z:Submodule F V):
    ZB F^(finrank F Z*(finrank F Z - 1))≤
      ZB {x:Fin (finrank F Z)→Z//LinearIndependent F x}:=by
 rw [card_linearIndependent (K:=F) (V:=Z) (k:= finrank F Z) YJ,
   YF]
 exact K9 (Fintype.one_lt_card) _
lemma KB [Fintype F] [Finite V] [FiniteDimensional F V]
    (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) {s:ℕ} (u:Fin s→V)
    (Z:Submodule F V):
    Nat.card F^(finrank F Z*(finrank F Z - 1))≤
      ZB (ZF (λx:{x:Fin (finrank F Z)→Z//LinearIndependent F x}=>
        AS B u (λl=> (x.1 l:V))))*
        ZB F^(finrank F Z*finrank F (dQ B (ZT F (ZF u)))):=by
  set K:=dQ B (ZT F (ZF u))
  set f:=λx:{x:Fin (finrank F Z)→Z//LinearIndependent F x}=>
    AS B u (λl=> (x.1 l:V))
  have oD : ∀ a,ZB {a'//f a'= f a}≤ZB F^(finrank F Z*finrank F K):=by
   intro a
   let g:{a'//f a'= f a}→(Fin (finrank F Z)→K):=λy l=>
     ⟨(y.1.1 l:V) - (a.1 l:V),z5 B hB u y.2 l⟩
   have hg:Zv g:=by intro y y' Jr;apply Zm;apply Zm;funext l;have h1:= congrArg Y4 (congrFun Jr l);have h2:(y.1.1 l:V)=(y'.1.1 l:V):=sub_left_injective h1;exact Zm h2
   calc Nat.card {a'//f a'= f a}≤ZB (Fin (finrank F Z)→K):=
         Z8 g hg
     _ = ZB F^(finrank F Z*finrank F K):=by
         rw [Xx,Xv,YO (K:=F) (V:=K),
           ← WP,mul_comm]
  exact (M4 Z).trans (jL f _ oD)
end Prop131
section Rem64
variable {F X Y:Type*} [Field F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
end Rem64
section Cor141
lemma O7 {ι α:Type*} [DecidableEq α] (S:Finset ι) (P:ι→Finset α)
    (wM:∀ x∈S,∀ y∈S,x≠y→Disjoint (P x) (P y)) (E:Finset α)
    (gG:∀ i∈S,P i⊆E) (T:ℕ) (hT:∀ i∈S,T≤(P i).card):
    S.card*T≤E.card:=by
 calc S.card*T=∑ _i∈S,T:=by rw[Yt,smul_eq_mul]
   _≤∑ i∈S,(P i).card:=Z7 hT
   _=(S.biUnion P).card:=(Pe wM).symm
   _≤E.card:=Ws (Finset.biUnion_subset.mpr gG)
lemma Fv (r1 r2 s z k:ℝ):
    (k*(r1 - k) - s*k*r2) - (z^2 - z*k)= - z^2+k*(r1+z - k - s*r2):=by
 ring
end Cor141
end Mult3
namespace Mult3
open Module
section GroupCore
variable {p:ℕ} [Fact p.Prime] {G:Type u} [Group G]
def bY {k:ℕ} (u:Fin k→G):Submodule (ZMod p) (Additive (VQ p G)):=
  ZT (ZMod p) (ZF (λi=>ZC (cI p G (u i))))
lemma B3 (x:Additive (VQ p G)):b9 (p:=p) (G:=G) x x =0:=Gh x
lemma y3 {k:ℕ} (u:Fin k→G) {h:G}
    (hh:h∈ZA (ZF u)):
    ZC (cI p G h)∈bY (p:=p) u:=by
 have cT:ZA (ZF u)≤Alt2.aci (p:=p) (bY (p:=p) u):=by rw[ZE];rintro _ ⟨i,rfl⟩;exact Z6 ⟨i,rfl⟩
 exact cT hh
lemma xZ {k:ℕ} (u:Fin k→G) (g:G):
    (∀ h∈ZA (ZF u),⁅g,h⁆∈pN p G)↔
      ZC (cI p G g)∈dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u):=by
 constructor
 · intro hg
   rw[oQ]
   have cT:bY (p:=p) u≤
       WH (b9 (p:=p) (G:=G) (ZC (cI p G g))):=by
    unfold bY
    rw[YQ]
    rintro _ ⟨i,rfl⟩
    show ZC (cI p G (u i))∈
      WH (b9 (p:=p) (G:=G) (ZC (cI p G g)))
    rw [WK,uW,
      qv (a:= cw g (u i)) (hg (u i) (ZD ⟨i,rfl⟩))]
    rfl
   intro w hw
   exact WK.mp (cT hw)
 · intro hg h hh
   have h0:=(oQ.mp hg) _ (y3 (p:=p) u hh)
   rw[uW]at h0
   have h1:jA p G (cw g h)=1:= congrArg ZK h0
   have h2:cw g h∈(jA p G).ker :=Zn.mpr h1
   rw[EI,ZU]at h2
   exact h2
lemma jh [Finite G] (hG:IsPGroup p G) {k:ℕ} (u:Fin k→G)
    (dC:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
      lcs G 2) (hk:k=bD G):
    dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u)⊓bY (p:=p) u=⊥∧
      finrank (ZMod p) (bY (p:=p) u)=k:=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yy (ZMod p) (Additive (VQ p G)):=inferInstance
 have d6:Alt2.ju (b9 (p:=p) (G:=G)) (bY (p:=p) u):=
   Alt2.zz (p:=p) u dC
 have adL:∀ U':Submodule (ZMod p) (Additive (VQ p G)),
     Alt2.ju (b9 (p:=p) (G:=G)) U'→k≤finrank (ZMod p) U':=by
  intro U' Jw
  rw[hk, ← Alt2.w6 (p:=p) hG]
  exact Wj ⟨U',rfl,Jw⟩
 have hup:finrank (ZMod p) (bY (p:=p) u)≤k:=by
  have h2:finrank (ZMod p) (bY (p:=p) u)≤Zy (Fin k):=
    finrank_range_le_card (λi=>ZC (cI p G (u i)))
  rw[Z3]at h2;exact h2
 have heq:finrank (ZMod p) (bY (p:=p) u)=k:=le_antisymm hup (adL _ d6)
 refine ⟨Dm _ B3 _ d6 ?_,heq⟩
 intro U' Jw
 rw[heq]
 exact adL U' Jw
lemma n7 [Finite G] (hG:IsPGroup p G) {k:ℕ} (u:Fin k→G)
    (dC:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
      lcs G 2) (hk:k=bD G):
    finrank (ZMod p) (dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u))+bD G≤
      ZP G:=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yy (ZMod p) (Additive (VQ p G)):=inferInstance
 obtain ⟨tB,CH⟩:=jh hG u dC hk
 have h:=Yr
   (dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u)) (bY (p:=p) u)
 rw[tB,finrank_bot,CH]at h
 have h2:=Rk
   (dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u)⊔bY (p:=p) u)
 rw[L7 hG]at h2
 omega
def QV {k:ℕ} (u:Fin k→G):Subgroup (VQ p G) where
  carrier :={x | ZC x∈dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u)}
  mul_mem':=by intro a b ha hb;exact (dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u)).add_mem ha hb
  one_mem':=(dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u)).zero_mem
  inv_mem':=by intro a ha;exact (dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u)).neg_mem ha
lemma vY [Finite G] (hG:IsPGroup p G) {k:ℕ} (u:Fin k→G):
    Nat.card {g:G//∀ h∈ZA (ZF u),⁅g,h⁆∈pN p G}*
        p^ZP G=
      p ^finrank (ZMod p) (dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u))*
        ZB G:=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yy (ZMod p) (Additive (VQ p G)):=inferInstance
 set KS:=QV (p:=p) u
 have e1:ZB {g:G//∀ h∈ZA (ZF u),⁅g,h⁆∈pN p G}=
     ZB (KS.comap (cI p G)):=
   YA (Equiv.subtypeEquivRight (q:=λg=>g∈KS.comap (cI p G))
     (λg=> (xZ (p:=p) u g).trans Vr))
 have e2:=Zr (KS.comap (cI p G))
 have e3:(KS.comap (cI p G)).index =KS.index:=
   Wz (H:=KS) cV
 have e4:=Zr KS
 rw[Bd hG]at e4
 let eK:KS≃dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u):=
   { toFun:=λx => ⟨ZC x.1,x.2⟩
     invFun:=λx => ⟨ZK x.1,x.2⟩
     left_inv:=λ_=>rfl
     right_inv:=λ_=>rfl }
 have e5:ZB KS=
     p^finrank (ZMod p) (dQ (b9 (p:=p) (G:=G)) (bY (p:=p) u)):=by
  rw[YA eK,YO (K:=ZMod p),Xc]
 rw[e1, ← e4,e5, ← e2,e3]
 ring
end GroupCore
section Mult3Group
variable {m r1 r2 s lam m2 m3 r3 z k:ℕ}
lemma GQ {G:FiniteGrp.{0}} (hG:G∈fF m r1 r2 s lam m2 m3 r3 z k):
    k+s≤ r1:=by
 have:Fact (WU 2):=⟨Zk⟩
 obtain ⟨hc,H,hH,L6,hK, -⟩:=hG
 obtain ⟨c_, -, -,gY, -,hs, -⟩:=(jY G).mp hc
 have hP:IsPGroup 2 G:=Z9 c_
 obtain ⟨x,hx⟩:=nS H
 let u:Fin s→G:=λi=>x i.val
 have hu:ZA (ZF u)=H:=by
  have e:ZF u=x '' ZJ (ZP H):=by
   rw[L6];ext y;constructor
   · rintro ⟨i,rfl⟩
     exact ⟨i.val,i.isLt,rfl⟩
   · rintro ⟨i,hi,rfl⟩
     exact ⟨⟨i,hi⟩,rfl⟩
  rw[e,hx]
 have dC:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
     lcs G 2:=by
  rw[hu]
  exact hH.le
 have kW:=n7 hP u dC hs.symm
 have DS:=vY hP u
 rw[hu,gY]at DS
 have heq:2^k*ZB G=2^finrank (ZMod 2)
     (dQ (b9 (p:=2) (G:=G)) (bY (p:=2) u))*ZB G:=
   hK.symm.trans DS
 have mC:0<ZB G:=XM
 have h2:=YS mC heq
 have h3:=Zj (TV 2) h2
 rw[gY,hs]at kW
 omega
end Mult3Group
section Summand
variable {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Group G]
lemma jR:Zt (ZH:G→*Abelianization G):=by intro x;obtain ⟨g,hg⟩:=Z1 (x:G⧸commutator G);exact ⟨g,hg⟩
lemma jW {g:G}:ZH g=1↔g∈lcs G 1:=by rw[← Zn,X4,dE]
lemma qJ {g:G} (hg:g∈lcs G 1):cI p G g=1:=by rw[← Zn,EO];exact oK (p:=p) (G:=G) (by rw[dE]; exact hg)
lemma uY:ZB (Abelianization G)=(lcs G 1).index:=
  (rfl:ZB (Abelianization G)=(commutator G).index).trans
    (congrArg Subgroup.index dE)
abbrev lT (p:ℕ) (G:Type u) [Group G]:Subgroup (Abelianization G):=
  (powMonoidHom p:Abelianization G→*Abelianization G).ker
lemma aai (x:lT p G):(x:Abelianization G)^p=1:=Zn.mp x.2
lemma abm (x:Additive (lT p G)):p•x =0:=by
 show ZC (ZK x^p)=ZC 1
 have h:ZK x^p=1:=Zm (by
  rw[V6,RZ]
  exact aai _)
 rw[h]
instance ad_:Module (ZMod p) (Additive (lT p G)):=
  letI:NeZero p:=⟨hp.out.ne_zero⟩
  Vh abm
def eJ:Additive (lT p G)→ₗ[ZMod p] Additive (VQ p G):=
  AddMonoidHom.toZModLinearMap p (MonoidHom.toAdditive
    ((ZG (kS p G (cD p G))).comp (lT p G).subtype))
lemma QS (x:Additive (lT p G)):
    eJ x =ZC (ZG (kS p G (cD p G))
      ((ZK x:lT p G):Abelianization G)):=rfl
lemma NW {w:Additive (lT p G)} {g:G}
    (h:((ZK w:lT p G):Abelianization G)=ZH g):
    eJ w=ZC (cI p G g):=
  (QS w).trans
    (congrArg (λy=>ZC (ZG (kS p G (cD p G)) y)) h)
def kR (Z:Submodule (ZMod p) (Additive (lT p G))):Subgroup (Abelianization G) where
  carrier :={x | ∃ w∈Z,((ZK w:lT p G):Abelianization G)=x}
  mul_mem':=by rintro _ _ ⟨w1,h1,rfl⟩ ⟨w2,h2,rfl⟩;exact ⟨w1+w2,Z.add_mem h1 h2,rfl⟩
  one_mem':=⟨0,Z.zero_mem,rfl⟩
  inv_mem':=by rintro _ ⟨w,h,rfl⟩;exact ⟨-w,Z.neg_mem h,rfl⟩
lemma oR {Z:Submodule (ZMod p) (Additive (lT p G))} {x:Abelianization G}:
    x∈kR Z↔∃ w∈Z,((ZK w:lT p G):Abelianization G)=x:=Vr
def aaz (C:Submodule (ZMod p) (Additive (VQ p G))):Subgroup (VQ p G) where
  carrier :={v | ZC v∈C}
  mul_mem':=by intro a b ha hb;exact C.add_mem ha hb
  one_mem':=C.zero_mem
  inv_mem':=by intro a ha;exact C.neg_mem ha
lemma Bz {C:Submodule (ZMod p) (Additive (VQ p G))} {v:VQ p G}:
    v∈aaz C↔ZC v∈C:=Vr
def Bq (K:Subgroup G):Submodule (ZMod p) (Additive (VQ p G)) where
  carrier :={x | ∃ b∈K,ZC (cI p G b)=x}
  add_mem':=by rintro _ _ ⟨b1,h1,rfl⟩ ⟨b2,h2,rfl⟩;exact ⟨b1*b2,K.mul_mem h1 h2,by rw[YN,ofMul_mul]⟩
  zero_mem':=⟨1,K.one_mem,by rw[WO,ofMul_one]⟩
  smul_mem':=by rintro c _ ⟨b,hb,rfl⟩;refine ⟨b^c.val,K.pow_mem hb _,?_⟩;rw[jz,map_pow,ofMul_pow]
lemma rE {K:Subgroup G} {x:Additive (VQ p G)}:
    x∈Bq (p:=p) K↔∃ b∈K,ZC (cI p G b)=x:=Vr
lemma Ip [Finite G]:
    ZB (Abelianization G)=ZB (VQ p G)*ZB (kS p G (cD p G)):=
  Xg _
lemma IE [Finite G]:
    ZB (Abelianization G)≤ZB (kS p G (cD p G))*ZB (lT p G):=by
 have:Finite (Abelianization G):=Zl _ jR
 have h :=jL (λx:Abelianization G=>x^p) (ZB (lT p G)) (by
   intro a
   let g:{a':Abelianization G// a' ^p=a^p}→lT p G:=λy=>
     ⟨y.1*a⁻¹,by
       rw[Zn,powMonoidHom_apply,OY,inv_pow,y.2,mul_inv_cancel]⟩
   have hg:Zv g:=by intro y y' Jr;apply Zm;have h1:y.1*a⁻¹=y'.1*a⁻¹:= congrArg Y4 Jr;exact Wd h1
   exact Z8 g hg)
 have gG:ZF (λx:Abelianization G=>x^p)⊆
     ((kS p G (cD p G):Subgroup (Abelianization G)):Set (Abelianization G)):=by
   rintro _ ⟨x,rfl⟩
   exact ZO (Uj.mpr ⟨x,rfl⟩)
 have hr :ZB (ZF (λx:Abelianization G=>x^p))≤
     ZB ((kS p G (cD p G):Subgroup (Abelianization G)):Set (Abelianization G)):=
   Nat.card_mono (Zb _) gG
 exact h.trans (Zi _ hr)
lemma Fh [Finite G]:
    ZB (WH (eJ (p:=p) (G:=G)))≤ZB (kS p G (cD p G)):=by
 have:Finite (Abelianization G):=Zl _ jR
 let g : WH (eJ (p:=p) (G:=G))→kS p G (cD p G):=λw=>
   ⟨((Additive.toMul w.1:lT p G):Abelianization G),by
     have h0:eJ (p:=p) (G:=G) w.1=0:=WK.mp w.2
     have h1:((((ZK w.1:lT p G):Abelianization G)):
         Abelianization G⧸kS p G (cD p G))=1:= congrArg ZK h0
     exact (Yc _).mp h1⟩
 have hg:Zv g:=by
  intro w w' h;apply Zm
  have h1:((ZK w.1:lT p G):Abelianization G)=
      ((ZK w'.1:lT p G):Abelianization G):=
    congrArg (λx:kS p G (cD p G)=> (x:Abelianization G)) h
  exact ZK.injective (Zm h1)
 exact Z8 g hg
lemma yI [Finite G] (H:Subgroup G) {s:ℕ} (L6:ZP H=s):
    ∃ u:Fin s→G,ZA (ZF u)=H:=by
 obtain ⟨x,hx⟩:=nS H
 refine ⟨λi=>x i.val,?_⟩
 have e:ZF (λi:Fin s=>x i.val)=x '' ZJ (ZP H):=by
   rw[L6];ext y;constructor
   · rintro ⟨i,rfl⟩
     exact ⟨i.val,i.isLt,rfl⟩
   · rintro ⟨i,hi,rfl⟩
     exact ⟨⟨i,hi⟩,rfl⟩
 rw[e,hx]
lemma KR [Finite G] (hG:IsPGroup p G)
    (U:Submodule (ZMod p) (Additive (VQ p G))) {r1 lam t:ℕ} (gY:ZP G=r1)
    (GJ:(lcs G 1).index =p^(r1+lam)) (hU:finrank (ZMod p) U≤t):
    ∃ A B:Subgroup G,lcs G 1≤A∧lcs G 1≤B∧A⊓B=lcs G 1∧A⊔B=⊤∧
      (∀ g:G,ZC (cI p G g)∈U→ g∈B)∧(∀ a∈A,a^p∈lcs G 1)∧
      ∃ z:ℕ,r1≤z+t+lam∧ZB A=p^z*ZB (lcs G 1):=by
 have:Finite (Abelianization G):=Zl _ jR
 have:Finite (VQ p G):=Zl _ cV
 have hp2:2≤p:=hp.out.two_le
 have aao:0<p:=hp.out.pos
 have hQ:ZB (Abelianization G)=p^(r1+lam):=uY.trans GJ
 have hV:ZB (VQ p G)=p^r1:=by rw[Bd hG,gY]
 have hK:ZB (kS p G (cD p G))=p^lam:=by have h:=Ip (p:=p) (G:=G);rw[hQ,hV,XX]at h;exact (Xp (Y8 aao _) h).symm
 have hX:p^r1≤ZB (Additive (lT p G)):=by have h:=IE (p:=p) (G:=G);rw[hQ,hK,XX,mul_comm (p^r1)]at h;exact Nat.le_of_mul_le_mul_left h (Y8 aao _)
 have hfX:ZB (Additive (lT p G))=p^finrank (ZMod p) (Additive (lT p G)):=by rw[YO (K:=ZMod p),Xc]
 have hrX:r1≤finrank (ZMod p) (Additive (lT p G)):=by rw[hfX]at hX;exact g5 hp2 hX
 obtain ⟨Z,hZ⟩:=Wn (U.comap (eJ (p:=p) (G:=G)))
 have hZT:=Wq hZ
 have adW :ZB (U.comap (eJ (p:=p) (G:=G)))≤
     ZB U*ZB (WH (eJ (p:=p) (G:=G))):=by
  have h :=jL (λx:U.comap (eJ (p:=p) (G:=G))=>eJ x.1)
    (Nat.card (WH (eJ (p:=p) (G:=G)))) (by
      intro a
      let g:{a':U.comap (eJ (p:=p) (G:=G))//eJ a'.1=eJ a.1}→
          WH (eJ (p:=p) (G:=G)):=λy=>
        ⟨y.1.1 - a.1,by rw[WK,map_sub,y.2,sub_self]⟩
      have hg:Zv g:=by intro y y' Jr;have h1:y.1.1 - a.1=y'.1.1 - a.1:= congrArg Y4 Jr;exact Zm (Zm (sub_left_injective h1))
      exact Z8 g hg)
  have gG:ZF (λx:U.comap (eJ (p:=p) (G:=G))=>eJ x.1)⊆
      (U:Set (Additive (VQ p G))):=by
    rintro _ ⟨x,rfl⟩
    exact x.2
  have hr :ZB (ZF (λx:U.comap (eJ (p:=p) (G:=G))=>eJ x.1))≤
      ZB (U:Set (Additive (VQ p G))):=Nat.card_mono (Zb _) gG
  exact h.trans (Zi _ hr)
 have hfT:ZB (U.comap (eJ (p:=p) (G:=G)))=
     p^finrank (ZMod p) (U.comap (eJ (p:=p) (G:=G))):=by
  rw[YO (K:=ZMod p),Xc]
 have hfU:ZB U=p^finrank (ZMod p) U:=by rw[YO (K:=ZMod p),Xc]
 have Jw:ZB U≤p^t:=by rw[hfU];exact Zq aao hU
 have afU:finrank (ZMod p) (U.comap (eJ (p:=p) (G:=G)))≤t+lam:=by
  have h1:ZB (U.comap (eJ (p:=p) (G:=G)))≤p^t *p^lam:=
    adW.trans (Zw Jw ((Fh (p:=p) (G:=G)).trans hK.le))
  rw[hfT, ← XX]at h1;exact g5 hp2 h1
 have hz:r1≤finrank (ZMod p) Z+t+lam:=by omega
 have acL:∀ w∈Z,eJ (p:=p) (G:=G) w∈U→w=0:=by intro w hw hwU;have cQ:w∈U.comap (eJ (p:=p) (G:=G))⊓Z:=WM.mpr ⟨hwU,hw⟩;rw[hZ.inf_eq_bot,WL]at cQ;exact cQ
 have hZU:Z.map (eJ (p:=p) (G:=G))⊓U=⊥:=by rw[eq_bot_iff];intro v hv;obtain ⟨Qj,hv2⟩:=WM.mp hv;obtain ⟨w,hw,rfl⟩:=Xi.mp Qj;rw[acL w hw hv2,map_zero];exact X9 _
 obtain ⟨C0,Mv⟩:=Wn (Z.map (eJ (p:=p) (G:=G))⊔U)
 have r9:Z.map (eJ (p:=p) (G:=G))⊔(U⊔C0)=⊤:=by rw[← sup_assoc];exact Mv.sup_eq_top
 have aev:Z.map (eJ (p:=p) (G:=G))⊓(U⊔C0)=⊥:=by
  have d1:=Yr (Z.map (eJ (p:=p) (G:=G))) U;rw[hZU,finrank_bot]at d1;have d2:=Wq Mv;have d3:=Yr U C0
  have d4:=Yr (Z.map (eJ (p:=p) (G:=G)))
    (U⊔C0)
  rw[r9,TU]at d4;rw[← Submodule.finrank_eq_zero];omega
 have hA1:lcs G 1≤(kR Z).comap ZH:=by intro g hg;exact Ze.mpr (oR.mpr ⟨0,Z.zero_mem,(jW.mpr hg).symm⟩)
 have hB1:lcs G 1≤(aaz (U⊔C0)).comap (cI p G):=by intro g hg;apply Ze.mpr;apply Bz.mpr;rw[qJ hg,ofMul_one];exact X9 _
 refine ⟨(kR Z).comap ZH,(aaz (U⊔C0)).comap (cI p G),hA1,hB1,
   ?_,?_,?_,?_,finrank (ZMod p) Z,hz,?_⟩
 ·
   refine le_antisymm ?_ (le_inf hA1 hB1)
   intro g hg
   obtain ⟨hgA,hgB⟩:=P8.mp hg
   obtain ⟨w,hw,hwg⟩:= oR.mp (Ze.mp hgA)
   have hψ:eJ w=ZC (cI p G g):=NW hwg
   have ae7:ZC (cI p G g)∈U⊔C0:=Bz.mp (Ze.mp hgB)
   have hψC:eJ w∈U⊔C0:=by rw[hψ];exact ae7
   have cQ:eJ w∈Z.map (eJ (p:=p) (G:=G))⊓(U⊔C0):=
     WM.mpr ⟨Wl hw,hψC⟩
   rw[aev,WL]at cQ
   have hw0:w=0:=acL w hw (by rw[cQ]; exact U.zero_mem)
   have h1:ZH g=1:=by have h2:=hwg;subst hw0;exact h2.symm
   exact jW.mp h1
 ·
   rw[Yo]
   intro g _
   have hv:ZC (cI p G g)∈Z.map (eJ (p:=p) (G:=G))⊔(U⊔C0):=by rw[r9];exact XD
   obtain ⟨y,hy,c,hc,hyc⟩:=TQ.mp hv
   obtain ⟨w,hw,rfl⟩:=Xi.mp hy
   obtain ⟨a,ha⟩:=jR ((ZK w:lT p G):Abelianization G)
   have haA:a∈(kR Z).comap ZH:=
     Ze.mpr (oR.mpr ⟨w,hw,ha.symm⟩)
   have hψ:eJ w=ZC (cI p G a):=NW ha.symm
   have e:ZC (cI p G (a⁻¹*g))= c:=by rw[YN,WA,ofMul_mul,ofMul_inv, ← hψ, ← hyc,neg_add_cancel_left]
   have hb:a⁻¹*g∈(aaz (U⊔C0)).comap (cI p G):=by apply Ze.mpr;apply Bz.mpr;rw[e];exact hc
   have hm:=VO haA hb
   rwa[mul_inv_cancel_left]at hm
 ·
   intro g hg
   exact Ze.mpr (Bz.mpr (RM hg))
 ·
   intro a ha
   obtain ⟨w, -,hwa⟩:= oR.mp (Ze.mp ha)
   apply jW.mp
   rw[map_pow, ← hwa]
   exact aai _
 ·
   have hZQ:ZB (kR Z)=ZB Z:=by
    symm;apply YA
    refine T9 (λw:Z=> (⟨((ZK w.1:lT p G):
      Abelianization G),oR.mpr ⟨w.1,w.2,rfl⟩⟩:kR Z)) ⟨?_,?_⟩
    · intro w w' h
      have h1:((ZK w.1:lT p G):Abelianization G)=
          ((ZK w'.1:lT p G):Abelianization G):=
        congrArg (λx:kR Z=> (x:Abelianization G)) h
      exact Zm (ZK.injective (Zm h1))
    · rintro ⟨x,hx⟩
      obtain ⟨w,hw,rfl⟩:= oR.mp hx
      exact ⟨⟨w,hw⟩,rfl⟩
   have hZc:ZB Z=p^finrank (ZMod p) Z:=by rw[YO (K:=ZMod p),Xc]
   have e1:=Zr ((kR Z).comap ZH)
   have e2:((kR Z).comap ZH).index =(kR Z).index:=
     Wz (H:=kR Z) jR
   have e3:=Zr (kR Z)
   have e4:=Zr (lcs G 1)
   have hcQ:=uY (G:=G)
   have :Finite (Abelianization G⧸kR Z):=
     Zl (λx:Abelianization G=> (x:Abelianization G⧸kR Z))
       Z1
   have mC:0< (kR Z).index:=Xj Te
   rw[e2]at e1
   rw[← hZc, ← hZQ]
   apply YS mC
   rw[e1, ← e4, ← hcQ, ← e3]
   ring
lemma Ed {A B:Subgroup G} (hB:lcs G 1≤B) (r9:A⊔B=⊤)
    (Qa:∀ a∈A,a^p∈lcs G 1):cD p G≤B:=by
 have hcB:commutator G≤B:=by rw[dE];exact hB
 have:B.Normal:= o8 hcB
 refine sup_le ?_ hcB
 rw[ZE]
 rintro _ ⟨g,rfl⟩
 have hg:g∈A⊔B:=by rw[r9];exact ZQ g
 obtain ⟨a,ha,b,hb,rfl⟩:=Subgroup.mem_sup_of_normal_right.mp hg
 have h1:ZH ((a*b)^p*(b^p)⁻¹)=1:=by
  rw [YN,WA,map_pow,map_pow,YN,OY,
    ← map_pow ZH a p,jW.mpr (Qa a ha),W6,
    mul_inv_cancel]
 have h2:(a*b)^p*(b^p)⁻¹∈B:=hB (jW.mp h1)
 have h3:=B.mul_mem h2 (B.pow_mem hb p)
 rwa[RD]at h3
lemma Lz [Finite G] (hG:IsPGroup p G) {A B:Subgroup G}
    (ND:A⊓B=lcs G 1) (hB:lcs G 1≤B) (r9:A⊔B=⊤)
    (Qa:∀ a∈A,a^p∈lcs G 1) (U:Submodule (ZMod p) (Additive (VQ p G)))
    (hUB:∀ x∈U,∃ b∈B,ZC (cI p G b)=x) {z:ℕ}
    (hz:ZB A=p^z*ZB (lcs G 1)):
    z+finrank (ZMod p) U≤ZP G:=by
 have:Finite (VQ p G):=Zl _ cV
 have hp2:2≤p:=hp.out.two_le
 have hΦ:=Ed hB r9 Qa
 have key:∀ a∈A,∀ b∈B,cI p G a= cI p G b→a∈lcs G 1:=by
  intro a ha b hb hab;have h1:a*b⁻¹∈B:=hΦ (wL.mp hab)
  have h2:a∈B:=by have h3:=B.mul_mem h1 hb;rwa[RD]at h3
  rw[← ND];exact P8.mpr ⟨ha,h2⟩
 have aby:ZB A≤
     ZB (ZF (λa:A=>ZC (cI p G (a:G))))*
       ZB (lcs G 1):=by
   apply jL
   intro a
   let g:{a':A//ZC (cI p G (a':G))=ZC (cI p G (a:G))}→
       lcs G 1:=λy=>
     ⟨(y.1:G)*(a:G)⁻¹,key _ (A.mul_mem y.1.2 (A.inv_mem a.2)) 1 B.one_mem (by
       rw[WO,YN,WA,RA]
       exact ZC.injective y.2)⟩
   have hg:Zv g:=by intro y y' Jr;have h1:(y.1:G)*(a:G)⁻¹=(y'.1:G)*(a:G)⁻¹:= congrArg Y4 Jr;exact Zm (Zm (Wd h1))
   exact Z8 g hg
 have hR:p^z≤ZB (ZF (λa:A=>ZC (cI p G (a:G)))):=by rw[hz]at aby;exact Rj aby XM
 have eW:Zv
     (fun q:ZF (λa:A=>ZC (cI p G (a:G)))×U=>
       (q.1:Additive (VQ p G))+(q.2:Additive (VQ p G))):=by
   rintro ⟨⟨x,a,rfl⟩,y⟩ ⟨⟨x',a',rfl⟩,y'⟩ h
   have h':ZC (cI p G (a:G))+(y:Additive (VQ p G))=
       ZC (cI p G (a':G))+(y':Additive (VQ p G)):=h
   have hd:ZC (cI p G (a:G)) - ZC (cI p G (a':G))=
       (y':Additive (VQ p G)) - y:=by
    rw[sub_eq_sub_iff_add_eq_add,h',add_comm]
   have hd':ZC (cI p G ((a:G)*(a':G)⁻¹))=(y':Additive (VQ p G)) - y:=by rw[YN,WA,ofMul_mul,ofMul_inv, ← sub_eq_add_neg];exact hd
   obtain ⟨b,hb,hbe⟩:=hUB _ (U.sub_mem y'.2 y.2)
   have hpa:cI p G ((a:G)*(a':G)⁻¹)= cI p G b:=
     ZC.injective (hd'.trans hbe.symm)
   have h1:=key _ (A.mul_mem a.2 (A.inv_mem a'.2)) b hb hpa
   have h2:cI p G ((a:G)*(a':G)⁻¹)=1:=qJ h1
   have haa:cI p G (a:G)= cI p G (a':G):=by rw[YN,WA,RA]at h2;exact h2
   have hxa:ZC (cI p G (a:G))=ZC (cI p G (a':G)):=
     congrArg ZC haa
   have Jr :(y:Additive (VQ p G))=y':=by rw[hxa]at h';exact add_left_cancel h'
   exact Vv (Zm hxa) (Zm Jr)
 have c_:=Z8 _ eW
 rw[W3]at c_
 have hUc:ZB U=p^finrank (ZMod p) U:=by rw[YO (K:=ZMod p),Xc]
 have hVc:ZB (Additive (VQ p G))=p^ZP G:=Bd hG
 rw[hUc,hVc]at c_
 have h3:p^(z+finrank (ZMod p) U)≤p^ZP G:=by rw[XX];exact (Zi _ hR).trans c_
 exact g5 hp2 h3
end Summand
section Mult3Cover
variable {m r1 r2 s lam m2 m3 r3 z k:ℕ}
lemma GG {G:FiniteGrp.{0}} (hG:G∈fF m r1 r2 s lam m2 m3 r3 z k):
    z+s≤ r1:=by
 have:Fact (WU 2):=⟨Zk⟩
 obtain ⟨hc,H,hH,L6, -,A,B, -,hB,ND,r9,hHB,Qa,hAc⟩:=hG
 obtain ⟨c_, -, -,gY, -,hs, -,sO, -⟩:=(jY G).mp hc
 have hP:IsPGroup 2 G:=Z9 c_
 obtain ⟨u,hu⟩:=yI H L6
 have dC:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
     lcs G 2:=by
  rw[hu]
  exact hH.le
 have CH:=(jh hP u dC hs.symm).2
 have cT:bY (p:=2) u≤Bq (p:=2) B:=by
  unfold bY;rw[YQ];rintro _ ⟨i,rfl⟩
  exact (rE (p:=2) (K:=B)).mpr
    ⟨u i,hHB (by rw[← hu]; exact ZD ⟨i,rfl⟩),rfl⟩
 have hUB:∀ x∈bY (p:=2) u,∃ b∈B,ZC (cI 2 G b)=x:=
   λx hx =>rE.mp (cT hx)
 have hz:ZB A=2^z*ZB (lcs G 1):=
   hAc.trans (congrArg (λx =>2^z*x) sO.symm)
 have h:=Lz hP ND hB r9 Qa (bY (p:=2) u) hUB hz
 rw[CH,gY]at h
 exact h
lemma I7 {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s lam m2 m3 r3)
    (H :Subgroup G) (hH:(⊤:Subgroup G).lowerCentralSeries 1=
      ⁅H,H⁆⊔(⊤:Subgroup G).lowerCentralSeries 2) (L6:ZP H=s):
    ∃ z k:ℕ,r1≤z+s+lam∧z+s≤ r1∧G∈fF m r1 r2 s lam m2 m3 r3 z k:=by
 have:Fact (WU 2):=⟨Zk⟩
 have hG0:=hG
 obtain ⟨c_, -, -,gY, -, -,GJ,sO, -, -⟩:=hG
 have hP:IsPGroup 2 G:=Z9 c_
 obtain ⟨u,hu⟩:=yI H L6
 have acB:finrank (ZMod 2) (bY (p:=2) u)≤ s:=by
  have h2:finrank (ZMod 2) (bY (p:=2) u)≤Zy (Fin s):=
    finrank_range_le_card (λi=>ZC (cI 2 G (u i)))
  rw[Z3]at h2;exact h2
 obtain ⟨A,B,hA,hB,ND,r9,hUB,Qa,z,hz,hAc⟩:=
   KR hP (bY (p:=2) u) gY GJ acB
 have hHB:H≤B:=by intro h hh;apply hUB;exact y3 (p:=2) u (by rw[hu]; exact hh)
 have DS:=vY hP u
 rw[hu,gY]at DS
 have cQ:G∈fF m r1 r2 s lam m2 m3 r3 z
     (finrank (ZMod 2) (dQ (b9 (p:=2) (G:=G)) (bY (p:=2) u))):=
   ⟨hG0,H,hH,L6,DS,A,B,hA,hB,ND,r9,hHB,Qa,
     hAc.trans (congrArg (λx =>2^z*x) sO)⟩
 exact ⟨z,_,hz,GG cQ,cQ⟩
lemma BG {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s lam m2 m3 r3):
    ∃ z k:ℕ,r1≤z+s+lam∧z+s≤ r1∧G∈fF m r1 r2 s lam m2 m3 r3 z k:=by
 have dY:{k | ∃ H:Subgroup G,(⊤:Subgroup G).lowerCentralSeries 1=
     ⁅H,H⁆⊔(⊤:Subgroup G).lowerCentralSeries 2∧ZP H=k}.Nonempty:=
   ⟨_,⊤,(sup_eq_left.mpr (bC (by norm_num):lcs G 2≤lcs G 1)).symm,rfl⟩
 obtain ⟨H,hH,hk⟩:=Ww dY
 have hG0:=hG
 obtain ⟨-, -, -, -, -,hs, -⟩:=hG0
 exact I7 hG H hH (hk.trans hs)
end Mult3Cover
end Mult3
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section NSer
variable {G:Type u} [Group G]
structure afH (F:ℕ→ Subgroup G):Prop where
  normal:∀ i,(F i).Normal
  succ_le:∀ i,F (i+1)≤F i
  afF:∀ a b,⁅F a,F b⁆≤F (a+b+1)
variable {F:ℕ→ Subgroup G}
lemma NA (g:G):g∈lcs G 0:=by rw[lcs_zero];exact ZQ g
abbrev grK (F:ℕ→ Subgroup G) (i:ℕ):Subgroup (F i):=(F (i+1)).subgroupOf (F i)
abbrev GrL (F:ℕ→ Subgroup G) (i:ℕ):Type u:=Additive (jM 0 (F i) (grK F i))
instance aee [Finite G] (F:ℕ→ Subgroup G) (i:ℕ):Finite (GrL F i):=by
 have:Finite (jM 0 (F i) (grK F i)):=
   Zl _ (j9 (p:=0) (grK F i))
 exact inferInstanceAs (Finite (Additive (jM 0 (F i) (grK F i))))
section Remark26
variable {p:ℕ}
end Remark26
lemma aZ.sD {p c:ℕ} {r :Fin c→ℕ}
    {a:aR c r→ℕ} {g:aR c r→G} (S:aZ p a g) (i:Fin c)
    (j v:Fin (r i)) (h:j.val≤v.val):(S.dG ⟨i,j⟩ ⟨i,v⟩).val=0:=
  S.Dx.supp ⟨i,j⟩ ⟨i,v⟩ (Um _) (λh'=> (not_lt.mpr h) h'.2)
lemma tj {i n:ℕ} (X:Fin n→G) (hX:∀ v,X v∈lcs G i)
    (d6:ZA (ZF λv=>
      (YC (⟨X v,hX v⟩:lcs G i):fD G i))=⊤):
    lcs G i≤ZA (ZF X)⊔lcs G (i+1):=by
  intro x hx
  have N4:(ZA (ZF λv=> (⟨X v,hX v⟩:lcs G i))).map
      (ZG ((lcs G (i+1)).subgroupOf (lcs G i)))=⊤:=by
    rw[XV, ← Wi]
    exact d6
  have cQ:ZG ((lcs G (i+1)).subgroupOf (lcs G i)) (⟨x,hx⟩:lcs G i)∈
      (ZA (ZF λv=> (⟨X v,hX v⟩:lcs G i))).map
        (ZG ((lcs G (i+1)).subgroupOf (lcs G i))):=by
    rw[N4]
    exact ZQ _
  obtain ⟨y,hy,hyx⟩:=Zp.mp cQ
  rw [Yh,Yh,W5,
    ZU]at hyx
  have cT:(ZA (ZF λv=> (⟨X v,hX v⟩:lcs G i))).map
      (lcs G i).subtype≤ZA (ZF X):=by
    rw[XV,ZE]
    rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
    exact ZD ⟨v,rfl⟩
  have hyc:(y:G)∈ZA (ZF X):= cT ⟨y,hy,rfl⟩
  have e:x =(y:G)*((y⁻¹*⟨x,hx⟩:lcs G i):G):=by simp
  rw[e]
  exact VO hyc hyx
end NSer
section Breadth
variable {C M N:Type*} [AddCommGroup M] [AddCommGroup N]
end Breadth
section GrBreadth
variable {G:Type u} [Group G] {F:ℕ→ Subgroup G}
end GrBreadth
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section LfRecover
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
end LfRecover
section LfCore
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
lemma aay {β1:L1→*L1→*L2} {β2:L2→*L1→*L3} (hJ:f7 β1 β2)
    (C:Subgroup L1) (aej:ZA {w | ∃ u∈C,∃ v∈C,β1 u v=w}=⊤)
    (B7:ZA {w | ∃ z x,β2 z x =w}=⊤):
    ZA {w | ∃ z,∃ u∈C,β2 z u=w}=⊤:=by
  set K:=ZA {w | ∃ z,∃ u∈C,β2 z u=w} with hK
  have hx:∀ x:L1,∀ z:L2,β2 z x∈K:=by
   intro x
   have cT:ZA {w | ∃ u∈C,∃ v∈C,β1 u v=w}≤K.comap (β2.flip x):=by
     rw[ZE];rintro _ ⟨u,hu,v,hv,rfl⟩;rw[Xk,Ze,YH];have e:=hJ u v x;have hA:β2 (β1 v x) u∈K:=ZD ⟨_,u,hu,rfl⟩;have hB:β2 (β1 x u) v∈K:=ZD ⟨_,v,hv,rfl⟩
     have e':β2 (β1 u v) x =(β2 (β1 v x) u*β2 (β1 x u) v)⁻¹:=by rw[Uq]at e;exact TD e
     rw[e'];exact K.inv_mem (K.mul_mem hA hB)
   rw[aej]at cT;intro z;have h:= cT (ZQ z);rwa[Ze,YH]at h
  rw[Yo, ← B7,ZE]
  rintro _ ⟨z,x,rfl⟩
  exact hx x z
lemma ov (G:Type u) [Group G]:Zt (jT G):=
  YP ((lcs G 3).subgroupOf (lcs G 2))
lemma JS (G:Type u) [Group G]:
    ZA {w | ∃ z x,GR G z x =w}=⊤:=by
  set K:=ZA {w | ∃ z x,GR G z x =w} with hK
  have cT:⁅lcs G 1,(⊤:Subgroup G)⁆≤(K.comap (jT G)).map (lcs G 2).subtype:=by rw[Subgroup.commutator_def,ZE];rintro _ ⟨w,hw,y, -,rfl⟩;refine Zp.2 ⟨vV ⟨w,hw⟩ y,?_,rfl⟩;rw[Ze, ← rT];exact ZD ⟨_,_,rfl⟩
  rw[Yo]
  intro q _
  obtain ⟨w,rfl⟩:= ov G q
  obtain ⟨w',Gi,hww⟩:=Zp.1 (cT w.2)
  have:w'=w:=Zm hww
  rw[← this]
  exact Gi
end LfCore
section LfTransport
lemma FO {G:Type u} [Group G] {L1:Type*} [CommGroup L1]
    (e1:Abelianization G≃*L1) {r s:ℕ} (X:Fin r→G) {a:G}
    (ha:a∈ZA (X '' {j | (j:ℕ)<s})):
    e1 (ZH a)∈
      ZA ((λj=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}):=by
  have cT:ZA (X '' {j | (j:ℕ)<s})≤
      (ZA ((λj=>e1 (ZH (X j))) '' {j | (j:ℕ)<s})).comap
        (e1.toMonoidHom.comp ZH):=by
    rw[ZE]
    rintro _ ⟨j,hj,rfl⟩
    rw[Xk,Ze]
    exact ZD ⟨j,hj,rfl⟩
  exact Ze.mp (cT ha)
lemma Ee {G:Type u} [Group G] {L1 L2:Type*} [CommGroup L1] [CommGroup L2]
    (e1:Abelianization G≃*L1) (e2:g8 G≃*L2) {r s:ℕ} (X:Fin r→G)
    (dC:lcs G 1≤⁅ZA (X '' {j | (j:ℕ)<s}),
      ZA (X '' {j | (j:ℕ)<s})⁆⊔lcs G 2):
    Subgroup.closure {w | ∃ u∈ZA
        ((λj=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}),
      ∃ u'∈ZA ((λj=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}),
        rF e1 e2 u u'=w}=⊤:=by
  set K :=ZA {w | ∃ u∈ZA
        ((λj=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}),
      ∃ u'∈ZA ((λj=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}),
        rF e1 e2 u u'=w} with hK
  have hM :lcs G 1≤(K.comap (e2.toMonoidHom.comp (gC G))).map (lcs G 1).subtype:=by
   refine dC.trans (sup_le ?_ ?_)
   · rw [YD]
     intro a ha b hb
     refine Zp.2 ⟨cw a b,?_,rfl⟩
     rw[Ze,Y7]
     have e:e2.toMonoidHom (gC G (cw a b))=
         rF e1 e2 (e1 (ZH a)) (e1 (ZH b)):=
       (EZ e1 e2 a b).symm
     rw[e]
     exact ZD ⟨_,FO e1 X ha,_,FO e1 X hb,rfl⟩
   · intro x hx
     have Mj:x∈lcs G 1:=bC (by norm_num) hx
     refine Zp.2 ⟨⟨x,Mj⟩,?_,rfl⟩
     rw[Ze,Y7]
     have h1:gC G ⟨x,Mj⟩=1:=(j6 _).2 hx
     rw[h1,WO]
     exact K.one_mem
  rw[Yo]
  intro q _
  obtain ⟨w,hw⟩:=n6 (e2.symm q)
  obtain ⟨w',Gi,hww⟩:=Zp.1 (hM w.2)
  have aeU:w'=w:=Zm hww
  rw[aeU,Ze,Y7,hw]at Gi
  simpa using Gi
lemma QH {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2]
    [CommGroup L3] (e1:Abelianization G≃*L1) (e2:g8 G≃*L2) (e3:po G≃*L3):
    ZA {w | ∃ z x,vN e1 e2 e3 z x =w}=⊤:=by
  have cT:ZA {w | ∃ z x,GR G z x =w}≤
      (ZA {w | ∃ z x,vN e1 e2 e3 z x =w}).comap e3.toMonoidHom:=by
    rw[ZE]
    rintro _ ⟨z,x,rfl⟩
    rw[Xk,Ze]
    refine ZD ⟨e2 z,e1 x,?_⟩
    simp[q5]
  rw[JS G]at cT
  rw[Yo]
  intro q _
  have h:= cT (ZQ (e3.symm q))
  rw[Ze]at h
  simpa using h
lemma Ql {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2]
    [CommGroup L3] (e1:Abelianization G≃*L1) (e2:g8 G≃*L2) (e3:po G≃*L3)
    {r s:ℕ} (X:Fin r→G)
    (dC:lcs G 1≤⁅ZA (X '' {j | (j:ℕ)<s}),
      ZA (X '' {j | (j:ℕ)<s})⁆⊔lcs G 2):
    Subgroup.closure {w | ∃ z,∃ u∈ZA
        ((λj=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}),
      vN e1 e2 e3 z u=w}=⊤:=
  aay (Kk e1 e2 e3) _ (Ee e1 e2 X dC) (QH e1 e2 e3)
def Ew {L1 L2:Type*} [CommGroup L1] [CommGroup L2] (L3:Type*) [CommGroup L3] {r :ℕ}
    (s:ℕ) (g:Fin r→ L1) (D:Finset (Fin r×Fin r)) (v:Fin r×Fin r→ L2):
    Set ((L1→*L1→*L2)×(L2→*L1→*L3)):=
  {β | g9 β.1∧
    ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
      ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
    f7 β.1 β.2∧
    ZA
      {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),β.2 z u=w}=⊤∧
    ∀ q∈D,β.1 (g q.1) (g q.2)=v q}
lemma aa8 {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2]
    [CommGroup L3] (e1:Abelianization G≃*L1) (e2:g8 G≃*L2) (e3:po G≃*L3)
    {r s:ℕ} (X:Fin r→G) (g:Fin r→ L1) (hg:∀ j,e1 (ZH (X j))=g j)
    (dC:lcs G 1≤⁅ZA (X '' {j | (j:ℕ)<s}),
      ZA (X '' {j | (j:ℕ)<s})⁆⊔lcs G 2)
    (D:Finset (Fin r×Fin r)) (v:Fin r×Fin r→ L2)
    (hv:∀ q∈D,e2 (gC G (cw (X q.1) (X q.2)))=v q):
    (rF e1 e2,vN e1 e2 e3)∈Ew L3 s g D v:=by
  have hgX:g=λj=>e1 (ZH (X j)):= funext λj=> (hg j).symm
  subst hgX
  rw[Ew,UO]
  refine ⟨acA e1 e2,Ee e1 e2 X dC,Kk e1 e2 e3,
    Ql e1 e2 e3 X dC,λq hq=>?_⟩
  show rF e1 e2 (e1 (ZH (X q.1))) (e1 (ZH (X q.2)))=v q
  rw[EZ]
  exact hv q hq
end LfTransport
section LfPresent
def lD {n:ℕ} (p:ℕ) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) (j:Fin n):Fin n→ℤ:=
  λi=>if i=j then (p:ℤ)^a j else if i<j then -(b j i:ℤ) else 0
def iJ {n:ℕ} (p:ℕ) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):AddSubgroup (Fin n→ℤ):=
  AddSubgroup.closure (ZF (lD p a b))
lemma aa_ {n p:ℕ} (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) (j:Fin n):
    lD p a b j j=(p:ℤ)^a j:=by
 unfold lD
 rw[if_pos rfl]
lemma QZ {n p:ℕ} (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) {i j:Fin n} (h:j< i):
    lD p a b j i=0:=by
 unfold lD
 rw[if_neg h.ne',if_neg (not_lt.mpr h.le)]
lemma abE {n p:ℕ} (hp:0<p) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ)
    (x :Fin n→ℤ):∃ w:Fin n→ℤ,(∀ j,0≤w j∧w j< (p:ℤ)^a j)∧
      x - w∈iJ p a b:=by
 have key :∀ k:ℕ,∃ w:Fin n→ℤ,
     (∀ j:Fin n,n≤(j:ℕ)+k→0≤w j∧w j< (p:ℤ)^a j)∧
       x - w∈iJ p a b:=by
  intro k
  induction k with
  | zero=>
    refine ⟨x,λj hj=>absurd hj (by have:=j.isLt; omega),?_⟩
    rw[sub_self]
    exact (iJ p a b).zero_mem
  | succ k ih=>
    obtain ⟨w,hw,hx⟩:=ih
    by_cases hk:k<n
    · obtain ⟨jk,afD⟩:∃ jk:Fin n,(jk:ℕ)=n - 1 - k:=⟨⟨n - 1 - k,by omega⟩,rfl⟩
      have acN:(0:ℤ)< (p:ℤ)^a jk:=Y8 (by exact_mod_cast hp) _
      obtain ⟨q,hq⟩:∃ q:ℤ,q=w jk/(p:ℤ)^a jk:=⟨_,rfl⟩
      refine ⟨w - q•lD p a b jk,λj hj=>?_,?_⟩
      · by_cases F3:j=jk
        · rw[F3]
          have e:(w - q•lD p a b jk) jk=w jk % (p:ℤ)^a jk:=by rw[Sh,SD,aa_,smul_eq_mul,hq];have h:=Int.mul_ediv_add_emod (w jk) ((p:ℤ)^a jk);linear_combination -h
          rw[e]
          exact ⟨Oy _ acN.ne',OU _ acN⟩
        · have dY:(j:ℕ)≠n - 1 - k:=λh=>F3 (YU (h.trans afD.symm))
          have f8:jk<j:=XQ.mpr (by omega)
          have h0:(w - q•lD p a b jk) j=w j:=by rw[Sh,SD,QZ a b f8,smul_zero,sub_zero]
          rw[h0]
          exact hw j (by omega)
      · have e:x - (w - q•lD p a b jk)=(x - w)+q•lD p a b jk:=by abel
        rw[e]
        have cQ:lD p a b jk∈iJ p a b:=AddSubgroup.subset_closure ⟨jk,rfl⟩
        exact (iJ p a b).add_mem hx (zsmul_mem cQ q)
    · exact ⟨w,λj hj=>hw j (by omega),hx⟩
 obtain ⟨w,hw,hx⟩:=key n
 exact ⟨w,λj=>hw j (by omega),hx⟩
lemma GA {n p:ℕ} (hp:0<p) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):
    Zt (λe:(j:Fin n)→Fin (p^a j)=>
      (ZS (λj=> ((e j:ℕ):ℤ)):(Fin n→ℤ)⧸iJ p a b)):=by
    intro q
    obtain ⟨x,rfl⟩:=UZ q
    obtain ⟨w,hw,hxw⟩:=abE hp a b x
    have adt:∀ j,((w j).toNat:ℤ)=w j:=λj=>Int.toNat_of_nonneg (hw j).1
    have f8:∀ j,(w j).toNat<p^a j:=by
     intro j
     have h1:((w j).toNat:ℤ)< ((p^a j:ℕ):ℤ):=by rw[adt j,Nat.cast_pow];exact (hw j).2
     exact_mod_cast h1
    refine ⟨λj=> ⟨(w j).toNat,f8 j⟩,?_⟩
    have abZ:(λj=> (((w j).toNat:ℕ):ℤ))=w:= funext adt
    show ZS (λj=> (((w j).toNat:ℕ):ℤ))=ZS x
    rw[abZ,O2]
    have e: -w+x =x - w:=by abel
    rw[e]
    exact hxw
lemma nJ {n p:ℕ} (a:Fin n→ℕ):
    ZB ((j:Fin n)→Fin (p^a j))=p^∑ j,a j:=by
 rw[YF,OQ]
 simp only[Z3]
 rw[XF]
lemma n3 {n p:ℕ} (hp:0<p) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):
    Finite ((Fin n→ℤ)⧸iJ p a b)∧
      ZB ((Fin n→ℤ)⧸iJ p a b)≤p^∑ j,a j:=by
 have kq:=GA hp a b
 refine ⟨Zl _ kq,?_⟩
 rw[← nJ (p:=p) a]
 exact YW _ kq
variable {L:Type*} [CommGroup L]
def j4 {n:ℕ} (y:Fin n→ L):(Fin n→ℤ)→+Additive L where
  toFun x:=∑ j,x j•ZC (y j)
  map_zero':=by simp
  map_add' x x':=by simp only[Vz,add_smul,WG]
lemma z4 {n:ℕ} (y:Fin n→ L) (x:Fin n→ℤ):
    j4 y x =∑ j,x j•ZC (y j):=rfl
lemma r4 {n:ℕ} (y:Fin n→ L) (j:Fin n):
    j4 y (Y6 j 1)=ZC (y j):=by
 rw[z4,Uz j]
 · simp
 · intro i _ hi
   simp[hi]
 · intro h
   exact absurd (Zd j) h
lemma abu {n p:ℕ} (y:Fin n→ L) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) (j:Fin n):
    j4 y (lD p a b j)=((p:ℤ)^a j)•ZC (y j) -
      ∑ i∈Za.filter (λi=>i<j),(b j i:ℤ)•ZC (y i):=by
  have hpt:∀ i,lD p a b j i•ZC (y i)=
      (if i=j then ((p:ℤ)^a i)•ZC (y i) else 0) -
        (if i<j then (b j i:ℤ)•ZC (y i) else 0):=by
    intro i
    unfold lD
    by_cases h1:i=j
    · subst h1
      simp
    · by_cases h2:i<j
      · simp[h1,h2]
      · simp[h1,h2]
  rw [z4,Z5 rfl (λi _=>hpt i),R5,
    Finset.sum_ite_eq',if_pos (Zd j),Xn]
lemma E9 {n p:ℕ} (y:Fin n→ L) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ)
    (j :Fin n) (nV:(p^a j)•ZC (y j)=
      ∑ i∈Za.filter (λi=>i<j),b j i•ZC (y i)):
    j4 y (lD p a b j)=0:=by
  rw[abu, ← Nat.cast_pow,natCast_zsmul]
  simp only[natCast_zsmul]
  rw[nV,sub_self]
lemma MZ [Finite L] {n p:ℕ} (hp:0<p) (a:Fin n→ℕ)
    (b:Fin n→Fin n→ℕ) (y:Fin n→ L) (hy:ZA (ZF y)=⊤)
    (hL:ZB L=p^∑ j,a j) (nV:∀ j,j4 y (lD p a b j)=0):
    ∃ φ :((Fin n→ℤ)⧸iJ p a b)≃+Additive L,
      (∀ j,φ (ZS (Y6 j 1))=ZC (y j))∧
        ∀ x,φ (ZS x)=j4 y x:=by
 have cT:iJ p a b≤(j4 y).ker :=by rw[iJ,AddSubgroup.closure_le];rintro _ ⟨j,rfl⟩;exact AddMonoidHom.mem_ker.2 (nV j)
 let φ:= O3 (iJ p a b) (j4 y) cT
 have hs :∀ z:L,∃ x,j4 y x =ZC z:=by
  let T :Subgroup L:=
    { carrier :={z | ∃ x,j4 y x =ZC z}
      mul_mem':=by rintro z z' ⟨x,hx⟩ ⟨x',p8⟩;exact ⟨x+x',by rw[map_add,hx,p8,ofMul_mul]⟩
      one_mem':=⟨0,by rw[map_zero,ofMul_one]⟩
      inv_mem':=by
        rintro z ⟨x,hx⟩
        exact ⟨-x,by rw[map_neg,hx,ofMul_inv]⟩ }
  have hT:ZA (ZF y)≤T:=by rw[ZE];rintro _ ⟨j,rfl⟩;exact ⟨Y6 j 1,r4 y j⟩
  rw[hy]at hT;intro z;obtain ⟨x,hx⟩:=hT (ZQ z);exact ⟨x,hx⟩
 have kq:Zt φ:=by intro z;obtain ⟨x,hx⟩:=hs (ZK z);exact ⟨ZS x,hx⟩
 obtain ⟨Cv,c_⟩:=n3 hp a b
 have hLA:ZB L=ZB (Additive L):=YA ZC
 have abY:TA φ:=by
  refine (Tf φ).2 ⟨kq,le_antisymm ?_ ?_⟩
  · rw[← hLA,hL]
    exact c_
  · exact YW φ kq
 refine ⟨AddEquiv.ofBijective φ abY,λj=>?_,λx =>rfl⟩
 have h1:φ (ZS (Y6 j 1))=j4 y (Y6 j 1):=rfl
 show φ (ZS (Y6 j 1))=ZC (y j)
 rw[h1,r4]
lemma Jp {n p:ℕ} (hp:0<p) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ)
    (φ:((Fin n→ℤ)⧸iJ p a b)≃+Additive L) (hL:ZB L=p^∑ j,a j)
    (e e':Fin n→ℕ) (he:∀ j,e j<p^a j) (he':∀ j,e' j<p^a j)
    (h :(ZS (λj=> (e j:ℤ)):(Fin n→ℤ)⧸iJ p a b)=
      ZS (λj=> (e' j:ℤ))):e=e':=by
  have c_:ZB ((j:Fin n)→Fin (p^a j))=
      ZB ((Fin n→ℤ)⧸iJ p a b):=by
   rw[nJ, ← hL]
   exact (YA (ZC:L≃ Additive L)).trans
     (YA φ.toEquiv).symm
  have abY:=(Tf _).2 ⟨GA hp a b,c_⟩
  have key:(λj=> (⟨e j,he j⟩:Fin (p^a j)))=λj=> ⟨e' j,he' j⟩:=abY.1 h
  funext j
  exact congrArg SP (congrFun key j)
end LfPresent
section LfSimsLift
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
  {g:aR c r→G}
lemma aZ.vG (S:aZ p a g) (i:Fin c) {x:G}
    (hx:x∈lcs G i):x∈A7 g i (r i):=by
 have h:=tj (λv:Fin (r i)=>g ⟨i,v⟩)
   (λv=>S.mem ⟨i,v⟩) (S.gen i) hx
 have qo:ZA (ZF λv:Fin (r i)=>g ⟨i,v⟩)≤
     ZA {x | ∃ v:Fin (r i),v.val< r i∧g ⟨i,v⟩=x}:=by
   apply ZW
   rintro _ ⟨v,rfl⟩
   exact ⟨v,v.isLt,rfl⟩
 exact sup_le_sup_right qo (lcs G ((i:ℕ)+1)) h
lemma aZ.oB (S:aZ p a g) (i:Fin c) {x:G}
    (hx:x∈lcs G i):
    x = cZ g (λh=> (S.nf.coord x h).val) i*
      (ZV λu:Fin c=>
        if i<u then cZ g (λh=> (S.nf.coord x h).val) u else 1).prod:=by
  obtain ⟨Ni,qu⟩:=S.nf.rS i (r i) x (S.vG i hx)
  refine qu.symm.trans
    (kC c (cZ g λh=> (S.nf.coord x h).val) i λu hu=>?_)
  unfold cZ
  refine WC λz hz=>?_
  rw[XG]at hz
  obtain ⟨v,rfl⟩:=hz
  have h0:(S.nf.coord x ⟨u,v⟩).val=0:=Ni ⟨u,v⟩ (XC hu)
  show g ⟨u,v⟩^(S.nf.coord x ⟨u,v⟩).val=1
  rw[h0,XB]
def wT (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩)
    (dc:(h:aR c r)→Fin (p^a h)):(h:aR c r)→Fin (p^a h)
  | ⟨i',v⟩=>if hh:i'=i then ⟨e (hh▸v),by subst hh; exact he v⟩
      else if i< i' then dc ⟨i',v⟩ else ⟨0,Y8 hp _⟩
lemma Q7 (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩)
    (dc:(h:aR c r)→Fin (p^a h)) (v:Fin (r i)):
    (wT hp i e he dc ⟨i,v⟩).val=e v:=by
 rw[wT,dif_pos rfl]
 try rfl
lemma abr (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩)
    (dc:(h:aR c r)→Fin (p^a h)) {u:Fin c} (hu:u< i) (v:Fin (r u)):
    (wT hp i e he dc ⟨u,v⟩).val=0:=by
 rw[wT,dif_neg hu.ne,if_neg (not_lt.mpr hu.le)]
lemma abq (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩)
    (dc:(h:aR c r)→Fin (p^a h)) {u:Fin c} (hu:i<u) (v:Fin (r u)):
    wT hp i e he dc ⟨u,v⟩=dc ⟨u,v⟩:=by
 rw[wT,dif_neg hu.ne',if_pos hu]
lemma aZ.AG (S:aZ p a g) (hp:0<p) (i:Fin c)
    (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩) {d:G} (hd:d∈lcs G ((i:ℕ)+1))
    (hlast:(i:ℕ)+1<c∨lcs G ((i:ℕ)+1)=⊥) (v:Fin (r i)):
    (S.nf.coord ((ZV λw=>g ⟨i,w⟩^e w).prod*d) ⟨i,v⟩).val=e v:=by
  have hdi:d∈lcs G i:=bC (Xb _) hd
  have adl:jI g (λh=> (S.nf.coord d h).val)=d:=
    (S.nf.rS i (r i) d (S.vG i hdi)).2
  have hdc:∀ h:aR c r,h.1≤ i→(S.nf.coord d h).val=0:=by
   rcases hlast with h1 | tB
   · intro h hh
     have r9:=(S.nf.rS ⟨(i:ℕ)+1,h1⟩ (r ⟨(i:ℕ)+1,h1⟩) d
       (S.vG ⟨(i:ℕ)+1,h1⟩ hd)).1
     exact r9 h (XC (XQ.mpr (VK (T8.mp hh))))
   · have hd1:d=1:=by rw[tB]at hd;exact WX.mp hd
     intro h _
     have hZ:jI g (λh=> ((⟨0,Y8 hp _⟩:Fin (p^a h)):ℕ))=1:=by
       unfold jI;refine WC λz hz=>?_
       rw[XG]at hz;obtain ⟨u,rfl⟩:=hz;unfold cZ;refine WC λz hz=>?_
       rw[XG]at hz;obtain ⟨w,rfl⟩:=hz;exact XB _
     have hu:S.nf.coord (jI g (λh=> ((⟨0,Y8 hp _⟩:Fin (p^a h)):ℕ)))=
         λh=> ⟨0,Y8 hp _⟩:=S.nf.uniq _
     rw[hZ, ← hd1]at hu
     rw[hu]
  obtain ⟨E,hE⟩:∃ E,E=wT hp i e he (S.nf.coord d):=⟨_,rfl⟩
  have hEi:∀ w,(E ⟨i,w⟩).val=e w:=by intro w;rw[hE];exact Q7 hp i e he _ w
  have afm:∀ u,u< i→∀ w,(E ⟨u,w⟩).val=0:=by intro u hu w;rw[hE];exact abr hp i e he _ hu w
  have afe:∀ u,i<u→∀ w,E ⟨u,w⟩=S.nf.coord d ⟨u,w⟩:=by intro u hu w;rw[hE];exact abq hp i e he _ hu w
  have hs:=kC c (cZ g λh=> (E h).val) i λu hu=>by
    unfold cZ;refine WC λz hz=>?_
    rw[XG]at hz;obtain ⟨w,rfl⟩:=hz;show g ⟨u,w⟩^(E ⟨u,w⟩).val=1;rw[afm u hu w,XB]
  have hd':=kC c (cZ g λh=> (S.nf.coord d h).val) i λu hu=>by
    unfold cZ;refine WC λz hz=>?_
    rw[XG]at hz;obtain ⟨w,rfl⟩:=hz;show g ⟨u,w⟩^(S.nf.coord d ⟨u,w⟩).val=1;rw[hdc ⟨u,w⟩ hu.le,XB]
  have uZ:cZ g (λh=> (S.nf.coord d h).val) i=1:=by
    unfold cZ;refine WC λz hz=>?_
    rw[XG]at hz;obtain ⟨w,rfl⟩:=hz;show g ⟨i,w⟩^(S.nf.coord d ⟨i,w⟩).val=1;rw[hdc ⟨i,w⟩ YJ,XB]
  have hbi:cZ g (λh=> (E h).val) i=(ZV λw=>g ⟨i,w⟩^e w).prod:=by simp only[cZ,hEi]
  have f9:(ZV λu:Fin c=>
        if i<u then cZ g (λh=> (E h).val) u else 1).prod=
      (ZV λu:Fin c=>
        if i<u then cZ g (λh=> (S.nf.coord d h).val) u else 1).prod:=by
    congr 2
    funext u
    by_cases hu:i<u
    · rw[if_pos hu,if_pos hu]
      simp only[cZ,afe u hu]
    · rw[if_neg hu,if_neg hu]
  have hdd:d=(ZV λu:Fin c=>
        if i<u then cZ g (λh=> (S.nf.coord d h).val) u else 1).prod:=by
    have h2:=adl.symm.trans hd'
    rwa[uZ,W6]at h2
  have aek :jI g (λh=> (E h).val)=(ZV λw=>g ⟨i,w⟩^e w).prod*d:=by
    calc jI g (λh=> (E h).val)
        = cZ g (λh=> (E h).val) i*(ZV λu:Fin c=>
          if i<u then cZ g (λh=> (E h).val) u else 1).prod:=hs
      _=_:=by rw[hbi,f9, ← hdd]
  have hu:=S.nf.uniq E
  rw[aek]at hu
  rw[hu]
  exact hEi v
lemma aZ.Da (S:aZ p a g) (hp:0<p) (i:Fin c)
    (hlast:(i:ℕ)+1<c∨lcs G ((i:ℕ)+1)=⊥):
    ZB (fD G i)=p^∑ v:Fin (r i),a ⟨i,v⟩:=by
 have hB:∀ e:(v:Fin (r i))→Fin (p^a ⟨i,v⟩),
     (ZV λw=>g ⟨i,w⟩^(e w).val).prod∈lcs G i:=λe=>
   W8 _ λz hz=>by rw[XG]at hz;obtain ⟨w,rfl⟩:=hz;exact Xy _ (S.mem ⟨i,w⟩) _
 let β:((v:Fin (r i))→Fin (p^a ⟨i,v⟩))→ fD G i:=λe=>
   YC (⟨(ZV λw=>g ⟨i,w⟩^(e w).val).prod,hB e⟩:lcs G i)
 have eW :Zv β:=by
  intro e e' hee
  have afb:(YC (⟨(ZV λw=>g ⟨i,w⟩^(e w).val).prod,hB e⟩:
      lcs G i):fD G i)=
      YC (⟨(ZV λw=>g ⟨i,w⟩^(e' w).val).prod,hB e'⟩:
        lcs G i):=hee
  have h1:=ZU.mp (W5.mp afb)
  have hd:((ZV λw=>g ⟨i,w⟩^(e w).val).prod)⁻¹*
      (ZV λw=>g ⟨i,w⟩^(e' w).val).prod∈lcs G ((i:ℕ)+1):=h1
  funext v;apply YU;have l9:=S.AG hp i (λw=> (e w).val) (λw=> (e w).isLt) hd hlast v
  have vQ:=S.AG hp i (λw=> (e' w).val) (λw=> (e' w).isLt)
    (Yn _) hlast v
  beta_reduce at l9 vQ;rw[Ud]at vQ;rw[mul_inv_cancel_left]at l9;exact l9.symm.trans vQ
 have kq : Zt β:=by
  intro q;obtain ⟨⟨x,hx⟩,rfl⟩:=Z1 q;refine ⟨λw=>S.nf.coord x ⟨i,w⟩,?_⟩
  show (YC _:fD G i)=YC _;rw[W5,ZU];have hl:=S.oB i hx;have f9:=mD g S.mem (λh=> (S.nf.coord x h).val) i
  show (cZ g (λh=> (S.nf.coord x h).val) i)⁻¹*x∈lcs G ((i:ℕ)+1)
  have e1 : (cZ g (λh=> (S.nf.coord x h).val) i)⁻¹*x =
      (ZV λu:Fin c=>if i<u then
        cZ g (λh=> (S.nf.coord x h).val) u else 1).prod:=by
    calc _ = (cZ g (λh=> (S.nf.coord x h).val) i)⁻¹*
          (cZ g (λh=> (S.nf.coord x h).val) i*(ZV λu:Fin c=>
            if i<u then cZ g (λh=> (S.nf.coord x h).val) u else 1).prod):=by
          rw[← hl]
      _=_:=inv_mul_cancel_left _ _
  rw[e1];exact f9
 rw [← YA (T9 β ⟨eW,kq⟩),YF,
   OQ]
 simp only[Z3]
 rw[XF]
lemma Ie {K:Subgroup G} {M:Type*} [Monoid M] (π:K→*M) {n:ℕ}
    (f:Fin n→G) (hf:∀ v,f v∈K) (h:(ZV f).prod∈K):
    π ⟨(ZV f).prod,h⟩=(ZV λv=>π ⟨f v,hf v⟩).prod:=by
  have e:(⟨(ZV f).prod,h⟩:K)=(ZV λv=> (⟨f v,hf v⟩:K)).prod:=by apply Zm;rw[SubmonoidClass.coe_list_prod,UE];try rfl
  rw[e,Rr,UE]
  try rfl
lemma aZ.pO (S:aZ p a g) (i:Fin c) {L:Type*} [CommGroup L]
    (π:lcs G i→*L) (kB:∀ x:lcs G i,(x:G)∈lcs G ((i:ℕ)+1)→π x =1)
    (e:Fin (r i)→ℕ) {d:G} (hd:d∈lcs G ((i:ℕ)+1)) {x:G} (hx:x∈lcs G i)
    (D5:x =(ZV λv=>g ⟨i,v⟩^e v).prod*d):
    π ⟨x,hx⟩=∏ v,π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩^e v:=by
  have hf:∀ v,g ⟨i,v⟩^e v∈lcs G i:=λv=>Xy _ (S.mem ⟨i,v⟩) _
  have hB:(ZV λv=>g ⟨i,v⟩^e v).prod∈lcs G i:=
    W8 _ λz hz=>by rw[XG]at hz;obtain ⟨v,rfl⟩:=hz;exact hf v
  have hdi:d∈lcs G i:=bC (Xb _) hd
  have e1:(⟨x,hx⟩:lcs G i)=⟨_,hB⟩*⟨d,hdi⟩:=Zm D5
  rw[e1,YN,kB ⟨d,hdi⟩ hd,Ud,Ie π _ hf hB,O1]
  refine Tw rfl λv _=>?_
  rw[← map_pow]
  exact congrArg π (Zm (by simp))
lemma aZ.abt (S:aZ p a g) (i:Fin c) {L:Type*} [CommGroup L]
    (π:lcs G i→*L) (kB:∀ x:lcs G i,(x:G)∈lcs G ((i:ℕ)+1)→π x =1)
    (j:Fin (r i)):
    π ⟨g ⟨i,j⟩,S.mem ⟨i,j⟩⟩^(p^a ⟨i,j⟩)=
      ∏ v∈Za.filter (λv:Fin (r i)=>v<j),
        π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩^(S.dG ⟨i,j⟩ ⟨i,v⟩).val:=by
  have hpow:=S.Dx.pow i j
  have f9:=mD g S.mem (λh=> (S.dG ⟨i,j⟩ h).val) i
  have cQ:g ⟨i,j⟩^p^a ⟨i,j⟩∈lcs G i:=Xy _ (S.mem ⟨i,j⟩) _
  have hb:=S.pO i π kB (λv=> (S.dG ⟨i,j⟩ ⟨i,v⟩).val) f9 cQ hpow
  rw[← map_pow]
  have e1:(⟨g ⟨i,j⟩,S.mem ⟨i,j⟩⟩:lcs G i)^(p^a ⟨i,j⟩)=⟨_,cQ⟩:=
    Zm (V6 _ _)
  rw[e1,hb,Finset.prod_filter]
  refine Tw rfl λv _=>?_
  by_cases hv:v<j
  · rw[if_pos hv]
  · rw[if_neg hv,S.sD i j v (not_lt.mp hv),XB]
lemma aZ.vF (S:aZ p a g) (hp:0<p) (i:Fin c)
    (hlast:(i:ℕ)+1<c∨lcs G ((i:ℕ)+1)=⊥) {L:Type*} [CommGroup L]
    (π:lcs G i→*L) (hπ:Zt π)
    (kB:∀ x:lcs G i,π x =1↔(x:G)∈lcs G ((i:ℕ)+1)):
    ZB L=p^∑ v:Fin (r i),a ⟨i,v⟩:=by
 have adU:π.ker=(lcs G ((i:ℕ)+1)).subgroupOf (lcs G i):=by ext x;rw[Zn,ZU,kB]
 rw[← S.Da hp i hlast]
 exact (YA ((QuotientGroup.quotientMulEquivOfEq adU).symm.trans
   (Xt π hπ)).toEquiv).symm
lemma aZ.tw (S:aZ p a g) (hp:0<p) (i:Fin c)
    (hlast:(i:ℕ)+1<c∨lcs G ((i:ℕ)+1)=⊥) {L:Type*} [CommGroup L] [Finite L]
    (π:lcs G i→*L) (hπ:Zt π)
    (kB:∀ x:lcs G i,π x =1↔(x:G)∈lcs G ((i:ℕ)+1))
    (b:Fin (r i)→Fin (r i)→ℕ) (hb:∀ j v,(S.dG ⟨i,j⟩ ⟨i,v⟩).val=b j v):
    ∃ φ :((Fin (r i)→ℤ)⧸iJ p (λv=>a ⟨i,v⟩) b)≃+Additive L,
      ∀ x:Fin (r i)→ℤ,φ (ZS x)=
        j4 (λv=>π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩) x:=by
  have acW:∀ x:lcs G i,(x:G)∈lcs G ((i:ℕ)+1)→π x =1:=
    λx hx => (kB x).2 hx
  have d6:ZA (ZF λv=>π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩)=⊤:=by
    rw[Yo];intro z _;obtain ⟨⟨x,hx⟩,rfl⟩:=hπ z
    rw [S.pO i π acW (λv=> (S.nf.coord x ⟨i,v⟩).val)
      (mD g S.mem (λh=> (S.nf.coord x h).val) i) hx (S.oB i hx)]
    exact Subgroup.prod_mem _ λv _=>
      Xy _ (ZD (SH v)) _
  have c_:=S.vF hp i hlast π hπ kB
  have nV:∀ j,j4 (λv=>π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩)
      (lD p (λv=>a ⟨i,v⟩) b j)=0:=by
    intro j
    apply E9
    beta_reduce
    rw[← ofMul_pow,S.abt i π acW j,ofMul_prod]
    simp only[ofMul_pow,hb]
  obtain ⟨φ, -,hφ⟩:=MZ hp _ b _ d6 c_ nV
  exact ⟨φ,hφ⟩
lemma aZ.r7 (S:aZ p a g) (i:Fin c) {L:Type*}
    [CommGroup L] (π:lcs G i→*L)
    (kB:∀ x:lcs G i,(x:G)∈lcs G ((i:ℕ)+1)→π x =1)
    (b:Fin (r i)→Fin (r i)→ℕ)
    (φ:((Fin (r i)→ℤ)⧸iJ p (λv=>a ⟨i,v⟩) b)≃+Additive L)
    (hφ:∀ x:Fin (r i)→ℤ,φ (ZS x)=
      j4 (λv=>π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩) x) {x:G} (hx:x∈lcs G i):
    φ (ZS (λv=> ((S.nf.coord x ⟨i,v⟩:ℕ):ℤ)))=
      ZC (π ⟨x,hx⟩):=by
  rw [hφ,z4,S.pO i π kB (λv=> (S.nf.coord x ⟨i,v⟩).val)
    (mD g S.mem (λh=> (S.nf.coord x h).val) i) hx (S.oB i hx),ofMul_prod]
  simp only[ofMul_pow,natCast_zsmul]
lemma aZ.MA [Finite G] (S:aZ p a g) (hp:0<p) (h0:0<c)
    (hlast:1<c∨lcs G 1=⊥) (b:Fin (r ⟨0,h0⟩)→Fin (r ⟨0,h0⟩)→ℕ)
    (hb:∀ j v,(S.dG ⟨⟨0,h0⟩,j⟩ ⟨⟨0,h0⟩,v⟩).val=b j v):
    ∃ φ :((Fin (r ⟨0,h0⟩)→ℤ)⧸iJ p (λv=>a ⟨⟨0,h0⟩,v⟩) b)≃+
        Additive (Abelianization G),
      ∀ x,φ (ZS x)=j4 (λv=>
        (ZH.comp (lcs G 0).subtype) ⟨g ⟨⟨0,h0⟩,v⟩,S.mem ⟨⟨0,h0⟩,v⟩⟩) x:=by
  refine S.tw hp ⟨0,h0⟩ hlast (ZH.comp (lcs G 0).subtype)
    ?_ ?_ b hb
  · intro z
    obtain ⟨x,rfl⟩:=jD z
    exact ⟨⟨x,NA x⟩,rfl⟩
  · intro x
    rw [Y7,UU, ← Zn,X4,
      dE]
    try exact Vr
lemma aZ.Mz [Finite G] (S:aZ p a g) (hp:0<p) (h1:1<c)
    (hlast:2<c∨lcs G 2=⊥) (b:Fin (r ⟨1,h1⟩)→Fin (r ⟨1,h1⟩)→ℕ)
    (hb:∀ j v,(S.dG ⟨⟨1,h1⟩,j⟩ ⟨⟨1,h1⟩,v⟩).val=b j v):
    ∃ φ :((Fin (r ⟨1,h1⟩)→ℤ)⧸iJ p (λv=>a ⟨⟨1,h1⟩,v⟩) b)≃+Additive (g8 G),
      ∀ x,φ (ZS x)=
        j4 (λv=>gC G ⟨g ⟨⟨1,h1⟩,v⟩,S.mem ⟨⟨1,h1⟩,v⟩⟩) x:=
  S.tw hp ⟨1,h1⟩ hlast (gC G) n6 (λx =>j6 x) b hb
lemma aZ.MW [Finite G] (S:aZ p a g) (hp:0<p) (h2:2<c)
    (hlast:3<c∨lcs G 3=⊥) (b:Fin (r ⟨2,h2⟩)→Fin (r ⟨2,h2⟩)→ℕ)
    (hb:∀ j v,(S.dG ⟨⟨2,h2⟩,j⟩ ⟨⟨2,h2⟩,v⟩).val=b j v):
    ∃ φ :((Fin (r ⟨2,h2⟩)→ℤ)⧸iJ p (λv=>a ⟨⟨2,h2⟩,v⟩) b)≃+Additive (po G),
      ∀ x,φ (ZS x)=
        j4 (λv=>jT G ⟨g ⟨⟨2,h2⟩,v⟩,S.mem ⟨⟨2,h2⟩,v⟩⟩) x:=
  S.tw hp ⟨2,h2⟩ hlast (jT G) (ov G) (λx =>jZ x)
    b hb
end LfSimsLift
section LfFiber
variable {p:ℕ}
def jr {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:a8 m)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):
    Set (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):=
  {C | ∃ G∈T,dS hp m G (⟨D,(B,C)⟩:b7 p m)}
end LfFiber
section LfLead
def dM {Q L:Type*} [AddCommGroup Q] [CommGroup L] (φ:Q≃+Additive L):
    L≃*Multiplicative Q where
  toFun x:=Zo (φ.symm (ZC x))
  invFun y:=ZK (φ (V9 y))
  left_inv x:=by simp
  right_inv y:=by simp
  map_mul' x y:=by show Zo (φ.symm (ZC x+ZC y))=_;exact (congrArg Zo (map_add φ.symm _ _)).trans (ofAdd_add _ _)
lemma NX {Q L:Type*} [AddCommGroup Q] [CommGroup L] (φ:Q≃+Additive L) (x:L):
    dM φ x =Zo (φ.symm (ZC x)):=rfl
lemma yP {Q L:Type*} [AddCommGroup Q] [CommGroup L] (φ:Q≃+Additive L) {x:L}
    {q:Q} (h:φ q=ZC x):dM φ x =Zo q:=by
 rw[NX, ← h,AddEquiv.symm_apply_apply]
abbrev kZ {n:ℕ} (p:ℕ) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):Type:=
  (Fin n→ℤ)⧸iJ p a b
lemma LH {n:ℕ} (x:Fin n→ℤ) (j:Fin n):
    Y6 j (x j)=x j•(Y6 j (1:ℤ):Fin n→ℤ):=by
 funext i
 by_cases h:i=j
 · subst h
   simp
 · simp[U8,h]
lemma v7 {n:ℕ} (p:ℕ) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):
    ZA (ZF λj:Fin n=>
      Zo (ZS (Y6 j (1:ℤ)):kZ p a b))=⊤:=by
  rw[Yo]
  rintro z -
  obtain ⟨x,hx⟩:=UZ (V9 z)
  have hz:z=Zo (ZS x:kZ p a b):=by rw[hx];rfl
  rw[hz]
  have key:∀ s:Finset (Fin n),Zo
      (ZS (∑ j∈s,Y6 j (x j)):kZ p a b)∈
      ZA (ZF λj:Fin n=>
        Zo (ZS (Y6 j (1:ℤ)):kZ p a b)):=by
    intro s
    refine Xz s ?_ ?_
    · rw[OT,O4,ofAdd_zero]
      exact Yn _
    · intro j s hj ih
      rw[Ty hj,O5,ofAdd_add]
      refine Yz _ ?_ ih
      rw[LH x j,O6,ofAdd_zsmul]
      exact PX _ (ZD (SH j)) _
  have h:=key Za
  rwa[Finset.univ_sum_single]at h
lemma DZ {n p:ℕ} {a:Fin n→ℕ} {b:Fin n→Fin n→ℕ} {L:Type*} [CommGroup L]
    (φ:kZ p a b≃+Additive L) {N:ℕ} (hL:ZB L=N):
    ZB (Multiplicative (kZ p a b))=N:=by
 rw [← hL,YA (V9:Multiplicative (kZ p a b)≃_),
   YA φ.toEquiv]
 exact YA ZK
abbrev aP {c:ℕ} (h2:2<c):Fin c:=⟨0,by omega⟩
abbrev aW {c:ℕ} (h2:2<c):Fin c:=⟨1,by omega⟩
abbrev bZ {c:ℕ} (h2:2<c):Fin c:=⟨2,h2⟩
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
  {g:aR c r→G}
def aZ.jf (S:aZ p a g) (h2:2<c):
    Fin (r (aP h2))→Fin (r (aP h2))→Fin (r (aW h2))→ℕ:=
  λj k v=> (S.nf.coord ⁅g ⟨aP h2,j⟩,g ⟨aP h2,k⟩⁆ ⟨aW h2,v⟩).val
def aZ.lX (S:aZ p a g) (h2:2<c):
    Fin (r (aW h2))→Fin (r (aP h2))→Fin (r (bZ h2))→ℕ:=
  λj k v=> (S.nf.coord ⁅g ⟨aW h2,j⟩,g ⟨aP h2,k⟩⁆ ⟨bZ h2,v⟩).val
structure aZ.k_ (S:aZ p a g) (h2:2<c)
    (b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ)
    (b1:Fin (r (aW h2))→Fin (r (aW h2))→ℕ)
    (b2:Fin (r (bZ h2))→Fin (r (bZ h2))→ℕ) where
  φ1:kZ p (λv=>a ⟨aP h2,v⟩) b0≃+Additive (Abelianization G)
  φ2:kZ p (λv=>a ⟨aW h2,v⟩) b1≃+Additive (g8 G)
  φ3:kZ p (λv=>a ⟨bZ h2,v⟩) b2≃+Additive (po G)
  ad4:∀ x,φ1 (ZS x)=j4 (λv=>
    (ZH.comp (lcs G 0).subtype) ⟨g ⟨aP h2,v⟩,S.mem ⟨aP h2,v⟩⟩) x
  acM:∀ x,φ2 (ZS x)=
    j4 (λv=>gC G ⟨g ⟨aW h2,v⟩,S.mem ⟨aW h2,v⟩⟩) x
  aen:∀ x,φ3 (ZS x)=
    j4 (λv=>jT G ⟨g ⟨bZ h2,v⟩,S.mem ⟨bZ h2,v⟩⟩) x
  acX:ZB (g8 G)=p^∑ v,a ⟨aW h2,v⟩
  acY:ZB (po G)=p^∑ v,a ⟨bZ h2,v⟩
lemma aZ.v5 [Finite G] (S:aZ p a g) (hp:0<p)
    (h2:2<c) (hlast:3<c∨lcs G 3=⊥)
    (b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ)
    (b1:Fin (r (aW h2))→Fin (r (aW h2))→ℕ)
    (b2:Fin (r (bZ h2))→Fin (r (bZ h2))→ℕ)
    (Gb:∀ j v,(S.dG ⟨aP h2,j⟩ ⟨aP h2,v⟩).val=b0 j v)
    (uZ:∀ j v,(S.dG ⟨aW h2,j⟩ ⟨aW h2,v⟩).val=b1 j v)
    (vT:∀ j v,(S.dG ⟨bZ h2,j⟩ ⟨bZ h2,v⟩).val=b2 j v):
    Nonempty (S.k_ h2 b0 b1 b2):=by
 obtain ⟨φ1,h1⟩:=S.MA hp (by omega) (XC (by omega)) b0 Gb
 obtain ⟨φ2,jO⟩:=S.Mz hp (by omega) (XC h2) b1 uZ
 obtain ⟨φ3,h3⟩:=S.MW hp h2 hlast b2 vT
 have c2:=S.vF hp (aW h2) (XC (show (1:ℕ)+1<c by omega)) (gC G)
   n6 (λx =>j6 x)
 have c3:=S.vF hp (bZ h2) hlast (jT G) (ov G)
   (λx =>jZ x)
 exact ⟨⟨φ1,φ2,φ3,h1,jO,h3,c2,c3⟩⟩
variable {S:aZ p a g} {h2:2<c} {b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ}
  {b1:Fin (r (aW h2))→Fin (r (aW h2))→ℕ} {b2:Fin (r (bZ h2))→Fin (r (bZ h2))→ℕ}
lemma aZ.k_.Qd (I:S.k_ h2 b0 b1 b2) (v:Fin (r (aP h2))):
    dM I.φ1 (ZH (g ⟨aP h2,v⟩))=
      Zo (ZS (Y6 v (1:ℤ))):=
  yP _ ((I.ad4 _).trans (r4 _ v))
lemma aZ.k_.abM (I:S.k_ h2 b0 b1 b2) (v:Fin (r (aW h2))):
    dM I.φ2 (gC G ⟨g ⟨aW h2,v⟩,S.mem ⟨aW h2,v⟩⟩)=
      Zo (ZS (Y6 v (1:ℤ))):=
  yP _ ((I.acM _).trans (r4 _ v))
lemma aZ.k_.H7 (I:S.k_ h2 b0 b1 b2) {x:G} (hx:x∈lcs G 1):
    dM I.φ2 (gC G ⟨x,hx⟩)=Zo
      (ZS (λv=> ((S.nf.coord x ⟨aW h2,v⟩:ℕ):ℤ))):=
  yP _ (S.r7 (aW h2) (gC G) (λy hy=> (j6 y).2 hy)
    b1 I.φ2 I.acM hx)
lemma aZ.k_.Qu (I:S.k_ h2 b0 b1 b2) {x:G} (hx:x∈lcs G 2):
    dM I.φ3 (jT G ⟨x,hx⟩)=Zo
      (ZS (λv=> ((S.nf.coord x ⟨bZ h2,v⟩:ℕ):ℤ))):=
  yP _ (S.r7 (bZ h2) (jT G) (λy hy=> (jZ y).2 hy)
    b2 I.φ3 I.aen hx)
variable {G':Type u} [Group G'] {g':aR c r→G'} {S':aZ p a g'}
lemma aZ.aaJ (hp:0<p) (I:S.k_ h2 b0 b1 b2)
    (I':S'.k_ h2 b0 b1 b2)
    (hT1:rF (dM I.φ1) (dM I.φ2)=rF (dM I'.φ1) (dM I'.φ2))
    (hT2:vN (dM I.φ1) (dM I.φ2) (dM I.φ3)=
      vN (dM I'.φ1) (dM I'.φ2) (dM I'.φ3)):
    S.jf h2=S'.jf h2∧S.lX h2=S'.lX h2:=by
 have ha:∀ i,dM I.φ1 (ZH (g ⟨aP h2,i⟩))=
     dM I'.φ1 (ZH (g' ⟨aP h2,i⟩)):=λi=>
   (I.Qd i).trans (I'.Qd i).symm
 constructor
 · funext j k
   have hc:=Nh (dM I.φ1) (dM I.φ2) (dM I'.φ1) (dM I'.φ2) hT1
     (λi=>g ⟨aP h2,i⟩) (λi=>g' ⟨aP h2,i⟩) ha j k
   have hc':=((I.H7 (cw (g ⟨aP h2,j⟩) (g ⟨aP h2,k⟩)).2).symm.trans hc).trans
     (I'.H7 (cw (g' ⟨aP h2,j⟩) (g' ⟨aP h2,k⟩)).2)
   exact Jp hp _ b1 I.φ2 I.acX (S.jf h2 j k) (S'.jf h2 j k)
     (λv=> (S.nf.coord ⁅g ⟨aP h2,j⟩,g ⟨aP h2,k⟩⁆ ⟨aW h2,v⟩).isLt)
     (λv=> (S'.nf.coord ⁅g' ⟨aP h2,j⟩,g' ⟨aP h2,k⟩⁆ ⟨aW h2,v⟩).isLt)
     (Zo.injective hc')
 · funext j k
   have hw:dM I.φ2 (gC G ⟨g ⟨aW h2,j⟩,S.mem ⟨aW h2,j⟩⟩)=
       dM I'.φ2 (gC G' ⟨g' ⟨aW h2,j⟩,S'.mem ⟨aW h2,j⟩⟩):=
     (I.abM j).trans (I'.abM j).symm
   have hc:=MS (dM I.φ1) (dM I.φ2) (dM I.φ3) (dM I'.φ1)
     (dM I'.φ2) (dM I'.φ3) hT2 _ _ hw (g ⟨aP h2,k⟩) (g' ⟨aP h2,k⟩) (ha k)
   have hc':=((I.Qu (vV ⟨g ⟨aW h2,j⟩,S.mem ⟨aW h2,j⟩⟩
       (g ⟨aP h2,k⟩)).2).symm.trans hc).trans
     (I'.Qu (vV ⟨g' ⟨aW h2,j⟩,S'.mem ⟨aW h2,j⟩⟩ (g' ⟨aP h2,k⟩)).2)
   exact Jp hp _ b2 I.φ3 I.acY (S.lX h2 j k) (S'.lX h2 j k)
     (λv=> (S.nf.coord ⁅g ⟨aW h2,j⟩,g ⟨aP h2,k⟩⁆ ⟨bZ h2,v⟩).isLt)
     (λv=> (S'.nf.coord ⁅g' ⟨aW h2,j⟩,g' ⟨aP h2,k⟩⁆ ⟨bZ h2,v⟩).isLt)
     (Zo.injective hc')
end LfLead
section LfLeadCount
variable {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
lemma xh (hp:p.Prime) (h2:2<c)
    (b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ)
    (b1:Fin (r (aW h2))→Fin (r (aW h2))→ℕ)
    (b2:Fin (r (bZ h2))→Fin (r (bZ h2))→ℕ) {s:ℕ} (hs:s≤ r (aP h2))
    (D:Finset (Fin (r (aP h2))×Fin (r (aP h2))))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s)
    (w:Fin (r (aP h2))×Fin (r (aP h2))→Fin (r (aW h2))→ℕ)
    (Λ :Set ((Fin (r (aP h2))→Fin (r (aP h2))→Fin (r (aW h2))→ℕ)×
      (Fin (r (aW h2))→Fin (r (aP h2))→Fin (r (bZ h2))→ℕ)))
    (hΛ :∀ x∈Λ,∃ (G:Type u) (_:Group G) (_:Finite G) (g:aR c r→G)
      (S:aZ p a g),
      (∀ j v,(S.dG ⟨aP h2,j⟩ ⟨aP h2,v⟩).val=b0 j v)∧
      (∀ j v,(S.dG ⟨aW h2,j⟩ ⟨aW h2,v⟩).val=b1 j v)∧
      (∀ j v,(S.dG ⟨bZ h2,j⟩ ⟨bZ h2,v⟩).val=b2 j v)∧
      (3<c∨lcs G 3=⊥)∧
      lcs G 1≤⁅ZA ((λj=>g ⟨aP h2,j⟩) '' {j | (j:ℕ)<s}),
        ZA ((λj=>g ⟨aP h2,j⟩) '' {j | (j:ℕ)<s})⁆⊔lcs G 2∧
      (∀ q∈D,S.jf h2 q.1 q.2=w q)∧
      x =(S.jf h2,S.lX h2)):
    Λ.ncard≤∑ β∈(ZR (min (∑ v,a ⟨aW h2,v⟩) (∑ v,a ⟨bZ h2,v⟩)+1)).filter
        (λβ=> (∑ v,a ⟨bZ h2,v⟩)≤ s*β),
      p ^ (s*(β *(r (aW h2)+(∑ v,a ⟨bZ h2,v⟩)+1 - β)))*
        p ^(((r (aP h2)).choose 2 - D.card)*(∑ v,a ⟨aW h2,v⟩) -
          (r (aP h2) - s).choose 2*β):=by
  classical
  have oA:=hp.pos
  have:Finite (kZ p (λv=>a ⟨aP h2,v⟩) b0):=(n3 oA _ b0).1
  have:Finite (kZ p (λv=>a ⟨aW h2,v⟩) b1):=(n3 oA _ b1).1
  have:Finite (kZ p (λv=>a ⟨bZ h2,v⟩) b2):=(n3 oA _ b2).1
  have:Finite (Multiplicative (kZ p (λv=>a ⟨aP h2,v⟩) b0)):=
    Sj _ Zo
  have:Finite (Multiplicative (kZ p (λv=>a ⟨aW h2,v⟩) b1)):=
    Sj _ Zo
  have:Finite (Multiplicative (kZ p (λv=>a ⟨bZ h2,v⟩) b2)):=
    Sj _ Zo
  rcases Λ.eq_empty_or_nonempty with hE | ⟨x0,kV⟩
  · rw[hE,XH]
    exact Z4 _
  obtain ⟨G0,_,_,g0,S0,Gb,uZ,vT,hl, -, -, -⟩:=hΛ x0 kV
  obtain ⟨I0⟩:=S0.v5 oA h2 hl b0 b1 b2 Gb uZ vT
  have lU:=DZ I0.φ2 I0.acX
  have jQ:=DZ I0.φ3 I0.acY
  have:=qW (L1:=Multiplicative (kZ p (λv=>a ⟨aP h2,v⟩) b0))
    (L2:=Multiplicative (kZ p (λv=>a ⟨aW h2,v⟩) b1))
    (L3:=Multiplicative (kZ p (λv=>a ⟨bZ h2,v⟩) b2))
  let gg:Fin (r (aP h2))→Multiplicative (kZ p (λv=>a ⟨aP h2,v⟩) b0):=
    λj=>Zo (ZS (Y6 j (1:ℤ)))
  let yy:Fin (r (aW h2))→Multiplicative (kZ p (λv=>a ⟨aW h2,v⟩) b1):=
    λj=>Zo (ZS (Y6 j (1:ℤ)))
  let vv:Fin (r (aP h2))×Fin (r (aP h2))→
      Multiplicative (kZ p (λv=>a ⟨aW h2,v⟩) b1):=
    λq=>Zo (ZS (λv=> ((w q v:ℕ):ℤ)))
  obtain ⟨R, hR⟩:∃ R:((Fin (r (aP h2))→Fin (r (aP h2))→Fin (r (aW h2))→ℕ)×
      (Fin (r (aW h2))→Fin (r (aP h2))→Fin (r (bZ h2))→ℕ))→
      ((Multiplicative (kZ p (λv=>a ⟨aP h2,v⟩) b0)→*
          Multiplicative (kZ p (λv=>a ⟨aP h2,v⟩) b0)→*
            Multiplicative (kZ p (λv=>a ⟨aW h2,v⟩) b1))×
        (Multiplicative (kZ p (λv=>a ⟨aW h2,v⟩) b1)→*
          Multiplicative (kZ p (λv=>a ⟨aP h2,v⟩) b0)→*
            Multiplicative (kZ p (λv=>a ⟨bZ h2,v⟩) b2)))→Prop,R=
    fun x β=> ∃ (G:Type u) (_:Group G) (g:aR c r→G) (S:aZ p a g)
      (I :S.k_ h2 b0 b1 b2),x =(S.jf h2,S.lX h2)∧
        β=(rF (dM I.φ1) (dM I.φ2),vN (dM I.φ1) (dM I.φ2) (dM I.φ3)):=
    ⟨_,rfl⟩
  have abZ:∀ x x' β,R x β→R x' β→x =x':=by intro x x' β h h';rw[hR]at h h';obtain ⟨G,_,g,S,I,rfl,rfl⟩:=h;obtain ⟨G',_,g',S',I',rfl,hβ⟩:=h';obtain ⟨h1,jO⟩:=SK.inj hβ;obtain ⟨e1,e2⟩:=aZ.aaJ oA I I' h1 jO;rw[e1,e2]
  have nW:∀ x∈Λ,∃ β,β∈Ew (Multiplicative (kZ p (λv=>a ⟨bZ h2,v⟩) b2))
      s gg D vv∧R x β:=by
    intro x hx
    obtain ⟨G,_,_,g,S,Gb,uZ,vT,hl,dC,hDw,rfl⟩:=hΛ x hx
    obtain ⟨I⟩:=S.v5 oA h2 hl b0 b1 b2 Gb uZ vT
    refine ⟨_,aa8 (dM I.φ1) (dM I.φ2) (dM I.φ3)
      (λj=>g ⟨aP h2,j⟩) gg (λj=>I.Qd j) dC D vv (λq hq=>?_),?_⟩
    swap
    · rw[hR]
      exact ⟨G,inferInstance,g,S,I,rfl,rfl⟩
    refine (I.H7 (cw (g ⟨aP h2,q.1⟩) (g ⟨aP h2,q.2⟩)).2).trans ?_
    show _=Zo (ZS (λv=> ((w q v:ℕ):ℤ)))
    rw[← hDw q hq]
    rfl
  let F:=λx =>if h:x∈Λ then XR (nW x h) else 1
  have hF:∀ x (h:x∈Λ),F x =XR (nW x h):=λx h=>dif_pos h
  have oY:∀ x∈Λ,F x∈Ew (Multiplicative (kZ p (λv=>a ⟨bZ h2,v⟩) b2))
      s gg D vv:=λx h=>by
    rw[hF x h]
    exact (Yp (nW x h)).1
  have eW:WT F Λ:=by
   intro x hx x' p8 he;refine abZ x x' (F x) ?_ ?_
   · rw[hF x hx]
     exact (Yp (nW x hx)).2
   · rw[he,hF x' p8]
     exact (Yp (nW x' p8)).2
  refine (YL F oY eW (Zb _)).trans ?_
  exact QI hp hs lU jQ yy (v7 p _ b1) gg (v7 p _ b0)
    D hD vv
end LfLeadCount
section LfFlat
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G}
  {r :ℕ→ℕ}
lemma aE.Nb [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ}
    (hn:d.n=aD r c) (t k:Fin d.n) (hrec:d.sK t k) (k':aR c (nF r c)):
    ((hS.toaZ hp hn).nf.coord ⁅X t,X k⁆ k').val=d.c t k (hS.aV hn k'):=by
 have wc:⁅X t,X k⁆=gQ X (d.c t k):=by
  rcases hrec with ⟨h1,h2,h3⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact hS.fq.E0 t k h1 h2 h3
  · exact hS.fq.Kp t k h1 h2
  · exact hS.fq.JP t k h1 h2
 have hx:=Yp (hS.lO ⁅X t,X k⁆)
 have h2:=hS.u8 _ (d.c t k) hx.1 (λv=>hS.bounded.2 t k v) (hx.2.symm.trans wc)
 show XR (hS.lO ⁅X t,X k⁆) (hS.aV hn k')=_
 rw[h2]
lemma aE.wW [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ}
    (hn:d.n=aD r c) (k1 k2 k3:aR c (nF r c))
    (hrec:d.sK (hS.aV hn k1) (hS.aV hn k2)):
    jt d (hS.aV hn k1).val (hS.aV hn k2).val (hS.aV hn k3).val=
      ((hS.toaZ hp hn).nf.coord
        ⁅X (hS.aV hn k1),X (hS.aV hn k2)⁆ k3).val:=by
 unfold jt
 rw [dif_pos (show _∧_∧_ from
   ⟨(hS.aV hn k1).isLt,(hS.aV hn k2).isLt,(hS.aV hn k3).isLt⟩)]
 refine (if_pos ?_).trans ?_
 · exact hrec
 · exact (hS.Nb hp hn _ _ hrec k3).symm
lemma aE.K_ (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (h0:0<c)
    (dC:lcs G 1≤⁅ZA (u '' ZJ d.s),
      ZA (u '' ZJ d.s)⁆⊔lcs G 2):
    d.s ≤ r 0∧lcs G 1≤⁅ZA ((λj:Fin (nF r c ⟨0,h0⟩)=>
        X (hS.aV hn ⟨⟨0,h0⟩,j⟩)) '' {j | (j:ℕ)<d.s}),
      ZA ((λj:Fin (nF r c ⟨0,h0⟩)=>
        X (hS.aV hn ⟨⟨0,h0⟩,j⟩)) '' {j | (j:ℕ)<d.s})⁆⊔lcs G 2:=by
  have e0:aD r 0=0:=rfl
  have hsn:=hS.valid.zO
  have kF:d.s≤ r 0:=by
   rcases Ym d.s with h | h
   · omega
   · have hl:=hS.valid.core ⟨d.s - 1,by omega⟩ (show d.s - 1<d.s by omega)
     have:=((hS.f4 ⟨d.s - 1,by omega⟩ 0).mp hl).2
     rw[e0]at this
     show d.s≤ r 0
     have h':d.s - 1< r 0:=by simpa using this
     omega
  have hX:∀ (k:ℕ) (hk:k<d.s) (Nr :k<nF r c ⟨0,h0⟩),
      X (hS.aV hn ⟨⟨0,h0⟩,⟨k,Nr⟩⟩)=u k:=by
   intro k hk Nr
   have hv:hS.aV hn ⟨⟨0,h0⟩,⟨k,Nr⟩⟩=⟨k,by omega⟩:=by apply YU;rw[hS.pI hn];show aD r 0+k=k;rw[e0,zero_add]
   rw[hv]
   exact hS.core ⟨k,by omega⟩ hk
  have acF:u '' ZJ d.s=(λj:Fin (nF r c ⟨0,h0⟩)=>
      X (hS.aV hn ⟨⟨0,h0⟩,j⟩)) '' {j | (j:ℕ)<d.s}:=by
    ext z
    constructor
    · rintro ⟨k,hk,rfl⟩
      have kW:k<d.s:=hk
      exact ⟨⟨k,show k< r 0 by omega⟩,kW,hX k kW _⟩
    · rintro ⟨j,hj,rfl⟩
      have m_:(j:ℕ)<d.s:=hj
      exact ⟨j.val,m_,(hX j.val m_ j.isLt).symm⟩
  rw[acF]at dC
  exact ⟨kF,dC⟩
lemma aE.xg [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ}
    (hn:d.n=aD r c) (h2:2<c) (j k:Fin (nF r c (aP h2))) (vW:j<k)
    (v:Fin (nF r c (aW h2))):
    jt d (hS.aV hn ⟨aP h2,j⟩).val (hS.aV hn ⟨aP h2,k⟩).val
        (hS.aV hn ⟨aW h2,v⟩).val=(hS.toaZ hp hn).jf h2 j k v:=
  hS.wW hp hn _ _ _ (XC ⟨hS.kA hn _,hS.kA hn _,by
    rw[XQ,hS.pI hn,hS.pI hn]
    exact Vk vW _⟩)
lemma aE.H_ [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ}
    (hn:d.n=aD r c) (h2:2<c) (j:Fin (nF r c (aW h2)))
    (k:Fin (nF r c (aP h2)))
    (hk:(k:ℕ)≤(d.df (hS.aV hn ⟨aW h2,j⟩)).2.val) (v:Fin (nF r c (bZ h2))):
    jt d (hS.aV hn ⟨aW h2,j⟩).val (hS.aV hn ⟨aP h2,k⟩).val
        (hS.aV hn ⟨bZ h2,v⟩).val=(hS.toaZ hp hn).lX h2 j k v:=
  hS.wW hp hn _ _ _ (XS (XC ⟨hS.kA hn _,by
    rw[hS.pI hn];show 0+(k:ℕ)≤_
    omega⟩))
end LfFlat
section LfCBGen
lemma QP (d:aO) (t k w:Fin d.n) (hrec:d.sK t k):
    jt d t.val k.val w.val=d.c t k w:=by
 unfold jt
 rw[dif_pos ⟨t.isLt,k.isLt,w.isLt⟩]
 exact if_pos hrec
lemma aaZ {p:ℕ} (oA:0<p) {d:aO} (hb:d.Bounded p) (i j k:ℕ):
    jt d i j k<p^l7 d k:=by
 unfold jt l7
 by_cases h:i<d.n∧j<d.n∧k<d.n
 · rw[dif_pos h,dif_pos h.2.2]
   split_ifs
   · exact hb.2 _ _ _
   · exact Y8 oA _
 · rw[dif_neg h]
   exact Y8 oA _
end LfCBGen
section LfCBGroup
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G}
  {r :ℕ→ℕ}
lemma aE.w5 (hS:aE p u d X r):
    lcs G 1≤⁅ZA (u '' ZJ d.s),ZA (u '' ZJ d.s)⁆⊔
      lcs G 2:=by
 refine (hS.y5 1).trans (sup_le_sup_right ?_ _)
 rw[ZE]
 rintro _ ⟨t,ht,rfl⟩
 have jc:d.lv t=1:=ht
 have l5:=hS.fq.G9 t (by omega)
 have h1:(d.df t).1< (d.df t).2:=hS.valid.pW t jc
 have h2:((d.df t).2:ℕ)<d.s:=hS.valid.k6 t (by omega)
 have hf:((d.df t).1:ℕ)<d.s:=U6 (XQ.mp h1) h2
 rw[Xk,l5,hS.core _ hf,hS.core _ h2]
 exact Zu (ZD ⟨_,hf,rfl⟩)
   (ZD ⟨_,h2,rfl⟩)
lemma aE.J_ (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (hc:1≤ c):lcs G c=⊥:=by
 rw[eq_bot_iff]
 refine (hS.Lc c hc).trans ?_
 rw[ZE]
 rintro _ ⟨t,ht,rfl⟩
 exfalso
 have h1:=hS.JK hn t
 have h2:c≤d.lv t:=ht
 omega
lemma aE.wn (hS:aE p u d X r) (hn:d.n=aD r 3) {i j k:ℕ}
    (h:jt d i j k≠0):
    (i < j∧j<aD r 1∧aD r 1≤k∧k<aD r 3)∨
      (aD r 1≤ i∧i<aD r 2∧j<aD r 1∧j≤ cP d r (i - aD r 1)∧
        aD r 2≤k∧k<aD r 3):=by
 unfold jt at h
 by_cases hr :i<d.n∧j<d.n∧k<d.n
 swap
 · rw[dif_neg hr]at h
   exact absurd rfl h
 rw[dif_pos hr]at h
 by_cases hrec:d.sK ⟨i,hr.1⟩ ⟨j,hr.2.1⟩
 swap
 · rw[if_neg hrec]at h
   exact absurd rfl h
 rw[if_pos hrec]at h
 have Ni:=hS.valid.Aa _ _ _ h
 have hk3:=hS.JK hn ⟨k,hr.2.2⟩
 obtain ⟨ki1, -⟩:=(hS.f4 ⟨k,hr.2.2⟩ (d.lv ⟨k,hr.2.2⟩)).mp rfl
 have ki1':aD r (d.lv ⟨k,hr.2.2⟩)≤k:=ki1
 have e01:aD r 1=aD r 0+r 0:=dO r 0
 have e12:aD r 2=aD r 1+r 1:=dO r 1
 have e0:aD r 0=0:=rfl
 have hkn:k<aD r 3:=by rw[← hn]; exact hr.2.2
 rcases hrec with ⟨h1,h2,h3⟩ | ⟨h1,h2⟩ | ⟨h1, -⟩
 · left
   obtain ⟨-,j2⟩:=(hS.f4 ⟨j,hr.2.1⟩ 0).mp h2
   have j2':j<aD r 0+r 0:=j2
   have C8:aD r 1≤aD r (d.lv ⟨k,hr.2.2⟩):=h_ r (by omega)
   have h3':i<j:=h3
   exact ⟨h3',by omega,by omega,hkn⟩
 · right
   obtain ⟨i1,i2⟩:=(hS.f4 ⟨i,hr.1⟩ 1).mp h1
   have i1':aD r 1≤ i:=i1
   have i2':i<aD r 1+r 1:=i2
   have hlk:d.lv ⟨k,hr.2.2⟩=2:=by omega
   rw[hlk]at ki1'
   have Gd:=k5 d r ⟨i,hr.1⟩ (i - aD r 1)
     (by show aD r 1+(i - aD r 1)=i; omega)
   have LO:=hS.valid.k6 ⟨i,hr.1⟩ (by omega)
   have hc0:=hS.valid.core (d.df ⟨i,hr.1⟩).2 LO
   obtain ⟨-,c2⟩:=(hS.f4 _ 0).mp hc0
   have c2':((d.df ⟨i,hr.1⟩).2:ℕ)<aD r 0+r 0:= c2
   have jO:j≤((d.df ⟨i,hr.1⟩).2:ℕ):=h2
   refine ⟨i1',by omega,by omega,?_,ki1',hkn⟩
   rw[Gd]
   exact jO
 · exfalso
   omega
lemma aE.Qb (hp:p.Prime) (hS:aE p u d X r) (t:Fin d.n)
    (hl:d.lv t=1) (k:ℕ):
    jt d (d.df t).1.val (d.df t).2.val k=if k=t.val then 1 else 0:=by
  have f8:(d.df t).1< (d.df t).2:=hS.valid.pW t hl
  have LO:((d.df t).2:ℕ)<d.s:=hS.valid.k6 t (by omega)
  have hl0:d.lv (d.df t).1=0:=by
   have:=hS.valid.yW t (by omega)
   omega
  have adH:d.lv (d.df t).2=0:=hS.valid.core _ LO
  have wc:=hS.fq.E0 _ _ hl0 adH f8
  have l5:=hS.fq.G9 t (by omega)
  have hbd:∀ v,delta t 1 v<p^d.a v:=by
   intro v;unfold delta;split_ifs
   · exact one_lt_pow' hp.one_lt (by have:=hS.a_pos v; omega)
   · exact Y8 hp.pos _
  have heq:=hS.u8 (d.c (d.df t).1 (d.df t).2) (delta t 1)
    (λv=>hS.bounded.2 _ _ v) hbd
    (wc.symm.trans (l5.symm.trans (by rw[Ml,pow_one])))
  by_cases hk:k<d.n
  · show jt d (d.df t).1.val (d.df t).2.val (⟨k,hk⟩:Fin d.n).val=_
    rw[QP d (d.df t).1 (d.df t).2 ⟨k,hk⟩ (XC ⟨hl0,adH,f8⟩),heq]
    show (if (⟨k,hk⟩:Fin d.n)=t then 1 else 0)=_
    by_cases qV:k=t.val
    · rw[if_pos (YU qV:(⟨k,hk⟩:Fin d.n)=t),if_pos qV]
    · rw[if_neg (λh'=>qV (congrArg SP h')),if_neg qV]
  · have h1:jt d (d.df t).1.val (d.df t).2.val k=0:=by unfold jt;rw[dif_neg (λh'=>hk h'.2.2)]
    rw[h1,if_neg (by have:=t.isLt; omega)]
lemma aE.Jv (hp:p.Prime) (hS:aE p u d X r) (bU:2≤d.s) {j:ℕ}
    (hj:j< r 1) (k:ℕ):
    jt d (vI d r j) (cP d r j) k=if k=aD r 1+j then 1 else 0:=by
  obtain ⟨h,hl⟩:=hS.qP bU j hj
  rw[tJ d r ⟨aD r 1+j,h⟩ j rfl,k5 d r ⟨aD r 1+j,h⟩ j rfl]
  exact hS.Qb hp ⟨aD r 1+j,h⟩ hl k
lemma aE.rJ (hS:aE p u d X r) (bU:2≤d.s) {j:ℕ}
    (hj:j< r 1):vI d r j<cP d r j:=by
 obtain ⟨h,hl⟩:=hS.qP bU j hj
 rw[tJ d r ⟨aD r 1+j,h⟩ j rfl,k5 d r ⟨aD r 1+j,h⟩ j rfl]
 exact hS.valid.pW _ hl
lemma aE.zH (hS:aE p u d X r) (bU:2≤d.s) {j j':ℕ}
    (hj:j< r 1) (m_:j'< r 1) (h1:vI d r j=vI d r j')
    (h2:cP d r j= cP d r j'):j=j':=by
 obtain ⟨h,hl⟩:=hS.qP bU j hj
 obtain ⟨h',hl'⟩:=hS.qP bU j' m_
 rw[tJ d r ⟨aD r 1+j,h⟩ j rfl,tJ d r ⟨aD r 1+j',h'⟩ j' rfl]at h1
 rw[k5 d r ⟨aD r 1+j,h⟩ j rfl,k5 d r ⟨aD r 1+j',h'⟩ j' rfl]at h2
 have e:=hS.Mh _ _ hl hl' (YU h1) (YU h2)
 have e':aD r 1+j=aD r 1+j':= congrArg SP e
 omega
lemma aE.aaS [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ}
    (hn:d.n=aD r c) (h2:2<c) (r':Fin c→ℕ) (hr :∀ i:Fin c,r i.val=r' i)
    (a':aR c r'→ℕ) (ha:∀ k:aR c r',a' k=l7 d (aD r k.1.val+k.2.val)):
    ∃ (g':aR c r'→G) (S:aZ p a' g'),
      (∀ (i:Fin c) (j v:Fin (r' i)),(S.dG ⟨i,j⟩ ⟨i,v⟩).val=
        vh d (aD r i.val+j.val) (aD r i.val+v.val))∧
      (∀ (j k:Fin (r' (aP h2))) (v:Fin (r' (aW h2))),j<k→
        S.jf h2 j k v=jt d (aD r 0+j.val) (aD r 0+k.val) (aD r 1+v.val))∧
      (∀ (j:Fin (r' (aW h2))) (k:Fin (r' (aP h2))) (v:Fin (r' (bZ h2))),
        k.val≤ cP d r j.val→
        S.lX h2 j k v=jt d (aD r 1+j.val) (aD r 0+k.val) (aD r 2+v.val))∧
      lcs G 1≤⁅ZA ((λj=>g' ⟨aP h2,j⟩) '' {j | (j:ℕ)<d.s}),
        ZA ((λj=>g' ⟨aP h2,j⟩) '' {j | (j:ℕ)<d.s})⁆⊔lcs G 2:=by
  have hr':nF r c=r':= funext hr
  subst hr'
  have v8:a'=λk=>d.a (hS.aV hn k):=
    funext λk=> (ha k).trans (hS.tL hn k)
  subst v8
  refine ⟨λk=>X (hS.aV hn k),hS.toaZ hp hn,λi j v=>?_,
    λj k v vW=>?_,λj k v hk=>?_,?_⟩
  · exact (hS.vP hp hn ⟨i,j⟩ ⟨i,v⟩).symm
  · exact (hS.xg hp hn h2 j k vW v).symm
  · have kW:(k:ℕ)≤(d.df (hS.aV hn ⟨aW h2,j⟩)).2.val:=by rw[← k5 d r (hS.aV hn ⟨aW h2,j⟩) j.val rfl];exact hk
    exact (hS.H_ hp hn h2 j k kW v).symm
  · exact (hS.K_ hn (by omega) hS.w5).2
end LfCBGroup
section LfCBCount
def k4 {p m:ℕ} (D:a8 m)
    (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)) (i j k:ℕ):ℕ:=
  if h:i<D.2.2.1.tot∧j<D.2.2.1.tot∧k<D.2.2.1.tot then
    (C ⟨i,h.1⟩ ⟨j,h.2.1⟩ ⟨k,h.2.2⟩).val
  else 0
def adY {p m:ℕ} (D:a8 m) (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))
    (i j:ℕ):ℕ:=
  if h:i<D.2.2.1.tot∧j<D.2.2.1.tot then (B ⟨i,h.1⟩ ⟨j,h.2⟩).val else 0
def ad3 {m:ℕ} (D:a8 m) (k:ℕ):ℕ:=
  if h:k<D.2.1.val - 1 then (D.2.2.2.1.1 ⟨k,h⟩).val else 0
def dW {m:ℕ} (D:a8 m) (j:ℕ):ℕ:=
  if h:j<D.2.2.1.r2 then (D.2.2.2.2.1.1 ⟨j,h⟩).val else 0
lemma QC {p m:ℕ} (D:a8 m)
    (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))
    (i j k:Fin D.2.2.1.tot):k4 D C i.val j.val k.val=(C i j k).val:=by
 unfold k4
 rw[dif_pos ⟨i.isLt,j.isLt,k.isLt⟩]
lemma aE.k7 {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO}
    {X:Fin d.n→G} {r :ℕ→ℕ} [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (b8:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m) {D:a8 m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.lA hp m b8 bU hsum=⟨D,(B,C)⟩):
    hS.nL=D.1.val∧d.s=D.2.1.val∧(∀ i<hS.nL,r i=aY D i)∧l7 d=qZ D ∧
      k4 D C=jt d∧adY D B=vh d∧(∀ k<d.s - 1,o5 d r k=ad3 D k)∧
      (∀ j< r 1,vI d r j=dW D j):=by
 refine ⟨(hS.Lq hp b8 bU hsum).symm.trans (congrArg rdC e),
   (hS.La hp b8 bU hsum).symm.trans (congrArg rdS e),λi hi=>?_,?_,?_,?_,
   λk hk=>?_,λj hj=>?_⟩
 · have h:= congrFun (congrArg rdR e) i
   rw[hS.Et hp b8 bU hsum,dif_pos hi]at h
   exact h
 · funext j
   exact (hS.EK hp b8 bU hsum j).symm.trans (congrFun (congrArg rdA e) j)
 · funext i j k
   exact ((hS.GK hp b8 bU hsum i j k).symm.trans
     (congrFun (congrFun (congrFun (congrArg aaF e) i) j) k)).symm
 · funext i j
   exact ((hS.E3 hp b8 bU hsum i j).symm.trans
     (congrFun (congrFun (congrArg rdB e) i) j)).symm
 · have h:= congrFun (congrArg aaM e) k
   rw[hS.Ek hp b8 bU hsum,dif_pos hk]at h
   exact h
 · have h:= congrFun (congrArg rdF e) j
   rw [hS.Lj hp b8 bU hsum,dif_pos (show j< (hS.gd hp b8).r2 by
     rw[hS.oX hp b8 bU]; exact hj)]at h
   exact h
lemma Bh {G₁ G₂:Type u} [Group G₁] [Group G₂] {p:ℕ} {u₁:ℕ→G₁}
    {d₁:aO} {X₁:Fin d₁.n→G₁} {r₁:ℕ→ℕ} {u₂:ℕ→G₂} {d₂:aO}
    {X₂:Fin d₂.n→G₂} {r₂:ℕ→ℕ} (jP:aE p u₁ d₁ X₁ r₁)
    (l6:aE p u₂ d₂ X₂ r₂) (o9:2≤d₁.s) (hs:d₁.s=d₂.s) (gY:r₁ 1=r₂ 1)
    (oD:∀ k<d₁.s - 1,o5 d₁ r₁ k= o5 d₂ r₂ k):
    ∀ j< r₁ 1,cP d₁ r₁ j= cP d₂ r₂ j:=by
 have pQ:2≤d₂.s:=by omega
 have ad8 :∀ k,((ZR (r₁ 1)).filter (λj=>cP d₁ r₁ j=k)).card=
     ((ZR (r₁ 1)).filter (λj=>cP d₂ r₂ j=k)).card:=by
   intro k
   by_cases hk:1≤k∧k<d₁.s
   · have h:= oD (k - 1) (by omega)
     unfold o5 at h
     rw[← gY,show k - 1+1=k by omega]at h
     exact h
   · have e1:(ZR (r₁ 1)).filter (λj=>cP d₁ r₁ j=k)= ∅ :=
       WZ.mpr λj hj=>by have:=jP.jN o9 j (Zz.mp hj);omega
     have e2:(ZR (r₁ 1)).filter (λj=>cP d₂ r₂ j=k)= ∅ :=
       WZ.mpr λj hj=>by
         have m_:j< r₂ 1:=by rw[← gY]; exact Zz.mp hj
         have:=l6.jN pQ j m_;omega
     rw[e1,e2]
 intro j hj
 exact wY _ _ _ (λi j hij hj=>jP.yJ o9 i j hij hj)
   (λi j hij hj=>l6.yJ pQ i j hij (by rw[← gY]; exact hj)) ad8 j hj
abbrev kJ {m:ℕ} (D:a8 m) (h2:2<D.1.val):Type:=
  (Fin (aF D (aP h2))→Fin (aF D (aP h2))→Fin (aF D (aW h2))→ℕ)×
    (Fin (aF D (aW h2))→Fin (aF D (aP h2))→Fin (aF D (bZ h2))→ℕ)
abbrev EE (p:ℕ) {m:ℕ} (D:a8 m) (h2:2<D.1.val):Type:=
  (v:Fin (aF D (bZ h2)))→Fin (p^bT D ⟨bZ h2,v⟩)
def jV {p m:ℕ} (D:a8 m) (h2:2<D.1.val)
    (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):kJ D h2:=
  (fun j k v=>k4 D C (aD (aY D) 0+j.val) (aD (aY D) 0+k.val)
      (aD (aY D) 1+v.val),
    fun j k v=>k4 D C (aD (aY D) 1+j.val) (aD (aY D) 0+k.val)
      (aD (aY D) 2+v.val))
def r5 {p m:ℕ} (oA:0<p) (D:a8 m) (h2:2<D.1.val)
    (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):
    Fin (aF D (aP h2))×Fin (aF D (aP h2))→EE p D h2:=
  fun q v=> ⟨k4 D C (aD (aY D) 0+q.1.val) (aD (aY D) 0+q.2.val)
      (aD (aY D) 2+v.val) % p^bT D ⟨bZ h2,v⟩,VT _ (Y8 oA _)⟩
def nI {m:ℕ} (D:a8 m) (h2:2<D.1.val) (co:ℕ→ℕ) (x:kJ D h2):
    kJ D h2:=
  (fun j k v=>if j<k then x.1 j k v else 0,
    λj k v=>if k.val≤ co j.val then x.2 j k v else 0)
def gT {m:ℕ} (D:a8 m) (h2:2<D.1.val) (f co:ℕ→ℕ):
    Finset (Fin (aF D (aP h2))×Fin (aF D (aP h2))):=
  Za.filter (λq=> ∃ j:Fin (aF D (aW h2)),q.1.val= f j.val∧q.2.val= co j.val)
def El {m:ℕ} (D:a8 m) (h2:2<D.1.val) (f co:ℕ→ℕ)
    (q:Fin (aF D (aP h2))×Fin (aF D (aP h2))) (v:Fin (aF D (aW h2))):ℕ:=
  if q.1.val= f v.val∧q.2.val= co v.val then 1 else 0
def iW {p m:ℕ} (D:a8 m) (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))
    (i:Fin D.1.val) (j v:Fin (aF D i)):ℕ:=
  adY D B (aD (aY D) i.val+j.val) (aD (aY D) i.val+v.val)
def zv (p:ℕ) {m:ℕ} (D:a8 m) (h2:2<D.1.val)
    (b0:Fin (aF D (aP h2))→Fin (aF D (aP h2))→ℕ)
    (b1:Fin (aF D (aW h2))→Fin (aF D (aW h2))→ℕ)
    (b2:Fin (aF D (bZ h2))→Fin (aF D (bZ h2))→ℕ)
    (Dp:Finset (Fin (aF D (aP h2))×Fin (aF D (aP h2))))
    (w:Fin (aF D (aP h2))×Fin (aF D (aP h2))→Fin (aF D (aW h2))→ℕ):
    Set (kJ D h2):=
  {x | (∃ (G:Type) (_:Group G) (_:Finite G) (g:aR D.1.val (aF D)→G)
      (S:aZ p (bT D) g),
      (∀ j v,(S.dG ⟨aP h2,j⟩ ⟨aP h2,v⟩).val=b0 j v)∧
      (∀ j v,(S.dG ⟨aW h2,j⟩ ⟨aW h2,v⟩).val=b1 j v)∧
      (∀ j v,(S.dG ⟨bZ h2,j⟩ ⟨bZ h2,v⟩).val=b2 j v)∧
      (3<D.1.val∨lcs G 3=⊥)∧
      lcs G 1≤⁅ZA ((λj=>g ⟨aP h2,j⟩) '' {j | (j:ℕ)<D.2.1.val}),
        ZA ((λj=>g ⟨aP h2,j⟩) '' {j | (j:ℕ)<D.2.1.val})⁆⊔lcs G 2∧
      (∀ q∈Dp,S.jf h2 q.1 q.2=w q)∧
      x =(S.jf h2,S.lX h2))∧
    (∀ j k v,x.1 j k v<p^bT D ⟨aW h2,v⟩)∧
    (∀ j k v,x.2 j k v<p^bT D ⟨bZ h2,v⟩)}
def lY (p:ℕ) {m:ℕ} (oA:0<p) (D:a8 m) (h2:2<D.1.val)
    (Dp:Finset (Fin (aF D (aP h2))×Fin (aF D (aP h2)))):
    Set (Fin (aF D (aP h2))×Fin (aF D (aP h2))→EE p D h2):=
  {c | ∀ q,q∉(Za.filter
      (λq:Fin (aF D (aP h2))×Fin (aF D (aP h2))=>q.1<q.2)) \ Dp→
    c q=λ_=> ⟨0,Y8 oA _⟩}
structure DK (p:ℕ) {m:ℕ} (oA:0<p) (D:a8 m) (h2:2<D.1.val)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)) (co:ℕ→ℕ)
    (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):Prop where
  zero : ∀ i j k,k4 D C i j k≠0→
    (i < j∧j<aD (aY D) 1∧aD (aY D) 1≤k∧k<aD (aY D) 3)∨
      (aD (aY D) 1≤ i∧i<aD (aY D) 2∧j<aD (aY D) 1∧
        aD (aY D) 2≤k∧k<aD (aY D) 3)
  bd:∀ i j k,k4 D C i j k<p^qZ D k
  adw :∃ x∈zv p D h2 (iW D B (aP h2)) (iW D B (aW h2)) (iW D B (bZ h2))
      (gT D h2 (dW D) co) (El D h2 (dW D) co),jV D h2 C=nI D h2 co x
  Lc:r5 oA D h2 C∈lY p oA D h2 (gT D h2 (dW D) co)
lemma aE.aad {G:Type} [Group G] [Finite G] {p:ℕ} {u:ℕ→G} {d:aO}
    {X:Fin d.n→G} {r :ℕ→ℕ} (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (b8:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m) {D:a8 m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.lA hp m b8 bU hsum=⟨D,(B,C)⟩) (h2:2<D.1.val) (h3:D.1.val=3)
    (co:ℕ→ℕ) (Gd:∀ j< r 1,cP d r j= co j):
    DK p hp.pos D h2 B co C:=by
 obtain ⟨cf1,cf2,cf3,cf4,cf5,cf6, -,cf8⟩:=hS.k7 hp b8 bU hsum e
 have hn:d.n=aD r D.1.val:=by rw[← cf1]; exact hS.iw.symm
 have zC:∀ w≤D.1.val,aD r w=aD (aY D) w:=
   lG (λw hw=>cf3 w (by rw[cf1]; exact hw))
 have hn3:d.n=aD r 3:=by rw[hn,h3]
 have f1:=zC 1 (by omega)
 have f2:=zC 2 (by omega)
 have f3:=zC 3 (by omega)
 have e0:aD r 0=0:=rfl
 have e0':aD (aY D) 0=0:=rfl
 have e01:aD r 1=aD r 0+r 0:=dO r 0
 have e12:aD r 2=aD r 1+r 1:=dO r 1
 have kG:r 0=aY D 0:= cf3 0 (by rw[cf1]; omega)
 have gY:r 1=aY D 1:= cf3 1 (by rw[cf1]; omega)
 obtain ⟨g',S,hpw,JR,hl2,dC⟩:=hS.aaS hp hn h2 (aF D)
   (fun i=>cf3 i.val (by rw[cf1]; exact i.isLt)) (bT D) (λk=>by
     show qZ D (aD (aY D) k.1.val+k.2.val)=_
     rw[cf4,zC _ k.1.isLt.le])
 have acu:∀ (i:Fin D.1.val) (j v:Fin (aF D i)),
     (S.dG ⟨i,j⟩ ⟨i,v⟩).val=iW D B i j v:=by
  intro i j v
  rw[hpw, ← cf6]
  unfold iW
  rw[zC _ i.isLt.le]
 refine ⟨λi j k h=>?_,λi j k=>?_,
   ⟨(S.jf h2,S.lX h2),⟨⟨G,inferInstance,inferInstance,g',S,acu (aP h2),
     acu (aW h2),acu (bZ h2),?_,?_,?_,rfl⟩,λj k v=>Fin.isLt _,
     λj k v=>Fin.isLt _⟩,?_⟩,?_⟩
 ·
   rw[cf5]at h
   have hz:=hS.wn hn3 h
   rw[f1,f2,f3]at hz
   rcases hz with ⟨a1,a2,a3,a4⟩ | ⟨b1,b2,b3, -,b5,b6⟩
   · exact XC ⟨a1,a2,a3,a4⟩
   · exact XS ⟨b1,b2,b3,b5,b6⟩
 ·
   rw[cf5, ← cf4]
   exact aaZ hp.pos hS.bounded i j k
 ·
   have hb:=hS.J_ hn (by omega)
   rw[h3]at hb
   exact XS hb
 ·
   rw[← cf2]
   exact dC
 ·
   intro q hq
   obtain ⟨j,uO,Aw⟩:=(ZI.mp hq).2
   have ko:j.val< r 1:=by have:j.val<aY D 1:=j.isLt;omega
   rw[← cf8 _ ko]at uO
   rw[← Gd _ ko]at Aw
   have f8:q.1<q.2:=by show q.1.val<q.2.val;rw[uO,Aw];exact hS.rJ bU ko
   funext v
   have hv:v.val< r 1:=by have:v.val<aY D 1:=v.isLt;omega
   rw [JR q.1 q.2 v f8,e0,XN,XN,uO,Aw,
     hS.Jv hp bU ko]
   unfold El
   rw[uO,Aw, ← cf8 _ hv, ← Gd _ hv]
   by_cases hvj:v.val=j.val
   · rw[if_pos (by omega),if_pos ⟨by rw[hvj],by rw[hvj]⟩]
   · rw[if_neg (by omega),if_neg]
     rintro ⟨n5,jO⟩
     exact hvj (hS.zH bU hv ko n5.symm jO.symm)
 ·
   refine Vv (funext λj=>funext λk=>funext λv=>?_)
     (funext λj=>funext λk=>funext λv=>?_)
   · show k4 D C (aD (aY D) 0+j.val) (aD (aY D) 0+k.val)
         (aD (aY D) 1+v.val)=if j<k then S.jf h2 j k v else 0
     rw[cf5,e0', ← f1]
     split_ifs with vW
     · rw[JR j k v vW,e0]
     · by_contra dY
       have hj0:j.val<aY D 0:=j.isLt
       rcases hS.wn hn3 dY with ⟨a1, -⟩ | ⟨b1, -⟩
       · exact vW (by show j.val<k.val; omega)
       · omega
   · show k4 D C (aD (aY D) 1+j.val) (aD (aY D) 0+k.val)
         (aD (aY D) 2+v.val)=if k.val≤ co j.val then S.lX h2 j k v else 0
     have uO:j.val< r 1:=by have:j.val<aY D 1:=j.isLt;omega
     rw[cf5,e0', ← f1, ← f2, ← Gd j.val uO]
     split_ifs with hk
     · rw[hl2 j k v hk,e0]
     · by_contra dY
       have C4:k.val<aY D 0:=k.isLt
       rcases hS.wn hn3 dY with ⟨a1,a2, -, -⟩ | ⟨-, -, -,b4, -, -⟩
       · omega
       · rw[Yk]at b4
         exact hk (by omega)
 ·
   simp only[lY,Set.mem_ofPred_eq]
   intro q hq
   funext v
   apply YU
   have hz:jt d q.1.val q.2.val (aD r 2+v.val)=0:=by
    by_cases f8:q.1<q.2
    · have hqD:q∈gT D h2 (dW D) co:=by by_contra hc;exact hq (X7.mpr ⟨ZI.mpr ⟨Zd _,f8⟩,hc⟩)
      obtain ⟨j,uO,Aw⟩:=(ZI.mp hqD).2
      have ko:j.val< r 1:=by have:j.val<aY D 1:=j.isLt;omega
      rw[uO,Aw, ← cf8 _ ko, ← Gd _ ko,hS.Jv hp bU ko,if_neg (by omega)]
    · by_contra dY
      have hq0:q.1.val<aY D 0:=q.1.isLt
      rcases hS.wn hn3 dY with ⟨a1, -⟩ | ⟨b1, -⟩
      · exact f8 a1
      · omega
   show k4 D C (aD (aY D) 0+q.1.val) (aD (aY D) 0+q.2.val)
       (aD (aY D) 2+v.val) % p^bT D ⟨bZ h2,v⟩=0
   rw[cf5,e0',XN,XN, ← f2,hz,Nat.zero_mod]
lemma Jx {p m:ℕ} (oA:0<p) {D:a8 m} (h2:2<D.1.val)
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} {co:ℕ→ℕ}
    {C C':Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (hC:DK p oA D h2 B co C) (hC':DK p oA D h2 B co C')
    (h1:jV D h2 C=jV D h2 C') (h3:r5 oA D h2 C=r5 oA D h2 C'):
    C=C':=by
 have e0:aD (aY D) 0=0:=rfl
 have e01:aD (aY D) 1=aD (aY D) 0+aY D 0:=dO _ 0
 have e12:aD (aY D) 2=aD (aY D) 1+aY D 1:=dO _ 1
 have e23:aD (aY D) 3=aD (aY D) 2+aY D 2:=dO _ 2
 have K1:∀ j0 k0 v (hj:j0<aY D 0) (hk:k0<aY D 0) (hv:v<aY D 1),
     k4 D C (aD (aY D) 0+j0) (aD (aY D) 0+k0) (aD (aY D) 1+v)=
       k4 D C' (aD (aY D) 0+j0) (aD (aY D) 0+k0) (aD (aY D) 1+v):=
   fun j0 k0 v hj hk hv=>congrFun (congrFun (congrFun (congrArg Vd h1)
     (⟨j0,hj⟩:Fin (aF D (aP h2)))) (⟨k0,hk⟩:Fin (aF D (aP h2))))
     (⟨v,hv⟩:Fin (aF D (aW h2)))
 have K2:∀ j0 k0 v (hj:j0<aY D 1) (hk:k0<aY D 0) (hv:v<aY D 2),
     k4 D C (aD (aY D) 1+j0) (aD (aY D) 0+k0) (aD (aY D) 2+v)=
       k4 D C' (aD (aY D) 1+j0) (aD (aY D) 0+k0) (aD (aY D) 2+v):=
   fun j0 k0 v hj hk hv=>congrFun (congrFun (congrFun (congrArg P5 h1)
     (⟨j0,hj⟩:Fin (aF D (aW h2)))) (⟨k0,hk⟩:Fin (aF D (aP h2))))
     (⟨v,hv⟩:Fin (aF D (bZ h2)))
 have K3 :∀ j0 k0 v (hj:j0<aY D 0) (hk:k0<aY D 0) (hv:v<aY D 2),
     k4 D C (aD (aY D) 0+j0) (aD (aY D) 0+k0) (aD (aY D) 2+v) %
         p^qZ D (aD (aY D) 2+v)=
       k4 D C' (aD (aY D) 0+j0) (aD (aY D) 0+k0) (aD (aY D) 2+v) %
         p^qZ D (aD (aY D) 2+v):=
   fun j0 k0 v hj hk hv=>congrArg SP (congrFun (congrFun h3
     ((⟨j0,hj⟩:Fin (aF D (aP h2))),(⟨k0,hk⟩:Fin (aF D (aP h2)))))
     (⟨v,hv⟩:Fin (aF D (bZ h2))))
 have key:∀ i j k,k4 D C i j k=k4 D C' i j k:=by
  intro i j k;by_cases h0:k4 D C i j k=0∧k4 D C' i j k=0
  · rw[h0.1,h0.2]
  have hz:(i<j∧j<aD (aY D) 1∧aD (aY D) 1≤k∧k<aD (aY D) 3)∨
      (aD (aY D) 1≤ i∧i<aD (aY D) 2∧j<aD (aY D) 1∧
        aD (aY D) 2≤k∧k<aD (aY D) 3):=by
   rcases not_and_or.mp h0 with h | h
   · exact hC.zero i j k h
   · exact hC'.zero i j k h
  rcases hz with ⟨a1,a2,a3,a4⟩ | ⟨b1,b2,b3,b4,b5⟩
  · by_cases hk:k<aD (aY D) 2
    · have:=K1 i j (k - aD (aY D) 1) (by omega) (by omega) (by omega)
      rwa[e0,XN,XN,VL a3]at this
    · have:=K3 i j (k - aD (aY D) 2) (by omega) (by omega) (by omega)
      rw [e0,XN,XN,
        VL (show aD (aY D) 2≤k by omega)]at this
      rwa[WD (hC.bd i j k),WD (hC'.bd i j k)]at this
  · have:=K2 (i - aD (aY D) 1) j (k - aD (aY D) 2) (by omega) (by omega) (by omega)
    rwa[e0,XN,VL b1,VL b4]at this
 funext i j k
 apply YU
 rw[← QC D C i j k, ← QC D C' i j k]
 exact key _ _ _
lemma z6 {p m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0})
    (D:a8 m) (h2:2<D.1.val) (h3:D.1.val=3)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):
    (jr hp T D B).ncard≤
      (∑ β ∈(ZR (min (∑ v,bT D ⟨aW h2,v⟩)
          (∑ v,bT D ⟨bZ h2,v⟩)+1)).filter
          (λβ=> (∑ v,bT D ⟨bZ h2,v⟩)≤D.2.1.val*β),
        p ^(D.2.1.val*(β *(aF D (aW h2)+(∑ v,bT D ⟨bZ h2,v⟩)+1 - β)))*
          p ^ (((aF D (aP h2)).choose 2 - aF D (aW h2))*
              (∑ v,bT D ⟨aW h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β))*
        p ^(((aF D (aP h2)).choose 2 - aF D (aW h2))*
          ∑ v,bT D ⟨bZ h2,v⟩):=by
  rcases (jr hp T D B).eq_empty_or_nonempty with hE | ⟨C0,Mv⟩
  · rw[hE,XH]
    exact Z4 _
  obtain ⟨G0, -,u0,d0,X0,r0,nC,ab8,lN,aa3,e0⟩:=Mv
  obtain ⟨c1,c2,c3, -, -, -,c7,c8⟩:=nC.k7 hp ab8 lN aa3 e0
  have hn0:d0.n=aD r0 D.1.val:=by rw[← c1]; exact nC.iw.symm
  have Ih:r0 0=aY D 0:= c3 0 (by rw[c1]; omega)
  have ab9:r0 1=aY D 1:= c3 1 (by rw[c1]; omega)
  have acr :=(nC.K_ hn0 (by omega) nC.w5).1
  have wC:∀ C∈jr hp T D B,DK p hp.pos D h2 B (cP d0 r0) C:=by
   rintro C ⟨G, -,u,d,X,r,hS,b8,bU,hsum,e⟩;obtain ⟨g1,g2,g3, -, -, -,g7, -⟩:=hS.k7 hp b8 bU hsum e
   refine hS.aad hp b8 bU hsum e h2 h3 _
     (Bh hS nC bU (g2.trans c2.symm) ?_ ?_)
   · rw[g3 1 (by rw[g1]; omega),ab9]
   · intro k hk
     rw[g7 k hk,c7 k (by rw[c2, ← g2]; exact hk)]
  have ko:∀ j:Fin (aF D (aW h2)),j.val< r0 1:=λj=>by have:j.val<aY D 1:=j.isLt;omega
  have FZ:∀ q∈gT D h2 (dW D) (cP d0 r0),q.1<q.2∧(q.1:ℕ)<D.2.1.val:=by
   intro q hq;obtain ⟨j,uO,Aw⟩:=(ZI.mp hq).2;rw[← c8 _ (ko j)]at uO;refine ⟨?_,?_⟩
   · show q.1.val<q.2.val
     rw[uO,Aw]
     exact nC.rJ lN (ko j)
   · rw[uO, ← c2]
     have:=nC.Ez lN j.val (ko j)
     omega
  have uZ:∀ j:Fin (aF D (aW h2)),dW D j.val<aF D (aP h2):=by intro j;show dW D j.val<aY D 0;rw[← c8 _ (ko j), ← Ih];have:=nC.Ez lN j.val (ko j);omega
  have vT:∀ j:Fin (aF D (aW h2)),cP d0 r0 j.val<aF D (aP h2):=by intro j;show cP d0 r0 j.val<aY D 0;rw[← Ih];have:=nC.jN lN j.val (ko j);omega
  obtain ⟨F,hF⟩:∃ F:Fin (aF D (aW h2))→
      Fin (aF D (aP h2))×Fin (aF D (aP h2)),
      ∀ j,(F j).1.val=dW D j.val∧(F j).2.val= cP d0 r0 j.val:=
    ⟨λj=> (⟨_,uZ j⟩,⟨_,vT j⟩),λj=> ⟨rfl,rfl⟩⟩
  have aax:Zv F:=by
   intro j j' F3;have e1:dW D j.val=dW D j'.val:=by rw[← (hF j).1, ← (hF j').1,F3]
   have e2:cP d0 r0 j.val= cP d0 r0 j'.val:=by rw[← (hF j).2, ← (hF j').2,F3]
   rw[← c8 _ (ko j), ← c8 _ (ko j')]at e1;exact YU (nC.zH lN (ko j) (ko j') e1 e2)
  have rG:gT D h2 (dW D) (cP d0 r0)=Za.image F:=by
   ext q;simp only[gT,ZI,Zd,true_and,X6];constructor
   · rintro ⟨j,h1,jO⟩
     exact ⟨j,Vv (YU ((hF j).1.trans h1.symm)) (YU ((hF j).2.trans jO.symm))⟩
   · rintro ⟨j,rfl⟩
     exact ⟨j,(hF j).1,(hF j).2⟩
  have Bc:(gT D h2 (dW D) (cP d0 r0)).card=aF D (aW h2):=by rw[rG,XK _ aax,Y9,Z3]
  have acS:=xh (p:=p) (c:=D.1.val) (r :=aF D) (a:=bT D) hp h2
    (iW D B (aP h2)) (iW D B (aW h2)) (iW D B (bZ h2)) (s:=D.2.1.val)
    (by show D.2.1.val≤aY D 0; rw[← c2, ← Ih]; exact acr)
    (gT D h2 (dW D) (cP d0 r0)) FZ (El D h2 (dW D) (cP d0 r0))
    (zv p D h2 (iW D B (aP h2)) (iW D B (aW h2)) (iW D B (bZ h2))
      (gT D h2 (dW D) (cP d0 r0)) (El D h2 (dW D) (cP d0 r0))) (λx hx =>hx.1)
  rw[Bc]at acS
  have Ju:=s6 (Γ:=EE p D h2)
    (nJ (p:=p) (λv:Fin (aF D (bZ h2))=>bT D ⟨bZ h2,v⟩))
    (gT D h2 (dW D) (cP d0 r0)) (λq hq=> (FZ q hq).1)
    (λ_ _=> ⟨0,Y8 hp.pos _⟩)
  rw[Bc]at Ju
  have hΛfin:(zv p D h2 (iW D B (aP h2)) (iW D B (aW h2)) (iW D B (bZ h2))
      (gT D h2 (dW D) (cP d0 r0)) (El D h2 (dW D) (cP d0 r0))).Finite:=by
   refine (Ow (λy:(Fin (aF D (aP h2))→Fin (aF D (aP h2))→
       (v:Fin (aF D (aW h2)))→Fin (p^bT D ⟨aW h2,v⟩))×
       (Fin (aF D (aW h2))→Fin (aF D (aP h2))→
         (v:Fin (aF D (bZ h2)))→Fin (p^bT D ⟨bZ h2,v⟩))=>
       ((λj k v=> (y.1 j k v).val,λj k v=> (y.2 j k v).val):kJ D h2))).subset ?_
   rintro x ⟨-,Mj,hx2⟩
   exact ⟨(λj k v=> ⟨x.1 j k v,Mj j k v⟩,λj k v=> ⟨x.2 j k v,hx2 j k v⟩),rfl⟩
  have eW:WT (λC=> (jV D h2 C,r5 hp.pos D h2 C))
      (jr hp T D B):=by
    intro C hC C' hC' he
    exact Jx hp.pos h2 (wC C hC) (wC C' hC') (congrArg Vd he)
      (congrArg P5 he)
  have oY:∀ C∈jr hp T D B,(λC=> (jV D h2 C,r5 hp.pos D h2 C)) C∈
      (nI D h2 (cP d0 r0) '' zv p D h2 (iW D B (aP h2)) (iW D B (aW h2))
        (iW D B (bZ h2)) (gT D h2 (dW D) (cP d0 r0))
        (El D h2 (dW D) (cP d0 r0)))×ˢ
        lY p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0)):=by
    intro C hC
    obtain ⟨x,hx,D5⟩:=(wC C hC).adw
    show (jV D h2 C,r5 hp.pos D h2 C)∈_
    exact RO ⟨x,hx,D5.symm⟩ (wC C hC).Lc
  calc (jr hp T D B).ncard
      ≤ ((nI D h2 (cP d0 r0) '' zv p D h2 (iW D B (aP h2)) (iW D B (aW h2))
          (iW D B (bZ h2)) (gT D h2 (dW D) (cP d0 r0))
          (El D h2 (dW D) (cP d0 r0)))×ˢ
          lY p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0))).ncard:=
        YL _ oY eW
          ((hΛfin.image (nI D h2 (cP d0 r0))).prod (Zb _))
    _= (nI D h2 (cP d0 r0) '' zv p D h2 (iW D B (aP h2)) (iW D B (aW h2))
          (iW D B (bZ h2)) (gT D h2 (dW D) (cP d0 r0))
          (El D h2 (dW D) (cP d0 r0))).ncard*
          (lY p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0))).ncard:=Rq
    _ ≤ (zv p D h2 (iW D B (aP h2)) (iW D B (aW h2))
          (iW D B (bZ h2)) (gT D h2 (dW D) (cP d0 r0))
          (El D h2 (dW D) (cP d0 r0))).ncard*
          (lY p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0))).ncard:=
        Zi _ (SI hΛfin)
    _≤_:=Zw acS Ju
end LfCBCount
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section LfsTransport
variable {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
end LfsTransport
section LfsIdent
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
  {g:aR c r→G} {S:aZ p a g} {h2:2<c}
  {b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ}
  {b1:Fin (r (aW h2))→Fin (r (aW h2))→ℕ} {b2:Fin (r (bZ h2))→Fin (r (bZ h2))→ℕ}
end LfsIdent
section LfsLeadCount
variable {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
end LfsLeadCount
section LfsGroup
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G}
  {r :ℕ→ℕ}
end LfsGroup
section LfsCount
end LfsCount
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
section CNT3MainDefs
def q8 {m:ℕ} (r1 r2 s m2 m3:ℕ) (D:a8 m):Prop:=
  ∃ h2:2<D.1.val,D.1.val=3∧D.2.1.val=s∧aF D (aP h2)=r1∧
    aF D (aW h2)=r2∧(∑ v,bT D ⟨aW h2,v⟩)=m2 - m3∧
    (∑ v,bT D ⟨bZ h2,v⟩)=m3
def jK (s m2 m3:ℕ):Finset ℕ:=
  (ZR (min (m2 - m3) m3+1)).filter (λβ=>m3≤ s*β)
def oP (r1 r2 s m2 m3 b2:ℕ):ℕ:=
  2 ^ (s*(b2*(r2+m3+1 - b2)))*
    2 ^((r1.choose 2 - r2)*(m2 - m3) - (r1 - s).choose 2*b2)*
      2^((r1.choose 2 - r2)*m3)
def acI:Prop:=
  ∀ m r1 r2 s lam m2 m3 r3:ℕ,∀ G∈eO m r1 r2 s lam m2 m3 r3,
    ∃ D:b7 2 m,dS Zk m G D ∧q8 r1 r2 s m2 m3 D.1∧
      kM (bT D.1)≤lC r1 r2 r3 lam m2 m3
def ac0:Prop:=
  ∃ C0:ℝ,∀ m:ℕ,1≤ m→
    (Zy (a8 m):ℝ)≤(2:ℝ)^(C0*m*((Yj 2 m:ℝ)+1))
end CNT3MainDefs
section CNT3MainArith
lemma Gt {s m2 m3 β:ℕ}:
    β∈jK s m2 m3↔β≤ min (m2 - m3) m3∧m3≤ s*β:=by
 unfold jK
 rw[ZI,Zz,Nat.lt_add_one_iff]
lemma JZ (s m2 m3:ℕ):(jK s m2 m3).card≤ min (m2 - m3) m3+1:=
  (R9 _ _).trans (Xo _).le
lemma qX (n:ℕ):(n+1).choose 2=n+n.choose 2:=by have h:=U9 n 1;rw[TP]at h;exact h
lemma zU (a b:ℕ):a.choose 2+b.choose 2≤(a+b).choose 2:=by
 induction b with
 | zero=>rw[SY,Nat.choose_eq_zero_of_lt (by norm_num:0<2),SY]
 | succ b ih=>
   rw[← Nat.add_assoc,qX (a+b),qX b]
   omega
lemma pD (e:ℕ):((2^e:ℕ):ℝ)=(2:ℝ)^(e:ℝ):=by rw[Xr];norm_cast
lemma KQ {r1 r2 s m2 m3 β:ℕ} (kF:s≤ r1) (s5:r2≤ s.choose 2)
    (Nl:m3≤ m2) (vT:β≤ m2 - m3) (hb3:β≤ m3):
    (oP r1 r2 s m2 m3 β:ℝ)=(2:ℝ)^(lJ r1 r2 s m2 m3 β):=by
 have hK:(r1 - s).choose 2+s.choose 2≤ r1.choose 2:=by have:=zU (r1 - s) s;rwa[V5 kF]at this
 have hC:r2≤ r1.choose 2:=by omega
 have hKb:(r1 - s).choose 2*β≤(r1.choose 2 - r2)*(m2 - m3):=
   Zw (by omega) vT
 have uZ:β≤ r2+m3+1:=by omega
 have e :oP r1 r2 s m2 m3 β=2^(s*(β *(r2+m3+1 - β))+
     ((r1.choose 2 - r2)*(m2 - m3) - (r1 - s).choose 2*β)+
       (r1.choose 2 - r2)*m3):=by
  unfold oP
  rw[XX,XX]
 rw[e,pD]
 congr 1
 unfold lJ
 push_cast[Vt hKb,Vt hC,Vt Nl,Vt uZ]
 ring
lemma cnt3_sum_rpow_le {I:Finset ℕ} {n:ℕ} (hI:I.card≤n+1) (g e:ℕ→ℝ) (b:ℕ)
    (hg:∀ β∈I,g β≤(2:ℝ)^(e β)) (hb:∀ β∈I,e β≤e b):
    ∑ β∈I,g β≤((n:ℝ)+1)*(2:ℝ)^(e b):=by
 calc ∑ β∈I,g β≤∑ _β∈I,(2:ℝ)^(e b):=Z7 λβ h=>
       (hg β h).trans (VJ (by norm_num) (hb β h))
   _=(I.card:ℝ)*(2:ℝ)^(e b):=by rw[Yt,nsmul_eq_mul]
   _≤((n:ℝ)+1)*(2:ℝ)^(e b):=by gcongr;exact_mod_cast hI
lemma aa1 {N m n PW:ℕ} {C0 E:ℝ}
    (hD:∀ m:ℕ,1≤ m→
      (Zy (a8 m):ℝ)≤(2:ℝ)^(C0*m*((Yj 2 m:ℝ)+1)))
    (hm:1≤ m) (hn:n≤ m) (hN:1≤N)
    (h:(N:ℝ)≤(Zy (a8 m):ℝ)*2^PW*(((n:ℝ)+1)*(2:ℝ)^E)):
    Oi 2 (N:ℝ)≤(C0+1)*(m:ℝ)*((Yj 2 m:ℝ)+1)+(PW:ℝ)+E:=by
 have h1:=hD m hm
 have h2n:n+1≤2^(Yj 2 m+1):=by
  have h':m<2^(Yj 2 m+1):=UJ (by norm_num) m
  omega
 have hL:(n:ℝ)+1≤(2:ℝ)^((Yj 2 m:ℝ)+1):=by
  have h':((n+1:ℕ):ℝ)≤((2^(Yj 2 m+1):ℕ):ℝ):=by exact_mod_cast h2n
  rw[pD]at h';push_cast at h';exact h'
 have afq:(2:ℝ)^PW=(2:ℝ)^(PW:ℝ):=(Xr 2 PW).symm
 have ad0:(0:ℝ)<N:=by exact_mod_cast hN
 have hm':(1:ℝ)≤ m:=by exact_mod_cast hm
 have Bp:(0:ℝ)≤(Yj 2 m:ℝ):=VB _
 rw[Real.logb_le_iff_le_rpow (by norm_num) ad0]
 calc (N :ℝ)≤(Zy (a8 m):ℝ)*2^PW*(((n:ℝ)+1)*(2:ℝ)^E):=h
   _ ≤ (2 :ℝ)^(C0*m*((Yj 2 m:ℝ)+1))*(2:ℝ)^(PW:ℝ)*
         ((2:ℝ)^((Yj 2 m:ℝ)+1)*(2:ℝ)^E):=by
       rw[afq]
       gcongr
   _ = (2 :ℝ)^(C0*m*((Yj 2 m:ℝ)+1)+(PW:ℝ)+
         (((Yj 2 m:ℝ)+1)+E)):=by
       rw [← UF (by norm_num), ← UF (by norm_num),
         ← UF (by norm_num)]
   _ ≤ (2:ℝ)^((C0+1)*(m:ℝ)*((Yj 2 m:ℝ)+1)+(PW:ℝ)+E):=by
       apply VJ (by norm_num)
       nlinarith[mul_nonneg (sub_nonneg.mpr hm') Bp]
lemma ac1:ac0:=by
 refine ⟨7,λm hm=>?_⟩
 have h1:=Db m hm;have f8:m<2^(Yj 2 m+1):=UJ (by norm_num) m
 have h2:(m+1)^(5*m+2)≤2^((Yj 2 m+1)*(5*m+2)):=by rw[WP];exact XT (by omega) _
 have h3:(Yj 2 m+1)*(5*m+2)≤7*m*(Yj 2 m+1):=by rw[Nat.mul_comm (Yj 2 m+1)];exact Zi _ (by omega)
 have h4:Zy (a8 m)≤2^(7*m*(Yj 2 m+1)):=
   h1.trans (h2.trans (Zq (by norm_num) h3))
 calc (Zy (a8 m):ℝ)≤((2^(7*m*(Yj 2 m+1)):ℕ):ℝ):=by exact_mod_cast h4
   _=(2:ℝ)^((7:ℝ)*m*((Yj 2 m:ℝ)+1)):=by rw[pD];congr 1;norm_num
end CNT3MainArith
section CNT3MainCount
variable {m r1 r2 s lam m2 m3 r3:ℕ}
lemma cnt3_cfactor_A (D:a8 m) (hL:q8 r1 r2 s m2 m3 D)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)):
    (jr Zk (eO m r1 r2 s lam m2 m3 r3) D B).ncard≤
      ∑ β∈jK s m2 m3,oP r1 r2 s m2 m3 β:=by
 obtain ⟨h2,h3,hs,gY,s5,bU,hs3⟩:=hL
 have h:=z6 Zk (eO m r1 r2 s lam m2 m3 r3) D h2 h3 B
 rw[bU,hs3,gY,s5]at h
 refine h.trans (VG ?_)
 rw[hs,U5]
 rfl
lemma cnt3_setup (hPW:acI) (dY:(eO m r1 r2 s lam m2 m3 r3).Nonempty):
    1 ≤ m∧s≤ r1∧r2≤ s.choose 2∧m3≤ m2∧r2≤ m2 - m3∧
      (jK s m2 m3).Nonempty∧1≤(fG m r1 r2 s lam m2 m3 r3).ncard:=by
 obtain ⟨G,hG⟩:=dY
 have hm:=Dw hG
 obtain ⟨c1,c2, -,c4, -, -⟩:=x5 hG
 have:Fact (WU 2):=⟨Zk⟩
 obtain ⟨-, -, -, -, -, -, -,sO,FK, -⟩:=(jY G).mp hG
 have Nl:m3≤ m2:=by
  have cT:ZB (lcs G 2)≤ZB (lcs G 1):=
    YK (bC (by norm_num))
  rw[sO,FK]at cT;exact g5 (p:=2) (TV 2) cT
 obtain ⟨Df,rL,hL, -⟩:=hPW m r1 r2 s lam m2 m3 r3 G hG
 have aem:r2≤ m2 - m3:=by
  obtain ⟨h2, -, -, -,s5,bU, -⟩:=hL
  have hsum:∑ _v:Fin (aF Df.1 (aW h2)),1≤∑ v,bT Df.1 ⟨aW h2,v⟩:=
    Z7 λv _=>y7 Df.1 _
  have c_:∑ _v:Fin (aF Df.1 (aW h2)),(1:ℕ)=aF Df.1 (aW h2):=by rw[Yt,Y9,Z3,smul_eq_mul,Ud]
  omega
 have hC:Df.2.2∈jr Zk (eO m r1 r2 s lam m2 m3 r3) Df.1 Df.2.1:=
   ⟨G,hG,rL⟩
 have hA:= cnt3_cfactor_A (lam:=lam) (r3:=r3) Df.1 hL Df.2.1
 have mC:0<
     (jr Zk (eO m r1 r2 s lam m2 m3 r3) Df.1 Df.2.1).ncard:=
   (Set.ncard_pos (Zb _)).mpr ⟨Df.2.2,hC⟩
 have ab5:(jK s m2 m3).Nonempty:=by
  rcases Finset.eq_empty_or_nonempty (jK s m2 m3) with h | h
  · rw[h,OT]at hA
    omega
  · exact h
 have KO:1≤(fG m r1 r2 s lam m2 m3 r3).ncard:=
   (Set.ncard_pos oE).mpr ⟨_,G,hG,rfl⟩
 exact ⟨by omega,c2,c4,Nl,aem,ab5,KO⟩
end CNT3MainCount
section CNT3MainThm
end CNT3MainThm
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section C3PWArith
lemma Fy {c:ℕ} {r :Fin c→ℕ} (a:aR c r→ℕ) (hc:c=3)
    (R0 R1 R2 S0 S1 S2:ℕ)
    (hr :∀ i:Fin c,r i=if i.val=0 then R0 else if i.val=1 then R1 else R2)
    (hs:∀ i:Fin c,sL a i=if i.val=0 then S0 else if i.val=1 then S1 else S2):
    kM a=(R0*(S1+S2)+(R0 - 1)*(S0 - R0))+(R1*S2+(R1 - 1)*(S1 - R1))+
      (R2 - 1)*(S2 - R2):=by
  subst hc
  have kG:r 0=R0:=by simp +decide [hr]
  have gY:r 1=R1:=by simp +decide [hr]
  have s5:r 2=R2:=by simp +decide [hr]
  have lN:sL a 0=S0:=by simp +decide [hs]
  have hs1:sL a 1=S1:=by simp +decide [hs]
  have bU:sL a 2=S2:=by simp +decide [hs]
  have hm0:oa a 0=S1+S2:=by unfold oa;rw[Xn,V7];simp +decide [hs1,bU]
  have hm1:oa a 1=S2:=by unfold oa;rw[Xn,V7];simp +decide [bU]
  have sO:oa a 2=0:=by unfold oa;rw[Xn,V7];simp +decide
  unfold kM
  simp only[V7,hm0,hm1,sO,lN,hs1,bU,kG,gY,s5]
  ring
end C3PWArith
section C3Layer
lemma oI {H:Type u} [Group H] (i:ℕ):
    ZB (fD H i)*ZB (lcs H (i+1))=ZB (lcs H i):=by
 have h1:=Zr ((lcs H (i+1)).subgroupOf (lcs H i))
 have h2:=YA (XO
   (bC (Xb i):lcs H (i+1)≤lcs H i)).toEquiv
 rw[h2]at h1
 rw[mul_comm]
 exact h1
lemma oN {p m:ℕ} (hp:p.Prime) {H:Type u} [Group H] [Finite H]
    {D:a8 m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (hc:dS hp m H (⟨D,(B,C)⟩:b7 p m)) (i:Fin D.1.val)
    (hlast:i.val+1<D.1.val∨lcs H (i.val+1)=⊥):
    ZB (fD H i.val)=p^sL (bT D) i:=by
 obtain ⟨u,d,X,r,hS,b8,bU,hsum,e⟩:=hc
 obtain ⟨c1, -,c3,c4, -⟩:=hS.k7 hp b8 bU hsum e
 have hn:d.n=aD r hS.nL:=hS.iw.symm
 have hi:i.val<hS.nL:=by rw[c1]; exact i.isLt
 have hl:i.val+1<hS.nL∨lcs H (i.val+1)=⊥:=by rw[c1]; exact hlast
 have h:=(hS.toaZ hp hn).Da hp.pos ⟨i.val,hi⟩ hl
 refine h.trans ?_
 congr 1
 show ∑ v:Fin (r i.val),d.a (hS.aV hn ⟨⟨i.val,hi⟩,v⟩)=
   ∑ v:Fin (aY D i.val),qZ D (aD (aY D) i.val+v.val)
 have e1:∑ v:Fin (r i.val),d.a (hS.aV hn ⟨⟨i.val,hi⟩,v⟩)=
     ∑ v:Fin (r i.val),l7 d (aD r i.val+v.val):=
   Z5 rfl (λv _=> (hS.tL hn ⟨⟨i.val,hi⟩,v⟩).symm)
 rw [e1,XJ (λv=>l7 d (aD r i.val+v)) (r i.val),
   XJ (λv=>qZ D (aD (aY D) i.val+v)) (aY D i.val),
   c3 i.val hi,lG (c:=i.val) (λw hw=>c3 w (by omega)) i.val YJ,c4]
end C3Layer
section C3Ranks
variable {G:Type u} [Group G] [Finite G] {p:ℕ} {u:ℕ→G} {d:aO}
  {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.ab_ (hp:p.Prime) (hS:aE p u d X r) (bU:2≤d.s)
    (h3:lcs G 2≠⊥) (h4:lcs G 3=⊥):hS.nL=3:=by
 have h1:=hS.t6 bU
 rcases XZ hS.nL 4 with f8 | F8
 · rcases (show hS.nL=2∨hS.nL=3 by omega) with h | h
   · exfalso
     have hb:=hS.J_ hS.iw.symm (by omega)
     rw[h]at hb
     exact h3 hb
   · exact h
 · exfalso
   have mC:=hS.O9 hp 3 (by omega)
   have c_:=hS.lM 3
   rw[h4,VA]at c_
   have hK:1≤ZB (dH p G 3):=XM
   have hP:p≤p^r 3:=by
    calc p=p^1:=(pow_one p).symm
      _≤p^r 3:=Zq hp.pos mC
   have hm:=Zw hP hK
   rw[Ud,c_]at hm
   have:=hp.two_le
   omega
lemma aE.ab3 (hp:p.Prime) (hS:aE p u d X r):r 0=ZP G:=by
 have:Fact p.Prime:=⟨hp⟩;have nZ:IsPGroup p G:=Z9 hS.fq.card;have h1:p^r 0*ZB (cD p G)=ZB (lcs G 0):=hS.lM 0;have h2:=Xg (frattini G);rw[lK nZ,eD nZ]at h2;have h3:ZB (lcs G 0)=ZB G:=by rw[lcs_zero,Yv]
 have h4:0<ZB (cD p G):=XM
 have h6:p^r 0*ZB (cD p G)=p^ZP G*ZB (cD p G):=by rw[← h2, ← h3,h1]
 exact Zj hp.two_le (YS h4 h6)
lemma aE.acf [hp:Fact p.Prime] (hS:aE p u d X r):r 1=r2 p G:=by
 have h1:p^r 1*ZB (pN p G)=ZB (lcs G 1):=hS.lM 1;have h2:ZB (lcs G 1)=ZB (pN p G)*p^r2 p G:=zo;have h4:0<ZB (pN p G):=XM
 have h6:p^r 1*ZB (pN p G)=p^r2 p G*ZB (pN p G):=by rw[h1,h2,mul_comm]
 exact Zj hp.out.two_le (YS h4 h6)
omit [Finite G] in
lemma s8 (h4:lcs G 3=⊥):commutator (lcs G 2)=⊥:=by
 rw[eq_bot_iff,Wb,YD];intro x _ y _;rw[WX];have h:⁅(x:G),(y:G)⁆∈lcs G 3:=a9 x.2 (y:G);rw[h4,WX]at h
 have e:((⁅x,y⁆:lcs G 2):G)=⁅(x:G),(y:G)⁆:=by simp only[commutatorElement_def,Subgroup.coe_mul,Subgroup.coe_inv]
 exact Zm (e.trans h)
lemma aE.acq (hp:p.Prime) (hS:aE p u d X r) (h4:lcs G 3=⊥):
    r 2=ZP (lcs G 2):=by
 have:Fact p.Prime:=⟨hp⟩
 have nZ:IsPGroup p G:=Z9 hS.fq.card
 have hK:IsPGroup p (lcs G 2):=nZ.to_subgroup _
 have wc:=s8 h4
 have N4:(cD p (lcs G 2)).map (lcs G 2).subtype=dH p G 2:=by
  show (ZA (ZF (λg:lcs G 2=>g^p))⊔
      commutator (lcs G 2)).map (lcs G 2).subtype=
    lcs G 3⊔ZA (ZF (λg:lcs G 2=> (g:G)^p))
  rw[wc,sup_bot_eq,h4,bot_sup_eq,XV, ← Wi];refine congrArg ZA (congrArg ZF ?_);funext g;exact map_pow (lcs G 2).subtype g p
 have l9:ZB ((cD p (lcs G 2)).map (lcs G 2).subtype)=
     ZB (cD p (lcs G 2)):=
   (YA (Subgroup.equivMapOfInjective _ _ (lcs G 2).subtype_injective).toEquiv).symm
 rw[N4]at l9
 have h1:p^r 2*ZB (dH p G 2)=ZB (lcs G 2):=hS.lM 2
 have h2:=Zr (cD p (lcs G 2))
 have h3:(cD p (lcs G 2)).index =p^ZP (lcs G 2):= o4 hK
 rw[h3]at h2
 have h5:0<ZB (cD p (lcs G 2)):=XM
 have h6:p^r 2*ZB (cD p (lcs G 2))=
     p^ZP (lcs G 2)*ZB (cD p (lcs G 2)):=
   calc p^r 2*ZB (cD p (lcs G 2))=p^r 2*ZB (dH p G 2):=by rw[l9]
     _=ZB (lcs G 2):=h1
     _=ZB (cD p (lcs G 2))*p^ZP (lcs G 2):=h2.symm
     _=p^ZP (lcs G 2)*ZB (cD p (lcs G 2)):=mul_comm _ _
 exact Zj hp.two_le (YS h5 h6)
omit [Finite G] in
lemma aE.LD (hS:aE p u d X r):bD G≤d.s:=by
 unfold bD;apply Wj;refine ⟨λi:Fin d.s=>u i.val,?_⟩
 have e:ZF (λi:Fin d.s=>u i.val)=u '' ZJ d.s:=by
   ext y;constructor
   · rintro ⟨i,rfl⟩
     exact ⟨i.val,i.isLt,rfl⟩
   · rintro ⟨i,hi,rfl⟩
     exact ⟨⟨i,hi⟩,rfl⟩
 rw[e];exact hS.w5
end C3Ranks
section CNT3Codes
variable {m r1 r2 s lam m2 m3 r3:ℕ}
noncomputable def jd (m r1 r2 s lam m2 m3 r3:ℕ):Finset (a8 m):=by
 classical
 exact Za.filter (λD =>D.2.1.val=s∧∃ G∈eO m r1 r2 s lam m2 m3 r3,
   ∃ x:(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m))×
     (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)),
     dS Zk m G (⟨D,x⟩:b7 2 m))
lemma vH {D:a8 m}:
    D ∈ jd m r1 r2 s lam m2 m3 r3↔D.2.1.val=s∧∃ G∈eO m r1 r2 s lam m2 m3 r3,
      ∃ x:(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m))×
        (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)),
        dS Zk m G (⟨D,x⟩:b7 2 m):=by
 simp only[jd,ZI,Zd,true_and]
lemma ac2:∀ G∈eO m r1 r2 s lam m2 m3 r3,∃ D:b7 2 m,
    dS Zk m G D ∧D.1∈jd m r1 r2 s lam m2 m3 r3:=by
 intro G hG
 have:Fact (WU 2):=⟨Zk⟩
 have hsG:bD G=s:=((jY G).mp hG).2.2.2.2.2.1
 have wZ:lcs G 1≠⊥:=by intro h;apply hG.2.1;rw[eq_bot_iff, ← h];exact bC (by norm_num)
 obtain ⟨u,d,X,r,bU,pH, -, -, -, -,b8, -,hS⟩:=r8 Zk hG.1 wZ
 have hsum:∑ t,d.a t=m:=by have h1:=hS.fq.card;rw[hG.1]at h1;exact (Zj (TV 2) h1).symm
 have Ly:2≤d.s:=by rw[pH]; exact bU
 have hc:dS Zk m G (hS.lA Zk m b8 Ly hsum):=
   ⟨u,d,X,r,hS,b8,Ly,hsum,rfl⟩
 have hDs:(hS.lA Zk m b8 Ly hsum).1.2.1.val=s:=pH.trans hsG
 exact ⟨_,hc,vH.mpr ⟨hDs,G,hG,(hS.lA Zk m b8 Ly hsum).2,hc⟩⟩
lemma cnt3_code_facts {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s lam m2 m3 r3)
    {D:a8 m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)}
    (hc:dS Zk m G (⟨D,(B,C)⟩:b7 2 m)):
    D.1.val=3∧aY D 0=r1∧aY D 1=r2∧aY D 2=r3∧s≤D.2.1.val∧m3≤ m2∧
      (∀ h:0<D.1.val,sL (bT D) ⟨0,h⟩=r1+lam)∧
      (∀ h:1<D.1.val,sL (bT D) ⟨1,h⟩=m2 - m3)∧
      (∀ h:2<D.1.val,sL (bT D) ⟨2,h⟩=m3):=by
 have:Fact (WU 2):=⟨Zk⟩
 obtain ⟨c_,h3,h4,gY,s5,hs, -,sO,FK,hr3⟩:=(jY G).mp hG
 have hm:=Dw hG
 have hc':=hc
 obtain ⟨u,d,X,r,hS,b8,bU,hsum,e⟩:=hc
 obtain ⟨c1,c2,c3, -⟩:=hS.k7 Zk b8 bU hsum e
 have hnL:=hS.ab_ Zk bU h3 h4
 have hD3:D.1.val=3:= c1.symm.trans hnL
 have L1:∀ h:1<D.1.val,sL (bT D) ⟨1,h⟩+m3=m2:=by
  intro h
  have a1:ZB (fD G 1)=2^sL (bT D) ⟨1,h⟩:=
    oN Zk hc' ⟨1,h⟩ (XC (show 1+1<D.1.val by omega))
  have a2:ZB (fD G 1)*ZB (lcs G 2)=ZB (lcs G 1):=
    oI 1
  rw[a1,sO,FK, ← XX]at a2;exact Zj (TV 2) a2
 have h1D:1<D.1.val:=by omega
 have afn:m3≤ m2:=by have:=L1 h1D;omega
 refine ⟨hD3,?_,?_,?_,?_,afn,?_,?_,?_⟩
 · rw[← c3 0 (by omega),hS.ab3 Zk,gY]
 · rw[← c3 1 (by omega),hS.acf,s5]
 · rw[← c3 2 (by omega),hS.acq Zk h4,hr3]
 · rw[← c2, ← hs]
   exact hS.LD
 · intro h
   have a1:ZB (fD G 0)=2^sL (bT D) ⟨0,h⟩:=
     oN Zk hc' ⟨0,h⟩ (XC (show 0+1<D.1.val by omega))
   have a2:ZB (fD G 0)*ZB (lcs G 1)=ZB (lcs G 0):=
     oI 0
   rw[a1,sO,lcs_zero,Yv,c_, ← XX]at a2
   have:=Zj (TV 2) a2
   omega
 · intro h
   have:=L1 h
   omega
 · intro h
   have a1:ZB (fD G 2)=2^sL (bT D) ⟨2,h⟩:=
     oN Zk hc' ⟨2,h⟩ (XS h4)
   have a2:ZB (fD G 2)*ZB (lcs G 3)=ZB (lcs G 2):=
     oI 2
   rw[a1,h4,VA,Ud,FK]at a2
   exact Zj (TV 2) a2
lemma m7 {D:a8 m} (hD:D∈jd m r1 r2 s lam m2 m3 r3):
    D.1.val=3∧aY D 0=r1∧aY D 1=r2∧aY D 2=r3∧D.2.1.val=s∧m3≤ m2∧
      (∀ h:0<D.1.val,sL (bT D) ⟨0,h⟩=r1+lam)∧
      (∀ h:1<D.1.val,sL (bT D) ⟨1,h⟩=m2 - m3)∧
      (∀ h:2<D.1.val,sL (bT D) ⟨2,h⟩=m3):=by
 obtain ⟨hDs,G,hG,⟨B,C⟩,hc⟩:=vH.mp hD
 obtain ⟨a1,a2,a3,a4, -,a6⟩:= cnt3_code_facts hG hc
 exact ⟨a1,a2,a3,a4,hDs,a6⟩
lemma CY {D:a8 m} (hD:D∈jd m r1 r2 s lam m2 m3 r3)
    (h2:2<D.1.val):
    aF D (aP h2)=r1∧aF D (aW h2)=r2∧aF D (bZ h2)=r3∧
      D.2.1.val=s∧m3≤ m2∧
      ∑ v,bT D ⟨aP h2,v⟩=r1+lam∧∑ v,bT D ⟨aW h2,v⟩=m2 - m3∧
      ∑ v,bT D ⟨bZ h2,v⟩=m3:=by
 obtain ⟨-,hR0,hR1,hR2,hs,hm,nC,N8,QD⟩:=m7 hD
 exact ⟨hR0,hR1,hR2,hs,hm,nC (by omega),N8 (by omega),QD h2⟩
lemma Jh {D:a8 m} (hD:D∈jd m r1 r2 s lam m2 m3 r3):
    kM (bT D)=lC r1 r2 r3 lam m2 m3:=by
 obtain ⟨h3,hR0,hR1,hR2, -,hm,nC,N8,QD⟩:=m7 hD
 rw[Fy (bT D) h3 r1 r2 r3 (r1+lam) (m2 - m3) m3 ?_ ?_]
 · unfold lC
   rw[V5 hm,Yk]
 · rintro ⟨i,hi⟩
   have:i<3:=by omega
   interval_cases i
   · show aY D 0=_
     simp[hR0]
   · show aY D 1=_
     simp[hR1]
   · show aY D 2=_
     simp[hR2]
 · rintro ⟨i,hi⟩
   have:i<3:=by omega
   interval_cases i
   · rw[nC hi]
     simp
   · rw[N8 hi]
     simp
   · rw[QD hi]
     simp
lemma aaL {D:a8 m} (hD:D∈jd m r1 r2 s lam m2 m3 r3):
    kM (bT D)≤lC r1 r2 r3 lam m2 m3:=
  (Jh hD).le
end CNT3Codes
section CNT3Data
end CNT3Data
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
open Module
universe u
section CbtAbstract
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
end CbtAbstract
section CbtRed
end CbtRed
section CbtTup
def EU {r n:ℕ} {M:Type*} [Neg M] [Zero M] (y:Fin r→Fin r→Fin n→M):
    Fin n→Matrix (Fin r) (Fin r) M:=
  λv j k=>if j<k then y j k v else if k<j then -y k j v else 0
def gX (p:ℕ) {r n:ℕ} (x:Fin r→Fin r→Fin n→ℕ):
    Fin n→Matrix (Fin r) (Fin r) (ZMod p):=
  EU (λj k v=> (x j k v:ZMod p))
lemma M7 {r n:ℕ} {M:Type*} [Neg M] [Zero M] {y y':Fin r→Fin r→Fin n→M}
    (h:∀ j k,j<k→∀ v,y j k v=y' j k v):EU y=EU y':=by
 funext v
 ext j k
 show (if j<k then y j k v else if k<j then -y k j v else 0)=
   (if j<k then y' j k v else if k<j then -y' k j v else 0)
 split_ifs with h1 h2
 · exact h j k h1 v
 · rw[h k j h2 v]
 · rfl
lemma Fj {F:Type*} [Field F] {r n:ℕ} (y:Fin r→Fin r→Fin n→F)
    (M:Fin n→Matrix (Fin r) (Fin r) F) (hA:∀ v,Alt2.kP (M v))
    (h:∀ j k,j<k→∀ v,M v j k=y j k v):EU y=M:=by
 funext v
 ext j k
 show (if j<k then y j k v else if k<j then -y k j v else 0)=M v j k
 split_ifs with h1 h2
 · exact (h j k h1 v).symm
 · rw[(hA v).2 k j,h k j h2 v]
 · have vW:j=k:=le_antisymm (not_lt.1 h2) (not_lt.1 h1)
   subst vW
   exact ((hA v).1 _).symm
lemma MQ (p:ℕ) {m:ℕ} (D:a8 m) (h2:2<D.1.val) (co:ℕ→ℕ)
    (x:kJ D h2):gX p (nI D h2 co x).1=gX p x.1:=
  M7 λj k vW v=>by
    show (((if j<k then x.1 j k v else 0:ℕ)):ZMod p)=_
    rw[if_pos vW]
end CbtTup
section CbtLead
variable {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
end CbtLead
section CbtBasis
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
  {g:aR c r→G}
lemma aZ.aaA [hp:Fact p.Prime] [Finite G] (S:aZ p a g)
    (h0:0<c) (kG:p^r ⟨0,h0⟩*ZB (cD p G)=ZB G):
    ∃ bV:Basis (Fin (r ⟨0,h0⟩)) (ZMod p) (Additive (VQ p G)),
      ∀ j,bV j=ZC (cI p G (g ⟨⟨0,h0⟩,j⟩)):=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yy (ZMod p) (Additive (VQ p G)):=inferInstance
 let w:Fin (r ⟨0,h0⟩)→ Additive (VQ p G):=λj=>
   ZC (cI p G (g ⟨⟨0,h0⟩,j⟩))
 have key : ∀ x:G,ZC (cI p G x)∈ZT (ZMod p) (ZF w):=by
  intro x;have hx:x∈lcs G ((⟨0,h0⟩:Fin c):ℕ):=ZQ x
  have hb:=S.pO ⟨0,h0⟩ ((cI p G).comp (lcs G ((⟨0,h0⟩:Fin c):ℕ)).subtype)
    (fun y hy=>by
      show cI p G (y:G)=1;refine (Zn).1 ?_;rw[EO]
      exact dK p 0 hy)
    (λv=> (S.nf.coord x ⟨⟨0,h0⟩,v⟩).val)
    (mD g S.mem (λh=> (S.nf.coord x h).val) ⟨0,h0⟩) hx
    (S.oB ⟨0,h0⟩ hx)
  have e : ZC (cI p G x)=∑ v,(S.nf.coord x ⟨⟨0,h0⟩,v⟩).val•w v:=by
   calc Additive.ofMul (cI p G x)=ZC
         ((cI p G).comp (lcs G ((⟨0,h0⟩:Fin c):ℕ)).subtype ⟨x,hx⟩):=rfl
     _ = ZC (∏ v:Fin (r ⟨0,h0⟩),
         (cI p G).comp (lcs G ((⟨0,h0⟩:Fin c):ℕ)).subtype
           ⟨g ⟨⟨0,h0⟩,v⟩,S.mem ⟨⟨0,h0⟩,v⟩⟩^(S.nf.coord x ⟨⟨0,h0⟩,v⟩).val):=
         congrArg ZC hb
     _=_:=by rw[ofMul_prod];exact Z5 rfl λv _=>ofMul_pow _ _
  rw[e]
  exact sum_mem λv _=>nsmul_mem (Z6 (SH (f:=w) v):
    w v∈ZT (ZMod p) (ZF w)) _
 have rV:⊤≤ZT (ZMod p) (ZF w):=by
  intro y _;obtain ⟨x,hx⟩:= cV (p:=p) (G:=G) (ZK y)
  have e:y=ZC (cI p G x):=by rw[hx];rfl
  rw[e];exact key x
 have c_:Zy (Fin (r ⟨0,h0⟩))=WV (ZMod p) (Additive (VQ p G)):=by rw[Z3];have h1:=jo (p:=p) (cD p G);rw[y8 (p:=p) (G:=G)]at h1;have h3:=Zr (cD p G);rw[h1, ← kG,mul_comm (p^r ⟨0,h0⟩)]at h3;have mC:0<ZB (cD p G):=XM;exact (Zj hp.out.two_le (Xp mC h3)).symm
 refine ⟨basisOfTopLeSpanOfCardEqFinrank w rV c_,λj=>?_⟩
 rw[Ru]
end CbtBasis
section CbtTuple
variable {G:Type} [Group G] [Finite G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G}
  {r :ℕ→ℕ}
end CbtTuple
section CbtBrDef
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
end CbtBrDef
section CbtReal
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
  {g:aR c r→G} {S:aZ p a g} {h2:2<c}
  {b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ}
  {b1:Fin (r (aW h2))→Fin (r (aW h2))→ℕ}
  {b2:Fin (r (bZ h2))→Fin (r (bZ h2))→ℕ}
end CbtReal
section CbtLeadBreadth
variable {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
end CbtLeadBreadth
section CbtCount
end CbtCount
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
section CNT3Final
lemma ad7:acI:=by
 intro m r1 r2 s lam m2 m3 r3 G hG;obtain ⟨D,hc,hD⟩:=ac2 G hG;have h3:D.1.1.val=3:=(m7 hD).1;have h2:2<D.1.1.val:=by omega
 obtain ⟨gY,s5, -,hs, -, -,bU,hs3⟩:=CY hD h2;exact ⟨D,hc,⟨h2,h3,hs,gY,s5,bU,hs3⟩,aaL hD⟩
variable {m r1 r2 s lam m2 m3 r3:ℕ}
end CNT3Final
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
section Mult3FinalDefs
abbrev ow:Type 1:=(m k:ℕ)→FiniteGrp.{0}→ b7 2 m→Prop
abbrev EH {m:ℕ} (D:a8 m):Type:=
  Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)
def oG (F:ow) (m r1 r2 s m2 m3 r3 k:ℕ) (D:a8 m)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)):Set (EH D):=
  {C | ∃ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,F m k G (⟨D,(B,C)⟩:b7 2 m)}
def aaa (F:ow):Prop:=
  ∃ C :ℕ,∀ m r1 r2 s m2 m3 r3 k:ℕ,∀ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,
    (∀ x:b7 2 m,F m k G x→dS Zk m G x∧x.1.2.1.val=s)∧
      2^((r1 - s)^2)≤{x:b7 2 m | F m k G x}.ncard*2^((r1 - s)*k+C*m)
def aah (F : ow):Prop:=
  ∃ C : ℕ, ∀ m r1 r2 s m2 m3 r3 k:ℕ,∀ D:a8 m,q8 r1 r2 s m2 m3 D→
    ∀ B : Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m),
      ∃ S : ℕ→ Set (EH D),
        oG F m r1 r2 s m2 m3 r3 k D B⊆ ⋃ β∈jK s m2 m3,S β∧
          ∀ β∈jK s m2 m3,(S β).ncard*2^(s*k*r2)≤
            oP r1 r2 s m2 m3 β *2^(k*(r1 - k)+C*m)
def QW : Prop:=
  ∃ C : ℝ, ∀ m r1 r2 s m2 m3 r3:ℕ,(eO m r1 r2 s 0 m2 m3 r3).Nonempty→
    ∃ b2 k : ℕ,m3≤ s*b2∧b2≤ m2 - m3∧b2≤ m3∧k≤ r1 - s∧
      Real.logb 2 ((fG m r1 r2 s 0 m2 m3 r3).ncard:ℝ)≤
        C * (m:ℝ)*((Yj 2 m:ℝ)+1)+(lC r1 r2 r3 0 m2 m3:ℝ)+
          lJ r1 r2 s m2 m3 b2 - ((r1 - s:ℕ):ℝ)^2+
            (k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2)
end Mult3FinalDefs
namespace Mult3
section M3FDecomp
variable {m r1 r2 s m2 m3 r3:ℕ}
lemma ach {lam z k:ℕ} {G:FiniteGrp.{0}}
    (hG:G∈fF m r1 r2 s lam m2 m3 r3 z k):k≤ r1 - s:=by
 have:=GQ hG
 omega
lemma aaw {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s 0 m2 m3 r3):
    ∃ k:ℕ,k≤ r1 - s∧G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k:=by
 obtain ⟨z,k,h1,h2,hz⟩:=BG hG
 have F5:z=r1 - s:=by omega
 rw[F5]at hz
 exact ⟨k,ach hz,hz⟩
lemma zL:
    (fG m r1 r2 s 0 m2 m3 r3).ncard≤
      ∑ k∈ZR (r1 - s+1),(iz m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:=by
 have gG:fG m r1 r2 s 0 m2 m3 r3⊆
     ⋃ k∈ZR (r1 - s+1),iz m r1 r2 s 0 m2 m3 r3 (r1 - s) k:=by
  rintro _ ⟨G,hG,rfl⟩
  obtain ⟨k,hk,hGk⟩:=aaw hG
  exact Vg.2 ⟨k,Zz.2 (by omega),G,hGk,rfl⟩
 have Cv:(⋃ k∈ZR (r1 - s+1),
     iz m r1 r2 s 0 m2 m3 r3 (r1 - s) k).Finite:=
   oE.subset (Set.iUnion₂_subset λk _=>sP)
 exact (YY gG Cv).trans (nT _ _)
end M3FDecomp
end Mult3
section M3FBook
lemma zE {β:Type*} [Fintype β] (T:Set FiniteGrp.{0})
    (hT:(Yq (ZM FiniteGrp.{0}) '' T).Finite)
    (R:FiniteGrp.{0}→β→Prop)
    (NR:∀ G∈T,∀ H∈T,∀ d,R G d→R H d→Nonempty (G≃*H)) (M:ℕ)
    (hM:∀ G∈T,M≤{d | R G d}.ncard):
    (Yq (ZM FiniteGrp.{0}) '' T).ncard*M≤
      {d | ∃ G∈T,R G d}.ncard:=by
  classical
  let P:Quotient (ZM FiniteGrp.{0})→Finset β:=λq=>
    Za.filter (λd=> ∃ G∈T,
      Yq (ZM FiniteGrp.{0}) G=q∧R G d)
  have wM:∀ x∈hT.toFinset,∀ y∈hT.toFinset,x≠y→Disjoint (P x) (P y):=by intro x _ y _ Bl;rw[U3];intro d hdx hdy;simp only[P,ZI,Zd,true_and]at hdx hdy;obtain ⟨G,hG,rfl,hGd⟩:=hdx;obtain ⟨H,hH,rfl,hHd⟩:=hdy;apply Bl;obtain ⟨e⟩:=NR G hG H hH d hGd hHd;exact Sd ⟨Xm (TZ e)⟩
  have gG:∀ q∈hT.toFinset,P q⊆(Zb {d | ∃ G∈T,R G d}).toFinset:=by intro q _ d hd;simp only[P,ZI,Zd,true_and]at hd;obtain ⟨G,hG, -,hGd⟩:=hd;rw[S8];exact ⟨G,hG,hGd⟩
  have hTq:∀ q∈hT.toFinset,M≤(P q).card:=by
   intro q hq;rw[S8]at hq;obtain ⟨G,hG,rfl⟩:=hq;refine (hM G hG).trans ?_
   calc {d | R G d}.ncard≤((P (Yq (ZM FiniteGrp.{0})
         G):Finset β):Set β).ncard:=by
         refine YY (λd hd=>?_) (Ph _)
         exact Yx.2 (ZI.2 ⟨Zd _,G,hG,rfl,hd⟩)
     _=_:=Xw _
  have h:=Mult3.O7 hT.toFinset P wM _ gG M hTq
  rw[YG _ hT,YG _ (Zb _)]
  exact h
lemma D4 {β:Type*} [Fintype β] (T:Set FiniteGrp.{0})
    (hT:(Yq (ZM FiniteGrp.{0}) '' T).Finite)
    (R:FiniteGrp.{0}→β→Prop)
    (NR:∀ G∈T,∀ H∈T,∀ d,R G d→R H d→Nonempty (G≃*H)) (M:ℝ)
    (hM:∀ G∈T,M≤({d | R G d}.ncard:ℝ)):
    ((Yq (ZM FiniteGrp.{0}) '' T).ncard:ℝ)*M≤
      ({d | ∃ G∈T,R G d}.ncard:ℝ):=by
  rcases lt_or_ge M 0 with hM0 | hM0
  · have h1:((Yq (ZM FiniteGrp.{0}) '' T).ncard:ℝ)*
        M≤ 0:=mul_nonpos_of_nonneg_of_nonpos (VB _) hM0.le
    exact h1.trans (VB _)
  · have h:=zE T hT R NR ⌈M⌉₊
      (λG hG=>Nat.ceil_le.mpr (hM G hG))
    have h':((Yq (ZM FiniteGrp.{0}) '' T).ncard:ℝ)*
        (⌈M⌉₊ :ℝ)≤({d | ∃ G∈T,R G d}.ncard:ℝ):=by exact_mod_cast h
    exact (Ox (Nat.le_ceil M) (VB _)).trans h'
variable {m r1 r2 s lam m2 m3 r3:ℕ}
lemma aan {D:a8 m} (hD:D∈jd m r1 r2 s lam m2 m3 r3):
    q8 r1 r2 s m2 m3 D:=by
 have h3:D.1.val=3:=(m7 hD).1
 have h2:2<D.1.val:=by omega
 obtain ⟨gY,s5, -,hs, -, -,bU,hs3⟩:=CY hD h2
 exact ⟨h2,h3,hs,gY,s5,bU,hs3⟩
noncomputable def m9 (m r1 r2 s m2 m3 r3:ℕ):
    Finset (Σ D:a8 m,(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m))):=
  (jd m r1 r2 s 0 m2 m3 r3).sigma
    (λD => (Zb (oF Zk (eO m r1 r2 s 0 m2 m3 r3) D)).toFinset)
lemma KZ:
    (m9 m r1 r2 s m2 m3 r3).card≤Zy (a8 m)*2^lC r1 r2 r3 0 m2 m3:=by
 have:Fact (WU 2):=⟨Zk⟩
 unfold m9
 rw[OF]
 have hD:∀ D∈jd m r1 r2 s 0 m2 m3 r3,
     (Zb (oF Zk (eO m r1 r2 s 0 m2 m3 r3) D)).toFinset.card≤
       2^lC r1 r2 r3 0 m2 m3:=by
  intro D hD
  rw[← YG, ← Jh hD]
  exact (uh Zk _ D).trans
    (Bb D.1.val (aF D) (bT D) (y7 D))
 refine (Z7 hD).trans ?_
 rw[Yt,smul_eq_mul]
 exact Zi _ (Finset.card_le_univ _)
lemma GD (F:ow) {k:ℕ}
    (acG:∀ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,∀ x:b7 2 m,F m k G x→
      dS Zk m G x∧x.1.2.1.val=s):
    {x : b7 2 m | ∃ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,F m k G x}.ncard≤
      ∑ i∈m9 m r1 r2 s m2 m3 r3,
        (Zb (oG F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset.card:=by
  refine Dq (β:=λi=>EH i.1) (m9 m r1 r2 s m2 m3 r3)
    (λi=> (Zb (oG F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset)
    (λi x c=>x =(⟨i.1,(i.2,c)⟩:b7 2 m)) ?_ ?_
  · intro x hx
    obtain ⟨G,hG,hF⟩:=hx
    obtain ⟨rL,hs⟩:=acG G hG x hF
    have hGc:=yD hG
    have cQ:(⟨x.1,x.2.1⟩:Σ D:a8 m,(Fin D.2.2.1.tot→Fin D.2.2.1.tot→
        Fin (2^m)))∈m9 m r1 r2 s m2 m3 r3:=by
     unfold m9
     rw[SJ]
     exact ⟨vH.2 ⟨hs,G,hGc,x.2,rL⟩,
       (Zb _).mem_toFinset.2 ⟨G,hGc,x.2.2,rL⟩⟩
    exact ⟨⟨x.1,x.2.1⟩,cQ,x.2.2,(Zb _).mem_toFinset.2 ⟨G,hG,hF⟩,rfl⟩
  · intro x1 _ x2 _ i c h1 h2
    exact h1.trans h2.symm
lemma Dt (F:ow) {k:ℕ}
    (acG:∀ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,∀ x:b7 2 m,F m k G x→
      dS Zk m G x∧x.1.2.1.val=s)
    (M:ℝ) (hM0:0≤M)
    (hM:∀ D∈jd m r1 r2 s 0 m2 m3 r3,∀ B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→
      Fin (2^m),((oG F m r1 r2 s m2 m3 r3 k D B).ncard:ℝ)≤M):
    ({x:b7 2 m | ∃ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,F m k G x}.ncard:ℝ)≤
      (Zy (a8 m):ℝ)*2^lC r1 r2 r3 0 m2 m3*M:=by
  have h1:=GD F acG
  have cT:∀ i∈m9 m r1 r2 s m2 m3 r3,
      ((Zb (oG F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset.card:ℝ)≤M:=by
   intro i hi
   rw[← YG]
   have gI:i.1∈jd m r1 r2 s 0 m2 m3 r3:=by unfold m9 at hi;exact (SJ.1 hi).1
   exact hM i.1 gI i.2
  have h2:(∑ i∈m9 m r1 r2 s m2 m3 r3,
      ((Zb (oG F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset.card:ℝ))≤
        ((m9 m r1 r2 s m2 m3 r3).card:ℝ)*M:=by
   refine (Z7 cT).trans (VG ?_)
   rw[Yt,nsmul_eq_mul]
  have h3:((m9 m r1 r2 s m2 m3 r3).card:ℝ)≤
      (Zy (a8 m):ℝ)*2^lC r1 r2 r3 0 m2 m3:=by
   exact_mod_cast KZ
  have n5:({x:b7 2 m | ∃ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,
      F m k G x}.ncard:ℝ)≤∑ i∈m9 m r1 r2 s m2 m3 r3,
        ((Zb (oG F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset.card:ℝ):=by
    exact_mod_cast h1
  exact n5.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hM0))
end M3FBook
section M3FAssembly
lemma aa2 {x a:ℝ} {u v:ℕ} (h:x*(2:ℝ)^u≤(2:ℝ)^a*(2:ℝ)^v):
    x≤(2:ℝ)^(a+(v:ℝ) - (u:ℝ)):=by
 rw [R6 (by norm_num),UF (by norm_num),Xr,
   Xr,le_div_iff₀ (by positivity)]
 exact h
lemma Nc {n a b:ℕ} (h:2^a≤n*2^b):
    (2:ℝ)^((a:ℝ) - (b:ℝ))≤(n:ℝ):=by
 rw [R6 (by norm_num),Xr,Xr,
   div_le_iff₀ (by positivity)]
 exact_mod_cast h
variable {m r1 r2 s m2 m3 r3:ℕ}
lemma GW (F :ow) {Cs Cm k b2:ℕ}
    (hS : ∀ D :a8 m,q8 r1 r2 s m2 m3 D→
      ∀ B : Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m),
        ∃ S : ℕ→ Set (EH D),
          oG F m r1 r2 s m2 m3 r3 k D B⊆ ⋃ β∈jK s m2 m3,S β∧
            ∀ β∈jK s m2 m3,(S β).ncard*2^(s*k*r2)≤
              oP r1 r2 s m2 m3 β *2^(k*(r1 - k)+Cs*m))
    (hM :∀ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,
      (∀ x:b7 2 m,F m k G x→dS Zk m G x∧x.1.2.1.val=s)∧
        2^((r1 - s)^2)≤{x:b7 2 m | F m k G x}.ncard*2^((r1 - s)*k+Cm*m))
    (kF:s≤ r1) (ab4:r2≤ s.choose 2) (Nl:m3≤ m2) (hk:k≤ r1 - s)
    (GU:∀ β∈jK s m2 m3,lJ r1 r2 s m2 m3 β≤lJ r1 r2 s m2 m3 b2):
    ((iz m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:ℝ)≤
      (Fintype.card (a8 m):ℝ)*2^lC r1 r2 r3 0 m2 m3*
        ((((min (m2 - m3) m3:ℕ):ℝ)+1)*(2:ℝ)^(lJ r1 r2 s m2 m3 b2+
          ((Cs+Cm:ℕ):ℝ)*m - ((r1 - s:ℕ):ℝ)^2+
            (k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2))):=by
  have Nr :k≤ r1:=by omega
  have oD :∀ D∈jd m r1 r2 s 0 m2 m3 r3,∀ B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→
      Fin (2^m),((oG F m r1 r2 s m2 m3 r3 k D B).ncard:ℝ)≤
        (((min (m2 - m3) m3:ℕ):ℝ)+1)*(2:ℝ)^(lJ r1 r2 s m2 m3 b2+
          ((k*(r1 - k)+Cs*m:ℕ):ℝ) - ((s*k*r2:ℕ):ℝ)):=by
   intro D hD B
   obtain ⟨S,B6,hSb⟩:=hS D (aan hD) B
   have h1:(oG F m r1 r2 s m2 m3 r3 k D B).ncard≤∑ β∈jK s m2 m3,(S β).ncard:=
     (YY B6 (Zb _)).trans (nT _ _)
   have n5:((oG F m r1 r2 s m2 m3 r3 k D B).ncard:ℝ)≤
       ∑ β∈jK s m2 m3,((S β).ncard:ℝ):=by exact_mod_cast h1
   refine n5.trans (cnt3_sum_rpow_le (JZ s m2 m3) (λβ=> ((S β).ncard:ℝ))
     (fun β=>lJ r1 r2 s m2 m3 β+((k*(r1 - k)+Cs*m:ℕ):ℝ) -
       ((s*k*r2:ℕ):ℝ)) b2 (λβ hβ=>?_) (λβ hβ=>by
         show lJ r1 r2 s m2 m3 β+_ - _≤lJ r1 r2 s m2 m3 b2+_ - _
         linarith[GU β hβ]))
   obtain ⟨hβa, -⟩:=Gt.mp hβ
   have eA:=KQ (β:=β) kF ab4 Nl (le_min_iff.mp hβa).1 (le_min_iff.mp hβa).2
   have h2:((S β).ncard:ℝ)*(2:ℝ)^(s*k*r2)≤
       (oP r1 r2 s m2 m3 β:ℝ)*(2:ℝ)^(k*(r1 - k)+Cs*m):=by
    exact_mod_cast hSb β hβ
   rw[eA]at h2
   exact aa2 h2
  have hX:=Dt F (λG hG=> (hM G hG).1) _ (by positivity) oD
  have NR:∀ G∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,
      ∀ H∈fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k,∀ d,F m k G d→F m k H d→
        Nonempty (G≃*H):=λG hG H hH d hGd hHd=>
    tq Zk ((hM G hG).1 d hGd).1 ((hM H hH).1 d hHd).1
  have hmul:=D4 (fF m r1 r2 s 0 m2 m3 r3 (r1 - s) k)
    Dl (F m k) NR
    ((2:ℝ)^((((r1 - s)^2:ℕ):ℝ) - (((r1 - s)*k+Cm*m:ℕ):ℝ)))
    (λG hG=>Nc (hM G hG).2)
  have mC:(0:ℝ)< (2:ℝ)^((((r1 - s)^2:ℕ):ℝ) - (((r1 - s)*k+Cm*m:ℕ):ℝ)):=
    Real.rpow_pos_of_pos (by norm_num) _
  have hNk :((iz m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:ℝ)≤
      (Fintype.card (a8 m):ℝ)*2^lC r1 r2 r3 0 m2 m3*
        ((((min (m2 - m3) m3:ℕ):ℝ)+1)*(2:ℝ)^(lJ r1 r2 s m2 m3 b2+
          ((k*(r1 - k)+Cs*m:ℕ):ℝ) - ((s*k*r2:ℕ):ℝ)))/
        (2:ℝ)^((((r1 - s)^2:ℕ):ℝ) - (((r1 - s)*k+Cm*m:ℕ):ℝ)):=by
   rw[le_div_iff₀ mC]
   exact hmul.trans hX
  refine hNk.trans (VG ?_)
  have hE:=Mult3.Fv (r1:ℝ) r2 s ((r1:ℝ) - s) k
  have abR:lJ r1 r2 s m2 m3 b2+((k*(r1 - k)+Cs*m:ℕ):ℝ) -
      ((s*k*r2:ℕ):ℝ) - ((((r1 - s)^2:ℕ):ℝ) - (((r1 - s)*k+Cm*m:ℕ):ℝ))=
      lJ r1 r2 s m2 m3 b2+((Cs+Cm:ℕ):ℝ)*m - ((r1 - s:ℕ):ℝ)^2+
        (k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2):=by
   push_cast[Vt Nr,Vt kF]
   linear_combination hE
  have oC:∀ a b:ℝ,(2:ℝ)^(a - b)=(2:ℝ)^a/(2:ℝ)^b:=
    λa b=>R6 (by norm_num) a b
  rw [← abR,oC (lJ r1 r2 s m2 m3 b2+((k*(r1 - k)+Cs*m:ℕ):ℝ) -
    ((s*k*r2:ℕ):ℝ))]
  ring
lemma aco (F:ow) (hS:aah F) (hM:aaa F):QW:=by
 obtain ⟨Cs,hCs⟩:=hS;obtain ⟨Cm,hCm⟩:=hM;obtain ⟨C0,Mv⟩:=ac1;refine ⟨C0+1+(((Cs+Cm:ℕ):ℝ)+1),λm r1 r2 s m2 m3 r3 dY=>?_⟩
 obtain ⟨hm,kF,ab4,Nl, -,ab5,hN⟩:= cnt3_setup ad7 dY
 obtain ⟨b2,vT,GU⟩:=
   UC (jK s m2 m3) (λβ=>lJ r1 r2 s m2 m3 β) ab5
 obtain ⟨adX,afB⟩:=Gt.mp vT
 obtain ⟨k0,C4,aeh⟩:=UC (ZR (r1 - s+1))
   (λk:ℕ=> (k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2)) ⟨0,Zz.2 (by omega)⟩
 have aeH:k0≤ r1 - s:=by rw[Zz]at C4;omega
 refine ⟨b2,k0,afB,(le_min_iff.mp adX).1,(le_min_iff.mp adX).2,aeH,?_⟩;have afT:=Dw dY.some_mem;set n:=min (m2 - m3) m3 with hn
 set P:ℝ:=(Zy (a8 m):ℝ)*2^lC r1 r2 r3 0 m2 m3*((n:ℝ)+1)
   with hP
 set Ψ:ℕ→ℝ:=λk=>lJ r1 r2 s m2 m3 b2+((Cs+Cm:ℕ):ℝ)*m -
   ((r1 - s:ℕ):ℝ)^2+(k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2) with hΨ
 have hP0:0≤P:=by rw[hP];positivity
 have pL:∀ k∈ZR (r1 - s+1),
     ((iz m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:ℝ)≤P*(2:ℝ)^(Ψ k0):=by
  intro k hk
  have kW:k≤ r1 - s:=by rw[Zz]at hk;omega
  have h:=GW F (hCs m r1 r2 s m2 m3 r3 k) (hCm m r1 r2 s m2 m3 r3 k) kF ab4
    Nl kW (b2:=b2) GU
  have hk2:(k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2)≤
      (k0:ℝ)*(2*(r1:ℝ) - s - k0 - (s:ℝ)*r2):=aeh k hk
  have qo:(2:ℝ)^(Ψ k)≤(2:ℝ)^(Ψ k0):=by
   apply VJ (by norm_num)
   simp only[hΨ];linarith[hk2]
  calc ((iz m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:ℝ)≤P*(2:ℝ)^(Ψ k):=by rw[hP,Uq _ ((n:ℝ)+1)];exact h
    _≤P*(2:ℝ)^(Ψ k0):= Ox qo hP0
 have hsum:((fG m r1 r2 s 0 m2 m3 r3).ncard:ℝ)≤
     ∑ k∈ZR (r1 - s+1),((iz m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:ℝ):=by
  exact_mod_cast (Mult3.zL (m:=m) (r1:=r1) (r2:=r2) (s:=s)
    (m2:=m2) (m3:=m3) (r3:=r3))
 have aaC:((fG m r1 r2 s 0 m2 m3 r3).ncard:ℝ)≤
     ((r1 - s+1:ℕ):ℝ)*(P*(2:ℝ)^(Ψ k0)):=by
  refine hsum.trans ((Z7 pL).trans (VG ?_))
  rw[Yt,Xo,nsmul_eq_mul]
 have hz2:((r1 - s+1:ℕ):ℝ)≤(2:ℝ)^((Yj 2 m:ℝ)+1):=by
  have h':m<2^(Yj 2 m+1):=UJ (by norm_num) m
  have h'':r1 - s+1≤2^(Yj 2 m+1):=by omega
  have e:(2:ℝ)^((Yj 2 m:ℝ)+1)=(2:ℝ)^(Yj 2 m+1):=by rw[← Xr,Nat.cast_add,PY]
  rw[e];exact_mod_cast h''
 have adQ:((fG m r1 r2 s 0 m2 m3 r3).ncard:ℝ)≤
     (Zy (a8 m):ℝ)*2^lC r1 r2 r3 0 m2 m3*
       (((n:ℝ)+1)*(2:ℝ)^(Ψ k0+((Yj 2 m:ℝ)+1))):=by
  refine aaC.trans ?_
  calc ((r1 - s+1:ℕ):ℝ)*(P*(2:ℝ)^(Ψ k0))
      ≤ (2:ℝ)^((Yj 2 m:ℝ)+1)*(P*(2:ℝ)^(Ψ k0)):=
        mul_le_mul_of_nonneg_right hz2 (mul_nonneg hP0 (Real.rpow_nonneg (by norm_num) _))
    _ = _:=by
        rw[UF (by norm_num) (Ψ k0) ((Yj 2 m:ℝ)+1),hP]
        ring
 have b8:n≤ m:=by omega
 have Cv:=aa1 Mv hm b8 hN adQ;have hm':(1:ℝ)≤ m:=by exact_mod_cast hm
 have Bp:(0:ℝ)≤(Yj 2 m:ℝ):=VB _;have hCC:(0:ℝ)≤((Cs+Cm:ℕ):ℝ):=VB _
 have key:((Cs+Cm:ℕ):ℝ)*m+((Yj 2 m:ℝ)+1)≤
     (((Cs+Cm:ℕ):ℝ)+1)*m*((Yj 2 m:ℝ)+1):=by
  nlinarith[mul_nonneg (mul_nonneg hCC (by linarith:(0:ℝ)≤ m)) Bp,
    mul_nonneg (sub_nonneg.mpr hm') (by linarith:(0:ℝ)≤(Yj 2 m:ℝ)+1)]
 simp only[hΨ]at Cv;linarith[Cv,key]
end M3FAssembly
section M3FRedA
open CategoryTheory
lemma mult3_redA_H2 (F:ow) (hSv:aah F) (hMt:aaa F):
  ∃ C : ℝ, ∀ m r1 r2 s s1 m2 m3 r3:ℕ,∀ S:Set FiniteGrp.{0},
    S = {G : FiniteGrp.{0} | ZB G=2^m∧
        (⊤:Subgroup G).lowerCentralSeries 2≠⊥∧
        (⊤:Subgroup G).lowerCentralSeries 3=⊥∧
        ZP G=r1∧
        Group.rank ((⊤:Subgroup G).lowerCentralSeries 1⧸
          ((⊤:Subgroup G).lowerCentralSeries 2).subgroupOf
            ((⊤:Subgroup G).lowerCentralSeries 1))=r2∧
        sInf {k | ∃ H:Subgroup G,(⊤:Subgroup G).lowerCentralSeries 1=
          ⁅H,H⁆⊔(⊤:Subgroup G).lowerCentralSeries 2∧ZP H=k}=s∧
        ((⊤:Subgroup G).lowerCentralSeries 1).index =2^s1∧
        ZB ((⊤:Subgroup G).lowerCentralSeries 1)=2^m2∧
        ZB ((⊤:Subgroup G).lowerCentralSeries 2)=2^m3∧
        ZP ((⊤:Subgroup G).lowerCentralSeries 2)=r3}→
    s1=r1→(s - 1).choose 2≤ r2→ S.Nonempty→
    ∃ b2 k :ℕ,m3≤ s*b2∧b2≤ m2 - m3∧b2≤ m3∧k≤ r1 - s∧
      Real.logb 2 ((Yq (isIsomorphicSetoid FiniteGrp.{0}) '' S).ncard:ℝ)≤
        C*(m:ℝ)*((Yj 2 m:ℝ)+1)+
        ((r1*m2+(r1 - 1)*(s1 - r1)+(r2*m3+(r2 - 1)*(m2 - m3 - r2))+
          (r3 - 1)*(m3 - r3):ℕ):ℝ)+
        (((r1.choose 2:ℝ) - r2)*m2+
          (b2:ℝ)*((s:ℝ)*((r2:ℝ)+m3 - b2+1) - ((r1 - s).choose 2:ℝ))) -
        ((r1 - s:ℕ):ℝ)^2+(k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2):=by
  obtain ⟨C,hC⟩:=aco F hSv hMt
  refine ⟨C,λm r1 r2 s s1 m2 m3 r3 S hS hs1 _ dY=>?_⟩
  have adG:S=eO m r1 r2 s 0 m2 m3 r3:=by rw[hS,hs1,eO,SY]
  have acx:(eO m r1 r2 s 0 m2 m3 r3).Nonempty:=by rw[← adG];exact dY
  obtain ⟨b2,k,h1,h2,h3,h4,abT⟩:=hC m r1 r2 s m2 m3 r3 acx
  refine ⟨b2,k,h1,h2,h3,h4,?_⟩
  have e1:fG m r1 r2 s 0 m2 m3 r3=
      Yq (isIsomorphicSetoid FiniteGrp.{0}) '' S:=by
   unfold fG
   rw[adG]
  rw[e1]at abT
  rw[hs1,Nat.sub_self]
  unfold lC lJ at abT
  exact abT
end M3FRedA
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
open Module
universe u
section M3tPivot
variable {F:Type*} [Field F] {n:ℕ}
def oT (s:ℕ):(Fin n→F)→ₗ[F] (Fin n→F) where
  toFun w:=λt=>if s≤t.val then w t else 0
  map_add':=by intro a b;funext t;simp only[Vz];split_ifs<;>simp
  map_smul':=by intro c a;funext t;simp only[SD,smul_eq_mul,OI];split_ifs<;>simp
lemma m4 (s:ℕ) (w:Fin n→F) (t:Fin n):
    oT (F:=F) s w t=if s≤t.val then w t else 0:=rfl
lemma Fp (s:ℕ) (K:Submodule F (Fin n→F))
    (hK:∀ w∈K,(∀ t:Fin n,s≤t.val→w t=0)→w=0):
    ∃ P:Finset (Fin n),P.card= finrank F K∧(∀ t∈P,s≤t.val)∧
      ∀ t∈P,∃ w∈K,∀ t'∈P,w t'=if t'=t then 1 else 0:=by
  classical
  set f:= oT (F:=F) (n:=n) s with hf
  have eW:Zv (f.comp K.subtype):=by
   intro a b hab;apply Zm
   have h:=hK ((a:Fin n→F) - b) (K.sub_mem a.2 b.2) (λt ht=>by
     have h1:= congrFun hab t
     have e1:(f.comp K.subtype) a t=(a:Fin n→F) t:=by show oT s (a:Fin n→F) t=_;rw[m4,if_pos ht]
     have e2:(f.comp K.subtype) b t=(b:Fin n→F) t:=by show oT s (b:Fin n→F) t=_;rw[m4,if_pos ht]
     rw[e1,e2]at h1
     rw[Sh,h1,sub_self])
   exact sub_eq_zero.mp h
  have CH:finrank F (P9 (f.comp K.subtype))= finrank F K:=
    LinearMap.finrank_range_of_inj eW
  obtain ⟨S,hS, -,kq⟩:=Alt2.C7 (P9 (f.comp K.subtype))
  have abf:∀ t∈S,s≤t.val:=by
   intro t ht;by_contra f8;obtain ⟨v,hv,hvt⟩:=kq (λi=>if i=⟨t,ht⟩ then 1 else 0)
   obtain ⟨w,rfl⟩:=R7.mp hv;have h1:=hvt ⟨t,ht⟩;rw[if_pos rfl]at h1
   have h2:(f.comp K.subtype) w t=0:=by show oT s (w:Fin n→F) t=0;rw[m4,if_neg f8]
   exact zero_ne_one (h2.symm.trans h1)
  refine ⟨S,hS.trans CH,abf,λt ht=>?_⟩
  obtain ⟨v,hv,hvt⟩:=kq (λi=>if i=⟨t,ht⟩ then 1 else 0)
  obtain ⟨w,rfl⟩:=R7.mp hv
  refine ⟨w,w.2,λt' jc=>?_⟩
  have h1:=hvt ⟨t',jc⟩
  have h2:(f.comp K.subtype) w t'=(w:Fin n→F) t':=by show oT s (w:Fin n→F) t'=_;rw[m4,if_pos (abf t' jc)]
  rw[← h2]
  refine h1.trans ?_
  by_cases L8:t'=t
  · rw[if_pos (Zm L8),if_pos L8]
  · rw[if_neg (λh=>L8 (congrArg Y4 h)),if_neg L8]
lemma Cw {V:Type*} [AddCommGroup V] [Module F V] [Finite V]:
    Finite (Submodule F V):=
  YM (λq:Submodule F V=>λx:V=>x∈q)
    (λ_ _ hpq=>SetLike.ext λx =>Iff.of_eq (congrFun hpq x))
end M3tPivot
section M3tKC
def BL (p:ℕ) {r1 r2:ℕ} (s:ℕ) (K:Submodule (ZMod p) (Fin r1→ZMod p))
    (M:Fin r2→Matrix (Fin r1) (Fin r1) (ZMod p)):Prop:=
  ∀ w∈K,∀ j:Fin r1,(j:ℕ)<s→∀ v,∑ t,M v j t *w t=0
def jp (r1 s:ℕ):Finset (Fin r1×Fin r1):=
  Za.filter (λq=>q.1<q.2∧(q.1:ℕ)<s)
lemma l_ {r1 s:ℕ} {q:Fin r1×Fin r1}:
    q∈jp r1 s↔q.1<q.2∧(q.1:ℕ)<s:=by
 unfold jp
 rw[ZI]
 exact ⟨λh=>h.2,λh=> ⟨Zd _,h⟩⟩
lemma Q3 (r1 s:ℕ):(jp r1 s).card+(r1 - s).choose 2=r1.choose 2:=by
 classical
 set T:=(Za:Finset (Fin r1×Fin r1)).filter (λq=>q.1<q.2) with sw
 have Jt:T.card=r1.choose 2:=by have h0:=j_ r1 0;rw[Uh]at h0;rw[← h0,sw];congr 1;ext q;simp
 have Mw:jp r1 s=T.filter (λq=> (q.1:ℕ)<s):=by ext q;rw[l_,sw,ZI,ZI];simp
 have FJ:(T.filter (λq=> ¬ (q.1:ℕ)<s)).card=(r1 - s).choose 2:=by rw[← j_ r1 s,sw];congr 1;ext q;simp
 rw[Mw, ← FJ,U4,Jt]
lemma mo (p:ℕ) {r n:ℕ} (x:Fin r→Fin r→Fin n→ℕ) (v:Fin n)
    (j k:Fin r):gX p x v j k=
      if j<k then ((x j k v:ℕ):ZMod p) else if k<j then -((x k j v:ℕ):ZMod p) else 0:=
  rfl
variable {p:ℕ} [hpf:Fact p.Prime]
lemma aaN {r1 r2 s:ℕ} {K:Submodule (ZMod p) (Fin r1→ZMod p)} {P:Finset (Fin r1)}
    (hP:∀ t∈P,s≤t.val) {x x':Fin r1→Fin r1→Fin r2→ℕ}
    (hx:BL p s K (gX p x)) (p8:BL p s K (gX p x'))
    (JX:∀ j t',(j,t')∈jp r1 s→t'∉P→x j t'=x' j t')
    {t:Fin r1} (ht:t∈P) {w:Fin r1→ZMod p} (hwK:w∈K)
    (hw:∀ t'∈P,w t'=if t'=t then 1 else 0) {j:Fin r1} (hj:(j:ℕ)<s)
    (v:Fin r2):((x j t v:ℕ):ZMod p)=((x' j t v:ℕ):ZMod p):=by
  have e1:=hx w hwK j hj v
  have e2:=p8 w hwK j hj v
  have hst:=hP t ht
  have hjt:j<t:=XQ.mpr (by omega)
  have key : ∑ t',(gX p x v j t' - gX p x' v j t')*w t'=
      (gX p x v j t - gX p x' v j t)*w t:=by
   refine Uz t (λt' _ jc=>?_) (λh=>absurd (Zd t) h)
   by_cases htP:t'∈P
   · rw[hw t' htP,if_neg jc,mul_zero]
   · have hc :gX p x v j t'=gX p x' v j t':=by
       rw[mo,mo];by_cases h1:j<t'
       · rw[if_pos h1,if_pos h1,JX j t' (l_.mpr ⟨h1,hj⟩) htP]
       · by_cases h2:t'<j
         · have hq:(t',j)∈jp r1 s:=
             l_.mpr ⟨h2,show (t':ℕ)<s by have:=XQ.mp h2; omega⟩
           have hjP:j∉P:=λhjP=>by have:=hP j hjP; omega
           rw[if_neg h1,if_pos h2,if_neg h1,if_pos h2,JX t' j hq hjP]
         · rw[if_neg h1,if_neg h2,if_neg h1,if_neg h2]
     rw[hc,sub_self,zero_mul]
  have hsum:∑ t',(gX p x v j t' - gX p x' v j t')*w t'=0:=by simp only[sub_mul,R5];rw[e1,e2,sub_self]
  rw [key,hw t ht,if_pos rfl,Ud,sub_eq_zero,mo,mo,
    if_pos hjt,if_pos hjt]at hsum
  exact hsum
lemma JG {y a:ℕ} (ha:1≤a) (hy:y<p^a):y/p<p^(a - 1):=by rw[VS hpf.out.pos, ← X8,V5 ha];exact hy
lemma MJ {r1 r2 s:ℕ} (hs:s≤ r1) (a:Fin r2→ℕ) (ha:∀ v,1≤a v)
    (K:Submodule (ZMod p) (Fin r1→ZMod p))
    (hK:∀ w∈K,(∀ t:Fin r1,s≤t.val→w t=0)→w=0)
    (Dp:Finset (Fin r1×Fin r1)) (FZ:∀ q∈Dp,q.1<q.2∧(q.2:ℕ)<s)
    (wD:Fin r1×Fin r1→Fin r2→ℕ)
    (Λ:Set (Fin r1→Fin r1→Fin r2→ℕ))
    (hΛ:∀ x∈Λ,BL p s K (gX p x)∧(∀ j k v,x j k v<p^a v)∧
      ∀ q∈Dp,x q.1 q.2=wD q):
    ((fun x:Fin r1→Fin r1→Fin r2→ℕ=>λq:↥(jp r1 s)=>x q.1.1 q.1.2) '' Λ).ncard*
        p^(s*finrank (ZMod p) K*r2)≤
      p^((∑ v,a v)*((jp r1 s).card - Dp.card)):=by
  classical
  obtain ⟨P,Mw,FJ,hPw⟩:=Fp (F:=ZMod p) s K hK
  choose! wv aeS hwv using hPw
  set Pc:=jp r1 s with Dz
  set Sc:Finset (Fin r1):=Za.filter (λj:Fin r1=> (j:ℕ)<s) with adJ
  set Pv:Finset (Fin r1×Fin r1):=Sc×ˢ P with adB
  set A:=(Pc \ Pv) \ Dp with acP
  have acU:Pv⊆Pc:=by intro q hq;obtain ⟨h1,h2⟩:=XL.mp hq;have hj:((q.1:Fin r1):ℕ)<s:=(ZI.mp h1).2;have ht:=FJ q.2 h2;exact l_.mpr ⟨XQ.mpr (by omega),hj⟩
  have aec:Dp⊆Pc \ Pv:=by
   intro q hq;obtain ⟨h1,h2⟩:=FZ q hq;refine X7.mpr ⟨l_.mpr ⟨h1,by have:=XQ.mp h1; omega⟩,?_⟩
   intro hv;have:=FJ q.2 (XL.mp hv).2;omega
  have adv:Sc.card=s:=by
   have e:Sc=(Za:Finset (Fin s)).map (Fin.castLEEmb hs):=by
    ext j;rw[adJ,ZI,Finset.mem_map];constructor
    · rintro ⟨-,hj⟩
      exact ⟨⟨j,hj⟩,Zd _,YU rfl⟩
    · rintro ⟨i, -,rfl⟩
      exact ⟨Zd _,i.isLt⟩
   rw[e,Finset.card_map,Y9,Z3]
  have ac9:Pv.card=s*finrank (ZMod p) K:=by rw[adB,Finset.card_product,adv,Mw]
  have afL:A.card+Dp.card+Pv.card=Pc.card:=by have h1:=Xd aec;have h2:=Xd acU;rw[acP];omega
  have afc:∀ q∈A,q∈Pc:=λq hq=>
    (X7.mp (X7.mp hq).1).1
  let ψ:=λx:Fin r1→Fin r1→Fin r2→ℕ=>λq:↥Pc=>x q.1.1 q.1.2
  let Φ :(↥Pc→Fin r2→ℕ)→
      (↥A→(v:Fin r2)→Fin (p^a v))×(↥Pv→(v:Fin r2)→Fin (p^(a v - 1))):=
    fun y=> (λq v=> ⟨y ⟨q.1,afc q.1 q.2⟩ v % p^a v,VT _ (Y8 hpf.out.pos _)⟩,
      fun q v=> ⟨(y ⟨q.1,acU q.2⟩ v/p) % p^(a v - 1),
        VT _ (Y8 hpf.out.pos _)⟩)
  have eW:WT Φ (ψ '' Λ):=by
   rintro _ ⟨x,hx,rfl⟩ _ ⟨x',p8,rfl⟩ hΦ;obtain ⟨hkx,hbx,hdx⟩:=hΛ x hx;obtain ⟨ae6,adi,aeO⟩:=hΛ x' p8
   have aet:∀ q (hq:q∈A),x q.1 q.2=x' q.1 q.2:=by
    intro q hq;funext v;have h:= congrArg (λF=> ((F.1 ⟨q,hq⟩ v:Fin _):ℕ)) hΦ
    simp only[Φ,ψ]at h;rwa[WD (hbx _ _ _),WD (adi _ _ _)]at h
   have JX:∀ j t',(j,t')∈Pc→t'∉P→x j t'=x' j t':=by
    intro j t' hq jc;by_cases hD:(j,t')∈Dp
    · exact (hdx _ hD).trans (aeO _ hD).symm
    · refine aet (j,t') ?_
      rw[acP,X7,X7]
      exact ⟨⟨hq,λhv=>jc (XL.mp hv).2⟩,hD⟩
   funext q v;show x q.1.1 q.1.2 v=x' q.1.1 q.1.2 v;have adk:=l_.mp q.2;by_cases hqv:q.1∈Pv
   · have ht:q.1.2∈P:=(XL.mp hqv).2
     have adp:=aaN FJ hkx ae6 JX ht (aeS _ ht) (hwv _ ht) adk.2 v
     rw[ZMod.natCast_eq_natCast_iff']at adp
     have abX:= congrArg (λF=> ((F.2 ⟨q.1,hqv⟩ v:Fin _):ℕ)) hΦ
     simp only[Φ,ψ]at abX
     rw [WD (JG (ha v) (hbx _ _ _)),
       WD (JG (ha v) (adi _ _ _))]at abX
     rw [← W7 (x q.1.1 q.1.2 v) p, ← W7 (x' q.1.1 q.1.2 v) p,abX,
       adp]
   · refine congrFun (JX q.1.1 q.1.2 q.2 (λht=>hqv ?_)) v
     exact XL.mpr ⟨ZI.mpr ⟨Zd _,adk.2⟩,ht⟩
  have cT:=YL Φ (λ_ _=>Set.mem_univ _) eW
    (Zb (Rh:Set ((↥A→(v:Fin r2)→Fin (p^a v))×
      (↥Pv→(v:Fin r2)→Fin (p^(a v - 1))))))
  rw [Set.ncard_univ,W3,Xx,Xx,nJ,nJ,
    YF (α:=↥A),Wf,YF (α:=↥Pv),
    Wf]at cT
  have acQ:∑ v,(a v - 1)+r2=∑ v,a v:=by
   have e1:∑ v,a v=∑ v,((a v - 1)+1):=
     Z5 rfl λv _=>by have:=ha v; omega
   rw[e1,WG];simp
  have s5:r2≤∑ v,a v:=by omega
  calc (ψ '' Λ).ncard*p^(s*finrank (ZMod p) K*r2)
      ≤((p ^∑ v,a v)^A.card*(p^∑ v,(a v - 1))^Pv.card)*
          p^(s*finrank (ZMod p) K*r2):=Zi _ cT
    _ = p^((∑ v,a v)*(Pc.card - Dp.card)):=by
        rw[← WP, ← WP, ← XX, ← XX];congr 1;have e2:Pc.card - Dp.card=A.card+s*finrank (ZMod p) K:=by omega
        have e3:∑ v,(a v - 1)=∑ v,a v - r2:=by omega
        rw[e2,ac9,e3];obtain ⟨c,hc⟩:∃ c,∑ v,a v=r2+ c:=⟨∑ v,a v - r2,by omega⟩
        rw[hc,Yk];ring
end M3tKC
section M3tSaving
variable {p:ℕ}
def e7 {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:a8 m)
    (h2:2<D.1.val) (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))
    (K:Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p)):
    Set (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):=
  {C | C∈jr hp T D B∧BL p D.2.1.val K (gX p (jV D h2 C).1)}
lemma aa4 (s2 r2 Pc X β:ℕ) (h1:r2≤Pc) (h2:β≤ s2):
    s2*(Pc - r2)+((Pc+X - Pc)*s2 - X*β)=(Pc+X - r2)*s2 - X*β:=by
 obtain ⟨e,rfl⟩:=PV h1
 obtain ⟨c,rfl⟩:=PV h2
 have e1:r2+e+X - (r2+e)=X:=by omega
 have e2:r2+e - r2=e:=by omega
 have e3:r2+e+X - r2=e+X:=by omega
 have e4:X*(β+ c) - X*β=X*c:=by rw[show X*(β+ c)=X*c+X*β by ring,Xh]
 have e5:(e+X)*(β+ c) - X*β=e *(β+ c)+X*c:=by rw[show (e+X)*(β+ c)=e *(β+ c)+X*c+X*β by ring,Xh]
 rw[e1,e2,e3,e4,e5]
 ring
lemma wS {m : ℕ} [Fact p.Prime] (hp:p.Prime) (T:Set FiniteGrp.{0})
    (D:a8 m) (h2:2<D.1.val) (h3:D.1.val=3)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))
    (K:Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p))
    (hK:∀ w∈K,(∀ t:Fin (aF D (aP h2)),D.2.1.val≤t.val→w t=0)→w=0):
    (e7 hp T D h2 B K).ncard*
        p^(D.2.1.val*finrank (ZMod p) K*aF D (aW h2))≤
      (∑ β ∈(ZR (min (∑ v,bT D ⟨aW h2,v⟩)
          (∑ v,bT D ⟨bZ h2,v⟩)+1)).filter
          (λβ=> (∑ v,bT D ⟨bZ h2,v⟩)≤D.2.1.val*β),
        p ^(D.2.1.val*(β *(aF D (aW h2)+(∑ v,bT D ⟨bZ h2,v⟩)+1 - β)))*
          p ^ (((aF D (aP h2)).choose 2 - aF D (aW h2))*
              (∑ v,bT D ⟨aW h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β))*
        p ^(((aF D (aP h2)).choose 2 - aF D (aW h2))*
          ∑ v,bT D ⟨bZ h2,v⟩):=by
  classical
  rcases (e7 hp T D h2 B K).eq_empty_or_nonempty with hE | ⟨C0,Mv⟩
  · rw[hE,XH,Pk]
    exact Z4 _
  obtain ⟨G0, -,u0,d0,X0,r0,nC,ab8,lN,aa3,e0⟩:=Mv.1
  obtain ⟨c1,c2,c3, -, -, -,c7,c8⟩:=nC.k7 hp ab8 lN aa3 e0
  have hn0:d0.n=aD r0 D.1.val:=by rw[← c1]; exact nC.iw.symm
  have Ih:r0 0=aY D 0:= c3 0 (by rw[c1]; omega)
  have ab9:r0 1=aY D 1:= c3 1 (by rw[c1]; omega)
  have acr :=(nC.K_ hn0 (by omega) nC.w5).1
  have kF:D.2.1.val≤aF D (aP h2):=by show D.2.1.val≤aY D 0;rw[← c2, ← Ih];exact acr
  have wC:∀ C∈jr hp T D B,DK p hp.pos D h2 B (cP d0 r0) C:=by
   rintro C ⟨G, -,u,d,X,r,hS,b8,bU,hsum,e⟩;obtain ⟨g1,g2,g3, -, -, -,g7, -⟩:=hS.k7 hp b8 bU hsum e
   refine hS.aad hp b8 bU hsum e h2 h3 _
     (Bh hS nC bU (g2.trans c2.symm) ?_ ?_)
   · rw[g3 1 (by rw[g1]; omega),ab9]
   · intro k hk
     rw[g7 k hk,c7 k (by rw[c2, ← g2]; exact hk)]
  have ko:∀ j:Fin (aF D (aW h2)),j.val< r0 1:=λj=>by have:j.val<aY D 1:=j.isLt;omega
  have FZ:∀ q∈gT D h2 (dW D) (cP d0 r0),q.1<q.2∧(q.2:ℕ)<D.2.1.val:=by
   intro q hq;obtain ⟨j,uO,Aw⟩:=(ZI.mp hq).2;rw[← c8 _ (ko j)]at uO;refine ⟨?_,?_⟩
   · show q.1.val<q.2.val
     rw[uO,Aw]
     exact nC.rJ lN (ko j)
   · rw[Aw, ← c2]
     exact (nC.jN lN j.val (ko j)).2
  have uZ:∀ j:Fin (aF D (aW h2)),dW D j.val<aF D (aP h2):=by intro j;show dW D j.val<aY D 0;rw[← c8 _ (ko j), ← Ih];have:=nC.Ez lN j.val (ko j);omega
  have vT:∀ j:Fin (aF D (aW h2)),cP d0 r0 j.val<aF D (aP h2):=by intro j;show cP d0 r0 j.val<aY D 0;rw[← Ih];have:=nC.jN lN j.val (ko j);omega
  obtain ⟨F,hF⟩:∃ F:Fin (aF D (aW h2))→
      Fin (aF D (aP h2))×Fin (aF D (aP h2)),
      ∀ j,(F j).1.val=dW D j.val∧(F j).2.val= cP d0 r0 j.val:=
    ⟨λj=> (⟨_,uZ j⟩,⟨_,vT j⟩),λj=> ⟨rfl,rfl⟩⟩
  have aax:Zv F:=by
   intro j j' F3;have e1:dW D j.val=dW D j'.val:=by rw[← (hF j).1, ← (hF j').1,F3]
   have e2:cP d0 r0 j.val= cP d0 r0 j'.val:=by rw[← (hF j).2, ← (hF j').2,F3]
   rw[← c8 _ (ko j), ← c8 _ (ko j')]at e1;exact YU (nC.zH lN (ko j) (ko j') e1 e2)
  have rG:gT D h2 (dW D) (cP d0 r0)=Za.image F:=by
   ext q;simp only[gT,ZI,Zd,true_and,X6];constructor
   · rintro ⟨j,h1,jO⟩
     exact ⟨j,Vv (YU ((hF j).1.trans h1.symm)) (YU ((hF j).2.trans jO.symm))⟩
   · rintro ⟨j,rfl⟩
     exact ⟨j,(hF j).1,(hF j).2⟩
  have Bc:(gT D h2 (dW D) (cP d0 r0)).card=aF D (aW h2):=by rw[rG,XK _ aax,Y9,Z3]
  set Λ:=zv p D h2 (iW D B (aP h2)) (iW D B (aW h2)) (iW D B (bZ h2))
    (gT D h2 (dW D) (cP d0 r0)) (El D h2 (dW D) (cP d0 r0)) with hΛdef
  set ΛK:Set (kJ D h2):={x | x∈Λ∧BL p D.2.1.val K (gX p x.1)} with hΛKdef
  set M := ∑ β ∈(ZR (min (∑ v,bT D ⟨aW h2,v⟩)
          (∑ v,bT D ⟨bZ h2,v⟩)+1)).filter
          (λβ=> (∑ v,bT D ⟨bZ h2,v⟩)≤D.2.1.val*β),
        p ^(D.2.1.val*(β *(aF D (aW h2)+(∑ v,bT D ⟨bZ h2,v⟩)+1 - β)))*
          p ^ (((aF D (aP h2)).choose 2 -
              (jp (aF D (aP h2)) D.2.1.val).card)*
              (∑ v,bT D ⟨aW h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β) with hM
  have oD:∀ y,(ΛK∩(λx:kJ D h2=>
      λq:↥(jp (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) ⁻¹' {y}).ncard≤M:=by
    intro y
    refine xh (p:=p) (c:=D.1.val) (r :=aF D) (a:=bT D) hp h2
      (iW D B (aP h2)) (iW D B (aW h2)) (iW D B (bZ h2)) (s:=D.2.1.val) kF
      (jp (aF D (aP h2)) D.2.1.val) (λq hq=>l_.mp hq)
      (λq v=>if h:q∈jp (aF D (aP h2)) D.2.1.val then y ⟨q,h⟩ v else 0)
      _ (λx hx =>?_)
    have hy:(λq:↥(jp (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2)=y:=hx.2
    obtain ⟨G,iG,iF,g,S,Gb,ae5,aeQ,hl,dC, -,D5⟩:=hx.1.1.1
    refine ⟨G,iG,iF,g,S,Gb,ae5,aeQ,hl,dC,λq hq=>?_,D5⟩
    funext v
    show S.jf h2 q.1 q.2 v=
      (if h:q∈jp (aF D (aP h2)) D.2.1.val then y ⟨q,h⟩ v else 0)
    rw[dif_pos hq, ← hy]
    show S.jf h2 q.1 q.2 v=x.1 q.1 q.2 v
    rw[D5]
  have aaE:=j5 ΛK (λx:kJ D h2=>
      λq:↥(jp (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) M oD
  have acO:=MJ (p:=p) kF (λv=>bT D ⟨aW h2,v⟩)
    (λv=>y7 D _) K hK (gT D h2 (dW D) (cP d0 r0)) FZ
    (El D h2 (dW D) (cP d0 r0)) (Vd '' ΛK) (by
      rintro _ ⟨x,hx,rfl⟩;obtain ⟨⟨⟨G,iG,iF,g,S, -, -, -, -, -,hDw,D5⟩,hbd, -⟩,hkc⟩:=hx;refine ⟨hkc,hbd,λq hq=>?_⟩
      rw[← hDw q hq,D5])
  have hψ:(λx:kJ D h2=>
      λq:↥(jp (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) '' ΛK=
      (fun x:Fin (aF D (aP h2))→Fin (aF D (aP h2))→Fin (aF D (aW h2))→ℕ=>
        λq:↥(jp (aF D (aP h2)) D.2.1.val)=>x q.1.1 q.1.2) '' (Vd '' ΛK):=by
    rw[Set.image_image]
  rw[← hψ,Bc]at acO
  have adM:=Q3 (aF D (aP h2)) D.2.1.val
  have abb:gT D h2 (dW D) (cP d0 r0)⊆jp (aF D (aP h2)) D.2.1.val:=
    fun q hq=>l_.mpr ⟨(FZ q hq).1,by
      have:=XQ.mp (FZ q hq).1;have:=(FZ q hq).2
      omega⟩
  have aeg:aF D (aW h2)≤(jp (aF D (aP h2)) D.2.1.val).card:=by rw[← Bc];exact Ws abb
  have hΛK : ΛK.ncard*p^(D.2.1.val*finrank (ZMod p) K*aF D (aW h2))≤
      ∑ β ∈(ZR (min (∑ v,bT D ⟨aW h2,v⟩)
          (∑ v,bT D ⟨bZ h2,v⟩)+1)).filter
          (λβ=> (∑ v,bT D ⟨bZ h2,v⟩)≤D.2.1.val*β),
        p ^(D.2.1.val*(β *(aF D (aW h2)+(∑ v,bT D ⟨bZ h2,v⟩)+1 - β)))*
          p ^ (((aF D (aP h2)).choose 2 - aF D (aW h2))*
              (∑ v,bT D ⟨aW h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β):=by
    calc ΛK.ncard*p^(D.2.1.val*finrank (ZMod p) K*aF D (aW h2))
        ≤ (((λx:kJ D h2=>
            λq:↥(jp (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) '' ΛK).ncard*M)*
          p^(D.2.1.val*finrank (ZMod p) K*aF D (aW h2)):=
          Zi _ aaE
      _ = (((λx:kJ D h2=>
            λq:↥(jp (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) '' ΛK).ncard*
          p^(D.2.1.val*finrank (ZMod p) K*aF D (aW h2)))*M:=by
          ring
      _ ≤ p ^((∑ v,bT D ⟨aW h2,v⟩)*
            ((jp (aF D (aP h2)) D.2.1.val).card - aF D (aW h2)))*M:=
          Zi _ acO
      _ = _ := by
          rw[hM,Ob];refine Z5 rfl λβ hβ=>?_
          obtain ⟨hβ1, -⟩:=ZI.mp hβ
          have hβs2:β≤∑ v,bT D ⟨aW h2,v⟩:=by have:=Zz.mp hβ1;have:=min_le_left (∑ v,bT D ⟨aW h2,v⟩) (∑ v,bT D ⟨bZ h2,v⟩);omega
          rw[mul_left_comm, ← XX];congr 2
          have hC:(aF D (aP h2)).choose 2=
              (jp (aF D (aP h2)) D.2.1.val).card+
                (aF D (aP h2) - D.2.1.val).choose 2:=adM.symm
          rw[hC];exact aa4 _ _ _ _ _ aeg hβs2
  have Ju:=s6 (Γ:=EE p D h2)
    (nJ (p:=p) (λv:Fin (aF D (bZ h2))=>bT D ⟨bZ h2,v⟩))
    (gT D h2 (dW D) (cP d0 r0)) (λq hq=> (FZ q hq).1)
    (λ_ _=> ⟨0,Y8 hp.pos _⟩)
  rw[Bc]at Ju
  have hΛfin:ΛK.Finite:=by
   refine (Ow (λy:(Fin (aF D (aP h2))→Fin (aF D (aP h2))→
       (v:Fin (aF D (aW h2)))→Fin (p^bT D ⟨aW h2,v⟩))×
       (Fin (aF D (aW h2))→Fin (aF D (aP h2))→
         (v:Fin (aF D (bZ h2)))→Fin (p^bT D ⟨bZ h2,v⟩))=>
       ((λj k v=> (y.1 j k v).val,λj k v=> (y.2 j k v).val):kJ D h2))).subset ?_
   rintro x ⟨⟨-,Mj,hx2⟩, -⟩;exact ⟨(λj k v=> ⟨x.1 j k v,Mj j k v⟩,λj k v=> ⟨x.2 j k v,hx2 j k v⟩),rfl⟩
  have eW:WT (λC=> (jV D h2 C,r5 hp.pos D h2 C))
      (e7 hp T D h2 B K):=by
    intro C hC C' hC' he
    exact Jx hp.pos h2 (wC C hC.1) (wC C' hC'.1) (congrArg Vd he)
      (congrArg P5 he)
  have oY:∀ C∈e7 hp T D h2 B K,
      (λC=> (jV D h2 C,r5 hp.pos D h2 C)) C∈
      (nI D h2 (cP d0 r0) '' ΛK)×ˢ
        lY p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0)):=by
    intro C hC
    obtain ⟨x,hx,D5⟩:=(wC C hC.1).adw
    have hkc:BL p D.2.1.val K (gX p x.1):=by have h:=hC.2;rw[D5,MQ]at h;exact h
    show (jV D h2 C,r5 hp.pos D h2 C)∈_
    exact RO ⟨x,⟨hx,hkc⟩,D5.symm⟩ (wC C hC.1).Lc
  have hCB : (e7 hp T D h2 B K).ncard≤ΛK.ncard*
      (lY p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0))).ncard:=
    calc (e7 hp T D h2 B K).ncard
        ≤ ((nI D h2 (cP d0 r0) '' ΛK)×ˢ
            lY p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0))).ncard:=
          YL _ oY eW
            ((hΛfin.image (nI D h2 (cP d0 r0))).prod (Zb _))
      _= (nI D h2 (cP d0 r0) '' ΛK).ncard*
            (lY p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0))).ncard:=Rq
      _ ≤ ΛK.ncard*(lY p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0))).ncard:=
          Zi _ (SI hΛfin)
  calc (e7 hp T D h2 B K).ncard*
        p^(D.2.1.val*finrank (ZMod p) K*aF D (aW h2))
      ≤ (ΛK.ncard*(lY p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0))).ncard)*
          p^(D.2.1.val*finrank (ZMod p) K*aF D (aW h2)):=
        Zi _ hCB
    _=(ΛK.ncard*p^(D.2.1.val*finrank (ZMod p) K*aF D (aW h2)))*
          (lY p hp.pos D h2 (gT D h2 (dW D) (cP d0 r0))).ncard:=by ring
    _≤_:=Zw hΛK Ju
end M3tSaving
section M3tBasis
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
  {g:aR c r→G}
lemma aZ.aaK [hp:Fact p.Prime] [Finite G] (S:aZ p a g)
    (h1:1<c) (gY:p^r ⟨1,h1⟩*ZB (pN p G)=ZB (lcs G 1)):
    ∃ bW : Basis (Fin (r ⟨1,h1⟩)) (ZMod p) (Additive (WQ p G)),
      (∀ v,bW v=ZC (jA p G ⟨g ⟨⟨1,h1⟩,v⟩,S.mem ⟨⟨1,h1⟩,v⟩⟩))∧
      ∀ (x :G) (hx:x∈lcs G 1) (v:Fin (r ⟨1,h1⟩)),
        bW.repr (ZC (jA p G ⟨x,hx⟩)) v=
          ((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p):=by
 have:Finite (WQ p G):=Zl _ lV
 have:Finite (Additive (WQ p G)):=inferInstance
 have:Yy (ZMod p) (Additive (WQ p G)):=inferInstance
 let w:Fin (r ⟨1,h1⟩)→ Additive (WQ p G):=λv=>
   ZC (jA p G ⟨g ⟨⟨1,h1⟩,v⟩,S.mem ⟨⟨1,h1⟩,v⟩⟩)
 have key :∀ (x:G) (hx:x∈lcs G 1),ZC (jA p G ⟨x,hx⟩)=
     ∑ v,((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p)•w v:=by
  intro x hx
  have hb:=S.pO ⟨1,h1⟩ (jA p G) (λy hy=>qv (ez p hy))
    (λv=> (S.nf.coord x ⟨⟨1,h1⟩,v⟩).val)
    (mD g S.mem (λh=> (S.nf.coord x h).val) ⟨1,h1⟩) hx
    (S.oB ⟨1,h1⟩ hx)
  calc Additive.ofMul (jA p G ⟨x,hx⟩)=ZC (∏ v:Fin (r ⟨1,h1⟩),
        jA p G ⟨g ⟨⟨1,h1⟩,v⟩,S.mem ⟨⟨1,h1⟩,v⟩⟩^(S.nf.coord x ⟨⟨1,h1⟩,v⟩).val):=
        congrArg ZC hb
    _ = ∑ v,((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p)•w v:=by
        rw[ofMul_prod]
        exact Z5 rfl λv _=>
          (ofMul_pow _ _).trans (Ue (ZMod p) _ _).symm
 have rV:⊤≤ZT (ZMod p) (ZF w):=by
  intro y _;obtain ⟨⟨x,hxm⟩,hx⟩:=lV (p:=p) (G:=G) (ZK y)
  have e:y=ZC (jA p G ⟨x,hxm⟩):=by rw[hx];rfl
  rw[e,key x hxm];exact sum_mem λv _=>Ve _ _ (Z6 ⟨v,rfl⟩)
 have c_:Zy (Fin (r ⟨1,h1⟩))=WV (ZMod p) (Additive (WQ p G)):=by rw[Z3];have h:=zo (p:=p) (G:=G);rw[← gY,mul_comm (p^r ⟨1,h1⟩)]at h;have mC:0<ZB (pN p G):=XM;exact Zj hp.out.two_le (Xp mC h)
 have hbw:∀ v,basisOfTopLeSpanOfCardEqFinrank w rV c_ v=w v:=λv=>by rw[Ru]
 refine ⟨basisOfTopLeSpanOfCardEqFinrank w rV c_,hbw,λx hx v=>?_⟩
 have hs:(∑ v,((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p)•w v)=
     ∑ v,((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p)•
       basisOfTopLeSpanOfCardEqFinrank w rV c_ v:=
   Z5 rfl λv _=>by rw[hbw v]
 rw[key x hx,hs,Basis.repr_sum_self]
end M3tBasis
section M3tReindex
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G}
  {r :ℕ→ℕ}
lemma aE.QK [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ}
    (hn:d.n=aD r c) (h2:2<c) (r':Fin c→ℕ) (hr :∀ i:Fin c,r i.val=r' i)
    (a':aR c r'→ℕ) (ha:∀ k:aR c r',a' k=l7 d (aD r k.1.val+k.2.val)):
    ∃ (g':aR c r'→G) (S:aZ p a' g'),
      (∀ (i:Fin c) (j v:Fin (r' i)),(S.dG ⟨i,j⟩ ⟨i,v⟩).val=
        vh d (aD r i.val+j.val) (aD r i.val+v.val))∧
      (∀ (j k:Fin (r' (aP h2))) (v:Fin (r' (aW h2))),j<k→
        S.jf h2 j k v=jt d (aD r 0+j.val) (aD r 0+k.val) (aD r 1+v.val))∧
      (∀ k:aR c r',g' k=dL d X (aD r k.1.val+k.2.val)):=by
 have hr':nF r c=r':= funext hr
 subst hr'
 have v8:a'=λk=>d.a (hS.aV hn k):=
   funext λk=> (ha k).trans (hS.tL hn k)
 subst v8
 refine ⟨λk=>X (hS.aV hn k),hS.toaZ hp hn,λi j v=>?_,
   λj k v vW=>?_,λk=>?_⟩
 · exact (hS.vP hp hn ⟨i,j⟩ ⟨i,v⟩).symm
 · exact (hS.xg hp hn h2 j k vW v).symm
 · show X (hS.aV hn k)=_
   rw[← hS.pI hn k,Mo]
end M3tReindex
section M3tTuple
variable {G:Type} [Group G] [Finite G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G}
  {r :ℕ→ℕ}
lemma aE.DA [Fact p.Prime] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (b8:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m) {D:a8 m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.lA hp m b8 bU hsum=⟨D,(B,C)⟩) (h2:2<D.1.val) (hG:IsPGroup p G):
    ∃ (bV:Basis (Fin (aF D (aP h2))) (ZMod p) (Additive (VQ p G)))
      (bW:Basis (Fin (aF D (aW h2))) (ZMod p) (Additive (WQ p G)))
      (hw:∀ v:Fin (aF D (aW h2)),dL d X (aY D 0+v.val)∈lcs G 1),
      (∀ j:Fin (aF D (aP h2)),bV j=ZC (cI p G (dL d X j.val)))∧
      (∀ v,bW v=ZC (jA p G ⟨dL d X (aY D 0+v.val),hw v⟩))∧
      gX p (jV D h2 C).1=Alt2.g4 (b9 (p:=p) (G:=G)) bV bW:=by
 obtain ⟨cf1, -,cf3,cf4,cf5,cf6, -, -⟩:=hS.k7 hp b8 bU hsum e
 have hn:d.n=aD r D.1.val:=by rw[← cf1]; exact hS.iw.symm
 have zC:∀ w≤D.1.val,aD r w=aD (aY D) w:=
   lG (λw hw=>cf3 w (by rw[cf1]; exact hw))
 have f1:=zC 1 (by omega)
 have e0:aD r 0=0:=rfl
 have e0':aD (aY D) 0=0:=rfl
 have f1r :aD r 1=aY D 0:=by rw[dO,e0,XN];exact cf3 0 (by rw[cf1]; omega)
 obtain ⟨g',S, -,JR,hg'⟩:=hS.QK hp hn h2 (aF D)
   (fun i=>cf3 i.val (by rw[cf1]; exact i.isLt)) (bT D) (λk=>by
     show qZ D (aD (aY D) k.1.val+k.2.val)=_
     rw[cf4,zC _ k.1.isLt.le])
 have hg0:∀ j:Fin (aF D (aP h2)),g' ⟨aP h2,j⟩=dL d X j.val:=by intro j;rw[hg' ⟨aP h2,j⟩];show dL d X (aD r 0+j.val)=_;rw[e0,XN]
 have hg1:∀ v:Fin (aF D (aW h2)),g' ⟨aW h2,v⟩=dL d X (aY D 0+v.val):=by intro v;rw[hg' ⟨aW h2,v⟩];show dL d X (aD r 1+v.val)=_;rw[f1r]
 have kG:p^aF D ⟨0,by omega⟩*ZB (cD p G)=ZB G:=by
   have h:=hS.lM 0;rw[cf3 0 (by rw[cf1]; omega),lcs_zero,Yv]at h
   exact h
 have gY:p^aF D ⟨1,by omega⟩*ZB (pN p G)=ZB (lcs G 1):=by
   have h:=hS.lM 1;rw[cf3 1 (by rw[cf1]; omega)]at h
   exact h
 obtain ⟨bW,afC,hbW⟩:=S.aaK (by omega) gY
 obtain ⟨bV,hbV⟩:=S.aaA (by omega) kG
 have ad1:∀ j k:Fin (aF D (aP h2)),j<k→∀ v:Fin (aF D (aW h2)),
     (jV D h2 C).1 j k v=S.jf h2 j k v:=by
  intro j k vW v
  rw[JR j k v vW]
  show k4 D C (aD (aY D) 0+j.val) (aD (aY D) 0+k.val)
    (aD (aY D) 1+v.val)=_
  rw[cf5,e0', ← f1,e0]
 have hM:=Alt2.sW hG bV bW
 have heq:gX p (jV D h2 C).1=Alt2.g4 (b9 (p:=p) (G:=G)) bV bW:=by
  refine Fj _ _ hM.1 λj k vW v=>?_
  show bW.repr (b9 (bV j) (bV k)) v=(((jV D h2 C).1 j k v:ℕ):ZMod p);rw[hbV j,hbV k,uW];refine (hbW _ (cw (g' ⟨aP h2,j⟩) (g' ⟨aP h2,k⟩)).2 v).trans ?_;rw[ad1 j k vW v];rfl
 have hw:∀ v:Fin (aF D (aW h2)),dL d X (aY D 0+v.val)∈lcs G 1:=by intro v;rw[← hg1 v];exact S.mem ⟨aW h2,v⟩
 refine ⟨bV,bW,hw,λj=>?_,λv=>?_,heq⟩
 · rw[hbV j]
   show ZC (cI p G (g' ⟨aP h2,j⟩))=_
   rw[hg0 j]
 · rw[afC v]
   exact congrArg (λy:lcs G 1=>ZC (jA p G y)) (Zm (hg1 v))
lemma aE.adC [Fact p.Prime] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (b8:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m) {D:a8 m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.lA hp m b8 bU hsum=⟨D,(B,C)⟩) (h2:2<D.1.val) (hG:IsPGroup p G)
    (kF:d.s=bD G):
    ∃ K :Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p),
      finrank (ZMod p) K= finrank (ZMod p) (Mult3.dQ (b9 (p:=p) (G:=G))
        (Mult3.bY (p:=p) (λj:Fin d.s=>u j.val)))∧
      (∀ w∈K,(∀ t:Fin (aF D (aP h2)),D.2.1.val≤t.val→w t=0)→w=0)∧
      BL p D.2.1.val K (gX p (jV D h2 C).1):=by
  have:Finite (VQ p G):=Zl _ cV
  have:Finite (Additive (VQ p G)):=inferInstance
  have:Yy (ZMod p) (Additive (VQ p G)):=inferInstance
  obtain ⟨bV,bW, -,hbV, -,heq⟩:=hS.DA hp b8 bU hsum e h2 hG
  obtain ⟨-,cf2, -⟩:=hS.k7 hp b8 bU hsum e
  set U:=Mult3.bY (p:=p) (λj:Fin d.s=>u j.val) with afO
  set KC:=Mult3.dQ (b9 (p:=p) (G:=G)) U with afK
  have hUb:∀ j:Fin (aF D (aP h2)),j.val<D.2.1.val→ bV j∈U:=by
   intro j hj;have hjs:j.val<d.s:=by rw[cf2]; exact hj
   have hjn:j.val<d.n:=lt_of_lt_of_le hjs hS.valid.zO;rw[hbV j,tP d X hjn,hS.core ⟨j.val,hjn⟩ hjs];exact Z6 ⟨⟨j.val,hjs⟩,rfl⟩
  have w8:ZF (λj:Fin d.s=>u j.val)=u '' ZJ d.s:=by
    ext z;constructor
    · rintro ⟨j,rfl⟩
      exact ⟨j.val,j.isLt,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  have dC:lcs G 1≤⁅ZA (ZF (λj:Fin d.s=>u j.val)),
      ZA (ZF (λj:Fin d.s=>u j.val))⁆⊔lcs G 2:=by
    rw[w8]
    exact hS.w5
  have tB:=(Mult3.jh (p:=p) hG
    (λj:Fin d.s=>u j.val) dC kF).1
  refine ⟨KC.map (bV.equivFun:Additive (VQ p G)≃ₗ[ZMod p] _).toLinearMap,
    VZ _ _,λw hw abf=>?_,λw hw j hj v=>?_⟩
  · obtain ⟨x,hx,rfl⟩:=Xi.mp hw
    have hxU:x∈U:=by
     have p8:x =∑ t,bV.equivFun x t•bV t:=(bV.sum_equivFun x).symm;rw[p8];refine Submodule.sum_mem _ λt _=>?_
     by_cases ht:D.2.1.val≤t.val
     · have h0:bV.equivFun x t=0:=abf t ht
       rw[h0,zero_smul]
       exact X9 _
     · exact Ve _ _ (hUb t (by omega))
    have kV:x∈KC⊓U:=WM.mpr ⟨hx,hxU⟩
    rw[tB,WL]at kV
    rw[kV,map_zero]
  · obtain ⟨x,hx,rfl⟩:=Xi.mp hw
    have key:∀ y:Additive (VQ p G),bW.repr (b9 (p:=p) (G:=G) (bV j) y) v=
        ∑ t,Alt2.g4 (b9 (p:=p) (G:=G)) bV bW v j t *bV.equivFun y t:=by
     intro y
     conv_lhs=>rw[← bV.sum_equivFun y]
     rw[map_sum,map_sum]
     simp only[map_smul,Finsupp.coe_finsetSum,ON,Finsupp.smul_apply,
       smul_eq_mul,Alt2.g4]
     exact Z5 rfl λt _=>mul_comm _ _
    rw[heq]
    show ∑ t,Alt2.g4 (b9 (p:=p) (G:=G)) bV bW v j t *bV.equivFun x t=0
    rw[← key x]
    have h0:b9 (p:=p) (G:=G) x (bV j)=0:=
      (Mult3.oQ.mp hx) _ (hUb j hj)
    rw [Mult3.zW _ Mult3.B3 (bV j) x,h0,neg_zero,map_zero,
      Finsupp.coe_zero,Pi.zero_apply]
end M3tTuple
section M3tStrat
variable {p:ℕ}
def GZ {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:a8 m) (h2:2<D.1.val)
    (k:ℕ):
    Set ((Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))×
      (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))):=
  {y | y.1∈oF hp T D ∧∃ K:Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p),
    finrank (ZMod p) K=k∧
    (∀ w∈K,(∀ t:Fin (aF D (aP h2)),D.2.1.val≤t.val→w t=0)→w=0)∧
    y.2∈e7 hp T D h2 y.1 K}
lemma mK {ι α:Type*} [DecidableEq ι] (I:Finset ι) (S:ι→ Set α):
    (⋃ i∈I,S i).ncard≤∑ i∈I,(S i).ncard:=by
 refine Xz I ?_ ?_
 · simp
 · intro a J ha ih
   rw[RK,Ty ha]
   exact (SG _ _).trans (Tk ih _)
lemma m3t_strat_ncard_le {m:ℕ} [Fact p.Prime] (hp:p.Prime) (T:Set FiniteGrp.{0})
    (D:a8 m) (h2:2<D.1.val) (h3:D.1.val=3) (k:ℕ):
    (GZ hp T D h2 k).ncard*p^(D.2.1.val*k*aF D (aW h2))≤
      p^kM (bT D)*(2^aF D (aP h2)*p^(k*(aF D (aP h2) - k)))*
      ((∑ β ∈ (ZR (min (∑ v,bT D ⟨aW h2,v⟩)
          (∑ v,bT D ⟨bZ h2,v⟩)+1)).filter
          (λβ=> (∑ v,bT D ⟨bZ h2,v⟩)≤D.2.1.val*β),
        p ^(D.2.1.val*(β *(aF D (aW h2)+(∑ v,bT D ⟨bZ h2,v⟩)+1 - β)))*
          p ^ (((aF D (aP h2)).choose 2 - aF D (aW h2))*
              (∑ v,bT D ⟨aW h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β))*
        p ^(((aF D (aP h2)).choose 2 - aF D (aW h2))*
          ∑ v,bT D ⟨bZ h2,v⟩)):=by
  classical
  have:NeZero p:=⟨hp.ne_zero⟩
  have:Finite (Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p)):=Cw
  set R := (∑ β∈(ZR (min (∑ v,bT D ⟨aW h2,v⟩)
          (∑ v,bT D ⟨bZ h2,v⟩)+1)).filter
          (λβ=> (∑ v,bT D ⟨bZ h2,v⟩)≤D.2.1.val*β),
        p ^(D.2.1.val*(β *(aF D (aW h2)+(∑ v,bT D ⟨bZ h2,v⟩)+1 - β)))*
          p ^ (((aF D (aP h2)).choose 2 - aF D (aW h2))*
              (∑ v,bT D ⟨aW h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β))*
        p ^(((aF D (aP h2)).choose 2 - aF D (aW h2))*
          ∑ v,bT D ⟨bZ h2,v⟩) with hR
  set Gr :Set (Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p)):=
    {K | finrank (ZMod p) K=k∧
      ∀ w∈K,(∀ t:Fin (aF D (aP h2)),D.2.1.val≤t.val→w t=0)→w=0} with hGr
  set IB:=(Zb (oF hp T D)).toFinset with hIB
  set IK:=(Zb Gr).toFinset with hIK
  have gG:GZ hp T D h2 k⊆ ⋃ B∈IB, ⋃ K∈IK,
      (({B}:Set _)×ˢ e7 hp T D h2 B K):=by
   rintro ⟨B,C⟩ ⟨hB,K,hKk,hK,hC⟩
   refine Vg.mpr ⟨B,(Zb _).mem_toFinset.mpr hB,?_⟩
   exact Vg.mpr ⟨K,(Zb _).mem_toFinset.mpr ⟨hKk,hK⟩,
     RO rfl hC⟩
  have hKb:∀ B,∀ K∈IK,(e7 hp T D h2 B K).ncard*
      p^(D.2.1.val*k*aF D (aW h2))≤R:=λB K hK=>by
    obtain ⟨hKk,hK'⟩:=(Zb _).mem_toFinset.mp hK
    have h:=wS hp T D h2 h3 B K hK'
    rwa[hKk]at h
  have afh:IK.card≤2^aF D (aP h2)*p^(k*(aF D (aP h2) - k)):=by
   have h:=Alt2.Cd (F:=ZMod p) (n:=aF D (aP h2)) k;rw[Xc]at h
   calc IK.card=Gr.ncard:=(YG Gr (Zb Gr)).symm
     _≤_:=YY (λK hK=>hK.1) (Zb _)
     _≤_:=h
  have aeu :IB.card≤p^kM (bT D):=by
   calc IB.card=(oF hp T D).ncard:=
         (YG _ (Zb (oF hp T D))).symm
     _ ≤ _ :=(uh hp T D).trans
           (Bb (p:=p) D.1.val (aF D) (bT D) (y7 D))
  calc (GZ hp T D h2 k).ncard*p^(D.2.1.val*k*aF D (aW h2))
      ≤ (∑ B∈IB,∑ K∈IK,(e7 hp T D h2 B K).ncard)*
          p^(D.2.1.val*k*aF D (aW h2)):=by
        refine Zi _ ((YY gG (Zb _)).trans ?_)
        refine (mK IB _).trans (Z7 λB _=>?_)
        refine (mK IK _).trans (Z7 λK _=>?_)
        exact VG (by rw[Rq,OP,Nat.one_mul])
    _ = ∑ B∈IB,∑ K∈IK,(e7 hp T D h2 B K).ncard*
          p^(D.2.1.val*k*aF D (aW h2)):=by
        rw[U5]
        exact Z5 rfl λB _=>U5 _ _ _
    _ ≤ ∑ _B∈IB,∑ _K∈IK,R:=
        Z7 λB _=>Z7 λK hK=>hKb B K hK
    _=IB.card*(IK.card*R):=by rw[Yt,Yt,smul_eq_mul,smul_eq_mul]
    _ ≤ p ^kM (bT D)*((2^aF D (aP h2)*p^(k*(aF D (aP h2) - k)))*
          R):=Zw aeu (Zi _ afh)
    _=_:=by ring
lemma aE.K6 {m:ℕ} [Fact p.Prime] (hp:p.Prime) (T:Set FiniteGrp.{0})
    {G:FiniteGrp.{0}} (hGT:G∈T) (hG:IsPGroup p G) {u:ℕ→G} {d:aO}
    {X:Fin d.n→G} {r :ℕ→ℕ} (hS:aE p u d X r)
    (b8:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m) {D:a8 m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.lA hp m b8 bU hsum=⟨D,(B,C)⟩) (h2:2<D.1.val)
    (kF:bD G=D.2.1.val):
    (B, C)∈GZ hp T D h2 (finrank (ZMod p) (Mult3.dQ (b9 (p:=p) (G:=G))
        (Mult3.bY (p:=p) (λj:Fin d.s=>u j.val)))):=by
  obtain ⟨-,cf2, -⟩:=hS.k7 hp b8 bU hsum e
  have rL:dS hp m G (⟨D,(B,C)⟩:b7 p m):=⟨u,d,X,r,hS,b8,bU,hsum,e⟩
  obtain ⟨K,hKk,hK,hkc⟩:=hS.adC hp b8 bU hsum e h2 hG (cf2.trans kF.symm)
  exact ⟨⟨G,hGT,C,rL⟩,K,hKk,hK,⟨G,hGT,rL⟩,hkc⟩
end M3tStrat
section M3tMult
variable {p:ℕ}
lemma AY [Fact p.Prime] (hp:p.Prime) {G:Type} [Group G] [Finite G]
    (hG:IsPGroup p G) {u₁:ℕ→G} {d₁:aO} {X₁:Fin d₁.n→G} {r₁:ℕ→ℕ}
    {u₂:ℕ→G} {d₂:aO} {X₂:Fin d₂.n→G} {r₂:ℕ→ℕ}
    (jP:aE p u₁ d₁ X₁ r₁) (l6:aE p u₂ d₂ X₂ r₂) {m:ℕ}
    (oL:d₁.n≤ m) (o9:2≤d₁.s) (m6:∑ t,d₁.a t=m)
    (oz:d₂.n≤ m) (pQ:2≤d₂.s) (mJ:∑ t,d₂.a t=m) {D:a8 m}
    {B₁ B₂:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e₁:jP.lA hp m oL o9 m6=⟨D,(B₁,C)⟩)
    (e₂:l6.lA hp m oz pQ mJ=⟨D,(B₂,C)⟩) (h2:2<D.1.val)
    (hW:∀ v<aY D 1,dL d₁ X₁ (aY D 0+v)=dL d₂ X₂ (aY D 0+v))
    {j t:ℕ} (hj:j<aY D 0) (ht:t<aY D 0):
    b9 (p:=p) (G:=G) (ZC (cI p G (dL d₁ X₁ j)))
        (ZC (cI p G (dL d₁ X₁ t)))=
      b9 (p:=p) (G:=G) (ZC (cI p G (dL d₂ X₂ j)))
        (ZC (cI p G (dL d₂ X₂ t))):=by
 obtain ⟨bV₁,bW₁,hw₁,ady,aeJ,afv⟩:=jP.DA hp oL o9 m6 e₁ h2 hG
 obtain ⟨bV₂,bW₂,hw₂,adT,afk,aeZ⟩:=l6.DA hp oz pQ mJ e₂ h2 hG
 have hbW:∀ v,bW₁ v=bW₂ v:=by
  intro v;rw[aeJ v,afk v]
  exact congrArg (λy:lcs G 1=>ZC (jA p G y))
    (Zm (hW v.val v.isLt))
 let jj:Fin (aF D (aP h2)):=⟨j,hj⟩
 let tt:Fin (aF D (aP h2)):=⟨t,ht⟩
 have h1:b9 (p:=p) (G:=G) (bV₁ jj) (bV₁ tt)=
     ∑ v,gX p (jV D h2 C).1 v jj tt•bW₁ v:=by
  rw[afv]
  exact (bW₁.sum_repr _).symm
 have jO:b9 (p:=p) (G:=G) (bV₂ jj) (bV₂ tt)=
     ∑ v,gX p (jV D h2 C).1 v jj tt•bW₂ v:=by
  rw[aeZ]
  exact (bW₂.sum_repr _).symm
 have e1:bV₁ jj=ZC (cI p G (dL d₁ X₁ j)):=ady jj
 have e2:bV₁ tt=ZC (cI p G (dL d₁ X₁ t)):=ady tt
 have e3:bV₂ jj=ZC (cI p G (dL d₂ X₂ j)):=adT jj
 have e4:bV₂ tt=ZC (cI p G (dL d₂ X₂ t)):=adT tt
 rw[e1,e2]at h1
 rw[e3,e4]at jO
 rw[h1,jO]
 exact Z5 rfl λv _=>by rw[hbW v]
end M3tMult
section M3tDiv
variable {p:ℕ}
end M3tDiv
section M3tFamily
variable {G:Type u} [Group G]
lemma Ld (p s:ℕ) (u:ℕ→G) {L0 L0':lR G} (hs:0<s)
    (h:∀ a<s,L0.x a=L0'.x a) (w:ℕ):
    a7 p s u L0 (w+1)=a7 p s u L0' (w+1):=by
 induction w with
 | zero=>
   show a7 p s u L0 1=a7 p s u L0' 1
   rw[xG,xG]
   have hc:dV s u 0 L0=dV s u 0 L0':=by funext j;unfold dV;have e1:f6 s 0 j=j % s:=u6;rw[e1,h (j % s) (VT _ hs)];by_cases hc:j % s<fO s 0 j<;>simp[hc]
   rw[hc,ED,ED]
 | succ w ih=>
   rw[qN p s u L0 (w+1),qN p s u L0' (w+1),ih]
lemma Ea [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m)
    {s:ℕ} (hs:2≤ s) (u:ℕ→G) (gN:cW (pN p G) u s)
    (hW:d5 (pN p G) u s=lcs G 1) (L0:lR G) (kV:∀ a<s,L0.x a=u a)
    (kG:s≤L0.r) (wJ:ZA (L0.x '' ZJ L0.r)=⊤)
    (aaP:∀ i<L0.r,L0.x i∉ZA (L0.x '' ZJ i)⊔cD p G):
    ∃ (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ),d.s=s∧d.n≤ m∧∑ t,d.a t=m∧
      r 0=L0.r∧r 1=(a7 p s u L0 1).r∧aE p u d X r∧
      (∀ i<L0.r,dL d X i=L0.x i)∧
      (∀ v< (a7 p s u L0 1).r,dL d X (L0.r+v)=(a7 p s u L0 1).x v):=by
 have:Fact p.Prime:=⟨hp⟩
 have nZ:IsPGroup p G:=Z9 hG
 have:XP G:=nZ.isNilpotent
 have lN:0<s:=by omega
 have dC:=DQ hp hG hW
 have hU:=NV p s u L0 hp hG lN kV (by rw[wJ,Oo]) dC kG
 obtain ⟨N,hN⟩:∃ N,lcs G N=⊥:=Yl.mp inferInstance
 have hL:lcs G (N+1+1)=⊥:=
   le_bot_iff.mp (hN▸bC (D:=G) (show N≤N+1+1 by omega))
 have BX:∀ w i,i< (a7 p s u L0 w).r→(a7 p s u L0 w).x i∉
     ZA ((a7 p s u L0 w).x '' ZJ i)⊔dH p G w:=by
  intro w i hi
  rcases w with _ | w
  · exact aaP i hi
  · exact JE p s u L0 w hi
 have Heq:∀ w,ZA ((a7 p s u L0 w).x '' ZJ (a7 p s u L0 w).r)⊔
     dH p G w=lcs G w:=by
  intro w
  rcases w with _ | w
  · show ZA (L0.x '' ZJ L0.r)⊔cD p G=lcs G 0
    rw[wJ,Oo,lcs_zero]
  · apply le_antisymm
    · refine sup_le ?_ (pU p w)
      rw[ZE]
      rintro _ ⟨i, -,rfl⟩
      exact oO p s u L0 (w+1) i
    · exact (hU w).trans (Sa (dK p (w+1)) _)
 have EW:∀ w,p^(a7 p s u L0 w).r*ZB (dH p G w)=ZB (lcs G w):=by
  intro w;have cQ:∀ i,(a7 p s u L0 w).x i∈lcs G w:=λi=>oO p s u L0 w i
  have hN':∀ j,(ZA ((a7 p s u L0 w).x '' ZJ j)⊔
      dH p G w).Normal:=
    λj=>jX p w _ (by rintro _ ⟨i, -,rfl⟩; exact cQ i)
  have h1:=tQ hp hG (dH p G w) (v:=(a7 p s u L0 w).x) (a7 p s u L0 w).r
    (λk hk=>BX w k hk)
  have h2:=lP hp.pos (dH p G w) (a7 p s u L0 w).x hN'
    (λj=>rP p w _ (cQ j)) (a7 p s u L0 w).r
  rw[Heq w]at h1 h2;exact le_antisymm h1 h2
 have jC:∀ w i,i< (a7 p s u L0 (w+1)).r→
     (a7 p s u L0 (w+1)).l4 i< (a7 p s u L0 w).r :=
   λw i hi=> (mL p s u L0 lN kG w hi).1
 have jB:∀ w i,i< (a7 p s u L0 (w+1)).r→(a7 p s u L0 (w+1)).gJ i<s:=
   λw i hi=> (mL p s u L0 lN kG w hi).2.1
 have H1:∀ i,i< (a7 p s u L0 1).r→(a7 p s u L0 1).l4 i< (a7 p s u L0 1).gJ i:=
   λi hi=> (mL p s u L0 lN kG 0 hi).2.2.1 rfl
 have Hx:∀ w i,i< (a7 p s u L0 (w+1)).r→(a7 p s u L0 (w+1)).x i=
     ⁅(a7 p s u L0 w).x ((a7 p s u L0 (w+1)).l4 i),
       (a7 p s u L0 0).x ((a7 p s u L0 (w+1)).gJ i)⁆:=by
  intro w i hi
  obtain ⟨-,hc, -,he⟩:=mL p s u L0 lN kG w hi
  have e0:(a7 p s u L0 0).x ((a7 p s u L0 (w+1)).gJ i)=
      u ((a7 p s u L0 (w+1)).gJ i):=kV _ hc
  rw[e0]
  exact he
 have Qr :∀ k≤ s,∀ a b,a<b→ b<k→⁅u a,u b⁆∈
     ZA ((a7 p s u L0 1).x ''
       {i | i< (a7 p s u L0 1).r∧(a7 p s u L0 1).gJ i<k})⊔pN p G:=
   λk hk a b hab hb=>m8 p s u L0 lN kV hk hab hb
 have Cc:∀ i i',i≤ i'→i'< (a7 p s u L0 1).r→
     (a7 p s u L0 1).gJ i≤(a7 p s u L0 1).gJ i':=
   λi i' h gI=>vX p s u L0 h gI
 have G7:∀ i i',i< (a7 p s u L0 1).r→i'< (a7 p s u L0 1).r→
     (a7 p s u L0 1).l4 i=(a7 p s u L0 1).l4 i'→
     (a7 p s u L0 1).gJ i=(a7 p s u L0 1).gJ i'→i=i':=
   λi i' hi gI hp' hc=>Ej p s u L0 hi gI hp' hc
 have Hw3:∀ i,i< (a7 p s u L0 2).r→
     (a7 p s u L0 2).gJ i≤(a7 p s u L0 1).gJ ((a7 p s u L0 2).l4 i):=
   λi hi=>U_ p s u L0 hi
 obtain ⟨d,X,pH,nY,mC⟩:=JI (L:=N+1)
   (r :=λw=> (a7 p s u L0 w).r) (xs:=λw i=> (a7 p s u L0 w).x i)
   (pa:=λw i=> (a7 p s u L0 w).l4 i) (co:=λw i=> (a7 p s u L0 w).gJ i)
   hp hG u kG jC jB H1 Hx kV wJ (λw _=>hU w) hL (by omega) BX
   (λw _=>EW w) Qr Cc G7 gN Hw3
 have hsum:∑ t,d.a t=m:=by have h1:=nY.fq.card;rw[hG]at h1;exact (Zj hp.two_le h1).symm
 refine ⟨d,X,bR (N+1) (λw=> (a7 p s u L0 w).r),pH,?_,hsum,?_,?_,nY,?_,?_⟩
 · rw[← hsum]
   exact nY.GC
 · exact lL (Z4 _)
 · exact lL (by omega)
 · intro i hi
   have h:=mC 0 i (Z4 _) hi
   have e:∀ q:ℕ→ℕ,aD q 0+i=i:=λq=>XN i
   rw[e]at h
   exact h
 · intro v hv
   have h:=mC 1 v (by omega) hv
   rw[qE]at h
   exact h
def j7 (s z:ℕ) (u y:ℕ→G):lR G where
  r :=s+z
  x:=λi=>if i<s then u i else y (i - s)
  l4:=id
  gJ:=id
lemma mO {s z:ℕ} {u y:ℕ→G} {i:ℕ} (h:i<s):(j7 s z u y).x i=u i:=
  if_pos h
lemma tM {s z:ℕ} {u y:ℕ→G} (l:ℕ):(j7 s z u y).x (s+l)=y l:=by
 show (if s+l<s then u (s+l) else y (s+l - s))=y l
 rw[if_neg (by omega),Yk]
lemma QJ [Finite G] {p:ℕ} [Fact p.Prime] (nZ:IsPGroup p G) {s:ℕ} (u:ℕ→G)
    (i8:∀ k<s,u k∉ZA (u '' ZJ k)⊔cD p G)
    (Z:Submodule (ZMod p) (Additive (VQ p G)))
    (hZ:Z⊓Mult3.bY (p:=p) (λj:Fin s=>u j.val)=⊥)
    (Cn:Z⊔Mult3.bY (p:=p) (λj:Fin s=>u j.val)=⊤)
    (z:ℕ) (hz:finrank (ZMod p) Z=z) (x:Fin z→Z) (hx:LinearIndependent (ZMod p) x)
    (y:ℕ→G)
    (hy:∀ l (hl:l<z),ZC (cI p G (y l))=((x ⟨l,hl⟩:Z):Additive (VQ p G))):
    Subgroup.closure ((j7 s z u y).x '' ZJ (j7 s z u y).r)=⊤∧
      ∀ i< (j7 s z u y).r,(j7 s z u y).x i∉
        ZA ((j7 s z u y).x '' ZJ i)⊔cD p G:=by
  have:Finite (VQ p G):=Zl _ cV
  have:Finite (Additive (VQ p G)):=inferInstance
  have:Yy (ZMod p) (Additive (VQ p G)):=inferInstance
  have aeo:∀ g∈cD p G,ZC (cI p G g)=0:=by
   intro g hg;have h:g∈(cI p G).ker :=by rw[EO]; exact hg
   rw[Zn.mp h];rfl
  constructor
  · apply e8
    rw[eD nZ,Yo]
    intro g _
    have acB:Mult3.bY (p:=p) (λj:Fin s=>u j.val)≤Mult3.Bq (p:=p)
        (ZA ((j7 s z u y).x '' ZJ (j7 s z u y).r)):=by
      unfold Mult3.bY
      rw[YQ]
      rintro _ ⟨j,rfl⟩
      refine Mult3.rE.mpr ⟨u j.val,ZD ⟨j.val,?_,mO j.isLt⟩,
        rfl⟩
      show j.val<s+z
      have:=j.isLt
      omega
    have rV:ZT (ZMod p) (ZF x)=⊤:=
      hx.span_eq_top_of_card_eq_finrank' (by rw[Z3,hz])
    have afi:Z≤Mult3.Bq (p:=p)
        (ZA ((j7 s z u y).x '' ZJ (j7 s z u y).r)):=by
     intro v hv
     have h1:ZT (ZMod p) (ZF x)≤(Mult3.Bq (p:=p)
         (ZA ((j7 s z u y).x '' ZJ (j7 s z u y).r))).comap
           Z.subtype:=by
      rw[YQ]
      rintro _ ⟨l,rfl⟩
      refine Submodule.mem_comap.mpr (Mult3.rE.mpr ⟨y l.val,
        ZD ⟨s+l.val,?_,tM l.val⟩,hy l.val l.isLt⟩)
      show s+l.val<s+z
      have:=l.isLt
      omega
     have h2:(⟨v,hv⟩:Z)∈ZT (ZMod p) (ZF x):=by rw[rV];exact XD
     exact h1 h2
    have hv:ZC (cI p G g)∈Mult3.Bq (p:=p)
        (ZA ((j7 s z u y).x '' ZJ (j7 s z u y).r)):=by
     have h0:ZC (cI p G g)∈
         Z⊔Mult3.bY (p:=p) (λj:Fin s=>u j.val):=by
       rw[Cn]
       exact XD
     exact (sup_le afi acB) h0
    obtain ⟨b,hb,hbg⟩:=Mult3.rE.mp hv
    have hpe:cI p G g= cI p G b:=(congrArg ZK hbg).symm
    rw[wL]at hpe
    rw[← RD g b]
    exact Yz _ (ZO hpe) (ZL hb)
  · intro i hi cQ
    have gI:i<s+z:=hi
    by_cases LX:i<s
    · have rG:(j7 s z u y).x '' ZJ i=u '' ZJ i:=
        Set.image_congr (λj hj=>mO (U6 (Y5.mp hj) LX))
      rw[mO LX,rG]at cQ
      exact i8 i LX cQ
    · obtain ⟨l,rfl⟩:∃ l,i=s+l:=⟨i - s,by omega⟩
      have hl:l<z:=by omega
      rw[tM]at cQ
      obtain ⟨Wv,hWv⟩:∃ Wv:Submodule (ZMod p) (Additive (VQ p G)),
          Wv = Mult3.bY (p:=p) (λj:Fin s=>u j.val)⊔
            ZT (ZMod p) ((λl':Fin z=> ((x l':Z):Additive (VQ p G))) ''
              {l' | l'.val<l}):=⟨_,rfl⟩
      have cT :ZA ((j7 s z u y).x '' ZJ (s+l))⊔cD p G≤
          Alt2.aci (p:=p) Wv:=by
       refine sup_le ?_ ?_
       · rw [ZE]
         rintro _ ⟨j,hj,rfl⟩
         have m_:j<s+l:=hj
         show ZC (cI p G ((j7 s z u y).x j))∈Wv
         rw[hWv]
         by_cases hjs:j<s
         · rw[mO hjs]
           exact RM (Z6 ⟨⟨j,hjs⟩,rfl⟩)
         · obtain ⟨l',rfl⟩:∃ l',j=s+l':=⟨j - s,by omega⟩
           have hl':l'<z:=by omega
           rw[tM,hy l' hl']
           exact Submodule.mem_sup_right (Z6
             ⟨⟨l',hl'⟩,show l'<l by omega,rfl⟩)
       · intro g hg
         show ZC (cI p G g)∈Wv
         rw[aeo g hg]
         exact Wv.zero_mem
      have h1:((x ⟨l,hl⟩:Z):Additive (VQ p G))∈Wv:=by rw[← hy l hl];exact cT cQ
      rw[hWv]at h1
      obtain ⟨a,ha,b,hb,hab⟩:=TQ.mp h1
      have hbZ:b∈Z:=by refine (YQ.mpr ?_) hb;rintro _ ⟨l', -,rfl⟩;exact (x l').2
      have haZ:a∈Z:=by rw[eq_sub_of_add_eq hab];exact Z.sub_mem (x ⟨l,hl⟩).2 hbZ
      have Qe:a=0:=by
       have h0:a∈Z⊓Mult3.bY (p:=p) (λj:Fin s=>u j.val):=
         WM.mpr ⟨haZ,ha⟩
       rw[hZ,WL]at h0;exact h0
      rw[Qe,zero_add]at hab
      have hli:LinearIndependent (ZMod p)
          (λl':Fin z=> ((x l':Z):Additive (VQ p G))):=
        hx.map' Z.subtype (Submodule.ker_subtype Z)
      apply hli.notMem_span_image (s:={l':Fin z | l'.val<l}) (x:=⟨l,hl⟩) (by simp)
      have h2:((x ⟨l,hl⟩:Z):Additive (VQ p G))∈ZT (ZMod p)
          ((λl':Fin z=> ((x l':Z):Additive (VQ p G))) '' {l' | l'.val<l}):=
        hab▸hb
      exact h2
lemma Kh [Finite G] {p m:ℕ} [Fact p.Prime] (hp:p.Prime)
    (hG:ZB G=p^m) {s:ℕ} (hs:2≤ s) (u:ℕ→G)
    (gN:cW (pN p G) u s) (hW:d5 (pN p G) u s=lcs G 1)
    (i8:∀ k<s,u k∉ZA (u '' ZJ k)⊔cD p G)
    (Z:Submodule (ZMod p) (Additive (VQ p G)))
    (hZ:Z⊓Mult3.bY (p:=p) (λj:Fin s=>u j.val)=⊥)
    (Cn:Z⊔Mult3.bY (p:=p) (λj:Fin s=>u j.val)=⊤)
    (x:Fin (finrank (ZMod p) Z)→Z) (hx:LinearIndependent (ZMod p) x):
    ∃ (d :aO) (X:Fin d.n→G) (r :ℕ→ℕ),d.s=s∧d.n≤ m∧∑ t,d.a t=m∧
      r 0=s+finrank (ZMod p) Z∧r 1=(a7 p s u (gz p s u) 1).r∧aE p u d X r∧
      (∀ j<s,dL d X j=u j)∧
      (∀ l:Fin (finrank (ZMod p) Z),
        ZC (cI p G (dL d X (s+l.val)))=((x l:Z):Additive (VQ p G)))∧
      (∀ v< (a7 p s u (gz p s u) 1).r,
        dL d X (s+finrank (ZMod p) Z+v)=(a7 p s u (gz p s u) 1).x v):=by
  have nZ:IsPGroup p G:=Z9 hG
  obtain ⟨y,hy⟩:∃ y:ℕ→G,∀ l (hl:l<finrank (ZMod p) Z),
      ZC (cI p G (y l))=((x ⟨l,hl⟩:Z):Additive (VQ p G)):=
    ⟨fun l=>if h:l<finrank (ZMod p) Z then
        o3 (ZK ((x ⟨l,h⟩:Z):Additive (VQ p G))) else 1,λl hl=>by
      dsimp only
      rw[dif_pos hl,y4,ofMul_toMul]⟩
  obtain ⟨wJ,aaP⟩:=QJ nZ u i8 Z hZ Cn (finrank (ZMod p) Z) rfl x hx y hy
  obtain ⟨d,X,r,pH,b8,hsum,kG,gY,hS,acJ,ael⟩:=
    Ea hp hG hs u gN hW (j7 s (finrank (ZMod p) Z) u y)
      (λa ha=>mO ha) (by show s≤ s+_; omega) wJ aaP
  have aaR:a7 p s u (j7 s (finrank (ZMod p) Z) u y) 1=a7 p s u (gz p s u) 1:=
    Ld p s u (by omega) (λa ha=>by rw[mO ha,oc p s u ha]) 0
  refine ⟨d,X,r,pH,b8,hsum,kG,gY.trans (by rw[aaR]),hS,λj hj=>?_,
    λl=>?_,λv hv=>?_⟩
  · rw[acJ j (by show j<s+_; omega),mO hj]
  · rw[acJ (s+l.val) (by show s+l.val<s+_; have:=l.isLt; omega),tM]
    exact hy l.val l.isLt
  · have h:=ael v (by rw[aaR]; exact hv)
    rw[aaR]at h
    exact h
lemma m3t_exists_family_data [Finite G] {p m:ℕ} [Fact p.Prime] (hp:p.Prime)
    (hG:ZB G=p^m) (wZ:lcs G 1≠⊥):
    2 ≤ bD G∧∃ u:ℕ→G,cW (pN p G) u (bD G)∧
      d5 (pN p G) u (bD G)=lcs G 1∧
      (∀ k<bD G,u k∉ZA (u '' ZJ k)⊔cD p G)∧
      ∃ Z :Submodule (ZMod p) (Additive (VQ p G)),
        Z⊓Mult3.bY (p:=p) (λj:Fin (bD G)=>u j.val)=⊥∧
        Z⊔Mult3.bY (p:=p) (λj:Fin (bD G)=>u j.val)=⊤∧
        finrank (ZMod p) Z+bD G=ZP G∧
        finrank (ZMod p) (Mult3.dQ (b9 (p:=p) (G:=G))
          (Mult3.bY (p:=p) (λj:Fin (bD G)=>u j.val)))+bD G≤
          ZP G:=by
  have nZ:IsPGroup p G:=Z9 hG
  have:Finite (VQ p G):=Zl _ cV
  have:Finite (Additive (VQ p G)):=inferInstance
  have:Yy (ZMod p) (Additive (VQ p G)):=inferInstance
  obtain ⟨bU,u,gN,hW,i8,dC⟩:=Gz hp hG wZ
  obtain ⟨Z,hZ⟩:=Wn
    (Mult3.bY (p:=p) (λj:Fin (bD G)=>u j.val))
  have w8:ZF (λj:Fin (bD G)=>u j.val)=u '' ZJ (bD G):=by
    ext w;constructor
    · rintro ⟨j,rfl⟩
      exact ⟨j.val,j.isLt,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  have abF:lcs G 1≤⁅ZA (ZF (λj:Fin (bD G)=>u j.val)),
      ZA (ZF (λj:Fin (bD G)=>u j.val))⁆⊔lcs G 2:=by
    rw[w8]
    exact dC
  obtain ⟨-,CH⟩:=Mult3.jh (p:=p) nZ
    (λj:Fin (bD G)=>u j.val) abF rfl
  have h:=Yr Z
    (Mult3.bY (p:=p) (λj:Fin (bD G)=>u j.val))
  rw[hZ.symm.inf_eq_bot,hZ.symm.sup_eq_top,finrank_bot,TU,CH]at h
  have hfr :finrank (ZMod p) (Additive (VQ p G))=ZP G:=
    Zj hp.two_le
      ((jo (p:=p) (cD p G)).symm.trans (Bd nZ))
  have Nr :=Mult3.n7 (p:=p) nZ
    (λj:Fin (bD G)=>u j.val) abF rfl
  refine ⟨bU,u,gN,hW,i8,Z,hZ.symm.inf_eq_bot,hZ.symm.sup_eq_top,?_,Nr⟩
  omega
end M3tFamily
section M3tFull
variable {p:ℕ}
lemma Dk [Fact p.Prime] (hp:p.Prime) {G:Type} [Group G] [Finite G]
    (hG:IsPGroup p G) {m s:ℕ} (u:Fin s→G) (Z:Submodule (ZMod p) (Additive (VQ p G)))
    (z0:ℕ) (y:ℕ→G)
    (F:{x:Fin (finrank (ZMod p) Z)→Z//LinearIndependent (ZMod p) x}→ b7 p m)
    (hF :∀ x,∃ (u':ℕ→G) (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ)
      (hS:aE p u' d X r) (b8:d.n≤ m) (bU:2≤d.s) (hsum:∑ t,d.a t=m),
      hS.lA hp m b8 bU hsum=F x∧2< (F x).1.1.val∧s≤aY (F x).1 0∧
      z0+finrank (ZMod p) Z≤aY (F x).1 0∧(∀ j:Fin s,dL d X j.val=u j)∧
      (∀ l:Fin (finrank (ZMod p) Z),
        ZC (cI p G (dL d X (z0+l.val)))=((x.1 l:Z):Additive (VQ p G)))∧
      ∀ v<aY (F x).1 1,dL d X (aY (F x).1 0+v)=y v):
    Nat.card (ZMod p)^(finrank (ZMod p) Z*(finrank (ZMod p) Z - 1))≤
      ZB (ZF F)*ZB (ZMod p)^(finrank (ZMod p) Z*
        finrank (ZMod p) (Mult3.dQ (b9 (p:=p) (G:=G)) (Mult3.bY (p:=p) u))):=by
 have:NeZero p:=⟨hp.ne_zero⟩
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yy (ZMod p) (Additive (VQ p G)):=inferInstance
 have hpc:=Mult3.KB (b9 (p:=p) (G:=G)) Mult3.B3
   (λj=>ZC (cI p G (u j))) Z
 refine hpc.trans (Zi _ ?_)
 set R:=λx:{x:Fin (finrank (ZMod p) Z)→Z//LinearIndependent (ZMod p) x}=>
   Mult3.AS (b9 (p:=p) (G:=G)) (λj=>ZC (cI p G (u j)))
     (λl=> (x.1 l:Additive (VQ p G))) with afM
 have hRF:∀ x x',F x =F x'→R x =R x':=by
  intro x x' hxx;obtain ⟨u1,d1,X1,r1',N8,afA,afo,acQ,e1,h2a,hsa,hza,l9,hz1,Gk⟩:=hF x;obtain ⟨u2,d2,X2,r2',QD,aeW,ae4,aaC,e2, -, -, -,vQ,hz2,KM⟩:=hF x';rw[hxx]at e1 h2a hsa hza Gk;funext l j
  show b9 (p:=p) (G:=G) (ZC (cI p G (u j))) (x.1 l:Additive (VQ p G))=
    b9 (p:=p) (G:=G) (ZC (cI p G (u j))) (x'.1 l:Additive (VQ p G))
  conv_lhs=>rw[← hz1 l, ← l9 j]
  conv_rhs=>rw[← hz2 l, ← vQ j]
  revert e1 e2 h2a hsa hza Gk KM;generalize F x'=q;obtain ⟨D,B,C⟩:=q;intro e1 h2a hsa hza Gk e2 KM;have jO:2<D.1.val:=h2a;have afP:s≤aY D 0:=hsa;have afV:z0+finrank (ZMod p) Z≤aY D 0:=hza
  exact AY hp hG N8 QD afA afo acQ aeW ae4 aaC
    (D:=D) (B₁:=B) (B₂:=B) (C:=C) e1 e2 jO
    (λv hv=> (Gk v hv).trans (KM v hv).symm) (by have:=j.isLt; omega)
    (by have:=l.isLt; omega)
 let g:ZF F→ZF R:=λyy=> ⟨R (XR yy.2),_,rfl⟩
 have hg:Zt g:=by rintro ⟨_,x,rfl⟩;refine ⟨⟨F x,x,rfl⟩,Zm ?_⟩;exact hRF _ _ (Yp (⟨x,rfl⟩:∃ x',F x'=F x))
 exact YW g hg
lemma x8 {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0})
    (E:Set (b7 p m)) (A B:ℕ)
    (hT:∀ G∈T,∃ P⊆E,(∀ y∈P,dS hp m G y)∧A≤P.ncard*B):
    (Yq (ZM FiniteGrp.{0}) '' T).ncard*A≤
      E.ncard*B:=by
 classical
 rcases T.eq_empty_or_nonempty with hT0 | ⟨G0, -⟩
 · rw[hT0,O0,XH,Pk]
   exact Z4 _
 have:Nonempty FiniteGrp.{0}:=⟨G0⟩
 set Q:=Yq (ZM FiniteGrp.{0}) '' T with afN
 rcases Q.finite_or_infinite with hQf | hQi
 swap
 · rw[hQi.ncard,Pk]
   exact Z4 _
 have afE:∀ q∈Q,∃ G∈T,
     Yq (ZM FiniteGrp.{0}) G=q:=λq hq=>hq
 choose! Gs aeX adO using afE
 have hP:∀ q∈Q,∃ P⊆E,(∀ y∈P,dS hp m (Gs q) y)∧A≤P.ncard*B:=
   λq hq=>hT (Gs q) (aeX q hq)
 choose! Ps hPE Mw hPA using hP
 set S:=hQf.toFinset with hS
 set Pf:=λq=> (Zb (Ps q)).toFinset with hPf
 have wM:∀ q∈S,∀ q'∈S,q≠q'→Disjoint (Pf q) (Pf q'):=by
  intro q hq q' hq' dY;rw[U3];intro y hy JJ;apply dY;have hq1:=hQf.mem_toFinset.mp hq;have hq2:=hQf.mem_toFinset.mp hq'
  obtain ⟨e⟩:=tq hp (Mw q hq1 y ((Zb _).mem_toFinset.mp hy))
    (Mw q' hq2 y ((Zb _).mem_toFinset.mp JJ))
  rw[← adO q hq1, ← adO q' hq2];exact Sd ⟨Xm (TZ e)⟩
 have gG:S.biUnion Pf⊆(Zb E).toFinset:=by
  intro y hy;obtain ⟨q,hq,hyq⟩:=Finset.mem_biUnion.mp hy
  exact (Zb E).mem_toFinset.mpr
    (hPE q (hQf.mem_toFinset.mp hq) ((Zb _).mem_toFinset.mp hyq))
 calc Q.ncard*A=∑ _q∈S,A:=by rw[Yt,smul_eq_mul,YG _ hQf]
   _≤∑ q∈S,(Pf q).card*B:=Z7 λq hq=>by rw[hPf];dsimp only;rw[← YG _ (Zb _)];exact hPA q (hQf.mem_toFinset.mp hq)
   _=(∑ q∈S,(Pf q).card)*B:=(U5 _ _ _).symm
   _=(S.biUnion Pf).card*B:=by rw[Pe wM]
   _≤(Zb E).toFinset.card*B:=Zi _ (Ws gG)
   _=E.ncard*B:=by rw[← YG _ (Zb E)]
def Ci {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (s k:ℕ):Set (b7 p m):=
  {y | y.1.2.1.val=s∧∃ h2:2<y.1.1.val,y.2∈GZ hp T y.1 h2 k}
def tW {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (k:ℕ) (D:a8 m):
    Set ((Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))×
      (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))):=
  {y | ∃ h2:2<D.1.val,y∈GZ hp T D h2 k}
lemma m3tED_eq {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (k:ℕ) (D:a8 m)
    (h2:2<D.1.val):tW hp T k D =GZ hp T D h2 k:=by
 ext y
 exact ⟨λ⟨_,h⟩=>h,λh=> ⟨h2,h⟩⟩
def B5 (m s:ℕ):Finset (a8 m):=
  Za.filter (λD:a8 m=>D.2.1.val=s)
lemma abI {m s:ℕ} {D:a8 m}:D∈B5 m s↔D.2.1.val=s:=by unfold B5;rw[ZI];exact ⟨λh=>h.2,λh=> ⟨Zd _,h⟩⟩
lemma J5 {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (s k:ℕ):
    Ci (m:=m) hp T s k⊆ ⋃ D∈B5 m s,
      (Pq D) '' tW hp T k D:=by
 intro y hy
 obtain ⟨hs,h2,hy2⟩:=hy
 refine Vg.mpr ⟨y.1,abI.mpr hs,y.2,⟨h2,hy2⟩,rfl⟩
lemma m3tEfull_ncard_le {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (s k:ℕ):
    (Ci (m:=m) hp T s k).ncard≤∑ D∈B5 m s,(tW hp T k D).ncard:=by
 classical
 have Cv:(⋃ D∈B5 m s,(Pq D) '' tW hp T k D).Finite:=
   Set.Finite.biUnion (Ph _) λD _=>
     Set.Finite.image _ (Zb (tW hp T k D))
 have h1:=YY (J5 hp T s k) Cv
 have h2:=mK (B5 m s)
   (λD => (Pq D) '' tW hp T k D)
 have h3:∀ D:a8 m,((Pq D:_→ b7 p m) '' tW hp T k D).ncard≤
     (tW hp T k D).ncard:=
   λD =>SI (Zb (tW hp T k D))
 exact h1.trans (h2.trans (Z7 λD _=>h3 D))
lemma m3t_group_codes {m:ℕ} [Fact p.Prime] (hp:p.Prime) (T:Set FiniteGrp.{0})
    {G:FiniteGrp.{0}} (hGT:G∈T) (hG:ZB G=p^m) {s:ℕ} (hs:2≤ s)
    (kF:bD G=s) (u:ℕ→G) (gN:cW (pN p G) u s)
    (hW:d5 (pN p G) u s=lcs G 1)
    (i8:∀ k<s,u k∉ZA (u '' ZJ k)⊔cD p G)
    (Z:Submodule (ZMod p) (Additive (VQ p G)))
    (hZ:Z⊓Mult3.bY (p:=p) (λj:Fin s=>u j.val)=⊥)
    (Cn:Z⊔Mult3.bY (p:=p) (λj:Fin s=>u j.val)=⊤)
    (h3:∀ y:b7 p m,dS hp m G y→2<y.1.1.val):
    ∃ P : Set (b7 p m),P⊆Ci hp T s (finrank (ZMod p) (Mult3.dQ
        (b9 (p:=p) (G:=G)) (Mult3.bY (p:=p) (λj:Fin s=>u j.val))))∧
      (∀ y∈P,dS hp m G y)∧
      p ^ (finrank (ZMod p) Z*(finrank (ZMod p) Z - 1))≤P.ncard*
        p ^(finrank (ZMod p) Z*finrank (ZMod p) (Mult3.dQ (b9 (p:=p) (G:=G))
          (Mult3.bY (p:=p) (λj:Fin s=>u j.val)))):=by
  have nZ:IsPGroup p G:=Z9 hG
  choose d X r pH b8 hsum kG gY hS hc hz hw using
    fun x:{x:Fin (finrank (ZMod p) Z)→Z//LinearIndependent (ZMod p) x}=>
      Kh hp hG hs u gN hW i8 Z hZ Cn x.1 x.2
  have bU:∀ x,2≤(d x).s:=λx =>by rw[pH x]; exact hs
  obtain ⟨F,hF⟩:∃ F:{x:Fin (finrank (ZMod p) Z)→Z//LinearIndependent (ZMod p) x}→
      b7 p m,∀ x,F x =(hS x).lA hp m (b8 x) (bU x) (hsum x):=⟨_,λx =>rfl⟩
  have rL:∀ x,dS hp m G (F x):=
    λx => ⟨u,d x,X x,r x,hS x,b8 x,bU x,hsum x,(hF x).symm⟩
  have he:∀ x,(hS x).lA hp m (b8 x) (bU x) (hsum x)=
      ⟨(F x).1,((F x).2.1,(F x).2.2)⟩:=λx => (hF x).symm
  refine ⟨ZF F,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    have h2:=h3 _ (rL x)
    obtain ⟨-,c2, -⟩:=(hS x).k7 hp (b8 x) (bU x) (hsum x) (he x)
    have cQ:=(hS x).K6 hp T hGT nZ (b8 x) (bU x) (hsum x) (he x) h2
      (kF.trans ((pH x).symm.trans c2))
    have LO:(F x).1.2.1.val=s:= c2.symm.trans (pH x)
    rw[pH x]at cQ
    exact ⟨LO,h2,cQ⟩
  · rintro _ ⟨x,rfl⟩
    exact rL x
  · have aaE:=Dk hp nZ (λj:Fin s=>u j.val) Z s
      (a7 p s u (gz p s u) 1).x F (λx =>by
        have h2:=h3 _ (rL x);obtain ⟨c1, -,c3, -⟩:=(hS x).k7 hp (b8 x) (bU x) (hsum x) (he x)
        have hf0:aY (F x).1 0=s+finrank (ZMod p) Z:=
          (c3 0 (by rw[c1]; omega)).symm.trans (kG x)
        have hf1:aY (F x).1 1=(a7 p s u (gz p s u) 1).r :=
          (c3 1 (by rw[c1]; omega)).symm.trans (gY x)
        refine ⟨u,d x,X x,r x,hS x,b8 x,bU x,hsum x,(hF x).symm,h2,?_,?_,
          λj=>hc x j.val j.isLt,hz x,λv hv=>?_⟩
        · rw[hf0]
          omega
        · rw[hf0]
        · rw[hf0]
          rw[hf1]at hv
          exact hw x v hv)
    rw[Xc,WB]at aaE
    exact aaE
lemma m3t_classes_mult {m:ℕ} [Fact p.Prime] (hp:p.Prime) (T:Set FiniteGrp.{0})
    (s z k:ℕ) (hs:2≤ s)
    (hT : ∀ G∈T,ZB G=p^m∧bD G=s∧
      (∀ y:b7 p m,dS hp m G y→2<y.1.1.val)∧
      ∃ u : ℕ→G,cW (pN p G) u s∧d5 (pN p G) u s=lcs G 1∧
        (∀ k<s,u k∉ZA (u '' ZJ k)⊔cD p G)∧
        ∃ Z :Submodule (ZMod p) (Additive (VQ p G)),
          Z⊓Mult3.bY (p:=p) (λj:Fin s=>u j.val)=⊥∧
          Z⊔Mult3.bY (p:=p) (λj:Fin s=>u j.val)=⊤∧
          finrank (ZMod p) Z=z∧
          finrank (ZMod p) (Mult3.dQ (b9 (p:=p) (G:=G))
            (Mult3.bY (p:=p) (λj:Fin s=>u j.val)))=k):
    (Quotient.mk (ZM FiniteGrp.{0}) '' T).ncard*
        p^(z*(z - 1))≤
      (∑ D∈B5 m s,(tW hp T k D).ncard)*p^(z*k):=by
  refine (x8 hp T (Ci hp T s k) _ _ λG hG=>?_).trans
    (Zi _ (m3tEfull_ncard_le hp T s k))
  obtain ⟨c_,kF,h3,u,gN,hW,i8,Z,hZ,Cn,hzz,hkk⟩:=hT G hG
  obtain ⟨P,hPE,Mw,hPA⟩:=m3t_group_codes hp T hG c_ hs kF u gN hW i8 Z hZ Cn h3
  rw[hzz,hkk]at hPA
  rw[hkk]at hPE
  exact ⟨P,hPE,Mw,hPA⟩
end M3tFull
end OMA.SimsLite
#print axioms OMA.SimsLite.mult3_redA_H2
