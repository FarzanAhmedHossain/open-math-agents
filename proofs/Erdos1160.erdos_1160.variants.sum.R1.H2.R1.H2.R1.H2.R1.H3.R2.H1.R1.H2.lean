import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1
import Mathlib
-- MULT3 (Li-Qiao Prop 13.1-13.2, class 3, delta = 0): the H2Dev library closure in one file; comments
-- stripped, unused declarations pruned, local names shortened (Q*), Mathlib aliases (Z*), whitespace compacted.
open Subgroup renaming closure → ZA, subset_closure → ZD, closure_le → ZE, mem_sup_left → ZL, mem_sup_right → ZO, mem_top → ZQ, mem_subgroupOf → ZU, closure_mono → ZW, mem_comap → Zd, mem_map → Zp, card_mul_index → Zq, commutator_mem_commutator → Zv, commutator_le → YC, card_subgroup_dvd_card → YH, card_le_of_le → YK, zpowers → YY, eq_of_le_of_card_ge → YZ, nilpotent_iff_lowerCentralSeries → Yk, one_mem → Ym, card_top → Yq, mul_mem → Yw, commutator_mono → XK, subgroupOfEquivOfLe → XQ, card_eq_card_quotient_mul_card_subgroup → Xj, mem_zpowers → Xn, pow_mem → X4, closure_univ → WJ, mem_bot → WV, index_comap_of_surjective → Ww, card_dvd_of_le → W0, list_prod_mem → W8, card_bot → VA, mul_mem_cancel_right → VO, mul_mem_sup → VR, mem_zpowers_iff → Vz, mem_map_of_mem → V9, comap_map_eq → UN, coe_subtype → Ue, closure_eq → Uv, zpowers_le → Uw, index_ne_zero_of_finite → TZ, relIndex_mul_index → SP, card_le_card_group → SX, commutator_comm → S5, map_commutator → RA, subgroupOf_inj → RB, closure_empty → RM, closure_union → RQ, rank_congr → R6, zpow_mem → PN, inv_mem → Pd, mem_sup → Pt, mem_inf → Py
open Nat renaming card → ZB, prime_two → ZM, mul_le_mul_right → Za, pow_right_injective → Zj, pow_le_pow_right → Zk, mul_le_mul → Zt, zero_le → Z5, card_le_card_of_injective → Z7, card_congr → Z9, card_eq_fintype_card → YD, eq_of_mul_eq_mul_right → YF, card_le_card_of_surjective → YV, log → Yf, add_sub_cancel_left → Yj, eq_zero_or_pos → Yl, dvd_prime_pow → Yr, card_pos → XJ, add_sub_cancel → XO, zero_add → XP, pow_le_pow_left → XX, lt_or_ge → Xc, le_succ → Xd, card_zmod → Xf, lt_succ_self → Xh, Prime → Xi, pos_of_ne_zero → Xl, eq_of_mul_eq_mul_left → Xr, not_lt_zero → Xt, card_fin → Xx, card_fun → Xz, card_coe_set_eq → WB, mod_eq_of_lt → WD, pow_dvd_pow_iff_le_right → WS, sInf_le → Wi, sInf_mem → Wt, card_prod → W2, div_add_mod → W7, cast_nonneg → VB, lt_succ_of_le → VL, add_sub_of_le → VN, div_lt_iff_lt_mul → VT, mod_lt → VY, le_add_right → VZ, add_lt_add_left → Vm, mul_le_mul_left → Vq, cast_sub → Vv, sub_add_cancel → V6, lt_pow_succ_log_self → UL, strong_induction_on → UQ, cast_smul_eq_nsmul → Uk, sub_zero → Um, choose_succ_succ' → TA, choose_one_right → TQ, bijective_iff_surjective_and_card → Te, add_le_add_left → Tj, add_zero → SU, le_induction → Sd, findGreatest → Sl, sub_le → RV, le_of_mul_le_mul_right → Rb, exists_eq_add_of_le → PL, cast_one → PO, zero_mul → Pa, findGreatest_spec → Pe, card_pi → P7, div_mul_cancel → OP, gcd_eq_gcd_ab → OV, lt_succ_of_lt → OW, card_zpowers → Oj
open Additive renaming ofMul → ZC, toMul → ZK
open Set renaming range → ZF, Iio → ZI, toFinite → Zr, ncard_le_ncard_of_injOn → YL, ncard_le_ncard → YW, ncard_eq_toFinset_card → Yy, mem_Iio → Y3, ncard_empty → Y8, ncard_coe_finset → Xy, InjOn → WT, range_comp → Wh, univ → W5, mem_singleton_iff → VS, singleton_subset_iff → UK, mem_empty_iff_false → UR, mem_setOf_eq → UU, mem_iUnion₂ → U6, mem_insert_of_mem → U8, image_mono → TI, ncard_union_le → SF, mem_range_self → SG, mem_singleton → SM, mem_insert → RW, image_univ → RZ, mem_univ → PZ, mem_Ici → P5, mem_insert_iff → OO, ncard_image_le → OT, finite_range → Oq, mk_mem_prod → O1
open QuotientGroup renaming mk' → ZG, mk_surjective → Z1, mk → YB, mk'_surjective → YP, eq_one_iff → Yb, ker_mk' → Yc, mk'_apply → Yh, quotientKerEquivOfSurjective → Xw, eq → W6, mk_pow → VE
open Abelianization renaming of → ZH, lift → YU, ker_of → X6, hom_ext → SK
open Finset renaming mem_filter → ZJ, range → ZT, univ → Zb, mem_univ → Ze, mem_range → Zz, sum_congr → Z6, sum_le_sum → YS, mem_coe → Yt, card_univ → Y9, sum_const → XB, prod_pow_eq_pow_sum → XG, card_image_of_injective → XM, mem_product → XN, card_sdiff_add_card_eq_card → Xg, sum_filter → Xo, card_range → Xp, induction_on → X5, mem_of_mem_erase → X7, mem_image → X8, mem_sdiff → X9, ne_of_mem_erase → WE, sum_add_distrib → WG, filter_eq_empty_iff → WX, mem_erase → Wg, exists_max_image → W3, card_eq_sum_card_fiberwise → W9, coe_univ → Vd, card_le_card → Vf, range_orderEmbOfFin → Vk, coe_insert → V5, mem_image_of_mem → UF, mul_prod_erase → Ud, card_image_le → Uz, prod_le_prod' → U3, sum_eq_single → U4, card_filter_add_card_filter_not → U5, prod_congr → Tv, sum_insert → Tx, mem_sigma → SH, coe_image → SJ, card_pos → SY, sum_mul → S6, card_insert_eq_ite → RG, set_biUnion_insert → RH, card_erase_of_mem → RK, exists_min_image → RY, sum_sub_distrib → Rr, card_filter_le → Rz, disjoint_left → PI, card_eq_zero → PV, filter_congr → PX, card_filter → Pk, Ico → Pw, mem_insert → P6, card_sigma → P8, card_empty → OE, sum_apply → OI, sum_empty → OM, sum_comm → OQ, mul_sum → OX, mem_Ico → Oa, le_sup → Ol
open Group renaming rank → ZP, IsNilpotent → XR, rank_spec → Sj
open QuotientAddGroup renaming mk → ZR, mk_surjective → Uh, eq → Ow, lift → Ox, mk_zero → Oy, mk_add → Oz, mk_zsmul → O0
open Submodule renaming span → ZS, subset_span → Z3, span_le → YJ, finrank_sup_add_finrank_inf_eq → Yp, mem_top → XE, zero_mem → XV, mem_map → Xk, mem_bot → WL, mem_inf → WM, mem_map_of_mem → Wj, exists_isCompl → Wm, finrank_add_eq_of_isCompl → Wn, smul_mem → Vg, mem_sup → TU, map_subtype_top → SZ, map_eq_top_iff → Sm, mem_sup_left → RI, finrank_le → Rd, map_span → R5, add_mem → R8, neg_mem → R9, map → OH
open List renaming ofFn → ZV, mem_ofFn' → XH, prod_eq_one → WC, map_ofFn → UG, ofFn_succ → TD, prod_cons → RO, ofFn_zero → RP, ofFn_injective → P9, prod_append → OY, prod_ofFn → Ov
open CategoryTheory renaming isIsomorphicSetoid → Zi
open Finite renaming of_surjective → Zl, of_injective → YM, equivFin → WI, of_equiv → Sb
open MonoidHom renaming mem_ker → Zm, flip_apply → YG, comp_apply → Y5, mul_apply → XF, eq_of_eqOn_dense → XZ, map_closure → Xb, mk' → Wl, mem_range → Uq, one_apply → Ur, fst → Se, snd → Sh, comap_ker → Rk
open Subtype renaming ext → Zn, val → Y0
open Multiplicative renaming ofAdd → Zo, toAdd → UA
open Function renaming Surjective → Zu, Injective → Zw, Bijective → TB, comp_def → TW
open Fintype renaming card → Zy, card_fin → Z4, card_coe → Wd, card_sigma → TN, sum_sigma → Tf, card_prod → Tk, ofFinite → SD, card_le_of_injective → SO, card_subtype → R4, card_pi → OL
open IsPGroup renaming of_card → Z8
open Module renaming natCard_eq_pow_finrank → YO, Finite → Yv, finrank → WU, finBasisOfFinrankEq → WZ, finrank_fin_fun → VF
open Fin renaming ext → YQ, sum_univ_eq_sum_range → XL, lt_def → XS, sum_univ_three → V8, succ_lt_succ_iff → TJ, cast → TP, le_def → T7, val → SN, castLE → Rg, sum_univ_castSucc → Ph, sum_univ_zero → OZ, coe_castSucc → Om, not_lt_zero → Ou
open Classical renaming choose_spec → Yo, choose → XT, epsilon_spec → RD, epsilon → PH
open DFunLike renaming coe_injective → Yx
open MulEquiv renaming symm_apply_apply → Yz, ofBijective → Rm, toGrpIso → PY
open Pi renaming single → Y4, add_apply → V0, basisFun → UJ, single_apply → U9, smul_apply → T9, sub_apply → Sa, basisFun_apply → Oo
open Quotient renaming mk → Y6, sound → OF
open Or renaming inl → XD, inr → XU
open SetLike renaming mem_coe → Xm, coe_injective → WR
open Real renaming rpow_natCast → Xv, rpow_le_rpow_of_exponent_le → VK, rpow_add → UH, rpow_sub → Ru, logb → R7
open LinearMap renaming ker → WH, mem_ker → WK, add_apply → Wf, smul_apply → Rh, mem_range → Rw, range → Pz, mk₂ → OJ
open CategoryTheory.InducedCategory renaming isoMk → VJ
open LinearEquiv renaming finrank_map_eq → Vc, range → Ro
open Prod renaming fst → Ve, ext → Vw, mk → SI, snd → Pq
open AddCommGroup renaming zmodModule → Vi
open Iff renaming rfl → Vt
open SubgroupClass renaming coe_pow → V7
open Equiv renaming symm_apply_apply → UZ, range_eq_univ → TK, ofBijective → T8, apply_symm_apply → Ry
open And renaming intro → TY
open Subgroup.Normal renaming conj_mem → Tm
open Nat.Prime renaming coprime_iff_not_dvd → Tn
open Module.Free renaming of_divisionRing → Tu
open AddSubgroup renaming toZModSubmodule → Tw
open Set.Finite renaming mem_toFinset → Sz
open Subgroup.NormalizerCondition renaming normal_of_coatom → RJ
open OneMemClass renaming coe_one → RU
open Composition renaming blocks → Ra
open AddMonoidHom renaming mk' → Rq
open ZMod renaming natCast_zmod_val → PS
open RingHom renaming id_apply → OC
open Matrix renaming mulVec_add → OD
open Int renaming emod_lt_of_pos → ON, emod_nonneg → Ot
alias YA:=le_sup_right
alias YI:=le_rfl
alias YN:=map_mul
alias Yd:=map_commutatorElement
alias Yn:=eq_top_iff
alias Y7:=pow_pos
alias XC:=pow_zero
alias XI:=pow_add
alias Xq:=pow_succ
alias WA:=map_inv
alias WO:=map_one
alias WP:=pow_mul
alias Wa:=commutator_def
alias Wb:=mul_right_cancel
alias Wq:=le_sup_left
alias Wr:=zpow_natCast
alias Ws:=one_mul
alias Wz:=le_trans
alias VG:=le_of_eq
alias Vh:=pow_succ'
alias Vr:=lt_of_le_of_lt
alias UB:=mul_assoc
alias UC:=lt_trichotomy
alias UE:=le_refl
alias UO:=sup_le_sup_left
alias Uj:=mul_one
alias Ut:=lt_irrefl
alias U7:=lt_trans
alias TE:=eq_inv_of_mul_eq_one_left
alias TV:=finrank_top
alias Ty:=zpow_mul
alias Tz:=pow_card_eq_one'
alias S7:=mul_inv_eq_one
alias S8:=pow_ne_zero
alias S9:=inv_mul_cancel_right
alias Ri:=map_list_prod
alias Rj:=coe_basisOfTopLeSpanOfCardEqFinrank
alias OU:=mul_pow
alias Ob:=zpow_add
alias Oc:=zpow_mem
alias Od:=inv_mul_cancel
alias Oe:=top_sup_eq
alias Oi:=add_dotProduct
alias Os:=mul_le_mul_of_nonneg_left
namespace OMA.SimsLite
universe u v
section NF
variable {G:Type u} [Group G] {H:Type v} [Group H]
def nf:List G→(ℕ→ℕ)→G
  | [],_=>1
  | b::l,e=>nf l (fun k=>e (k+1))*b^(e 0)
@[simp] lemma afI (e:ℕ→ℕ):nf ([]:List G) e=1:=rfl
@[simp] lemma afD (b:G) (l:List G) (e:ℕ→ℕ):
    nf (b::l) e=nf l (fun k=>e (k+1))*b^(e 0):=rfl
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
lemma Mx (n:ℕ):lcs D (n+1)=⁅(⊤:Subgroup D),lcs D n⁆:=by
 rw[lcs_succ,S5]
lemma a9 {a b:ℕ} (h:a≤b):lcs D b≤lcs D a:=
  Subgroup.lowerCentralSeries_antitone (⊤:Subgroup D) h
lemma a8 {n:ℕ} {x:D} (hx:x∈lcs D n) (g:D):
    ⁅x,g⁆∈lcs D (n+1):=by
 rw[lcs_succ]
 exact Zv hx (ZQ g)
lemma bD {n:ℕ} (g:D) {x:D} (hx:x∈lcs D n):
    ⁅g,x⁆∈lcs D (n+1):=by
 rw[Mx]
 exact Zv (ZQ g) hx
def zn (N:Subgroup D) [N.Normal] (x:D):Subgroup D where
  carrier :={g | ⁅x,g⁆∈N}
  one_mem':=by
    show ⁅x,(1:D)⁆∈N
    rw[commutatorElement_one_right]
    exact N.one_mem
  mul_mem':=by
    intro g h hg hh
    show ⁅x,g*h⁆∈N
    have e:⁅x,g*h⁆=⁅x,g⁆*(g*⁅x,h⁆*g⁻¹):=by
     simp only[commutatorElement_def]
     group
    rw[e]
    exact N.mul_mem hg (‹N.Normal›.conj_mem _ hh g)
  inv_mem':=by
    intro g hg
    show ⁅x,g⁻¹⁆∈N
    have e:⁅x,g⁻¹⁆=g⁻¹*⁅x,g⁆⁻¹*g⁻¹⁻¹:=by
     simp only[commutatorElement_def]
     group
    rw[e]
    exact ‹N.Normal›.conj_mem _ (N.inv_mem hg) g⁻¹
lemma nJ {N:Subgroup D} [N.Normal] {x g:D}:g∈zn N x↔⁅x,g⁆∈N:=Vt
lemma b7 {N:Subgroup D} {x g:D} (h:⁅x,g⁆∈N):⁅g,x⁆∈N:=by
 rw[← commutatorElement_inv]
 exact N.inv_mem h
lemma jd {N:Subgroup D} [N.Normal] {A B:Set D}
    (h:∀ a∈A,∀ b∈B,⁅a,b⁆∈N):
    ⁅ZA A,ZA B⁆≤N:=by
 have hB:∀ a∈A,ZA B≤zn N a:= fun a ha=>
   (ZE (zn N a)).mpr fun b hb=>h a ha b hb
 rw[YC]
 intro x hx y hy
 have hA:ZA A≤zn N y:=
   (ZE (zn N y)).mpr fun a ha=>b7 (hB a ha hy)
 exact b7 (hA hx)
lemma ew {K:Subgroup D} {n:ℕ} (h1:lcs D (n+1)≤K) (h2:K≤lcs D n):
    K.Normal:=by
 constructor
 intro k hk g
 have e:g*k*g⁻¹=⁅g,k⁆*k:=by
  simp only[commutatorElement_def]
  group
 rw[e]
 exact K.mul_mem (h1 (bD g (h2 hk))) hk
lemma r7 {K:Subgroup D} (h1:lcs D 1≤K):K.Normal:=
  ew (n:=0) h1 le_top
lemma uu (N:Subgroup D) [N.Normal] {A B C:Subgroup D}
    (h1:⁅⁅B,C⁆,A⁆≤N) (h2:⁅⁅C,A⁆,B⁆≤N):⁅⁅A,B⁆,C⁆≤N:=by
 have key:∀ X Y Z:Subgroup D,⁅⁅X,Y⁆,Z⁆≤N↔
     ⁅⁅X.map (ZG N),Y.map (ZG N)⁆,
       Z.map (ZG N)⁆=⊥:=by
  intro X Y Z
  rw [← RA, ← RA,Subgroup.map_eq_bot_iff,
    Yc]
 rw[key]at h1 h2⊢
 exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2
lemma zK:∀ (b a:ℕ),⁅lcs D a,lcs D b⁆≤lcs D (a+b+1)
  | 0,a=>by rw[lcs_zero, ← lcs_succ]
  | b +1,a=>by
    rw[lcs_succ b,S5]
    have h1:⁅⁅(⊤:Subgroup D),lcs D a⁆,lcs D b⁆≤lcs D (a+(b+1)+1):=by
     rw[← Mx]
     have:=zK b (a+1)
     rwa[show a+1+b+1=a+(b+1)+1 by omega]at this
    have h2:⁅⁅lcs D a,lcs D b⁆,(⊤:Subgroup D)⁆≤lcs D (a+(b+1)+1):=by
     rw[show a+(b+1)+1=a+b+1+1 by omega,lcs_succ]
     exact XK (zK b a) YI
    exact uu _ h1 h2
lemma d8 {a b:ℕ} {x y:D} (hx:x∈lcs D a) (hy:y∈lcs D b):
    ⁅x,y⁆∈lcs D (a+b+1):=
  zK b a (Zv hx hy)
lemma jW (x y z:D):⁅x,y *z⁆=⁅x,y⁆*⁅y,⁅x,z⁆⁆*⁅x,z⁆:=by
 simp only[commutatorElement_def]
 group
lemma g6 (x y z:D):⁅y *z,x⁆=⁅y,⁅z,x⁆⁆*⁅z,x⁆*⁅y,x⁆:=by
 simp only[commutatorElement_def]
 group
lemma x5 {W:Subgroup D} (hW:lcs D 2≤W) {x y z:D} (hxz:⁅x,z⁆∈W):
    ⁅x,y *z⁆∈W↔⁅x,y⁆∈W:=by
 have h3:⁅y,⁅x,z⁆⁆∈W:=
   hW (bD y (bD (n:=0) x (ZQ z)))
 rw [jW,VO W hxz,
   VO W h3]
lemma z7 {W:Subgroup D} (hW:lcs D 2≤W) {x y z:D} (hyx:⁅y,x⁆∈W):
    ⁅y *z,x⁆∈W↔⁅z,x⁆∈W:=by
 have h3:⁅y,⁅z,x⁆⁆∈W:=
   hW (bD y (bD (n:=0) z (ZQ x)))
 rw [g6,VO W hyx,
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
noncomputable def Shape.aaZ (s:Shape m):ℕ:=ZB {i:Fin m//(s.cidx i).isSome}
structure Shape.Valid (s:Shape m):Prop where
  mono:∀ i j:Fin m,i≤j→s.lv i≤ s.lv j
  free:∀ i,s.df i=none→s.lv i=0
  pow:∀ i,s.df i=some none→∃ h:0< i.val,
    s.lv ⟨i.val - 1,Vr (RV _ _) i.isLt⟩=s.lv i∧(s.lv i=1→s.st i=s.st ⟨i.val - 1,Vr (RV _ _) i.isLt⟩)
  comm : ∀ i a b,s.df i=some (some (a,b))→
    a < i∧b< i∧(s.cidx b).isSome∧s.lv i=s.lv a+1∧
      (s.lv i=1→∃ ka kb:Fin m,s.cidx a=some ka∧s.cidx b=some kb∧ka<kb∧
        kb.val=s.st i)
  core:∀ i (k:Fin m),s.cidx i=some k→s.df i=none∧k.val<s.aaZ
  afj:∀ i j (k:Fin m),s.cidx i=some k→s.cidx j=some k→i=j
  steps:∀ β,1≤β→β<s.aaZ→∃ i,s.lv i=1∧s.st i=β
  aeH:∀ i,s.lv i=1→1≤ s.st i∧s.st i<s.aaZ
def Shape.afm (s:Shape m):Fin 4×Fin m×Fin m×Fin m→Prop
  | (κ,i,k,j)=>
    (κ.val=0∧k=i∧i<j)∨
    (κ.val=1∧s.lv i=0∧s.lv k=0∧i<k∧1≤ s.lv j)∨
    (κ.val=2∧s.lv i=1∧(∃ c:Fin m,s.cidx k=some c∧c.val≤ s.st i)∧2≤ s.lv j)∨
    (κ.val=3∧2≤ s.lv i∧(s.cidx k).isSome∧s.lv i+1≤ s.lv j)
def Shape.Idx (s:Shape m):Type:={q:Fin 4×Fin m×Fin m×Fin m//s.afm q}
instance (s:Shape m):Finite s.Idx:=Subtype.finite
def Code (p m:ℕ):Type:=Σ s:{s:Shape m//s.Valid},(s.1.Idx→Fin p)
instance (p m:ℕ):Finite (Code p m):=by
 unfold Code
 infer_instance
end Code
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section Lie
variable {D:Type u} [Group D]
abbrev i9 (E:ℕ→ Set D) (l:ℕ):Subgroup D:=ZA (E l)⊔lcs D (l+1)
lemma jI {E:ℕ→ Set D} {l:ℕ} {x:D} (h:x∈lcs D (l+1)):
    x∈i9 E l:=
  ZO h
lemma ac_ {E:ℕ→ Set D} (Kh:∀ w,1≤w→ZA (E w)≤lcs D w)
    {l:ℕ} (hl:1≤l):i9 E l≤lcs D l:=
  sup_le (Kh l hl) (a9 (Xd l))
lemma QW {E:ℕ→ Set D} (Kh:∀ w,1≤w→ZA (E w)≤lcs D w)
    {l:ℕ} (hl:1≤l):(i9 E l).Normal:=
  ew (n:=l) YA (ac_ Kh hl)
lemma kP {N:Subgroup D} [N.Normal] {S:Set D} {L:Subgroup D} {g:D}
    (hS:∀ x∈S,⁅x,g⁆∈N) (hL:∀ x∈L,⁅x,g⁆∈N):
    ∀ x∈ZA S⊔L,⁅x,g⁆∈N:=by
 have cT:ZA S⊔L≤zn N g:=
   sup_le ((ZE (zn N g)).mpr fun y hy=>nJ.mpr (b7 (hS y hy)))
     fun y hy=>nJ.mpr (b7 (hL y hy))
 intro x hx
 exact b7 (nJ.mp (cT hx))
lemma uZ {N:Subgroup D} [N.Normal] {S:Set D} {L:Subgroup D} {x:D}
    (hS:∀ g∈S,⁅x,g⁆∈N) (hL:∀ g∈L,⁅x,g⁆∈N):
    ∀ g∈ZA S⊔L,⁅x,g⁆∈N:= fun g hg=>
  b7 (kP (N:=N) (S:=S) (L:=L) (g:=x)
    (fun y hy=>b7 (hS y hy)) (fun y hy=>b7 (hL y hy)) g hg)
lemma s5 {N:Subgroup D} [N.Normal] {K:Subgroup D} {S:Set D}
    (h:∀ x∈K,∀ s∈S,⁅x,s⁆∈N):⁅K,ZA S⁆≤N:=by
 have h':=jd (N:=N) (A:=(K:Set D)) (B:=S)
   (fun x hx s hs=>h x (Xm.mp hx) s hs)
 rwa[Uv]at h'
lemma uO (N K K':Subgroup D) [N.Normal] [K.Normal] [K'.Normal] {a b c:D}
    (hbc:⁅b,c⁆∈K) (hKa:∀ z∈K,⁅z,a⁆∈N) (hca:⁅c,a⁆∈K')
    (aeL:∀ z∈K',⁅z,b⁆∈N):⁅⁅a,b⁆,c⁆∈N:=by
 have hBC:⁅ZA ({b}:Set D),ZA ({c}:Set D)⁆≤K:=
   jd fun x hx y hy=>by
     rw[VS]at hx hy
     rw[hx,hy]
     exact hbc
 have hCA:⁅ZA ({c}:Set D),ZA ({a}:Set D)⁆≤K':=
   jd fun x hx y hy=>by
     rw[VS]at hx hy
     rw[hx,hy]
     exact hca
 have h1:⁅⁅ZA ({b}:Set D),ZA ({c}:Set D)⁆,
     ZA ({a}:Set D)⁆≤N:=
   (XK hBC YI).trans (s5 fun z hz s hs=>by
     rw[VS]at hs
     rw[hs]
     exact hKa z hz)
 have h2:⁅⁅ZA ({c}:Set D),ZA ({a}:Set D)⁆,
     ZA ({b}:Set D)⁆≤N:=
   (XK hCA YI).trans (s5 fun z hz s hs=>by
     rw[VS]at hs
     rw[hs]
     exact aeL z hz)
 have h3:=uu N h1 h2
 exact h3 (Zv
   (Zv (ZD (SM a))
     (ZD (SM b)))
   (ZD (SM c)))
lemma Qr (t:ℕ) (u:ℕ→D) (P:Set (ℕ×ℕ)) (E:ℕ→ Set D)
    (FN:E 1=(fun ab:ℕ×ℕ=> ⁅u ab.1,u ab.2⁆) '' P)
    (lV:∀ w,1≤w→∀ x∈E (w+1),∃ y∈ZA (E w),∃ b<t,x =⁅y,u b⁆):
    ∀ w,1≤w→ZA (E w)≤lcs D w:=by
  intro w hw
  induction w,hw using Sd with
  | base=>
    refine (ZE (lcs D 1)).mpr ?_
    intro x hx
    rw[FN]at hx
    obtain ⟨ab, -,rfl⟩:=hx
    exact a8 (n:=0) (ZQ (u ab.1)) (u ab.2)
  | succ w hw ih=>
    refine (ZE (lcs D (w+1))).mpr ?_
    intro x hx
    obtain ⟨y,hy,b, -,rfl⟩:=lV w hw x hx
    exact a8 (ih hy) (u b)
lemma Mh (t:ℕ) (u:ℕ→D) (H1:Set D) (P:Set (ℕ×ℕ)) (E:ℕ→ Set D)
    (hP:∀ ab∈P,ab.1<ab.2∧ab.2<t)
    (FN:E 1=(fun ab:ℕ×ℕ=> ⁅u ab.1,u ab.2⁆) '' P)
    (lV:∀ w,1≤w→∀ x∈E (w+1),∃ y∈ZA (E w),∃ b<t,x =⁅y,u b⁆)
    (Aa:ZA H1⊔lcs D 1=⊤)
    (hH1:∀ x∈H1,∀ y∈H1,⁅x,y⁆∈ZA (E 1)⊔lcs D 2)
    (hH2:∀ ab∈P,∀ k≤ab.2,⁅⁅u ab.1,u ab.2⁆,u k⁆∈ZA (E 2)⊔lcs D 3)
    (hH3:∀ w,2≤w→∀ x∈E w,∀ k<t,
      ⁅x,u k⁆∈ZA (E (w+1))⊔lcs D (w+2)):
    ∀ w,1≤w→lcs D w≤ZA (E w)⊔lcs D (w+1):=by
  have Kh:=Qr t u P E FN lV
  have GA:∀ l,1≤l→(i9 E l).Normal:= fun l hl=>QW Kh hl
  have l7:∀ a b:D,⁅a,b⁆∈lcs D 1:= fun a b=>
    a8 (n:=0) (ZQ a) b
  have hg:∀ g:D,g∈ZA H1⊔lcs D 1:= fun g=>by
    rw[Aa]
    exact ZQ g
  have CZ:lcs D 1≤ i9 E 1:=by
   have:=GA 1 YI
   rw[show lcs D 1=⁅(⊤:Subgroup D),⊤⁆ from lcs_succ 0,YC]
   intro x _ g _
   refine kP ?_ ?_ x (hg x)
   · intro y hy
     refine uZ ?_ ?_ g (hg g)
     · intro h hh
       exact hH1 y hy h hh
     · intro h hh
       exact jI (bD y hh)
   · intro y hy
     exact jI (a8 hy g)
  have hB1 :∀ k,k<t→∀ x∈i9 E 1,⁅x,u k⁆∈i9 E 2:=by
   have:=GA 1 YI
   have:=GA 2 (by omega)
   intro k
   induction k using UQ with
   | _ k ih =>
     intro hk
     refine kP ?_ ?_
     · intro z hz
       rw[FN]at hz
       obtain ⟨ab,hab,rfl⟩:=hz
       obtain ⟨aeZ,adV⟩:=hP ab hab
       show ⁅⁅u ab.1,u ab.2⁆,u k⁆∈i9 E 2
       by_cases hkb:k≤ab.2
       · exact hH2 ab hab k hkb
       · exact uO (i9 E 2) (i9 E 1) (i9 E 1) (a:=u ab.1) (b:=u ab.2) (c:=u k)
           (CZ (l7 _ _)) (ih ab.1 (by omega) (by omega)) (CZ (l7 _ _))
           (ih ab.2 (by omega) (by omega))
     · intro z hz
       exact jI (a8 hz (u k))
  have hB:∀ l,1≤l→∀ k,k<t→∀ x∈i9 E l,⁅x,u k⁆∈i9 E (l+1):=by
   intro l hl k hk
   rcases Xc l 2 with h | h
   · have KE:l=1:=by omega
     subst KE
     exact hB1 k hk
   · have:=GA (l+1) (by omega)
     refine kP ?_ ?_
     · intro z hz
       exact hH3 l h z hz k hk
     · intro z hz
       exact jI (a8 hz (u k))
  have adS:∀ l,1≤l→(∀ x∈E l,∀ h∈H1,⁅x,h⁆∈i9 E (l+1))→
      ∀ x∈i9 E l,∀ g:D,⁅x,g⁆∈i9 E (l+1):=by
   intro l hl d5 x hx g
   have:=GA (l+1) (by omega)
   refine kP ?_ ?_ x hx
   · intro y hy
     refine uZ ?_ ?_ g (hg g)
     · intro h hh
       exact d5 y hy h hh
     · intro h hh
       exact jI (d8 (Kh l hl (ZD hy)) hh)
   · intro y hy
     exact jI (a8 hy g)
  have hA :∀ l,1≤l→∀ x∈i9 E l,∀ g:D,⁅x,g⁆∈i9 E (l+1):=by
   intro l hl
   induction l,hl using Sd with
   | base=>
     refine adS 1 YI ?_
     have:=GA 1 YI
     have:=GA 2 (by omega)
     intro x hx h _
     rw[FN]at hx
     obtain ⟨ab,hab,rfl⟩:=hx
     obtain ⟨aeZ,adV⟩:=hP ab hab
     exact uO (i9 E 2) (i9 E 1) (i9 E 1) (a:=u ab.1) (b:=u ab.2) (c:=h)
       (CZ (l7 _ _)) (hB 1 YI ab.1 (by omega)) (CZ (l7 _ _)) (hB 1 YI ab.2 adV)
   | succ j hj ih=>
     refine adS (j+1) (by omega) ?_
     have:=GA 1 YI
     have:=GA (j+1) (by omega)
     have:=GA (j+1+1) (by omega)
     intro x hx h _
     obtain ⟨y,hy,bi,hbi,rfl⟩:=lV j hj x hx
     have hyM:y∈i9 E j:=ZL hy
     have hyl:y∈lcs D j:=Kh j hj hy
     have h5b:∀ z∈i9 E 1,⁅z,y⁆∈i9 E (j+1+1):=by
      refine kP ?_ ?_
      · intro z hz
        rw[FN]at hz
        obtain ⟨cd,hcd,rfl⟩:=hz
        obtain ⟨afO,adY⟩:=hP cd hcd
        exact uO (i9 E (j+1+1)) (i9 E (j+1)) (i9 E (j+1))
          (a:=u cd.1) (b:=u cd.2) (c:=y)
          (b7 (hB j hj cd.2 adY y hyM)) (hB (j+1) (by omega) cd.1 (by omega))
          (hB j hj cd.1 (by omega) y hyM) (hB (j+1) (by omega) cd.2 adY)
      · intro z hz
        exact jI (a9 (by omega) (d8 hz hyl))
     exact uO (i9 E (j+1+1)) (i9 E 1) (i9 E (j+1)) (a:=y) (b:=u bi) (c:=h)
       (CZ (l7 _ _)) h5b (b7 (ih y hyM h)) (hB (j+1) (by omega) bi hbi)
  have Iz:∀ l,1≤l→lcs D l≤ i9 E l:=by
   intro l hl
   induction l,hl using Sd with
   | base=>exact CZ
   | succ j hj ih=>
     rw[lcs_succ,YC]
     intro x hx g _
     exact hA j hj x (ih hx) g
  exact Iz
lemma KX (t:ℕ) (u:ℕ→D) (H1:Set D) (P:Set (ℕ×ℕ)) (E:ℕ→ Set D)
    (hP:∀ ab∈P,ab.1<ab.2∧ab.2<t)
    (FN:E 1=(fun ab:ℕ×ℕ=> ⁅u ab.1,u ab.2⁆) '' P)
    (lV:∀ w,1≤w→∀ x∈E (w+1),∃ y∈ZA (E w),∃ b<t,x =⁅y,u b⁆)
    (Aa:ZA H1⊔lcs D 1=⊤)
    (hH1:∀ x∈H1,∀ y∈H1,⁅x,y⁆∈ZA (E 1)⊔lcs D 2)
    (hH2:∀ ab∈P,∀ k≤ab.2,⁅⁅u ab.1,u ab.2⁆,u k⁆∈ZA (E 2)⊔lcs D 3)
    (hH3:∀ w,2≤w→∀ x∈E w,∀ k<t,
      ⁅x,u k⁆∈ZA (E (w+1))⊔lcs D (w+2))
    (N:ℕ) (hN:lcs D N=⊥):
    ∀ w,1≤w→lcs D w≤ZA (⋃ v∈Set.Ici w,E v):=by
  have hL:=Mh t u H1 P E hP FN lV Aa hH1 hH2 hH3
  have key:∀ d w,1≤w→N≤w+d→
      lcs D w≤ZA (⋃ v∈Set.Ici w,E v):=by
   intro d
   induction d with
   | zero=>
     intro w _ hw
     calc lcs D w≤lcs D N:=a9 (by omega)
       _=⊥:=hN
       _≤_:=bot_le
   | succ d ih=>
     intro w hw hwd
     have h1:=ih (w+1) (by omega) (by omega)
     refine (hL w hw).trans (sup_le ?_ (h1.trans ?_))
     · exact ZW (Set.subset_biUnion_of_mem (u:=E) (P5.mpr YI))
     · refine ZW (Set.biUnion_subset_biUnion_left ?_)
       intro v hv
       rw[P5]at hv⊢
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
def GC (u:ℕ→G) (t:ℕ):Prop:=∀ k,2≤k→k≤t→ Wk u (k - 1)≠Wk u k
lemma GC.tK {u:ℕ→G} {t:ℕ} (h:GC u t) {k:ℕ} (hk:1≤k)
    (rJ:k+1≤t):Wk u k≠Wk u (k+1):=by
 have:=h (k+1) (by omega) rJ
 rw[XO]at this
 exact this
end StrictStmt
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section RigidityAux
lemma Ln {m:ℕ} {C:Fin m→Prop}
    (h:∀ i:Fin m,(∀ j:Fin m,j.val< i.val→ C j)→ C i):∀ i,C i:=by
 have key:∀ n,∀ i:Fin m,i.val=n→ C i:=by
  intro n
  induction n using UQ with
  | _ n ih=>
    intro i hi
    exact h i (fun j hj=>ih j.val (by omega) j rfl)
 exact fun i=>key _ i rfl
variable {D:Type u} [Group D]
end RigidityAux
section Diag
variable {G G':Type u} [Group G] [Group G'] {m:ℕ}
abbrev diagSub (X:Fin m→G) (X':Fin m→G'):Subgroup (G×G'):=
  ZA (ZF fun i=> (X i,X' i))
def jL (X:Fin m→G) (X':Fin m→G') (i:Fin m):diagSub X X':=
  ⟨(X i,X' i),ZD ⟨i,rfl⟩⟩
def qH (X:Fin m→G) (X':Fin m→G'):diagSub X X'→*G:=
  (Se G G').comp (diagSub X X').subtype
def qL (X:Fin m→G) (X':Fin m→G'):diagSub X X'→*G':=
  (Sh G G').comp (diagSub X X').subtype
lemma pJ (X:Fin m→G) (X':Fin m→G') (i:Fin m):
    qH X X' (jL X X' i)=X i:=rfl
lemma pZ (X:Fin m→G) (X':Fin m→G') (i:Fin m):
    qL X X' (jL X X' i)=X' i:=rfl
lemma Qa (X:Fin m→G) (X':Fin m→G') {x y:diagSub X X'}
    (h1:qH X X' x =qH X X' y) (h2:qL X X' x =qL X X' y):x =y:=
  Zn (Vw h1 h2)
lemma KO (X:Fin m→G) (X':Fin m→G'):
    ZA (ZF (jL X X'))=⊤:=by
 have aeE:ZF (jL X X')=
     ((↑):diagSub X X'→G×G') ⁻¹' (ZF fun i=> (X i,X' i)):=by
   ext x
   constructor
   · rintro ⟨i,rfl⟩
     exact Set.mem_preimage.mpr ⟨i,rfl⟩
   · rintro ⟨i,hi⟩
     exact ⟨i,Zn hi⟩
 rw[aeE]
 exact Subgroup.closure_closure_coe_preimage
lemma O6 (X:Fin m→G) (X':Fin m→G')
    (hX:ZA (ZF X)=⊤):Zu (qH X X'):=by
 intro y
 have hy:y∈(diagSub X X').map (Se G G'):=by
  rw[Xb, ← Wh]
  have hr :(⇑(Se G G')∘fun i=> (X i,X' i))=X:=rfl
  rw[hr,hX]
  exact ZQ y
 obtain ⟨z,hz,rfl⟩:=Zp.mp hy
 exact ⟨⟨z,hz⟩,rfl⟩
lemma N7 (X:Fin m→G) (X':Fin m→G')
    (hX:ZA (ZF X')=⊤):Zu (qL X X'):=by
 intro y
 have hy:y∈(diagSub X X').map (Sh G G'):=by
  rw[Xb, ← Wh]
  have hr :(⇑(Sh G G')∘fun i=> (X i,X' i))=X':=rfl
  rw[hr,hX]
  exact ZQ y
 obtain ⟨z,hz,rfl⟩:=Zp.mp hy
 exact ⟨⟨z,hz⟩,rfl⟩
end Diag
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section CoreFlag
variable {G:Type u} [Group G]
def d7 (N:Subgroup G) (u:ℕ→G) (k:ℕ):Subgroup G:=
  ZA {x | ∃ a b,a<b∧b<k∧x =⁅u a,u b⁆}⊔N
def cW (N:Subgroup G) (u:ℕ→G) (t:ℕ):Prop:=
  ∀ k,2≤k→k≤t→d7 N u (k - 1)≠d7 N u k
lemma kQ (N:Subgroup G) (u:ℕ→G) (k:ℕ):N≤d7 N u k:=by
 unfold d7
 exact YA
lemma gP (N:Subgroup G) (u:ℕ→G) {a b k:ℕ} (hab:a<b) (pG:b<k):
    ⁅u a,u b⁆∈d7 N u k:=by
 unfold d7
 exact ZL (ZD ⟨a,b,hab,pG,rfl⟩)
lemma q9 (N:Subgroup G) {u:ℕ→G} {k:ℕ} {H:Subgroup G} (h3:N≤H)
    (h:∀ a b,a<b→ b<k→⁅u a,u b⁆∈H):d7 N u k≤H:=by
 unfold d7
 refine sup_le ?_ h3
 rw[ZE]
 rintro _ ⟨a,b,hab,pG,rfl⟩
 exact h a b hab pG
lemma B5 (N:Subgroup G) (u:ℕ→G) {k l:ℕ} (hkl:k≤l):
    d7 N u k≤d7 N u l:=
  q9 N (kQ N u l) fun a b hab pG=>gP N u hab (by omega)
lemma tw (N:Subgroup G) (Eh:N≤lcs G 1) (u:ℕ→G) (k:ℕ):
    d7 N u k≤lcs G 1:=
  q9 N Eh fun a b _ _=>a8 (n:=0) (ZQ (u a)) (u b)
lemma aaH (N:Subgroup G) (Jk:lcs G 2≤N) (Eh:N≤lcs G 1) (u:ℕ→G)
    (k:ℕ):(d7 N u k).Normal:=
  ew (n:=1) (Jk.trans (kQ N u k)) (tw N Eh u k)
lemma DS (N:Subgroup G) {u v:ℕ→G} {k:ℕ} (h:∀ i<k,u i=v i):
    d7 N u k≤d7 N v k:=
  q9 N (kQ N v k) fun a b hab pG=>by
    rw[h a (by omega),h b pG]
    exact gP N v hab pG
lemma Mj (N:Subgroup G) {u v:ℕ→G} {k:ℕ} (h:∀ i<k,u i=v i):
    d7 N u k=d7 N v k:=
  le_antisymm (DS N h) (DS N fun i hi=> (h i hi).symm)
lemma zD (N:Subgroup G) {u:ℕ→G} {k:ℕ} (h:∀ a<k,⁅u a,u k⁆∈d7 N u k):
    d7 N u (k+1)≤d7 N u k:=by
 refine q9 N (kQ N u k) ?_
 intro a b hab pG
 by_cases hb:b<k
 · exact gP N u hab hb
 · rw[show b=k by omega]
   exact h a (by omega)
lemma xB (N:Subgroup G) {u:ℕ→G} {k:ℕ}
    (h:d7 N u k≠d7 N u (k+1)):∃ a<k,⁅u a,u k⁆∉d7 N u k:=by
 by_contra hc
 apply h
 refine le_antisymm (B5 N u (show k≤k+1 by omega)) (zD N ?_)
 intro a ha
 by_contra hn
 exact hc ⟨a,ha,hn⟩
lemma Q4 (N:Subgroup G) (v:ℕ→G) (t:ℕ):
    d7 N v t≤⁅ZA (v '' ZI t),ZA (v '' ZI t)⁆⊔N:=
  q9 N YA fun a b hab hbt=>
    ZL (Zv
      (ZD ⟨a,Y3.mpr (by omega),rfl⟩)
      (ZD ⟨b,Y3.mpr hbt,rfl⟩))
lemma rV (N:Subgroup G) {u:ℕ→G} {t:ℕ}
    (h:∀ k,1≤k→k+1≤t→d7 N u k≠d7 N u (k+1)):cW N u t:=by
 intro k hk rJ
 obtain ⟨j,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
 rw[XO]
 exact h j (by omega) rJ
lemma cW.tK {N:Subgroup G} {u:ℕ→G} {t:ℕ} (h:cW N u t) {k:ℕ}
    (hk:1≤k) (rJ:k+1≤t):d7 N u k≠d7 N u (k+1):=by
 have:=h (k+1) (by omega) rJ
 rw[XO]at this
 exact this
lemma Fh (N:Subgroup G) (u:ℕ→G):cW N u 0:=by
 intro k hk rJ
 omega
lemma qd {A B:Subgroup G} {z:G} (hB:z∈B) (hA:z∉A):A≠B:=by
 rintro rfl
 exact hA hB
lemma Q1 (N:Subgroup G) {u:ℕ→G} {x y:G} (e0:u 0=x) (e1:u 1=y)
    (A7:⁅x,y⁆∉N):cW N u 2:=by
 apply rV
 intro k hk rJ
 rw[show k=1 by omega]
 have hm:⁅u 0,u 1⁆∈d7 N u (1+1):=gP N u (by norm_num) (by norm_num)
 have h1:d7 N u 1≤N:=q9 N YI fun a b hab hb=>by
   exfalso
   omega
 rw[e0,e1]at hm
 exact qd hm fun h=>A7 (h1 h)
lemma Lm (N:Subgroup G) {u u':ℕ→G} {t a:ℕ} {v:G}
    (hu:cW N u t) (ha:a<t)
    (e1:∀ i<t,u' i=u i) (e2:u' t=v) (hv:⁅u a,v⁆∉d7 N u t):
    cW N u' (t+1):=by
 have hW:∀ k≤t,d7 N u' k=d7 N u k:= fun k hk=>
   Mj N fun i hi=>e1 i (by omega)
 apply rV
 intro k hk rJ
 rcases Xc k t with aeM | aeM
 · rw[hW k (by omega),hW (k+1) (by omega)]
   exact hu.tK hk (by omega)
 · rw[show k=t by omega,hW t YI]
   have hm:⁅u' a,u' t⁆∈d7 N u' (t+1):=gP N u' ha (by omega)
   rw[e1 a ha,e2]at hm
   exact qd hm hv
lemma GQ (N:Subgroup G) {u u':ℕ→G} {s:ℕ} {w y:G}
    (hu:cW N u (s+1))
    (hcw:∀ a<s,⁅u a,w⁆∈d7 N u (s+1))
    (e1:∀ i<s,u' i=u i) (e2:u' s=w) (e3:u' (s+1)=y)
    (FO:∃ a<s,⁅u a,w⁆∉d7 N u s) (Kz:⁅w,y⁆∉d7 N u (s+1)):
    cW N u' (s+1+1):=by
 have hW:∀ k≤ s,d7 N u' k=d7 N u k:= fun k hk=>
   Mj N fun i hi=>e1 i (by omega)
 have cT:d7 N u' (s+1)≤d7 N u (s+1):=by
  refine q9 N (kQ N u (s+1)) ?_
  intro a b hab hb
  by_cases Ml:b<s
  · rw[e1 a (by omega),e1 b Ml]
    exact gP N u hab (by omega)
  · rw[show b=s by omega,e1 a (by omega),e2]
    exact hcw a (by omega)
 apply rV
 intro k hk rJ
 by_cases CR:k<s
 · rw[hW k (by omega),hW (k+1) (by omega)]
   exact hu.tK hk (by omega)
 · by_cases k4:k=s
   · rw[k4]
     obtain ⟨a,ha,w8⟩:=FO
     have hm:⁅u' a,u' s⁆∈d7 N u' (s+1):=gP N u' ha (by omega)
     rw[e1 a ha,e2]at hm
     rw[hW s YI]
     exact qd hm w8
   · rw [show k=s+1 by omega]
     have hm:⁅u' s,u' (s+1)⁆∈d7 N u' (s+1+1):=
       gP N u' (by omega) (by omega)
     rw[e2,e3]at hm
     exact qd hm fun h=>Kz (cT h)
lemma z6 (N:Subgroup G) (hN:lcs G 2≤N) {H:Subgroup G} {u:ℕ→G} {t:ℕ}
    (ht:2≤t) (hu:cW N u t) (Ek:∀ i<t,u i∈H) {x y:G}
    (hx:x∈H) (hy:y∈H) (A7:⁅x,y⁆∉d7 N u t):
    ∃ u':ℕ→G,cW N u' (t+1)∧∀ i<t+1,u' i∈H:=by
 by_cases hc:∃ a<t,∃ v∈H,⁅u a,v⁆∉d7 N u t
 · obtain ⟨a,ha,v,hv,hav⟩:=hc
   refine ⟨fun i=>if i<t then u i else v,?_,?_⟩
   · refine Lm N (u':= fun i=>if i<t then u i else v) hu ha ?_ ?_ hav
     · intro i hi
       exact if_pos hi
     · show (if t<t then u t else v)=v
       exact if_neg (Ut t)
   · intro i hi
     show (if i<t then u i else v)∈H
     by_cases h:i<t
     · rw[if_pos h]
       exact Ek i h
     · rw[if_neg h]
       exact hv
 · have hc':∀ a<t,∀ v∈H,⁅u a,v⁆∈d7 N u t:= fun a ha v hv=>by
     by_contra hn
     exact hc ⟨a,ha,v,hv,hn⟩
   obtain ⟨s,rfl⟩:∃ s,t=s+1:=⟨t - 1,by omega⟩
   obtain ⟨a0,Qk,ab5⟩:=
     xB N (hu.tK (k:=s) (by omega) YI)
   have hw :∃ w∈H,(∃ a<s,⁅u a,w⁆∉d7 N u s)∧⁅w,y⁆∉d7 N u (s+1):=by
    by_cases pW:∃ a<s,⁅u a,x⁆∉d7 N u s
    · exact ⟨x,hx,pW,A7⟩
    · refine ⟨u s*x,H.mul_mem (Ek s (by omega)) hx,⟨a0,Qk,?_⟩,?_⟩
      · have hax:⁅u a0,x⁆∈d7 N u s:=by
          by_contra hn
          exact pW ⟨a0,Qk,hn⟩
        rw[x5 (hN.trans (kQ N u s)) hax]
        exact ab5
      · rw[z7 (hN.trans (kQ N u (s+1))) (hc' s (by omega) y hy)]
        exact A7
   obtain ⟨w,hwH,FO,Kz⟩:=hw
   refine ⟨fun i=>if i<s then u i else if i=s then w else y,?_,?_⟩
   · refine GQ N (u':= fun i=>if i<s then u i else if i=s then w else y)
       hu (fun a ha=>hc' a (by omega) w hwH) ?_ ?_ ?_ FO Kz
     · intro i hi
       exact if_pos hi
     · show (if s<s then u s else if s=s then w else y)=w
       rw[if_neg (Ut s),if_pos rfl]
     · show (if s+1<s then u (s+1) else if s+1=s then w else y)=y
       rw[if_neg (show ¬ (s+1<s) by omega),if_neg (show ¬ (s+1=s) by omega)]
   · intro i hi
     show (if i<s then u i else if i=s then w else y)∈H
     by_cases h1:i<s
     · rw[if_pos h1]
       exact Ek i (by omega)
     · rw [if_neg h1]
       by_cases h2:i=s
       · rw[if_pos h2]
         exact hwH
       · rw[if_neg h2]
         exact hy
lemma C8 (N M:Subgroup G) (Jk:lcs G 2≤N) (Eh:N≤lcs G 1)
    (hMN:∀ g m:G,m∈M→⁅g,m⁆∈N) (u:ℕ→G) (t:ℕ) (h:cW N u t)
    (ht:2≤t):∀ k<t,u k∉ZA (u '' ZI k)⊔M:=by
 intro k hk cO
 rcases Yl k with C7 | C7
 · subst C7
   have cT:ZA (u '' ZI 0)⊔M≤M:=by
    refine sup_le ?_ YI
    rw[ZE]
    rintro _ ⟨i,hi,rfl⟩
    exact absurd (Y3.mp hi) (Xt i)
   have h0:u 0∈M:= cT cO
   refine h.tK (k:=1) YI (by omega)
     (le_antisymm (B5 N u (show 1≤1+1 by omega)) (zD N ?_))
   intro a ha
   obtain rfl:a=0:=by omega
   exact kQ N u 1 (b7 (hMN (u 1) (u 0) h0))
 · haveI :=aaH N Jk Eh u k
   refine h.tK (k:=k) (by omega) (by omega)
     (le_antisymm (B5 N u (show k≤k+1 by omega)) (zD N ?_))
   intro a ha
   have cT:ZA (u '' ZI k)⊔M≤zn (d7 N u k) (u a):=by
    refine sup_le ?_ ?_
    · rw [ZE]
      rintro _ ⟨b,hb,rfl⟩
      rw[Xm,nJ]
      rcases UC a b with hab | hab | hab
      · exact gP N u hab (Y3.mp hb)
      · rw[hab,commutatorElement_self]
        exact (d7 N u k).one_mem
      · exact b7 (gP N u hab ha)
    · intro z hz
      exact nJ.mpr (kQ N u k (hMN (u a) z hz))
   exact nJ.mp (cT cO)
lemma O2 (a b k k':G):a*k*(b*k')=a*b*(b⁻¹*k*b⁻¹⁻¹*k'):=by
 group
lemma NA (a k:G):(a*k)⁻¹=a⁻¹*(a*k⁻¹*a⁻¹):=by
 group
def adi (K:Subgroup G) [hK:K.Normal] (x:G):Subgroup G where
  carrier :={g | ∃ e:ℤ,∃ k∈K,g=x^e *k}
  one_mem':=by
    show ∃ e:ℤ,∃ k∈K,(1:G)=x^e *k
    exact ⟨0,1,K.one_mem,by simp⟩
  mul_mem':=by
    rintro _ _ ⟨e,k,hk,rfl⟩ ⟨f,k',k4,rfl⟩
    show ∃ e':ℤ,∃ k''∈K,x^e *k*(x^f*k')=x^e'*k''
    refine ⟨e+f,(x^f)⁻¹*k*(x^f)⁻¹⁻¹*k',
      K.mul_mem (hK.conj_mem k hk _) k4,?_⟩
    rw[Ob]
    exact O2 _ _ _ _
  inv_mem':=by
    rintro _ ⟨e,k,hk,rfl⟩
    show ∃ e':ℤ,∃ k''∈K,(x^e *k)⁻¹=x^e'*k''
    refine ⟨-e,x^e *k⁻¹*(x^e)⁻¹,hK.conj_mem _ (K.inv_mem hk) _,?_⟩
    rw[zpow_neg]
    exact NA _ _
lemma Ij {K:Subgroup G} [K.Normal] {x g:G}:
    g∈adi K x↔∃ e:ℤ,∃ k∈K,g=x^e *k:=Vt
lemma zQ {K:Subgroup G} [K.Normal] {x:G} {p:ℕ} (hp:0<p)
    (hx:x^p∈K) {g:G} (hg:g∈K⊔YY x):
    ∃ e:ℕ,e<p∧∃ k∈K,g=x^e *k:=by
 have cT:K⊔YY x≤adi K x:=by
  refine sup_le (fun k hk=>Ij.mpr ⟨0,k,hk,by simp⟩) ?_
  rw[Uw]
  exact Ij.mpr ⟨1,1,K.one_mem,by simp⟩
 obtain ⟨e,k,hk,rfl⟩:=Ij.mp (cT hg)
 have hp':(0:ℤ)<p:=by exact_mod_cast hp
 obtain ⟨r,hr⟩:=Int.eq_ofNat_of_zero_le (Ot e hp'.ne')
 have hrp:r<p:=by
  have:= ON e hp'
  rw[hr]at this
  exact_mod_cast this
 refine ⟨r,hrp,(x^p)^(e/(p:ℤ))*k,K.mul_mem (Oc hx _) hk,?_⟩
 have he:e=(r :ℤ)+(p:ℤ)*(e/(p:ℤ)):=by
  rw[← hr]
  have:=Int.emod_add_mul_ediv e (p:ℤ)
  linarith
 calc x^e *k=x^((r :ℤ)+(p:ℤ)*(e/(p:ℤ)))*k:=by rw[← he]
   _ =x^r*((x^p)^(e/(p:ℤ))*k):=by
     rw[Ob,Ty,Wr,Wr,UB]
variable [Finite G]
lemma s6 {K:Subgroup G} [K.Normal] {x:G} {p:ℕ} (hp:0<p)
    (hx:x^p∈K):ZB (K⊔YY x:Subgroup G)≤p*ZB K:=by
 have cO:∀ q:Fin p×K,x^(q.1:ℕ)*(q.2:G)∈K⊔YY x:=
   fun q=>mul_mem (pow_mem (ZO (Xn x)) _)
     (ZL q.2.2)
 let f:Fin p×K→(K⊔YY x:Subgroup G):= fun q=> ⟨_,cO q⟩
 have hf:Zu f:=by
  rintro ⟨g,hg⟩
  obtain ⟨e,he,k,hk,rfl⟩:=zQ hp hx hg
  exact ⟨(⟨e,he⟩,⟨k,hk⟩),rfl⟩
 have h:=YV f hf
 rwa[W2,(YD:ZB (Fin p)=Zy (Fin p)),
   Z4]at h
variable {p n:ℕ}
lemma C9 (hp:p.Prime) (hG:ZB G=p^n) {K L:Subgroup G} (cT:K≤L)
    (d6:K≠L):p*ZB K≤ZB L:=by
 have h2:ZB L∣p^n:=by
  rw[← hG]
  exact YH L
 have h1:ZB K∣ZB L:=W0 cT
 obtain ⟨b, -,hb⟩:=(Yr hp).mp h2
 obtain ⟨a, -,ha⟩:=(Yr hp).mp (h1.trans h2)
 have hab:a≤b:=by
  rw[ha,hb]at h1
  exact (WS hp.one_lt).mp h1
 have afV:a≠b:=by
  rintro rfl
  exact d6 (YZ cT (by rw[ha,hb]))
 rw[ha,hb, ← Vh]
 exact Zk hp.pos (by omega)
lemma sW (hp:0<p) {M:Subgroup G} (hM2:lcs G 1≤M)
    (Mc:∀ g:G,g^p∈M) (x:ℕ→G):
    ∀ j,ZB (ZA (x '' ZI j)⊔M:Subgroup G)≤p^j*ZB M:=by
 intro j
 induction j with
 | zero=>
   have cT:ZA (x '' ZI 0)⊔M≤M:=by
    refine sup_le ?_ YI
    rw[ZE]
    rintro _ ⟨i,hi,rfl⟩
    exact absurd (Y3.mp hi) (Xt i)
   rw[XC,Ws]
   exact YK cT
 | succ j ih=>
   have:(ZA (x '' ZI j)⊔M).Normal:=
     r7 (hM2.trans YA)
   have cT:ZA (x '' ZI (j+1))⊔M≤
       (ZA (x '' ZI j)⊔M)⊔YY (x j):=by
    refine sup_le ?_ (YA.trans Wq)
    rw[ZE]
    rintro _ ⟨i,hi,rfl⟩
    have gJ:i<j+1:=Y3.mp hi
    by_cases hij:i<j
    · exact ZL (ZL
        (ZD ⟨i,Y3.mpr hij,rfl⟩))
    · rw[show i=j by omega]
      exact ZO (Xn (x j))
   have h1:=YK cT
   have h2:=s6 (K:=ZA (x '' ZI j)⊔M) hp
     (ZO (Mc (x j)))
   have h3:p*ZB (ZA (x '' ZI j)⊔M:Subgroup G)≤
       p*(p^j*ZB M):=Zt YI ih
   have e:p*(p^j*ZB M)=p^(j+1)*ZB M:=by
    rw[Xq]
    ring
   rw[← e]
   exact h1.trans (h2.trans h3)
lemma tL (hp:p.Prime) (hG:ZB G=p^n) (M:Subgroup G) {v:ℕ→G}:
    ∀ t,(∀ k<t,v k∉ZA (v '' ZI k)⊔M)→
      p^t *ZB M≤ZB (ZA (v '' ZI t)⊔M:Subgroup G):=by
 intro t
 induction t with
 | zero=>
   intro _
   rw[XC,Ws]
   exact YK YA
 | succ t ih=>
   intro jw
   have h1:=ih fun k hk=>jw k (by omega)
   have cT:ZA (v '' ZI t)⊔M≤ZA (v '' ZI (t+1))⊔M:=
     sup_le_sup_right (ZW
       (TI (Set.Iio_subset_Iio (Xd t)))) M
   have d6:ZA (v '' ZI t)⊔M≠
       ZA (v '' ZI (t+1))⊔M:=by
    intro h
    apply jw t (Xh t)
    rw[h]
    exact ZL
      (ZD ⟨t,Y3.mpr (Xh t),rfl⟩)
   have h2:=C9 hp hG cT d6
   have h3:p*(p^t *ZB M)≤
       p*ZB (ZA (v '' ZI t)⊔M:Subgroup G):=Zt YI h1
   have e:p*(p^t *ZB M)=p^(t+1)*ZB M:=by
    rw[Xq]
    ring
   rw[← e]
   exact h3.trans h2
lemma Jn (hp:p.Prime) (hG:ZB G=p^n) {M:Subgroup G}
    (hM2:lcs G 1≤M) (Mc:∀ g:G,g^p∈M) (x:ℕ→G) (s:ℕ) {v:ℕ→G} {t:ℕ}
    (jw:∀ k<t,v k∉ZA (v '' ZI k)⊔M)
    (hvH:∀ i<t,v i∈ZA (x '' ZI s)):t≤ s:=by
 have h1:=tL hp hG M t jw
 have h2:ZB (ZA (v '' ZI t)⊔M:Subgroup G)≤
     ZB (ZA (x '' ZI s)⊔M:Subgroup G):=by
  refine YK (sup_le ?_ YA)
  rw[ZE]
  rintro _ ⟨i,hi,rfl⟩
  exact ZL (hvH i (Y3.mp hi))
 have h3:=sW hp.pos hM2 Mc x s
 have hc:0<ZB M:=XJ
 by_contra hts
 have h4:p^(s+1)≤p^t:=Zk hp.pos (by omega)
 have h6:0<p^s:=Y7 hp.pos s
 rw[Xq]at h4
 have h7:p^s*p*ZB M≤p^t *ZB M:=Zt h4 YI
 have h8:p^s*2*ZB M≤p^s*p*ZB M:=
   Zt (Zt YI hp.two_le) YI
 have h9:0<p^s*ZB M:=Nat.mul_pos h6 hc
 linarith
lemma JN (hp:p.Prime) (hG:ZB G=p^n) (N:Subgroup G) {u:ℕ→G}
    {t:ℕ} (hu:cW N u t):
    ∀ k,1≤k→k≤t→p^(k - 1)*ZB N≤ZB (d7 N u k):=by
 intro k
 induction k with
 | zero=>intro hk _; omega
 | succ j ih=>
   intro _ rJ
   rcases Yl j with hj | hj
   · subst hj
     rw[show 0+1 - 1=0 by omega,XC,Ws]
     exact YK (kQ N u 1)
   · obtain ⟨i,rfl⟩:∃ i,j=i+1:=⟨j - 1,by omega⟩
     have h1:=ih (by omega) (by omega)
     rw[show i+1 - 1=i by omega]at h1
     have h2:=C9 hp hG (B5 N u (show i+1≤ i+1+1 by omega))
       (hu.tK (k:=i+1) (by omega) rJ)
     rw[show i+1+1 - 1=i+1 by omega,Vh]
     have h3:p*(p^i*ZB N)≤p*ZB (d7 N u (i+1)):=
       Zt YI h1
     rw[UB]
     exact h3.trans h2
omit [Finite G] in
lemma nS {N H W:Subgroup G} (dC:lcs G 1≤⁅H,H⁆⊔N) (hNW:N≤W)
    (hW:¬ lcs G 1≤W):∃ x∈H,∃ y∈H,⁅x,y⁆∉W:=by
 by_contra hc
 apply hW
 refine dC.trans (sup_le ?_ hNW)
 rw[YC]
 intro x hx y hy
 by_contra hn
 exact hc ⟨x,hx,y,hy,hn⟩
lemma Md (hp:p.Prime) (hG:ZB G=p^n) (N M:Subgroup G)
    (Jk:lcs G 2≤N) (Eh:N≤lcs G 1) (hM2:lcs G 1≤M) (Mc:∀ g:G,g^p∈M)
    (hMN:∀ g m:G,m∈M→⁅g,m⁆∈N) (s:ℕ) (x:ℕ→G)
    (dC:lcs G 1≤
      ⁅ZA (x '' ZI s),ZA (x '' ZI s)⁆⊔N)
    (oD:∀ t<s,∀ v:ℕ→G,(∀ i<t,v i∈ZA (x '' ZI s))→
      ¬ lcs G 1≤⁅ZA (v '' ZI t),ZA (v '' ZI t)⁆⊔N):
    ∃ u:ℕ→G,(∀ i<s,u i∈ZA (x '' ZI s))∧
      cW N u s∧d7 N u s=lcs G 1∧
      (∀ k<s,u k∉ZA (u '' ZI k)⊔M)∧
      ZA (u '' ZI s)⊔M=ZA (x '' ZI s)⊔M∧
      (∀ k,1≤k→k≤ s→p^(k - 1)*ZB N≤ZB (d7 N u k)):=by
 have Nu:s≤1→
     ⁅ZA (x '' ZI s),ZA (x '' ZI s)⁆≤N:=by
  intro hs1
  have:=ew (n:=1) Jk Eh
  apply jd
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  have gJ:i<s:=Y3.mp hi
  have m_:j<s:=Y3.mp hj
  obtain rfl:i=0:=by omega
  obtain rfl:j=0:=by omega
  rw[commutatorElement_self]
  exact N.one_mem
 rcases (show s=0∨s=1∨2≤ s by omega) with hs | hs | hs
 · subst hs
   refine ⟨x,fun i hi=>absurd hi (Xt i),Fh N x,?_,
     fun k hk=>absurd hk (Xt k),rfl,fun k hk CR=>absurd CR (by omega)⟩
   exact le_antisymm (tw N Eh x 0)
     (dC.trans (sup_le ((Nu (by omega)).trans (kQ N x 0)) (kQ N x 0)))
 · subst hs
   exfalso
   exact oD 0 (by omega) x (fun i hi=>absurd hi (Xt i))
     ((dC.trans (sup_le (Nu YI) YI)).trans YA)
 · have stepA:∀ j,j+2≤ s→∃ u:ℕ→G,cW N u (j+2)∧
       ∀ i<j+2,u i∈ZA (x '' ZI s):=by
     intro j
     induction j with
     | zero =>
       intro bR
       have h0:¬ lcs G 1≤N:= fun h=>
         oD 0 (by omega) x (fun i hi=>absurd hi (Xt i)) (h.trans YA)
       obtain ⟨a,ha,b,hb,hab⟩:=nS dC YI h0
       refine ⟨fun i=>if i=0 then a else b,?_,?_⟩
       · refine Q1 N (u:= fun i=>if i=0 then a else b) ?_ ?_ hab
         · show (if (0:ℕ)=0 then a else b)=a
           exact if_pos rfl
         · show (if (1:ℕ)=0 then a else b)=b
           exact if_neg (by norm_num)
       · intro i hi
         show (if i=0 then a else b)∈ZA (x '' ZI s)
         by_cases h:i=0
         · rw[if_pos h]
           exact ha
         · rw[if_neg h]
           exact hb
     | succ j ih=>
       intro bR
       obtain ⟨u,hu,Ek⟩:=ih (by omega)
       have hnc:¬ lcs G 1≤d7 N u (j+2):= fun h=>
         oD (j+2) (by omega) u Ek (h.trans (Q4 N u (j+2)))
       obtain ⟨a,ha,b,hb,hab⟩:=nS dC (kQ N u _) hnc
       obtain ⟨u',o6,acI⟩:=z6 N Jk (by omega) hu Ek ha hb hab
       rw[show j+1+2=j+2+1 by omega]
       exact ⟨u',o6,acI⟩
   obtain ⟨u,hu,Ek⟩:=stepA (s - 2) (by omega)
   rw[show s - 2+2=s by omega]at hu Ek
   have Gq:lcs G 1≤d7 N u s:=by
    by_contra hc
    obtain ⟨a,ha,b,hb,hab⟩:=nS dC (kQ N u s) hc
    obtain ⟨u',o6,acI⟩:=z6 N Jk (by omega) hu Ek ha hb hab
    have:=Jn hp hG hM2 Mc x s
      (C8 N M Jk Eh hMN u' (s+1) o6 (by omega)) acI
    omega
   have jw:=C8 N M Jk Eh hMN u s hu (by omega)
   refine ⟨u,Ek,hu,le_antisymm (tw N Eh u s) Gq,jw,?_,
     JN hp hG N hu⟩
   have cT:ZA (u '' ZI s)⊔M≤ZA (x '' ZI s)⊔M:=by
    refine sup_le ?_ YA
    rw[ZE]
    rintro _ ⟨i,hi,rfl⟩
    exact ZL (Ek i (Y3.mp hi))
   refine YZ cT ?_
   exact (sW hp.pos hM2 Mc x s).trans (tL hp hG M s jw)
end CoreFlag
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section CommForm
variable {G:Type u} [Group G]
abbrev bZ (p:ℕ) (G:Type u) [Group G]:Subgroup G:=
  ZA (ZF (fun g:G=>g^p))⊔commutator G
abbrev pN (p:ℕ) (G:Type u) [Group G]:Subgroup G:=
  lcs G 2⊔ZA (ZF (fun g:lcs G 1=> (g:G)^p))
lemma dG:commutator G=lcs G 1:=by
 rw[Wa]
 rfl
lemma cI (x y:G):⁅x,y⁆∈lcs G 1:=
  a8 (n:=0) (ZQ x) y
lemma dQ (p:ℕ):lcs G 2≤pN p G:=Wq
lemma j9 (p:ℕ):pN p G≤lcs G 1:=by
 refine sup_le (a9 (by norm_num)) ?_
 rw[ZE]
 rintro _ ⟨g,rfl⟩
 exact X4 _ g.2 p
lemma uq (p:ℕ):(pN p G).Normal:=
  ew (n:=1) (dQ p) (j9 p)
lemma Az (g y:G) (n:ℕ):⁅g^n,y⁆*(⁅g,y⁆^n)⁻¹∈lcs G 2:=by
 induction n with
 | zero=>simp
 | succ n ih=>
   have hc:⁅g,⁅g^n,y⁆⁆∈lcs G 2:=
     bD (n:=1) g (cI _ _)
   have e:⁅g^(n+1),y⁆*(⁅g,y⁆^(n+1))⁻¹=
       ⁅g,⁅g^n,y⁆⁆*(⁅g^n,y⁆*(⁅g,y⁆^n)⁻¹):=by
    rw[Vh g n,g6,Xq]
    group
   rw[e]
   exact Yw _ hc ih
lemma w_ (p:ℕ) (g y:G):⁅g^p,y⁆∈pN p G:=by
 have h1:=dQ p (Az g y p)
 have h2:⁅g,y⁆^p∈pN p G:=by
  refine (YA:_≤pN p G) (ZD ?_)
  exact ⟨⟨⁅g,y⁆,cI g y⟩,rfl⟩
 have e:⁅g^p,y⁆=⁅g^p,y⁆*(⁅g,y⁆^p)⁻¹*⁅g,y⁆^p:=by group
 rw[e]
 exact Yw _ h1 h2
lemma pD (p:ℕ) {φ:G} (hφ:φ∈bZ p G) (y:G):⁅φ,y⁆∈pN p G:=by
 haveI:=uq (G:=G) p
 suffices h:bZ p G≤zn (pN p G) y from b7 (h hφ)
 refine sup_le ?_ ?_
 · rw[ZE]
   rintro _ ⟨g,rfl⟩
   exact b7 (w_ p g y)
 · intro c hc
   rw[dG]at hc
   exact dQ p (bD (n:=1) y hc)
lemma xG (p:ℕ) (x x' y:G)
    (h:x'*x⁻¹∈ZA (ZF (fun g:G=>g^p))⊔commutator G):
    ⁅x',y⁆*⁅x,y⁆⁻¹∈
      lcs G 2⊔ZA (ZF (fun g:lcs G 1=> (g:G)^p)):=by
  haveI:=uq (G:=G) p
  obtain ⟨φ,hφ,rfl⟩:∃ φ∈bZ p G,x'=φ*x:=⟨x'*x⁻¹,h,by group⟩
  have h1:⁅φ,⁅x,y⁆⁆∈pN p G:=
    dQ p (bD (n:=1) φ (cI _ _))
  have h2:⁅x,y⁆*⁅φ,y⁆*⁅x,y⁆⁻¹∈pN p G:=
    (uq (G:=G) p).conj_mem _ (pD p hφ y) _
  have e:⁅φ*x,y⁆*⁅x,y⁆⁻¹=⁅φ,⁅x,y⁆⁆*(⁅x,y⁆*⁅φ,y⁆*⁅x,y⁆⁻¹):=by
   rw[g6]
   group
  rw[e]
  exact Yw _ h1 h2
lemma FI (p:ℕ) (x y y':G)
    (h:y'*y⁻¹∈ZA (ZF (fun g:G=>g^p))⊔commutator G):
    ⁅x,y'⁆*⁅x,y⁆⁻¹∈
      lcs G 2⊔ZA (ZF (fun g:lcs G 1=> (g:G)^p)):=by
  have hu:=xG p y y' x h
  have e:⁅x,y'⁆*⁅x,y⁆⁻¹=⁅y',x⁆⁻¹*(⁅y',x⁆*⁅y,x⁆⁻¹)⁻¹*⁅y',x⁆⁻¹⁻¹:=by
   rw[← commutatorElement_inv y' x, ← commutatorElement_inv y x]
   group
  rw[e]
  exact (uq (G:=G) p).conj_mem _ (Pd _ hu) _
lemma Fd (p:ℕ) (x x' y:G):
    ⁅x *x',y⁆*(⁅x,y⁆*⁅x',y⁆)⁻¹∈
      lcs G 2⊔ZA (ZF (fun g:lcs G 1=> (g:G)^p)):=by
  have h1:⁅x,⁅x',y⁆⁆∈lcs G 2:=
    bD (n:=1) x (cI _ _)
  have h2:⁅⁅x',y⁆,⁅x,y⁆⁆∈lcs G 2:=
    a8 (n:=1) (cI _ _) _
  have e:⁅x*x',y⁆*(⁅x,y⁆*⁅x',y⁆)⁻¹=⁅x,⁅x',y⁆⁆*⁅⁅x',y⁆,⁅x,y⁆⁆:=by
   rw[g6]
   simp only[commutatorElement_def]
   group
  rw[e]
  exact dQ p (Yw _ h1 h2)
lemma DQ (p:ℕ) (x y y':G):
    ⁅x,y *y'⁆*(⁅x,y⁆*⁅x,y'⁆)⁻¹∈
      lcs G 2⊔ZA (ZF (fun g:lcs G 1=> (g:G)^p)):=by
  have h1:⁅y,⁅x,y'⁆⁆∈lcs G 2:=
    bD (n:=1) y (cI _ _)
  have e:⁅x,y *y'⁆*(⁅x,y⁆*⁅x,y'⁆)⁻¹=
      ⁅x,y⁆*⁅y,⁅x,y'⁆⁆*⁅x,y⁆⁻¹:=by
   rw[jW]
   group
  rw[e]
  exact (uq (G:=G) p).conj_mem _ (dQ p h1) _
lemma MQ (p:ℕ):
    lcs G 1≤ZA (ZF (fun xy:G×G=> ⁅xy.1,xy.2⁆))⊔
      (lcs G 2⊔ZA (ZF (fun g:lcs G 1=> (g:G)^p))):=by
  show ⁅lcs G 0,⊤⁆≤_
  rw[YC]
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
     rw[Wa]
     exact Zv (ZQ g) (ZQ n))
    have e:g*n*g⁻¹=⁅g,n⁆*n:=by
     rw[commutatorElement_def]
     group
    rw[e]
    exact H.mul_mem hc hn⟩
lemma Dr {M:Subgroup G} [M.Normal] (hM:IsCoatom M) (x:G⧸M):
    x =1∨YY x =⊤:=by
 obtain ⟨g,rfl⟩:=Z1 x
 obtain ⟨K,hK⟩:∃ K:Subgroup G,
     K=Subgroup.comap (ZG M) (YY (g:G⧸M)):=⟨_,rfl⟩
 have hMK:M≤K:=by
  intro m hm
  rw[hK,Zd,Yh,(Yb m).mpr hm]
  exact Ym _
 have Qu:g∈K:=by
  rw[hK,Zd,Yh]
  exact Xn _
 rcases eq_or_lt_of_le hMK with h | h
 · left
   rw[Yb,h]
   exact Qu
 · right
   have hKt:=hM.2 K h
   rw[Yn]
   intro y _
   obtain ⟨y,rfl⟩:=Z1 y
   have hy:y∈K:=by
    rw[hKt]
    exact ZQ y
   rw[hK,Zd,Yh]at hy
   exact hy
lemma f8 (p:ℕ) (y:G):y^p∈bZ p G:=
  ZL (ZD ⟨y,rfl⟩)
abbrev abH (G:Type u) [Group G]:Subgroup (Abelianization G):=
  (frattini G).map ZH
abbrev jr (G:Type u) [Group G]:Type u:=Abelianization G⧸abH G
def dN (G:Type u) [Group G]:G→*jr G:=
  (ZG (abH G)).comp ZH
lemma kv:Zu (dN G):=by
 intro x
 obtain ⟨a,rfl⟩:=Z1 x
 obtain ⟨g,hg⟩:=Z1 (a:G⧸commutator G)
 refine ⟨g,?_⟩
 rw[← hg]
 rfl
end BurnsideGeneral
section Burnside
variable {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Group G] [Finite G]
lemma Nh (hG:IsPGroup p G) {M:Subgroup G} (hM:IsCoatom M):M.Normal:=by
 have:=hG.isNilpotent
 exact RJ M Group.normalizerCondition_of_isNilpotent hM
lemma LH (hG:IsPGroup p G) {M:Subgroup G} (hM:IsCoatom M):
    bZ p G≤M:=by
 have:=Nh hG hM
 have hQ:IsPGroup p (G⧸M):=hG.to_quotient M
 have hnt:ZB (G⧸M)≠1:=by
  intro h1
  apply hM.1
  rw[← Subgroup.index_eq_one]
  exact h1
 have wO:p∣ZB (G⧸M):=hQ.card_eq_or_dvd.resolve_left hnt
 obtain ⟨x,hx⟩:=exists_prime_orderOf_dvd_card' p wO
 have Mz:x≠1:=by
  intro h
  rw[h,orderOf_one]at hx
  exact hp.out.one_lt.ne hx
 have hxt:YY x =⊤:=(Dr hM x).resolve_left Mz
 have cZ:ZB (G⧸M)=p:=by
  rw[← hx, ← Oj,hxt,Yq]
 have wC:∀ a b:G⧸M,a*b=b*a:=by
  intro a b
  have ha:a∈YY x:=by
   rw[hxt]
   exact ZQ a
  have hb:b∈YY x:=by
   rw[hxt]
   exact ZQ b
  obtain ⟨i,rfl⟩:=Vz.mp ha
  obtain ⟨j,rfl⟩:=Vz.mp hb
  exact (Commute.zpow_zpow_self x i j).eq
 refine sup_le ?_ ?_
 · rw[ZE]
   rintro _ ⟨g,rfl⟩
   rw[Xm, ← Yb,VE, ← cZ]
   exact Tz
 · rw[Wa,YC]
   intro a _ b _
   have e:=Yd (ZG M) a b
   simp only[Yh]at e
   rw[← Yb,e,commutatorElement_eq_one_iff_mul_comm]
   exact wC _ _
lemma Bp {g:G} (hg:g∉bZ p G):
    ∃ H:Subgroup G,IsCoatom H∧g∉H:=by
 have:Finite (Subgroup G):=
   YM (fun H:Subgroup G=> (H:Set G)) WR
 obtain ⟨H,⟨hPH,hgH⟩,B8⟩:=(wellFounded_gt (α:=Subgroup G)).has_min
   {H:Subgroup G | bZ p G≤H∧g∉H} ⟨bZ p G,YI,hg⟩
 have key:∀ K:Subgroup G,H<K→ g∈K:=by
  intro K hK
  by_contra Qu
  exact B8 K ⟨hPH.trans hK.le,Qu⟩ hK
 have:H.Normal:= o8 (YA.trans hPH)
 refine ⟨H,⟨fun h=>hgH (by rw[h]; exact ZQ g),fun K hK=>?_⟩,hgH⟩
 rw[Yn]
 intro y _
 by_cases hyH:y∈H
 · exact hK.le hyH
 · have f9:H<H⊔YY y:=by
     refine lt_of_le_of_ne Wq (fun h=>hyH ?_)
     rw[h]
     exact ZO (Xn y)
   have hgs:=key _ f9
   rw[Subgroup.mem_sup_of_normal_left]at hgs
   obtain ⟨h,hh,z,hz,hhz⟩:=hgs
   obtain ⟨k,rfl⟩:=Vz.mp hz
   have Qu:=key K hK
   by_cases hpk:(p:ℤ)∣k
   · exfalso
     obtain ⟨m,rfl⟩:=hpk
     apply hgH
     rw[← hhz]
     refine H.mul_mem hh (hPH ?_)
     rw[Ty,Wr]
     exact PN _ (f8 p y) m
   · have hyk:y^k∈K:=by
       have e:y^k=h⁻¹*g:=by
        rw[← hhz]
        group
       rw[e]
       exact K.mul_mem (K.inv_mem (hK.le hh)) Qu
     have hyp:y^(p:ℤ)∈K:=by
      rw[Wr]
      exact hK.le (hPH (f8 p y))
     have acn:Int.gcd k (p:ℤ)=1:=by
      have hnd:¬ p∣k.natAbs:= fun h'=>hpk (Int.ofNat_dvd_left.mpr h')
      have hc:Nat.Coprime p k.natAbs:=(Tn hp.out).mpr hnd
      exact hc.symm
     have e:y=(y^k)^(Int.gcdA k (p:ℤ))*(y^(p:ℤ))^(Int.gcdB k (p:ℤ)):=by
      rw[← Ty, ← Ty, ← Ob, ← Int.gcd_eq_gcd_ab,acn,PO,zpow_one]
     rw[e]
     exact K.mul_mem (K.zpow_mem hyk _) (K.zpow_mem hyp _)
lemma eD (hG:IsPGroup p G):frattini G=bZ p G:=by
 apply le_antisymm
 · intro g hg
   by_contra hgn
   obtain ⟨H,hH,hgH⟩:=Bp hgn
   exact hgH (frattini_le_coatom hH hg)
 · show bZ p G≤ ⨅ a∈{H:Subgroup G | IsCoatom H},a
   exact le_iInf₂ fun M hM=>LH hG hM
lemma Ka (hG:IsPGroup p G):(dN G).ker= frattini G:=by
 have hc:commutator G≤frattini G:=by
  rw[eD hG]
  exact YA
 rw [dN, ← Rk,Yc,UN,
   X6,sup_eq_left.mpr hc]
lemma e8 {s:Set G}
    (h:ZA s⊔frattini G=⊤):ZA s=⊤:=by
 have:Finite (Subgroup G):=
   YM (fun H:Subgroup G=> (H:Set G)) WR
 exact frattini_nongenerating h
lemma lK (hG:IsPGroup p G):
    ZB (G⧸frattini G)=p^ZP G:=by
 classical
 have:NeZero p:=⟨hp.out.ne_zero⟩
 have kD:=Ka hG
 have hpow:∀ x:Additive (jr G),p•x =0:=by
  intro x
  obtain ⟨g,hg⟩:=kv (ZK x)
  have h1:ZK x^p=1:=by
   rw[← hg, ← map_pow, ← Zm,kD,eD hG]
   exact f8 p g
  show ZC (ZK x^p)=ZC 1
  rw[h1]
 have:Module (ZMod p) (Additive (jr G)):=Vi hpow
 have:Finite (jr G):=Zl (dN G) kv
 have:Finite (Additive (jr G)):=inferInstance
 have:Module.Free (ZMod p) (Additive (jr G)):=
   Tu (ZMod p) (Additive (jr G))
 have:Yv (ZMod p) (Additive (jr G)):=inferInstance
 have ad0:ZB (G⧸frattini G)=ZB (Additive (jr G)):=by
  have e:=Z9
    (Xw (dN G) kv).toEquiv
  rw[kD]at e
  exact e
 have cZ:ZB (Additive (jr G))=
     p^WU (ZMod p) (Additive (jr G)):=by
  rw[YO (K:=ZMod p) (V:=Additive (jr G)),Xf]
 rw[ad0,cZ]
 congr 1
 apply le_antisymm
 ·
   obtain ⟨S,hSc,hS⟩:=Sj G
   let T:Finset (Additive (jr G)):=S.image (fun g=>ZC (dN G g))
   have o3 : ZS (ZMod p) (T:Set (Additive (jr G)))=⊤:=by
    rw[Submodule.eq_top_iff']
    intro v
    obtain ⟨g,hg⟩:=kv (ZK v)
    let K : Subgroup G:=
      { carrier :={x | ZC (dN G x)∈
          ZS (ZMod p) (T:Set (Additive (jr G)))}
        mul_mem':= fun {a b} ha hb=>by
          show ZC (dN G (a*b))∈
            ZS (ZMod p) (T:Set (Additive (jr G)))
          rw[YN,ofMul_mul]
          exact R8 _ ha hb
        one_mem':=by
          show ZC (dN G 1)∈
            ZS (ZMod p) (T:Set (Additive (jr G)))
          rw[WO,ofMul_one]
          exact XV _
        inv_mem':= fun {a} ha=>by
          show ZC (dN G a⁻¹)∈
            ZS (ZMod p) (T:Set (Additive (jr G)))
          rw[WA,ofMul_inv]
          exact R9 _ ha }
    have hK:ZA (S:Set G)≤K:=by
     rw[ZE]
     intro x hx
     exact Z3 (Yt.mpr
       (UF (fun g:G=>ZC (dN G g)) hx))
    have Qu:g∈K:=hK (by rw[hS]; exact ZQ g)
    have hv:v=ZC (dN G g):=by rw[hg,ofMul_toMul]
    rw[hv]
    exact Qu
   have h1:(T:Set (Additive (jr G))).finrank (ZMod p)≤T.card:=
     finrank_span_finset_le_card T
   unfold Set.finrank at h1
   rw[o3,TV]at h1
   exact h1.trans (Uz.trans hSc.le)
 ·
   let b:=Module.finBasis (ZMod p) (Additive (jr G))
   choose lift hlift using fun i=>kv (G:=G) (ZK (b i))
   let S:Finset G:=Zb.image lift
   have d5 :ZA (S:Set G)=⊤:=by
    apply e8
    rw[Yn]
    intro x _
    let W :Submodule (ZMod p) (Additive (jr G)):=
      { carrier :={v | ∃ y∈ZA (S:Set G)⊔frattini G,
          ZC (dN G y)=v}
        add_mem':=by
          rintro _ _ ⟨y1,h1,rfl⟩ ⟨y2,h2,rfl⟩
          exact ⟨y1*y2,Yw _ h1 h2,by rw[YN,ofMul_mul]⟩
        zero_mem':=⟨1,Ym _,by rw[WO,ofMul_one]⟩
        smul_mem':=by
          rintro c _ ⟨y,hy,rfl⟩
          refine ⟨y^c.val,X4 _ hy _,?_⟩
          conv_rhs=>rw[← PS c]
          rw[Uk,map_pow,ofMul_pow] }
    have hW:(⊤:Submodule (ZMod p) (Additive (jr G)))≤W:=by
     rw[← b.span_eq,YJ]
     rintro _ ⟨i,rfl⟩
     show ∃ y∈ZA (S:Set G)⊔frattini G,
       ZC (dN G y)=b i
     refine ⟨lift i,ZL (ZD ?_),?_⟩
     · exact Yt.mpr (UF lift (Ze i))
     · rw[hlift i,ofMul_toMul]
    have cO:∃ y∈ZA (S:Set G)⊔frattini G,
        ZC (dN G y)=ZC (dN G x):=
      hW (XE (x:=ZC (dN G x)))
    obtain ⟨y,hy,hyx⟩:= cO
    have aeR:dN G y=dN G x:=ZC.injective hyx
    have hk:y⁻¹*x∈(dN G).ker :=by
     rw[Zm,YN,WA,aeR,Od]
    rw[kD]at hk
    have e:x =y *(y⁻¹*x):=by group
    rw[e]
    exact Yw _ hy (ZO hk)
   calc Group.rank G≤S.card:=Group.rank_le d5
     _≤ (Zb :Finset (Fin (WU (ZMod p)
           (Additive (jr G))))).card:=Uz
     _=_:=by rw[Y9,Z4]
lemma oT (hG:IsPGroup p G):
    ZB (G⧸bZ p G)=p^ZP G:=by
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
  | n+1,f=>f 0*sprod n (fun i=>f i.succ)
lemma Me (K:Subgroup D):∀ (n:ℕ) (f:Fin n→D),(∀ i,f i∈K)→sprod n f∈K
  | 0,_,_=>by
    show (1:D)∈K
    exact K.one_mem
  | n+1,f,h=>by
    show f 0*sprod n (fun i=>f i.succ)∈K
    exact K.mul_mem (h 0) (Me K n _ (fun i=>h i.succ))
lemma Mb {E:Type v} [Group E] (φ:D→*E):∀ (n:ℕ) (f:Fin n→D),
    φ (sprod n f)=sprod n (fun i=>φ (f i))
  | 0,_=>by
    show φ 1=1
    exact WO φ
  | n+1,f=>by
    show φ (f 0*sprod n (fun i=>f i.succ))=φ (f 0)*sprod n (fun i=>φ (f i.succ))
    rw[YN,Mb φ n]
def gQ {n:ℕ} (X:Fin n→D) (e:Fin n→ℕ):D:=sprod n (fun t=>X t^e t)
lemma aag {E:Type v} [Group E] (φ:D→*E) {n:ℕ} (X:Fin n→D) (e:Fin n→ℕ):
    φ (gQ X e)=gQ (fun t=>φ (X t)) e:=by
  unfold gQ
  rw[Mb]
  simp only[map_pow]
lemma wM {n:ℕ} (X:Fin n→D) (e:Fin n→ℕ) (T:Set (Fin n))
    (h:∀ t,e t≠0→t∈T):gQ X e∈ZA (X '' T):=by
 unfold gQ
 apply Me
 intro t
 show X t^e t∈_
 by_cases ht:e t=0
 · rw[ht,XC]
   exact one_mem _
 · have cO:X t∈ZA (X '' T):=ZD ⟨t,h t ht,rfl⟩
   exact pow_mem cO _
lemma yQ:∀ (n:ℕ) (f:Fin n→D),(∀ i,f i=1)→sprod n f=1
  | 0,_,_=>rfl
  | n+1,f,h=>by
    show f 0*sprod n (fun i=>f i.succ)=1
    rw[h 0,yQ n _ (fun i=>h i.succ),Ws]
lemma Dv:∀ (n:ℕ) (f:Fin n→D) (t:Fin n),(∀ i,i≠t→ f i=1)→
    sprod n f= f t
  | 0,_,t,_=>t.elim0
  | n +1,f,t,h=>by
    show f 0*sprod n (fun i=>f i.succ)= f t
    by_cases ht:t=0
    · rw[yQ n _ (fun i=>h i.succ (by rw[ht]; exact Fin.succ_ne_zero i)),Uj,ht]
    · obtain ⟨t',rfl⟩:=Fin.exists_succ_eq.mpr ht
      rw[h 0 (fun h0=>ht h0.symm),Ws]
      exact Dv n _ t' (fun i hi=>h i.succ (fun h'=>hi (Fin.succ_injective _ h')))
lemma LZ :∀ (n:ℕ) (f g:Fin n→D),(∀ i j,f i≠1→ g j≠1→i<j)→
    sprod n f*sprod n g=sprod n (fun i=>f i*g i)
  | 0,_,_,_=>by
    show (1:D)*1=1
    rw[Ws]
  | n + 1,f,g,h=>by
    show f 0*sprod n (fun i=>f i.succ)*(g 0*sprod n (fun i=>g i.succ))=
      f 0*g 0*sprod n (fun i=>f i.succ*g i.succ)
    by_cases hg:g 0=1
    · rw[hg,Ws,Uj,UB]
      congr 1
      exact LZ n _ _ (fun i j hi hj=>TJ.mp (h _ _ hi hj))
    · have hf:∀ i,f i=1:=by
        intro i
        by_contra hi
        exact absurd (h i 0 hi hg) (Ou i)
      rw[yQ n _ (fun i=>hf i.succ),hf 0]
      simp only[Ws]
      congr 1
      congr 1
      funext i
      rw[hf i.succ,Ws]
lemma Lk {n:ℕ} (X:Fin n→D) (e1 e2:Fin n→ℕ)
    (h:∀ u v,e1 u≠0→e2 v≠0→u<v):gQ X e1*gQ X e2=gQ X (e1+e2):=by
 unfold gQ
 rw[LZ]
 · congr 1
   funext i
   rw[V0,XI]
 · intro i j hi hj
   refine h i j (fun h0=>hi ?_) (fun h0=>hj ?_)
   · simp only[h0,XC]
   · simp only[h0,XC]
def delta {n:ℕ} (t:Fin n) (k:ℕ):Fin n→ℕ:= fun u=>if u=t then k else 0
lemma L8 {n:ℕ} (X:Fin n→D) (t:Fin n) (k:ℕ):gQ X (delta t k)=X t^k:=by
 unfold gQ
 rw[Dv n _ t]
 · show X t^(if t=t then k else 0)=X t^k
   rw[if_pos rfl]
 · intro i hi
   show X i^(if i=t then k else 0)=1
   rw[if_neg hi,XC]
lemma acx {n:ℕ} (X:Fin n→D):gQ X (fun _=> 0)=1:=by
  unfold gQ
  exact yQ n _ (fun i=>XC _)
end SProd
section CardLe
variable {D:Type u} [Group D]
lemma qJ (K:Subgroup D) (x:D) (q:ℕ) (hq:0<q)
    (tP:∀ y∈K,x*y *x⁻¹∈K) (hpow:x^q∈K) (S:Set D)
    (hS:S⊆insert x (K:Set D)):
    ∀ z∈ZA S,∃ y∈K,∃ k:ℕ,z=y *x^k:=by
 have adR:∀ m:ℕ,∀ y∈K,x^m*y *(x^m)⁻¹∈K:=by
  intro m
  induction m with
  | zero=>intro y hy; simpa using hy
  | succ m ih=>
    intro y hy
    have:=tP _ (ih y hy)
    convert this using 1
    group
 intro z hz
 induction hz using Subgroup.closure_induction_left with
 | one=>exact ⟨1,one_mem _,0,by simp⟩
 | mul_left g hg z hz ih=>
   obtain ⟨y,hy,k,rfl⟩:=ih
   rcases OO.mp (hS hg) with rfl | hg'
   · exact ⟨g*y *g⁻¹,tP y hy,k+1,by group⟩
   · exact ⟨g*y,mul_mem hg' hy,k,by group⟩
 | inv_mul_cancel g hg z hz ih=>
   obtain ⟨y,hy,k,rfl⟩:=ih
   rcases OO.mp (hS hg) with rfl | hg'
   · obtain ⟨q',rfl⟩:∃ q',q=q'+1:=⟨q - 1,by omega⟩
     refine ⟨g^q'*((g^(q'+1))⁻¹*y)*(g^q')⁻¹,
       adR q' _ (mul_mem (inv_mem hpow) hy),q'+k,?_⟩
     group
   · exact ⟨g⁻¹*y,mul_mem (inv_mem hg') hy,k,by group⟩
lemma Dt [Finite D] (K:Subgroup D) (x:D) (q:ℕ) (hq:0<q)
    (tP:∀ y∈K,x*y *x⁻¹∈K) (hpow:x^q∈K) (S:Set D)
    (hS:S⊆insert x (K:Set D)):
    ZB (ZA S)≤ZB K*q:=by
 have key:∀ z∈ZA S,∃ yk:K×Fin q,z=(yk.1:D)*x^(yk.2:ℕ):=by
  intro z hz
  obtain ⟨y,hy,k,rfl⟩:=qJ K x q hq tP hpow S hS z hz
  refine ⟨(⟨y *(x^q)^(k/q),mul_mem hy (pow_mem hpow _)⟩,⟨k % q,VY _ hq⟩),?_⟩
  show y *x^k=y *(x^q)^(k/q)*x^(k % q)
  rw[UB, ← WP, ← XI,W7]
 choose F hF using key
 have eW:Zw (fun z:ZA S=>F z.1 z.2):=by
   intro z z' h
   have h':F z.1 z.2=F z'.1 z'.2:=h
   apply Zn
   calc z.1=((F z.1 z.2).1:D)*x^((F z.1 z.2).2:ℕ):=hF _ _
     _=((F z'.1 z'.2).1:D)*x^((F z'.1 z'.2).2:ℕ):=by rw[h']
     _=z'.1:=(hF _ _).symm
 have hc:=Z7 _ eW
 rwa[W2,Xx]at hc
lemma KB (T:Set D) (x:D) (h:∀ z∈T,x*z*x⁻¹∈ZA T):
    ∀ y∈ZA T,x*y *x⁻¹∈ZA T:=by
 intro y hy
 have cT:ZA T≤(ZA T).comap (MulAut.conj x).toMonoidHom:=by
  rw[ZE]
  intro z hz
  exact h z hz
 simpa using cT hy
lemma y8 [Finite D] {n:ℕ} (X:Fin n→D) (q:Fin n→ℕ)
    (hq:∀ t,0<q t) (prec:Fin n→Fin n→Prop)
    (QH:∀ t,¬ prec t t) (Ny:∀ t u,prec t u→¬ prec u t)
    (oD:∀ S:Finset (Fin n),S.Nonempty→∃ t∈S,∀ u∈S,u≠t→prec t u)
    (hpow:∀ t,X t^q t∈ZA (X '' {u | prec t u}))
    (tP:∀ t u,prec t u→X t *X u*(X t)⁻¹∈ZA (X '' {u | prec t u})):
    ∀ S:Finset (Fin n),(∀ t∈S,∀ u,prec t u→u∈S)→
      ZB (ZA (X '' (S:Set (Fin n))))≤∏ t∈S,q t:=by
  suffices h:∀ k,∀ S:Finset (Fin n),S.card=k→(∀ t∈S,∀ u,prec t u→u∈S)→
      ZB (ZA (X '' (S:Set (Fin n))))≤∏ t∈S,q t from
    fun S hS=>h _ S rfl hS
  intro k
  induction k with
  | zero=>
    intro S hS _
    rw[PV.mp hS]
    simp
  | succ k ih=>
    intro S hS hup
    have d6:S.Nonempty:=SY.mp (by omega)
    obtain ⟨t,Jr,I9⟩:= oD S d6
    have ab_:∀ t'∈S.erase t,∀ u,prec t' u→u∈S.erase t:=by
     intro t' jf u hu
     have O4:=X7 jf
     have acG:=WE jf
     refine Wg.mpr ⟨?_,hup t' O4 u hu⟩
     rintro rfl
     exact Ny _ _ (I9 t' O4 acG) hu
    have cZ:(S.erase t).card=k:=by
     rw[RK Jr]
     omega
    have hK:=ih (S.erase t) cZ ab_
    have acK:ZA (X '' {u | prec t u})≤
        ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))):=by
      apply ZW
      rintro _ ⟨u,hu,rfl⟩
      have o6:prec t u:=hu
      refine ⟨u,?_,rfl⟩
      rw[Yt]
      refine Wg.mpr ⟨?_,hup t Jr u o6⟩
      rintro rfl
      exact QH _ o6
    have ads:=KB (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))) (X t) (by
     rintro _ ⟨u,hu,rfl⟩
     rw[Yt]at hu
     have qQ:=WE hu
     have huS:=X7 hu
     exact acK (tP t u (I9 u huS qQ)))
    have hS':X '' (S:Set (Fin n))⊆
        insert (X t) ((ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))):
          Subgroup D):Set D):=by
     rintro _ ⟨u,hu,rfl⟩
     rw[Yt]at hu
     by_cases qQ:u=t
     · rw[qQ]
       exact RW _ _
     · refine U8 _ (ZD ⟨u,?_,rfl⟩)
       rw[Yt]
       exact Wg.mpr ⟨qQ,hu⟩
    have aec:=Dt _ (X t) (q t) (hq t) ads (acK (hpow t)) _ hS'
    calc ZB (ZA (X '' (S:Set (Fin n))))
        ≤ ZB (ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))))*q t:=
          aec
      _≤(∏ u∈S.erase t,q u)*q t:=Za _ hK
      _=∏ u∈S,q u:=by rw[mul_comm,Ud S q Jr]
lemma JT [Finite D] {n:ℕ} (X:Fin n→D) (q:Fin n→ℕ)
    (prec:Fin n→Fin n→Prop) (Ny:∀ t u,prec t u→¬ prec u t)
    (oD:∀ S:Finset (Fin n),S.Nonempty→∃ t∈S,∀ u∈S,u≠t→prec t u)
    (hnot:∀ t k,0<k→k<q t→X t^k∉ZA (X '' {u | prec t u})):
    ∀ S:Finset (Fin n),(∀ t∈S,∀ u,prec t u→u∈S)→
      ∏ t∈S,q t≤ZB (ZA (X '' (S:Set (Fin n)))):=by
  suffices h:∀ k,∀ S:Finset (Fin n),S.card=k→(∀ t∈S,∀ u,prec t u→u∈S)→
      ∏ t∈S,q t≤ZB (ZA (X '' (S:Set (Fin n)))) from
    fun S hS=>h _ S rfl hS
  intro k
  induction k with
  | zero=>
    intro S hS _
    rw[PV.mp hS]
    simp
  | succ k ih =>
    intro S hS hup
    have d6:S.Nonempty:=SY.mp (by omega)
    obtain ⟨t,Jr,I9⟩:= oD S d6
    have ab_:∀ t'∈S.erase t,∀ u,prec t' u→u∈S.erase t:=by
     intro t' jf u hu
     have O4:=X7 jf
     have acG:=WE jf
     refine Wg.mpr ⟨?_,hup t' O4 u hu⟩
     rintro rfl
     exact Ny _ _ (I9 t' O4 acG) hu
    have cZ:(S.erase t).card=k:=by
     rw[RK Jr]
     omega
    have hK:=ih (S.erase t) cZ ab_
    have hKL:ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n)))≤
        ZA (X '' (S:Set (Fin n))):=by
     apply ZW
     rintro _ ⟨u,hu,rfl⟩
     exact ⟨u,Yt.mpr (X7 (Yt.mp hu)),rfl⟩
    have hKs:ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n)))≤
        ZA (X '' {u | prec t u}):=by
      apply ZW
      rintro _ ⟨u,hu,rfl⟩
      have o6:=Yt.mp hu
      exact ⟨u,I9 u (X7 o6) (WE o6),rfl⟩
    have hxL:X t∈ZA (X '' (S:Set (Fin n))):=
      ZD ⟨t,Yt.mpr Jr,rfl⟩
    have eW : Zw
        (fun yk:ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n)))×
            Fin (q t)=>
          (⟨(yk.1:D)*X t^(yk.2:ℕ),mul_mem (hKL yk.1.2) (pow_mem hxL _)⟩:
            ZA (X '' (S:Set (Fin n))))):=by
      intro a b h
      have heq:(a.1:D)*X t^(a.2:ℕ)=(b.1:D)*X t^(b.2:ℕ):=
        congrArg Y0 h
      have hkk:(a.2:ℕ)=b.2:=by
       by_contra d6
       rcases Nat.lt_or_gt_of_ne d6 with f9 | f9
       · have e1:X t^((b.2:ℕ) - a.2)=(b.1:D)⁻¹*a.1:=by
           rw[pow_sub _ f9.le,eq_mul_inv_of_mul_eq heq]
           group
         have cO:X t^((b.2:ℕ) - a.2)∈
             ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))):=by
          rw[e1]
          exact mul_mem (inv_mem b.1.2) a.1.2
         have v6:=b.2.isLt
         exact hnot t _ (by omega) (by omega) (hKs cO)
       · have e1:X t^((a.2:ℕ) - b.2)=(a.1:D)⁻¹*b.1:=by
           rw[pow_sub _ f9.le,eq_mul_inv_of_mul_eq heq.symm]
           group
         have cO:X t^((a.2:ℕ) - b.2)∈
             ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))):=by
          rw[e1]
          exact mul_mem (inv_mem a.1.2) b.1.2
         have ha2:=a.2.isLt
         exact hnot t _ (by omega) (by omega) (hKs cO)
      have hy:(a.1:D)=b.1:=by
       rw[hkk]at heq
       exact Wb heq
      exact Vw (Zn hy) (YQ hkk)
    have hc:=Z7 _ eW
    rw[W2,Xx]at hc
    calc ∏ u∈S,q u=(∏ u∈S.erase t,q u)*q t:=by
          rw[mul_comm,Ud S q Jr]
      _ ≤ ZB (ZA (X '' ((S.erase t:Finset (Fin n)):Set (Fin n))))*q t:=
          Za _ hK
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
def s8 (d:aO) (t k:Fin d.n):Prop:=
  (d.lv t=0∧d.lv k=0∧t<k)∨(d.lv t=1∧k.val≤(d.df t).2.val)∨
    (2≤d.lv t∧k.val<d.s)
structure q8 (d:aO):Prop where
  mono:∀ t u:Fin d.n,t≤u→d.lv t≤d.lv u
  zE:d.s≤d.n
  core:∀ t:Fin d.n,t.val<d.s→d.lv t=0
  yF:∀ t,1≤d.lv t→d.lv (d.df t).1+1=d.lv t
  k_:∀ t,1≤d.lv t→(d.df t).2.val<d.s
  pU:∀ t,d.lv t=1→(d.df t).1< (d.df t).2
structure Valid (d:aO):Prop extends q8 d where
  Jb:∀ t u,d.b t u≠0→d.prec t u
  A3:∀ t k u,d.c t k u≠0→d.lv t<d.lv u
def Bounded (p:ℕ) (d:aO):Prop:=
  (∀ t u,d.b t u<p^d.a u)∧(∀ t k u,d.c t k u<p^d.a u)
lemma FZ (d:aO) (t:Fin d.n):¬ d.prec t t:=by
 unfold prec
 omega
lemma Cn (d:aO) (t u:Fin d.n) (h:d.prec t u):¬ d.prec u t:=by
 unfold prec at *
 omega
lemma GR (d:aO) (S:Finset (Fin d.n)) (hS:S.Nonempty):
    ∃ t∈S,∀ u∈S,u≠t→d.prec t u:=by
 obtain ⟨t0,ht0,aeo⟩:=RY S d.lv hS
 have hT:(S.filter (fun u=>d.lv u=d.lv t0)).Nonempty:=
   ⟨t0,ZJ.mpr ⟨ht0,rfl⟩⟩
 obtain ⟨t,htT,B8⟩:=W3 _ (fun u:Fin d.n=>u.val) hT
 obtain ⟨Jr,htl⟩:=ZJ.mp htT
 refine ⟨t,Jr,fun u huS qQ=>?_⟩
 have h1:=aeo u huS
 unfold prec
 by_cases hl:d.lv u=d.lv t0
 · have h2:=B8 u (ZJ.mpr ⟨huS,hl⟩)
   have h3:u.val≠t.val:= fun h=>qQ (YQ h)
   right
   constructor
   · omega
   · have jN:u.val≤t.val:=h2
     omega
 · left
   omega
end aO
structure i6 (p:ℕ) (d:aO) {G:Type u} [Group G] (X:Fin d.n→G):Prop where
  card:ZB G=p^(∑ t,d.a t)
  gen:ZA (ZF X)=⊤
  HW:∀ t,1≤d.lv t→X t=⁅X (d.df t).1,X (d.df t).2⁆
  pow:∀ t,X t^(p^d.a t)=gQ X (d.b t)
  EY:∀ t k,d.lv t=0→d.lv k=0→t<k→⁅X t,X k⁆=gQ X (d.c t k)
  J9:∀ t k:Fin d.n,d.lv t=1→k.val≤(d.df t).2.val→⁅X t,X k⁆=gQ X (d.c t k)
  Jy:∀ t k:Fin d.n,2≤d.lv t→k.val<d.s→⁅X t,X k⁆=gQ X (d.c t k)
end Data
section CardData
variable {D:Type u} [Group D]
abbrev je (d:aO) (Z:Fin d.n→D) (v:ℕ):Set D:=Z '' {t | d.lv t=v}
def dL (d:aO) (Z:Fin d.n→D) (k:ℕ):D:=if h:k<d.n then Z ⟨k,h⟩ else 1
lemma tM (d:aO) (Z:Fin d.n→D) {k:ℕ} (h:k<d.n):
    dL d Z k=Z ⟨k,h⟩:=by
 unfold dL
 rw[dif_pos h]
lemma Mt (d:aO) (Z:Fin d.n→D) (k:Fin d.n):dL d Z k.val=Z k:=
  tM d Z k.isLt
def Kb (d:aO):Set (ℕ×ℕ):=
  {ab | ∃ t,d.lv t=1∧ab=((d.df t).1.val,(d.df t).2.val)}
lemma y9 (d:aO) {ab:ℕ×ℕ}:
    ab∈Kb d↔∃ t,d.lv t=1∧ab=((d.df t).1.val,(d.df t).2.val):=Vt
lemma abq (d:aO) (hd:d.q8) (t:Fin d.n) (ht:1≤d.lv t):
    (d.df t).1.val<t.val:=by
 have h1:=hd.yF t ht
 by_contra afS
 have h2:=hd.mono t (d.df t).1 (T7.mpr (by omega))
 omega
lemma oX (d:aO) (hd:d.q8) (Z:Fin d.n→D)
    (l_:∀ t,1≤d.lv t→Z t=⁅Z (d.df t).1,Z (d.df t).2⁆):
    ∀ t,Z t∈lcs D (d.lv t):=by
 refine Ln ?_
 intro t ih
 by_cases h0:d.lv t=0
 · rw[h0,lcs_zero]
   exact ZQ _
 · have h1:1≤d.lv t:=by omega
   have aeh:=ih (d.df t).1 (abq d hd t h1)
   rw[← hd.yF t h1,l_ t h1]
   exact a8 aeh _
lemma CX (d:aO) (hd:d.q8) (Z:Fin d.n→D)
    (d5:ZA (ZF Z)=⊤) (hN:∃ N,lcs D N=⊥)
    (l_:∀ t,1≤d.lv t→Z t=⁅Z (d.df t).1,Z (d.df t).2⁆)
    (acq:∀ i k,d.lv i=0→d.lv k=0→
      ⁅Z i,Z k⁆∈ZA (je d Z 1)⊔lcs D 2)
    (aco:∀ t k:Fin d.n,d.lv t=1→k.val≤(d.df t).2.val→
      ⁅Z t,Z k⁆∈ZA (je d Z 2)⊔lcs D 3)
    (acp:∀ t k:Fin d.n,2≤d.lv t→k.val<d.s→
      ⁅Z t,Z k⁆∈ZA (je d Z (d.lv t+1))⊔lcs D (d.lv t+2)):
    ∀ w,1≤w→lcs D w≤ZA (Z '' {u | w≤d.lv u}):=by
  have kq:= oX d hd Z l_
  have hu:∀ k:Fin d.n,dL d Z k.val=Z k:=Mt d Z
  have hP:∀ ab∈Kb d,ab.1<ab.2∧ab.2<d.s:=by
   intro ab hab
   obtain ⟨t,ht,rfl⟩:=(y9 d).mp hab
   exact ⟨XS.mp (hd.pU t ht),hd.k_ t (by omega)⟩
  have FN:je d Z 1=(fun ab:ℕ×ℕ=> ⁅dL d Z ab.1,dL d Z ab.2⁆) '' Kb d:=by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      have jf:d.lv t=1:=ht
      refine ⟨((d.df t).1.val,(d.df t).2.val),(y9 d).mpr ⟨t,jf,rfl⟩,?_⟩
      show ⁅dL d Z (d.df t).1.val,dL d Z (d.df t).2.val⁆=Z t
      rw[hu,hu,l_ t (by omega)]
    · rintro ⟨ab,hab,rfl⟩
      obtain ⟨t,ht,rfl⟩:=(y9 d).mp hab
      refine ⟨t,ht,?_⟩
      show Z t=⁅dL d Z (d.df t).1.val,dL d Z (d.df t).2.val⁆
      rw[hu,hu]
      exact l_ t (by omega)
  have lV:∀ w,1≤w→∀ x∈je d Z (w+1),∃ y∈ZA (je d Z w),
      ∃ b<d.s,x =⁅y,dL d Z b⁆:=by
   intro w hw x hx
   obtain ⟨t,ht,rfl⟩:=hx
   have jf:d.lv t=w+1:=ht
   have h1:1≤d.lv t:=by omega
   have ha:d.lv (d.df t).1=w:=by have:=hd.yF t h1; omega
   refine ⟨Z (d.df t).1,ZD ⟨(d.df t).1,ha,rfl⟩,(d.df t).2.val,
     hd.k_ t h1,?_⟩
   rw[hu]
   exact l_ t h1
  have Aa:ZA (je d Z 0)⊔lcs D 1=⊤:=by
   rw[Yn, ← d5,ZE]
   rintro _ ⟨t,rfl⟩
   by_cases h0:d.lv t=0
   · exact ZL (ZD ⟨t,h0,rfl⟩)
   · exact ZO (a9 (D:=D) (show 1≤d.lv t by omega) (kq t))
  have hH1:∀ x∈je d Z 0,∀ y∈je d Z 0,
      ⁅x,y⁆∈ZA (je d Z 1)⊔lcs D 2:=by
   rintro _ ⟨i,hi,rfl⟩ _ ⟨k,hk,rfl⟩
   exact acq i k hi hk
  have hH2:∀ ab∈Kb d,∀ k≤ab.2,⁅⁅dL d Z ab.1,dL d Z ab.2⁆,dL d Z k⁆∈
      ZA (je d Z 2)⊔lcs D 3:=by
   intro ab hab k hk
   obtain ⟨t,ht,rfl⟩:=(y9 d).mp hab
   have k4:k≤(d.df t).2.val:=hk
   have CR:k<d.n:=by
    have:=hd.k_ t (by omega)
    have:=hd.zE
    omega
   show ⁅⁅dL d Z (d.df t).1.val,dL d Z (d.df t).2.val⁆,dL d Z k⁆∈_
   rw[hu,hu, ← l_ t (by omega),tM d Z CR]
   exact aco t ⟨k,CR⟩ ht k4
  have hH3:∀ w,2≤w→∀ x∈je d Z w,∀ k<d.s,
      ⁅x,dL d Z k⁆∈ZA (je d Z (w+1))⊔lcs D (w+2):=by
   rintro w hw _ ⟨t,ht,rfl⟩ k hk
   have jf:d.lv t=w:=ht
   have CR:k<d.n:=lt_of_lt_of_le hk hd.zE
   rw[tM d Z CR]
   have acC:=acp t ⟨k,CR⟩ (by omega) hk
   rwa[jf]at acC
  obtain ⟨N,hN⟩:=hN
  have Nm:=KX d.s (dL d Z) (je d Z 0) (Kb d) (je d Z) hP FN lV Aa hH1 hH2 hH3 N hN
  intro w hw
  refine Wz (Nm w hw) ?_
  rw[ZE]
  intro x hx
  simp only[Set.mem_iUnion,P5,exists_prop]at hx
  obtain ⟨v,hv,t,ht,rfl⟩:=hx
  have jf:d.lv t=v:=ht
  exact ZD ⟨t,(show w≤d.lv t by omega),rfl⟩
lemma JS [Finite D] {p:ℕ} (hp:0<p) (d:aO) (hd:d.Valid)
    (Z:Fin d.n→D) (d5:ZA (ZF Z)=⊤) (hN:∃ N,lcs D N=⊥)
    (l_:∀ t,1≤d.lv t→Z t=⁅Z (d.df t).1,Z (d.df t).2⁆)
    (hpow:∀ t,Z t^(p^d.a t)∈ZA (Z '' {u | d.prec t u}))
    (hc0:∀ t k,d.lv t=0→d.lv k=0→t<k→
      ⁅Z t,Z k⁆∈ZA (Z '' {u | d.lv t<d.lv u}))
    (l7:∀ t k:Fin d.n,d.lv t=1→k.val≤(d.df t).2.val→
      ⁅Z t,Z k⁆∈ZA (Z '' {u | d.lv t<d.lv u}))
    (vP:∀ t k:Fin d.n,2≤d.lv t→k.val<d.s→
      ⁅Z t,Z k⁆∈ZA (Z '' {u | d.lv t<d.lv u})):
    ZB D ≤p^(∑ t,d.a t):=by
  have kq:= oX d hd.toq8 Z l_
  have qg:∀ (P Q:Fin d.n→Prop),(∀ u,P u→Q u)→
      ZA (Z '' {u | P u})≤ZA (Z '' {u | Q u}):=
    fun P Q h=>ZW (by rintro _ ⟨u,hu,rfl⟩; exact ⟨u,h u hu,rfl⟩)
  have Np:∀ w,1≤w→ZA (Z '' {u | w≤d.lv u})≤
      ZA (je d Z w)⊔lcs D (w+1):=by
    intro w hw
    rw[ZE]
    rintro _ ⟨t,ht,rfl⟩
    have jf:w≤d.lv t:=ht
    rcases Xc w (d.lv t) with afU | Gq
    · exact ZO (a9 (D:=D) (show w+1≤d.lv t by omega) (kq t))
    · exact ZL (ZD ⟨t,le_antisymm Gq jf,rfl⟩)
  have acq:∀ i k,d.lv i=0→d.lv k=0→
      ⁅Z i,Z k⁆∈ZA (je d Z 1)⊔lcs D 2:=by
   intro i k gJ k4
   rcases UC i k with hik | rfl | hki
   · exact Np 1 YI (qg _ _ (fun u hu=>by omega) (hc0 i k gJ k4 hik))
   · rw[commutatorElement_self]
     exact one_mem _
   · rw[← commutatorElement_inv]
     exact inv_mem (Np 1 YI (qg _ _ (fun u hu=>by omega) (hc0 k i k4 gJ hki)))
  have aco:∀ t k:Fin d.n,d.lv t=1→k.val≤(d.df t).2.val→
      ⁅Z t,Z k⁆∈ZA (je d Z 2)⊔lcs D 3:= fun t k ht hk=>
    Np 2 (by omega) (qg _ _ (fun u hu=>by omega) (l7 t k ht hk))
  have acp:∀ t k:Fin d.n,2≤d.lv t→k.val<d.s→
      ⁅Z t,Z k⁆∈ZA (je d Z (d.lv t+1))⊔lcs D (d.lv t+2):=by
   intro t k ht hk
   have acC:=Np (d.lv t+1) (by omega)
     (qg _ _ (fun u hu=>by omega) (vP t k ht hk))
   rwa[show d.lv t+1+1=d.lv t+2 by omega]at acC
  have gd:=CX d hd.toq8 Z d5 hN l_ acq aco acp
  have tP:∀ t u,d.prec t u→
      Z t *Z u*(Z t)⁻¹∈ZA (Z '' {u | d.prec t u}):=by
    intro t u htu
    have he:Z t *Z u*(Z t)⁻¹=⁅Z t,Z u⁆*Z u:=by
     simp only[commutatorElement_def]
     group
    rw[he]
    refine mul_mem ?_ (ZD ⟨u,htu,rfl⟩)
    have h1:=gd (d.lv u+1) (by omega) (bD (Z t) (kq u))
    refine qg _ _ (fun u' o6=>?_) h1
    have aeN:d.lv u+1≤d.lv u':= o6
    have afx:d.lv t<d.lv u∨(d.lv t=d.lv u∧u.val<t.val):=htu
    exact XD (by omega)
  have cZ:=y8 Z (fun t=>p^d.a t) (fun t=>Y7 hp _) d.prec
    d.FZ d.Cn d.GR hpow tP Zb (fun _ _ _ _=>Ze _)
  have qv:∏ t∈(Zb:Finset (Fin d.n)),(fun t=>p^d.a t) t=
      p^(∑ t,d.a t):=XG _ _ _
  rw[Vd,RZ,d5,Yq]at cZ
  exact cZ.trans (VG qv)
end CardData
section Rigid
variable {G G':Type u} [Group G] [Group G']
lemma E5 [Finite G] [Finite G'] [XR G] [XR G']
    {p:ℕ} (hp:0<p) (d:aO) (hd:d.Valid) (X:Fin d.n→G) (X':Fin d.n→G')
    (h:i6 p d X) (h':i6 p d X'):
    ZB (diagSub X X')≤p^(∑ t,d.a t):=by
 have hF:∀ e,qH X X' (gQ (jL X X') e)=gQ X e:= fun e=>aag _ _ _
 have hS:∀ e,qL X X' (gQ (jL X X') e)=gQ X' e:= fun e=>aag _ _ _
 have nW:∀ (x:diagSub X X') (e:Fin d.n→ℕ),qH X X' x =gQ X e→
     qL X X' x =gQ X' e→x =gQ (jL X X') e:=by
  intro x e h1 h2
  apply Qa X X'
  · rw[h1,hF]
  · rw[h2,hS]
 refine JS hp d hd (jL X X') (KO X X') ?_ ?_ ?_ ?_ ?_ ?_
 · exact Yk.mp inferInstance
 · intro t ht
   apply Qa X X'
   · simp only[Yd,pJ]
     exact h.HW t ht
   · simp only[Yd,pZ]
     exact h'.HW t ht
 · intro t
   rw [nW (jL X X' t^(p^d.a t)) (d.b t) (by simp only[map_pow,pJ]; exact h.pow t)
     (by simp only[map_pow,pZ]; exact h'.pow t)]
   exact wM _ _ _ (fun u hu=>hd.Jb t u hu)
 · intro t k ht hk N8
   rw [nW ⁅jL X X' t,jL X X' k⁆ (d.c t k) (by simp only[Yd,pJ]; exact h.EY t k ht hk N8)
     (by simp only[Yd,pZ]; exact h'.EY t k ht hk N8)]
   exact wM _ _ _ (fun u hu=>hd.A3 t k u hu)
 · intro t k ht hk
   rw [nW ⁅jL X X' t,jL X X' k⁆ (d.c t k) (by simp only[Yd,pJ]; exact h.J9 t k ht hk)
     (by simp only[Yd,pZ]; exact h'.J9 t k ht hk)]
   exact wM _ _ _ (fun u hu=>hd.A3 t k u hu)
 · intro t k ht hk
   rw [nW ⁅jL X X' t,jL X X' k⁆ (d.c t k) (by simp only[Yd,pJ]; exact h.Jy t k ht hk)
     (by simp only[Yd,pZ]; exact h'.Jy t k ht hk)]
   exact wM _ _ _ (fun u hu=>hd.A3 t k u hu)
lemma Nl {p:ℕ} (hp:p.Prime) [Finite G] [Finite G'] (d:aO)
    (hd:d.Valid) (X:Fin d.n→G) (X':Fin d.n→G') (h:i6 p d X)
    (h':i6 p d X'):Nonempty (G≃*G'):=by
 have:Fact p.Prime:=⟨hp⟩
 have:XR G:=(Z8 h.card).isNilpotent
 have:XR G':=(Z8 h'.card).isNilpotent
 have hK:=E5 hp.pos d hd X X' h h'
 have t7:TB (qH X X'):=
   (O6 X X' h.gen).bijective_of_nat_card_le (by rw[h.card]; exact hK)
 have v6:TB (qL X X'):=
   (N7 X X' h'.gen).bijective_of_nat_card_le (by rw[h'.card]; exact hK)
 exact ⟨(Rm (qH X X') t7).symm.trans
   (Rm (qL X X') v6)⟩
end Rigid
section Layers
variable {G:Type u} [Group G]
def jM (d:aO) (w j:ℕ):Set (Fin d.n):=
  {u | w<d.lv u∨(w=d.lv u∧u.val<j)}
lemma d9 (d:aO) {w j:ℕ} {u:Fin d.n}:
    u∈jM d w j↔w<d.lv u∨(w=d.lv u∧u.val<j):=Vt
noncomputable def fD (p:ℕ) (d:aO) (X:Fin d.n→G) (t:Fin d.n):ℕ:=
  sInf {a:ℕ | X t^(p^a)∈ZA (X '' jM d (d.lv t) t.val)}
def C6 (p:ℕ) (d:aO) (X:Fin d.n→G) (w j:ℕ):Prop:=
  ∀ z∈ZA (X '' jM d w j),∃ e:Fin d.n→ℕ,
    (∀ u,e u≠0→u∈jM d w j)∧(∀ u,e u<p^fD p d X u)∧z=gQ X e
variable {p m:ℕ} (d:aO) (X:Fin d.n→G)
lemma pH [Finite G] (hG:ZB G=p^m) (t:Fin d.n):
    X t^(p^fD p d X t)∈ZA (X '' jM d (d.lv t) t.val):=by
 have d6:{a:ℕ | X t^(p^a)∈ZA (X '' jM d (d.lv t) t.val)}.Nonempty:=by
   refine ⟨m,?_⟩
   show X t^(p^m)∈ZA (X '' jM d (d.lv t) t.val)
   rw[← hG,Tz]
   exact one_mem _
 exact Wt d6
lemma aaM [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (t:Fin d.n) (k:ℕ)
    (C7:0<k) (hk:k<p^fD p d X t):
    X t^k∉ZA (X '' jM d (d.lv t) t.val):=by
 intro cO
 have h2:X t^(p^m)∈ZA (X '' jM d (d.lv t) t.val):=by
  rw[← hG,Tz]
  exact one_mem _
 obtain ⟨e, -,he⟩:=(Yr hp).mp (Nat.gcd_dvd_right k (p^m))
 have h3:X t^(Nat.gcd k (p^m))∈ZA (X '' jM d (d.lv t) t.val):=by
  have h4:X t^((Nat.gcd k (p^m):ℕ):ℤ)∈
      ZA (X '' jM d (d.lv t) t.val):=by
   rw[OV,Ob,Ty,Ty,Wr,Wr]
   exact mul_mem (Oc cO _) (Oc h2 _)
  rwa[Wr]at h4
 rw[he]at h3
 have cT:fD p d X t≤e:=Wi h3
 have wO:p^e∣k:=by
  rw[← he]
  exact Nat.gcd_dvd_left k (p^m)
 have h5:p^e≤k:=Nat.le_of_dvd C7 wO
 have h6:p^fD p d X t≤p^e:=Zk hp.pos cT
 exact absurd (lt_of_lt_of_le (Vr h5 hk) h6) (Ut _)
lemma Gz (kq:∀ t,X t∈lcs G (d.lv t))
    (gd:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})) (w j:ℕ):
    (ZA (X '' jM d w j)).Normal:=by
  refine ew (n:=w) ?_ ?_
  · refine (gd (w+1) (by omega)).trans (ZW ?_)
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨u,XD hu,rfl⟩
  · rw[ZE]
    rintro _ ⟨u,hu,rfl⟩
    have o6:=(d9 d).mp hu
    exact a9 (D:=G) (show w≤d.lv u by omega) (kq u)
lemma L6 {w j w' j':ℕ} (h:jM d w j=jM d w' j') (H:C6 p d X w' j'):
    C6 p d X w j:=by
 unfold C6 at *
 rw[h]
 exact H
lemma abI (hp:0<p) {w:ℕ} (j:ℕ) (h:∀ u:Fin d.n,d.lv u<w):
    C6 p d X w j:=by
 intro z hz
 have adI:jM d w j= ∅ :=by
  ext u
  simp only[d9,UR,iff_false]
  have:=h u
  omega
 rw[adI,Set.image_empty,RM,WV]at hz
 refine ⟨fun _=> 0,fun u hu=> (hu rfl).elim,fun u=>Y7 hp _,?_⟩
 rw[hz,acx]
lemma acv {w:ℕ} (H:C6 p d X (w+1) d.n):C6 p d X w 0:=by
 refine L6 d X ?_ H
 ext u
 simp only[d9]
 have:=u.isLt
 constructor
 · intro h
   omega
 · intro h
   omega
lemma acl [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (hd:d.q8)
    (kq:∀ t,X t∈lcs G (d.lv t))
    (gd:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})) {w j:ℕ}
    (hj:C6 p d X w j) (h0:C6 p d X w 0):C6 p d X w (j+1):=by
  have f9:∀ u v:Fin d.n,d.lv u<d.lv v→u<v:=by
   intro u v h
   by_contra hc
   have:=hd.mono v u (not_lt.mp hc)
   omega
  by_cases nZ:∃ t:Fin d.n,t.val=j∧d.lv t=w
  swap
  · refine L6 d X ?_ hj
    ext u
    simp only[d9]
    constructor
    · rintro (h | ⟨h1,h2⟩)
      · exact XD h
      · refine XU ⟨h1,?_⟩
        rcases Xc u.val j with h3 | h3
        · exact h3
        · exact absurd ⟨u,by omega,h1.symm⟩ nZ
    · rintro (h | ⟨h1,h2⟩)
      · exact XD h
      · exact XU ⟨h1,by omega⟩
  obtain ⟨t,rfl,rfl⟩:=nZ
  intro z hz
  have hq:0<p^fD p d X t:=Y7 hp.pos _
  have hK:=Gz d X kq gd (d.lv t) t.val
  have hS:X '' jM d (d.lv t) (t.val+1)⊆
      insert (X t) ((ZA (X '' jM d (d.lv t) t.val):Subgroup G):Set G):=by
   rintro _ ⟨u,hu,rfl⟩
   by_cases qQ:u=t
   · rw[qQ]
     exact RW _ _
   · refine U8 _ (ZD ⟨u,?_,rfl⟩)
     have o6:=(d9 d).mp hu
     have d6:u.val≠t.val:= fun h=>qQ (YQ h)
     exact (d9 d).mpr (by omega)
  obtain ⟨y,hy,k,rfl⟩:=qJ _ (X t) _ hq (fun y hy=>hK.conj_mem y hy (X t))
    (pH d X hG t) _ hS z hz
  obtain ⟨y',Qd,k',k4,hyk⟩:∃ y'∈ZA (X '' jM d (d.lv t) t.val),
      ∃ k'<p^fD p d X t,y *X t^k=y'*X t^k':=
    ⟨y *(X t^(p^fD p d X t))^(k/p^fD p d X t),
      mul_mem hy (pow_mem (pH d X hG t) _),k % p^fD p d X t,VY _ hq,
      by rw[UB, ← WP, ← XI,W7]⟩
  rw[hyk]
  obtain ⟨e',O5,aev,rfl⟩:=hj y' Qd
  have oL :gQ X e'=gQ X (fun u=>if d.lv u=d.lv t then e' u else 0)*
      gQ X (fun u=>if d.lv u=d.lv t then 0 else e' u):=by
    rw[Lk]
    · congr 1
      funext u
      simp only[V0]
      split_ifs<;>simp
    · intro u v hu hv
      apply f9
      have hu1:d.lv u=d.lv t:=by
       by_contra hc
       apply hu
       show (if d.lv u=d.lv t then e' u else 0)=0
       rw[if_neg hc]
      have QC:d.lv v≠d.lv t∧e' v≠0:=by
       by_cases hc:d.lv v=d.lv t
       · exfalso
         apply hv
         show (if d.lv v=d.lv t then 0 else e' v)=0
         rw[if_pos hc]
       · refine ⟨hc,fun h0=>hv ?_⟩
         show (if d.lv v=d.lv t then 0 else e' v)=0
         rw[if_neg hc,h0]
      have:=(d9 d).mp (O5 v QC.2)
      omega
  have ad8:gQ X (fun u=>if d.lv u=d.lv t then 0 else e' u)∈
      ZA (X '' jM d (d.lv t) 0):=by
    refine wM X _ _ (fun v hv=>?_)
    have QC:d.lv v≠d.lv t∧e' v≠0:=by
     by_cases hc:d.lv v=d.lv t
     · exfalso
       apply hv
       show (if d.lv v=d.lv t then 0 else e' v)=0
       rw[if_pos hc]
     · refine ⟨hc,fun h0=>hv ?_⟩
       show (if d.lv v=d.lv t then 0 else e' v)=0
       rw[if_neg hc,h0]
    have:=(d9 d).mp (O5 v QC.2)
    exact (d9 d).mpr (by omega)
  have hh:(X t^k')⁻¹*gQ X (fun u=>if d.lv u=d.lv t then 0 else e' u)*X t^k'∈
      ZA (X '' jM d (d.lv t) 0):=by
    have:=(Gz d X kq gd (d.lv t) 0).conj_mem _ ad8 (X t^k')⁻¹
    rwa[inv_inv]at this
  obtain ⟨eH,hHS,hHb,hH⟩:=h0 _ hh
  have h1:∀ u v,(fun u=>if d.lv u=d.lv t then e' u else 0) u≠0→delta t k' v≠0→
      u<v:=by
    intro u v hu hv
    have hvt:v=t:=by
     by_contra hc
     apply hv
     show (if v=t then k' else 0)=0
     rw[if_neg hc]
    have hu1:d.lv u=d.lv t∧e' u≠0:=by
     by_cases hc:d.lv u=d.lv t
     · refine ⟨hc,fun h0=>hu ?_⟩
       show (if d.lv u=d.lv t then e' u else 0)=0
       rw[if_pos hc,h0]
     · exfalso
       apply hu
       show (if d.lv u=d.lv t then e' u else 0)=0
       rw[if_neg hc]
    have:=(d9 d).mp (O5 u hu1.2)
    rw[hvt,XS]
    omega
  have h2:∀ u v,((fun u=>if d.lv u=d.lv t then e' u else 0)+delta t k') u≠0→
      eH v≠0→u<v:=by
    intro u v hu hv
    apply f9
    have My:=(d9 d).mp (hHS v hv)
    have o6:d.lv u=d.lv t:=by
     by_contra hc
     have qQ:u≠t:= fun h=>hc (by rw[h])
     apply hu
     simp only[V0,delta,if_neg hc,if_neg qQ,add_zero]
    omega
  refine ⟨(fun u=>if d.lv u=d.lv t then e' u else 0)+delta t k'+eH,?_,?_,?_⟩
  · intro u hu
    rw[d9]
    by_cases h3:eH u=0
    · by_cases qQ:u=t
      · right
        rw[qQ]
        exact ⟨rfl,by omega⟩
      · have hL:(if d.lv u=d.lv t then e' u else 0)≠0:=by
          intro h0
          apply hu
          simp only[V0,delta,if_neg qQ,h3,add_zero,h0]
        by_cases hc:d.lv u=d.lv t
        · rw[if_pos hc]at hL
          have:=(d9 d).mp (O5 u hL)
          omega
        · rw[if_neg hc]at hL
          exact absurd rfl hL
    · have:=(d9 d).mp (hHS u h3)
      omega
  · intro u
    show (if d.lv u=d.lv t then e' u else 0)+delta t k' u+eH u<p^fD p d X u
    by_cases hc:d.lv u=d.lv t
    · have hH0:eH u=0:=by
        by_contra d6
        have:=(d9 d).mp (hHS u d6)
        omega
      by_cases qQ:u=t
      · have he0:e' u=0:=by
          by_contra d6
          have:=(d9 d).mp (O5 u d6)
          rw[qQ]at this
          omega
        rw[if_pos hc,he0,hH0,qQ]
        simpa[delta] using k4
      · rw[if_pos hc,hH0]
        simpa[delta,qQ] using aev u
    · have qQ:u≠t:= fun h=>hc (by rw[h])
      rw[if_neg hc]
      simpa[delta,qQ] using hHb u
  · rw[← Lk X _ eH h2, ← Lk X _ (delta t k') h1,L8, ← hH,oL]
    group
lemma LV [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (hd:d.q8)
    (kq:∀ t,X t∈lcs G (d.lv t))
    (gd:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})):
    ∀ w j,C6 p d X w j:=by
  obtain ⟨M,hM⟩:∃ M,∀ u:Fin d.n,d.lv u<M:=
    ⟨Zb.sup d.lv+1,fun u=>VL (Ol (Ze u))⟩
  have key:∀ k w,M≤w+k→∀ j,C6 p d X w j:=by
   intro k
   induction k with
   | zero=>
     intro w hw j
     exact abI d X hp.pos j (fun u=>lt_of_lt_of_le (hM u) (by omega))
   | succ k ih=>
     intro w hw
     have h0:C6 p d X w 0:=acv d X (ih (w+1) (by omega) d.n)
     intro j
     induction j with
     | zero=>exact h0
     | succ j ihj=>exact acl d X hp hG hd kq gd ihj h0
  exact fun w j=>key M w (by omega) j
lemma Lq [Finite G] (hp:p.Prime) (hG:ZB G=p^m)
    (d5:ZA (ZF X)=⊤) (kq:∀ t,X t∈lcs G (d.lv t))
    (gd:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})):
    ZB G=p^(∑ t,fD p d X t):=by
  have qv:∏ t∈(Zb:Finset (Fin d.n)),(fun t=>p^fD p d X t) t=
      p^(∑ t,fD p d X t):=XG _ _ _
  have tP:∀ t u,d.prec t u→
      X t *X u*(X t)⁻¹∈ZA (X '' {u | d.prec t u}):=by
    intro t u htu
    have he:X t *X u*(X t)⁻¹=⁅X t,X u⁆*X u:=by
     simp only[commutatorElement_def]
     group
    rw[he]
    refine mul_mem ?_ (ZD ⟨u,htu,rfl⟩)
    have h1:=gd (d.lv u+1) (by omega) (bD (X t) (kq u))
    refine ZW ?_ h1
    rintro _ ⟨u',o6,rfl⟩
    refine ⟨u',?_,rfl⟩
    have aeN:d.lv u+1≤d.lv u':= o6
    have afx:d.lv t<d.lv u∨(d.lv t=d.lv u∧u.val<t.val):=htu
    exact XD (by omega)
  have cT:=y8 X (fun t=>p^fD p d X t) (fun t=>Y7 hp.pos _) d.prec
    d.FZ d.Cn d.GR (fun t=>pH d X hG t) tP Zb
    (fun _ _ _ _=>Ze _)
  have Gq:=JT X (fun t=>p^fD p d X t) d.prec d.Cn d.GR
    (fun t k C7 hk=>aaM d X hp hG t k C7 hk) Zb
    (fun _ _ _ _=>Ze _)
  rw[Vd,RZ,d5,Yq]at cT Gq
  rw[← qv]
  exact le_antisymm cT Gq
lemma MA [Finite G] (hp:p.Prime) (hG:ZB G=p^m) (hd:d.q8)
    (d5:ZA (ZF X)=⊤)
    (l_:∀ t,1≤d.lv t→X t=⁅X (d.df t).1,X (d.df t).2⁆)
    (gd:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})):
    ∃ (b:Fin d.n→Fin d.n→ℕ) (c:Fin d.n→Fin d.n→Fin d.n→ℕ),
      ({ d with a:= fD p d X,b:=b,c:= c }:aO).Valid∧
      ({ d with a:= fD p d X,b:=b,c:= c }:aO).Bounded p∧
      i6 p ({ d with a:= fD p d X,b:=b,c:= c }:aO) X:=by
  have kq:= oX d hd X l_
  have hnf:=LV d X hp hG hd kq gd
  have hb:∀ t,∃ e:Fin d.n→ℕ,(∀ u,e u≠0→d.prec t u)∧
      (∀ u,e u<p^fD p d X u)∧X t^(p^fD p d X t)=gQ X e:=
    fun t=>hnf (d.lv t) t.val _ (pH d X hG t)
  have hc:∀ t k,∃ e:Fin d.n→ℕ,(∀ u,e u≠0→d.lv t<d.lv u)∧
      (∀ u,e u<p^fD p d X u)∧⁅X t,X k⁆=gQ X e:=by
   intro t k
   have cO:⁅X t,X k⁆∈ZA (X '' jM d (d.lv t) 0):=by
    have h1:=gd (d.lv t+1) (by omega) (a8 (kq t) (X k))
    refine ZW ?_ h1
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨u,XD hu,rfl⟩
   obtain ⟨e,he1,he2,he3⟩:=hnf _ _ _ cO
   refine ⟨e,fun u hu=>?_,he2,he3⟩
   have:=(d9 d).mp (he1 u hu)
   omega
  choose b hb using hb
  choose c hc using hc
  refine ⟨b,c,?_,⟨fun t u=> (hb t).2.1 u,fun t k u=> (hc t k).2.1 u⟩,?_⟩
  · exact ⟨⟨hd.mono,hd.zE,hd.core,hd.yF,hd.k_,hd.pU⟩,
      fun t u h=> (hb t).1 u h,fun t k u h=> (hc t k).1 u h⟩
  · exact ⟨Lq d X hp hG d5 kq gd,d5,l_,fun t=> (hb t).2.2,
      fun t k _ _ _=> (hc t k).2.2,fun t k _ _=> (hc t k).2.2,fun t k _ _=> (hc t k).2.2⟩
end Layers
section Frattini
variable {G:Type u} [Group G]
def ado (A B:Subgroup G) [B.Normal] (p:ℕ)
    (hc:∀ x∈A,∀ y∈A,ZG B x*ZG B y=
      ZG B y *ZG B x):Subgroup (G⧸B) where
  carrier :={z | ∃ a∈A,z=ZG B a^p}
  mul_mem':=by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    show ∃ c∈A,ZG B a^p*ZG B b^p=
      ZG B c^p
    refine ⟨a*b,A.mul_mem ha hb,?_⟩
    rw[YN,Commute.mul_pow (hc a ha b hb) p]
  one_mem':=by
    show ∃ c∈A,(1:G⧸B)=ZG B c^p
    exact ⟨1,A.one_mem,by rw[WO,one_pow]⟩
  inv_mem':=by
    rintro _ ⟨a,ha,rfl⟩
    show ∃ c∈A,(ZG B a^p)⁻¹=ZG B c^p
    exact ⟨a⁻¹,A.inv_mem ha,by rw[WA,inv_pow]⟩
lemma Dx [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m)
    (A B:Subgroup G) [B.Normal] (QK:∀ x∈A,∀ y∈A,⁅x,y⁆∈B)
    (h:A≤B⊔ZA (ZF (fun g:A=> (g:G)^p))):A≤B:=by
  classical
  have:Fact p.Prime:=⟨hp⟩
  have:Finite (G⧸B):=Zl _ (YP B)
  have kD:∀ g:G,ZG B g=1↔g∈B:= fun g=>by
    rw[← Zm,Yc]
  have hc:∀ x∈A,∀ y∈A,ZG B x*ZG B y=
      ZG B y *ZG B x:=by
   intro x hx y hy
   have h1:ZG B ⁅x,y⁆=1:=(kD _).mpr (QK x hx y hy)
   rw[Yd]at h1
   exact commutatorElement_eq_one_iff_mul_comm.mp h1
  have cT:A≤(ado A B p hc).comap (ZG B):=by
   refine h.trans (sup_le ?_ ?_)
   · intro b hb
     show ∃ a'∈A,ZG B b=ZG B a' ^p
     exact ⟨1,A.one_mem,by rw[WO,one_pow,(kD b).mpr hb]⟩
   · rw[ZE]
     rintro _ ⟨g,rfl⟩
     show ∃ a'∈A,ZG B ((g:G)^p)=ZG B a' ^p
     exact ⟨g,g.2,by rw[map_pow]⟩
  have hAQ:∀ a∈A,∃ a'∈A,ZG B a=ZG B a' ^p:=
    fun a ha=>cT ha
  have kC:Zu (fun z:A.map (ZG B)=>
      (⟨(z:G⧸B)^p,pow_mem z.2 p⟩:A.map (ZG B))):=by
    rintro ⟨y,hy⟩
    obtain ⟨a,ha,rfl⟩:=Zp.mp hy
    obtain ⟨a',vY,he⟩:=hAQ a ha
    exact ⟨⟨ZG B a',V9 _ vY⟩,Zn he.symm⟩
  have eW:=Finite.injective_iff_surjective.mpr kC
  intro a ha
  rw[← kD]
  by_contra d6
  obtain ⟨k,hk⟩:=(Z8 hG).to_quotient B (ZG B a)
  have nZ:∃ k,ZG B a^p^k=1:=⟨k,hk⟩
  obtain ⟨k0,n8,oD⟩:∃ k0,ZG B a^p^k0=1∧
      ∀ j<k0,ZG B a^p^j≠1:=
    ⟨Nat.find nZ,Nat.find_spec nZ,fun j hj=>Nat.find_min nZ hj⟩
  have C7:k0≠0:=by
   rintro rfl
   rw[XC,pow_one]at n8
   exact d6 n8
  have hz:(ZG B a^p^(k0 - 1))^p=1:=by
   rw[← WP, ← Xq,show k0 - 1+1=k0 by omega,n8]
  have hzA:ZG B a^p^(k0 - 1)∈A.map (ZG B):=
    pow_mem (V9 _ ha) _
  have heq:(⟨_,hzA⟩:A.map (ZG B))=⟨1,one_mem _⟩:=by
   apply eW
   apply Zn
   show (ZG B a^p^(k0 - 1))^p=(1:G⧸B)^p
   rw[hz,one_pow]
  exact oD (k0 - 1) (by omega) (congrArg Y0 heq)
def dK (p:ℕ) (G:Type u) [Group G]:ℕ→ Subgroup G
  | 0=>bZ p G
  | w+1=>lcs G (w+2)⊔ZA (ZF (fun g:lcs G (w+1)=> (g:G)^p))
lemma dD (p:ℕ):∀ w,lcs G (w+1)≤dK p G w
  | 0=>by
    show lcs G 1≤bZ p G
    rw[← dG]
    exact YA
  | _+1=>Wq
lemma p7 (p:ℕ) (w:ℕ):dK p G (w+1)≤lcs G (w+1):=by
 show lcs G (w+2)⊔ZA (ZF (fun g:lcs G (w+1)=> (g:G)^p))≤
   lcs G (w+1)
 refine sup_le (a9 (by omega)) ?_
 rw[ZE]
 rintro _ ⟨g,rfl⟩
 exact pow_mem g.2 p
lemma sD (p:ℕ):∀ (w:ℕ) (x:G),x∈lcs G w→x^p∈dK p G w
  | 0,x,_=>f8 p x
  | w+1,x,hx =>ZO (ZD ⟨⟨x,hx⟩,rfl⟩)
lemma j6 (p:ℕ) (w:ℕ) (T:Set G) (hT:T⊆lcs G w):
    (ZA T⊔dK p G w).Normal:=by
 rcases w with _ | w
 · exact r7 ((dD p 0).trans YA)
 · exact ew (n:=w+1) ((dD p (w+1)).trans YA)
     (sup_le ((ZE _).mpr hT) (p7 p w))
lemma BJ [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) (w:ℕ)
    (T:Set G) (hT:T⊆lcs G (w+1))
    (h:lcs G (w+1)≤ZA T⊔dK p G (w+1)):
    lcs G (w+1)≤ZA T⊔lcs G (w+2):=by
 have hN:(ZA T⊔lcs G (w+2)).Normal:=
   ew (n:=w+1) YA
     (sup_le ((ZE _).mpr hT) (a9 (by omega)))
 refine Dx hp hG (lcs G (w+1)) _ ?_ ?_
 · intro x hx y hy
   have h1:=d8 hx hy
   exact ZO
     (a9 (D:=G) (show w+2≤w+1+(w+1)+1 by omega) h1)
 · rw[sup_assoc]
   exact h
lemma lQ [Finite G] {p:ℕ} (hp:0<p) (M:Subgroup G) (x:ℕ→G)
    (hN:∀ j,(ZA (x '' ZI j)⊔M).Normal) (Mc:∀ j,x j^p∈M):
    ∀ j,ZB (ZA (x '' ZI j)⊔M:Subgroup G)≤p^j*ZB M:=by
 intro j
 induction j with
 | zero=>
   have cT:ZA (x '' ZI 0)⊔M≤M:=by
    refine sup_le ?_ YI
    rw[ZE]
    rintro _ ⟨i,hi,rfl⟩
    exact absurd (Y3.mp hi) (Xt i)
   rw[XC,Ws]
   exact YK cT
 | succ j ih=>
   have:=hN j
   have cT:ZA (x '' ZI (j+1))⊔M≤
       (ZA (x '' ZI j)⊔M)⊔YY (x j):=by
    refine sup_le ?_ (YA.trans Wq)
    rw[ZE]
    rintro _ ⟨i,hi,rfl⟩
    have gJ:i<j+1:=Y3.mp hi
    by_cases hij:i<j
    · exact ZL (ZL
        (ZD ⟨i,Y3.mpr hij,rfl⟩))
    · rw[show i=j by omega]
      exact ZO (Xn (x j))
   have h1:=YK cT
   have h2:=s6 (K:=ZA (x '' ZI j)⊔M) hp
     (ZO (Mc j))
   have h3:p*ZB (ZA (x '' ZI j)⊔M:Subgroup G)≤
       p*(p^j*ZB M):=Zt YI ih
   have e:p*(p^j*ZB M)=p^(j+1)*ZB M:=by
    rw[Xq]
    ring
   rw[← e]
   exact h1.trans (h2.trans h3)
end Frattini
section Greedy
variable {G:Type u} [Group G]
open Classical in
noncomputable def dE (c:ℕ→G) (K:Subgroup G):ℕ→Finset ℕ
  | 0=> ∅
  | j +1=>if c j∈ZA (c '' (dE c K j:Set ℕ))⊔K then dE c K j
      else insert j (dE c K j)
lemma q5 (c:ℕ→G) (K:Subgroup G) (j:ℕ):
    (dE c K (j+1)=dE c K j∧
      c j∈ZA (c '' (dE c K j:Set ℕ))⊔K)∨
    (dE c K (j+1)=insert j (dE c K j)∧
      c j∉ZA (c '' (dE c K j:Set ℕ))⊔K):=by
 by_cases h:c j∈ZA (c '' (dE c K j:Set ℕ))⊔K
 · left
   refine ⟨?_,h⟩
   simp only[dE,if_pos h]
 · right
   refine ⟨?_,h⟩
   simp only[dE,if_neg h]
lemma qB (c:ℕ→G) (K:Subgroup G):∀ j,∀ i∈dE c K j,i<j
  | 0,i,hi=>by simp[dE]at hi
  | j +1,i,hi=>by
    rcases q5 c K j with ⟨h, -⟩ | ⟨h, -⟩
    · rw[h]at hi
      exact OW (qB c K j i hi)
    · rw[h,P6]at hi
      rcases hi with rfl | hi
      · exact Xh _
      · exact OW (qB c K j i hi)
lemma rL (c:ℕ→G) (K:Subgroup G):
    ∀ d j i,i<j→(i∈dE c K (j+d)↔i∈dE c K j)
  | 0,_,_,_=>Vt
  | d + 1,j,i,hij=>by
    rw[← rL c K d j i hij,show j+(d+1)=j+d+1 by omega]
    rcases q5 c K (j+d) with ⟨h, -⟩ | ⟨h, -⟩
    · rw[h]
    · rw [h,P6]
      constructor
      · rintro (h' | h')
        · exact absurd h' (by omega)
        · exact h'
      · exact XU
lemma L7 (c:ℕ→G) (K:Subgroup G):
    ∀ j,∀ i<j,c i∈ZA (c '' (dE c K j:Set ℕ))⊔K
  | 0,i,hi=>absurd hi (Xt i)
  | j + 1,i,hi=>by
    have qg:ZA (c '' (dE c K j:Set ℕ))⊔K≤
        ZA (c '' (dE c K (j+1):Set ℕ))⊔K:=by
     refine sup_le_sup_right (ZW (TI ?_)) K
     intro x hx
     rcases q5 c K j with ⟨h, -⟩ | ⟨h, -⟩
     · rw[h]
       exact hx
     · rw[h,V5]
       exact U8 _ hx
    by_cases hij:i<j
    · exact qg (L7 c K j i hij)
    · have abe:i=j:=by omega
      subst abe
      rcases q5 c K i with ⟨-,h'⟩ | ⟨h, -⟩
      · exact qg h'
      · refine ZL (ZD ⟨i,?_,rfl⟩)
        rw[h,V5]
        exact RW _ _
lemma aaY (c:ℕ→G) (K:Subgroup G) {j i:ℕ} (hi:i∈dE c K j):
    c i∉ZA (c '' (dE c K i:Set ℕ))⊔K:=by
 have hij:=qB c K j i hi
 obtain ⟨d,rfl⟩:∃ d,j=i+1+d:=⟨j - (i+1),by omega⟩
 have h1:i∈dE c K (i+1):=
   (rL c K d (i+1) i (Xh i)).mp hi
 rcases q5 c K i with ⟨h, -⟩ | ⟨-,h'⟩
 · rw[h]at h1
   exact absurd (qB c K i i h1) (Ut i)
 · exact h'
noncomputable def ez (S:Finset ℕ) (i:ℕ):ℕ:=
  if h:i<S.card then S.orderEmbOfFin rfl ⟨i,h⟩ else 0
lemma yI (S:Finset ℕ) {i:ℕ} (h:i<S.card):ez S i∈S:=by
 unfold ez
 rw[dif_pos h]
 exact Finset.orderEmbOfFin_mem S rfl _
lemma BH (S:Finset ℕ) {i j:ℕ} (hij:i<j) (hj:j<S.card):
    ez S i<ez S j:=by
 unfold ez
 rw[dif_pos (U7 hij hj),dif_pos hj]
 exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)
lemma acE (S:Finset ℕ) {i j:ℕ} (hij:i≤j) (hj:j<S.card):
    ez S i≤ez S j:=by
 rcases Xc i j with h | h
 · exact (BH S h hj).le
 · have abe:i=j:=by omega
   subst abe
   exact YI
lemma abD (S:Finset ℕ) {i j:ℕ} (hi:i<S.card) (hj:j<S.card)
    (h:ez S i=ez S j):i=j:=by
 rcases UC i j with h' | h' | h'
 · exact absurd h (BH S h' hj).ne
 · exact h'
 · exact absurd h (BH S h' hi).ne'
lemma aay (S:Finset ℕ) {x:ℕ} (hx:x∈S):∃ i<S.card,ez S i=x:=by
 have hr :x∈ZF (S.orderEmbOfFin rfl):=by
  rw[Vk]
  exact hx
 obtain ⟨⟨i,hi⟩,rfl⟩:=hr
 refine ⟨i,hi,?_⟩
 unfold ez
 rw[dif_pos hi]
structure lR (G:Type u) where
  r :ℕ
  x:ℕ→G
  lW:ℕ→ℕ
  gN:ℕ→ℕ
noncomputable def jT (c:ℕ→G) (K:Subgroup G) (N:ℕ) (pa co:ℕ→ℕ):lR G where
  r :=(dE c K N).card
  x:= fun i=>if i< (dE c K N).card then c (ez (dE c K N) i) else 1
  lW:= fun i=>pa (ez (dE c K N) i)
  gN:= fun i=>co (ez (dE c K N) i)
variable (c:ℕ→G) (K:Subgroup G) (N:ℕ) (pa co:ℕ→ℕ)
lemma DU {i:ℕ} (hi:i< (dE c K N).card):
    (jT c K N pa co).x i= c (ez (dE c K N) i):=if_pos hi
lemma Qz (i:ℕ):
    (jT c K N pa co).x i= c (ez (dE c K N) i)∨(jT c K N pa co).x i=1:=by
 by_cases hi:i< (dE c K N).card
 · exact XD (if_pos hi)
 · exact XU (if_neg hi)
lemma DG {i i':ℕ} (hi:i< (dE c K N).card) (gJ:i'< i):
    ez (dE c K N) i'∈dE c K (ez (dE c K N) i):=by
 have h1:=BH (dE c K N) gJ hi
 have h2:=qB c K N _ (yI _ hi)
 have h3:=yI (dE c K N) (U7 gJ hi)
 have h4:=rL c K (N - ez (dE c K N) i) (ez (dE c K N) i) _ h1
 rw[show ez (dE c K N) i+(N - ez (dE c K N) i)=N by omega]at h4
 exact h4.mp h3
lemma v9 {i:ℕ} (hi:i< (jT c K N pa co).r):
    (jT c K N pa co).x i∉ZA ((jT c K N pa co).x '' ZI i)⊔K:=by
 intro cO
 have gJ:i< (dE c K N).card:=hi
 rw[DU c K N pa co gJ]at cO
 apply aaY c K (yI (dE c K N) gJ)
 refine (sup_le_sup_right (ZW ?_) K) cO
 rintro _ ⟨i',NY,rfl⟩
 have aau:i'< i:=NY
 refine ⟨ez (dE c K N) i',DG c K N gJ aau,?_⟩
 exact (DU c K N pa co (U7 aau gJ)).symm
lemma Ed {J:ℕ} (hJ:J≤N) {j:ℕ} (hj:j<J):
    c j∈ZA ((jT c K N pa co).x ''
      {i | i< (dE c K N).card∧ez (dE c K N) i<J})⊔K:=by
  refine (sup_le_sup_right (ZW ?_) K) (L7 c K J j hj)
  rintro _ ⟨y,hy,rfl⟩
  have hyJ:y<J:=qB c K J y hy
  have hyS:y∈dE c K N:=by
   have h1:=rL c K (N - J) J y hyJ
   rw[show J+(N - J)=N by omega]at h1
   exact h1.mpr hy
  obtain ⟨i,hi,rfl⟩:=aay _ hyS
  exact ⟨i,⟨hi,hyJ⟩,DU c K N pa co hi⟩
lemma ML {j:ℕ} (hj:j<N):
    c j∈ZA ((jT c K N pa co).x '' ZI (jT c K N pa co).r)⊔K:=by
 refine (sup_le_sup_right (ZW ?_) K) (Ed c K N pa co YI hj)
 rintro _ ⟨i,⟨hi, -⟩,rfl⟩
 exact ⟨i,hi,rfl⟩
end Greedy
section TheoremL
variable {G:Type u} [Group G]
def xT (s:ℕ) (u:ℕ→G):ℕ→ Set G
  | 0=> ∅
  | 1=> (fun ab:ℕ×ℕ=> ⁅u ab.1,u ab.2⁆) '' {ab | ab.1<ab.2∧ab.2<s}
  | w+2=> {x | ∃ y∈ZA (xT s u (w+1)),∃ b<s,x =⁅y,u b⁆}
lemma IT (s:ℕ) (u:ℕ→G):∀ w,xT s u (w+1)⊆(lcs G (w+1):Set G)
  | 0=>by
    rintro _ ⟨ab, -,rfl⟩
    exact cI _ _
  | w+1=>by
    rintro _ ⟨y,hy,b, -,rfl⟩
    have Qd:y∈lcs G (w+1):=(ZE _).mpr (IT s u w) hy
    exact a8 Qd _
lemma abW (s:ℕ) (u:ℕ→G) (H1:Set G)
    (Aa:ZA H1⊔lcs G 1=⊤)
    (dC:lcs G 1≤ZA (xT s u 1)⊔lcs G 2):
    ∀ w,1≤w→lcs G w≤ZA (xT s u w)⊔lcs G (w+1):=by
 refine Mh s u H1 {ab | ab.1<ab.2∧ab.2<s} (xT s u) (fun ab hab=>hab) rfl
   ?_ Aa ?_ ?_ ?_
 · intro w hw x hx
   obtain ⟨w',rfl⟩:∃ w',w=w'+1:=⟨w - 1,by omega⟩
   exact hx
 · intro x _ y _
   exact dC (cI x y)
 · intro ab hab k hk
   have k4:k<s:=Vr hk hab.2
   refine ZL (ZD ?_)
   show ⁅⁅u ab.1,u ab.2⁆,u k⁆∈xT s u (0+2)
   exact ⟨⁅u ab.1,u ab.2⁆,ZD ⟨ab,hab,rfl⟩,k,k4,rfl⟩
 · intro w hw x hx k hk
   obtain ⟨w',rfl⟩:∃ w',w=w'+1:=⟨w - 1,by omega⟩
   refine ZL (ZD ?_)
   show ⁅x,u k⁆∈xT s u (w'+2)
   exact ⟨x,ZD hx,k,hk,rfl⟩
end TheoremL
section Layers2
variable {G:Type u} [Group G]
def f7 (s w j:ℕ):ℕ:=if w=0 then j % s else j/s
def fO (s w j:ℕ):ℕ:=if w=0 then j/s else j % s
def dS (s:ℕ) (u:ℕ→G) (w:ℕ) (L:lR G) (j:ℕ):G:=
  if (w=0∧¬ f7 s w j<fO s w j)∨(w=1∧L.gN (f7 s w j)<fO s w j) then 1
  else ⁅L.x (f7 s w j),u (fO s w j)⁆
def cN (s w:ℕ) (L:lR G):ℕ:=if w=0 then s*s else L.r*s
lemma u8 {s j:ℕ}:f7 s 0 j=j % s:=if_pos rfl
lemma u7 {s j:ℕ}:fO s 0 j=j/s:=if_pos rfl
lemma EU {s:ℕ} {L:lR G}:cN s 0 L=s*s:=if_pos rfl
lemma Lb {s w j:ℕ} (hw:w≠0):f7 s w j=j/s:=if_neg hw
lemma K5 {s w j:ℕ} (hw:w≠0):fO s w j=j % s:=if_neg hw
lemma acY {s w:ℕ} {L:lR G} (hw:w≠0):cN s w L=L.r*s:=if_neg hw
lemma abt (s:ℕ) (u:ℕ→G) (w:ℕ) (L:lR G) (j:ℕ)
    (h:¬ (w=0∧L.gN (j/s)<j % s)):
    dS s u (w+1) L j=⁅L.x (j/s),u (j % s)⁆:=by
 unfold dS
 have hn:¬ ((w+1=0∧¬ f7 s (w+1) j<fO s (w+1) j)∨
     (w+1=1∧L.gN (f7 s (w+1) j)<fO s (w+1) j)):=by
  rintro (h' | h')
  · exact absurd h'.1 (by omega)
  · rw[Lb (show w+1≠0 by omega),K5 (show w+1≠0 by omega)]at h'
    obtain ⟨n5,jN⟩:=h'
    exact h ⟨by omega,jN⟩
 rw[if_neg hn,Lb (show w+1≠0 by omega),K5 (show w+1≠0 by omega)]
lemma Jg (s:ℕ) (u:ℕ→G) (L:lR G) {j:ℕ} (h:j % s<j/s):
    dS s u 0 L j=⁅L.x (j % s),u (j/s)⁆:=by
 unfold dS
 have hn:¬ (((0:ℕ)=0∧¬ f7 s 0 j<fO s 0 j)∨
     ((0:ℕ)=1∧L.gN (f7 s 0 j)<fO s 0 j)):=by
  rintro (h' | h')
  · exact h'.2 (by rw[u8,u7]; exact h)
  · exact Nat.zero_ne_one h'.1
 rw[if_neg hn,u8,u7]
lemma aao {s A a b:ℕ} (ha:a<A) (hb:b<s):a*s+b<A*s:=
  lt_of_lt_of_le (Vm hb _)
    (by rw[← Nat.succ_mul]; exact Za _ ha)
lemma Cj {s a b:ℕ} (hb:b<s):(a*s+b)/s=a:=by
 rw[add_comm,Nat.add_mul_div_right _ _ (by omega:0<s),Nat.div_eq_of_lt hb,zero_add]
lemma B7 {s a b:ℕ} (hb:b<s):(a*s+b) % s=b:=by
 rw[add_comm,Nat.add_mul_mod_self_right,WD hb]
lemma Nb (s:ℕ) (u:ℕ→G) (hs:0<s) (w:ℕ) (L:lR G)
    (hr :w=0→s≤L.r) (K:Subgroup G) {i:ℕ}
    (hi:i< (jT (dS s u w L) K (cN s w L) (f7 s w) (fO s w)).r):
    (jT (dS s u w L) K (cN s w L) (f7 s w) (fO s w)).lW i<L.r∧
    (jT (dS s u w L) K (cN s w L) (f7 s w) (fO s w)).gN i<s∧
    (w =0→(jT (dS s u w L) K (cN s w L) (f7 s w) (fO s w)).lW i<
      (jT (dS s u w L) K (cN s w L) (f7 s w) (fO s w)).gN i)∧
    (jT (dS s u w L) K (cN s w L) (f7 s w) (fO s w)).x i=
      ⁅L.x ((jT (dS s u w L) K (cN s w L) (f7 s w) (fO s w)).lW i),
        u ((jT (dS s u w L) K (cN s w L) (f7 s w) (fO s w)).gN i)⁆:=by
 have jw:=v9 (dS s u w L) K (cN s w L) (f7 s w) (fO s w) hi
 have gJ:i< (dE (dS s u w L) K (cN s w L)).card:=hi
 have hj:=qB (dS s u w L) K (cN s w L) _ (yI _ gJ)
 have hx:=DU (dS s u w L) K (cN s w L) (f7 s w) (fO s w) gJ
 have d6:dS s u w L (ez (dE (dS s u w L) K (cN s w L)) i)≠1:=by
  intro h1
  apply jw
  rw[hx,h1]
  exact one_mem _
 have e1:(jT (dS s u w L) K (cN s w L) (f7 s w) (fO s w)).lW i=
     f7 s w (ez (dE (dS s u w L) K (cN s w L)) i):=rfl
 have e2:(jT (dS s u w L) K (cN s w L) (f7 s w) (fO s w)).gN i=
     fO s w (ez (dE (dS s u w L) K (cN s w L)) i):=rfl
 rw[e1,e2,hx]
 generalize ez (dE (dS s u w L) K (cN s w L)) i=j at hj d6⊢
 have adl:¬ ((w=0∧¬ f7 s w j<fO s w j)∨
     (w=1∧L.gN (f7 s w j)<fO s w j)):=by
  intro hc
  apply d6
  unfold dS
  rw[if_pos hc]
 have hcv:¬ (w=0∧¬ f7 s w j<fO s w j):= fun hc=>adl (XD hc)
 have aeD:dS s u w L j=⁅L.x (f7 s w j),u (fO s w j)⁆:=by
  unfold dS
  rw[if_neg adl]
 refine ⟨?_,?_,?_,aeD⟩
 · by_cases hw:w=0
   · subst hw
     rw[u8]
     have h1:j % s<s:=VY _ hs
     have h2:=hr rfl
     omega
   · rw[acY hw]at hj
     rw[Lb hw]
     exact (VT hs).mpr hj
 · by_cases hw:w=0
   · subst hw
     rw[EU]at hj
     rw[u7]
     exact (VT hs).mpr hj
   · rw[K5 hw]
     exact VY _ hs
 · intro hw
   by_contra hc
   exact hcv ⟨hw,hc⟩
lemma QE (s:ℕ) (u:ℕ→G) (L:lR G) (K:Subgroup G) {i:ℕ}
    (hi:i< (jT (dS s u 1 L) K (cN s 1 L) (f7 s 1) (fO s 1)).r):
    ¬ L.gN ((jT (dS s u 1 L) K (cN s 1 L) (f7 s 1) (fO s 1)).lW i)<
      (jT (dS s u 1 L) K (cN s 1 L) (f7 s 1) (fO s 1)).gN i:=by
 have jw:=v9 (dS s u 1 L) K (cN s 1 L) (f7 s 1) (fO s 1) hi
 have gJ:i< (dE (dS s u 1 L) K (cN s 1 L)).card:=hi
 have hx:=DU (dS s u 1 L) K (cN s 1 L) (f7 s 1) (fO s 1) gJ
 intro f9
 apply jw
 rw[hx]
 have hc:((1:ℕ)=0∧¬ f7 s 1 (ez (dE (dS s u 1 L) K (cN s 1 L)) i)<
     fO s 1 (ez (dE (dS s u 1 L) K (cN s 1 L)) i))∨
     ((1:ℕ)=1∧L.gN (f7 s 1 (ez (dE (dS s u 1 L) K (cN s 1 L)) i))<
       fO s 1 (ez (dE (dS s u 1 L) K (cN s 1 L)) i)):=XU ⟨rfl,f9⟩
 have h1:dS s u 1 L (ez (dE (dS s u 1 L) K (cN s 1 L)) i)=1:=if_pos hc
 rw[h1]
 exact one_mem _
lemma zV (g y:G) (hg:g∈lcs G 1) (n:ℕ):
    ⁅g^n,y⁆*(⁅g,y⁆^n)⁻¹∈lcs G 3:=by
 induction n with
 | zero=>simp
 | succ n ih=>
   have hc:⁅g,⁅g^n,y⁆⁆∈lcs G 3:=
     a9 (show 3≤1+(1+1)+1 by omega)
       (d8 hg (a8 (pow_mem hg n) y))
   have e:⁅g^(n+1),y⁆*(⁅g,y⁆^(n+1))⁻¹=
       ⁅g,⁅g^n,y⁆⁆*(⁅g^n,y⁆*(⁅g,y⁆^n)⁻¹):=by
    rw[Vh g n,g6,Xq]
    group
   rw[e]
   exact Yw _ hc ih
lemma Nd (p:ℕ) (z:G) (hz:z∈dK p G 1) (g:G):⁅z,g⁆∈dK p G 2:=by
 haveI:(dK p G 2).Normal:=
   ew (n:=2) (dD p 2) (p7 p 1)
 have cT:dK p G 1≤zn (dK p G 2) g:=by
  show lcs G 2⊔ZA (ZF (fun y:lcs G 1=> (y:G)^p))≤_
  refine sup_le ?_ ?_
  · intro x hx
    exact nJ.mpr (dD p 2 (bD g hx))
  · rw [ZE]
    rintro _ ⟨y,rfl⟩
    apply nJ.mpr
    apply b7
    have h1:=zV (y:G) g y.2 p
    have h2:⁅(y:G),g⁆^p∈dK p G 2:=
      sD p 2 _ (a8 y.2 g)
    have e:⁅(y:G)^p,g⁆=⁅(y:G)^p,g⁆*(⁅(y:G),g⁆^p)⁻¹*⁅(y:G),g⁆^p:=by
     group
    rw[e]
    exact Yw _ (dD p 2 h1) h2
 exact b7 (nJ.mp (cT hz))
noncomputable def aZ (p s:ℕ) (u:ℕ→G) (L0:lR G):ℕ→lR G
  | 0=>L0
  | w +1=>jT (dS s u w (aZ p s u L0 w)) (dK p G (w+1)) (cN s w (aZ p s u L0 w))
      (f7 s w) (fO s w)
variable (p s:ℕ) (u:ℕ→G) (L0:lR G)
lemma qU (w:ℕ):
    aZ p s u L0 (w+1)=jT (dS s u w (aZ p s u L0 w)) (dK p G (w+1))
      (cN s w (aZ p s u L0 w)) (f7 s w) (fO s w):=rfl
lemma xQ:
    aZ p s u L0 1=jT (dS s u 0 L0) (dK p G 1) (cN s 0 L0) (f7 s 0) (fO s 0):=rfl
lemma oA :∀ w i,(aZ p s u L0 w).x i∈lcs G w
  | 0,i=>by
    rw[lcs_zero]
    exact ZQ _
  | w + 1,i=>by
    rw[qU]
    rcases Qz (dS s u w (aZ p s u L0 w)) (dK p G (w+1))
        (cN s w (aZ p s u L0 w)) (f7 s w) (fO s w) i with h | h
    · rw[h]
      unfold dS
      split_ifs
      · exact one_mem _
      · exact a8 (oA w _) _
    · rw[h]
      exact one_mem _
lemma KJ (w:ℕ) {i:ℕ} (hi:i< (aZ p s u L0 (w+1)).r):
    (aZ p s u L0 (w+1)).x i∉
      ZA ((aZ p s u L0 (w+1)).x '' ZI i)⊔dK p G (w+1):=by
 rw[qU]at hi⊢
 exact v9 _ _ _ _ _ hi
lemma mC (hs:0<s) (kG:s≤L0.r) (w:ℕ) {i:ℕ}
    (hi:i< (aZ p s u L0 (w+1)).r):
    (aZ p s u L0 (w+1)).lW i< (aZ p s u L0 w).r∧(aZ p s u L0 (w+1)).gN i<s∧
    (w=0→(aZ p s u L0 (w+1)).lW i< (aZ p s u L0 (w+1)).gN i)∧
    (aZ p s u L0 (w+1)).x i=⁅(aZ p s u L0 w).x ((aZ p s u L0 (w+1)).lW i),
      u ((aZ p s u L0 (w+1)).gN i)⁆:=by
 rw[qU]at hi⊢
 exact Nb s u hs w (aZ p s u L0 w) (fun hw=>by subst hw; exact kG) _ hi
lemma A8 (hs:0<s) (w:ℕ) {a b:ℕ} (ha:a< (aZ p s u L0 (w+1)).r)
    (hb:b<s) (hw:¬ (w=0∧(aZ p s u L0 (w+1)).gN a<b)):
    ⁅(aZ p s u L0 (w+1)).x a,u b⁆∈ZA ((aZ p s u L0 (w+1+1)).x ''
      ZI (aZ p s u L0 (w+1+1)).r)⊔dK p G (w+1+1):=by
 have hj:a*s+b<cN s (w+1) (aZ p s u L0 (w+1)):=by
  rw[acY (show w+1≠0 by omega)]
  exact aao ha hb
 have hv:dS s u (w+1) (aZ p s u L0 (w+1)) (a*s+b)=
     ⁅(aZ p s u L0 (w+1)).x a,u b⁆:=by
  have Gk:¬ (w=0∧(aZ p s u L0 (w+1)).gN ((a*s+b)/s)< (a*s+b) % s):=by
   rw[Cj hb,B7 hb]
   exact hw
  rw[abt s u w _ _ Gk,Cj hb,B7 hb]
 rw[← hv,qU p s u L0 (w+1)]
 exact ML _ _ _ _ _ hj
lemma aam {i:ℕ} (hi:i< (aZ p s u L0 2).r):
    (aZ p s u L0 2).gN i≤(aZ p s u L0 1).gN ((aZ p s u L0 2).lW i):=
  not_lt.mp (QE s u (aZ p s u L0 1) (dK p G 2) (i:=i) hi)
lemma nD (hs:0<s) (kV:∀ a<s,L0.x a=u a) {k:ℕ} (hk:k≤ s)
    {a b:ℕ} (hab:a<b) (hb:b<k):
    ⁅u a,u b⁆∈ZA ((aZ p s u L0 1).x ''
      {i | i< (aZ p s u L0 1).r∧(aZ p s u L0 1).gN i<k})⊔dK p G 1:=by
  have Ml:b<s:=lt_of_lt_of_le hb hk
  have has:a<s:=U7 hab Ml
  have hJ:k*s≤ cN s 0 L0:=by
   rw[EU]
   exact Za s hk
  have hj:b*s+a<k*s:=aao hb has
  have hv:dS s u 0 L0 (b*s+a)=⁅u a,u b⁆:=by
   rw [Jg s u L0 (j:=b*s+a) (by rw[B7 has,Cj has]; exact hab),
     B7 has,
     Cj has,kV a has]
  rw[← hv,xQ]
  refine (sup_le_sup_right (ZW ?_) _)
    (Ed (dS s u 0 L0) (dK p G 1) (cN s 0 L0) (f7 s 0) (fO s 0) hJ hj)
  rintro _ ⟨i,⟨hi,hik⟩,rfl⟩
  refine ⟨i,⟨hi,?_⟩,rfl⟩
  show fO s 0 (ez _ i)<k
  rw[u7]
  exact (VT hs).mpr hik
lemma Ni (hs:0<s) (kG:s≤L0.r) (kV:∀ a<s,L0.x a=u a):
    ∀ b,b<s→∀ a,a< (aZ p s u L0 1).r→⁅(aZ p s u L0 1).x a,u b⁆∈
      ZA ((aZ p s u L0 2).x '' ZI (aZ p s u L0 2).r)⊔dK p G 2:=by
 intro b
 induction b using UQ with
 | _ b ih =>
   intro hb a ha
   have hN:(ZA ((aZ p s u L0 2).x '' ZI (aZ p s u L0 2).r)⊔
       dK p G 2).Normal:=
     j6 p 2 _ (by rintro _ ⟨i, -,rfl⟩; exact oA p s u L0 2 i)
   by_cases hab:(aZ p s u L0 1).gN a<b
   · have hg:=mC p s u L0 hs kG 0 ha
     have hk:(aZ p s u L0 1).gN a<s:=hg.2.1
     have hfk:(aZ p s u L0 1).lW a< (aZ p s u L0 1).gN a:=hg.2.2.1 rfl
     have hxa:(aZ p s u L0 1).x a=
         ⁅L0.x ((aZ p s u L0 1).lW a),u ((aZ p s u L0 1).gN a)⁆:=hg.2.2.2
     rw[kV ((aZ p s u L0 1).lW a) (by omega)]at hxa
     rw[hxa]
     have hKn:(ZA ((aZ p s u L0 1).x '' {i | i< (aZ p s u L0 1).r∧
         (aZ p s u L0 1).gN i<b+1})⊔dK p G 1).Normal:=
       j6 p 1 _ (by rintro _ ⟨i, -,rfl⟩; exact oA p s u L0 1 i)
     have hKM:∀ c,c<b→∀ z∈ZA ((aZ p s u L0 1).x '' {i |
         i< (aZ p s u L0 1).r∧(aZ p s u L0 1).gN i<b+1})⊔dK p G 1,
         ⁅z,u c⁆∈ZA ((aZ p s u L0 2).x '' ZI (aZ p s u L0 2).r)⊔
           dK p G 2:=by
       intro c hc
       haveI:=hN
       refine kP ?_ ?_
       · rintro _ ⟨i,⟨hi, -⟩,rfl⟩
         exact ih c hc (by omega) i hi
       · intro z hz
         exact ZO (Nd p z hz (u c))
     haveI:=hN
     haveI:=hKn
     exact uO _ _ _
       (nD p s u L0 hs kV (show b+1≤ s by omega) hab (Xh b))
       (hKM _ (by omega))
       (b7 (nD p s u L0 hs kV (show b+1≤ s by omega)
         (show (aZ p s u L0 1).lW a<b by omega) (Xh b)))
       (hKM _ hab)
   · exact A8 p s u L0 hs 0 ha hb (fun h=>hab h.2)
lemma Qj [Finite G] {m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) (hs:0<s)
    (kV:∀ a<s,L0.x a=u a)
    (Aa:ZA (L0.x '' ZI L0.r)⊔lcs G 1=⊤)
    (dC:lcs G 1≤ZA (xT s u 1)⊔lcs G 2) (kG:s≤L0.r):
    ∀ w,lcs G (w+1)≤ZA ((aZ p s u L0 (w+1)).x ''
      ZI (aZ p s u L0 (w+1)).r)⊔lcs G (w+2):=by
 have hT:=abW s u (L0.x '' ZI L0.r) Aa dC
 have gX:∀ w,(aZ p s u L0 (w+1)).x '' ZI (aZ p s u L0 (w+1)).r⊆
     (lcs G (w+1):Set G):=by
  rintro w _ ⟨i, -,rfl⟩
  exact oA p s u L0 (w+1) i
 intro w
 induction w with
 | zero=>
   apply BJ hp hG 0 _ (gX 0)
   refine (hT 1 YI).trans (sup_le ?_ ((dD p 1).trans YA))
   rw[ZE]
   rintro _ ⟨ab,hab,rfl⟩
   have h1:=nD p s u L0 hs kV YI hab.1 hab.2
   exact (sup_le_sup_right (ZW (TI (fun i hi=>hi.1))) _) h1
 | succ w ih =>
   apply BJ hp hG (w+1) _ (gX (w+1))
   have hN:=j6 p (w+1+1)
     ((aZ p s u L0 (w+1+1)).x '' ZI (aZ p s u L0 (w+1+1)).r) (gX (w+1))
   refine (hT (w+1+1) (by omega)).trans
     (sup_le ?_ ((dD p (w+1+1)).trans YA))
   rw[ZE]
   rintro _ ⟨y,hy,b,hb,rfl⟩
   have hy1:=ih ((ZE _).mpr (IT s u w) hy)
   have cT : ZA ((aZ p s u L0 (w+1)).x '' ZI (aZ p s u L0 (w+1)).r)⊔
       lcs G (w+2)≤zn (ZA ((aZ p s u L0 (w+1+1)).x ''
         ZI (aZ p s u L0 (w+1+1)).r)⊔dK p G (w+1+1)) (u b):=by
    refine sup_le ?_ ?_
    · rw [ZE]
      rintro _ ⟨a,ha,rfl⟩
      have o3:⁅(aZ p s u L0 (w+1)).x a,u b⁆∈ZA
          ((aZ p s u L0 (w+1+1)).x '' ZI (aZ p s u L0 (w+1+1)).r)⊔
            dK p G (w+1+1):=by
       rcases Yl w with hw | hw
       · subst hw
         exact Ni p s u L0 hs kG kV b hb a ha
       · exact A8 p s u L0 hs w ha hb (fun h=>by omega)
      exact nJ.mpr (b7 o3)
    · intro g hg
      exact nJ.mpr (ZO
        ((dD p (w+1+1)) (bD (u b) hg)))
   exact b7 (nJ.mp (cT hy1))
end Layers2
section Layer0
noncomputable def Jq (G:Type u) [Group G] [Finite G] (j:ℕ):G:=
  if h:j<ZB G then (WI G).symm ⟨j,h⟩ else 1
variable {G:Type u} [Group G] [Finite G]
lemma Q8 (g:G):∃ j<ZB G,Jq G j=g:=by
 refine ⟨(WI G g).val,(WI G g).isLt,?_⟩
 unfold Jq
 rw[dif_pos (WI G g).isLt]
 simp
noncomputable abbrev wI (p s:ℕ) (u:ℕ→G):lR G:=
  jT (Jq G) (ZA (u '' ZI s)⊔bZ p G) (ZB G) id id
noncomputable def gG (p s:ℕ) (u:ℕ→G):lR G where
  r :=s+(wI p s u).r
  x:= fun i=>if i<s then u i else (wI p s u).x (i - s)
  lW:=id
  gN:=id
variable (p s:ℕ) (u:ℕ→G)
lemma oH {i:ℕ} (h:i<s):(gG p s u).x i=u i:=if_pos h
lemma DB {i:ℕ} (h:¬ i<s):(gG p s u).x i=(wI p s u).x (i - s):=if_neg h
lemma aaO (hu:∀ k<s,u k∉ZA (u '' ZI k)⊔bZ p G) {i:ℕ}
    (hi:i< (gG p s u).r):
    (gG p s u).x i∉ZA ((gG p s u).x '' ZI i)⊔bZ p G:=by
 by_cases L9:i<s
 · rw[oH p s u L9]
   intro cO
   apply hu i L9
   refine (sup_le_sup_right (ZW ?_) _) cO
   rintro _ ⟨i',gJ,rfl⟩
   have NY:i'< i:=gJ
   exact ⟨i',gJ,(oH p s u (U7 NY L9)).symm⟩
 · rw [DB p s u L9]
   intro cO
   have gJ:i - s< (wI p s u).r :=by
    have h1:i<s+(wI p s u).r :=hi
    omega
   apply v9 _ _ _ _ _ gJ
   refine (sup_le ?_ ?_:_≤ZA ((wI p s u).x '' ZI (i - s))⊔
     (ZA (u '' ZI s)⊔bZ p G)) cO
   · rw [ZE]
     rintro _ ⟨i',NY,rfl⟩
     have aau:i'< i:=NY
     by_cases h':i'<s
     · rw [oH p s u h']
       exact ZO
         (ZL (ZD ⟨i',h',rfl⟩))
     · rw [DB p s u h']
       exact ZL
         (ZD ⟨i' - s,show i' - s< i - s by omega,rfl⟩)
   · exact YA.trans YA
lemma abo (g:G):
    g∈ZA ((gG p s u).x '' ZI (gG p s u).r)⊔bZ p G:=by
 obtain ⟨j,hj,rfl⟩:=Q8 g
 have h1:=Ed (Jq G) (ZA (u '' ZI s)⊔bZ p G) (ZB G)
   id id YI hj
 refine (sup_le ?_ ?_:_≤ZA ((gG p s u).x '' ZI (gG p s u).r)⊔
   bZ p G) h1
 · rw [ZE]
   rintro _ ⟨i,⟨hi, -⟩,rfl⟩
   have gJ:i< (wI p s u).r :=hi
   refine ZL (ZD ⟨s+i,?_,?_⟩)
   · show s+i<s+(wI p s u).r
     omega
   · rw[DB p s u (by omega),show s+i - s=i by omega]
 · refine sup_le ?_ YA
   refine (ZW ?_).trans Wq
   rintro _ ⟨k,hk,rfl⟩
   have k4:k<s:=hk
   exact ⟨k,show k<s+(wI p s u).r by omega,oH p s u k4⟩
end Layer0
section Flat
variable {G:Type u} [Group G]
def aD (ℓ:ℕ→ℕ):ℕ→ℕ
  | 0=> 0
  | w+1=>aD ℓ w+ℓ w
lemma dO (ℓ:ℕ→ℕ) (w:ℕ):aD ℓ (w+1)=aD ℓ w+ℓ w:=rfl
lemma iw (ℓ:ℕ→ℕ) {a b:ℕ} (h:a≤b):aD ℓ a≤aD ℓ b:=by
 induction b with
 | zero=>
   obtain rfl:a=0:=by omega
   exact YI
 | succ b ih=>
   rcases Xc a (b+1) with h' | h'
   · rw[dO]
     exact Wz (ih (by omega)) (VZ _ _)
   · obtain rfl:a=b+1:=by omega
     exact YI
def e9 (ℓ:ℕ→ℕ) (L t:ℕ):ℕ:=Sl (fun w=>aD ℓ w≤t) L
lemma DN {ℓ:ℕ→ℕ} {L t w:ℕ} (hw:w≤L) (h1:aD ℓ w≤t) (h2:t<aD ℓ (w+1)):
    e9 ℓ L t=w:=by
 unfold e9
 have cT:=Nat.le_findGreatest (P:= fun w=>aD ℓ w≤t) hw h1
 have n8:aD ℓ (Sl (fun w=>aD ℓ w≤t) L)≤t:=
   Pe (P:= fun w=>aD ℓ w≤t) hw h1
 by_contra d6
 have hgt:w+1≤Sl (fun w=>aD ℓ w≤t) L:=by omega
 have:=iw ℓ hgt
 omega
lemma Ck {ℓ:ℕ→ℕ} {L t:ℕ} (ht:t<aD ℓ (L+1)):
    aD ℓ (e9 ℓ L t)≤t∧t<aD ℓ (e9 ℓ L t+1)∧e9 ℓ L t≤L:=by
 have h1:aD ℓ (e9 ℓ L t)≤t:=
   Pe (P:= fun w=>aD ℓ w≤t) (Z5 L) (Z5 t)
 have h3:e9 ℓ L t≤L:=Nat.findGreatest_le L
 refine ⟨h1,?_,h3⟩
 by_cases hL:e9 ℓ L t=L
 · rw[hL]
   exact ht
 · have h4:=Nat.findGreatest_is_greatest (P:= fun w=>aD ℓ w≤t)
     (n:=L) (k:=e9 ℓ L t+1) (by unfold e9; omega) (by omega)
   exact not_le.mp h4
lemma acu {ℓ:ℕ→ℕ} {L t t':ℕ} (jf:t'<aD ℓ (L+1)) (h:t≤t'):
    e9 ℓ L t≤e9 ℓ L t':=by
 have ht:t<aD ℓ (L+1):=Vr h jf
 obtain ⟨h1, -, -⟩:=Ck ht
 obtain ⟨-,jN, -⟩:=Ck jf
 by_contra hc
 have:=iw ℓ (show e9 ℓ L t'+1≤e9 ℓ L t by omega)
 omega
def LQ (n k:ℕ) (dflt:Fin n):Fin n:=if h:k<n then ⟨k,h⟩ else dflt
lemma QD {n k:ℕ} (dflt:Fin n) (h:k<n):(LQ n k dflt).val=k:=by
 unfold LQ
 rw[dif_pos h]
def bF (L:ℕ) (r :ℕ→ℕ) (w:ℕ):ℕ:=if w≤L then r w else 0
lemma lC {L:ℕ} {r :ℕ→ℕ} {w:ℕ} (h:w≤L):bF L r w=r w:=if_pos h
lemma abh {L:ℕ} {r :ℕ→ℕ} {w:ℕ} (h:¬ w≤L):bF L r w=0:=if_neg h
lemma qG (L:ℕ) (r :ℕ→ℕ):aD (bF L r) 1=r 0:=by
 show aD (bF L r) 0+bF L r 0=r 0
 rw[lC (Z5 L)]
 show 0+r 0=r 0
 omega
lemma qO {L:ℕ} {r :ℕ→ℕ} {w i:ℕ} (hw:w≤L) (hi:i< r w):
    aD (bF L r) w+i<aD (bF L r) (L+1):=by
 have h1:aD (bF L r) (w+1)=aD (bF L r) w+r w:=by
  rw[dO,lC hw]
 have h2:=iw (bF L r) (show w+1≤L+1 by omega)
 omega
lemma wN {L:ℕ} {r :ℕ→ℕ} {w i:ℕ} (hw:w≤L) (hi:i< r w):
    e9 (bF L r) L (aD (bF L r) w+i)=w:=by
 apply DN hw (VZ _ _)
 rw[dO,lC hw]
 omega
lemma EK {L:ℕ} {r :ℕ→ℕ} {t:ℕ} (ht:t<aD (bF L r) (L+1)):
    e9 (bF L r) L t≤L∧aD (bF L r) (e9 (bF L r) L t)≤t∧
      t - aD (bF L r) (e9 (bF L r) L t)< r (e9 (bF L r) L t):=by
 obtain ⟨h1,h2,h3⟩:=Ck ht
 refine ⟨h3,h1,?_⟩
 rw[dO,lC h3]at h2
 omega
def kW (L:ℕ) (r :ℕ→ℕ) (pa co:ℕ→ℕ→ℕ) (t:Fin (aD (bF L r) (L+1))):
    Fin (aD (bF L r) (L+1))×Fin (aD (bF L r) (L+1)):=
  match e9 (bF L r) L t.val with
  | 0=> (t,t)
  | w +1=> (LQ _ (aD (bF L r) w+pa (w+1) (t.val - aD (bF L r) (w+1))) t,
      LQ _ (co (w+1) (t.val - aD (bF L r) (w+1))) t)
lemma NU (L:ℕ) (r :ℕ→ℕ) (pa co:ℕ→ℕ→ℕ) (t:Fin (aD (bF L r) (L+1)))
    {w:ℕ} (h:e9 (bF L r) L t.val=w+1):
    kW L r pa co t=(LQ _ (aD (bF L r) w+pa (w+1) (t.val - aD (bF L r) (w+1))) t,
      LQ _ (co (w+1) (t.val - aD (bF L r) (w+1))) t):=by
 unfold kW
 rw[h]
def fX (L:ℕ) (r :ℕ→ℕ) (xs:ℕ→ℕ→G) (t:Fin (aD (bF L r) (L+1))):G:=
  xs (e9 (bF L r) L t.val) (t.val - aD (bF L r) (e9 (bF L r) L t.val))
lemma Cu (L:ℕ) (r :ℕ→ℕ) (xs:ℕ→ℕ→G) (t:Fin (aD (bF L r) (L+1))) {w:ℕ}
    (h:e9 (bF L r) L t.val=w):fX L r xs t=xs w (t.val - aD (bF L r) w):=by
 unfold fX
 rw[h]
lemma D7 {L:ℕ} {r :ℕ→ℕ} (xs:ℕ→ℕ→G) {w i:ℕ} (hw:w≤L) (hi:i< r w):
    fX L r xs ⟨aD (bF L r) w+i,qO hw hi⟩=xs w i:=by
 rw[Cu L r xs ⟨aD (bF L r) w+i,qO hw hi⟩ (wN hw hi)]
 show xs w (aD (bF L r) w+i - aD (bF L r) w)=xs w i
 rw[Yj]
def c_ (s L:ℕ) (r :ℕ→ℕ) (pa co:ℕ→ℕ→ℕ):aO where
  n:=aD (bF L r) (L+1)
  s:=s
  lv:= fun t=>e9 (bF L r) L t.val
  df:=kW L r pa co
  a:= fun _=> 0
  b:= fun _ _=> 0
  c:= fun _ _ _=> 0
variable {s L:ℕ} {r :ℕ→ℕ} {xs:ℕ→ℕ→G} {pa co:ℕ→ℕ→ℕ}
lemma Kq (H0:s≤ r 0):s≤aD (bF L r) (L+1):=by
 have h1:=qG L r
 have h2:=iw (bF L r) (show 1≤L+1 by omega)
 omega
lemma qy (H0:s≤ r 0) (jD:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jE:∀ w i,i< r (w+1)→ co (w+1) i<s)
    (t:Fin (aD (bF L r) (L+1))) {w:ℕ} (hw:e9 (bF L r) L t.val=w+1):
    w+1≤L∧t.val - aD (bF L r) (w+1)< r (w+1)∧
    ((kW L r pa co t).1).val=
      aD (bF L r) w+pa (w+1) (t.val - aD (bF L r) (w+1))∧
    ((kW L r pa co t).2).val= co (w+1) (t.val - aD (bF L r) (w+1)):=by
 obtain ⟨hL, -,hi⟩:=EK (r :=r) t.isLt
 rw[hw]at hL hi
 have hp:=jD w _ hi
 have hc:=jE w _ hi
 refine ⟨hL,hi,?_,?_⟩
 · rw[NU L r pa co t hw]
   exact QD t (qO (show w≤L by omega) hp)
 · rw[NU L r pa co t hw]
   exact QD t (lt_of_lt_of_le hc (Kq (L:=L) H0))
lemma w9 (H0:s≤ r 0) (jD:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jE:∀ w i,i< r (w+1)→ co (w+1) i<s)
    (H1:∀ i,i< r 1→pa 1 i<co 1 i):(c_ s L r pa co).q8:=by
 refine ⟨?_,Kq H0,?_,?_,?_,?_⟩
 · intro t v htv
   exact acu v.isLt (T7.mp htv)
 · intro t ht
   have jf:t.val<aD (bF L r) (0+1):=by
    have h1:aD (bF L r) (0+1)=r 0:=qG L r
    have h2:t.val<s:=ht
    omega
   exact DN (Z5 L) (Z5 _) jf
 · intro t ht
   obtain ⟨w,hw⟩:∃ w,e9 (bF L r) L t.val=w+1:=
     ⟨e9 (bF L r) L t.val - 1,by have:1≤e9 (bF L r) L t.val:=ht; omega⟩
   obtain ⟨hL,hi,h1, -⟩:=qy (pa:=pa) (co:= co) H0 jD jE t hw
   show e9 (bF L r) L ((kW L r pa co t).1).val+1=e9 (bF L r) L t.val
   rw[h1,hw,wN (show w≤L by omega) (jD w _ hi)]
 · intro t ht
   obtain ⟨w,hw⟩:∃ w,e9 (bF L r) L t.val=w+1:=
     ⟨e9 (bF L r) L t.val - 1,by have:1≤e9 (bF L r) L t.val:=ht; omega⟩
   obtain ⟨-,hi, -,h2⟩:=qy (pa:=pa) (co:= co) H0 jD jE t hw
   show ((kW L r pa co t).2).val<s
   rw[h2]
   exact jE w _ hi
 · intro t ht
   have hw:e9 (bF L r) L t.val=0+1:=ht
   obtain ⟨-,hi,h1,h2⟩:=qy (pa:=pa) (co:= co) H0 jD jE t hw
   show (kW L r pa co t).1< (kW L r pa co t).2
   rw[XS,h1,h2]
   have h3:pa 1 (t.val - aD (bF L r) (0+1))<co 1 (t.val - aD (bF L r) (0+1)):=
     H1 _ hi
   show 0+pa 1 (t.val - aD (bF L r) (0+1))<co 1 (t.val - aD (bF L r) (0+1))
   omega
lemma aa0 (H0:s≤ r 0) (jD:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jE:∀ w i,i< r (w+1)→ co (w+1) i<s)
    (Hx:∀ w i,i< r (w+1)→xs (w+1) i=⁅xs w (pa (w+1) i),xs 0 (co (w+1) i)⁆)
    (t:Fin (aD (bF L r) (L+1))) (ht:1≤e9 (bF L r) L t.val):
    fX L r xs t=⁅fX L r xs (kW L r pa co t).1,fX L r xs (kW L r pa co t).2⁆:=by
 obtain ⟨w,hw⟩:∃ w,e9 (bF L r) L t.val=w+1:=⟨e9 (bF L r) L t.val - 1,by omega⟩
 obtain ⟨hL,hi,h1,h2⟩:=qy (pa:=pa) (co:= co) H0 jD jE t hw
 have hp:=jD w _ hi
 have hc:=jE w _ hi
 have e1:e9 (bF L r) L ((kW L r pa co t).1).val=w:=by
  rw[h1]
  exact wN (show w≤L by omega) hp
 have e2:e9 (bF L r) L ((kW L r pa co t).2).val=0:=by
  rw[h2]
  have h3:aD (bF L r) (0+1)=r 0:=qG L r
  exact DN (Z5 L) (Z5 _) (by omega)
 have e0:aD (bF L r) 0=0:=rfl
 rw [Cu L r xs t hw,Cu L r xs _ e1,Cu L r xs _ e2,Hx w _ hi,h1,h2,
   Yj,e0,Um]
lemma Qn (h0:ZA (xs 0 '' ZI (r 0))=⊤):
    ZA (ZF (fX L r xs))=⊤:=by
 rw[Yn, ← h0,ZE]
 rintro _ ⟨i,hi,rfl⟩
 exact ZD ⟨⟨_,qO (Z5 L) hi⟩,D7 xs (Z5 L) hi⟩
lemma CQ
    (HU:∀ w,w+1≤L→lcs G (w+1)≤
      ZA (xs (w+1) '' ZI (r (w+1)))⊔lcs G (w+2))
    (HL:lcs G (L+1)=⊥) (w:ℕ):
    lcs G (w+1)≤ZA (je (c_ s L r pa co) (fX L r xs) (w+1))⊔
      lcs G (w+2):=by
 by_cases hw:w+1≤L
 · refine (HU w hw).trans (sup_le_sup_right (ZW ?_) _)
   rintro _ ⟨i,hi,rfl⟩
   exact ⟨⟨_,qO hw hi⟩,wN hw hi,D7 xs hw hi⟩
 · exact ((a9 (D:=G) (show L+1≤w+1 by omega)).trans (VG HL)).trans
     bot_le
lemma abM (H0:s≤ r 0) (jD:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jE:∀ w i,i< r (w+1)→ co (w+1) i<s)
    (H1:∀ i,i< r 1→pa 1 i<co 1 i)
    (Hx:∀ w i,i< r (w+1)→xs (w+1) i=⁅xs w (pa (w+1) i),xs 0 (co (w+1) i)⁆)
    (h0:ZA (xs 0 '' ZI (r 0))=⊤)
    (HU:∀ w,w+1≤L→lcs G (w+1)≤
      ZA (xs (w+1) '' ZI (r (w+1)))⊔lcs G (w+2))
    (HL:lcs G (L+1)=⊥):
    ∀ w,1≤w→lcs G w≤ZA (fX L r xs '' {v | w≤(c_ s L r pa co).lv v}):=by
  have hd:=w9 (L:=L) H0 jD jE H1
  have l_:∀ t,1≤(c_ s L r pa co).lv t→ fX L r xs t=
      ⁅fX L r xs ((c_ s L r pa co).df t).1,fX L r xs ((c_ s L r pa co).df t).2⁆:=
    fun t ht=>aa0 H0 jD jE Hx t ht
  have kq:= oX (c_ s L r pa co) hd (fX L r xs) l_
  refine CX (c_ s L r pa co) hd (fX L r xs) (Qn h0) ⟨L+1,HL⟩ l_ ?_ ?_ ?_
  · intro i k _ _
    exact CQ HU HL 0 (cI _ _)
  · intro t k ht _
    have h1:=a8 (kq t) (fX L r xs k)
    rw[ht]at h1
    exact CQ HU HL 1 h1
  · intro t k _ _
    exact CQ HU HL ((c_ s L r pa co).lv t) (a8 (kq t) _)
lemma aat (p:ℕ)
    (BK:∀ w i,i< r w→xs w i∉ZA (xs w '' ZI i)⊔dK p G w)
    (t:Fin (aD (bF L r) (L+1))):
    fX L r xs t∉ZA (fX L r xs '' {v | (c_ s L r pa co).lv v=
      (c_ s L r pa co).lv t∧v<t})⊔dK p G ((c_ s L r pa co).lv t):=by
  obtain ⟨-, -,hi⟩:=EK (r :=r) t.isLt
  intro cO
  apply BK _ _ hi
  rw[← Cu L r xs t rfl]
  refine (sup_le_sup_right (ZW ?_) _) cO
  rintro _ ⟨v,⟨QC,hv2⟩,rfl⟩
  have adN:e9 (bF L r) L v.val=e9 (bF L r) L t.val:=QC
  obtain ⟨-,hv3, -⟩:=EK (r :=r) v.isLt
  rw[adN]at hv3
  have afN:v.val<t.val:=hv2
  refine ⟨v.val - aD (bF L r) (e9 (bF L r) L t.val),?_,(Cu L r xs v adN).symm⟩
  show v.val - aD (bF L r) (e9 (bF L r) L t.val)<
    t.val - aD (bF L r) (e9 (bF L r) L t.val)
  omega
lemma DK (u:ℕ→G) (H0:s≤ r 0) (Nv:∀ i<s,xs 0 i=u i)
    (t:Fin (aD (bF L r) (L+1))) (ht:t.val<s):fX L r xs t=u t.val:=by
 have h1:aD (bF L r) (0+1)=r 0:=qG L r
 have h0:e9 (bF L r) L t.val=0:=
   DN (Z5 L) (Z5 _) (by omega)
 rw[Cu L r xs t h0]
 show xs 0 (t.val - 0)=u t.val
 rw[Um]
 exact Nv _ ht
lemma wT (H0:s≤ r 0) (jD:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jE:∀ w i,i< r (w+1)→ co (w+1) i<s)
    (t:Fin (aD (bF L r) (L+1))) (ht:e9 (bF L r) L t.val=1):
    1 ≤L∧r 0≤t.val∧t.val - r 0< r 1∧
      ((kW L r pa co t).1).val=pa 1 (t.val - r 0)∧
      ((kW L r pa co t).2).val= co 1 (t.val - r 0):=by
 have hw:e9 (bF L r) L t.val=0+1:=ht
 obtain ⟨hL,hi,h1,h2⟩:=qy (pa:=pa) (co:= co) H0 jD jE t hw
 obtain ⟨-,h3, -⟩:=EK (r :=r) t.isLt
 rw[hw]at h3
 have e:aD (bF L r) (0+1)=r 0:=qG L r
 rw[e]at hi h1 h2 h3
 refine ⟨hL,h3,hi,?_,h2⟩
 rw[h1]
 show 0+pa 1 (t.val - r 0)=pa 1 (t.val - r 0)
 omega
lemma abK (H0:s≤ r 0) (jD:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jE:∀ w i,i< r (w+1)→ co (w+1) i<s)
    (BX:∀ i i',i≤ i'→i'< r 1→ co 1 i≤ co 1 i')
    (t t':Fin (aD (bF L r) (L+1))) (ht:e9 (bF L r) L t.val=1)
    (jf:e9 (bF L r) L t'.val=1) (Mr :t≤t'):
    (kW L r pa co t).2≤(kW L r pa co t').2:=by
 obtain ⟨-,h3, -, -,h2⟩:=wT (pa:=pa) (co:= co) H0 jD jE t ht
 obtain ⟨-,h3',gJ, -,jN⟩:=wT (pa:=pa) (co:= co) H0 jD jE t' jf
 rw[T7,h2,jN]
 have h4:t.val≤t'.val:=T7.mp Mr
 exact BX _ _ (by omega) gJ
lemma acf (H0:s≤ r 0) (jD:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jE:∀ w i,i< r (w+1)→ co (w+1) i<s)
    (GS:∀ i i',i< r 1→i'< r 1→pa 1 i=pa 1 i'→ co 1 i= co 1 i'→i=i')
    (t t':Fin (aD (bF L r) (L+1))) (ht:e9 (bF L r) L t.val=1)
    (jf:e9 (bF L r) L t'.val=1) (h1:(kW L r pa co t).1=(kW L r pa co t').1)
    (h2:(kW L r pa co t).2=(kW L r pa co t').2):t=t':=by
 obtain ⟨-,h3,hi,e1,e2⟩:=wT (pa:=pa) (co:= co) H0 jD jE t ht
 obtain ⟨-,h3',gJ,e1',e2'⟩:=wT (pa:=pa) (co:= co) H0 jD jE t' jf
 have hp:pa 1 (t.val - r 0)=pa 1 (t'.val - r 0):=by rw[← e1, ← e1',h1]
 have hc:co 1 (t.val - r 0)= co 1 (t'.val - r 0):=by rw[← e2, ← e2',h2]
 have h4:=GS _ _ hi gJ hp hc
 exact YQ (by omega)
lemma ada (p:ℕ) (u:ℕ→G) (H0:s≤ r 0)
    (jD:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jE:∀ w i,i< r (w+1)→ co (w+1) i<s) (H1:∀ i,i< r 1→pa 1 i<co 1 i)
    (Hx:∀ w i,i< r (w+1)→xs (w+1) i=⁅xs w (pa (w+1) i),xs 0 (co (w+1) i)⁆)
    (Nv:∀ i<s,xs 0 i=u i) (hL1:1≤L)
    (Qb:∀ k≤ s,∀ a b,a<b→ b<k→
      ⁅u a,u b⁆∈ZA (xs 1 '' {i | i< r 1∧co 1 i<k})⊔pN p G)
    {k:ℕ} (hk:k≤ s):
    d7 (pN p G) u k=ZA (fX L r xs '' {t | (c_ s L r pa co).lv t=1∧
      ((c_ s L r pa co).df t).2.val<k})⊔pN p G:=by
  apply le_antisymm
  · refine q9 (pN p G) YA ?_
    intro a b hab hb
    refine (sup_le_sup_right (ZW ?_) _) (Qb k hk a b hab hb)
    rintro _ ⟨i,⟨hi,hik⟩,rfl⟩
    have mO:=qO (L:=L) hL1 hi
    have kq:=wN (L:=L) hL1 hi
    refine ⟨⟨_,mO⟩,⟨kq,?_⟩,D7 xs hL1 hi⟩
    obtain ⟨-, -, -, -,h2⟩:=wT (pa:=pa) (co:= co) H0 jD jE ⟨_,mO⟩ kq
    show ((kW L r pa co ⟨_,mO⟩).2).val<k
    rw[h2]
    show co 1 (aD (bF L r) 1+i - r 0)<k
    have e:aD (bF L r) 1+i - r 0=i:=by
     rw[qG]
     omega
    rw[e]
    exact hik
  · refine sup_le ?_ (kQ _ u k)
    rw[ZE]
    rintro _ ⟨t,⟨ht1,N8⟩,rfl⟩
    have afP:e9 (bF L r) L t.val=1:=ht1
    have hd:=w9 (L:=L) H0 jD jE H1
    have f9:((kW L r pa co t).1).val< ((kW L r pa co t).2).val:=
      XS.mp (hd.pU t ht1)
    have LY:((kW L r pa co t).2).val<s:=
      hd.k_ t (show 1≤e9 (bF L r) L t.val by omega)
    rw [aa0 H0 jD jE Hx t (by omega),DK u H0 Nv _ (U7 f9 LY),
      DK u H0 Nv _ LY]
    exact gP _ u f9 N8
lemma aab (p:ℕ) (u:ℕ→G) (iz:cW (pN p G) u s)
    (hWk:∀ k≤ s,d7 (pN p G) u k=ZA (fX L r xs '' {t |
      (c_ s L r pa co).lv t=1∧((c_ s L r pa co).df t).2.val<k})⊔pN p G)
    {k:ℕ} (CY:1≤k) (CR:k<s):
    ∃ t,(c_ s L r pa co).lv t=1∧((c_ s L r pa co).df t).2.val=k:=by
  by_contra hno
  push_neg at hno
  have ab2:{t:Fin (aD (bF L r) (L+1)) | (c_ s L r pa co).lv t=1∧
      ((c_ s L r pa co).df t).2.val<k}={t | (c_ s L r pa co).lv t=1∧
      ((c_ s L r pa co).df t).2.val<k+1}:=by
    ext t
    simp only[UU]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨h1,by omega⟩
    · rintro ⟨h1,h2⟩
      have h3:=hno t h1
      exact ⟨h1,by omega⟩
  apply iz (k+1) (by omega) (by omega)
  rw[XO,hWk k (by omega),hWk (k+1) (by omega),ab2]
  rfl
end Flat
section NormalForm
variable {G:Type u} [Group G]
lemma Qo [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m)
    (d:aO) (hd:d.q8) (X:Fin d.n→G)
    (d5:ZA (ZF X)=⊤) (kq:∀ t,X t∈lcs G (d.lv t))
    (gd:∀ w,1≤w→lcs G w≤ZA (X '' {u | w≤d.lv u})):
    ∀ g:G,∃ e:Fin d.n→ℕ,(∀ t,e t<p^fD p d X t)∧g=gQ X e:=by
  intro g
  have hnf:=LV d X hp hG hd kq gd 0 d.n
  have cO:g∈ZA (X '' jM d 0 d.n):=by
   have cT:ZA (ZF X)≤ZA (X '' jM d 0 d.n):=by
    apply ZW
    rintro _ ⟨v,rfl⟩
    refine ⟨v,?_,rfl⟩
    rw[d9]
    rcases Yl (d.lv v) with h | h
    · exact XU ⟨h.symm,v.isLt⟩
    · exact XD h
   rw[d5]at cT
   exact cT (ZQ g)
  obtain ⟨e, -,he,rfl⟩:=hnf g cO
  exact ⟨e,he,rfl⟩
lemma aaT [Finite G] {p:ℕ} (d:aO) (X:Fin d.n→G)
    (cZ:ZB G=p^(∑ t,d.a t))
    (nZ:∀ g:G,∃ e:Fin d.n→ℕ,(∀ t,e t<p^d.a t)∧g=gQ X e)
    (e e':Fin d.n→ℕ) (he:∀ t,e t<p^d.a t) (he':∀ t,e' t<p^d.a t)
    (h:gQ X e=gQ X e'):e=e':=by
 have kC:Zu
     (fun f:(t:Fin d.n)→Fin (p^d.a t)=>gQ X (fun t=> (f t:ℕ))):=by
   intro g
   obtain ⟨e0,he0,rfl⟩:=nZ g
   exact ⟨fun t=> ⟨e0 t,he0 t⟩,rfl⟩
 have hc:ZB ((t:Fin d.n)→Fin (p^d.a t))=ZB G:=by
  rw[P7,cZ]
  simp only[Xx]
  exact XG _ _ _
 have eW:=(kC.bijective_of_nat_card_le (VG hc)).1
 have h2:= @eW (fun t=> ⟨e t,he t⟩) (fun t=> ⟨e' t,he' t⟩) h
 funext t
 exact congrArg (fun f:(t:Fin d.n)→Fin (p^d.a t)=> ((f t:Fin _):ℕ)) h2
end NormalForm
section SimsCore
variable {G:Type u} [Group G]
noncomputable def b8 (G:Type u) [Group G]:ℕ:=
  sInf {k | ∃ u:Fin k→G,
    lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2}
def Cv {k:ℕ} (x:Fin k→G) (i:ℕ):G:=if h:i<k then x ⟨i,h⟩ else 1
lemma aae {k:ℕ} (x:Fin k→G) {i:ℕ} (h:i<k):Cv x i=x ⟨i,h⟩:=dif_pos h
lemma wn {k:ℕ} (x:Fin k→G):ZF x =Cv x '' ZI k:=by
 ext y
 constructor
 · rintro ⟨i,rfl⟩
   exact ⟨i.val,i.isLt,aae x i.isLt⟩
 · rintro ⟨i,hi,rfl⟩
   exact ⟨⟨i,hi⟩,(aae x hi).symm⟩
lemma O8 [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) {t:ℕ}
    (ht:t<b8 G) (v:ℕ→G):
    ¬ lcs G 1≤⁅ZA (v '' ZI t),ZA (v '' ZI t)⁆⊔
      pN p G:=by
 intro h
 have hB:(⁅ZA (v '' ZI t),ZA (v '' ZI t)⁆⊔
     lcs G 2).Normal:=by
  refine ew (n:=1) YA (sup_le ?_ (a9 (by omega)))
  exact YC.mpr (fun x _ y _=>cI x y)
 have h2:lcs G 1≤⁅ZA (v '' ZI t),ZA (v '' ZI t)⁆⊔
     lcs G 2:=by
  refine Dx hp hG (lcs G 1) _ ?_ ?_
  · intro x hx y hy
    exact ZO
      (a9 (D:=G) (show 2≤1+1+1 by omega) (d8 hx hy))
  · rw[sup_assoc]
    exact h
 have cT:b8 G≤t:=by
  apply Wi
  refine ⟨fun i=>v i,?_⟩
  have e:ZF (fun i:Fin t=>v i)=v '' ZI t:=by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.isLt,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  rw[e]
  exact h2
 omega
lemma Er [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) {s:ℕ}
    {u:ℕ→G} (hW:d7 (pN p G) u s=lcs G 1):
    lcs G 1≤ZA (xT s u 1)⊔lcs G 2:=by
 apply BJ hp hG 0 (xT s u 1) (IT s u 0)
 refine (VG hW.symm).trans ?_
 refine q9 (pN p G) YA ?_
 intro a b hab hb
 exact ZL (ZD ⟨(a,b),⟨hab,hb⟩,rfl⟩)
lemma FL [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m)
    (w8:lcs G 1≠⊥):
    2 ≤ b8 G∧∃ u:ℕ→G,cW (pN p G) u (b8 G)∧
      d7 (pN p G) u (b8 G)=lcs G 1∧
      (∀ k<b8 G,u k∉ZA (u '' ZI k)⊔bZ p G)∧
      lcs G 1≤⁅ZA (u '' ZI (b8 G)),
        ZA (u '' ZI (b8 G))⁆⊔lcs G 2:=by
 have:Fact p.Prime:=⟨hp⟩
 have:XR G:=(Z8 hG).isNilpotent
 obtain ⟨N,hN⟩:∃ N,lcs G N=⊥:=Yk.mp inferInstance
 let e:Fin (ZB G)→G:=(WI G).symm
 have he:ZF e=W5:=TK _
 have d6:{k | ∃ u:Fin k→G,
     lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
       lcs G 2}.Nonempty:=by
   refine ⟨ZB G,e,?_⟩
   rw[he,WJ]
   exact Wq
 obtain ⟨x,hx⟩:∃ x:Fin (b8 G)→G,
     lcs G 1≤⁅ZA (ZF x),ZA (ZF x)⁆⊔lcs G 2:=
   Wt d6
 have hs:2≤b8 G:=by
  by_contra f9
  have hk:b8 G≤1:=by omega
  have Nu:⁅ZA (ZF x),ZA (ZF x)⁆≤⊥:=by
   refine jd ?_
   rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
   have hij:i=j:=YQ (by have:=i.isLt; have:=j.isLt; omega)
   rw[hij,commutatorElement_self]
   exact one_mem _
  have h12:lcs G 1≤lcs G 2:=Wz hx (sup_le (Wz Nu bot_le) YI)
  have ace:∀ n,lcs G 1≤lcs G (n+1):=by
   intro n
   induction n with
   | zero=>exact YI
   | succ n ih=>
     refine Wz h12 ?_
     rw[lcs_succ 1,lcs_succ (n+1)]
     exact XK ih YI
  have s9:lcs G 1≤⊥:=by
   rw[← hN]
   exact Wz (ace N) (a9 (by omega))
  exact w8 (le_bot_iff.mp s9)
 have Qc:lcs G 1≤⁅ZA (Cv x '' ZI (b8 G)),
     ZA (Cv x '' ZI (b8 G))⁆⊔pN p G:=by
  rw[← wn]
  exact hx.trans (UO (dQ p) _)
 obtain ⟨u, -,iz,hW,jw, -, -⟩:=Md hp hG (pN p G) (bZ p G)
   (dQ p) (j9 p) (dD p 0) (f8 p)
   (fun g m hm=>b7 (pD p hm g)) (b8 G) (Cv x) Qc
   (fun t ht v _=>O8 hp hG ht v)
 have dC:=Er hp hG hW
 have wC:ZA (xT (b8 G) u 1)≤
     ⁅ZA (u '' ZI (b8 G)),
       ZA (u '' ZI (b8 G))⁆:=by
  rw[ZE]
  rintro _ ⟨ab,hab,rfl⟩
  exact Zv
    (ZD ⟨ab.1,U7 hab.1 hab.2,rfl⟩)
    (ZD ⟨ab.2,hab.2,rfl⟩)
 exact ⟨hs,u,iz,hW,jw,dC.trans (sup_le_sup_right wC _)⟩
end SimsCore
section aY
variable {G:Type u} [Group G]
structure aE (p:ℕ) (u:ℕ→G) (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ):Prop where
  core:∀ t:Fin d.n,t.val<d.s→X t=u t.val
  valid:d.Valid
  bounded:d.Bounded p
  fF:i6 p d X
  a_pos:∀ t,1≤d.a t
  GU:d.n≤∑ t,d.a t
  f4:∀ (t:Fin d.n) (w:ℕ),d.lv t=w↔aD r w≤t.val∧t.val<aD r w+r w
  lw:∀ w,p^r w*ZB (dK p G w)=ZB (lcs G w)
  Gt :∀ t,X t∉ZA (X '' {v | d.lv v=d.lv t∧v<t})⊔
    dK p G (d.lv t)
  y6:∀ w,lcs G w≤ZA (X '' {t | d.lv t=w})⊔lcs G (w+1)
  Kw:∀ t t',d.lv t=1→d.lv t'=1→t≤t'→(d.df t).2≤(d.df t').2
  Mw :∀ t t',d.lv t=1→d.lv t'=1→(d.df t).1=(d.df t').1→
    (d.df t).2=(d.df t').2→t=t'
  flag:∀ k≤d.s,d7 (pN p G) u k=
    ZA (X '' {t | d.lv t=1∧(d.df t).2.val<k})⊔pN p G
  I8:∀ k,1≤k→k<d.s→∃ t,d.lv t=1∧(d.df t).2.val=k
  lN:∀ g:G,∃ e:Fin d.n→ℕ,(∀ t,e t<p^d.a t)∧g=gQ X e
  uY :∀ e e':Fin d.n→ℕ,(∀ t,e t<p^d.a t)→(∀ t,e' t<p^d.a t)→
    gQ X e=gQ X e'→e=e'
  LL:∀ w,1≤w→lcs G w≤ZA (X '' {t | w≤d.lv t})
  abR:∀ (w j:ℕ),∀ z∈ZA (X '' jM d w j),∃ e:Fin d.n→ℕ,
    (∀ t,e t≠0→t∈jM d w j)∧(∀ t,e t<p^d.a t)∧z=gQ X e
  adB:∃ c,d.n=aD r c
  w3:∀ t,d.lv t=2→(d.df t).2.val≤(d.df (d.df t).1).2.val
lemma JP [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) {s L:ℕ}
    {r :ℕ→ℕ} {xs:ℕ→ℕ→G} {pa co:ℕ→ℕ→ℕ} (u:ℕ→G)
    (H0:s≤ r 0) (jD:∀ w i,i< r (w+1)→pa (w+1) i< r w)
    (jE:∀ w i,i< r (w+1)→ co (w+1) i<s) (H1:∀ i,i< r 1→pa 1 i<co 1 i)
    (Hx:∀ w i,i< r (w+1)→xs (w+1) i=⁅xs w (pa (w+1) i),xs 0 (co (w+1) i)⁆)
    (Nv:∀ i<s,xs 0 i=u i) (h0:ZA (xs 0 '' ZI (r 0))=⊤)
    (HU:∀ w,w+1≤L→lcs G (w+1)≤
      ZA (xs (w+1) '' ZI (r (w+1)))⊔lcs G (w+2))
    (HL:lcs G (L+1)=⊥) (hL1:1≤L)
    (BK:∀ w i,i< r w→xs w i∉ZA (xs w '' ZI i)⊔dK p G w)
    (EI:∀ w≤L,p^r w*ZB (dK p G w)=ZB (lcs G w))
    (Qb:∀ k≤ s,∀ a b,a<b→ b<k→
      ⁅u a,u b⁆∈ZA (xs 1 '' {i | i< r 1∧co 1 i<k})⊔pN p G)
    (BX:∀ i i',i≤ i'→i'< r 1→ co 1 i≤ co 1 i')
    (GS:∀ i i',i< r 1→i'< r 1→pa 1 i=pa 1 i'→ co 1 i= co 1 i'→i=i')
    (iz:cW (pN p G) u s) (Hw3:∀ i,i< r 2→ co 2 i≤ co 1 (pa 2 i)):
    ∃ (d:aO) (X:Fin d.n→G),d.s=s∧aE p u d X (bF L r)∧
      ∀ w i,w≤L→i< r w→dL d X (aD (bF L r) w+i)=xs w i:=by
  have hd:=w9 (s:=s) (L:=L) H0 jD jE H1
  have l_:∀ t,1≤(c_ s L r pa co).lv t→ fX L r xs t=
      ⁅fX L r xs ((c_ s L r pa co).df t).1,fX L r xs ((c_ s L r pa co).df t).2⁆:=
    fun t ht=>aa0 H0 jD jE Hx t ht
  have d5:=Qn (L:=L) h0
  have gd:=abM (s:=s) (pa:=pa) (co:= co) H0 jD jE H1 Hx h0 HU HL
  have kq:= oX (c_ s L r pa co) hd (fX L r xs) l_
  obtain ⟨b,c,hv,hb,hr⟩:=
    MA (c_ s L r pa co) (fX L r xs) hp hG hd d5 l_ gd
  have jw:=aat (s:=s) (L:=L) (pa:=pa) (co:= co) p BK
  have ha1:∀ t,1≤fD p (c_ s L r pa co) (fX L r xs) t:=by
   intro t
   by_contra h0'
   have hz:fD p (c_ s L r pa co) (fX L r xs) t=0:=by omega
   have cO:=pH (c_ s L r pa co) (fX L r xs) hG t
   rw[hz,XC,pow_one]at cO
   apply jw t
   refine (ZE _).mpr ?_ cO
   rintro _ ⟨v,My,rfl⟩
   rcases (d9 (c_ s L r pa co)).mp My with h | ⟨h1,h2⟩
   · exact ZO (dD p _
       (a9 (D:=G) (show (c_ s L r pa co).lv t+1≤(c_ s L r pa co).lv v
         from h) (kq v)))
   · exact ZL (ZD ⟨v,⟨h1.symm,XS.mpr h2⟩,rfl⟩)
  have hWk:∀ k≤ s,d7 (pN p G) u k=ZA (fX L r xs '' {t |
      (c_ s L r pa co).lv t=1∧((c_ s L r pa co).df t).2.val<k})⊔pN p G:=
    fun k hk=>ada p u H0 jD jE H1 Hx Nv hL1 Qb hk
  have nZ:=Qo hp hG (c_ s L r pa co) hd (fX L r xs) d5 kq gd
  have aeB:=LV (c_ s L r pa co) (fX L r xs) hp hG hd kq gd
  have hw3:∀ t:Fin (c_ s L r pa co).n,(c_ s L r pa co).lv t=2→
      ((c_ s L r pa co).df t).2.val≤
        ((c_ s L r pa co).df ((c_ s L r pa co).df t).1).2.val:=by
   intro t ht
   have jf:e9 (bF L r) L t.val=1+1:=ht
   obtain ⟨-,hi,h1,h2⟩:=qy (L:=L) (pa:=pa) (co:= co) H0 jD jE t jf
   have KE:(c_ s L r pa co).lv ((c_ s L r pa co).df t).1+1=
       (c_ s L r pa co).lv t:=hd.yF t (by omega)
   have ht1:e9 (bF L r) L ((kW L r pa co t).1).val=0+1:=by
    have e:(c_ s L r pa co).lv ((c_ s L r pa co).df t).1=1:=by omega
    exact e
   obtain ⟨-, -, -,h4⟩:=qy (L:=L) (pa:=pa) (co:= co) H0 jD jE _ ht1
   have h5:((kW L r pa co t).1).val - aD (bF L r) (0+1)=
       pa (1+1) (t.val - aD (bF L r) (1+1)):=by
    rw[h1]
    exact Yj _ _
   show ((kW L r pa co t).2).val≤((kW L r pa co (kW L r pa co t).1).2).val
   rw[h4,h2,h5]
   exact Hw3 _ hi
  refine ⟨⟨(c_ s L r pa co).n,(c_ s L r pa co).s,(c_ s L r pa co).lv,
    (c_ s L r pa co).df,fD p (c_ s L r pa co) (fX L r xs),b,c⟩,fX L r xs,rfl,?_,
    fun w i hw hi=>?_⟩
  refine
    { core:= fun t ht=>DK u H0 Nv t ht
      valid:=hv
      bounded:=hb
      fF:=hr
      a_pos:=ha1
      GU:=?_
      f4:=?_
      lw:=?_
      Gt:=jw
      y6:=?_
      Kw:= fun t t' ht jf Mr=>abK H0 jD jE BX t t' ht jf Mr
      Mw:= fun t t' ht jf h1 h2=>acf H0 jD jE GS t t' ht jf h1 h2
      flag:=hWk
      I8:= fun k CY CR=>aab p u iz hWk CY CR
      lN:=nZ
      uY:= fun e e' he he' h=>aaT _ (fX L r xs) hr.card nZ e e' he he' h
      LL:=gd
      abR:= fun w j=>aeB w j
      adB:=⟨L+1,rfl⟩
      w3:=hw3 }
  · calc aD (bF L r) (L+1)=∑ _t:Fin (aD (bF L r) (L+1)),1:=by simp
      _ ≤∑ t,fD p (c_ s L r pa co) (fX L r xs) t:=
        YS (fun t _=>ha1 t)
  · intro t w
    constructor
    · intro h
      have h':e9 (bF L r) L t.val=w:=h
      obtain ⟨h1,h2, -⟩:=Ck (ℓ:=bF L r) t.isLt
      rw[h']at h1 h2
      rw[dO]at h2
      exact ⟨h1,h2⟩
    · rintro ⟨h1,h2⟩
      by_cases hw:w≤L
      · exact DN hw h1 (lt_of_lt_of_eq h2 (dO (bF L r) w).symm)
      · exfalso
        have h3:=iw (bF L r) (show L+1≤w by omega)
        have h4:t.val<aD (bF L r) (L+1):=t.isLt
        omega
  · intro w
    by_cases hw:w≤L
    · rw[lC hw]
      exact EI w hw
    · rw [abh hw,XC,Ws]
      obtain ⟨w',rfl⟩:∃ w',w=w'+1:=⟨w - 1,by omega⟩
      have h1:lcs G (w'+1)=⊥:=le_bot_iff.mp
        ((a9 (D:=G) (show L+1≤w'+1 by omega)).trans (VG HL))
      have h2:dK p G (w'+1)=⊥:=le_bot_iff.mp ((p7 p w').trans (VG h1))
      rw[h1,h2]
  · intro w
    rcases w with _ | w
    · rw [lcs_zero, ← h0]
      refine le_sup_of_le_left (ZW ?_)
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨⟨_,qO (Z5 L) hi⟩,wN (Z5 L) hi,
        D7 xs (Z5 L) hi⟩
    · exact CQ (s:=s) (pa:=pa) (co:= co) HU HL w
  · show (if h:aD (bF L r) w+i<aD (bF L r) (L+1) then
        fX L r xs ⟨aD (bF L r) w+i,h⟩ else 1)=xs w i
    rw[dif_pos (qO hw hi)]
    exact D7 xs hw hi
noncomputable def gR [Finite G] (p s:ℕ) (u:ℕ→G) (w:ℕ):ℕ:=
  (aZ p s u (gG p s u) w).r
noncomputable def Aw [Finite G] (p s:ℕ) (u:ℕ→G) (w i:ℕ):G:=
  (aZ p s u (gG p s u) w).x i
noncomputable def N6 [Finite G] (p s:ℕ) (u:ℕ→G) (w i:ℕ):ℕ:=
  (aZ p s u (gG p s u) w).lW i
noncomputable def AO [Finite G] (p s:ℕ) (u:ℕ→G) (w i:ℕ):ℕ:=
  (aZ p s u (gG p s u) w).gN i
lemma rF (p s:ℕ) (u:ℕ→G) (L0:lR G) (i:ℕ):
    (aZ p s u L0 1).gN i=ez (dE (dS s u 0 L0) (dK p G 1) (cN s 0 L0)) i/s:=by
 rw[xQ]
 exact u7
lemma D3 (p s:ℕ) (u:ℕ→G) (L0:lR G) (i:ℕ):
    (aZ p s u L0 1).lW i=ez (dE (dS s u 0 L0) (dK p G 1) (cN s 0 L0)) i % s:=by
 rw[xQ]
 exact u8
lemma vT (p s:ℕ) (u:ℕ→G) (L0:lR G) {i i':ℕ} (h:i≤ i')
    (gJ:i'< (aZ p s u L0 1).r):(aZ p s u L0 1).gN i≤(aZ p s u L0 1).gN i':=by
 rw[rF,rF]
 have h1:i'< (dE (dS s u 0 L0) (dK p G 1) (cN s 0 L0)).card:=gJ
 exact Nat.div_le_div_right (acE _ h h1)
lemma DA (p s:ℕ) (u:ℕ→G) (L0:lR G) {i i':ℕ}
    (hi:i< (aZ p s u L0 1).r) (gJ:i'< (aZ p s u L0 1).r)
    (hp:(aZ p s u L0 1).lW i=(aZ p s u L0 1).lW i')
    (hc:(aZ p s u L0 1).gN i=(aZ p s u L0 1).gN i'):i=i':=by
 rw[D3,D3]at hp
 rw[rF,rF]at hc
 have h1:=W7 (ez (dE (dS s u 0 L0) (dK p G 1) (cN s 0 L0)) i) s
 have h2:=W7 (ez (dE (dS s u 0 L0) (dK p G 1) (cN s 0 L0)) i') s
 rw[hp,hc]at h1
 exact abD _ hi gJ (h1.symm.trans h2)
lemma H_ [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m) {s:ℕ}
    (hs:2≤ s) (u:ℕ→G) (iz:cW (pN p G) u s)
    (hW:d7 (pN p G) u s=lcs G 1)
    (jw:∀ k<s,u k∉ZA (u '' ZI k)⊔bZ p G):
    ∃ (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ),d.s=s∧d.n≤ m∧
      r 0=ZP G∧aE p u d X r :=by
 have:Fact p.Prime:=⟨hp⟩
 have qV:IsPGroup p G:=Z8 hG
 have:XR G:=qV.isNilpotent
 have lH:0<s:=by omega
 have kV:∀ a<s,(gG p s u).x a=u a:= fun a ha=>oH p s u ha
 have kG:s≤(gG p s u).r :=VZ s _
 have wc:ZA ((gG p s u).x '' ZI (gG p s u).r)=⊤:=by
  apply e8
  rw[eD qV,Yn]
  intro g _
  exact abo p s u g
 have dC:=Er hp hG hW
 have hU:=Qj p s u (gG p s u) hp hG lH kV (by rw[wc,Oe]) dC kG
 obtain ⟨N,hN⟩:∃ N,lcs G N=⊥:=Yk.mp inferInstance
 have hL:lcs G (N+1+1)=⊥:=
   le_bot_iff.mp (hN▸a9 (D:=G) (show N≤N+1+1 by omega))
 have BK:∀ w i,i<gR p s u w→
     Aw p s u w i∉ZA (Aw p s u w '' ZI i)⊔dK p G w:=by
  intro w i hi
  rcases w with _ | w
  · exact aaO p s u jw hi
  · exact KJ p s u (gG p s u) w hi
 have Heq:∀ w,ZA (Aw p s u w '' ZI (gR p s u w))⊔dK p G w=
     lcs G w:=by
  intro w
  rcases w with _ | w
  · show ZA ((gG p s u).x '' ZI (gG p s u).r)⊔bZ p G=lcs G 0
    rw[wc,Oe,lcs_zero]
  · apply le_antisymm
    · refine sup_le ?_ (p7 p w)
      rw[ZE]
      rintro _ ⟨i, -,rfl⟩
      exact oA p s u (gG p s u) (w+1) i
    · exact (hU w).trans (UO (dD p (w+1)) _)
 have EI:∀ w,p^gR p s u w*ZB (dK p G w)=ZB (lcs G w):=by
  intro w
  have cO:∀ i,Aw p s u w i∈lcs G w:= fun i=>oA p s u (gG p s u) w i
  have hN':∀ j,(ZA (Aw p s u w '' ZI j)⊔dK p G w).Normal:=
    fun j=>j6 p w _ (by rintro _ ⟨i, -,rfl⟩; exact cO i)
  have h1:=tL hp hG (dK p G w) (v:=Aw p s u w) (gR p s u w)
    (fun k hk=>BK w k hk)
  have h2:=lQ hp.pos (dK p G w) (Aw p s u w) hN'
    (fun j=>sD p w _ (cO j)) (gR p s u w)
  rw[Heq w]at h1 h2
  exact le_antisymm h1 h2
 have aej:gR p s u 0=ZP G:=by
  have h1:p^gR p s u 0*ZB (bZ p G)=ZB (lcs G 0):=EI 0
  have h2:=Xj (frattini G)
  rw[lK qV,eD qV]at h2
  have h3:ZB (lcs G 0)=ZB G:=by rw[lcs_zero,Yq]
  have h4:0<ZB (bZ p G):=XJ
  have h6:p^gR p s u 0*ZB (bZ p G)=p^ZP G*ZB (bZ p G):=by
   rw[← h2, ← h3,h1]
  exact Zj hp.two_le (YF h4 h6)
 have jD:∀ w i,i<gR p s u (w+1)→N6 p s u (w+1) i<gR p s u w:=
   fun w i hi=> (mC p s u (gG p s u) lH kG w hi).1
 have jE:∀ w i,i<gR p s u (w+1)→ AO p s u (w+1) i<s:=
   fun w i hi=> (mC p s u (gG p s u) lH kG w hi).2.1
 have H1:∀ i,i<gR p s u 1→N6 p s u 1 i<AO p s u 1 i:=
   fun i hi=> (mC p s u (gG p s u) lH kG 0 hi).2.2.1 rfl
 have Hx:∀ w i,i<gR p s u (w+1)→ Aw p s u (w+1) i=
     ⁅Aw p s u w (N6 p s u (w+1) i),Aw p s u 0 (AO p s u (w+1) i)⁆:=by
  intro w i hi
  obtain ⟨-,hc, -,he⟩:=mC p s u (gG p s u) lH kG w hi
  have e0:Aw p s u 0 (AO p s u (w+1) i)=u (AO p s u (w+1) i):= oH p s u hc
  rw[e0]
  exact he
 have Qb:∀ k≤ s,∀ a b,a<b→ b<k→⁅u a,u b⁆∈
     ZA (Aw p s u 1 '' {i | i<gR p s u 1∧AO p s u 1 i<k})⊔pN p G:=
   fun k hk a b hab hb=>nD p s u (gG p s u) lH kV hk hab hb
 have BX:∀ i i',i≤ i'→i'<gR p s u 1→ AO p s u 1 i≤AO p s u 1 i':=
   fun i i' h gJ=>vT p s u (gG p s u) h gJ
 have GS:∀ i i',i<gR p s u 1→i'<gR p s u 1→N6 p s u 1 i=N6 p s u 1 i'→
     AO p s u 1 i=AO p s u 1 i'→i=i':=
   fun i i' hi gJ hp' hc=>DA p s u (gG p s u) hi gJ hp' hc
 have Hw3:∀ i,i<gR p s u 2→ AO p s u 2 i≤AO p s u 1 (N6 p s u 2 i):=
   fun i hi=>aam p s u (gG p s u) hi
 obtain ⟨d,X,pO,n8, -⟩:=JP (L:=N+1) (r :=gR p s u) (xs:=Aw p s u)
   (pa:=N6 p s u) (co:=AO p s u) hp hG u kG jD jE H1 Hx kV wc (fun w _=>hU w) hL
   (by omega) BK (fun w _=>EI w) Qb BX GS iz Hw3
 refine ⟨d,X,bF (N+1) (gR p s u),pO,?_,?_,n8⟩
 · have h1:=n8.fF.card
   rw[hG]at h1
   have h2:=Zj hp.two_le h1
   rw[h2]
   exact n8.GU
 · rw[lC (Z5 _)]
   exact aej
lemma r6 [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m)
    (w8:lcs G 1≠⊥):
    ∃ (u :ℕ→G) (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ),
      2≤b8 G∧d.s=b8 G∧
      lcs G 1≤⁅ZA (u '' ZI d.s),ZA (u '' ZI d.s)⁆⊔
        lcs G 2∧
      cW (pN p G) u d.s∧d7 (pN p G) u d.s=lcs G 1∧
      (∀ k<d.s,u k∉ZA (u '' ZI k)⊔bZ p G)∧
      d.n≤ m∧r 0=ZP G∧aE p u d X r :=by
 obtain ⟨bR,u,iz,hW,jw,dC⟩:=FL hp hG w8
 obtain ⟨d,X,r,pO,bY,aea,n8⟩:=H_ hp hG bR u iz hW jw
 refine ⟨u,d,X,r,bR,pO,?_,?_,?_,?_,bY,aea,n8⟩
 · rw[pO]
   exact dC
 · rw[pO]
   exact iz
 · rw[pO]
   exact hW
 · rw[pO]
   exact jw
end aY
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
abbrev aR (c:ℕ) (r :Fin c→ℕ):Type:=Σ i:Fin c,Fin (r i)
abbrev kJ (p c:ℕ) (r :Fin c→ℕ) (a:aR c r→ℕ):Type:=
  (k:aR c r)→(h:aR c r)→Fin (p^a h)
section PowerWordCount
variable (p:ℕ) {c:ℕ} {r :Fin c→ℕ} (a:aR c r→ℕ)
def kB (k h:aR c r) (x:ℕ):Prop:=
  k.1<h.1∨(h.1=k.1∧h.2.val<k.2.val∧p∣x)∨x =0
def oI (B:kJ p c r a):Prop:=∀ k h,kB p k h (B k h).val
def Cz (k h:aR c r):ℕ:=
  (if k.1<h.1 then a h else 0)+(if h.1=k.1∧h.2.val<k.2.val then a h - 1 else 0)
def sL (i:Fin c):ℕ:=∑ v:Fin (r i),a ⟨i,v⟩
def oq (i:Fin c):ℕ:=∑ u∈Zb.filter (fun u=>i<u),sL a u
def qC:ℕ:=
  ∑ i:Fin c,(r i* oq a i+∑ v:Fin (r i),(r i - 1 - v.val)*(a ⟨i,v⟩ - 1))
def oc:ℕ:=
  ∑ i:Fin c,(r i* oq a i+(r i - 1)*(sL a i - r i))
lemma Q2 (k h:aR c r):
    ZB {x:Fin (p^a h)//kB p k h x.val}≤p^Cz a k h:=by
 unfold Cz
 by_cases h1:k.1<h.1
 · have h2:¬ (h.1=k.1∧h.2.val<k.2.val):=by
     intro h'
     rw[h'.1]at h1
     exact Ut _ h1
   rw[if_pos h1,if_neg h2,add_zero]
   calc ZB {x:Fin (p^a h)//kB p k h x.val}≤ZB (Fin (p^a h)):=
         Finite.card_subtype_le _
     _=p^a h:=Xx _
 · by_cases h2:h.1=k.1∧h.2.val<k.2.val
   · rw [if_neg h1,if_pos h2,zero_add]
     have wO:∀ x:{x:Fin (p^a h)//kB p k h x.val},p∣x.1.val:=by
      intro x
      have hx:=x.2
      unfold kB at hx
      rcases hx with h' | ⟨_,_,hd⟩ | h0
      · exact absurd h' h1
      · exact hd
      · rw[h0]
        exact dvd_zero p
     have f9:∀ x:{x:Fin (p^a h)//kB p k h x.val},x.1.val/p<p^(a h - 1):=by
      intro x
      have hx:x.1.val<p^a h:=x.1.isLt
      rcases Yl (a h) with ha | ha
      · have hp1:p^a h=1:=by rw[ha,XC]
        have kV:x.1.val=0:=by omega
        have e:a h - 1=0:=by omega
        rw[e,kV,Nat.zero_div,XC]
        exact Nat.one_pos
      · obtain ⟨n,hn⟩:∃ n,a h=n+1:=⟨a h - 1,by omega⟩
        have pW:x.1.val<p*p^n:=by
         rw[← Vh, ← hn]
         exact hx
        have e:a h - 1=n:=by omega
        rw[e]
        exact Nat.div_lt_of_lt_mul pW
     let f:{x:Fin (p^a h)//kB p k h x.val}→Fin (p^(a h - 1)):=
       fun x => ⟨x.1.val/p,f9 x⟩
     have hf:Zw f:=by
      intro x y A7
      have e:x.1.val/p=y.1.val/p:= congrArg SN A7
      apply Zn
      apply YQ
      calc x.1.val=x.1.val/p*p:=(OP (wO x)).symm
        _=y.1.val/p*p:=by rw[e]
        _=y.1.val:= OP (wO y)
     calc ZB {x:Fin (p^a h)//kB p k h x.val}≤ZB (Fin (p^(a h - 1))):=
           Z7 f hf
       _=p^(a h - 1):=Xx _
   · rw [if_neg h1,if_neg h2,add_zero,XC]
     have h0:∀ x:{x:Fin (p^a h)//kB p k h x.val},x.1.val=0:=by
      intro x
      have hx:=x.2
      unfold kB at hx
      rcases hx with h' | ⟨e1,e2,_⟩ | h0
      · exact absurd h' h1
      · exact (h2 ⟨e1,e2⟩).elim
      · exact h0
     have hf:Zw (fun _:{x:Fin (p^a h)//kB p k h x.val}=> ()):=by
       intro x y _
       apply Zn
       apply YQ
       rw[h0 x,h0 y]
     calc ZB {x:Fin (p^a h)//kB p k h x.val}≤ZB Unit:=
           Z7 _ hf
       _=1:=Nat.card_unique
lemma Fe:
    ZB {B:kJ p c r a//oI p a B}≤p^(∑ k,∑ h,Cz a k h):=by
 have e1:{B:kJ p c r a//oI p a B}≃
     ((k:aR c r)→{row:(h:aR c r)→Fin (p^a h)//
       ∀ h,kB p k h (row h).val}):=
   @Equiv.subtypePiEquivPi (aR c r) (fun _=> (h:aR c r)→Fin (p^a h))
     (fun k row=> ∀ h,kB p k h (row h).val)
 have e2:∀ k:aR c r,{row:(h:aR c r)→Fin (p^a h)//
     ∀ h,kB p k h (row h).val}≃
     ((h:aR c r)→{x:Fin (p^a h)//kB p k h x.val}):=
   fun k=> @Equiv.subtypePiEquivPi (aR c r) (fun h=>Fin (p^a h))
     (fun h x =>kB p k h x.val)
 rw[Z9 e1,P7]
 calc ∏ k,ZB {row:(h:aR c r)→Fin (p^a h)//∀ h,kB p k h (row h).val}
       = ∏ k,∏ h,ZB {x:Fin (p^a h)//kB p k h x.val}:=by
         refine Tv rfl fun k _=>?_
         rw[Z9 (e2 k),P7]
   _ ≤ ∏ k,∏ h,p^Cz a k h:=
         U3 fun k _=>U3 fun h _=>Q2 p a k h
   _ = p ^(∑ k,∑ h,Cz a k h):=by
         simp only[XG]
lemma abQ:∑ k,∑ h,Cz a k h=qC a:=by
 unfold qC
 rw[Tf]
 refine Z6 rfl fun i _=>?_
 have hA:∑ h:aR c r,(if i<h.1 then a h else 0)= oq a i:=by
   rw[Tf]
   unfold oq sL
   rw[Xo]
   refine Z6 rfl fun u _=>?_
   by_cases hu:i<u
   · simp[hu]
   · simp[hu]
 have hB:∀ j:Fin (r i),
     ∑ h:aR c r,(if h.1=i∧h.2.val<j.val then a h - 1 else 0)=
       ∑ v:Fin (r i),(if v.val<j.val then a ⟨i,v⟩ - 1 else 0):=by
   intro j
   rw[Tf,Fintype.sum_eq_single i]
   · simp
   · intro u hu
     simp[hu]
 have aeO:∀ j:Fin (r i),∑ h,Cz a ⟨i,j⟩ h=
     oq a i+∑ v:Fin (r i),(if v.val<j.val then a ⟨i,v⟩ - 1 else 0):=by
   intro j
   rw[← hA, ← hB j, ← WG]
   rfl
 rw [Z6 rfl fun j _=>aeO j,WG,XB,
   Y9,Z4,smul_eq_mul,OQ]
 congr 1
 refine Z6 rfl fun v _=>?_
 rw[← Xo,XB,smul_eq_mul]
 congr 1
 rw[← Fin.card_Ioi (a:=v)]
 congr 1
 ext j
 simp
lemma BU (ha:∀ k,1≤a k):qC a≤oc a:=by
 unfold qC oc
 refine YS fun i _=>?_
 have hs:∑ v:Fin (r i),(a ⟨i,v⟩ - 1)=sL a i - r i:=by
  have h1:∑ v:Fin (r i),(a ⟨i,v⟩ - 1+1)=sL a i:=
    Z6 rfl fun v _=>V6 (ha _)
  rw [WG,XB,Y9,Z4,
    smul_eq_mul,Uj]at h1
  omega
 have h2:∑ v:Fin (r i),(r i - 1 - v.val)*(a ⟨i,v⟩ - 1)≤
     ∑ v:Fin (r i),(r i - 1)*(a ⟨i,v⟩ - 1):=
   YS fun v _=>Zt (RV _ _) YI
 rw[← OX,hs]at h2
 exact Tj h2 _
lemma Jh:
    ZB {B:kJ p c r a//oI p a B}≤p^qC a:=by
 rw[← abQ]
 exact Fe p a
end PowerWordCount
section PowerWordGroup
variable {p:ℕ} [hp:Fact p.Prime]
lemma wS {Q:Type u} [Group Q] [Finite Q] (hQ:IsPGroup p Q)
    {n:ℕ} (y:Fin n→Q) (d5:ZA (ZF y)=⊤)
    (QH:∀ v,ZA (y '' {w | w≠v})≠⊤) (e:Fin n→ℕ)
    (he:(ZV fun v=>y v^e v).prod∈frattini Q) (v:Fin n):p∣e v:=by
  by_contra hv
  have kD:(dN Q).ker= frattini Q:=Ka hQ
  have qv:∏ w,(dN Q) (y w)^e w=1:=by
   have h1:(dN Q) (ZV fun v=>y v^e v).prod=1:=by
     rw[← Zm,kD]
     exact he
   rw[Ri,UG,Ov]at h1
   simp only[TW,map_pow]at h1
   exact h1
  have hM:(dN Q) (y v)^e v∈(ZA (y '' {w | w≠v})).map (dN Q):=by
    have h2:(dN Q) (y v)^e v*
        ∏ w∈Zb.erase v,(dN Q) (y w)^e w=1:=by
     rw [Ud Zb (fun w=> (dN Q) (y w)^e w)
       (Ze v)]
     exact qv
    have h3:∏ w∈Zb.erase v,(dN Q) (y w)^e w∈
        (ZA (y '' {w | w≠v})).map (dN Q):=by
      refine prod_mem fun w hw=>?_
      have cO:y w∈y '' {w | w≠v}:=⟨w,WE hw,rfl⟩
      exact pow_mem (V9 (dN Q) (ZD cO)) _
    rw[TE h2]
    exact inv_mem h3
  have ad_:(dN Q) (y v)^p=1:=by
   rw[← map_pow, ← Zm,kD,eD hQ]
   exact f8 p (y v)
  have acn:Nat.Coprime (e v) p:=
    Nat.Coprime.symm ((Tn hp.out).mpr hv)
  have hyM:(dN Q) (y v)∈(ZA (y '' {w | w≠v})).map (dN Q):=by
    have e1:(dN Q) (y v)=((dN Q) (y v)^(e v:ℤ))^(Nat.gcdA (e v) p)*
        ((dN Q) (y v)^(p:ℤ))^(Nat.gcdB (e v) p):=by
     rw [← Ty, ← Ty, ← Ob, ← OV,Nat.Coprime.gcd_eq_one acn,
       PO,zpow_one]
    rw[e1]
    refine mul_mem (Oc ?_ _) (Oc ?_ _)
    · rw[Wr]
      exact hM
    · rw[Wr,ad_]
      exact one_mem _
  obtain ⟨s,hs,hsy⟩:=Zp.mp hyM
  have hyK:y v∈ZA (y '' {w | w≠v})⊔frattini Q:=by
    have hk:s⁻¹*y v∈frattini Q:=by
     rw[← kD,Zm,YN,WA,hsy,Od]
    have oL:y v=s*(s⁻¹*y v):=by group
    rw[oL]
    exact VR hs hk
  have qA:ZA (y '' {w | w≠v})⊔frattini Q=⊤:=by
    rw[Yn, ← d5,ZE]
    rintro _ ⟨w,rfl⟩
    by_cases hw:w=v
    · rw[hw]
      exact hyK
    · have cO:y w∈y '' {w | w≠v}:=⟨w,hw,rfl⟩
      exact ZL (ZD cO)
  exact QH v (e8 qA)
lemma Bh {H:Type u} [Group H] (N:Subgroup H) [N.Normal]
    [Finite (H⧸N)] (hQ:IsPGroup p (H⧸N)) {n:ℕ} (x:Fin n→H)
    (d5:ZA (ZF fun v=> (x v:H⧸N))=⊤)
    (QH:∀ v,ZA ((fun w=> (x w:H⧸N)) '' {w | w≠v})≠⊤)
    (j:Fin n) (A:ℕ) (hA:1≤A) (b:Fin n→ℕ) (z:H) (hz:z∈N)
    (nW:x j^p^A=(ZV fun v=>x v^b v).prod*z) (v:Fin n):p∣b v:=by
  refine wS hQ (fun v=> (x v:H⧸N)) d5 QH b ?_ v
  show (ZV fun v=> (x v:H⧸N)^b v).prod∈frattini (H⧸N)
  have h1:((x j^p^A:H):H⧸N)=(((ZV fun v=>x v^b v).prod:H):H⧸N):=by
    rw[nW,QuotientGroup.mk_mul,(Yb z).mpr hz,Uj]
  have h2:(((ZV fun v=>x v^b v).prod:H):H⧸N)=
      (ZV fun v=> (x v:H⧸N)^b v).prod:=by
    rw[← Yh,Ri,UG]
    simp only[TW,Yh,VE]
  rw[← h2, ← h1,VE,eD hQ]
  obtain ⟨A',rfl⟩:∃ A',A=A'+1:=⟨A - 1,by omega⟩
  rw[show p^(A'+1)=p*p^A' from Vh p A',WP]
  exact pow_mem (f8 p _) _
abbrev fo (G:Type u) [Group G] (i:ℕ):Type u:=
  ↥(lcs G i)⧸(lcs G (i+1)).subgroupOf (lcs G i)
structure k6 (p:ℕ) {G:Type u} [Group G] {c:ℕ} {r :Fin c→ℕ}
    (a:aR c r→ℕ) (g:aR c r→G) (B:kJ p c r a):Prop where
  mem:∀ k,g k∈lcs G k.1
  gen :∀ i:Fin c,ZA (ZF fun v:Fin (r i)=>
      (YB (⟨g ⟨i,v⟩,mem ⟨i,v⟩⟩:lcs G i):fo G i))=⊤
  irr :∀ (i:Fin c) (v:Fin (r i)),ZA ((fun w:Fin (r i)=>
      (YB (⟨g ⟨i,w⟩,mem ⟨i,w⟩⟩:lcs G i):fo G i)) '' {w | w≠v})≠⊤
  pos:∀ k,1≤a k
  supp:∀ k h,¬ k.1<h.1→¬ (h.1=k.1∧h.2.val<k.2.val)→(B k h).val=0
  pow : ∀ (i:Fin c) (j:Fin (r i)),g ⟨i,j⟩^p^a ⟨i,j⟩=
      (ZV fun v:Fin (r i)=>g ⟨i,v⟩^(B ⟨i,j⟩ ⟨i,v⟩).val).prod*
      (ZV fun u:Fin c=>if i<u then
        (ZV fun v:Fin (r u)=>g ⟨u,v⟩^(B ⟨i,j⟩ ⟨u,v⟩).val).prod else 1).prod
lemma m5 {G:Type u} [Group G] {c:ℕ} {r :Fin c→ℕ} (g:aR c r→G)
    (cO:∀ k,g k∈lcs G k.1) (b:aR c r→ℕ) (i:Fin c):
    (List.ofFn fun u:Fin c=>if i<u then
      (ZV fun v:Fin (r u)=>g ⟨u,v⟩^b ⟨u,v⟩).prod else 1).prod∈
        lcs G ((i:ℕ)+1):=by
  refine W8 _ fun x hx =>?_
  rw[XH]at hx
  obtain ⟨u,rfl⟩:=hx
  dsimp only
  split_ifs with hu
  · refine W8 _ fun y hy=>?_
    rw[XH]at hy
    obtain ⟨v,rfl⟩:=hy
    exact X4 _ (a9 (Nat.succ_le_of_lt (hu:(i:ℕ)<u))
      (cO ⟨u,v⟩)) _
  · exact Ym _
lemma k6.Ls {G:Type u} [Group G] [Finite G] (hG:IsPGroup p G)
    {c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} {B:kJ p c r a}
    (hd:k6 p a g B) (i:Fin c) (j v:Fin (r i)):
    p∣(B ⟨i,j⟩ ⟨i,v⟩).val:=by
 have hQ:IsPGroup p (fo G i):=(hG.to_subgroup _).to_quotient _
 have gd:=m5 g hd.mem (fun h=> (B ⟨i,j⟩ h).val) i
 have Nm:(ZV fun u:Fin c=>if i<u then
     (ZV fun v:Fin (r u)=>g ⟨u,v⟩^(B ⟨i,j⟩ ⟨u,v⟩).val).prod else 1).prod∈
       lcs G i:=a9 (Xd _) gd
 have hz:(⟨_,Nm⟩:lcs G i)∈(lcs G ((i:ℕ)+1)).subgroupOf (lcs G i):=
   ZU.mpr gd
 have nW:(⟨g ⟨i,j⟩,hd.mem ⟨i,j⟩⟩:lcs G i)^p^a ⟨i,j⟩=
     (ZV fun w:Fin (r i)=>
       (⟨g ⟨i,w⟩,hd.mem ⟨i,w⟩⟩:lcs G i)^(B ⟨i,j⟩ ⟨i,w⟩).val).prod*⟨_,Nm⟩:=by
   apply (lcs G i).subtype_injective
   rw[YN,map_pow,Ri,UG]
   simp only[TW,map_pow,Ue]
   exact hd.pow i j
 exact Bh ((lcs G ((i:ℕ)+1)).subgroupOf (lcs G i)) hQ
   (fun w=> (⟨g ⟨i,w⟩,hd.mem ⟨i,w⟩⟩:lcs G i)) (hd.gen i) (hd.irr i) j (a ⟨i,j⟩)
   (hd.pos _) (fun w=> (B ⟨i,j⟩ ⟨i,w⟩).val) _ hz nW v
lemma k6.adb {G:Type u} [Group G] [Finite G] (hG:IsPGroup p G)
    {c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G} {B:kJ p c r a}
    (hd:k6 p a g B):oI p a B:=by
 rintro ⟨i,j⟩ ⟨u,v⟩
 by_cases h1:i<u
 · exact XD h1
 by_cases h2:u=i∧v.val<j.val
 · obtain ⟨hu,hv⟩:=h2
   subst hu
   exact XU (XD ⟨rfl,hv,hd.Ls hG _ _ _⟩)
 · exact XU (XU (hd.supp ⟨i,j⟩ ⟨u,v⟩ h1 h2))
def lA (p c:ℕ) (r :Fin c→ℕ) (a:aR c r→ℕ):Set (kJ p c r a):=
  {B | ∃ (G:Type) (_:Group G) (_:Finite G) (g:aR c r→G),
    IsPGroup p G∧k6 p a g B}
lemma A4 (c:ℕ) (r :Fin c→ℕ) (a:aR c r→ℕ):
    (lA p c r a).ncard≤p^qC a:=by
 have gX:lA p c r a⊆{B | oI p a B}:=by
   rintro B ⟨G,_,_,g,hG,hd⟩
   exact hd.adb hG
 calc (lA p c r a).ncard≤{B | oI p a B}.ncard:=
       YW gX (Zr _)
   _=ZB {B:kJ p c r a//oI p a B}:=(WB _).symm
   _≤p^qC a:=Jh p a
lemma Lg (c:ℕ) (r :Fin c→ℕ) (a:aR c r→ℕ) (ha:∀ k,1≤a k):
    (lA p c r a).ncard≤p^oc a:=
  (A4 c r a).trans
    (Zk hp.out.pos (BU a ha))
lemma z5 {Q:Type u} [Group Q] {n:ℕ} (y:Fin n→Q)
    (oD:∀ (m:ℕ) (z:Fin m→Q),ZA (ZF z)=⊤→n≤ m)
    (v:Fin n):ZA (y '' {w | w≠v})≠⊤:=by
  intro qA
  obtain ⟨m,rfl⟩:∃ m,n=m+1:=⟨n - 1,by have:=v.isLt; omega⟩
  have hr :ZF (y∘v.succAbove)=y '' {w | w≠v}:=by
    rw[Wh,Fin.range_succAbove]
    ext w
    simp
  have h:= oD m (y∘v.succAbove) (by rw[hr]; exact qA)
  omega
lemma kF {M:Type*} [Monoid M] (n:ℕ):∀ (f:Fin n→M) (i:Fin n),
    (∀ u,u< i→ f u=1)→
    (ZV f).prod= f i*(ZV fun u=>if i<u then f u else 1).prod:=by
  induction n with
  | zero=>intro f i; exact i.elim0
  | succ n ih=>
    intro f i hf
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i',rfl⟩
    · simp[TD,Fin.succ_pos]
    · have hf0:f 0=1:=hf 0 (Fin.succ_pos i')
      have hrec:=ih (fun u=>f u.succ) i'
        (fun u hu=>hf u.succ (TJ.mpr hu))
      rw[TD,RO,hf0,Ws,hrec]
      conv_rhs=>rw[TD,RO]
      simp[TJ,Ou]
section Bridge
variable {G:Type u} [Group G] {c:ℕ} {r :Fin c→ℕ}
def c9 (g:aR c r→G) (e:aR c r→ℕ) (u:Fin c):G:=
  (ZV fun v:Fin (r u)=>g ⟨u,v⟩^e ⟨u,v⟩).prod
def jK (g:aR c r→G) (e:aR c r→ℕ):G:=
  (ZV fun u:Fin c=>c9 g e u).prod
def Ao (g:aR c r→G) (i:Fin c) (j:ℕ):Subgroup G:=
  ZA {x | ∃ v:Fin (r i),v.val<j∧g ⟨i,v⟩=x}⊔lcs G ((i:ℕ)+1)
def FQ (i:Fin c) (j:ℕ) (e:aR c r→ℕ):Prop:=
  ∀ h:aR c r,(h.1< i∨(h.1=i∧j≤h.2.val))→e h=0
structure o4 (p:ℕ) (a:aR c r→ℕ) (g:aR c r→G) where
  coord:G→(h:aR c r)→Fin (p^a h)
  uniq:∀ e:(h:aR c r)→Fin (p^a h),coord (jK g fun h=> (e h).val)=e
  sub :∀ (i:Fin c) (j:ℕ) (x:G),x∈Ao g i j→
    ∃ e:(h:aR c r)→Fin (p^a h),
      FQ i j (fun h=> (e h).val)∧jK g (fun h=> (e h).val)=x
lemma o4.rP {p:ℕ} {a:aR c r→ℕ} {g:aR c r→G}
    (nf:o4 p a g) (i:Fin c) (j:ℕ) (x:G) (hx:x∈Ao g i j):
    FQ i j (fun h=> (nf.coord x h).val)∧
      jK g (fun h=> (nf.coord x h).val)=x:=by
  obtain ⟨e,he,qv⟩:=nf.sub i j x hx
  have hc:nf.coord x =e:=by
   rw[← qv]
   exact nf.uniq e
  rw[hc]
  exact ⟨he,qv⟩
structure aY (p:ℕ) (a:aR c r→ℕ) (g:aR c r→G) where
  mem:∀ k,g k∈lcs G k.1
  gen :∀ i:Fin c,ZA (ZF fun v:Fin (r i)=>
      (YB (⟨g ⟨i,v⟩,mem ⟨i,v⟩⟩:lcs G i):fo G i))=⊤
  minimum:∀ (i:Fin c) (n:ℕ) (y:Fin n→ fo G i),
    ZA (ZF y)=⊤→ r i≤n
  pos:∀ k,1≤a k
  rel:∀ (i:Fin c) (j:Fin (r i)),g ⟨i,j⟩^p^a ⟨i,j⟩∈Ao g i j.val
  nf:o4 p a g
def aY.dH {p:ℕ} {a:aR c r→ℕ} {g:aR c r→G}
    (S:aY p a g):kJ p c r a:=
  fun k=>S.nf.coord (g k^p^a k)
lemma aY.Ec {p:ℕ} {a:aR c r→ℕ} {g:aR c r→G}
    (S:aY p a g):k6 p a g S.dH where
  mem:=S.mem
  gen:=S.gen
  irr := fun i v=>z5 _ (S.minimum i) v
  pos:=S.pos
  supp :=by
    rintro ⟨i,j⟩ ⟨u,v⟩ h1 h2
    have hs:=(S.nf.rP i j.val _ (S.rel i j)).1
    refine hs ⟨u,v⟩ ?_
    have n5:u≤ i:=not_lt.mp h1
    rcases lt_or_eq_of_le n5 with hu | hu
    · exact XD hu
    · subst hu
      exact XU ⟨rfl,not_lt.mp fun hv=>h2 ⟨rfl,hv⟩⟩
  pow := by
    intro i j
    obtain ⟨hs,qv⟩:=S.nf.rP i j.val _ (S.rel i j)
    show g ⟨i,j⟩^p^a ⟨i,j⟩=
      (ZV fun v:Fin (r i)=>
        g ⟨i,v⟩^(S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) ⟨i,v⟩).val).prod*
      (List.ofFn fun u:Fin c=>if i<u then
        (ZV fun v:Fin (r u)=>
          g ⟨u,v⟩^(S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) ⟨u,v⟩).val).prod else 1).prod
    have hf:∀ u,u< i→
        c9 g (fun h=> (S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) h).val) u=1:=by
      intro u hu
      unfold c9
      refine WC fun x hx =>?_
      rw[XH]at hx
      obtain ⟨v,rfl⟩:=hx
      have h0:(S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) ⟨u,v⟩).val=0:=
        hs ⟨u,v⟩ (XD hu)
      show g ⟨u,v⟩^(S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) ⟨u,v⟩).val=1
      rw[h0,XC]
    have oL:=kF _
      (fun u=>c9 g (fun h=> (S.nf.coord (g ⟨i,j⟩^p^a ⟨i,j⟩) h).val) u) i hf
    conv_lhs=>rw[← qv]
    exact oL
end Bridge
lemma aY.LO {G:Type} [Group G] [Finite G] (hG:IsPGroup p G)
    {c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ} {g:aR c r→G}
    (S:aY p a g):S.dH∈lA p c r a:=
  ⟨G,inferInstance,inferInstance,g,hG,S.Ec⟩
end PowerWordGroup
end OMA.SimsLite
namespace OMA.SimsLite
section DataCount
lemma zF {α β:Type*} {S:Set α} (D:Finset β) (F:α→β)
    (hF:∀ s∈S,F s∈D) (eW:WT F S):S.ncard≤D.card:=by
 have h:=YL (t:=(D:Set β)) F
   (fun s hs=>Yt.2 (hF s hs)) eW D.finite_toSet
 rwa[Xy]at h
lemma CJ {α β:Type*} {S:Set α} (D:Finset β) (P:α→β→Prop)
    (nZ:∀ s∈S,∃ d∈D,P s d)
    (aa1:∀ s₁∈S,∀ s₂∈S,∀ d,P s₁ d→P s₂ d→s₁=s₂):S.ncard≤D.card:=by
 classical
 rcases D.eq_empty_or_nonempty with hD | ⟨d₀, -⟩
 · have hS:S= ∅ :=by
     ext s
     simp only[UR,iff_false]
     intro hs
     obtain ⟨d,hd, -⟩:=nZ s hs
     simp[hD]at hd
   simp[hS]
 · let F:α→β:= fun s=>if h:∃ d∈D,P s d then h.choose else d₀
   have hF:∀ s∈S,F s∈D ∧P s (F s):=by
    intro s hs
    have h:=nZ s hs
    simp only[F,dif_pos h]
    exact h.choose_spec
   refine zF D F (fun s hs=> (hF s hs).1) ?_
   intro s₁ h₁ s₂ h₂ heq
   have h₂':P s₂ (F s₁):=by
    rw[heq]
    exact (hF s₂ h₂).2
   exact aa1 s₁ h₁ s₂ h₂ (F s₁) (hF s₁ h₁).2 h₂'
lemma Dh {ι α:Type*} {β:ι→Type*} {S:Set α} (I:Finset ι)
    (D:∀ i,Finset (β i)) (P:∀ i,α→β i→Prop)
    (nZ:∀ s∈S,∃ i∈I,∃ d∈D i,P i s d)
    (aa1:∀ s₁∈S,∀ s₂∈S,∀ i d,P i s₁ d→P i s₂ d→s₁=s₂):
    S.ncard≤∑ i∈I,(D i).card:=by
 rw[← P8]
 refine CJ (I.sigma D) (fun s x =>P x.1 s x.2) ?_ ?_
 · intro s hs
   obtain ⟨i,hi,d,hd,h⟩:=nZ s hs
   exact ⟨⟨i,d⟩,SH.2 ⟨hi,hd⟩,h⟩
 · rintro s₁ h₁ s₂ h₂ ⟨i,d⟩ hP₁ hP₂
   exact aa1 s₁ h₁ s₂ h₂ i d hP₁ hP₂
abbrev oN (k n:ℕ):Type:=
  {a:Fin k→Fin (n+1)//(∀ i,0< (a i).val)∧∑ i,(a i).val=n}
def oN.toComp {k n:ℕ} (a:oN k n):Composition n where
  blocks:=ZV (fun i=> (a.1 i).val)
  blocks_pos:=by
    intro x hx
    rw[List.mem_ofFn]at hx
    obtain ⟨i,rfl⟩:=hx
    exact a.2.1 i
  blocks_sum:=by
    rw[List.sum_ofFn]
    exact a.2.2
lemma oN.qE (k n:ℕ):Zw (@oN.toComp k n):=by
 intro a b h
 have h2:ZV (fun i=> (a.1 i).val)=ZV (fun i=> (b.1 i).val):=
   congrArg Ra h
 have h3:=P9 h2
 apply Zn
 funext i
 exact YQ (congrFun h3 i)
lemma AR (k n:ℕ):Zy (oN k n)≤2^(n - 1):=
  (SO _ (oN.qE k n)).trans_eq (composition_card n)
abbrev f5 (m c:ℕ):Type:=
  {r :Fin c→Fin (m+1)//(∀ i,0< (r i).val)∧∑ i,(r i).val≤ m}
def f5.toComp {m c:ℕ} (r :f5 m c):Composition (m+1) where
  blocks:=ZV (fun i=> (r.1 i).val) ++[m+1 - ∑ i,(r.1 i).val]
  blocks_pos:=by
    intro x hx
    rw[List.mem_append,List.mem_ofFn,List.mem_singleton]at hx
    rcases hx with ⟨i,rfl⟩ | rfl
    · exact r.2.1 i
    · have:=r.2.2
      omega
  blocks_sum:=by
    rw[List.sum_append,List.sum_ofFn,List.sum_singleton]
    have:=r.2.2
    omega
lemma f5.qE (m c:ℕ):Zw (@f5.toComp m c):=by
 intro a b h
 have h2:ZV (fun i=> (a.1 i).val) ++[m+1 - ∑ i,(a.1 i).val]
     =ZV (fun i=> (b.1 i).val) ++[m+1 - ∑ i,(b.1 i).val]:=
   congrArg Ra h
 have h3:ZV (fun i=> (a.1 i).val)=ZV (fun i=> (b.1 i).val):=
   List.append_inj_left' h2 (by simp)
 have h4:=P9 h3
 apply Zn
 funext i
 exact YQ (congrFun h4 i)
lemma JE (m c:ℕ):Zy (f5 m c)≤2^m:=by
 have h:=SO _ (f5.qE m c)
 rw[composition_card,XO]at h
 exact h
def f5.tot {m c:ℕ} (r :f5 m c):ℕ:=∑ i,(r.1 i).val
def f5.r2 {m c:ℕ} (r :f5 m c):ℕ:=
  ∑ i∈Zb.filter (fun i:Fin c=>i.val=1),(r.1 i).val
def f5.r3 {m c:ℕ} (r :f5 m c):ℕ:=
  ∑ i∈Zb.filter (fun i:Fin c=>2≤ i.val),(r.1 i).val
lemma f5.Qt {m c:ℕ} (r :f5 m c):r.r2+r.r3≤ m:=by
 have CH:Disjoint (Zb.filter (fun i:Fin c=>i.val=1))
     (Zb.filter (fun i:Fin c=>2≤ i.val)):=by
   rw[Finset.disjoint_filter]
   intro i _ h1 h2
   omega
 unfold f5.r2 f5.r3
 rw[← Finset.sum_union CH]
 exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans r.2.2
lemma rH {ι:Type*} [Fintype ι] (f:ι→ℕ) (A B:ℕ)
    (hA:Zy ι≤A) (hB:∀ i,f i≤B):∑ i,f i≤A*B:=by
 calc ∑ i,f i≤∑ _i:ι,B:=YS (fun i _=>hB i)
   _=Zy ι*B:=by simp
   _≤A*B:=Zt hA YI
abbrev KT (m s r₂ R₃:ℕ):Type:=(Fin r₂→Fin (s - 1))×(Fin R₃→Fin m×Fin m)
lemma NZ (m s r₂ R₃:ℕ):
    Zy (KT m s r₂ R₃)=(s - 1)^r₂*(m*m)^R₃:=by
 simp only[Tk,Fintype.card_fun,Z4]
lemma Ju (m s r₂ R₃:ℕ) (hs:s≤ m+1) (hr :r₂+R₃≤ m):
    Zy (KT m s r₂ R₃)≤ m^(2*m):=by
 rw[NZ]
 rcases Yl m with rfl | hm
 · have h1:r₂=0:=by omega
   have h2:R₃=0:=by omega
   subst h1
   subst h2
   simp
 · calc (s - 1)^r₂*(m*m)^R₃≤ m^r₂*(m*m)^R₃:=
         Zt (XX (by omega) _) YI
     _=m^(r₂+2*R₃):=by ring
     _≤ m^(2*m):=Zk hm (by omega)
lemma Io (R m:ℕ):Zy (oN R m)≤2^(m - 1):=
  AR R m
abbrev bC (m:ℕ):Type:=
  Σ c:Fin (m+1),Σ s:Fin (m+1),Σ r :f5 m c.val,
    oN (s.val - 1) r.r2×KT m s.val r.r2 r.r3×oN r.tot m
lemma J_ (m:ℕ):
    Zy (bC m)≤
      (m+1)*((m+1)*(2^m*(2^(m - 1)*(m^(2*m)*2^(m - 1))))):=by
 rw[TN]
 refine rH _ _ _ (by simp) (fun c=>?_)
 rw[TN]
 refine rH _ _ _ (by simp) (fun s=>?_)
 rw[TN]
 refine rH _ _ _ (JE m c.val) (fun r=>?_)
 have hr :=r.Qt
 rw[Tk,Tk]
 refine Zt ?_ (Zt ?_ ?_)
 · exact (AR _ _).trans (Zk (by norm_num) (by omega))
 · exact Ju m s.val r.r2 r.r3 (by omega) hr
 · exact Io r.tot m
lemma Dq (m:ℕ) (hm:1≤ m):
    Zy (bC m)≤(m+1)^(5*m+2):=by
 refine (J_ m).trans ?_
 have h1:2^(m - 1)≤2^m:=Zk (by norm_num) (RV m 1)
 have h2:m^(2*m)≤(m+1)^(2*m):=XX (Xd m) _
 have h8:(8:ℕ)≤(m+1)^3:=by
  calc (8:ℕ)=2^3:=by norm_num
    _≤(m+1)^3:=XX (by omega) 3
 have h3:2^m*2^m*2^m≤(m+1)^(3*m):=by
  calc 2^m*2^m*2^m=(2*2*2)^m:=by rw[OU,OU]
    _=8^m:=by norm_num
    _≤((m+1)^3)^m:=XX h8 m
    _=(m+1)^(3*m):=by rw[← WP]
 calc (m +1)*((m+1)*(2^m*(2^(m - 1)*(m^(2*m)*2^(m - 1)))))
     ≤ (m +1)*((m+1)*(2^m*(2^m*((m+1)^(2*m)*2^m)))):=
       Zt YI (Zt YI
         (Zt YI (Zt h1 (Zt h2 h1))))
   _=(m+1)^2*(2^m*2^m*2^m)*(m+1)^(2*m):=by ring
   _ ≤ (m+1)^2*(m+1)^(3*m)*(m+1)^(2*m):=
       Zt (Zt YI h3) YI
   _=(m+1)^(5*m+2):=by ring
end DataCount
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section ListProd
lemma u6 {D:Type u} [Group D]:∀ (n:ℕ) (f:Fin n→D),
    sprod n f=(ZV f).prod
  | 0,f=>by
    show (1:D)=(ZV f).prod
    rw[RP,List.prod_nil]
  | n+1,f=>by
    show f 0*sprod n (fun i=>f i.succ)=_
    rw[u6 n,TD,RO]
lemma Lj {D:Type u} {n n':ℕ} (h:n=n') (F:ℕ→D):
    ZV (fun t:Fin n=>F t.val)=ZV (fun t:Fin n'=>F t.val):=by
  subst h
  rfl
lemma Bz {D:Type u} [Monoid D] (r :ℕ→ℕ) (F:ℕ→D):∀ c:ℕ,
    (List.ofFn fun t:Fin (aD r c)=>F t.val).prod=
      (ZV fun i:Fin c=>
        (ZV fun v:Fin (r i.val)=>F (aD r i.val+v.val)).prod).prod
  | 0 => by
    show (ZV fun t:Fin 0=>F t.val).prod=
      (ZV fun i:Fin 0=>
        (ZV fun v:Fin (r i.val)=>F (aD r i.val+v.val)).prod).prod
    rw[RP,RP]
  | c + 1 =>by
    have hL:(ZV fun t:Fin (aD r c+r c)=>F t.val)=
        (ZV fun t:Fin (aD r c)=>F t.val) ++
          (ZV fun v:Fin (r c)=>F (aD r c+v.val)):=by
      rw[List.ofFn_add]<;>rfl
    have hR:(ZV fun i:Fin (c+1)=>
        (ZV fun v:Fin (r i.val)=>F (aD r i.val+v.val)).prod)=
        (ZV fun i:Fin c=>
          (ZV fun v:Fin (r i.val)=>F (aD r i.val+v.val)).prod) ++
          [(ZV fun v:Fin (r c)=>F (aD r c+v.val)).prod]:=by
      rw[List.ofFn_add]<;>rfl
    show (ZV fun t:Fin (aD r c+r c)=>F t.val).prod=_
    rw[hL,hR,OY,OY,Bz r F c,List.prod_singleton]
def tO {D:Type u} [One D] {n:ℕ} (f:Fin n→D) (k:ℕ):D:=
  if h:k<n then f ⟨k,h⟩ else 1
lemma DO {D:Type u} [One D] {n:ℕ} (f:Fin n→D) (t:Fin n):
    tO f t.val= f t:=by
 unfold tO
 exact dif_pos t.isLt
end ListProd
section LayerQuot
variable {G:Type u} [Group G]
lemma z8 (i:ℕ) {N:ℕ} (x:Fin N→G) (hx:∀ v,x v∈lcs G i)
    (h:lcs G i≤ZA (ZF x)⊔lcs G (i+1)):
    ZA (ZF fun v=>
      (YB (⟨x v,hx v⟩:lcs G i):fo G i))=⊤:=by
  set Y:=ZA (ZF fun v=>
      (YB (⟨x v,hx v⟩:lcs G i):fo G i)) with hY
  have hK:lcs G i≤(Y.comap (ZG ((lcs G (i+1)).subgroupOf (lcs G i)))).map
      (lcs G i).subtype:=by
   refine h.trans (sup_le ?_ ?_)
   · rw[ZE]
     rintro _ ⟨v,rfl⟩
     exact ⟨⟨x v,hx v⟩,ZD ⟨v,rfl⟩,rfl⟩
   · intro z hz
     have F9:z∈lcs G i:=a9 (Xd i) hz
     refine ⟨⟨z,F9⟩,?_,rfl⟩
     show ZG ((lcs G (i+1)).subgroupOf (lcs G i)) ⟨z,F9⟩∈Y
     have h1:ZG ((lcs G (i+1)).subgroupOf (lcs G i)) ⟨z,F9⟩=1:=
       (Yb _).mpr (ZU.mpr hz)
     rw[h1]
     exact Y.one_mem
  rw[Yn]
  rintro q -
  obtain ⟨z,rfl⟩:=Z1 q
  obtain ⟨z',F9,hzz⟩:=hK z.2
  have hz2:z'=z:=Zn hzz
  rw[hz2]at F9
  exact F9
lemma vG (i:ℕ) {N:ℕ} (x:Fin N→lcs G i)
    (h:ZA (ZF fun v=> (YB (x v):fo G i))=⊤):
    lcs G i≤ZA (ZF fun v=> (x v:G))⊔lcs G (i+1):=by
  intro z hz
  set M:=ZA (ZF fun v=> (x v:G))⊔lcs G (i+1) with hM
  have cT:ZA (ZF fun v=> (YB (x v):fo G i))≤
      (M.subgroupOf (lcs G i)).map
        (ZG ((lcs G (i+1)).subgroupOf (lcs G i))):=by
    rw[ZE]
    rintro _ ⟨v,rfl⟩
    exact ⟨x v,ZU.mpr
      (ZL (ZD ⟨v,rfl⟩)),rfl⟩
  rw[h]at cT
  obtain ⟨z',F9,hzz⟩:=
    cT (ZQ (YB (⟨z,hz⟩:lcs G i):fo G i))
  have afl:(YB z':fo G i)=YB ⟨z,hz⟩:=hzz
  have h2:z'⁻¹*⟨z,hz⟩∈(lcs G (i+1)).subgroupOf (lcs G i):=W6.mp afl
  have jN:((z'⁻¹*⟨z,hz⟩:lcs G i):G)∈lcs G (i+1):=ZU.mp h2
  have afy:(z':G)∈M:=ZU.mp F9
  have h3:z=(z':G)*((z'⁻¹*⟨z,hz⟩:lcs G i):G):=by simp
  rw[h3]
  exact M.mul_mem afy (ZO jN)
lemma MJ [Finite G] {p:ℕ} (hp:p.Prime) (i R:ℕ)
    (cZ:p^R*ZB (dK p G i)=ZB (lcs G i))
    (N:ℕ) (y:Fin N→ fo G i) (hy:ZA (ZF y)=⊤):R≤N:=by
 choose x hx using fun v=>Z1 (y v)
 have Qd:ZA (ZF fun v=> (YB (x v):fo G i))=⊤:=by
   have e:(fun v=> (YB (x v):fo G i))=y:= funext hx
   rw[e]
   exact hy
 have h1:=vG i x Qd
 have hxN:∀ j,tO (fun v=> (x v:G)) j∈lcs G i:=by
   intro j
   unfold tO
   split_ifs
   · exact (x _).2
   · exact one_mem _
 have wY:ZF (fun v=> (x v:G))⊆tO (fun v=> (x v:G)) '' ZI N:=by
   rintro _ ⟨v,rfl⟩
   exact ⟨v.val,v.isLt,DO _ v⟩
 have h2:lcs G i≤ZA (tO (fun v=> (x v:G)) '' ZI N)⊔dK p G i:=
   h1.trans (sup_le_sup (ZW wY) (dD p i))
 have hN:∀ j,(ZA (tO (fun v=> (x v:G)) '' ZI j)⊔
     dK p G i).Normal:= fun j=>
   j6 p i _ (by rintro _ ⟨k, -,rfl⟩; exact hxN k)
 have h3:=lQ hp.pos (dK p G i) (tO (fun v=> (x v:G))) hN
   (fun j=>sD p i _ (hxN j)) N
 have h4:ZB (lcs G i)≤p^N*ZB (dK p G i):=
   (YK h2).trans h3
 have h5:0<ZB (dK p G i):=XJ
 rw[← cZ]at h4
 have h6:p^R≤p^N:=Rb h4 h5
 by_contra hRN
 have e3:p^(N+1)≤p^R:=Zk hp.pos (by omega)
 have e1:p^(N+1)=p^N*p:=Xq p N
 have e2:p^N*2≤p^N*p:=Vq _ hp.two_le
 have e4:0<p^N:=Y7 hp.pos N
 rw[e1]at e3
 linarith
end LayerQuot
section Reindex
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G}
  {r :ℕ→ℕ}
abbrev m9 (r :ℕ→ℕ) (c:ℕ):Fin c→ℕ:= fun i=>r i.val
lemma NC {n:ℕ} (r :ℕ→ℕ) {c:ℕ} (hn:n=aD r c) (i:Fin c)
    (v:Fin (r i.val)):aD r i.val+v.val<n:=by
 have h1:=iw r (show i.val+1≤ c from i.isLt)
 rw[dO]at h1
 have h2:=v.isLt
 omega
def BG {n:ℕ} (r :ℕ→ℕ) {c:ℕ} (hn:n=aD r c) (k:aR c (m9 r c)):Fin n:=
  ⟨aD r k.1.val+k.2.val,NC r hn k.1 k.2⟩
lemma aE.Ip (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (k:aR c (m9 r c)):d.lv (BG r hn k)=k.1.val:=
  (hS.f4 (BG r hn k) k.1.val).mpr
    ⟨VZ _ _,Vm k.2.isLt _⟩
lemma aE.JH (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (t:Fin d.n):
    d.lv t<c:=by
 by_contra h
 have h1:=iw r (not_lt.mp h)
 have h2:=((hS.f4 t (d.lv t)).mp rfl).1
 have h3:=t.isLt
 omega
lemma aE.abx (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c):
    Zw (BG r hn):=by
 rintro ⟨i,v⟩ ⟨i',v'⟩ h
 have e1:d.lv (BG r hn ⟨i,v⟩)=i.val:=hS.Ip hn ⟨i,v⟩
 have e2:d.lv (BG r hn ⟨i',v'⟩)=i'.val:=hS.Ip hn ⟨i',v'⟩
 rw[h]at e1
 have h1:i=i':=YQ (e1.symm.trans e2)
 subst h1
 have h3:aD r i.val+v.val=aD r i.val+v'.val:= congrArg SN h
 have h2:v=v':=YQ (by omega)
 subst h2
 rfl
lemma aE.aa4 (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c):
    Zu (BG r hn):=by
 intro t
 obtain ⟨h1,h2⟩:=(hS.f4 t (d.lv t)).mp rfl
 refine ⟨⟨⟨d.lv t,hS.JH hn t⟩,⟨t.val - aD r (d.lv t),
   show t.val - aD r (d.lv t)< r (d.lv t) by omega⟩⟩,?_⟩
 apply YQ
 show aD r (d.lv t)+(t.val - aD r (d.lv t))=t.val
 omega
noncomputable def aE.aV (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c):
    aR c (m9 r c)≃Fin d.n:=
  T8 (BG r hn) ⟨hS.abx hn,hS.aa4 hn⟩
lemma aE.kA (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (k:aR c (m9 r c)):d.lv (hS.aV hn k)=k.1.val:=
  hS.Ip hn k
lemma aE.p9 (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (k:aR c (m9 r c)):(hS.aV hn k).val=aD r k.1.val+k.2.val:=rfl
lemma aE.KR (hS:aE p u d X r) (t:Fin d.n):X t∈lcs G (d.lv t):=
  oX d hS.valid.toq8 X hS.fF.HW t
lemma aE.adD (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (k:aR c (m9 r c)):X (hS.aV hn k)∈lcs G k.1:=by
 have h:=hS.KR (hS.aV hn k)
 rwa[hS.kA hn k]at h
lemma aE.yT (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (e:aR c (m9 r c)→ℕ):
    jK (fun k=>X (hS.aV hn k)) e=gQ X (fun t=>e ((hS.aV hn).symm t)):=by
  have h1:gQ X (fun t=>e ((hS.aV hn).symm t))=
      (ZV fun t:Fin d.n=>
        tO (fun t=>X t^e ((hS.aV hn).symm t)) t.val).prod:=by
    unfold gQ
    rw[u6]
    simp only[DO]
  have key:∀ (i:Fin c) (v:Fin (r i.val)),
      tO (fun t=>X t^e ((hS.aV hn).symm t)) (aD r i.val+v.val)=
        X (hS.aV hn ⟨i,v⟩)^e ⟨i,v⟩:=by
    intro i v
    have h:=DO (fun t=>X t^e ((hS.aV hn).symm t)) (hS.aV hn ⟨i,v⟩)
    refine h.trans ?_
    show X (hS.aV hn ⟨i,v⟩)^e ((hS.aV hn).symm (hS.aV hn ⟨i,v⟩))=_
    rw[UZ]
  rw[h1,Lj hn,Bz r _ c]
  unfold jK c9
  simp only[key]
lemma aE.J6 (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (i:Fin c) (j:ℕ):
    ZA (X '' jM d i.val (aD r i.val+j))≤
      Ao (fun k=>X (hS.aV hn k)) i j:=by
  rw[ZE]
  rintro _ ⟨t,ht,rfl⟩
  rcases (d9 d).mp ht with h | ⟨h1,h2⟩
  · exact ZO
      (a9 (show i.val+1≤d.lv t by omega) (hS.KR t))
  · apply ZL
    apply ZD
    obtain ⟨⟨i',v'⟩,rfl⟩:=(hS.aV hn).surjective t
    have hk:d.lv (hS.aV hn ⟨i',v'⟩)=i'.val:=hS.kA hn _
    have hii:i'=i:=YQ (by omega)
    subst hii
    have h3:aD r i'.val+v'.val<aD r i'.val+j:=h2
    exact ⟨v',by omega,rfl⟩
lemma aE.abG (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (i:Fin c) (j:ℕ):
    Ao (fun k=>X (hS.aV hn k)) i j≤
      ZA (X '' jM d i.val (aD r i.val+j)):=by
  refine sup_le ?_ ?_
  · rw[ZE]
    rintro _ ⟨v,hv,rfl⟩
    apply ZD
    refine ⟨hS.aV hn ⟨i,v⟩,?_,rfl⟩
    refine (d9 d).mpr (XU ⟨(hS.kA hn ⟨i,v⟩).symm,?_⟩)
    show aD r i.val+v.val<aD r i.val+j
    omega
  · refine (hS.LL (i.val+1) (by omega)).trans (ZW ?_)
    rintro _ ⟨t,ht,rfl⟩
    have jf:i.val+1≤d.lv t:=ht
    exact ⟨t,(d9 d).mpr (XD (by omega)),rfl⟩
noncomputable def aE.toNF (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c):
    o4 p (fun k=>d.a (hS.aV hn k)) (fun k=>X (hS.aV hn k)) where
  coord x h:=⟨XT (hS.lN x) (hS.aV hn h),
    (Yo (hS.lN x)).1 _⟩
  uniq e:=by
    funext h
    apply YQ
    obtain ⟨hb,hx⟩:=Yo
      (hS.lN (jK (fun k=>X (hS.aV hn k)) fun h=> (e h).val))
    have JR:∀ t,(e ((hS.aV hn).symm t)).val<p^d.a t:=by
     intro t
     have h0:=(e ((hS.aV hn).symm t)).isLt
     simpa only[Ry] using h0
    have h2:=hS.uY _ (fun t=> (e ((hS.aV hn).symm t)).val) hb JR
      (hx.symm.trans (hS.yT hn _))
    show XT (hS.lN (jK (fun k=>X (hS.aV hn k))
      fun h=> (e h).val)) (hS.aV hn h)=(e h).val
    rw[h2]
    show (e ((hS.aV hn).symm (hS.aV hn h))).val=(e h).val
    rw[UZ]
  sub := by
    intro i j x hx
    obtain ⟨e0,Nq,hbd,kV⟩:=
      hS.abR i.val (aD r i.val+j) x (hS.abG hn i j hx)
    refine ⟨fun h=> ⟨e0 (hS.aV hn h),hbd (hS.aV hn h)⟩,?_,?_⟩
    · rintro ⟨i',v'⟩ hh
      show e0 (hS.aV hn ⟨i',v'⟩)=0
      by_contra d6
      have hm:=(d9 d).mp (Nq _ d6)
      have hk:d.lv (hS.aV hn ⟨i',v'⟩)=i'.val:=hS.kA hn _
      have hv:(hS.aV hn ⟨i',v'⟩).val=aD r i'.val+v'.val:=rfl
      rcases hh with h1 | ⟨h1,h2⟩
      · have n5:i'.val< i.val:=h1
        omega
      · have n5:i'=i:=h1
        subst n5
        have jN:j≤v'.val:=h2
        omega
    · rw[hS.yT hn,kV]
      refine congrArg (gQ X) (funext fun t=>?_)
      show e0 (hS.aV hn ((hS.aV hn).symm t))=e0 t
      rw[Ry]
noncomputable def aE.toaY [Finite G] (hp:p.Prime) (hS:aE p u d X r)
    {c:ℕ} (hn:d.n=aD r c):
    aY p (fun k=>d.a (hS.aV hn k)) (fun k=>X (hS.aV hn k)) where
  mem:=hS.adD hn
  gen :=by
    intro i
    refine z8 i.val (fun v=>X (hS.aV hn ⟨i,v⟩))
      (fun v=>hS.adD hn ⟨i,v⟩) ?_
    refine (hS.y6 i.val).trans (sup_le_sup_right (ZW ?_) _)
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨⟨i',v'⟩,rfl⟩:=(hS.aV hn).surjective t
    have hk:d.lv (hS.aV hn ⟨i',v'⟩)=i'.val:=hS.kA hn _
    have jf:d.lv (hS.aV hn ⟨i',v'⟩)=i.val:=ht
    have hii:i'=i:=YQ (by omega)
    subst hii
    exact ⟨v',rfl⟩
  minimum:= fun i N y hy=>MJ hp i.val (r i.val) (hS.lw i.val) N y hy
  pos:= fun k=>hS.a_pos _
  rel:=by
    intro i j
    show X (hS.aV hn ⟨i,j⟩)^p^d.a (hS.aV hn ⟨i,j⟩)∈_
    rw[hS.fF.pow (hS.aV hn ⟨i,j⟩)]
    refine hS.J6 hn i j.val (wM X _ _ fun t ht=>?_)
    have hpr :=hS.valid.Jb _ t ht
    have hk:d.lv (hS.aV hn ⟨i,j⟩)=i.val:=hS.kA hn _
    have hv:(hS.aV hn ⟨i,j⟩).val=aD r i.val+j.val:=rfl
    unfold aO.prec at hpr
    refine (d9 d).mpr ?_
    omega
  nf:=hS.toNF hn
end Reindex
section NatLemmas
lemma aaq (r :ℕ→ℕ):∀ c,(∀ w<c,1≤ r w)→ c≤aD r c
  | 0,_=>Z5 _
  | c+1,h=>by
    have h1:=aaq r c (fun w hw=>h w (by omega))
    have h2:=h c (by omega)
    rw[dO]
    omega
lemma lL {r r':ℕ→ℕ} {c:ℕ} (h:∀ w<c,r w=r' w):
    ∀ w≤ c,aD r w=aD r' w
  | 0,_=>rfl
  | w+1,hw=>by
    rw[dO,dO,lL h w (by omega),h w (by omega)]
lemma n7 (r :ℕ→ℕ):∀ c,∑ i:Fin c,r i.val=aD r c
  | 0=>by
    rw[OZ]
    rfl
  | c+1=>by
    rw[Ph]
    simp only[Om,Fin.val_last]
    rw[n7 r c,dO]
lemma yD (r :ℕ→ℕ) (k:ℕ):∀ c,k≤ c→
    ∑ i:Fin c,(if k≤ i.val then r i.val else 0)=aD r c - aD r k
  | 0,hk=>by
    rw[OZ]
    have C7:k=0:=by omega
    subst C7
    rfl
  | c + 1,hk=>by
    rcases Xc k (c+1) with f9 | Gq
    · rw[Ph]
      simp only[Om,Fin.val_last]
      rw[yD r k c (by omega),if_pos (show k≤ c by omega),dO]
      have:=iw r (show k≤ c by omega)
      omega
    · have k4:k= c+1:=by omega
      subst k4
      have hz:∀ i:Fin (c+1),(if c+1≤ i.val then r i.val else 0)=0:=
        fun i=>if_neg (by have:=i.isLt; omega)
      rw[Finset.sum_eq_zero (fun i _=>hz i),Nat.sub_self]
lemma jZ (f:ℕ→ℕ) (R:ℕ) (hf:∀ i j,i≤j→j<R→ f i≤f j)
    (k j:ℕ) (hj:j<R):
    f j<k↔j< ((ZT R).filter (fun i=>f i<k)).card:=by
  constructor
  · intro h
    have gX:ZT (j+1)⊆(ZT R).filter (fun i=>f i<k):=by
      intro i hi
      rw[Zz]at hi
      rw[ZJ,Zz]
      exact ⟨by omega,Vr (hf i j (by omega) hj) h⟩
    have h1:=Vf gX
    rw[Xp]at h1
    omega
  · intro h
    by_contra hk
    have k4:k≤f j:=not_lt.mp hk
    have gX:(ZT R).filter (fun i=>f i<k)⊆ZT j:=by
      intro i hi
      rw[ZJ,Zz]at hi
      rw[Zz]
      by_contra hij
      have h2:=hf j i (by omega) hi.1
      omega
    have h1:=Vf gX
    rw[Xp]at h1
    omega
lemma qI (f:ℕ→ℕ) (R k:ℕ):
    ((ZT R).filter (fun i=>f i<k)).card=
      ∑ b∈ZT k,((ZT R).filter (fun i=>f i=b)).card:=by
  have oR:∀ i∈(ZT R).filter (fun i=>f i<k),f i∈ZT k:=by
    intro i hi
    rw[ZJ]at hi
    exact Zz.mpr hi.2
  rw[W9 oR]
  refine Z6 rfl fun b hb=>?_
  rw[Finset.filter_filter]
  congr 1
  apply PX
  intro i _
  rw[Zz]at hb
  constructor
  · rintro ⟨-,h⟩
    exact h
  · intro h
    exact ⟨by omega,h⟩
lemma w6 (f g:ℕ→ℕ) (R:ℕ) (hf:∀ i j,i≤j→j<R→ f i≤f j)
    (hg:∀ i j,i≤j→j<R→ g i≤g j)
    (oC:∀ k,((ZT R).filter (fun i=>f i=k)).card=
      ((ZT R).filter (fun i=>g i=k)).card)
    (j:ℕ) (hj:j<R):f j=g j:=by
  have hA:∀ k,((ZT R).filter (fun i=>f i<k)).card=
      ((ZT R).filter (fun i=>g i<k)).card:=by
    intro k
    rw[qI,qI]
    exact Z6 rfl fun b _=>oC b
  have h1:=(jZ f R hf (f j+1) j hj).mp (Xh _)
  rw[hA]at h1
  have n5:=(jZ g R hg (f j+1) j hj).mpr h1
  have h2:=(jZ g R hg (g j+1) j hj).mp (Xh _)
  rw[← hA]at h2
  have jN:=(jZ f R hf (g j+1) j hj).mpr h2
  omega
end NatLemmas
section DataBridge
instance N4 (d:aO) (t k:Fin d.n):Decidable (d.s8 t k):=by
 unfold aO.s8
 infer_instance
def aO.normalize (d:aO):aO where
  n:=d.n
  s:=d.s
  lv:=d.lv
  df:= fun t=>if 1≤d.lv t then d.df t else (t,t)
  a:=d.a
  b:=d.b
  c:= fun t k v=>if d.s8 t k then d.c t k v else 0
lemma aO.GK {d:aO} (hd:d.Valid) (t k v:Fin d.n)
    (h:(if d.s8 t k then d.c t k v else 0)≠0):d.lv t<d.lv v:=by
  split_ifs at h with hr
  · exact hd.A3 t k v h
  · exact absurd rfl h
lemma aO.Jv {d:aO} (hd:d.Valid):d.normalize.Valid where
  mono:=hd.mono
  zE:=hd.zE
  core:=hd.core
  yF := fun t ht=>by
    have e:d.normalize.df t=d.df t:=if_pos ht
    rw[e]
    exact hd.yF t ht
  k_ := fun t ht=>by
    have e:d.normalize.df t=d.df t:=if_pos ht
    rw[e]
    exact hd.k_ t ht
  pU := fun t ht=>by
    have jf:d.lv t=1:=ht
    have e:d.normalize.df t=d.df t:=if_pos (show 1≤d.lv t by omega)
    rw[e]
    exact hd.pU t ht
  Jb:=hd.Jb
  A3:= fun t k v h=>aO.GK hd t k v h
lemma aO.vh {G:Type u} [Group G] {p:ℕ} {d:aO}
    {X:Fin d.n→G} (h:i6 p d X):i6 p d.normalize X where
  card:=h.card
  gen:=h.gen
  HW := fun t ht=>by
    have e:d.normalize.df t=d.df t:=if_pos ht
    rw[e]
    exact h.HW t ht
  pow:=h.pow
  EY := fun t k ht hk N8=>by
    have hrec:d.s8 t k:=XD ⟨ht,hk,N8⟩
    have e2:d.normalize.c t k=d.c t k:= funext fun v=>if_pos hrec
    rw[e2]
    exact h.EY t k ht hk N8
  J9 := fun t k ht hk=>by
    have jf:d.lv t=1:=ht
    have e:d.normalize.df t=d.df t:=if_pos (show 1≤d.lv t by omega)
    rw[e]at hk
    have hrec:d.s8 t k:=XU (XD ⟨ht,hk⟩)
    have e2:d.normalize.c t k=d.c t k:= funext fun v=>if_pos hrec
    rw[e2]
    exact h.J9 t k ht hk
  Jy := fun t k ht hk=>by
    have hrec:d.s8 t k:=XU (XU ⟨ht,hk⟩)
    have e2:d.normalize.c t k=d.c t k:= funext fun v=>if_pos hrec
    rw[e2]
    exact h.Jy t k ht hk
lemma aO.normalize_eq {d1 d2:aO} (hn:d1.n=d2.n) (hs:d1.s=d2.s)
    (kq:∀ i (h1:i<d1.n) (h2:i<d2.n),d1.lv ⟨i,h1⟩=d2.lv ⟨i,h2⟩)
    (l_ :∀ i (h1:i<d1.n) (h2:i<d2.n),1≤d1.lv ⟨i,h1⟩→
      (d1.df ⟨i,h1⟩).1.val=(d2.df ⟨i,h2⟩).1.val∧
        (d1.df ⟨i,h1⟩).2.val=(d2.df ⟨i,h2⟩).2.val)
    (ha:∀ i (h1:i<d1.n) (h2:i<d2.n),d1.a ⟨i,h1⟩=d2.a ⟨i,h2⟩)
    (hb:∀ i j (h1:i<d1.n) (n5:j<d1.n) (h2:i<d2.n) (jN:j<d2.n),
      d1.b ⟨i,h1⟩ ⟨j,n5⟩=d2.b ⟨i,h2⟩ ⟨j,jN⟩)
    (hc :∀ i j k (h1:i<d1.n) (n5:j<d1.n) (acj:k<d1.n) (h2:i<d2.n)
      (jN:j<d2.n) (acB:k<d2.n),
      (if d1.s8 ⟨i,h1⟩ ⟨j,n5⟩ then d1.c ⟨i,h1⟩ ⟨j,n5⟩ ⟨k,acj⟩ else 0)=
        (if d2.s8 ⟨i,h2⟩ ⟨j,jN⟩ then d2.c ⟨i,h2⟩ ⟨j,jN⟩ ⟨k,acB⟩ else 0)):
    d1.normalize=d2.normalize:=by
  obtain ⟨n1,s1,lv1,df1,a1,b1,c1⟩:=d1
  obtain ⟨n2,s2,lv2,df2,a2,b2,c2⟩:=d2
  have hn':n1=n2:=hn
  subst hn'
  have hs':s1=s2:=hs
  subst hs'
  have elv:lv1=lv2:= funext fun t=>kq t.val t.isLt t.isLt
  subst elv
  have ea:a1=a2:= funext fun t=>ha t.val t.isLt t.isLt
  subst ea
  have eb:b1=b2:= funext fun t=>funext fun k=>hb t.val k.val t.isLt k.isLt t.isLt k.isLt
  subst eb
  have edf:(fun t=>if 1≤lv1 t then df1 t else (t,t))=
      (fun t=>if 1≤lv1 t then df2 t else (t,t)):=by
    funext t
    by_cases h:1≤lv1 t
    · rw[if_pos h,if_pos h]
      have h':=l_ t.val t.isLt t.isLt h
      exact Vw (YQ h'.1) (YQ h'.2)
    · rw[if_neg h,if_neg h]
  have ec:(fun t k v=>if aO.s8 ⟨n1,s1,lv1,df1,a1,b1,c1⟩ t k then c1 t k v
      else 0)=(fun t k v=>if aO.s8 ⟨n1,s1,lv1,df2,a1,b1,c2⟩ t k then c2 t k v
      else 0):=by
    funext t k v
    exact hc t.val k.val v.val t.isLt k.isLt v.isLt t.isLt k.isLt v.isLt
  show aO.mk n1 s1 lv1 (fun t=>if 1≤lv1 t then df1 t else (t,t)) a1 b1
      (fun t k v=>if aO.s8 ⟨n1,s1,lv1,df1,a1,b1,c1⟩ t k then c1 t k v else 0)=
    aO.mk n1 s1 lv1 (fun t=>if 1≤lv1 t then df2 t else (t,t)) a1 b1
      (fun t k v=>if aO.s8 ⟨n1,s1,lv1,df2,a1,b1,c2⟩ t k then c2 t k v else 0)
  rw[edf,ec]
lemma QP {G H:Type u} [Group G] [Group H] [Finite G] [Finite H] {p:ℕ}
    (hp:p.Prime) (D1 D2:aO) (e:D1=D2) (hv:D1.Valid) (Y1:Fin D1.n→G)
    (Y2:Fin D2.n→H) (k1:i6 p D1 Y1) (k2:i6 p D2 Y2):
    Nonempty (G≃*H):=by
 subst e
 exact Nl hp D1 hv Y1 Y2 k1 k2
def cQ (d:aO) (r :ℕ→ℕ) (j:ℕ):ℕ:=
  if h:aD r 1+j<d.n then (d.df ⟨aD r 1+j,h⟩).2.val else 0
def vE (d:aO) (r :ℕ→ℕ) (j:ℕ):ℕ:=
  if h:aD r 1+j<d.n then (d.df ⟨aD r 1+j,h⟩).1.val else 0
def tD (d:aO) (r :ℕ→ℕ) (j:ℕ):ℕ×ℕ:=
  if h:aD r 2+j<d.n then ((d.df ⟨aD r 2+j,h⟩).1.val,(d.df ⟨aD r 2+j,h⟩).2.val)
  else (0,0)
def l6 (d:aO) (j:ℕ):ℕ:=if h:j<d.n then d.a ⟨j,h⟩ else 0
def t5 (d:aO) (i j:ℕ):ℕ:=
  if h:i<d.n∧j<d.n then d.b ⟨i,h.1⟩ ⟨j,h.2⟩ else 0
def jv (d:aO) (i j k:ℕ):ℕ:=
  if h:i<d.n∧j<d.n∧k<d.n then
    (if d.s8 ⟨i,h.1⟩ ⟨j,h.2.1⟩ then d.c ⟨i,h.1⟩ ⟨j,h.2.1⟩ ⟨k,h.2.2⟩ else 0)
  else 0
def oO (d:aO) (r :ℕ→ℕ) (k:ℕ):ℕ:=
  ((ZT (r 1)).filter (fun j=>cQ d r j=k+1)).card
lemma k9 (d:aO) (r :ℕ→ℕ) (t:Fin d.n) (j:ℕ) (hj:aD r 1+j=t.val):
    cQ d r j=(d.df t).2.val:=by
 have h:aD r 1+j<d.n:=by have:=t.isLt; omega
 unfold cQ
 rw[dif_pos h]
 have e:(⟨aD r 1+j,h⟩:Fin d.n)=t:=YQ hj
 rw[e]
lemma tB (d:aO) (r :ℕ→ℕ) (t:Fin d.n) (j:ℕ) (hj:aD r 1+j=t.val):
    vE d r j=(d.df t).1.val:=by
 have h:aD r 1+j<d.n:=by have:=t.isLt; omega
 unfold vE
 rw[dif_pos h]
 have e:(⟨aD r 1+j,h⟩:Fin d.n)=t:=YQ hj
 rw[e]
lemma aai (d:aO) (r :ℕ→ℕ) (t:Fin d.n) (j:ℕ) (hj:aD r 2+j=t.val):
    tD d r j=((d.df t).1.val,(d.df t).2.val):=by
 have h:aD r 2+j<d.n:=by have:=t.isLt; omega
 unfold tD
 rw[dif_pos h]
 have e:(⟨aD r 2+j,h⟩:Fin d.n)=t:=YQ hj
 rw[e]
lemma zW {d:aO} {m:ℕ} (hsum:∑ t,d.a t=m) (t:Fin d.n):d.a t≤ m:=by
 rw[← hsum]
 exact Finset.single_le_sum (f:=d.a) (fun t _=>Z5 _) (Ze t)
lemma adw {d:aO} {m:ℕ} (hsum:∑ t,d.a t=m) (j:ℕ):l6 d j≤ m:=by
 unfold l6
 split_ifs with h
 · exact zW hsum _
 · exact Z5 _
lemma adJ {d:aO} {p m:ℕ} (hp:0<p) (hb:d.Bounded p) (hsum:∑ t,d.a t=m)
    (i j:ℕ):t5 d i j<p^m:=by
 unfold t5
 split_ifs with h
 · exact lt_of_lt_of_le (hb.1 _ _) (Zk hp (zW hsum _))
 · exact Y7 hp m
lemma adc {d:aO} {p m:ℕ} (hp:0<p) (hb:d.Bounded p) (hsum:∑ t,d.a t=m)
    (i j k:ℕ):jv d i j k<p^m:=by
 unfold jv
 split_ifs
 · exact lt_of_lt_of_le (hb.2 _ _ _) (Zk hp (zW hsum _))
 · exact Y7 hp m
 · exact Y7 hp m
lemma aan (d:aO) (r :ℕ→ℕ) {m:ℕ} (bY:d.n≤ m) (hm:0< m) (j:ℕ):
    (tD d r j).1< m∧(tD d r j).2< m:=by
 unfold tD
 split_ifs with h
 · exact ⟨lt_of_lt_of_le (d.df ⟨aD r 2+j,h⟩).1.isLt bY,
     lt_of_lt_of_le (d.df ⟨aD r 2+j,h⟩).2.isLt bY⟩
 · exact ⟨hm,hm⟩
abbrev bU (p m:ℕ):Type:=
  Σ D:bC m,(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))×
    (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))
def rdC {p m:ℕ} (D:bU p m):ℕ:=D.1.1.val
def rdS {p m:ℕ} (D:bU p m):ℕ:=D.1.2.1.val
def rdR {p m:ℕ} (D:bU p m) (i:ℕ):ℕ:=
  if h:i<D.1.1.val then (D.1.2.2.1.1 ⟨i,h⟩).val else 0
def aa_ {p m:ℕ} (D:bU p m) (k:ℕ):ℕ:=
  if h:k<D.1.2.1.val - 1 then (D.1.2.2.2.1.1 ⟨k,h⟩).val else 0
def rdF {p m:ℕ} (D:bU p m) (j:ℕ):ℕ:=
  if h:j<D.1.2.2.1.r2 then (D.1.2.2.2.2.1.1 ⟨j,h⟩).val else 0
def rdP {p m:ℕ} (D:bU p m) (j:ℕ):ℕ×ℕ:=
  if h:j<D.1.2.2.1.r3 then
    ((D.1.2.2.2.2.1.2 ⟨j,h⟩).1.val,(D.1.2.2.2.2.1.2 ⟨j,h⟩).2.val)
  else (0,0)
def rdA {p m:ℕ} (D:bU p m) (j:ℕ):ℕ:=
  if h:j<D.1.2.2.1.tot then (D.1.2.2.2.2.2.1 ⟨j,h⟩).val else 0
def rdB {p m:ℕ} (D:bU p m) (i j:ℕ):ℕ:=
  if h:i<D.1.2.2.1.tot∧j<D.1.2.2.1.tot then (D.2.1 ⟨i,h.1⟩ ⟨j,h.2⟩).val else 0
def aaw {p m:ℕ} (D:bU p m) (i j k:ℕ):ℕ:=
  if h:i<D.1.2.2.1.tot∧j<D.1.2.2.1.tot∧k<D.1.2.2.1.tot then
    (D.2.2 ⟨i,h.1⟩ ⟨j,h.2.1⟩ ⟨k,h.2.2⟩).val
  else 0
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G}
  {r :ℕ→ℕ}
lemma aE.aaV (hS:aE p u d X r):∃ c,aD r c=d.n:=by
 obtain ⟨c,hc⟩:=hS.adB
 exact ⟨c,hc.symm⟩
noncomputable def aE.nL (hS:aE p u d X r):ℕ:=Nat.find hS.aaV
lemma aE.iE (hS:aE p u d X r):aD r hS.nL=d.n:=Nat.find_spec hS.aaV
lemma aE.adA (hS:aE p u d X r) {w:ℕ} (hw:w<hS.nL):aD r w≠d.n:=
  Nat.find_min hS.aaV hw
lemma aE.Nz [Finite G] (hp:p.Prime) (hS:aE p u d X r):
    ∀ w<hS.nL,0< r w:=by
 intro w hw
 by_contra h0
 have kG:r w=0:=by omega
 have f9:aD r w<d.n:=by
  have h1:=iw r hw.le
  have h2:=hS.adA hw
  rw[hS.iE]at h1
  omega
 have h4:(⟨aD r w,f9⟩:Fin d.n).val=aD r w:=rfl
 have hw0:w<d.lv ⟨aD r w,f9⟩:=by
  obtain ⟨h1,h2⟩:=(hS.f4 ⟨aD r w,f9⟩ (d.lv ⟨aD r w,f9⟩)).mp rfl
  by_contra cT
  have aeX:d.lv ⟨aD r w,f9⟩≤w:=not_lt.mp cT
  rcases lt_or_eq_of_le aeX with hl | he
  · have h3:=iw r (show d.lv ⟨aD r w,f9⟩+1≤w by omega)
    rw[dO]at h3
    omega
  · rw[he,kG]at h2
    omega
 have gX:lcs G w≤lcs G (w+1):=by
  refine (hS.y6 w).trans (sup_le ?_ YI)
  rw[ZE]
  rintro _ ⟨t,ht,rfl⟩
  exfalso
  have:=(hS.f4 t w).mp ht
  omega
 have aeq:∀ k,lcs G (w+k)=lcs G w:=by
  intro k
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw[show w+(k+1)=(w+k)+1 from rfl,lcs_succ,ih, ← lcs_succ]
    exact le_antisymm (a9 (Xd w)) gX
 have:Fact p.Prime:=⟨hp⟩
 have qV:IsPGroup p G:=Z8 hS.fF.card
 have:XR G:=qV.isNilpotent
 obtain ⟨N,hN⟩:∃ N,lcs G N=⊥:=
   Yk.mp inferInstance
 have s9:lcs G w=⊥:=by
  rw[← aeq N]
  exact le_bot_iff.mp ((a9 (Nat.le_add_left N w)).trans (VG hN))
 have hX:X ⟨aD r w,f9⟩=1:=by
  have h:=a9 hw0.le (hS.KR ⟨aD r w,f9⟩)
  rw[s9]at h
  exact WV.mp h
 apply hS.Gt ⟨aD r w,f9⟩
 rw[hX]
 exact one_mem _
lemma aE.adX (hS:aE p u d X r) (w:ℕ) (hw:w<hS.nL):r w≤d.n:=by
 have h1:=iw r (show w+1≤hS.nL from hw)
 rw[dO,hS.iE]at h1
 omega
lemma aE.ac5 [Finite G] (hp:p.Prime) (hS:aE p u d X r):hS.nL≤d.n:=by
 have h:=aaq r hS.nL (fun w hw=>hS.Nz hp w hw)
 rw[hS.iE]at h
 exact h
lemma aE.vk (hS:aE p u d X r) (bR:2≤d.s):1<hS.nL:=by
 obtain ⟨t,ht, -⟩:=hS.I8 1 YI (by omega)
 have:=hS.JH hS.iE.symm t
 omega
lemma aE.Gm (hS:aE p u d X r) (bR:2≤d.s):aD r 2≤d.n:=by
 have h:=iw r (show 2≤hS.nL from hS.vk bR)
 rw[hS.iE]at h
 exact h
lemma aE.qK (hS:aE p u d X r) (bR:2≤d.s) (j:ℕ) (hj:j< r 1):
    ∃ h:aD r 1+j<d.n,d.lv ⟨aD r 1+j,h⟩=1:=by
 have h2:=hS.Gm bR
 have e:aD r 2=aD r 1+r 1:=dO r 1
 exact ⟨by omega,(hS.f4 _ 1).mpr ⟨VZ _ _,Vm hj _⟩⟩
lemma aE.jO (hS:aE p u d X r) (bR:2≤d.s) (j:ℕ) (hj:j< r 1):
    1≤ cQ d r j∧cQ d r j<d.s:=by
 obtain ⟨h,hl⟩:=hS.qK bR j hj
 rw[k9 d r ⟨aD r 1+j,h⟩ j rfl]
 have h1:(d.df ⟨aD r 1+j,h⟩).1.val< (d.df ⟨aD r 1+j,h⟩).2.val:=
   hS.valid.pU _ hl
 exact ⟨by omega,hS.valid.k_ _ (by omega)⟩
lemma aE.EO (hS:aE p u d X r) (bR:2≤d.s) (j:ℕ) (hj:j< r 1):
    vE d r j<d.s - 1:=by
 obtain ⟨h,hl⟩:=hS.qK bR j hj
 rw[tB d r ⟨aD r 1+j,h⟩ j rfl]
 have h1:(d.df ⟨aD r 1+j,h⟩).1.val< (d.df ⟨aD r 1+j,h⟩).2.val:=
   hS.valid.pU _ hl
 have h2:=hS.valid.k_ ⟨aD r 1+j,h⟩ (by omega)
 omega
lemma aE.x8 (hS:aE p u d X r) (bR:2≤d.s) (i j:ℕ) (hij:i≤j)
    (hj:j< r 1):cQ d r i≤ cQ d r j:=by
 obtain ⟨h1,KE⟩:=hS.qK bR i (by omega)
 obtain ⟨h2,hl2⟩:=hS.qK bR j hj
 rw[k9 d r ⟨aD r 1+i,h1⟩ i rfl,k9 d r ⟨aD r 1+j,h2⟩ j rfl]
 exact hS.Kw _ _ KE hl2 (show aD r 1+i≤aD r 1+j by omega)
lemma aE.abV (hS:aE p u d X r) (k:ℕ) (hk:k<d.s - 1):
    0<oO d r k:=by
 obtain ⟨t,ht,Gp⟩:=hS.I8 (k+1) (by omega) (by omega)
 obtain ⟨a1,a2⟩:=(hS.f4 t 1).mp ht
 apply SY.mpr
 refine ⟨t.val - aD r 1,ZJ.mpr ⟨Zz.mpr (by omega),?_⟩⟩
 rw[k9 d r t (t.val - aD r 1) (by omega)]
 exact Gp
lemma ab6 (d:aO) (r :ℕ→ℕ) (k:ℕ):oO d r k≤ r 1:=
  (Rz _ _).trans (Xp _).le
lemma aE.abC (hS:aE p u d X r) (bR:2≤d.s):
    ∑ k∈ZT (d.s - 1),oO d r k=r 1:=by
 have oR:∀ j∈ZT (r 1),cQ d r j - 1∈ZT (d.s - 1):=by
  intro j hj
  rw[Zz]at hj⊢
  have:=hS.jO bR j hj
  omega
 have h:=W9 oR
 rw[Xp]at h
 rw[h]
 refine Z6 rfl fun k _=>?_
 unfold oO
 congr 1
 apply PX
 intro j hj
 have:=hS.jO bR j (Zz.mp hj)
 constructor
 · intro e
   omega
 · intro e
   omega
noncomputable def aE.gz [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bY:d.n≤ m):f5 m hS.nL:=
  ⟨fun i=> ⟨r i.val,by have:=hS.adX i.val i.isLt; omega⟩,
    fun i=>hS.Nz hp i.val i.isLt,by
      show ∑ i:Fin hS.nL,r i.val≤ m
      rw[n7,hS.iE]
      exact bY⟩
lemma aE.nP [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bY:d.n≤ m):(hS.gz hp bY).tot=d.n:=by
 unfold f5.tot
 show ∑ i:Fin hS.nL,r i.val=d.n
 rw[n7,hS.iE]
lemma aE.oQ [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bY:d.n≤ m) (bR:2≤d.s):(hS.gz hp bY).r2=r 1:=by
 unfold f5.r2
 show ∑ i∈Zb.filter (fun i:Fin hS.nL=>i.val=1),r i.val=r 1
 have cO:(⟨1,hS.vk bR⟩:Fin hS.nL)∈
     Zb.filter (fun i:Fin hS.nL=>i.val=1):=
   ZJ.mpr ⟨Ze _,rfl⟩
 exact Finset.sum_eq_single_of_mem _ cO
   (fun b hb d6=>absurd (YQ (ZJ.mp hb).2) d6)
lemma aE.aaC [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bY:d.n≤ m) (bR:2≤d.s):(hS.gz hp bY).r3=d.n - aD r 2:=by
 unfold f5.r3
 show ∑ i∈Zb.filter (fun i:Fin hS.nL=>2≤ i.val),r i.val=d.n - aD r 2
 rw[Xo,yD r 2 hS.nL (hS.vk bR),hS.iE]
noncomputable def aE.ade [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bY:d.n≤ m) (bR:2≤d.s):oN (d.s - 1) (hS.gz hp bY).r2:=
  ⟨fun k=> ⟨oO d r k.val,by
      rw[hS.oQ hp bY bR]
      exact VL (ab6 d r k.val)⟩,
    fun k=>hS.abV k.val k.isLt,by
      show ∑ k:Fin (d.s - 1),oO d r k.val=_
      rw[hS.oQ hp bY bR,XL (fun k=>oO d r k) (d.s - 1)]
      exact hS.abC bR⟩
noncomputable def aE.ae2 [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bY:d.n≤ m) (bR:2≤d.s):Fin (hS.gz hp bY).r2→Fin (d.s - 1):=
  fun j=> ⟨vE d r j.val,hS.EO bR j.val
    (lt_of_lt_of_eq j.isLt (hS.oQ hp bY bR))⟩
noncomputable def aE.afo [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bY:d.n≤ m) (bR:2≤d.s):Fin (hS.gz hp bY).r3→Fin m×Fin m:=
  fun j=> (⟨(tD d r j.val).1,(aan d r bY (by have:=hS.valid.zE; omega) j.val).1⟩,
    ⟨(tD d r j.val).2,(aan d r bY (by have:=hS.valid.zE; omega) j.val).2⟩)
noncomputable def aE.aeK [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bY:d.n≤ m) (hsum:∑ t,d.a t=m):oN (hS.gz hp bY).tot m:=
  ⟨fun j => ⟨l6 d j.val,VL (adw hsum j.val)⟩,fun j=>by
      have hj:j.val<d.n:=lt_of_lt_of_eq j.isLt (hS.nP hp bY)
      show 0<l6 d j.val
      unfold l6
      rw[dif_pos hj]
      exact hS.a_pos _,by
      show ∑ j:Fin (hS.gz hp bY).tot,l6 d j.val=m
      rw [XL (fun j=>l6 d j),hS.nP hp bY,
        ← XL (fun j=>l6 d j)]
      have e:∀ t:Fin d.n,l6 d t.val=d.a t:= fun t=>by
        unfold l6
        exact dif_pos t.isLt
      simp only[e]
      exact hsum⟩
noncomputable def aE.lD [Finite G] (hp:p.Prime) (hS:aE p u d X r) (m:ℕ) (bY:d.n≤ m)
    (bR:2≤d.s) (hsum:∑ t,d.a t=m):bU p m:=
  ⟨⟨⟨hS.nL,by have:=hS.ac5 hp; omega⟩,⟨d.s,by have:=hS.valid.zE; omega⟩,
      hS.gz hp bY,hS.ade hp bY bR,(hS.ae2 hp bY bR,hS.afo hp bY bR),
      hS.aeK hp bY hsum⟩,
    (fun i j=> ⟨t5 d i.val j.val,adJ hp.pos hS.bounded hsum _ _⟩,
      fun i j k=> ⟨jv d i.val j.val k.val,adc hp.pos hS.bounded hsum _ _ _⟩)⟩
section Readback
variable [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ} (bY:d.n≤ m)
  (bR:2≤d.s) (hsum:∑ t,d.a t=m)
lemma aE.Lr :rdC (hS.lD hp m bY bR hsum)=hS.nL:=rfl
lemma aE.K_:rdS (hS.lD hp m bY bR hsum)=d.s:=rfl
lemma aE.EZ (i:ℕ):
    rdR (hS.lD hp m bY bR hsum) i=dite (i<hS.nL) (fun _=>r i) (fun _=> 0):=rfl
lemma aE.DJ (k:ℕ):
    aa_ (hS.lD hp m bY bR hsum) k=
      dite (k<d.s - 1) (fun _=>oO d r k) (fun _=> 0):=rfl
lemma aE.La (j:ℕ):
    rdF (hS.lD hp m bY bR hsum) j=
      dite (j< (hS.gz hp bY).r2) (fun _=>vE d r j) (fun _=> 0):=rfl
lemma aE.aap (j:ℕ):rdP (hS.lD hp m bY bR hsum) j=tD d r j:=by
 have e:rdP (hS.lD hp m bY bR hsum) j=dite (j< (hS.gz hp bY).r3)
     (fun _=> ((tD d r j).1,(tD d r j).2)) (fun _=> (0,0)):=rfl
 rw[e,hS.aaC hp bY bR]
 have h2:=hS.Gm bR
 split_ifs with h
 · rfl
 · have h':¬ (aD r 2+j<d.n):=by omega
   unfold tD
   rw[dif_neg h']
lemma aE.E0 (j:ℕ):rdA (hS.lD hp m bY bR hsum) j=l6 d j:=by
 have e:rdA (hS.lD hp m bY bR hsum) j=
     dite (j< (hS.gz hp bY).tot) (fun _=>l6 d j) (fun _=> 0):=rfl
 rw[e,hS.nP hp bY]
 split_ifs with h
 · rfl
 · unfold l6
   rw[dif_neg h]
lemma aE.ED (i j:ℕ):rdB (hS.lD hp m bY bR hsum) i j=t5 d i j:=by
 have e :rdB (hS.lD hp m bY bR hsum) i j=
     dite (i< (hS.gz hp bY).tot∧j< (hS.gz hp bY).tot)
       (fun _=>t5 d i j) (fun _=> 0):=rfl
 rw[e,hS.nP hp bY]
 split_ifs with h
 · rfl
 · unfold t5
   rw[dif_neg h]
lemma aE.GG (i j k:ℕ):
    aaw (hS.lD hp m bY bR hsum) i j k=jv d i j k:=by
 have e :aaw (hS.lD hp m bY bR hsum) i j k=
     dite (i< (hS.gz hp bY).tot∧j< (hS.gz hp bY).tot∧
       k< (hS.gz hp bY).tot) (fun _=>jv d i j k) (fun _=> 0):=rfl
 rw[e,hS.nP hp bY]
 split_ifs with h
 · rfl
 · unfold jv
   rw[dif_neg h]
end Readback
lemma aE.Dd {G₁ G₂:Type u} [Group G₁] [Group G₂] [Finite G₁]
    [Finite G₂] {p m:ℕ} (hp:p.Prime) {u₁:ℕ→G₁} {d₁:aO} {X₁:Fin d₁.n→G₁}
    {r₁:ℕ→ℕ} {u₂:ℕ→G₂} {d₂:aO} {X₂:Fin d₂.n→G₂} {r₂:ℕ→ℕ}
    (jR:aE p u₁ d₁ X₁ r₁) (l5:aE p u₂ d₂ X₂ r₂)
    (oB:d₁.n≤ m) (o7:2≤d₁.s) (m6:∑ t,d₁.a t=m)
    (oM:d₂.n≤ m) (p8:2≤d₂.s) (mL:∑ t,d₂.a t=m)
    (heq:jR.lD hp m oB o7 m6=l5.lD hp m oM p8 mL):
    d₁.normalize=d₂.normalize:=by
 have hc:jR.nL=l5.nL:=by
  have h:= congrArg rdC heq
  rwa[jR.Lr hp oB o7 m6,l5.Lr hp oM p8 mL]at h
 have hs:d₁.s=d₂.s:=by
  have h:= congrArg rdS heq
  rwa[jR.K_ hp oB o7 m6,l5.K_ hp oM p8 mL]at h
 have hr :∀ i<jR.nL,r₁ i=r₂ i:=by
  intro i hi
  have hi2:i<l5.nL:=by rw[← hc]; exact hi
  have h:= congrFun (congrArg rdR heq) i
  rw [jR.EZ hp oB o7 m6,l5.EZ hp oM p8 mL,dif_pos hi,
    dif_pos hi2]at h
  exact h
 have y4:∀ w≤jR.nL,aD r₁ w=aD r₂ w:=lL hr
 have hn:d₁.n=d₂.n:=by
  rw[← jR.iE, ← l5.iE, ← hc]
  exact y4 _ YI
 have h1c:1<jR.nL:=jR.vk o7
 have gC:r₁ 1=r₂ 1:=hr 1 h1c
 have hf1:aD r₁ 1=aD r₂ 1:=y4 1 h1c.le
 have hf2:aD r₁ 2=aD r₂ 2:=y4 2 h1c
 have kq:∀ i (h1:i<d₁.n) (h2:i<d₂.n),d₁.lv ⟨i,h1⟩=d₂.lv ⟨i,h2⟩:=by
  intro i h1 h2
  have hw:=jR.JH jR.iE.symm ⟨i,h1⟩
  obtain ⟨e1,e2⟩:=(jR.f4 ⟨i,h1⟩ (d₁.lv ⟨i,h1⟩)).mp rfl
  rw[y4 _ hw.le,hr _ hw]at e2
  rw[y4 _ hw.le]at e1
  exact ((l5.f4 ⟨i,h2⟩ (d₁.lv ⟨i,h1⟩)).mpr ⟨e1,e2⟩).symm
 have hA:l6 d₁=l6 d₂:=by
  funext j
  have h:= congrFun (congrArg rdA heq) j
  rwa[jR.E0 hp oB o7 m6,l5.E0 hp oM p8 mL]at h
 have hB:t5 d₁=t5 d₂:=by
  funext i j
  have h:= congrFun (congrFun (congrArg rdB heq) i) j
  rwa[jR.ED hp oB o7 m6,l5.ED hp oM p8 mL]at h
 have hCm:jv d₁=jv d₂:=by
  funext i j k
  have h:= congrFun (congrFun (congrFun (congrArg aaw heq) i) j) k
  rwa[jR.GG hp oB o7 m6,l5.GG hp oM p8 mL]at h
 have hP:tD d₁ r₁=tD d₂ r₂:=by
  funext j
  have h:= congrFun (congrArg rdP heq) j
  rwa[jR.aap hp oB o7 m6,l5.aap hp oM p8 mL]at h
 have hPa:∀ j< r₁ 1,vE d₁ r₁ j=vE d₂ r₂ j:=by
  intro j hj
  have uh:j< (jR.gz hp oB).r2:=by rw[jR.oQ hp oB o7]; exact hj
  have Bk:j< (l5.gz hp oM).r2:=by rw[l5.oQ hp oM p8, ← gC]; exact hj
  have h:= congrFun (congrArg rdF heq) j
  rw [jR.La hp oB o7 m6,l5.La hp oM p8 mL,dif_pos uh,
    dif_pos Bk]at h
  exact h
 have oC :∀ k,((ZT (r₁ 1)).filter (fun j=>cQ d₁ r₁ j=k)).card=
     ((ZT (r₁ 1)).filter (fun j=>cQ d₂ r₂ j=k)).card:=by
   intro k
   by_cases hk:1≤k∧k<d₁.s
   · have CY:k - 1<d₁.s - 1:=by omega
     have hk2:k - 1<d₂.s - 1:=by omega
     have h:= congrFun (congrArg aa_ heq) (k - 1)
     rw [jR.DJ hp oB o7 m6,l5.DJ hp oM p8 mL,dif_pos CY,
       dif_pos hk2]at h
     unfold oO at h
     rw[← gC,show k - 1+1=k by omega]at h
     exact h
   · have e1:(ZT (r₁ 1)).filter (fun j=>cQ d₁ r₁ j=k)= ∅ :=
       WX.mpr fun j hj=>by
         have:=jR.jO o7 j (Zz.mp hj)
         omega
     have e2:(ZT (r₁ 1)).filter (fun j=>cQ d₂ r₂ j=k)= ∅ :=
       WX.mpr fun j hj=>by
         have m_:j< r₂ 1:=by rw[← gC]; exact Zz.mp hj
         have:=l5.jO p8 j m_
         omega
     rw[e1,e2]
 have adH:∀ i j,i≤j→j< r₁ 1→ cQ d₂ r₂ i≤ cQ d₂ r₂ j:=
   fun i j hij hj=>l5.x8 p8 i j hij (by rw[← gC]; exact hj)
 have Gp:∀ j< r₁ 1,cQ d₁ r₁ j= cQ d₂ r₂ j:= fun j hj=>
   w6 _ _ _ (fun i j hij hj=>jR.x8 o7 i j hij hj) adH oC j hj
 have l_:∀ i (h1:i<d₁.n) (h2:i<d₂.n),1≤d₁.lv ⟨i,h1⟩→
     (d₁.df ⟨i,h1⟩).1.val=(d₂.df ⟨i,h2⟩).1.val∧
       (d₁.df ⟨i,h1⟩).2.val=(d₂.df ⟨i,h2⟩).2.val:=by
  intro i h1 h2 hl
  by_cases hw:d₁.lv ⟨i,h1⟩=1
  · obtain ⟨a1,a2⟩:=(jR.f4 ⟨i,h1⟩ 1).mp hw
    have a1':aD r₁ 1≤ i:=a1
    have a2':i<aD r₁ 1+r₁ 1:=a2
    have ej1:aD r₁ 1+(i - aD r₁ 1)=(⟨i,h1⟩:Fin d₁.n).val:=by
     show aD r₁ 1+(i - aD r₁ 1)=i
     omega
    have ej2:aD r₂ 1+(i - aD r₁ 1)=(⟨i,h2⟩:Fin d₂.n).val:=by
     show aD r₂ 1+(i - aD r₁ 1)=i
     omega
    have hj:i - aD r₁ 1< r₁ 1:=by omega
    constructor
    · rw[← tB d₁ r₁ ⟨i,h1⟩ _ ej1, ← tB d₂ r₂ ⟨i,h2⟩ _ ej2]
      exact hPa _ hj
    · rw[← k9 d₁ r₁ ⟨i,h1⟩ _ ej1, ← k9 d₂ r₂ ⟨i,h2⟩ _ ej2]
      exact Gp _ hj
  · have Gq:2≤d₁.lv ⟨i,h1⟩:=by omega
    have a1:=((jR.f4 ⟨i,h1⟩ (d₁.lv ⟨i,h1⟩)).mp rfl).1
    have a1':aD r₁ (d₁.lv ⟨i,h1⟩)≤ i:=a1
    have a3:=iw r₁ Gq
    have ej1:aD r₁ 2+(i - aD r₁ 2)=(⟨i,h1⟩:Fin d₁.n).val:=by
     show aD r₁ 2+(i - aD r₁ 2)=i
     omega
    have ej2:aD r₂ 2+(i - aD r₁ 2)=(⟨i,h2⟩:Fin d₂.n).val:=by
     show aD r₂ 2+(i - aD r₁ 2)=i
     omega
    have e:= congrFun hP (i - aD r₁ 2)
    rw[aai d₁ r₁ ⟨i,h1⟩ _ ej1,aai d₂ r₂ ⟨i,h2⟩ _ ej2]at e
    exact SI.inj e
 refine aO.normalize_eq hn hs kq l_ ?_ ?_ ?_
 · intro i h1 h2
   have e:= congrFun hA i
   unfold l6 at e
   rwa[dif_pos h1,dif_pos h2]at e
 · intro i j h1 n5 h2 jN
   have e:= congrFun (congrFun hB i) j
   unfold t5 at e
   rwa[dif_pos (TY h1 n5),dif_pos (TY h2 jN)]at e
 · intro i j k h1 n5 acj h2 jN acB
   have e:= congrFun (congrFun (congrFun hCm i) j) k
   unfold jv at e
   rwa[dif_pos (TY h1 (TY n5 acj)),
     dif_pos (TY h2 (TY jN acB))]at e
def dW {p:ℕ} (hp:p.Prime) (m:ℕ) (G:Type u) [Group G] [Finite G]
    (D:bU p m):Prop:=
  ∃ (u:ℕ→G) (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ) (hS:aE p u d X r)
    (bY:d.n≤ m) (bR:2≤d.s) (hsum:∑ t,d.a t=m),hS.lD hp m bY bR hsum=D
lemma J5 {G:Type u} [Group G] [Finite G] {p m:ℕ} (hp:p.Prime)
    (hG:ZB G=p^m) (w8:lcs G 1≠⊥):∃ D:bU p m,dW hp m G D:=by
 obtain ⟨u,d,X,r,bR,pO, -, -, -, -,bY, -,hS⟩:=r6 hp hG w8
 have hsum:∑ t,d.a t=m:=by
  have h1:=hS.fF.card
  rw[hG]at h1
  exact (Zj hp.two_le h1).symm
 have Lc:2≤d.s:=by rw[pO]; exact bR
 exact ⟨_,u,d,X,r,hS,bY,Lc,hsum,rfl⟩
lemma Ak {G H:Type u} [Group G] [Finite G] [Group H] [Finite H] {p m:ℕ}
    (hp:p.Prime) {D:bU p m} (hG:dW hp m G D) (hH:dW hp m H D):
    Nonempty (G≃*H):=by
 obtain ⟨u₁,d₁,X₁,r₁,jR,oB,o7,m6,e₁⟩:=hG
 obtain ⟨u₂,d₂,X₂,r₂,l5,oM,p8,mL,e₂⟩:=hH
 exact QP hp d₁.normalize d₂.normalize
   (aE.Dd hp jR l5 oB o7 m6 oM p8 mL (e₁.trans e₂.symm))
   (aO.Jv jR.valid) X₁ X₂ (aO.vh jR.fF)
   (aO.vh l5.fF)
end DataBridge
section FiberCount
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G}
  {r :ℕ→ℕ}
lemma aE.tW (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (k:aR c (m9 r c)):l6 d (aD r k.1.val+k.2.val)=d.a (hS.aV hn k):=by
 unfold l6
 exact dif_pos (hS.aV hn k).isLt
lemma aE.F5 (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (k k':aR c (m9 r c)):
    t5 d (aD r k.1.val+k.2.val) (aD r k'.1.val+k'.2.val)=
      d.b (hS.aV hn k) (hS.aV hn k'):=by
 unfold t5
 exact dif_pos ⟨(hS.aV hn k).isLt,(hS.aV hn k').isLt⟩
lemma aE.o5 [Finite G] (hp:p.Prime) (hS:aE p u d X r)
    {c:ℕ} (hn:d.n=aD r c) (k k':aR c (m9 r c)):
    ((hS.toaY hp hn).dH k k').val=d.b (hS.aV hn k) (hS.aV hn k'):=by
 have hx:=Yo
   (hS.lN (X (hS.aV hn k)^p^d.a (hS.aV hn k)))
 have h2:=hS.uY _ (d.b (hS.aV hn k)) hx.1 (fun t=>hS.bounded.1 _ t)
   (hx.2.symm.trans (hS.fF.pow _))
 show XT (hS.lN (X (hS.aV hn k)^p^d.a (hS.aV hn k)))
   (hS.aV hn k')=_
 rw[h2]
lemma aE.vQ [Finite G] (hp:p.Prime) (hS:aE p u d X r)
    {c:ℕ} (hn:d.n=aD r c) (k k':aR c (m9 r c)):
    t5 d (hS.aV hn k).val (hS.aV hn k').val=
      ((hS.toaY hp hn).dH k k').val:=by
 rw[hS.o5 hp hn]
 exact hS.F5 hn k k'
lemma vF (r :ℕ→ℕ):∀ c i,i<aD r c→∃ w<c,∃ v< r w,i=aD r w+v
  | 0,i,h=>absurd h (by show ¬ i<0; omega)
  | c +1,i,h=>by
    by_cases hi:i<aD r c
    · obtain ⟨w,hw,v,hv,e⟩:=vF r c i hi
      exact ⟨w,by omega,v,hv,e⟩
    · rw[dO]at h
      exact ⟨c,by omega,i - aD r c,by omega,by omega⟩
def qo {n q:ℕ} (B:Fin n→Fin n→Fin q) (i j:ℕ):ℕ:=
  if h:i<n∧j<n then (B ⟨i,h.1⟩ ⟨j,h.2⟩).val else 0
lemma Mo {n q:ℕ} (B:Fin n→Fin n→Fin q) (i j:Fin n):
    qo B i.val j.val=(B i j).val:=by
 unfold qo
 rw[dif_pos ⟨i.isLt,j.isLt⟩]
def aW {m:ℕ} (D:bC m) (i:ℕ):ℕ:=
  if h:i<D.1.val then (D.2.2.1.1 ⟨i,h⟩).val else 0
def r8 {m:ℕ} (D:bC m) (j:ℕ):ℕ:=
  if h:j<D.2.2.1.tot then (D.2.2.2.2.2.1 ⟨j,h⟩).val else 0
abbrev aF {m:ℕ} (D:bC m):Fin D.1.val→ℕ:=m9 (aW D) D.1.val
def cP {m:ℕ} (D:bC m):aR D.1.val (aF D)→ℕ:=
  fun k=>r8 D (aD (aW D) k.1.val+k.2.val)
lemma QJ {m:ℕ} (D:bC m):D.2.2.1.tot=aD (aW D) D.1.val:=by
 unfold f5.tot
 rw[← n7]
 refine Z6 rfl fun i _=>?_
 unfold aW
 rw[dif_pos i.isLt]
lemma LW {m:ℕ} (D:bC m) (k:aR D.1.val (aF D)):
    aD (aW D) k.1.val+k.2.val<D.2.2.1.tot:=
  NC (aW D) (QJ D) k.1 k.2
lemma Ep {m:ℕ} (D:bC m) (k:aR D.1.val (aF D)):1≤ cP D k:=by
 show 1≤ r8 D (aD (aW D) k.1.val+k.2.val)
 unfold r8
 rw[dif_pos (LW D k)]
 exact D.2.2.2.2.2.2.1 _
def y7 {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:bC m):
    Set (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):=
  {B | ∃ G∈T,∃ C,dW hp m G (⟨D,(B,C)⟩:bU p m)}
lemma KY {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0})
    (hT:∀ G∈T,ZB G=p^m∧lcs G 1≠⊥):
    (Y6 (Zi FiniteGrp.{0}) '' T).Finite:=by
 have gX:∀ D:bU p m,Set.Subsingleton {s | ∃ G∈T,
     Y6 (Zi FiniteGrp.{0}) G=s∧
       dW hp m G D}:=by
   intro D
   rintro s₁ ⟨G₁,hG₁,rfl,h₁⟩ s₂ ⟨G₂,hG₂,rfl,h₂⟩
   obtain ⟨e⟩:=Ak hp h₁ h₂
   exact OF ⟨VJ (PY e)⟩
 refine Set.Finite.subset (Set.finite_iUnion fun D:bU p m=> (gX D).finite) ?_
 rintro s ⟨G,hG,rfl⟩
 obtain ⟨D,hD⟩:=J5 hp (hT G hG).1 (hT G hG).2
 exact Set.mem_iUnion.mpr ⟨D,G,hG,rfl,hD⟩
lemma Jm {m:ℕ} (hp:p.Prime) {H:Type u} [Group H] [Finite H] {D:bC m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (hc:dW hp m H (⟨D,(B,C)⟩:bU p m)):
    ∃ (u :ℕ→H) (d:aO) (X:Fin d.n→H) (r :ℕ→ℕ) (hS:aE p u d X r),
      D.1.val=hS.nL∧(∀ i<hS.nL,aW D i=r i)∧(∀ j,r8 D j=l6 d j)∧
        D.2.2.1.tot=d.n∧(∀ i j,qo B i j=t5 d i j):=by
 obtain ⟨u,d,X,r,hS,bY,bR,hsum,e⟩:=hc
 refine ⟨u,d,X,r,hS,(congrArg rdC e).symm,?_,?_,?_,?_⟩
 · intro i hi
   have h:= congrFun (congrArg rdR e) i
   rw[hS.EZ hp bY bR hsum,dif_pos hi]at h
   exact h.symm
 · intro j
   have h:= congrFun (congrArg rdA e) j
   rw[hS.E0 hp bY bR hsum]at h
   exact h.symm
 · have h:(hS.gz hp bY).tot=D.2.2.1.tot:=
     congrArg (fun E:bU p m=>E.1.2.2.1.tot) e
   exact h.symm.trans (hS.nP hp bY)
 · intro i j
   have h:= congrFun (congrFun (congrArg rdB e) i) j
   rw[hS.ED hp bY bR hsum]at h
   exact h.symm
lemma IU {m:ℕ} (hp:p.Prime) {H:Type u} [Group H] [Finite H]
    {D:bC m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (hc:dW hp m H (⟨D,(B,C)⟩:bU p m)) (i j:ℕ) (hj:j<D.2.2.1.tot):
    qo B i j<p^r8 D j:=by
 obtain ⟨u,d,X,r,hS, -, -,hA,afa,hB⟩:=Jm hp hc
 rw[hB,hA]
 rw[afa]at hj
 unfold t5 l6
 rw[dif_pos hj]
 split_ifs with h
 · exact hS.bounded.1 _ _
 · exact Y7 hp.pos _
def aaE {m:ℕ} (oF:0<p) (D:bC m)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):
    kJ p D.1.val (aF D) (cP D):=
  fun k h=>if f9:qo B (aD (aW D) k.1.val+k.2.val)
      (aD (aW D) h.1.val+h.2.val)<p^cP D h then ⟨_,f9⟩
    else ⟨0,Y7 oF _⟩
lemma po {m:ℕ} (hp:p.Prime) {H:Type u} [Group H] [Finite H]
    {D:bC m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (hc:dW hp m H (⟨D,(B,C)⟩:bU p m)) (k h:aR D.1.val (aF D)):
    (aaE hp.pos D B k h).val=
      qo B (aD (aW D) k.1.val+k.2.val) (aD (aW D) h.1.val+h.2.val):=by
 have f9:qo B (aD (aW D) k.1.val+k.2.val) (aD (aW D) h.1.val+h.2.val)<
     p^cP D h:=IU hp hc _ _ (LW D h)
 simp only[aaE,dif_pos f9]
lemma HR {c c':ℕ} {r :Fin c→ℕ} {r':Fin c'→ℕ} {a:aR c r→ℕ}
    {a':aR c' r'→ℕ} {B:kJ p c r a} {B':kJ p c' r' a'} (hc:c= c')
    (hr :∀ i:Fin c,r i=r' (TP hc i))
    (ha:∀ (i:Fin c) (v:Fin (r i)),a ⟨i,v⟩=a' ⟨TP hc i,TP (hr i) v⟩)
    (hB :∀ (i:Fin c) (v:Fin (r i)) (i':Fin c) (v':Fin (r i')),
      (B ⟨i,v⟩ ⟨i',v'⟩).val=
        (B' ⟨TP hc i,TP (hr i) v⟩ ⟨TP hc i',TP (hr i') v'⟩).val)
    (h:B∈lA p c r a):B'∈lA p c' r' a':=by
 subst hc
 have er :r=r':= funext hr
 subst er
 have ea:a=a':= funext fun k=>ha k.1 k.2
 subst ea
 have eB:B=B':= funext fun k=>funext fun k'=>YQ (hB k.1 k.2 k'.1 k'.2)
 subst eB
 exact h
lemma D9 {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:bC m):
    (y7 hp T D).ncard≤(lA p D.1.val (aF D) (cP D)).ncard:=by
 have:Fact p.Prime:=⟨hp⟩
 refine YL (aaE hp.pos D) ?_ ?_ (Zr _)
 · rintro B ⟨G, -,C,hc⟩
   obtain ⟨u,d,X,r,hS,l7,hR,hA, -,hBf⟩:=Jm hp hc
   have hn:d.n=aD r hS.nL:=hS.iE.symm
   have hG:IsPGroup p G:=Z8 hS.fF.card
   have cO:=(hS.toaY hp hn).LO hG
   refine HR l7.symm ?_ ?_ ?_ cO
   · intro i
     exact (hR i.val i.isLt).symm
   · intro i v
     show d.a (hS.aV hn ⟨i,v⟩)=r8 D (aD (aW D) i.val+v.val)
     rw[hA,lL hR i.val i.isLt.le]
     exact (hS.tW hn ⟨i,v⟩).symm
   · intro i v i' v'
     rw[hS.o5 hp hn,po hp hc]
     show _=qo B (aD (aW D) i.val+v.val) (aD (aW D) i'.val+v'.val)
     rw[hBf,lL hR i.val i.isLt.le,lL hR i'.val i'.isLt.le]
     exact (hS.F5 hn ⟨i,v⟩ ⟨i',v'⟩).symm
 · rintro B₁ ⟨G₁, -,C₁,hc₁⟩ B₂ ⟨G₂, -,C₂,hc₂⟩ heq
   have ace:∀ k k':aR D.1.val (aF D),
       qo B₁ (aD (aW D) k.1.val+k.2.val) (aD (aW D) k'.1.val+k'.2.val)=
         qo B₂ (aD (aW D) k.1.val+k.2.val) (aD (aW D) k'.1.val+k'.2.val):=by
    intro k k'
    have h:= congrArg SN (congrFun (congrFun heq k) k')
    rw[po hp hc₁,po hp hc₂]at h
    exact h
   funext i j
   apply YQ
   obtain ⟨w,hw,v,hv,ei⟩:=
     vF (aW D) D.1.val i.val (lt_of_lt_of_eq i.isLt (QJ D))
   obtain ⟨w',Gk,v',My,ej⟩:=
     vF (aW D) D.1.val j.val (lt_of_lt_of_eq j.isLt (QJ D))
   have h2:qo B₁ (aD (aW D) w+v) (aD (aW D) w'+v')=
       qo B₂ (aD (aW D) w+v) (aD (aW D) w'+v'):=
     ace ⟨⟨w,hw⟩,⟨v,hv⟩⟩ ⟨⟨w',Gk⟩,⟨v',My⟩⟩
   rw[← ei, ← ej,Mo,Mo]at h2
   exact h2
end FiberCount
end OMA.SimsLite
namespace OMA.SimsLite.Alt2
open Module Matrix
section Defs
variable {F:Type*} [Field F] {R M:ℕ}
def kO (A:Matrix (Fin R) (Fin R) F):Prop:=
  (∀ i,A i i=0)∧∀ i j,A j i= -A i j
variable (R) in
abbrev t8:Type:={p:Fin R×Fin R//p.1<p.2}
lemma QS (R:ℕ):Zy (t8 R)=R.choose 2:=by
 have h1:Zy (t8 R)=
     ∑ j:Fin R,∑ i:Fin R,if i<j then 1 else 0:=by
   rw[R4,Pk,Fintype.sum_prod_type,OQ]
 have h2:∀ j:Fin R,(∑ i:Fin R,if i<j then 1 else 0)=(j:ℕ):=by
   intro j
   rw[← Pk,Finset.filter_gt_eq_Iio,Fin.card_Iio]
 have h3:∑ j:Fin R,(j:ℕ)=∑ i∈ZT R,i:=
   XL (fun i=>i) R
 rw [h1,Z6 rfl (fun j _=>h2 j),h3,Nat.choose_two_right,
   ← Finset.sum_range_id_mul_two,Nat.mul_div_cancel _ (by norm_num)]
def Ku (x y:Fin R→F):Matrix (Fin R) (Fin R) F→ₗ[F] F where
  toFun A:=x ⬝ᵥ (A*ᵥ y)
  map_add' A B:=by rw[Matrix.add_mulVec,dotProduct_add]
  map_smul' c A:=by rw[Matrix.smul_mulVec,dotProduct_smul,OC]
lemma lO (x y:Fin R→F) (A:Matrix (Fin R) (Fin R) F):
    Ku x y A=x ⬝ᵥ (A*ᵥ y):=rfl
lemma aas (A:Matrix (Fin R) (Fin R) F) (i j:Fin R):
    Ku (Y4 i 1) (Y4 j 1) A=A i j:=by
 simp[Ku,dotProduct,Matrix.mulVec,U9]
lemma mJ {A:Matrix (Fin R) (Fin R) F} (hA:kO A) (x:Fin R→F):
    Ku x x A=0:=by
 rw[lO,Matrix.dot_mulVec_eq_sum_sum]
 have e:∑ j,∑ i,x i*A i j*x j=∑ p:Fin R×Fin R,x p.2*A p.2 p.1*x p.1:=
   (Fintype.sum_prod_type' (fun j i=>x i*A i j*x j)).symm
 rw[e]
 apply Finset.sum_ninvolution (fun p=> (p.2,p.1))
 · rintro ⟨j,i⟩
   show x i*A i j*x j+x j*A j i*x i=0
   rw[hA.2 i j]
   ring
 · rintro ⟨j,i⟩ d6 heq
   have hij:i=j:= congrArg Ve heq
   apply d6
   show x i*A i j*x j=0
   rw[hij,hA.1 j]
   ring
 · intro p
   exact Ze _
 · intro p
   rfl
def abm (β:Fin M→Matrix (Fin R) (Fin R) F) (U:Submodule F (Fin R→F)):
    Set (Fin M→F):=
  {w | ∃ x∈U,∃ y∈U,w= fun k=>Ku x y (β k)}
def gY (β:Fin M→Matrix (Fin R) (Fin R) F) (U:Submodule F (Fin R→F)):Prop:=
  ZS F (abm β U)=⊤
noncomputable def kR (β:Fin M→Matrix (Fin R) (Fin R) F):ℕ:=
  sInf {d | ∃ U:Submodule F (Fin R→F),finrank F U=d∧gY β U}
end Defs
section Duality
variable {F:Type*} [Field F] {R M:ℕ}
lemma xg (β:Fin M→Matrix (Fin R) (Fin R) F) {U:Submodule F (Fin R→F)} {d:ℕ}
    (hU:finrank F U=d) (hg:gY β U):kR β≤d:=
  Wi ⟨U,hU,hg⟩
lemma aac (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:gY β ⊤):kR β≤R:=
  xg β (by rw[TV,VF]) hg
lemma Bm (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:gY β ⊤):
    ∃ U:Submodule F (Fin R→F),finrank F U=kR β∧gY β U:=
  Wt (s:={d | ∃ U:Submodule F (Fin R→F),finrank F U=d∧gY β U})
    ⟨R,⊤,by rw[TV,VF],hg⟩
end Duality
section N2
open Classical in
noncomputable def N2 (r1 r2 s:ℕ):ℕ:=
  (Zb.filter (fun β:Fin r2→Matrix (Fin r1) (Fin r1) (ZMod 2)=>
    (∀ k,kO (β k))∧gY β ⊤∧kR β=s)).card
end N2
section Lemma27
variable {F:Type*} [Field F]
lemma DE (n k:ℕ):
    {U :Submodule F (Fin n→F) | finrank F U=k}⊆
      ZF (fun v:Fin k→(Fin n→F)=>ZS F (ZF v)):=by
  intro U hU
  let B:=WZ F U hU
  refine ⟨fun i=> (B i:Fin n→F),?_⟩
  have h:= congrArg (OH U.subtype) B.span_eq
  rw[R5,SZ, ← Wh]at h
  exact h
end Lemma27
section Grass
variable {F:Type*} [Field F] {n:ℕ}
lemma Db (U:Submodule F (Fin n→F)):
    ∃ S:Finset (Fin n),S.card= finrank F U∧
      (∀ v∈U,(∀ i∈S,v i=0)→v=0)∧
      (∀ w:S→F,∃ v∈U,∀ i:S,v i=w i):=by
 classical
 let P:Finset (Fin n)→Prop:= fun S=> ∀ v∈U,(∀ i∈S,v i=0)→v=0
 have d6:(Zb.filter P).Nonempty:=
   ⟨Zb,ZJ.2 ⟨Ze _,
     fun v _ hv=>funext fun i=>hv i (Ze i)⟩⟩
 obtain ⟨S,hS,oD⟩:=RY (Zb.filter P) Finset.card d6
 have hPS:P S:=(ZJ.1 hS).2
 let L:U→ₗ[F] (S→F):=(LinearMap.funLeft F F (fun i:S=> (i:Fin n))).comp U.subtype
 have eW:Zw L:=by
  rw[← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v hv
  apply Zn
  exact hPS v v.2 (fun i hi=>congrFun hv ⟨i,hi⟩)
 have kC:Zu L:=by
  rw[← LinearMap.range_eq_top]
  by_contra ab9
  obtain ⟨φ,hφ0,hφ⟩:=Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ab9)
  obtain ⟨c,key⟩:∃ c:S→F,∀ w,φ w=∑ i,c i*w i:=
    ⟨fun i=>φ (fun j=>if i=j then 1 else 0),fun w=>by
      rw[LinearMap.pi_apply_eq_sum_univ φ w]
      exact Z6 rfl (fun i _=>by rw[smul_eq_mul,mul_comm])⟩
  have hc:c≠0:=by
   intro h0
   apply hφ0
   exact LinearMap.ext fun w=>by rw[key w,h0]; simp
  obtain ⟨i0,hi0⟩:∃ i0,c i0≠0:=by
   by_contra h
   push_neg at h
   exact hc (funext h)
  have nW:∀ v∈U,∑ i:S,c i*v i=0:=by
   intro v hv
   have:=WK.1 (hφ (LinearMap.mem_range_self L ⟨v,hv⟩))
   rw[key]at this
   exact this
  have hP':P (S.erase (i0:Fin n)):=by
   intro v hv hz
   apply hPS v hv
   have hv0:v i0=0:=by
    have h1:=nW v hv
    rw[U4 i0]at h1
    · exact (mul_eq_zero.1 h1).resolve_left hi0
    · intro b _ hb
      rw[hz b (Wg.2 ⟨fun h=>hb (Zn h),b.2⟩),mul_zero]
    · intro h
      exact absurd (Ze _) h
   intro i hi
   by_cases h:i=(i0:Fin n)
   · rw[h]
     exact hv0
   · exact hz i (Wg.2 ⟨h,hi⟩)
  have h1:= oD (S.erase (i0:Fin n)) (ZJ.2 ⟨Ze _,hP'⟩)
  have h2:=Finset.card_erase_lt_of_mem i0.2
  omega
 refine ⟨S,?_,hPS,fun w=>?_⟩
 · have e:=(LinearEquiv.ofBijective L ⟨eW,kC⟩).finrank_eq
   rw[Module.finrank_fintype_fun_eq_card,Wd]at e
   exact e.symm
 · obtain ⟨v,hv⟩:=kC w
   exact ⟨v,v.2,fun i=>congrFun hv i⟩
lemma Cc [Finite F] (k:ℕ):
    {U :Submodule F (Fin n→F) | finrank F U=k}.ncard≤
      2^n*ZB F^(k*(n - k)):=by
  classical
  have aed:∀ U:{U:Submodule F (Fin n→F)//finrank F U=k},
      ∃ S:Finset (Fin n),∃ _:S.card=k,∃ u:Fin n→(Fin n→F),
        (∀ i,u i∈U.1)∧(∀ i∈S,∀ j∈S,u i j=if j=i then 1 else 0)∧
        (∀ v∈U.1,(∀ i∈S,v i=0)→v=0):=by
    intro U
    obtain ⟨S,hS,eW,kC⟩:=Db U.1
    choose u' afi o6 using fun i:S=>kC (Y4 i 1)
    refine ⟨S,hS.trans U.2,fun i=>if h:i∈S then u' ⟨i,h⟩ else 0,?_,?_,eW⟩
    · intro i
      by_cases h:i∈S
      · dsimp only
        rw[dif_pos h]
        exact afi _
      · dsimp only
        rw[dif_neg h]
        exact U.1.zero_mem
    · intro i hi j hj
      dsimp only
      rw[dif_pos hi,o6 ⟨i,hi⟩ ⟨j,hj⟩]
      simp[U9]
  choose S hS u hu acF eW using aed
  have hc:∀ U,((S U)ᶜ).card=n - k:= fun U=>by
    rw[Finset.card_compl,Z4,hS U]
  let code:{U:Submodule F (Fin n→F)//finrank F U=k}→
      Finset (Fin n)×(Fin k→Fin (n - k)→F):= fun U=>
    (S U,fun a b=>u U ((S U).orderEmbOfFin (hS U) a) (((S U)ᶜ).orderEmbOfFin (hc U) b))
  have adq:∀ (T T':Finset (Fin n)) {m:ℕ} (h:T.card=m) (h':T'.card=m),T=T'→
      ∀ a,T.orderEmbOfFin h a=T'.orderEmbOfFin h' a:=by
   rintro T _ m h h' rfl a
   rfl
  have cT:∀ U U',code U= code U'→U.1≤U'.1:=by
   intro U U' h
   have hSS:S U=S U':= congrArg Ve h
   have h2:= congrArg Pq h
   have huu:∀ i∈S U,u U i=u U' i:=by
    intro i hi
    funext j
    by_cases hj:j∈S U
    · rw[acF U i hi j hj,acF U' i (hSS▸hi) j (hSS▸hj)]
    · have hjc:j∈(S U)ᶜ:=Finset.mem_compl.2 hj
      obtain ⟨b,hb⟩:j∈ZF ((S U)ᶜ.orderEmbOfFin (hc U)):=by
       rw[Vk]
       exact hjc
      obtain ⟨a,ha⟩:i∈ZF ((S U).orderEmbOfFin (hS U)):=by
       rw[Vk]
       exact hi
      have h3:= congrFun (congrFun h2 a) b
      simp only[code]at h3
      rw [← adq _ _ (hS U) (hS U') hSS a, ← adq _ _ (hc U) (hc U') (by rw[hSS]) b,ha,
        hb]at h3
      exact h3
   intro v hv
   have hw:v - ∑ i∈S U,v i•u U i=0:=by
    apply eW U _ (sub_mem hv (sum_mem (fun i _=>Vg _ _ (hu U i))))
    intro j hj
    have hsum:∑ i∈S U,v i*u U i j=∑ i∈S U,if j=i then v i else 0:=
      Z6 rfl (fun i hi=>by rw[acF U i hi j hj]; split_ifs<;>simp)
    simp only[Sa,OI,T9,smul_eq_mul]
    rw[hsum,Finset.sum_ite_eq,if_pos hj,sub_self]
   have My:v=∑ i∈S U,v i•u U i:=sub_eq_zero.1 hw
   rw[My]
   exact sum_mem (fun i hi=>by rw[huu i hi]; exact Vg _ _ (hu U' i))
  have ad4:Zw code:=by
   intro U U' h
   exact Zn (le_antisymm (cT U U' h) (cT U' U h.symm))
  rw[← WB]
  calc Nat.card {U:Submodule F (Fin n→F) | finrank F U=k}
      =ZB {U:Submodule F (Fin n→F)//finrank F U=k}:=rfl
    _ ≤ ZB (Finset (Fin n)×(Fin k→Fin (n - k)→F)):=
        Z7 code ad4
    _ = 2 ^n*ZB F^(k*(n - k)):=by
        rw [W2,Xz,Xz,Xx,Xx,
          YD (α:=Finset (Fin n)),Fintype.card_finset,Z4,
          ← WP,mul_comm (n - k) k]
end Grass
section Lemma27ii
variable {F:Type*} [Field F] {R:ℕ}
lemma ab8 {A:Matrix (Fin R) (Fin R) F} (hA:kO A) (x y:Fin R→F):
    Ku x y A= -Ku y x A:=by
 have h:=mJ hA (x+y)
 have hx:=mJ hA x
 have hy:=mJ hA y
 rw[lO,OD,dotProduct_add,Oi,Oi]at h
 rw[lO]at hx hy
 rw[lO,lO]
 linear_combination h - hx - hy
end Lemma27ii
section Lemma81
variable {F:Type*} [Field F] {R:ℕ}
end Lemma81
section SimsBounds
variable {F:Type*} [Field F] {R M:ℕ}
def jB (β:Fin M→Matrix (Fin R) (Fin R) F):
    (Fin R→F)→ₗ[F] (Fin R→F)→ₗ[F] (Fin M→F):=
  OJ F (fun x y k=>Ku x y (β k))
    (fun x x' y=>by funext k; simp[lO,Oi])
    (fun c x y=>by funext k; simp[lO,smul_dotProduct])
    (fun x y y'=>by funext k; simp[lO,OD,dotProduct_add])
    (fun c x y=>by funext k; simp[lO,Matrix.mulVec_smul,dotProduct_smul])
lemma aar (β:Fin M→Matrix (Fin R) (Fin R) F) (x y:Fin R→F):
    jB β x y= fun k=>Ku x y (β k):=rfl
lemma MW (β:Fin M→Matrix (Fin R) (Fin R) F) {U:Submodule F (Fin R→F)}
    {x y:Fin R→F} (hx:x∈U) (hy:y∈U):jB β x y∈abm β U:=
  ⟨x,hx,y,hy,rfl⟩
lemma abO (β:Fin M→Matrix (Fin R) (Fin R) F) (hA:∀ k,kO (β k))
    (x:Fin R→F):jB β x x =0:=by
 funext k
 exact mJ (hA k) x
lemma abA (β:Fin M→Matrix (Fin R) (Fin R) F) (hA:∀ k,kO (β k))
    (x y:Fin R→F):jB β y x = -jB β x y:=by
 funext k
 exact ab8 (hA k) y x
lemma zC (β:Fin M→Matrix (Fin R) (Fin R) F) (hA:∀ k,kO (β k))
    {s:ℕ} (v:Fin s→(Fin R→F)):
    abm β (ZS F (ZF v))⊆
      ZS F (ZF (fun q:t8 s=>jB β (v q.1.1) (v q.1.2))):=by
  set S:=ZS F (ZF (fun q:t8 s=>jB β (v q.1.1) (v q.1.2)))
  have h1:∀ i j,jB β (v i) (v j)∈S:=by
   intro i j
   rcases UC i j with h | h | h
   · exact Z3 ⟨⟨(i,j),h⟩,rfl⟩
   · rw[h,abO β hA]
     exact S.zero_mem
   · rw[abA β hA]
     exact S.neg_mem (Z3 ⟨⟨(j,i),h⟩,rfl⟩)
  have h2:∀ j,∀ x∈ZS F (ZF v),jB β x (v j)∈S:=by
   intro j x hx
   have cT:ZS F (ZF v)≤S.comap ((jB β).flip (v j)):=by
    rw[YJ]
    rintro _ ⟨i,rfl⟩
    exact h1 i j
   exact cT hx
  rintro w ⟨x,hx,y,hy,rfl⟩
  have cT:ZS F (ZF v)≤S.comap (jB β x):=by
   rw[YJ]
   rintro _ ⟨j,rfl⟩
   exact h2 j x hx
  exact cT hy
lemma A5 (β:Fin M→Matrix (Fin R) (Fin R) F) (hA:∀ k,kO (β k))
    (hg:gY β ⊤):M≤(kR β).choose 2:=by
 obtain ⟨U,hU,hgU⟩:=Bm β hg
 obtain ⟨v,hv⟩:=DE (F:=F) R (kR β) hU
 have My:ZS F (ZF v)=U:=hv
 have gX:=zC β hA v
 rw[My]at gX
 have qA:ZS F
     (ZF (fun q:t8 (kR β)=>jB β (v q.1.1) (v q.1.2)))=⊤:=by
   apply top_unique
   unfold gY at hgU
   rw[← hgU]
   exact YJ.2 gX
 have h1:finrank F (ZS F
     (ZF (fun q:t8 (kR β)=>jB β (v q.1.1) (v q.1.2))))≤
     Zy (t8 (kR β)):=
   finrank_range_le_card (fun q:t8 (kR β)=>jB β (v q.1.1) (v q.1.2))
 rw[qA,TV,VF,QS]at h1
 exact h1
def eo (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)) (k:ℕ):
    Submodule F (Fin M→F):=
  ZS F {w | ∃ a b,a<b∧b<k∧w=jB β (u a) (u b)}
def kL (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)) (t:ℕ):
    Prop:=
  ∀ k,1≤k→k<t→eo β u k≠eo β u (k+1)
lemma lP (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)) {a b k:ℕ}
    (hab:a<b) (pG:b<k):jB β (u a) (u b)∈eo β u k:=
  Z3 ⟨a,b,hab,pG,rfl⟩
lemma F8 (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)) {k l:ℕ}
    (hkl:k≤l):eo β u k≤eo β u l:=by
 apply Submodule.span_mono
 rintro _ ⟨a,b,hab,pG,rfl⟩
 exact ⟨a,b,hab,by omega,rfl⟩
lemma qM (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {k:ℕ}
    {S:Submodule F (Fin M→F)} (h:∀ a b,a<b→ b<k→jB β (u a) (u b)∈S):
    eo β u k≤S:=by
 rw[eo,YJ]
 rintro _ ⟨a,b,hab,pG,rfl⟩
 exact h a b hab pG
lemma DH (β:Fin M→Matrix (Fin R) (Fin R) F) {u u':ℕ→(Fin R→F)} {k:ℕ}
    (h:∀ i<k,u i=u' i):eo β u k=eo β u' k:=by
 apply le_antisymm
 · refine qM β fun a b hab pG=>?_
   rw[h a (by omega),h b pG]
   exact lP β u' hab pG
 · refine qM β fun a b hab pG=>?_
   rw[← h a (by omega), ← h b pG]
   exact lP β u hab pG
lemma aaX (β:Fin M→Matrix (Fin R) (Fin R) F) (u:ℕ→(Fin R→F)):
    eo β u 1=⊥:=by
 refine le_antisymm ?_ bot_le
 refine qM β fun a b hab hb=>?_
 exact absurd hab (by omega)
lemma AG (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)}
    {s:ℕ} (h:eo β u s≠eo β u (s+1)):
    ∃ a<s,jB β (u a) (u s)∉eo β u s:=by
 by_contra hc
 push_neg at hc
 apply h
 apply le_antisymm (F8 β u (Xd s))
 refine qM β fun a b hab hb=>?_
 by_cases Ml:b<s
 · exact lP β u hab Ml
 · rw[show b=s by omega]
   exact hc a (by omega)
lemma Fk (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {t:ℕ}
    (hu:kL β u t):∀ k,1≤k→k≤t→k - 1≤finrank F (eo β u k):=by
 intro k
 induction k with
 | zero=>intro h; exact absurd h (by norm_num)
 | succ k ih=>
   intro _ rJ
   rcases Yl k with hk | hk
   · subst hk
     simp
   · have h1:=ih hk (by omega)
     have f9:eo β u k<eo β u (k+1):=
       lt_of_le_of_ne (F8 β u (Xd k)) (hu k hk (by omega))
     have h2:=Submodule.finrank_lt_finrank_of_lt f9
     omega
lemma xO (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {t:ℕ}
    (hu:kL β u t) (ht:1≤t):t≤M+1:=by
 have h1:=Fk β hu t ht YI
 have h2:=Rd (eo β u t)
 rw[VF]at h2
 omega
lemma Lz (β:Fin M→Matrix (Fin R) (Fin R) F) {u:ℕ→(Fin R→F)} {t:ℕ}
    (ht:2≤t) (hu:kL β u t) {x y:Fin R→F}
    (A7:jB β x y∉eo β u t):∃ u':ℕ→(Fin R→F),kL β u' (t+1):=by
 by_cases hc:∃ a<t,∃ v,jB β (u a) v∉eo β u t
 · obtain ⟨a,ha,v,hv⟩:=hc
   set u':ℕ→(Fin R→F):= fun i=>if i<t then u i else v with o6
   have hW:∀ k≤t,eo β u' k=eo β u k:= fun k hk=>
     DH β fun i hi=> (if_pos (show i<t by omega):u' i=u i)
   refine ⟨u',fun k CY rJ=>?_⟩
   rcases Xc k t with hk | hk
   · rw[hW k hk.le,hW (k+1) (by omega)]
     exact hu k CY hk
   · rw[show k=t by omega,hW t YI]
     intro heq
     apply hv
     have hm:=lP β u' ha (show t<t+1 by omega)
     have e1:u' a=u a:=if_pos ha
     have e2:u' t=v:=if_neg (Ut t)
     rw[e1,e2, ← heq]at hm
     exact hm
 · have hc':∀ a<t,∀ v,jB β (u a) v∈eo β u t:= fun a ha v=>by
     by_contra hn
     exact hc ⟨a,ha,v,hn⟩
   obtain ⟨s,rfl⟩:∃ s,t=s+1:=⟨t - 1,by omega⟩
   obtain ⟨a0,Qk,ab5⟩:=AG β (hu s (by omega) (by omega))
   have hw :∃ w,(∃ a<s,jB β (u a) w∉eo β u s)∧
       jB β w y∉eo β u (s+1):=by
    by_cases pW:∃ a<s,jB β (u a) x∉eo β u s
    · exact ⟨x,pW,A7⟩
    · push_neg at pW
      refine ⟨u s+x,⟨a0,Qk,?_⟩,?_⟩
      · rw[map_add,Submodule.add_mem_iff_left _ (pW a0 Qk)]
        exact ab5
      · rw [map_add,Wf,
          Submodule.add_mem_iff_right _ (hc' s (by omega) y)]
        exact A7
   obtain ⟨w,FO,Kz⟩:=hw
   set u':ℕ→(Fin R→F):= fun i=>if i<s then u i else if i=s then w else y with o6
   have e1:∀ i<s,u' i=u i:= fun i hi=>if_pos hi
   have e2:u' s=w:=by
    show (if s<s then u s else if s=s then w else y)=w
    rw[if_neg (Ut s),if_pos rfl]
   have e3:u' (s+1)=y:=by
    show (if s+1<s then u (s+1) else if s+1=s then w else y)=y
    rw[if_neg (show ¬ (s+1<s) by omega),if_neg (show ¬ (s+1=s) by omega)]
   have hW:∀ k≤ s,eo β u' k=eo β u k:= fun k hk=>
     DH β fun i hi=>e1 i (by omega)
   have cT:eo β u' (s+1)≤eo β u (s+1):=by
    refine qM β fun a b hab hb=>?_
    by_cases Ml:b<s
    · rw[e1 a (by omega),e1 b Ml]
      exact lP β u hab (by omega)
    · rw[show b=s by omega,e1 a (by omega),e2]
      exact hc' a (by omega) w
   refine ⟨u',fun k CY rJ=>?_⟩
   by_cases CR:k<s
   · rw[hW k (by omega),hW (k+1) (by omega)]
     exact hu k CY (by omega)
   · by_cases k4:k=s
     · rw[k4,hW s YI]
       obtain ⟨a,ha,w8⟩:=FO
       intro heq
       apply w8
       have hm:=lP β u' ha (show s<s+1 by omega)
       rw[e1 a ha,e2, ← heq]at hm
       exact hm
     · rw[show k=s+1 by omega]
       intro heq
       apply Kz
       have hm:=lP β u' (show s<s+1 by omega) (show s+1<s+1+1 by omega)
       rw[e2,e3, ← heq]at hm
       exact cT hm
lemma uj (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:gY β ⊤)
    {S:Submodule F (Fin M→F)} (hS:S≠⊤):∃ x y,jB β x y∉S:=by
 by_contra hc
 push_neg at hc
 apply hS
 apply top_unique
 unfold gY at hg
 rw[← hg,YJ]
 rintro _ ⟨x, -,y, -,rfl⟩
 exact hc x y
lemma Fj (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:gY β ⊤)
    (hM:1≤M):∃ u:ℕ→(Fin R→F),∃ t,kL β u t∧2≤t∧
      eo β u t=⊤:=by
 have d6:(⊥:Submodule F (Fin M→F))≠⊤:=by
  intro h
  have cO:(Y4 (⟨0,hM⟩:Fin M) (1:F):Fin M→F)∈
      (⊥:Submodule F (Fin M→F)):=by
   rw[h]
   exact XE
  rw[WL]at cO
  have:= congrFun cO ⟨0,hM⟩
  simp at this
 obtain ⟨x0,y0,h0⟩:=uj β hg d6
 have step:∀ j,∃ u:ℕ→(Fin R→F),∃ t,kL β u t∧2≤t∧
     (eo β u t=⊤∨j+2≤t):=by
  intro j
  induction j with
  | zero=>
    set u:ℕ→(Fin R→F):= fun i=>if i=0 then x0 else y0 with hu
    refine ⟨u,2,fun k CY hk2=>?_,YI,XU (by norm_num)⟩
    rw[show k=1 by omega,aaX]
    intro heq
    apply h0
    have hm:=lP β u (show 0<1 by norm_num) (show 1<1+1 by norm_num)
    have e0:u 0=x0:=if_pos rfl
    have e1:u 1=y0:=if_neg (by norm_num)
    rw[e0,e1, ← heq]at hm
    exact hm
  | succ j ih=>
    obtain ⟨u,t,hu,ht,hor⟩:=ih
    by_cases qA:eo β u t=⊤
    · exact ⟨u,t,hu,ht,XD qA⟩
    · have hj:j+2≤t:=hor.resolve_left qA
      obtain ⟨x,y,A7⟩:=uj β hg qA
      obtain ⟨u',o6⟩:=Lz β ht hu A7
      exact ⟨u',t+1,o6,by omega,XU (by omega)⟩
 obtain ⟨u,t,hu,ht,hor⟩:=step M
 rcases hor with h | h
 · exact ⟨u,t,hu,ht,h⟩
 · have:=xO β hu (by omega)
   omega
lemma Lv (β:Fin M→Matrix (Fin R) (Fin R) F) (hg:gY β ⊤):
    kR β≤M+1:=by
 rcases Yl M with hM | hM
 · subst hM
   have s9:gY β ⊥:=by
    unfold gY
    apply Yn.2
    intro w _
    rw[Subsingleton.elim w 0]
    exact XV _
   have:=xg β (U:=⊥) (d:=0) (by simp) s9
   omega
 · obtain ⟨u,t,hu,ht,qA⟩:=Fj β hg hM
   set U:Submodule F (Fin R→F):=ZS F (ZF (fun i:Fin t=>u i))
   have acS:∀ i<t,u i∈U:= fun i hi=>
     Z3 ⟨⟨i,hi⟩,rfl⟩
   have hgU:gY β U:=by
    unfold gY
    apply top_unique
    rw[← qA]
    refine qM β fun a b hab hb=>?_
    exact Z3 (MW β (acS a (by omega)) (acS b hb))
   have h1:=xg β rfl hgU
   have h2:finrank F U≤Zy (Fin t):=
     finrank_range_le_card (fun i:Fin t=>u i)
   have h3:=xO β hu (by omega)
   rw[Z4]at h2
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
def jz (B:V→ₗ[F] V→ₗ[F] W) (U:Submodule F V):Prop:=
  ZS F {w | ∃ x∈U,∃ y∈U,w=B x y}=⊤
noncomputable def zg (B:V→ₗ[F] V→ₗ[F] W):ℕ:=
  sInf {d | ∃ U:Submodule F V,finrank F U=d∧jz B U}
noncomputable def g5 (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V) (bW:Basis (Fin r2) F W):
    Fin r2→Matrix (Fin r1) (Fin r1) F:=
  fun k i j=>bW.repr (B (bV i) (bV j)) k
lemma equivFun_symm_single (b:Basis (Fin r1) F V) (i:Fin r1):
    b.equivFun.symm (Y4 i 1)=b i:=by
 rw[Basis.equivFun_symm_apply]
 simp[U9]
lemma C4 (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V)
    (bW:Basis (Fin r2) F W) (x y:Fin r1→F):
    jB (g5 B bV bW) x y=
      bW.equivFun (B (bV.equivFun.symm x) (bV.equivFun.symm y)):=by
 have h :jB (g5 B bV bW)=
     (B.compl₁₂ bV.equivFun.symm.toLinearMap bV.equivFun.symm.toLinearMap).compr₂
       bW.equivFun.toLinearMap:=by
  refine LinearMap.ext_basis (UJ F (Fin r1)) (UJ F (Fin r1)) fun i j=>?_
  show jB (g5 B bV bW) (UJ F (Fin r1) i) (UJ F (Fin r1) j)=
    bW.equivFun (B (bV.equivFun.symm (UJ F (Fin r1) i))
      (bV.equivFun.symm (UJ F (Fin r1) j)))
  rw [Oo,Oo,equivFun_symm_single,equivFun_symm_single,
    aar]
  funext k
  rw[aas,Basis.equivFun_apply]
  rfl
 rw[h]
 rfl
lemma LD (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) (bV:Basis (Fin r1) F V)
    (bW:Basis (Fin r2) F W) (k:Fin r2):kO (g5 B bV bW k):=by
 refine ⟨fun i=>?_,fun i j=>?_⟩
 · show bW.repr (B (bV i) (bV i)) k=0
   rw[hB,map_zero,Finsupp.zero_apply]
 · have h2:B (bV j) (bV i)= -B (bV i) (bV j):=by
     have:=hB (bV i+bV j)
     simp only[map_add,Wf,hB,zero_add,add_zero]at this
     rw[eq_neg_iff_add_eq_zero]
     first
       | exact this
       | exact (add_comm _ _).trans this
   show bW.repr (B (bV j) (bV i)) k= -bW.repr (B (bV i) (bV j)) k
   rw[h2,map_neg,Finsupp.neg_apply]
lemma GJ (bV:Basis (Fin r1) F V) (U:Submodule F V):
    (U.map bV.equivFun.toLinearMap).map bV.equivFun.symm.toLinearMap=U:=by
 rw[← Submodule.map_comp]
 convert Submodule.map_id U
 ext v
 simp
lemma nY (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V)
    (bW:Basis (Fin r2) F W) (U:Submodule F (Fin r1→F)):
    gY (g5 B bV bW) U↔jz B (U.map bV.equivFun.symm.toLinearMap):=by
 set U':=U.map bV.equivFun.symm.toLinearMap with KD
 set S:Set W:={w | ∃ x∈U',∃ y∈U',w=B x y} with hS
 have hv:abm (g5 B bV bW) U=bW.equivFun.toLinearMap '' S:=by
  ext w
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    refine ⟨B (bV.equivFun.symm x) (bV.equivFun.symm y),
      ⟨_,Wj hx,_,Wj hy,rfl⟩,?_⟩
    exact (C4 B bV bW x y).symm
  · rintro ⟨_,⟨x',pW,y',Qd,rfl⟩,rfl⟩
    obtain ⟨x,hx,rfl⟩:=Xk.1 pW
    obtain ⟨y,hy,rfl⟩:=Xk.1 Qd
    exact ⟨x,hx,y,hy,(C4 B bV bW x y).symm⟩
 unfold gY jz
 rw[hv,Submodule.span_image]
 first
   | exact Sm
   | rw[Sm (Ro _),LinearEquiv.ker,sup_bot_eq]
lemma Ky (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V)
    (bW:Basis (Fin r2) F W):kR (g5 B bV bW)=zg B:=by
 unfold kR zg
 congr 1
 ext d
 constructor
 · rintro ⟨U,hU,hg⟩
   exact ⟨U.map bV.equivFun.symm.toLinearMap,by rw[Vc,hU],
     (nY B bV bW U).1 hg⟩
 · rintro ⟨U',KD,hg⟩
   refine ⟨U'.map bV.equivFun.toLinearMap,by rw[Vc,KD],?_⟩
   rw[nY,GJ]
   exact hg
lemma x6 (B:V→ₗ[F] V→ₗ[F] W) (bV:Basis (Fin r1) F V)
    (bW:Basis (Fin r2) F W):gY (g5 B bV bW) ⊤↔jz B ⊤:=by
 rw[nY,Submodule.map_top,Ro]
end Transport
end OMA.SimsLite.Alt2
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section jP
variable {p:ℕ} {H:Type u} [Group H]
abbrev kS (p:ℕ) (H:Type u) [Group H] (K:Subgroup H):Subgroup (Abelianization H):=
  K.map ZH⊔(powMonoidHom p:Abelianization H→*Abelianization H).range
abbrev jP (p:ℕ) (H:Type u) [Group H] (K:Subgroup H):Type u:=
  Abelianization H⧸kS p H K
def AY (p:ℕ) (H:Type u) [Group H] (K:Subgroup H):H→*jP p H K:=
  (ZG (kS p H K)).comp ZH
lemma j_ (K:Subgroup H):Zu (AY p H K):=by
 intro x
 obtain ⟨a,rfl⟩:=Z1 x
 obtain ⟨g,hg⟩:=Z1 (a:H⧸commutator H)
 refine ⟨g,?_⟩
 rw[← hg]
 rfl
lemma aby (K:Subgroup H) (x:jP p H K):x^p=1:=by
 obtain ⟨a,rfl⟩:=Z1 x
 rw[← VE,Yb]
 exact ZO (Uq.mpr ⟨a,rfl⟩)
lemma B3 {K:Subgroup H} (h1:commutator H≤K) (h2:∀ g:H,g^p∈K):
    (AY p H K).ker=K:=by
 have cT:(powMonoidHom p:Abelianization H→*Abelianization H).range≤
     K.map ZH:=by
  rintro _ ⟨a,rfl⟩
  obtain ⟨g,hg⟩:=Z1 (a:H⧸commutator H)
  refine Zp.mpr ⟨g^p,h2 g,?_⟩
  rw[map_pow]
  rw[← hg]
  rfl
 have hK:kS p H K=K.map ZH:=sup_eq_left.mpr cT
 rw [AY, ← Rk,Yc,hK,UN,
   X6,sup_eq_left.mpr h1]
lemma JY {K:Subgroup H} (h1:commutator H≤K) (h2:∀ g:H,g^p∈K):
    ZB (jP p H K)=K.index:=by
 have e:=Z9
   (Xw (AY p H K) (j_ K)).toEquiv
 rw[B3 h1 h2]at e
 exact e.symm
variable [hp:Fact p.Prime]
lemma Q6 (K:Subgroup H) (x:Additive (jP p H K)):p•x =0:=by
 show ZC (ZK x^p)=ZC 1
 rw[aby]
instance adM (K:Subgroup H):Module (ZMod p) (Additive (jP p H K)):=
  letI:NeZero p:=⟨hp.out.ne_zero⟩
  Vi (Q6 K)
lemma jC (K:Subgroup H) (c:ZMod p) (x:Additive (jP p H K)):
    c•x = c.val•x:=by
 have:NeZero p:=⟨hp.out.ne_zero⟩
 conv_lhs=>rw[← PS c]
 exact Uk (ZMod p) c.val x
lemma jh [Finite H] (K:Subgroup H):
    ZB (jP p H K)=p^WU (ZMod p) (Additive (jP p H K)):=by
 have:Finite (jP p H K):=Zl _ (j_ K)
 have:Finite (Additive (jP p H K)):=inferInstance
 have:Module.Free (ZMod p) (Additive (jP p H K)):=
   Tu (ZMod p) (Additive (jP p H K))
 have:Yv (ZMod p) (Additive (jP p H K)):=inferInstance
 have h:=YO (K:=ZMod p) (V:=Additive (jP p H K))
 rw[Xf]at h
 exact h
end jP
section Frame0
variable (p:ℕ) (G:Type u) [Group G]
abbrev VQ:Type u:=jP p G (bZ p G)
abbrev WQ:Type u:=jP p (lcs G 1) ((pN p G).subgroupOf (lcs G 1))
def b9:G→*VQ p G:=AY p G (bZ p G)
def jF:lcs G 1→*WQ p G:=AY p (lcs G 1) ((pN p G).subgroupOf (lcs G 1))
def cw {G:Type u} [Group G] (g h:G):lcs G 1:=⟨⁅g,h⁆,cI g h⟩
variable {p G}
lemma cV:Zu (b9 p G):=j_ _
lemma lZ:Zu (jF p G):=j_ _
lemma oE:commutator G≤bZ p G:=YA
lemma lX:
    commutator (lcs G 1)≤(pN p G).subgroupOf (lcs G 1):=by
 rw[Wa,YC]
 intro a _ b _
 rw[ZU]
 show ⁅(a:G),(b:G)⁆∈pN p G
 exact dQ p (a8 (n:=1) a.2 (b:G))
lemma l8 (g:lcs G 1):g^p∈(pN p G).subgroupOf (lcs G 1):=by
 rw[ZU]
 have e:((g^p:lcs G 1):G)=(g:G)^p:=map_pow (lcs G 1).subtype g p
 rw[e]
 exact ZO (ZD ⟨g,rfl⟩)
lemma Bc:(b9 p G).ker=bZ p G:=
  B3 oE (f8 p)
lemma Ew:(jF p G).ker=(pN p G).subgroupOf (lcs G 1):=
  B3 lX l8
lemma v8 {g g':G}:b9 p G g=b9 p G g'↔g*g'⁻¹∈bZ p G:=by
 rw[← S7, ← WA, ← YN, ← Zm,Bc]
lemma Eo {a b:lcs G 1} (h:(a:G)*(b:G)⁻¹∈pN p G):
    jF p G a=jF p G b:=by
 have hk:a*b⁻¹∈(jF p G).ker :=by
  rw[Ew,ZU]
  exact h
 rw[Zm,YN,WA,S7]at hk
 exact hk
lemma qu {a:lcs G 1} (h:(a:G)∈pN p G):jF p G a=1:=by
 rw[← Zm,Ew,ZU]
 exact h
lemma zv:ZB (VQ p G)=(bZ p G).index:=
  JY oE (f8 p)
lemma zj:ZB (WQ p G)=((pN p G).subgroupOf (lcs G 1)).index:=
  JY lX l8
noncomputable def oP (v:VQ p G):G:=Function.surjInv cV v
lemma zz (v:VQ p G):b9 p G (oP v)=v:=Function.surjInv_eq cV v
noncomputable def lT (v w:VQ p G):WQ p G:=jF p G (cw (oP v) (oP w))
lemma oY (g h:G):lT (b9 p G g) (b9 p G h)=jF p G (cw g h):=by
 show jF p G (cw (oP (b9 p G g)) (oP (b9 p G h)))=jF p G (cw g h)
 apply Eo
 have hg:oP (b9 p G g)*g⁻¹∈bZ p G:=v8.mp (zz _)
 have hh:oP (b9 p G h)*h⁻¹∈bZ p G:=v8.mp (zz _)
 have e1:=xG p g (oP (b9 p G g)) (oP (b9 p G h)) hg
 have e2:=FI p g h (oP (b9 p G h)) hh
 have e3:=Yw _ e1 e2
 rw[UB,inv_mul_cancel_left]at e3
 exact e3
lemma M6 (v v' w:VQ p G):lT (v*v') w=lT v w*lT v' w:=by
 obtain ⟨g,rfl⟩:= cV v
 obtain ⟨g',rfl⟩:= cV v'
 obtain ⟨h,rfl⟩:= cV w
 have e:b9 p G g*b9 p G g'=b9 p G (g*g'):=(YN _ _ _).symm
 rw[e,oY,oY,oY, ← YN]
 apply Eo
 exact Fd p g g' h
lemma Lx (v w w':VQ p G):lT v (w*w')=lT v w*lT v w':=by
 obtain ⟨g,rfl⟩:= cV v
 obtain ⟨h,rfl⟩:= cV w
 obtain ⟨h',rfl⟩:= cV w'
 have e:b9 p G h*b9 p G h'=b9 p G (h*h'):=(YN _ _ _).symm
 rw[e,oY,oY,oY, ← YN]
 apply Eo
 exact DQ p g h h'
lemma abT (v:VQ p G):lT v v=1:=by
 obtain ⟨g,rfl⟩:= cV v
 have e:cw g g=1:=Zn (commutatorElement_self g)
 rw[oY,e,WO]
lemma O3:
    ZA (ZF (fun vw:VQ p G×VQ p G=>lT vw.1 vw.2))=⊤:=by
  have h1:ZA (ZF (fun xy:G×G=> ⁅xy.1,xy.2⁆))≤
      ((ZA (ZF (fun vw:VQ p G×VQ p G=>lT vw.1 vw.2))).comap
        (jF p G)).map (lcs G 1).subtype:=by
    rw[ZE]
    rintro _ ⟨⟨x,y⟩,rfl⟩
    refine Zp.mpr ⟨cw x y,?_,rfl⟩
    rw[Zd, ← oY]
    exact ZD ⟨(b9 p G x,b9 p G y),rfl⟩
  have h2:pN p G≤
      ((ZA (ZF (fun vw:VQ p G×VQ p G=>lT vw.1 vw.2))).comap
        (jF p G)).map (lcs G 1).subtype:=by
    intro n hn
    refine Zp.mpr ⟨⟨n,j9 p hn⟩,?_,rfl⟩
    rw[Zd,qu (a:=⟨n,j9 p hn⟩) hn]
    exact Ym _
  have h3:=(MQ (G:=G) p).trans (sup_le h1 h2)
  rw[Yn]
  intro w _
  obtain ⟨a,rfl⟩:=lZ w
  obtain ⟨b,hb,hba⟩:=Zp.mp (h3 a.2)
  have e:b=a:=Zn hba
  rw[← e]
  exact hb
section Lin
variable [hp:Fact p.Prime]
noncomputable def lY (v w:Additive (VQ p G)):Additive (WQ p G):=
  ZC (lT (ZK v) (ZK w))
lemma y3 (v v' w:Additive (VQ p G)):
    lY (v+v') w=lY v w+lY v' w:=by
 show ZC (lT (ZK v*ZK v') (ZK w))=
   ZC (lT (ZK v) (ZK w)*
     lT (ZK v') (ZK w))
 rw[M6]
lemma wR (v w w':Additive (VQ p G)):
    lY v (w+w')=lY v w+lY v w':=by
 show ZC (lT (ZK v) (ZK w*ZK w'))=
   ZC (lT (ZK v) (ZK w)*
     lT (ZK v) (ZK w'))
 rw[Lx]
lemma Ih (c:ZMod p) (v w:Additive (VQ p G)):
    lY (c•v) w= c•lY v w:=by
 rw[jC,jC]
 exact map_nsmul (Rq (fun v=>lY v w) (fun a b=>y3 a b w))
   c.val v
lemma Fw (c:ZMod p) (v w:Additive (VQ p G)):
    lY v (c•w)= c•lY v w:=by
 rw[jC,jC]
 exact map_nsmul (Rq (fun w=>lY v w) (fun a b=>wR v a b))
   c.val w
noncomputable def cD:
    Additive (VQ p G)→ₗ[ZMod p] Additive (VQ p G)→ₗ[ZMod p] Additive (WQ p G):=
  OJ (ZMod p) lY y3 Ih wR
    Fw
lemma El (v w:Additive (VQ p G)):
    cD v w=ZC (lT (ZK v) (ZK w)):=rfl
lemma t6 (g h:G):
    cD (ZC (b9 p G g)) (ZC (b9 p G h))=
      ZC (jF p G (cw g h)):=by
 rw[El]
 exact congrArg ZC (oY g h)
lemma FK (v:Additive (VQ p G)):cD v v=0:=by
 rw[El,abT]
 rfl
lemma Q3:
    ZS (ZMod p)
      (ZF (fun vw:Additive (VQ p G)×Additive (VQ p G)=>cD vw.1 vw.2))=⊤:=by
  let T:Submodule (ZMod p) (Additive (WQ p G)):=ZS (ZMod p)
    (ZF (fun vw:Additive (VQ p G)×Additive (VQ p G)=>cD vw.1 vw.2))
  let K :Subgroup (WQ p G):=
    { carrier :={w | ZC w∈T}
      mul_mem':= fun {a b} ha hb=>by
        have vY:ZC a∈T:=ha
        have JR:ZC b∈T:=hb
        exact R8 T vY JR
      one_mem':=by
        have h0:(0:Additive (WQ p G))∈T:=XV T
        exact h0
      inv_mem':= fun {a} ha=>by
        have vY:ZC a∈T:=ha
        have h1: - ZC a∈T:=R9 T vY
        exact h1 }
  have cT:ZA (ZF (fun vw:VQ p G×VQ p G=>lT vw.1 vw.2))≤K:=by
    rw[ZE]
    rintro _ ⟨⟨v,w⟩,rfl⟩
    show ZC (lT v w)∈ZS (ZMod p)
      (ZF (fun vw:Additive (VQ p G)×Additive (VQ p G)=>cD vw.1 vw.2))
    exact Z3 ⟨(ZC v,ZC w),rfl⟩
  rw[Yn]
  intro x _
  have hx:ZK x∈K:= cT (by rw[O3]; exact ZQ _)
  exact hx
noncomputable def r2 (p:ℕ) [Fact p.Prime] (G:Type u) [Group G]:ℕ:=
  WU (ZMod p) (Additive (WQ p G))
end Lin
end Frame0
section Frame
variable {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Group G] [Finite G]
lemma g8 {a b:ℕ} (hp2:2≤p) (h:p^a≤p^b):a≤b:=by
 by_contra hc
 push_neg at hc
 have h1:p^(b+1)≤p^a:=Zk (by omega) hc
 have h2:0<p^b:=Xl (S8 _ (by omega))
 rw[Xq]at h1
 nlinarith
lemma z9 (hG:IsPGroup p G):ZB (VQ p G)=p^ZP G:=by
 rw[zv]
 exact oT hG
lemma Mm (hG:IsPGroup p G):
    WU (ZMod p) (Additive (VQ p G))=ZP G:=by
 have h1:=jh (p:=p) (bZ p G)
 rw[z9 hG]at h1
 exact (Zj hp.out.two_le h1).symm
lemma abN:ZB (WQ p G)=p^r2 p G:=
  jh _
lemma x9:ZB (lcs G 1)=ZB (pN p G)*p^r2 p G:=by
 have h1:=Zq ((pN p G).subgroupOf (lcs G 1))
 have h2:=Z9 (XQ (j9 (G:=G) p)).toEquiv
 have h3:((pN p G).subgroupOf (lcs G 1)).index =p^r2 p G:=by
  rw[← abN (p:=p) (G:=G)]
  exact zj.symm
 rw[h3,h2]at h1
 exact h1.symm
lemma Dk:
    (bZ p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))).comap
      (ZG ((lcs G 2).subgroupOf (lcs G 1)))=(pN p G).subgroupOf (lcs G 1):=by
 have hKN:(lcs G 2).subgroupOf (lcs G 1)≤(pN p G).subgroupOf (lcs G 1):=by
  intro a ha
  rw[ZU]at ha⊢
  exact dQ p ha
 apply le_antisymm
 · have h1:bZ p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))≤
       ((pN p G).subgroupOf (lcs G 1)).map
         (ZG ((lcs G 2).subgroupOf (lcs G 1))):=by
     refine sup_le ?_ ?_
     · rw[ZE]
       rintro _ ⟨q,rfl⟩
       obtain ⟨a,rfl⟩:=YP ((lcs G 2).subgroupOf (lcs G 1)) q
       exact Zp.mpr ⟨a^p,l8 a,map_pow _ a p⟩
     · rw [Wa,YC]
       intro q1 _ q2 _
       obtain ⟨a,rfl⟩:=YP ((lcs G 2).subgroupOf (lcs G 1)) q1
       obtain ⟨b,rfl⟩:=YP ((lcs G 2).subgroupOf (lcs G 1)) q2
       refine Zp.mpr ⟨⁅a,b⁆,?_,Yd _ a b⟩
       exact lX
         (Zv (ZQ a) (ZQ b))
   refine (Subgroup.comap_mono h1).trans ?_
   rw[UN,Yc]
   exact sup_le YI hKN
 · intro a ha
   rw[ZU]at ha
   have h2:pN p G≤((bZ p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))).comap
       (ZG ((lcs G 2).subgroupOf (lcs G 1)))).map (lcs G 1).subtype:=by
    refine sup_le ?_ ?_
    · intro n hn
      have hn1:n∈lcs G 1:=a9 (by norm_num) hn
      refine Zp.mpr ⟨⟨n,hn1⟩,?_,rfl⟩
      rw[Zd]
      have e:ZG ((lcs G 2).subgroupOf (lcs G 1)) ⟨n,hn1⟩=1:=by
       rw[Yh,Yb,ZU]
       exact hn
      rw[e]
      exact Ym _
    · rw[ZE]
      rintro _ ⟨g,rfl⟩
      refine Zp.mpr ⟨g^p,?_,map_pow (lcs G 1).subtype g p⟩
      rw[Zd,map_pow]
      exact f8 p _
   obtain ⟨b,hb,hba⟩:=Zp.mp (h2 ha)
   have e:b=a:=Zn hba
   rw[← e]
   exact hb
lemma nU (hG:IsPGroup p G):
    ZP (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))=r2 p G:=by
 have hQ:IsPGroup p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1)):=
   (hG.to_subgroup (lcs G 1)).to_quotient _
 have h1:(bZ p (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))).index =
     p^ZP (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1)):= oT hQ
 have h2:((pN p G).subgroupOf (lcs G 1)).index =p^r2 p G:=by
  rw[← zj,abN]
 rw [← Dk,Ww _
   (YP _),h1]at h2
 exact Zj hp.out.two_le h2
lemma abn (hG:IsPGroup p G):lcs G 1≤frattini G:=by
 rw[eD hG, ← dG (G:=G)]
 exact YA
lemma O9 (hG:IsPGroup p G) (H:Subgroup G):
    lcs G 1≤⁅H,H⁆⊔pN p G↔⁅H,H⁆⊔lcs G 2=lcs G 1:=by
 have Nu:⁅H,H⁆≤lcs G 1:=XK le_top le_top
 have h21:lcs G 2≤lcs G 1:=a9 (by norm_num)
 constructor
 · intro h
   refine le_antisymm (sup_le Nu h21) ?_
   have hP:IsPGroup p (lcs G 1):=hG.to_subgroup (lcs G 1)
   have hS:lcs G 1≤((⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1)⊔
       frattini (lcs G 1)).map (lcs G 1).subtype:=by
    rw[eD hP]
    refine h.trans (sup_le ?_ (sup_le ?_ ?_))
    · intro x hx
      refine Zp.mpr ⟨⟨x,Nu hx⟩,ZL ?_,rfl⟩
      rw[ZU]
      exact ZL hx
    · intro x hx
      refine Zp.mpr ⟨⟨x,h21 hx⟩,ZL ?_,rfl⟩
      rw[ZU]
      exact ZO hx
    · rw [ZE]
      rintro _ ⟨g,rfl⟩
      exact Zp.mpr ⟨g^p,ZO (f8 p g),
        map_pow (lcs G 1).subtype g p⟩
   have hL:(⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1)⊔frattini (lcs G 1)=⊤:=by
    rw[Yn]
    intro a _
    obtain ⟨b,hb,hba⟩:=Zp.mp (hS a.2)
    have e:b=a:=Zn hba
    rw[← e]
    exact hb
   have hLt:(⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1)=⊤:=by
    have h3:=e8
      (s :=(((⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1):Subgroup (lcs G 1)):
        Set (lcs G 1))) (by rw[Uv]; exact hL)
    rwa[Uv]at h3
   intro x hx
   have cO:(⟨x,hx⟩:lcs G 1)∈(⁅H,H⁆⊔lcs G 2).subgroupOf (lcs G 1):=by
    rw[hLt]
    exact ZQ _
   exact ZU.mp cO
 · intro h
   calc lcs G 1=⁅H,H⁆⊔lcs G 2:=h.symm
     _≤⁅H,H⁆⊔pN p G:=UO (dQ p) _
lemma En (T:Finset G):∃ x:ℕ→G,x '' ZI T.card=(T:Set G):=by
 refine ⟨fun i=>if h:i<T.card then ((T.equivFin.symm ⟨i,h⟩:T):G) else 1,?_⟩
 ext y
 constructor
 · rintro ⟨i,hi,rfl⟩
   have gJ:i<T.card:=hi
   dsimp only
   rw[dif_pos gJ]
   exact (T.equivFin.symm ⟨i,gJ⟩).2
 · intro hy
   have hj:=(T.equivFin ⟨y,hy⟩).2
   refine ⟨(T.equivFin ⟨y,hy⟩:ℕ),hj,?_⟩
   dsimp only
   rw[dif_pos hj,Fin.eta,UZ]
lemma nV (H:Subgroup G):
    ∃ x:ℕ→G,ZA (x '' ZI (ZP H))=H:=by
 classical
 obtain ⟨T,J4,hTg⟩:=Sj H
 have cZ:(T.image Y0).card=ZP H:=by
  rw[XM T Subtype.val_injective,J4]
 obtain ⟨x,hx⟩:=En (T.image Y0)
 refine ⟨x,?_⟩
 rw[← cZ,hx]
 apply le_antisymm
 · rw[ZE]
   intro y hy
   obtain ⟨z, -,rfl⟩:=X8.mp hy
   exact z.2
 · intro h hh
   have h1:ZA (T:Set H)≤
       (ZA ((T.image Y0:Finset G):Set G)).comap H.subtype:=by
    rw[ZE]
    intro z hz
    exact ZD (Yt.mpr (UF Y0 hz))
   have h2:(⟨h,hh⟩:H)∈ZA (T:Set H):=by
    rw[hTg]
    exact ZQ _
   exact h1 h2
lemma wJ (v:ℕ→G) (t:ℕ):
    ZP (ZA (v '' ZI t))≤t:=by
 classical
 have e:v '' ZI t=(((ZT t).image v:Finset G):Set G):=by
  rw[SJ,Finset.coe_range]
 rw[R6 (congrArg ZA e)]
 exact (Subgroup.rank_closure_finset_le_card _).trans
   (Uz.trans (Xp t).le)
noncomputable def s1 (p:ℕ) (G:Type u) [Group G]:ℕ:=Yf p (lcs G 1).index
noncomputable def kH (p:ℕ) (G:Type u) [Group G] [Finite G]:ℕ:=
  s1 p G - ZP G
lemma o9 (hG:IsPGroup p G):(lcs G 1).index =p^s1 p G:=by
 obtain ⟨n,hn⟩:=IsPGroup.iff_card.mp hG
 have hd:(lcs G 1).index∣p^n:=by
  rw[← hn]
  exact Subgroup.index_dvd_card (lcs G 1)
 obtain ⟨k, -,hk⟩:=(Yr hp.out).mp hd
 rw[s1,hk,Nat.log_pow hp.out.one_lt]
lemma aaU (hG:IsPGroup p G):ZP G≤ s1 p G:=by
 have hd:(frattini G).index∣(lcs G 1).index:=Subgroup.index_dvd_of_le (abn hG)
 have hi:(frattini G).index =p^ZP G:=lK hG
 rw[hi,o9 hG]at hd
 exact g8 hp.out.two_le
   (Nat.le_of_dvd (Xl (S8 _ hp.out.ne_zero)) hd)
lemma qw (hG:IsPGroup p G):
    (lcs G 1).index =p^(ZP G+kH p G):=by
 rw[o9 hG,kH,VN (aaU hG)]
end Frame
end OMA.SimsLite
namespace OMA.SimsLite.Alt2
open Module
universe u
section Bridge
variable {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Group G]
def Qe (H:Subgroup G):AddSubgroup (Additive (VQ p G)) where
  carrier :={x | ∃ h∈H,ZC (b9 p G h)=x}
  add_mem':=by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a*b,H.mul_mem ha hb,by rw[YN]; rfl⟩
  zero_mem':=⟨1,H.one_mem,by rw[WO]; rfl⟩
  neg_mem':=by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a⁻¹,H.inv_mem ha,by rw[WA]; rfl⟩
def abF (K:Subgroup G):AddSubgroup (Additive (WQ p G)) where
  carrier :={w | ∃ a:lcs G 1,(a:G)∈K∧ZC (jF p G a)=w}
  add_mem':=by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a*b,K.mul_mem ha hb,by rw[YN]; rfl⟩
  zero_mem':=⟨1,K.one_mem,by rw[WO]; rfl⟩
  neg_mem':=by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a⁻¹,K.inv_mem ha,by rw[WA]; rfl⟩
def aax (U:Submodule (ZMod p) (Additive (VQ p G))):Subgroup G where
  carrier :={g | ZC (b9 p G g)∈U}
  mul_mem':=by
    intro a b ha hb
    show ZC (b9 p G (a*b))∈U
    rw[YN]
    exact U.add_mem ha hb
  one_mem':=by
    show ZC (b9 p G 1)∈U
    rw[WO]
    exact U.zero_mem
  inv_mem':=by
    intro a ha
    show ZC (b9 p G a⁻¹)∈U
    rw[WA]
    exact U.neg_mem ha
def ae_ (S:Submodule (ZMod p) (Additive (WQ p G))):Subgroup G where
  carrier :={g | ∃ hg:g∈lcs G 1,ZC (jF p G ⟨g,hg⟩)∈S}
  mul_mem':=by
    rintro a b ⟨ha,hSa⟩ ⟨hb,hSb⟩
    refine ⟨(lcs G 1).mul_mem ha hb,?_⟩
    show ZC (jF p G (⟨a,ha⟩*⟨b,hb⟩))∈S
    rw[YN]
    exact S.add_mem hSa hSb
  one_mem':=by
    refine ⟨(lcs G 1).one_mem,?_⟩
    show ZC (jF p G 1)∈S
    rw[WO]
    exact S.zero_mem
  inv_mem':=by
    rintro a ⟨ha,hSa⟩
    refine ⟨(lcs G 1).inv_mem ha,?_⟩
    show ZC (jF p G (⟨a,ha⟩⁻¹))∈S
    rw[WA]
    exact S.neg_mem hSa
lemma yZ {k:ℕ} (u:Fin k→G)
    (dC:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
      lcs G 2):
    jz (cD (p:=p) (G:=G))
      (ZS (ZMod p) (ZF (fun i=>ZC (b9 p G (u i))))):=by
  set U:=ZS (ZMod p) (ZF (fun i=>ZC (b9 p G (u i))))
  set S:=ZS (ZMod p) {w | ∃ x∈U,∃ y∈U,w= cD (p:=p) (G:=G) x y}
  have hHU:ZA (ZF u)≤aax U:=by
   rw[ZE]
   rintro _ ⟨i,rfl⟩
   exact Z3 ⟨i,rfl⟩
  have cT:⁅ZA (ZF u),ZA (ZF u)⁆⊔lcs G 2≤
      ae_ S:=by
   refine sup_le ?_ ?_
   · rw [YC]
     intro g hg h hh
     refine ⟨cI g h,?_⟩
     show ZC (jF p G (cw g h))∈S
     rw[← t6]
     exact Z3 ⟨ZC (b9 p G g),hHU hg,
       ZC (b9 p G h),hHU hh,rfl⟩
   · intro g hg
     have hg1:g∈lcs G 1:=(dQ p).trans (j9 p) hg
     refine ⟨hg1,?_⟩
     rw[qu (a:=⟨g,hg1⟩) (dQ p hg)]
     exact S.zero_mem
  show S=⊤
  rw[Yn]
  intro w _
  obtain ⟨a,ha⟩:=lZ (p:=p) (G:=G) (ZK w)
  obtain ⟨h,hS⟩:= cT (dC a.2)
  have e:w=ZC (jF p G a):=by
   rw[ha]
   rfl
  rw[e]
  exact hS
lemma zR [Finite G] (hG:IsPGroup p G) {d:ℕ}
    (v:Fin d→ Additive (VQ p G))
    (hU:jz (cD (p:=p) (G:=G)) (ZS (ZMod p) (ZF v))):
    b8 G≤d:=by
 set U:=ZS (ZMod p) (ZF v)
 set x:Fin d→G:= fun i=>oP (ZK (v i))
 set H:=ZA (ZF x)
 set K:=⁅H,H⁆⊔pN p G
 have hUP:U≤Tw p (Qe (p:=p) H):=by
  rw[YJ]
  rintro _ ⟨i,rfl⟩
  refine ⟨x i,ZD ⟨i,rfl⟩,?_⟩
  show ZC (b9 p G (oP (ZK (v i))))=v i
  rw[zz]
  rfl
 have hT:(⊤:Submodule (ZMod p) (Additive (WQ p G)))≤
     Tw p (abF (p:=p) K):=by
  unfold jz at hU
  rw[← hU,YJ]
  rintro _ ⟨a,ha,b,hb,rfl⟩
  have vY:a∈Qe (p:=p) H:=hUP ha
  have JR:b∈Qe (p:=p) H:=hUP hb
  obtain ⟨g,hg,rfl⟩:=vY
  obtain ⟨h,hh,rfl⟩:=JR
  exact ⟨cw g h,ZL (Zv hg hh),
    (t6 g h).symm⟩
 have dC:lcs G 1≤K:=by
  intro g hg
  have hw:ZC (jF p G ⟨g,hg⟩)∈abF (p:=p) K:=
    hT XE
  obtain ⟨a,haK,heq⟩:=hw
  have afu:jF p G a=jF p G ⟨g,hg⟩:= congrArg ZK heq
  have hk:(⟨g,hg⟩*a⁻¹:lcs G 1)∈(jF p G).ker :=by
   rw[Zm,YN,WA, ← afu,mul_inv_cancel]
  rw[Ew,ZU]at hk
  have k4:g*(a:G)⁻¹∈pN p G:=hk
  have e:g=g*(a:G)⁻¹*a:=by group
  rw[e]
  exact K.mul_mem (ZO k4) haK
 apply Wi
 exact ⟨x,((O9 hG H).1 dC).ge⟩
lemma tZ:jz (cD (p:=p) (G:=G)) ⊤:=by
 have e :ZF (fun vw:Additive (VQ p G)×Additive (VQ p G)=>cD vw.1 vw.2)=
     {w | ∃ x∈(⊤:Submodule (ZMod p) (Additive (VQ p G))),
       ∃ y∈(⊤:Submodule (ZMod p) (Additive (VQ p G))),w= cD (p:=p) (G:=G) x y}:=by
   ext w
   constructor
   · rintro ⟨⟨x,y⟩,rfl⟩
     exact ⟨x,XE,y,XE,rfl⟩
   · rintro ⟨x, -,y, -,rfl⟩
     exact ⟨(x,y),rfl⟩
 have h:=Q3 (p:=p) (G:=G)
 rw[e]at h
 exact h
lemma K6 [Finite G] (U:Submodule (ZMod p) (Additive (VQ p G))):
    ∃ v:Fin (finrank (ZMod p) U)→ Additive (VQ p G),ZS (ZMod p) (ZF v)=U:=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Finite U:=inferInstance
 have:Yv (ZMod p) U:=inferInstance
 let B:=WZ (ZMod p) U rfl
 refine ⟨fun i=> (B i:Additive (VQ p G)),?_⟩
 have h:= congrArg (OH U.subtype) B.span_eq
 rw[R5,SZ, ← Wh]at h
 exact h
lemma w5 [Finite G] (hG:IsPGroup p G):
    zg (cD (p:=p) (G:=G))=b8 G:=by
 apply le_antisymm
 · have d6:{k | ∃ u:Fin k→G,
       lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
         lcs G 2}.Nonempty:=by
     let e:Fin (ZB G)→G:=(WI G).symm
     have he:ZF e=W5:=TK _
     refine ⟨ZB G,e,?_⟩
     rw[he,WJ]
     exact Wq
   obtain ⟨u,hu⟩:=Wt d6
   have hg:=yZ (p:=p) u hu
   have h1:zg (cD (p:=p) (G:=G))≤finrank (ZMod p)
       (ZS (ZMod p) (ZF (fun i=>ZC (b9 p G (u i))))):=
     Wi ⟨_,rfl,hg⟩
   have h2:finrank (ZMod p)
       (ZS (ZMod p) (ZF (fun i=>ZC (b9 p G (u i)))))≤
       Zy (Fin (b8 G)):=
     finrank_range_le_card (fun i=>ZC (b9 p G (u i)))
   rw[Z4]at h2
   exact h1.trans h2
 · have qA:jz (cD (p:=p) (G:=G)) ⊤:=tZ
   have d6:{d | ∃ U:Submodule (ZMod p) (Additive (VQ p G)),finrank (ZMod p) U=d∧
       jz (cD (p:=p) (G:=G)) U}.Nonempty:=⟨_,⊤,rfl,qA⟩
   obtain ⟨U,hU,hg⟩:=Wt d6
   obtain ⟨v,hv⟩:=K6 (p:=p) U
   rw[← hv]at hg
   have:=zR hG v hg
   exact this.trans hU.le
lemma s4 [Finite G] (hG:IsPGroup p G) {r1 r2:ℕ}
    (bV:Basis (Fin r1) (ZMod p) (Additive (VQ p G)))
    (bW:Basis (Fin r2) (ZMod p) (Additive (WQ p G))):
    (∀ k,kO (g5 (cD (p:=p) (G:=G)) bV bW k))∧
      gY (g5 (cD (p:=p) (G:=G)) bV bW) ⊤∧
      kR (g5 (cD (p:=p) (G:=G)) bV bW)=b8 G:=by
 refine ⟨LD _ (fun x =>FK (p:=p) (G:=G) x) bV bW,?_,?_⟩
 · rw[x6]
   exact tZ
 · rw[Ky,w5 hG]
lemma Bb [Finite G] (hG:IsPGroup p G):
    ∃ β:Fin (r2 p G)→Matrix (Fin (ZP G)) (Fin (ZP G)) (ZMod p),
      (∀ k,kO (β k))∧gY β ⊤∧kR β=b8 G:=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yv (ZMod p) (Additive (VQ p G)):=inferInstance
 have:Finite (WQ p G):=Zl _ lZ
 have:Finite (Additive (WQ p G)):=inferInstance
 have:Yv (ZMod p) (Additive (WQ p G)):=inferInstance
 let bV:=WZ (ZMod p) (Additive (VQ p G)) (Mm (p:=p) (G:=G) hG)
 let bW:=WZ (ZMod p) (Additive (WQ p G)) (rfl:finrank (ZMod p)
   (Additive (WQ p G))=r2 p G)
 exact ⟨_,s4 hG bV bW⟩
lemma Je [Finite G] (hG:IsPGroup p G):
    b8 G≤ r2 p G+1∧r2 p G≤(b8 G).choose 2∧b8 G≤ZP G:=by
 obtain ⟨β,hA,hg,hs⟩:=Bb hG
 refine ⟨?_,?_,?_⟩
 · rw[← hs]
   exact Lv β hg
 · rw[← hs]
   exact A5 β hA hg
 · rw[← hs]
   exact aac β hg
end Bridge
end OMA.SimsLite.Alt2
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section BrCount
lemma JG {α β:Type*} [Finite β] (S:Set α) (f:α→β) (M:ℕ)
    (hM:∀ b,(S∩f ⁻¹' {b}).ncard≤M):S.ncard≤ZB β *M:=by
 classical
 have:=SD β
 rcases S.finite_or_infinite with hS | hS
 · rw [Set.ncard_eq_toFinset_card S hS,
     W9 (f:= f) (t:=Zb) (by intro x _; simp)]
   calc ∑ b : β,(hS.toFinset.filter (fun a=>f a=b)).card≤∑ _b:β,M:=by
         refine YS fun b _=>?_
         have h1:((hS.toFinset.filter (fun a=>f a=b):Finset α):Set α)=
             S∩f ⁻¹' {b}:=by
           ext a
           simp
         rw[← Xy,h1]
         exact hM b
     _=ZB β *M:=by simp
 · rw[hS.ncard]
   exact Z5 _
lemma j8 {α β:Type*} (S:Set α) (f:α→β) (M:ℕ)
    (hM:∀ b,(S∩f ⁻¹' {b}).ncard≤M):S.ncard≤(f '' S).ncard*M:=by
 classical
 rcases S.finite_or_infinite with hS | hS
 · rw [Set.ncard_eq_toFinset_card S hS,Finset.card_eq_sum_card_image f hS.toFinset]
   have r9:(f '' S).ncard=(hS.toFinset.image f).card:=by
    rw[← Xy,SJ,Set.Finite.coe_toFinset]
   rw[r9]
   calc ∑ b ∈ hS.toFinset.image f,(hS.toFinset.filter (fun a=>f a=b)).card
       ≤ ∑ _b ∈hS.toFinset.image f,M:=by
         refine YS fun b _=>?_
         have h1:((hS.toFinset.filter (fun a=>f a=b):Finset α):Set α)=
             S∩f ⁻¹' {b}:=by
           ext a
           simp
         rw[← Xy,h1]
         exact hM b
     _=(hS.toFinset.image f).card*M:=by simp
 · rw[hS.ncard]
   exact Z5 _
lemma jo {α β:Type*} [Finite β] (S:Set α) (f:α→β)
    (hf:WT f S):S.ncard≤ZB β:=by
 have h:=YL (t:=(W5:Set β)) f
   (fun _ _=>PZ _) hf
 rwa[Set.ncard_univ]at h
lemma i8 {p a b:ℕ} (hp:1<p) (h:p^a≤p^b):a≤b:=by
 by_contra hc
 push_neg at hc
 have h1:p^(b+1)≤p^a:=Zk (by omega) hc
 have h2:0<p^b:=Xl (S8 _ (by omega))
 rw[Xq]at h1
 nlinarith
lemma vV {p n a c:ℕ} (hp:p.Prime) (ha:a∣p^n) (hc:c∣p^n)
    (hac:a∣c) (d6:a≠c):p*a≤ c:=by
 obtain ⟨i, -,rfl⟩:=(Yr hp).1 ha
 obtain ⟨j, -,rfl⟩:=(Yr hp).1 hc
 have hij:i≤j:=(WS hp.one_lt).1 hac
 have abe:i≠j:= fun h=>d6 (by rw[h])
 rw[← Vh]
 exact Zk hp.pos (by omega)
lemma LG {M N:Type*} [Group M] [Group N] [Finite M] {p s b:ℕ} (hp:p.Prime)
    (f:M→*N) (hM:ZB M=p^s) (hb:p^b≤ZB f.range):
    ZB f.ker≤p^(s - b):=by
 have h1:ZB f.ker*ZB f.range=p^s:=by
  have e:=Z9 (QuotientGroup.quotientKerEquivRange f).toEquiv
  rw[← e, ← hM]
  exact Zq f.ker
 obtain ⟨k, -,hk⟩:=(Yr hp).1 (⟨_,h1.symm⟩:ZB f.ker∣p^s)
 obtain ⟨j, -,hj⟩:=(Yr hp).1
   (⟨ZB f.ker,by rw[mul_comm]; exact h1.symm⟩:ZB f.range∣p^s)
 rw[hk,hj, ← XI]at h1
 have hkj:k+j=s:=Zj hp.two_le h1
 rw[hj]at hb
 have hbj:b≤j:=i8 hp.one_lt hb
 rw[hk]
 exact Zk hp.pos (by omega)
end BrCount
section BrSub
variable {L:Type*} [CommGroup L]
lemma tq [Finite L] (H K:Subgroup L):
    ZB ↥(H⊔K)≤ZB H*ZB K:=by
 rw[← W2]
 refine YV
   (fun q:H×K=> (⟨(q.1:L)*q.2,VR q.1.2 q.2.2⟩:↥(H⊔K))) ?_
 rintro ⟨x,hx⟩
 obtain ⟨y,hy,z,hz,rfl⟩:=Pt.mp hx
 exact ⟨(⟨y,hy⟩,⟨z,hz⟩),rfl⟩
end BrSub
section BrSubCount
lemma pL {L:Type*} [Group L] [Finite L]:
    {H:Subgroup L | ZB H=1}.ncard≤1:=by
  have gX:{H:Subgroup L | ZB H=1}⊆{⊥}:=by
    intro H hH
    exact Subgroup.eq_bot_of_card_eq H hH
  calc _≤({⊥}:Set (Subgroup L)).ncard:=YW gX (Set.finite_singleton _)
    _=1:=Set.ncard_singleton _
lemma pQ {L:Type*} [Group L] [Finite L] {p e b:ℕ} (hp:p.Prime)
    (hL:ZB L=p^e) (hb:e<b):{H:Subgroup L | ZB H=p^b}.ncard=0:=by
  have he:{H:Subgroup L | ZB H=p^b}= ∅ :=by
    ext H
    simp only[UU,UR,iff_false]
    intro hH
    have h:=YH H
    rw[hH,hL]at h
    have:=(WS hp.one_lt).1 h
    omega
  rw[he,Y8]
lemma Cd {p:ℕ} (hp:p.Prime) (e:ℕ):
    ∀ (L:Type u) [CommGroup L] [Finite L],ZB L=p^e→∀ b:ℕ,
      {H:Subgroup L | ZB H=p^b}.ncard≤p^(b*(e+1 - b)):=by
  haveI:=Fact.mk hp
  induction e with
  | zero=>
    intro L _ _ hL b
    rcases Yl b with rfl | hb
    · simpa using pL (L:=L)
    · rw[pQ hp hL hb]
      exact Z5 _
  | succ e ih=>
    intro L _ _ hL b
    rcases Yl b with rfl | F3
    · simpa using pL (L:=L)
    rcases Xc (e+1) b with hbe | hbe
    · rw[pQ hp hL hbe]
      exact Z5 _
    obtain ⟨c,rfl⟩:∃ c,b= c+1:=⟨b - 1,by omega⟩
    obtain ⟨d,rfl⟩:∃ d,e= c+d:=⟨e - c,by omega⟩
    classical
    haveI:Finite (Subgroup L):=
      YM (fun H:Subgroup L=> (H:Set L)) WR
    obtain ⟨M,hM⟩:=Sylow.exists_subgroup_card_pow_prime p
      (show p^(c+d)∣ZB L by rw[hL]; exact pow_dvd_pow p (Xd _))
    haveI:Finite (Subgroup M):=
      YM (fun H:Subgroup M=> (H:Set M)) WR
    have hMi:M.index =p:=by
     have h:=Zq M
     rw[hM,hL,Xq]at h
     exact Xr (Y7 hp.pos _) h
    have aeg:M≠⊤:=by
     intro h
     rw[h,Subgroup.index_top]at hMi
     exact hp.one_lt.ne hMi
    obtain ⟨t,htM⟩:∃ t,t∉M:=by
     by_contra d6
     push_neg at d6
     exact aeg (Yn.2 fun x _=>d6 x)
    set S1:={H:Subgroup L | ZB H=p^(c+1)∧H≤M} with NR
    set S2:={H:Subgroup L | ZB H=p^(c+1)∧¬ H≤M} with NV
    have oL:{H:Subgroup L | ZB H=p^(c+1)}=S1∪S2:=by
      ext H
      simp only[NR,NV,Set.mem_union,UU]
      tauto
    have h1:S1.ncard≤p^((c+1)*(c+d+1 - (c+1))):=by
     refine Wz ?_ (ih M hM (c+1))
     refine YL (fun H=>H.subgroupOf M) ?_ ?_ (Zr _)
     · rintro H ⟨hH,N9⟩
       show ZB (H.subgroupOf M)=p^(c+1)
       rw[← hH]
       exact Z9 (XQ N9).toEquiv
     · rintro H ⟨-,N9⟩ H' ⟨-,afs⟩ he
       have:=RB.1 he
       rwa[inf_of_le_left N9,inf_of_le_left afs]at this
    have aaj:∀ H∈S2,ZB ↥(M⊓H)=p^c:=by
     rintro H ⟨hH,N9⟩
     have wO:M.relIndex H∣p:=hMi▸Subgroup.relIndex_dvd_index_of_normal (H:=M) (K:=H)
     have d6:M.relIndex H≠1:= fun h1=>N9 (Subgroup.relIndex_eq_one.1 h1)
     have nW:M.relIndex H=p:=((Nat.dvd_prime hp).1 wO).resolve_left d6
     have l7:=Zq (M⊓H)
     have vP:=SP (inf_le_right:M⊓H≤H)
     rw[Subgroup.inf_relIndex_right (H:=M) (K:=H),nW]at vP
     have hc3:=Zq H
     rw[hH]at hc3
     rw[← vP,hL]at l7
     have hi:H.index≠0:=TZ
     have e1:(ZB ↥(M⊓H)*p)*H.index =(p^c*p)*H.index:=by
      rw[← Xq,hc3,hL, ← l7]
      ring
     have e2:=YF (Xl hi) e1
     exact YF hp.pos e2
    have nZ:∀ H∈S2,∃ y,y∈H∧t⁻¹*y∈M:=by
     rintro H ⟨hH,N9⟩
     have cT:M≤H⊔M:=YA
     have d6:M≠H⊔M:= fun h=>N9 (Wq.trans h.symm.le)
     have aeF:ZB M≠ZB ↥(H⊔M):= fun h=>
       d6 (YZ cT h.symm.le)
     have hp1:=vV hp (n:= c+d+1)
       (by rw[← hL]; exact YH _)
       (by rw[← hL]; exact YH _) (W0 cT) aeF
     have qA:H⊔M=⊤:=by
      refine YZ le_top ?_
      rw[Yq,hL,Xq, ← hM,mul_comm]
      exact hp1
     have ht:t∈H⊔M:=by
      rw[qA]
      exact ZQ t
     obtain ⟨y,hy,z,hz,hyz⟩:=Pt.1 ht
     refine ⟨y,hy,?_⟩
     have e:t⁻¹*y=z⁻¹:=by
      rw[← hyz]
      group
     rw[e]
     exact inv_mem hz
    let ch:Subgroup L→ L:= fun H=>PH (fun y=>y∈H∧t⁻¹*y∈M)
    have hch:∀ H∈S2,ch H∈H∧t⁻¹*ch H∈M:= fun H hH=>
      RD (nZ H hH)
    let f:Subgroup L→ Subgroup M:= fun H=> (M⊓H).subgroupOf M
    have oC :∀ a:Subgroup M,(S2∩f ⁻¹' {a}).ncard≤p^d:=by
     intro a
     rcases (S2∩f ⁻¹' {a}).eq_empty_or_nonempty with he | ⟨H0,hH0,afc⟩
     · rw[he,Y8]
       exact Z5 _
     obtain ⟨K,hK⟩:∃ K:Subgroup L,K=M⊓H0:=⟨_,rfl⟩
     have hKc:ZB K=p^c:=by
      rw[hK]
      exact aaj H0 hH0
     have hKM:K≤M:=by
      rw[hK]
      exact inf_le_left
     have hfK:∀ H∈S2∩f ⁻¹' {a},M⊓H=K:=by
      rintro H ⟨-,hHa⟩
      have e:f H= f H0:=(show f H=a from hHa).trans (show f H0=a from afc).symm
      have e2:=RB.1 e
      rw[inf_of_le_left inf_le_left,inf_of_le_left inf_le_left]at e2
      rw[hK]
      exact e2
     have Qy:ZB ↥(M.map (ZG K))=p^d:=by
      have e:=Subgroup.relIndex_ker (K:=M) (f:=ZG K)
      rw[Yc]at e
      have vP:=SP hKM
      rw[e,hMi]at vP
      have l7:=Zq K
      rw[hKc, ← vP,hL]at l7
      have h3:p^c*(ZB ↥(M.map (ZG K))*p)=p^c*(p^d*p):=by
       rw[l7]
       ring
      exact YF hp.pos (Xr (Y7 hp.pos c) h3)
     let Φ:Subgroup L→ L⧸K:= fun H=> ((t⁻¹*ch H:L):L⧸K)
     have oR:∀ H∈S2∩f ⁻¹' {a},
         Φ H∈((M.map (ZG K):Subgroup (L⧸K)):Set (L⧸K)):=by
      intro H hH
      exact Zp.2 ⟨t⁻¹*ch H,(hch H hH.1).2,rfl⟩
     have eW:WT Φ (S2∩f ⁻¹' {a}):=by
      intro H hH H' hH' hΦ
      obtain ⟨hy1, -⟩:=hch H hH.1
      obtain ⟨afn,afk⟩:=hch H' hH'.1
      have adO:ZB H=p^(c+1):=hH.1.1
      have aak:ZB H'=p^(c+1):=hH'.1.1
      have hKH:K≤H:=by
       rw[← hfK H hH]
       exact inf_le_right
      have afr :K≤H':=by
       rw[← hfK H' hH']
       exact inf_le_right
      have hq:(ch H)⁻¹*ch H'∈K:=by
       have h0:=W6.1 hΦ
       have e:(t⁻¹*ch H)⁻¹*(t⁻¹*ch H')=(ch H)⁻¹*ch H':=by group
       rwa[e]at h0
      have hcH:ch H'∈H:=by
       have e:ch H'= ch H*((ch H)⁻¹*ch H'):=by group
       rw[e]
       exact mul_mem hy1 (hKH hq)
      have ad7:ch H'∉K:=by
       intro hc
       have hcM:ch H'∈M:=hKM hc
       apply htM
       have e:t= ch H'*(t⁻¹*ch H')⁻¹:=by group
       rw[e]
       exact mul_mem hcM (inv_mem afk)
      obtain ⟨J,hJ⟩:∃ J:Subgroup L,J=K⊔YY (ch H'):=⟨_,rfl⟩
      have hJH:J≤H:=by
       rw[hJ]
       exact sup_le hKH (Uw.2 hcH)
      have aew:J≤H':=by
       rw[hJ]
       exact sup_le afr (Uw.2 afn)
      have hKJ:K≤J:=by
       rw[hJ]
       exact Wq
      have aeU:ZB K≠ZB J:=by
       intro h
       have h':=YZ hKJ h.symm.le
       apply ad7
       rw[h',hJ]
       exact ZO (Xn _)
      have hpJ:=vV hp (n:= c+d+1)
        (by rw[← hL]; exact YH _)
        (by rw[← hL]; exact YH _) (W0 hKJ) aeU
      have aey:J=H':=by
       refine YZ aew ?_
       rw[aak,Xq, ← hKc,mul_comm]
       exact hpJ
      have afB:H'≤H:=by
       rw[← aey]
       exact hJH
      exact (YZ afB (by rw[adO,aak])).symm
     calc (S2∩f ⁻¹' {a}).ncard
         ≤ ((M.map (ZG K):Subgroup (L⧸K)):Set (L⧸K)).ncard:=
           YL Φ oR eW (Zr _)
       _=p^d:=by rw[← WB]; exact Qy
    have r9:(f '' S2).ncard≤p^(c*(c+d+1 - c)):=by
     refine Wz (YW ?_ (Zr _)) (ih M hM c)
     rintro _ ⟨H,hH,rfl⟩
     show ZB ((M⊓H).subgroupOf M)=p^c
     rw[← aaj H hH]
     exact Z9 (XQ inf_le_left).toEquiv
    have h2:S2.ncard≤(f '' S2).ncard*p^d:=j8 S2 f _ oC
    have e1:c+d+1 - (c+1)=d:=by omega
    have e2:c+d+1 - c=d+1:=by omega
    have e3:c+d+1+1 - (c+1)=d+1:=by omega
    rw[e1]at h1
    rw[e2]at r9
    rw[e3,oL]
    calc (S1 ∪S2).ncard≤S1.ncard+S2.ncard:=SF _ _
      _ ≤ p^((c+1)*d)+p^(c*(d+1))*p^d:=
          Nat.add_le_add h1 (h2.trans (Za _ r9))
      _ ≤ p ^(c*d+ c+d)+p^(c*d+ c+d):=by
          refine Nat.add_le_add (Zk hp.pos ?_) (VG ?_)
          · rw[add_mul,Ws]
            omega
          · rw[← XI]
            congr 1<;>ring
      _=2*p^(c*d+ c+d):=by ring
      _≤p*p^(c*d+ c+d):=Za _ hp.two_le
      _ = p^((c+1)*(d+1)):=by
          rw[← Vh]
          congr 1
          ring
end BrSubCount
section BrProp42
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
lemma Dz {X:Type*} [Finite X] (T:Set X) (x0:X) (kV:x0∈T) (s:ℕ):
    {κ:Fin s→X | ∀ k,κ k∈T}.ncard≤T.ncard^s:=by
  classical
  let F:(Fin s→X)→(Fin s→T):= fun κ k=>if h:κ k∈T then ⟨κ k,h⟩ else ⟨x0,kV⟩
  have eW:WT F {κ:Fin s→X | ∀ k,κ k∈T}:=by
    intro κ hκ κ' hκ' he
    funext k
    have CY:κ k∈T:=hκ k
    have hk2:κ' k∈T:=hκ' k
    have e:= congrArg Y0 (congrFun he k)
    have e1:((F κ k:T):X)=κ k:=by
     show ((if h:κ k∈T then (⟨κ k,h⟩:T) else ⟨x0,kV⟩:T):X)=κ k
     rw[dif_pos CY]
    have e2:((F κ' k:T):X)=κ' k:=by
     show ((if h:κ' k∈T then (⟨κ' k,h⟩:T) else ⟨x0,kV⟩:T):X)=κ' k
     rw[dif_pos hk2]
    rw[← e1, ← e2]
    exact e
  calc _≤ZB (Fin s→T):=jo _ F eW
    _=T.ncard^s:=by rw[Xz,Xx,WB]
lemma AN [Finite L2] [Finite L3] {p s3 n b:ℕ} (hp:p.Prime)
    (jU:ZB L3=p^s3) (hb:b≤ s3) (y:Fin n→ L2)
    (hy:ZA (ZF y)=⊤):
    {φ:L2→*L3 | ZB φ.range≤p^b}.ncard≤p^(b*(n+s3+1 - b)):=by
  classical
  haveI:=Fact.mk hp
  haveI:Finite (Subgroup L3):=
    YM (fun H:Subgroup L3=> (H:Set L3)) WR
  set S:={φ:L2→*L3 | ZB φ.range≤p^b} with aaK
  have hext:∀ φ∈S,∃ K:Subgroup L3,ZB K=p^b∧φ.range≤K:=by
   intro φ hφ
   have hφ':ZB φ.range≤p^b:=hφ
   obtain ⟨k, -,hk⟩:=(Yr hp).1
     (show ZB φ.range∣p^s3 by rw[← jU]; exact YH _)
   rw[hk]at hφ'
   have hkb:k≤b:=i8 hp.one_lt hφ'
   exact Sylow.exists_subgroup_card_pow_prime_le p
     (show p^b∣ZB L3 by rw[jU]; exact pow_dvd_pow p hb) φ.range hk hkb
  let f:(L2→*L3)→ Subgroup L3:= fun φ=>
    PH (fun K:Subgroup L3=>ZB K=p^b∧φ.range≤K)
  have hf:∀ φ∈S,ZB (f φ)=p^b∧φ.range≤f φ:= fun φ hφ=>
    RD (hext φ hφ)
  have hM:∀ K:Subgroup L3,(S∩f ⁻¹' {K}).ncard≤(p^b)^n:=by
   intro K
   rcases (S∩f ⁻¹' {K}).eq_empty_or_nonempty with he | ⟨φ0,hφ0S,hφ0K⟩
   · rw[he,Y8]
     exact Z5 _
   · have hK:ZB K=p^b:=by
       have h0:=(hf φ0 hφ0S).1
       rwa[show f φ0=K from hφ0K]at h0
     have cO:∀ φ∈S∩f ⁻¹' {K},∀ i,φ (y i)∈K:=by
      rintro φ ⟨hφS,hφK⟩ i
      have hφK':f φ=K:=hφK
      rw[← hφK']
      exact (hf φ hφS).2 ⟨y i,rfl⟩
     let F:(L2→*L3)→(Fin n→K):= fun φ i=>
       if h:φ (y i)∈K then ⟨φ (y i),h⟩ else 1
     have eW:WT F (S∩f ⁻¹' {K}):=by
      intro φ hφ ψ hψ ae1
      apply XZ hy
      rintro _ ⟨i,rfl⟩
      have h1:= congrFun ae1 i
      have h2:((F φ i:K):L3)=φ (y i):=by
       show ((if h:φ (y i)∈K then (⟨φ (y i),h⟩:K) else 1:K):L3)=φ (y i)
       rw[dif_pos (cO φ hφ i)]
      have h3:((F ψ i:K):L3)=ψ (y i):=by
       show ((if h:ψ (y i)∈K then (⟨ψ (y i),h⟩:K) else 1:K):L3)=ψ (y i)
       rw[dif_pos (cO ψ hψ i)]
      rw[← h2, ← h3,h1]
     calc (S∩f ⁻¹' {K}).ncard≤ZB (Fin n→K):=jo _ F eW
       _=ZB K^n:=by rw[Xz,Xx]
       _=(p^b)^n:=by rw[hK]
  have r9:(f '' S).ncard≤p^(b*(s3+1 - b)):=by
   refine Wz (YW ?_ (Zr _)) (Cd hp s3 L3 jU b)
   rintro _ ⟨φ,hφ,rfl⟩
   exact (hf φ hφ).1
  calc S.ncard≤(f '' S).ncard*(p^b)^n:=j8 S f _ hM
    _≤p^(b*(s3+1 - b))*(p^b)^n:=Za _ r9
    _ =p^(b*(n+s3+1 - b)):=by
      rw[← WP, ← XI]
      congr 1
      obtain ⟨d,rfl⟩:∃ d,s3=b+d:=⟨s3 - b,by omega⟩
      rw[show b+d+1 - b=d+1 by omega,show n+(b+d)+1 - b=n+d+1 by omega]
      ring
lemma abu [Finite L2] [Finite L3] {p s3 n b:ℕ} (hp:p.Prime)
    (jU:ZB L3=p^s3) (hb:b≤ s3) (y:Fin n→ L2)
    (hy:ZA (ZF y)=⊤) (s:ℕ):
    {κ :Fin s→(L2→*L3) | ∀ k,ZB (κ k).range≤p^b}.ncard≤
      p^(s*(b*(n+s3+1 - b))):=by
  haveI:Finite (L2→*L3):=
    YM (fun f:L2→*L3=> (f:L2→ L3)) Yx
  have h1:(1:L2→*L3)∈{φ:L2→*L3 | ZB φ.range≤p^b}:=by
    show ZB (1:L2→*L3).range≤p^b
    rw[MonoidHom.range_one,VA]
    exact Nat.one_le_pow _ _ hp.pos
  calc _ ≤{φ:L2→*L3 | ZB φ.range≤p^b}.ncard^s:=
        Dz {φ:L2→*L3 | ZB φ.range≤p^b} 1 h1 s
    _ ≤ (p^(b*(n+s3+1 - b)))^s:=
        XX (AN hp jU hb y hy) s
    _=p^(s*(b*(n+s3+1 - b))):=by rw[← WP,mul_comm]
end BrProp42
section BrBracket
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
abbrev h_ (β:L1→*L1→*L2):Prop:=∀ x,β x x =1
abbrev f6 (β1:L1→*L1→*L2) (β2:L2→*L1→*L3):Prop:=
  ∀ x y z,β2 (β1 x y) z*β2 (β1 y z) x*β2 (β1 z x) y=1
lemma i7 {β:L1→*L1→*L2} (hA:h_ β) (x y:L1):β y x =(β x y)⁻¹:=by
 have h:=hA (x*y)
 simp only[YN,XF,hA x,hA y,Ws,Uj]at h
 exact TE h
lemma n9 (β:L1→*L1→*L2) (x y:L1) (n:ℕ):
    β (x^n) y=(β x y)^n:=by
 have h:=map_pow (β.flip y) x n
 simpa[YG] using h
lemma JX (C:Subgroup L1) {β1 β1':L1→*L1→*L2} {β2 β2':L2→*L1→*L3}
    (hA:h_ β1) (C5:h_ β1') (hJ:f6 β1 β2) (hJ':f6 β1' β2')
    (d5:ZA {w | ∃ u∈C,∃ v∈C,β1 u v=w}=⊤)
    (h1:∀ x,∀ u∈C,β1 x u=β1' x u) (h2:∀ z,∀ u∈C,β2 z u=β2' z u):
    β2=β2':=by
  have key:∀ w∈{w | ∃ u∈C,∃ v∈C,β1 u v=w},β2 w=β2' w:=by
    rintro _ ⟨u,hu,v,hv,rfl⟩
    ext x
    have e1:=hJ u v x
    have e2:=hJ' u v x
    have a1:β1 v x =β1' v x:=by
     rw[i7 hA x v,i7 C5 x v,h1 x v hv]
    have a2:β2 (β1 v x) u=β2' (β1' v x) u:=by rw[a1,h2 _ u hu]
    have a3:β2 (β1 x u) v=β2' (β1' x u) v:=by rw[h1 x u hu,h2 _ v hv]
    have a4:β1' u v=β1 u v:=(h1 u v hv).symm
    rw[a2,a3]at e1
    rw[a4]at e2
    exact Wb (Wb (e1.trans e2.symm))
  exact XZ d5 key
lemma Ie (C:Subgroup L1) {κ:L2→*L1→*L3} {β β0:L1→*L1→*L2}
    {β2 β20:L2→*L1→*L3} (hA:h_ β) (CZ:h_ β0) (hJ:f6 β β2)
    (hJ0:f6 β0 β20) (d5:ZA {w | ∃ u∈C,∃ v∈C,β u v=w}=⊤)
    (hκ:∀ z,∀ u∈C,β2 z u=κ z u) (hκ0:∀ z,∀ u∈C,β20 z u=κ z u)
    (QI:∀ x,∀ u∈C,β x u=β0 x u) {h:L1} (hh:h∈C) (x y:L1):
    κ (β x y) h=κ (β0 x y) h:=by
  have h22:β2=β20:=JX C hA CZ hJ hJ0 d5 QI
    (fun z u hu=> (hκ z u hu).trans (hκ0 z u hu).symm)
  have e1:=hJ x y h
  have e2:=hJ0 x y h
  have b1:β y h=β0 y h:=QI y h hh
  have b2:β h x =β0 h x:=by
   rw[i7 hA x h,i7 CZ x h,QI x h hh]
  rw[b1,b2,h22]at e1
  rw[← hκ _ h hh, ← hκ0 _ h hh,h22]
  exact Wb (Wb (e1.trans e2.symm))
lemma MG {ι:Type*} {g:ι→ L1} (hg:ZA (ZF g)=⊤)
    {Cidx:Set ι} {β β':L1→*L1→*L2} (hA:h_ β) (C5:h_ β')
    (Pc:Finset (ι×ι)) (Cr :∀ i,∀ j∈Cidx,i=j∨(i,j)∈Pc∨(j,i)∈Pc)
    (hP:∀ q∈Pc,β (g q.1) (g q.2)=β' (g q.1) (g q.2)):
    ∀ x,∀ u∈ZA (g '' Cidx),β x u=β' x u:=by
 have d5:∀ j∈Cidx,β.flip (g j)=β'.flip (g j):=by
  intro j hj
  apply XZ hg
  rintro _ ⟨i,rfl⟩
  simp only[YG]
  rcases Cr i j hj with rfl | h | h
  · exact (hA _).trans (C5 _).symm
  · exact hP _ h
  · rw[i7 hA (g j) (g i),i7 C5 (g j) (g i),hP _ h]
 intro x u hu
 have cT:ZA (g '' Cidx)≤(β x).eqLocus (β' x):=by
  rw[ZE]
  rintro _ ⟨j,hj,rfl⟩
  show β x (g j)=β' x (g j)
  have:= congrArg (fun φ:L1→*L2=>φ x) (d5 j hj)
  simpa[YG] using this
 exact cT hu
lemma KG {ι:Type*} {g:ι→ L1} (hg:ZA (ZF g)=⊤)
    {Cidx:Set ι} {β β':L1→*L1→*L2} (hA:h_ β) (C5:h_ β')
    (Po:Finset (ι×ι))
    (B4:∀ i j,i∉Cidx→j∉Cidx→i=j∨(i,j)∈Po∨(j,i)∈Po)
    (hC:∀ x,∀ u∈ZA (g '' Cidx),β x u=β' x u)
    (F7:∀ q∈Po,β (g q.1) (g q.2)=β' (g q.1) (g q.2)):β=β':=by
 have hgi:∀ i,β (g i)=β' (g i):=by
  intro i
  apply XZ hg
  rintro _ ⟨j,rfl⟩
  by_cases hj:j∈Cidx
  · exact hC _ _ (ZD ⟨j,hj,rfl⟩)
  · by_cases hi:i∈Cidx
    · rw [i7 hA (g j) (g i),i7 C5 (g j) (g i),
        hC _ _ (ZD ⟨i,hi,rfl⟩)]
    · rcases B4 i j hi hj with rfl | h | h
      · exact (hA _).trans (C5 _).symm
      · exact F7 _ h
      · rw[i7 hA (g j) (g i),i7 C5 (g j) (g i),F7 _ h]
 apply XZ hg
 rintro _ ⟨i,rfl⟩
 exact hgi i
lemma U_ {L:Type*} [Group L] {K:Subgroup L} {x:L} [Decidable (x∈K)]
    (h:x∈K):((if hp:x∈K then (⟨x,hp⟩:K) else 1:K):L)=x:=by
  rw[dif_pos h]
lemma M7 [Finite L2] {ι:Type*} [DecidableEq ι] (g:ι→ L1)
    (hg:ZA (ZF g)=⊤) (Cidx:Set ι) (κ:L2→*L1→*L3) {h:L1}
    (hh:h∈ZA (g '' Cidx)) (Pc Po D:Finset (ι×ι))
    (Cr :∀ i,∀ j∈Cidx,i=j∨(i,j)∈Pc∨(j,i)∈Pc)
    (B4:∀ i j,i∉Cidx→j∉Cidx→i=j∨(i,j)∈Po∨(j,i)∈Po)
    (v:ι×ι→ L2):
    {β1 : L1→*L1→*L2 | h_ β1∧
        ZA {w | ∃ u∈ZA (g '' Cidx),
          ∃ u'∈ZA (g '' Cidx),β1 u u'=w}=⊤∧
        (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈ZA (g '' Cidx),β2 z u=κ z u)∧
          f6 β1 β2)∧
        ∀ q∈D,β1 (g q.1) (g q.2)=v q}.ncard≤
      ZB L2^(Pc \ D).card*ZB (κ.flip h).ker^Po.card:=by
  classical
  set C:=ZA (g '' Cidx) with acZ
  set S :={β1:L1→*L1→*L2 | h_ β1∧
        ZA {w | ∃ u∈C,∃ u'∈C,β1 u u'=w}=⊤∧
        (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈C,β2 z u=κ z u)∧f6 β1 β2)∧
        ∀ q∈D,β1 (g q.1) (g q.2)=v q} with aaK
  let fc:(L1→*L1→*L2)→(↥(Pc \ D)→ L2):= fun β q=>β (g q.1.1) (g q.1.2)
  have oC : ∀ a,(S∩fc ⁻¹' {a}).ncard≤ZB (κ.flip h).ker^Po.card:=by
   intro a
   rcases (S∩fc ⁻¹' {a}).eq_empty_or_nonempty with he | ⟨β0,hβ0S,hβ0a⟩
   · rw[he,Y8]
     exact Z5 _
   · obtain ⟨CZ, -,⟨β20,hκ0,hJ0⟩,hD0⟩:=hβ0S
     have hβ0a':fc β0=a:=hβ0a
     have Jp:∀ β∈S∩fc ⁻¹' {a},∀ x,∀ u∈C,β x u=β0 x u:=by
      rintro β ⟨⟨hA, -, -,hD⟩,hβa⟩
      have hβa':fc β=a:=hβa
      apply MG hg hA CZ Pc Cr
      intro q hq
      by_cases hqD:q∈D
      · rw[hD q hqD,hD0 q hqD]
      · have hq':q∈Pc \ D:=X9.2 ⟨hq,hqD⟩
        exact congrFun (hβa'.trans hβ0a'.symm) ⟨q,hq'⟩
     have kD:∀ β∈S∩fc ⁻¹' {a},∀ x y,
         β x y/β0 x y∈(κ.flip h).ker :=by
      intro β hβ x y
      obtain ⟨⟨hA,d5,⟨β2,hκ,hJ⟩, -⟩, -⟩:=id hβ
      rw [Zm,map_div,YG,YG,
        Ie C hA CZ hJ hJ0 d5 hκ hκ0 (Jp β hβ) hh x y,div_self']
     let F:(L1→*L1→*L2)→(↥Po→(κ.flip h).ker):= fun β q=>
       if hq:β (g q.1.1) (g q.1.2)/β0 (g q.1.1) (g q.1.2)∈(κ.flip h).ker then
         ⟨_,hq⟩ else 1
     have hv:∀ β∈S∩fc ⁻¹' {a},∀ q:↥Po,((F β q:(κ.flip h).ker):L2)=
         β (g q.1.1) (g q.1.2)/β0 (g q.1.1) (g q.1.2):=by
      intro β hβ q
      exact U_ (kD β hβ _ _)
     have eW:WT F (S∩fc ⁻¹' {a}):=by
      intro β hβ β' hβ' hF
      have hpo:∀ q∈Po,β (g q.1) (g q.2)=β' (g q.1) (g q.2):=by
       intro q hq
       have e:= congrArg Y0 (congrFun hF ⟨q,hq⟩)
       rw[hv β hβ ⟨q,hq⟩,hv β' hβ' ⟨q,hq⟩]at e
       exact div_left_inj.mp e
      obtain ⟨⟨hA, -⟩, -⟩:=id hβ
      obtain ⟨⟨C5, -⟩, -⟩:=id hβ'
      exact KG hg hA C5 Po B4
        (fun x u hu=> (Jp β hβ x u hu).trans (Jp β' hβ' x u hu).symm) hpo
     calc (S∩fc ⁻¹' {a}).ncard≤ZB (↥Po→(κ.flip h).ker):=
           jo _ F eW
       _ = ZB (κ.flip h).ker^Po.card:=by
           rw[Xz,YD (α:=↥Po),Wd]
  calc S.ncard≤ZB (↥(Pc \ D)→ L2)*ZB (κ.flip h).ker^Po.card:=
        JG S fc _ oC
    _ = ZB L2^(Pc \ D).card*ZB (κ.flip h).ker^Po.card:=by
        rw[Xz,YD (α:=↥(Pc \ D)),Wd]
lemma abB [Finite L2] {ι:Type*} [DecidableEq ι] {p s2 b:ℕ} (hp:p.Prime)
    (lV:ZB L2=p^s2) (g:ι→ L1)
    (hg:ZA (ZF g)=⊤) (Cidx:Set ι) (κ:L2→*L1→*L3) {h:L1}
    (hh:h∈ZA (g '' Cidx)) (hb:p^b≤ZB (κ.flip h).range)
    (Pc Po D:Finset (ι×ι))
    (Cr :∀ i,∀ j∈Cidx,i=j∨(i,j)∈Pc∨(j,i)∈Pc)
    (B4:∀ i j,i∉Cidx→j∉Cidx→i=j∨(i,j)∈Po∨(j,i)∈Po)
    (v:ι×ι→ L2):
    {β1 : L1→*L1→*L2 | h_ β1∧
        ZA {w | ∃ u∈ZA (g '' Cidx),
          ∃ u'∈ZA (g '' Cidx),β1 u u'=w}=⊤∧
        (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈ZA (g '' Cidx),β2 z u=κ z u)∧
          f6 β1 β2)∧
        ∀ q∈D,β1 (g q.1) (g q.2)=v q}.ncard≤
      p^(s2*(Pc \ D).card+(s2 - b)*Po.card):=by
  refine Wz (M7 g hg Cidx κ hh Pc Po D Cr B4 v) ?_
  rw[lV,XI,WP,WP]
  exact Vq _ (XX (LG hp _ lV hb) _)
lemma vZ (s:ℕ):∀ r :ℕ,
    ((ZT r×ˢ ZT r).filter (fun q:ℕ×ℕ=>q.1<q.2∧s≤q.1)).card=
      (r - s).choose 2
  | 0=>by simp
  | r + 1 =>by
    classical
    have oL:(ZT (r+1)×ˢ ZT (r+1)).filter
          (fun q:ℕ×ℕ=>q.1<q.2∧s≤q.1)=
        (ZT r×ˢ ZT r).filter (fun q:ℕ×ℕ=>q.1<q.2∧s≤q.1)∪
          (Pw s r).image (fun i=> (i,r)):=by
      ext ⟨i,j⟩
      simp only[ZJ,XN,Zz,Finset.mem_union,
        X8,Oa,SI.injEq]
      constructor
      · rintro ⟨⟨hi,hj⟩,hij,hsi⟩
        by_cases ko:j< r
        · exact XD ⟨⟨by omega,ko⟩,hij,hsi⟩
        · exact XU ⟨i,⟨hsi,by omega⟩,rfl,by omega⟩
      · rintro (⟨⟨hi,hj⟩,hij,hsi⟩ | ⟨a,⟨hsa,har⟩,rfl,rfl⟩)
        · exact ⟨⟨by omega,by omega⟩,hij,hsi⟩
        · exact ⟨⟨by omega,by omega⟩,har,hsa⟩
    have CH:Disjoint ((ZT r×ˢ ZT r).filter
        (fun q:ℕ×ℕ=>q.1<q.2∧s≤q.1)) ((Pw s r).image (fun i=> (i,r))):=by
      rw[PI]
      rintro ⟨i,j⟩ h1 h2
      simp only[ZJ,XN,Zz,X8,
        Oa,SI.injEq]at h1 h2
      obtain ⟨a, -, -,hj⟩:=h2
      omega
    have eW:Zw (fun i:ℕ=> (i,r)):= fun a b h=> (SI.inj h).1
    have hu:=Finset.card_union_add_card_inter
      ((ZT r×ˢ ZT r).filter (fun q:ℕ×ℕ=>q.1<q.2∧s≤q.1))
      ((Pw s r).image (fun i=> (i,r)))
    rw[Finset.disjoint_iff_inter_eq_empty.1 CH,OE,add_zero]at hu
    rw[oL,hu,vZ s r,XM _ eW,Nat.card_Ico]
    rcases Xc r s with h | h
    · rw[show r - s=0 by omega,show r+1 - s=0 by omega,SU]
    · rw [show r+1 - s=(r - s)+1 by omega,TA,TQ,
        Nat.add_comm]
lemma kd (r s:ℕ):
    ((Zb:Finset (Fin r×Fin r)).filter
      (fun q=>q.1<q.2∧¬ (q.1:ℕ)<s)).card=(r - s).choose 2:=by
  classical
  rw[← vZ s r]
  have eW:Zw (fun q:Fin r×Fin r=> ((q.1:ℕ),(q.2:ℕ))):=by
    intro q1 q2 h
    simp only[SI.injEq]at h
    exact Vw (YQ h.1) (YQ h.2)
  rw[← XM _ eW]
  congr 1
  ext ⟨i,j⟩
  simp only[X8,ZJ,Ze,true_and,XN,
    Zz,SI.injEq]
  constructor
  · rintro ⟨q,⟨h1,h2⟩,rfl,rfl⟩
    exact ⟨⟨q.1.2,q.2.2⟩,h1,not_lt.1 h2⟩
  · rintro ⟨⟨hi,hj⟩,hij,hsi⟩
    exact ⟨(⟨i,hi⟩,⟨j,hj⟩),⟨hij,not_lt.2 hsi⟩,rfl,rfl⟩
lemma Nj [Finite L2] {p r s s2 b:ℕ} (hp:p.Prime)
    (lV:ZB L2=p^s2) (g:Fin r→ L1)
    (hg:ZA (ZF g)=⊤) (κ:L2→*L1→*L3) {h:L1}
    (hh:h∈ZA (g '' {j | (j:ℕ)<s}))
    (hb:p^b≤ZB (κ.flip h).range) (D:Finset (Fin r×Fin r))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s) (v:Fin r×Fin r→ L2):
    {β1 : L1→*L1→*L2 | h_ β1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β1 u u'=w}=⊤∧
        (∃ β2:L2→*L1→*L3,
          (∀ z,∀ u∈ZA (g '' {j | (j:ℕ)<s}),β2 z u=κ z u)∧
          f6 β1 β2)∧
        ∀ q∈D,β1 (g q.1) (g q.2)=v q}.ncard≤
      p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
  classical
  set T:=(Zb:Finset (Fin r×Fin r)).filter (fun q=>q.1<q.2) with rW
  set Pc:=T.filter (fun q=> (q.1:ℕ)<s) with DX
  set Po:=T.filter (fun q=> ¬ (q.1:ℕ)<s) with Jt
  have Cr :∀ i,∀ j∈{j:Fin r | (j:ℕ)<s},i=j∨(i,j)∈Pc∨(j,i)∈Pc:=by
    intro i j hj
    have m_:(j:ℕ)<s:=hj
    rcases UC i j with hij | hij | hij
    · refine XU (XD ?_)
      rw[DX,rW,ZJ,ZJ]
      exact ⟨⟨Ze _,hij⟩,Nat.lt_trans (show (i:ℕ)<j from hij) m_⟩
    · exact XD hij
    · refine XU (XU ?_)
      rw[DX,rW,ZJ,ZJ]
      exact ⟨⟨Ze _,hij⟩,m_⟩
  have B4:∀ i j,i∉{j:Fin r | (j:ℕ)<s}→j∉{j:Fin r | (j:ℕ)<s}→
      i=j∨(i,j)∈Po∨(j,i)∈Po:=by
    intro i j hi hj
    have gJ:¬ (i:ℕ)<s:=hi
    have m_:¬ (j:ℕ)<s:=hj
    rcases UC i j with hij | hij | hij
    · refine XU (XD ?_)
      rw[Jt,rW,ZJ,ZJ]
      exact ⟨⟨Ze _,hij⟩,gJ⟩
    · exact XD hij
    · refine XU (XU ?_)
      rw[Jt,rW,ZJ,ZJ]
      exact ⟨⟨Ze _,hij⟩,m_⟩
  have main:=abB hp lV g hg {j:Fin r | (j:ℕ)<s} κ hh hb Pc Po D Cr B4 v
  refine Wz main (Zk hp.pos ?_)
  have J4:T.card=r.choose 2:=by
   have h0:=kd r 0
   rw[Um]at h0
   rw[← h0,rW]
   congr 1
   ext q
   simp
  have hT:Pc.card+Po.card=r.choose 2:=by
   rw[DX,Jt,U5,J4]
  have F7:Po.card=(r - s).choose 2:=by
   rw[← kd r s,Jt,rW]
   congr 1
   ext q
   simp
  have aaR:D⊆Pc:=by
   intro q hq
   rw[DX,rW,ZJ,ZJ]
   exact ⟨⟨Ze _,(hD q hq).1⟩,(hD q hq).2⟩
  have hsd:(Pc \ D).card+D.card=Pc.card:=Xg aaR
  have wY:ZB (κ.flip h).range≤ZB L2:=
    YV _ (κ.flip h).rangeRestrict_surjective
  have Ml:b≤ s2:=i8 hp.one_lt (hb.trans (wY.trans lV.le))
  have key:∀ a o b c:ℕ,(b+ c)*a+ c* o≤(a+ o)*(b+ c) - o*b:=by
   intro a o b c
   have e:(a+ o)*(b+ c)= o*b+((b+ c)*a+ c* o):=by ring
   rw[e,Yj]
  have e1:r.choose 2 - D.card=(Pc \ D).card+Po.card:=by omega
  rw[e1, ← F7]
  obtain ⟨c,hc⟩:∃ c,s2=b+ c:=⟨s2 - b,by omega⟩
  rw[hc,Yj]
  exact key _ _ _ _
lemma ac6 [Finite L1] [Finite L2] [Finite L3] {p r s s2 s3 n b:ℕ} (hp:p.Prime)
    (kZ:s≤ r) (lV:ZB L2=p^s2) (jU:ZB L3=p^s3) (y:Fin n→ L2)
    (hy:ZA (ZF y)=⊤) (g:Fin r→ L1)
    (hg:ZA (ZF g)=⊤) (D:Finset (Fin r×Fin r))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s) (v:Fin r×Fin r→ L2):
    {β : (L1→*L1→*L2)×(L2→*L1→*L3) | h_ β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f6 β.1 β.2∧
        (∀ j:Fin r,(j:ℕ)<s→ZB (β.2.flip (g j)).range≤p^b)∧
        (∃ h∈ZA (g '' {j | (j:ℕ)<s}),p^b≤ZB (β.2.flip h).range)∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}.ncard≤
      p ^(s*(b*(n+s3+1 - b)))*
        p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
  classical
  haveI:Finite (L2→*L3):=
    YM (fun f:L2→*L3=> (f:L2→ L3)) Yx
  haveI:Finite (L1→*L2):=
    YM (fun f:L1→*L2=> (f:L1→ L2)) Yx
  haveI:Finite (L1→*L1→*L2):=
    YM (fun f:L1→*L1→*L2=> (f:L1→(L1→*L2))) Yx
  set C:=ZA (g '' {j | (j:ℕ)<s}) with acZ
  let c:Fin s→ L1:= fun k=>g (Rg kZ k)
  set BR :={β:(L1→*L1→*L2)×(L2→*L1→*L3) | h_ β.1∧
        ZA {w | ∃ u∈C,∃ u'∈C,β.1 u u'=w}=⊤∧
        f6 β.1 β.2∧
        (∀ j:Fin r,(j:ℕ)<s→ZB (β.2.flip (g j)).range≤p^b)∧
        (∃ h∈C,p^b≤ZB (β.2.flip h).range)∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q} with hBR
  rcases BR.eq_empty_or_nonempty with hBe | ⟨β1,hβ1⟩
  · rw[hBe,Y8]
    exact Z5 _
  have aeG:b≤ s3:=by
   obtain ⟨-, -, -, -,⟨h1, -,t7⟩, -⟩:=id hβ1
   have hr :ZB (β1.2.flip h1).range≤ZB L3:=
     SX (H:=(β1.2.flip h1).range)
   exact i8 hp.one_lt (t7.trans (hr.trans jU.le))
  let ρ:(L1→*L1→*L2)×(L2→*L1→*L3)→(Fin s→(L2→*L3)):=
    fun β k=>β.2.flip (c k)
  have r9:(ρ '' BR).ncard≤p^(s*(b*(n+s3+1 - b))):=by
   refine Wz (YW ?_ (Zr _))
     (abu hp jU aeG y hy s (b:=b))
   rintro _ ⟨β,hβ,rfl⟩ k
   obtain ⟨-, -, -,ae5, -⟩:=id hβ
   exact ae5 (Rg kZ k) (by simp)
  have oC : ∀ a,(BR∩ρ ⁻¹' {a}).ncard≤
      p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
   intro a
   rcases (BR∩ρ ⁻¹' {a}).eq_empty_or_nonempty with he | ⟨β0,hβ0,hβ0a⟩
   · rw[he,Y8]
     exact Z5 _
   · obtain ⟨-, -, -, -,⟨h0,hh0,F3⟩, -⟩:=id hβ0
     have hβ0a':ρ β0=a:=hβ0a
     have hsl:∀ β∈BR∩ρ ⁻¹' {a},∀ z,∀ u∈C,β.2 z u=β0.2 z u:=by
      rintro β ⟨-,hβa⟩ z u hu
      have hβa':ρ β=a:=hβa
      have d5:∀ j:Fin r,(j:ℕ)<s→β.2.flip (g j)=β0.2.flip (g j):=by
       intro j hj
       have e:= congrFun (hβa'.trans hβ0a'.symm) ⟨(j:ℕ),hj⟩
       change β.2.flip (c ⟨(j:ℕ),hj⟩)=β0.2.flip (c ⟨(j:ℕ),hj⟩) at e
       have e2:c ⟨(j:ℕ),hj⟩=g j:= congrArg g (YQ rfl)
       rw[e2]at e
       exact e
      have cT:C≤(β.2 z).eqLocus (β0.2 z):=by
       rw[acZ,ZE]
       rintro _ ⟨j,hj,rfl⟩
       show β.2 z (g j)=β0.2 z (g j)
       have:= congrArg (fun φ:L2→*L3=>φ z) (d5 j hj)
       simpa[YG] using this
      exact cT hu
     let S43:Set (L1→*L1→*L2):={β1 | h_ β1∧
       ZA {w | ∃ u∈C,∃ u'∈C,β1 u u'=w}=⊤∧
       (∃ β2:L2→*L1→*L3,(∀ z,∀ u∈C,β2 z u=β0.2 z u)∧f6 β1 β2)∧
       ∀ q∈D,β1 (g q.1) (g q.2)=v q}
     have oR:∀ β∈BR∩ρ ⁻¹' {a},Ve β∈S43:=by
      intro β hβ
      obtain ⟨⟨hA,d5,hJ, -, -,hDv⟩, -⟩:=id hβ
      exact ⟨hA,d5,⟨β.2,hsl β hβ,hJ⟩,hDv⟩
     have eW:WT Ve (BR∩ρ ⁻¹' {a}):=by
      intro β hβ β' hβ' h1
      obtain ⟨⟨hA,d5,hJ, -⟩, -⟩:=id hβ
      obtain ⟨⟨C5, -,hJ', -⟩, -⟩:=id hβ'
      have n5:β.1=β'.1:=h1
      have h2:β.2=β'.2:=JX C hA C5 hJ hJ' d5 (fun x u _=>by rw[n5])
        (fun z u hu=> (hsl β hβ z u hu).trans (hsl β' hβ' z u hu).symm)
      exact Vw n5 h2
     calc (BR∩ρ ⁻¹' {a}).ncard≤S43.ncard:=
           YL Ve oR eW (Zr _)
       _≤_:=Nj hp lV g hg β0.2 hh0 F3 D hD v
  calc BR.ncard≤(ρ '' BR).ncard*p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=
        j8 BR ρ _ oC
    _ ≤ p ^(s*(b*(n+s3+1 - b)))*
          p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=
        Za _ r9
end BrBracket
section BrBreadth
variable {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
noncomputable def jA (p:ℕ) (κ:L2→*L1→*L3) (C:Subgroup L1):ℕ:=
  sSup {k | ∃ u∈C,p^k≤ZB (κ.flip u).range}
lemma u9 [Finite L3] (p:ℕ) (κ:L2→*L1→*L3) (C:Subgroup L1):
    {k | ∃ u∈C,p^k≤ZB (κ.flip u).range}.Nonempty:=
  ⟨0,show ∃ u∈C,p^0≤ZB (κ.flip u).range from
    ⟨1,C.one_mem,by rw[XC]; exact XJ⟩⟩
lemma vH [Finite L3] {p s3:ℕ} (hp:p.Prime) (jU:ZB L3=p^s3)
    (κ:L2→*L1→*L3) (C:Subgroup L1):
    ∀ k∈{k | ∃ u∈C,p^k≤ZB (κ.flip u).range},k≤ s3:=by
  rintro k ⟨u, -,hk⟩
  exact i8 hp.one_lt
    (hk.trans ((SX (H:=(κ.flip u).range)).trans jU.le))
lemma A6 [Finite L3] {p s3:ℕ} (hp:p.Prime) (jU:ZB L3=p^s3)
    (κ:L2→*L1→*L3) (C:Subgroup L1):
    ∃ h∈C,p^jA p κ C≤ZB (κ.flip h).range:=
  Nat.sSup_mem (u9 p κ C) ⟨s3,vH hp jU κ C⟩
lemma Jw [Finite L3] {p s3:ℕ} (hp:p.Prime) (jU:ZB L3=p^s3)
    (κ:L2→*L1→*L3) (C:Subgroup L1):jA p κ C≤ s3:=
  csSup_le (u9 p κ C) (vH hp jU κ C)
lemma oa [Finite L3] {p s3:ℕ} (hp:p.Prime)
    (jU:ZB L3=p^s3) (κ:L2→*L1→*L3) (C:Subgroup L1) {u:L1} (hu:u∈C):
    ZB (κ.flip u).range≤p^jA p κ C:=by
 obtain ⟨k, -,hk⟩:=(Yr hp).1
   (show ZB (κ.flip u).range∣p^s3 by
     rw[← jU]; exact YH _)
 rw[hk]
 exact Zk hp.pos
   (le_csSup ⟨s3,vH hp jU κ C⟩
     (show ∃ v∈C,p^k≤ZB (κ.flip v).range from ⟨u,hu,hk.ge⟩))
lemma Kk [Finite L2] [Finite L3] {p s2 s3:ℕ} (hp:p.Prime)
    (lV:ZB L2=p^s2) (jU:ZB L3=p^s3) (κ:L2→*L1→*L3)
    (C:Subgroup L1):jA p κ C≤ s2:=by
 obtain ⟨h, -,hh⟩:=A6 hp jU κ C
 have hr :ZB (κ.flip h).range≤ZB L2:=
   YV _ (κ.flip h).rangeRestrict_surjective
 exact i8 hp.one_lt (hh.trans (hr.trans lV.le))
lemma Bw {L:Type*} [CommGroup L] [Finite L] {ι:Type*}
    (H:ι→ Subgroup L) (M:ℕ):
    ∀ I:Finset ι,(∀ i∈I,ZB (H i)≤M)→ZB ↥(I.sup H)≤M^I.card:=by
 classical
 intro I
 refine X5 I ?_ ?_
 · intro _
   rw[Finset.sup_empty,VA,OE,XC]
 · intro a I ha ih hM
   rw[Finset.sup_insert,RG,if_neg ha,Xq,mul_comm]
   exact (tq _ _).trans (Zt (hM a (Finset.mem_insert_self a I))
     (ih fun i hi=>hM i (Finset.mem_insert_of_mem hi)))
lemma IL [Finite L3] {p r s s3:ℕ} (hp:p.Prime) (kZ:s≤ r)
    (jU:ZB L3=p^s3) (κ:L2→*L1→*L3) (g:Fin r→ L1)
    (BZ:ZA
      {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),κ z u=w}=⊤):
    s3≤ s*jA p κ (ZA (g '' {j | (j:ℕ)<s})):=by
  classical
  let c:Fin s→ L1:= fun k=>g (Rg kZ k)
  have hc:∀ j:Fin r,∀ hj:(j:ℕ)<s,c ⟨(j:ℕ),hj⟩=g j:= fun j hj=>
    congrArg g (YQ rfl)
  have r4:(⊤:Subgroup L3)≤Zb.sup (fun k=> (κ.flip (c k)).range):=by
    rw[← BZ,ZE]
    rintro _ ⟨z,u,hu,rfl⟩
    have cT:ZA (g '' {j | (j:ℕ)<s})≤
        (Zb.sup (fun k=> (κ.flip (c k)).range)).comap (κ z):=by
      rw[ZE]
      rintro _ ⟨j,hj,rfl⟩
      rw[Xm,Zd]
      have m_:(j:ℕ)<s:=hj
      have cO:κ z (g j)∈(κ.flip (c ⟨(j:ℕ),m_⟩)).range:=by
       rw[hc j m_]
       exact ⟨z,YG _ _ _⟩
      exact Ol (f:= fun k=> (κ.flip (c k)).range) (b:=⟨(j:ℕ),m_⟩)
        (Ze _) cO
    exact cT hu
  have cZ:ZB L3≤
      (p^jA p κ (ZA (g '' {j | (j:ℕ)<s})))^s:=by
    have h1:=Bw (fun k=> (κ.flip (c k)).range)
      (p^jA p κ (ZA (g '' {j | (j:ℕ)<s}))) Zb
      (fun k _=>oa hp jU κ _
        (ZD ⟨Rg kZ k,by simp,rfl⟩))
    rw[Y9,Z4]at h1
    rw[← Yq (G:=L3)]
    exact (YK r4).trans h1
  rw[jU, ← WP]at cZ
  have h2:=i8 hp.one_lt cZ
  rw[mul_comm]at h2
  exact h2
lemma GD [Finite L2] [Finite L3] {p r s s2 s3:ℕ} (hp:p.Prime) (kZ:s≤ r)
    (lV:ZB L2=p^s2) (jU:ZB L3=p^s3) (κ:L2→*L1→*L3)
    (g:Fin r→ L1)
    (BZ:ZA
      {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),κ z u=w}=⊤):
    s3 ≤ s*jA p κ (ZA (g '' {j | (j:ℕ)<s}))∧
      jA p κ (ZA (g '' {j | (j:ℕ)<s}))≤ min s2 s3:=
  ⟨IL hp kZ jU κ g BZ,
    le_min (Kk hp lV jU κ _) (Jw hp jU κ _)⟩
lemma qX [Finite L1] [Finite L2] [Finite L3]:
    Finite ((L1→*L1→*L2)×(L2→*L1→*L3)):=by
 haveI:Finite (L1→*L2):=
   YM (fun f:L1→*L2=> (f:L1→ L2)) Yx
 haveI:Finite (L1→*L3):=
   YM (fun f:L1→*L3=> (f:L1→ L3)) Yx
 haveI:Finite (L1→*L1→*L2):=
   YM (fun f:L1→*L1→*L2=> (f:L1→(L1→*L2))) Yx
 haveI:Finite (L2→*L1→*L3):=
   YM (fun f:L2→*L1→*L3=> (f:L2→(L1→*L3))) Yx
 infer_instance
lemma J7 [Finite L1] [Finite L2] [Finite L3] {p r s s2 s3 n b:ℕ}
    (hp:p.Prime) (kZ:s≤ r) (lV:ZB L2=p^s2) (jU:ZB L3=p^s3)
    (y:Fin n→ L2) (hy:ZA (ZF y)=⊤) (g:Fin r→ L1)
    (hg:ZA (ZF g)=⊤) (D:Finset (Fin r×Fin r))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s) (v:Fin r×Fin r→ L2):
    {β : (L1→*L1→*L2)×(L2→*L1→*L3) | h_ β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f6 β.1 β.2∧
        jA p β.2 (ZA (g '' {j | (j:ℕ)<s}))=b∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}.ncard≤
      p ^(s*(b*(n+s3+1 - b)))*
        p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
  have:=qX (L1:=L1) (L2:=L2) (L3:=L3)
  refine Wz (YW ?_ (Zr _))
    (ac6 hp kZ lV jU y hy g hg D hD v)
  rintro β ⟨hA,d5,hJ,hb,hDv⟩
  refine ⟨hA,d5,hJ,?_,?_,hDv⟩
  · intro j hj
    rw[← hb]
    exact oa hp jU β.2 _ (ZD ⟨j,hj,rfl⟩)
  · rw[← hb]
    exact A6 hp jU β.2 _
lemma nT {ι α:Type*} [DecidableEq ι] (I:Finset ι) (T:ι→ Set α):
    (⋃ i∈I,T i).ncard≤∑ i∈I,(T i).ncard:=by
 refine X5 I ?_ ?_
 · simp
 · intro a J ha ih
   rw[RH,Tx ha]
   exact (SF _ _).trans (Tj ih _)
lemma Q5 [Finite L1] [Finite L2] [Finite L3] {p r s s2 s3 n:ℕ}
    (hp:p.Prime) (kZ:s≤ r) (lV:ZB L2=p^s2) (jU:ZB L3=p^s3)
    (y:Fin n→ L2) (hy:ZA (ZF y)=⊤) (g:Fin r→ L1)
    (hg:ZA (ZF g)=⊤) (D:Finset (Fin r×Fin r))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s) (v:Fin r×Fin r→ L2):
    {β : (L1→*L1→*L2)×(L2→*L1→*L3) | h_ β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f6 β.1 β.2∧
        ZA
          {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),β.2 z u=w}=⊤∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}.ncard≤
      ∑ b ∈(ZT (min s2 s3+1)).filter (fun b=>s3≤ s*b),
        p ^(s*(b*(n+s3+1 - b)))*
          p^((r.choose 2 - D.card)*s2 - (r - s).choose 2*b):=by
  classical
  have:=qX (L1:=L1) (L2:=L2) (L3:=L3)
  set I:=(ZT (min s2 s3+1)).filter (fun b=>s3≤ s*b) with hI
  obtain ⟨T,hT⟩:∃ T:ℕ→ Set ((L1→*L1→*L2)×(L2→*L1→*L3)),T= fun b=>
    {β | h_ β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f6 β.1 β.2∧
        jA p β.2 (ZA (g '' {j | (j:ℕ)<s}))=b∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}:=⟨_,rfl⟩
  have gX :{β:(L1→*L1→*L2)×(L2→*L1→*L3) | h_ β.1∧
        ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
          ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
        f6 β.1 β.2∧
        ZA
          {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),β.2 z u=w}=⊤∧
        ∀ q∈D,β.1 (g q.1) (g q.2)=v q}⊆ ⋃ b∈I,T b:=by
    rintro β ⟨hA,d5,hJ,BZ,hDv⟩
    obtain ⟨h51,oD⟩:=GD hp kZ lV jU β.2 g BZ
    refine U6.2 ⟨jA p β.2 (ZA (g '' {j | (j:ℕ)<s})),?_,?_⟩
    · rw[hI,ZJ,Zz]
      exact ⟨VL oD,h51⟩
    · rw[hT]
      exact ⟨hA,d5,hJ,rfl,hDv⟩
  calc _≤(⋃ b∈I,T b).ncard:=YW gX (Zr _)
    _≤∑ b∈I,(T b).ncard:=nT I T
    _ ≤_:=YS fun b _=>by
      rw[hT]
      exact J7 hp kZ lV jU y hy g hg D hD v
lemma JK {Γ:Type*} [Finite Γ] {ι:Type*} [DecidableEq ι] {p m3:ℕ}
    (hΓ:ZB Γ=p^m3) (P D:Finset (ι×ι)) (hDP:D⊆P) (c0:ι×ι→Γ):
    {c:ι×ι→Γ | ∀ q,q∉P \ D→ c q= c0 q}.ncard≤p^((P.card - D.card)*m3):=by
  classical
  let F:(ι×ι→Γ)→(↥(P \ D)→Γ):= fun c q=>c q.1
  have eW:WT F {c:ι×ι→Γ | ∀ q,q∉P \ D→ c q= c0 q}:=by
    intro c hc c' hc' he
    funext q
    by_cases hq:q∈P \ D
    · exact congrFun he ⟨q,hq⟩
    · rw[hc q hq,hc' q hq]
  have hk:(P \ D).card=P.card - D.card:=by
   have:=Xg hDP
   omega
  calc _ ≤ZB (↥(P \ D)→Γ):=jo _ F eW
    _ = p^((P.card - D.card)*m3):=by
      rw [Xz,YD (α:=↥(P \ D)),Wd,hk,hΓ,
        ← WP]
      ring
lemma sP {Γ:Type*} [Finite Γ] {p r m3:ℕ} (hΓ:ZB Γ=p^m3)
    (D:Finset (Fin r×Fin r)) (hD:∀ q∈D,q.1<q.2) (c0:Fin r×Fin r→Γ):
    {c :Fin r×Fin r→Γ | ∀ q,q∉(Zb.filter (fun q:Fin r×Fin r=>q.1<q.2)) \ D→
      c q= c0 q}.ncard≤p^((r.choose 2 - D.card)*m3):=by
  classical
  have J4:(Zb.filter (fun q:Fin r×Fin r=>q.1<q.2)).card=r.choose 2:=by
    have h0:=kd r 0
    rw[Um]at h0
    rw[← h0]
    congr 1
    ext q
    simp
  have hDP:D⊆Zb.filter (fun q:Fin r×Fin r=>q.1<q.2):=by
    intro q hq
    rw[ZJ]
    exact ⟨Ze _,hD q hq⟩
  have h:=JK hΓ _ D hDP c0
  rwa[J4]at h
end BrBreadth
section BrLemma61
variable {L1 L2:Type*} [CommGroup L1] [CommGroup L2]
def zU {A B:Type*} [CommGroup A] [CommGroup B] (γ:A→*A→*B) (S:Subgroup A):
    Subgroup B:=
  ZA {w | ∃ a∈S,∃ b∈S,γ a b=w}
lemma Dl {A B:Type*} [CommGroup A] [CommGroup B] [Finite A] [Finite B]
    {p k:ℕ} (hp:p.Prime) (γ:A→*A→*B) (hA:h_ γ) (hk:ZB A=p^k):
    ZB (ZA {w | ∃ a b:A,γ a b=w})≤p^k.choose 2:=by
  classical
  haveI:=SD A
  have main : ∀ T:Finset A,∀ j,ZB (ZA (T:Set A))=p^j→
      ZB (zU γ (ZA (T:Set A)))≤p^j.choose 2:=by
   intro T
   refine X5 T ?_ ?_
   · intro j _
     have s9:zU γ (ZA ((∅ :Finset A):Set A))=⊥:=by
      rw[eq_bot_iff,zU,ZE]
      rintro _ ⟨a,ha,b, -,rfl⟩
      simp only[Finset.coe_empty,RM,WV]at ha
      rw[ha,WO,Ur]
      exact Ym _
     rw[s9,VA]
     exact Nat.one_le_pow _ _ hp.pos
   · intro x T _ ih j hj
     set S':=ZA (T:Set A) with afG
     set S:=ZA ((insert x T:Finset A):Set A) with aaK
     have hS:S=ZA {x}⊔S':=by
      rw[aaK,V5,Set.insert_eq,RQ]
     have aeP:ZB S'∣p^k:=by
      rw[← hk]
      exact YH S'
     obtain ⟨j', -,m_⟩:=(Yr hp).1 aeP
     have IH:=ih j' m_
     have cT:S'≤S:=by rw[hS]; exact YA
     by_cases heq:S'=S
     · rw[← heq,m_]at hj
       have Gb:j'=j:=Zj hp.two_le hj
       rw[← heq, ← Gb]
       exact IH
     · have d6:ZB S'≠ZB S:= fun h'=>
         heq (YZ cT h'.symm.le)
       have wO:=W0 cT
       rw[m_,hj]at wO
       rw[m_,hj]at d6
       have h1:j'≤j:=(WS hp.one_lt).1 wO
       have h2:j'≠j:= fun h'=>d6 (by rw[h'])
       have f9:j'+1≤j:=by omega
       let R:=S'.map (γ.flip x)
       set Qs:=zU γ S'⊔R with hQs
       have f1:∀ b∈S,γ x b∈Qs:=by
        have hc:S≤Qs.comap (γ x):=by
         rw[hS]
         refine sup_le ?_ ?_
         · rw[ZE,UK]
           show γ x x∈Qs
           rw[hA x]
           exact Ym _
         · intro b' JR
           show γ x b'∈Qs
           rw[i7 hA b' x]
           exact ZO (Pd _
             (Zp.2 ⟨b',JR,YG _ _ _⟩))
        exact fun b hb=>hc hb
       have f2:∀ a'∈S',∀ b∈S,γ a' b∈Qs:=by
        intro a' vY
        have hc:S≤Qs.comap (γ a'):=by
         rw[hS]
         refine sup_le ?_ ?_
         · rw [ZE,UK]
           show γ a' x∈Qs
           exact ZO
             (Zp.2 ⟨a',vY,YG _ _ _⟩)
         · intro b' JR
           show γ a' b'∈Qs
           exact ZL (ZD ⟨a',vY,b',JR,rfl⟩)
        exact fun b hb=>hc hb
       have f3:∀ b∈S,S≤Qs.comap (γ.flip b):=by
        intro b hb
        rw[hS]
        refine sup_le ?_ ?_
        · rw[ZE,UK]
          show γ.flip b x∈Qs
          rw[YG]
          exact f1 b hb
        · intro a' vY
          show γ.flip b a'∈Qs
          rw[YG]
          exact f2 a' vY b hb
       have gX:zU γ S≤Qs:=by
        rw[zU,ZE]
        rintro _ ⟨a,ha,b,hb,rfl⟩
        have:= f3 b hb ha
        rw[Zd,YG]at this
        exact this
       have hR:ZB R≤ZB S':=
         YV _ (MonoidHom.subgroupMap_surjective (γ.flip x) S')
       calc ZB (zU γ S)≤ZB ↥Qs:=YK gX
         _≤ZB (zU γ S')*ZB R:=tq _ _
         _≤p^j'.choose 2*p^j':=Zt IH (hR.trans m_.le)
         _ = p^(j'+1).choose 2:=by
             rw[TA,TQ,XI,mul_comm]
         _≤p^j.choose 2:=Zk hp.pos (Nat.choose_le_choose 2 f9)
  have key:=main Zb k (by rw[Vd,WJ,
    Yq,hk])
  have e:zU γ (ZA ((Zb:Finset A):Set A))=
      ZA {w | ∃ a b:A,γ a b=w}:=by
    rw[Vd,WJ,zU]
    congr 1
    ext w
    simp
  rw[← e]
  exact key
lemma aaP [Finite L1] [Finite L2] {p δ:ℕ} (hp:p.Prime) (β:L1→*L1→*L2)
    (hA:h_ β) (d5:ZA (ZF (fun q:L1×L1=>β q.1 q.2))=⊤)
    (hd:ZB (powMonoidHom p:L1→*L1).range=p^δ):
    ZB (powMonoidHom p:L2→*L2).range≤p^δ.choose 2:=by
  classical
  set P:=(powMonoidHom p:L1→*L1).range with hP
  have aaW:∀ a:P,∃ x:L1,x^p=(a:L1):= fun a=>by
    obtain ⟨x,hx⟩:=Uq.1 a.2
    exact ⟨x,hx⟩
  let r :P→ L1:= fun a=>XT (aaW a)
  have hr :∀ a,r a^p=(a:L1):= fun a=>Yo (aaW a)
  have aeA:∀ k:L1,k^p=1→∀ b:P,β k (b:L1)=1:=by
   intro k hk b
   obtain ⟨y,hy⟩:=aaW b
   rw[← hy,map_pow, ← n9,hk,WO,Ur]
  let γ:P→*P→*L2:=Wl (fun a=> (β (r a)).comp P.subtype) (by
    intro a a'
    ext b
    simp only[Y5,Ue,XF]
    have hk:(r (a*a')*(r a*r a')⁻¹)^p=1:=by
     rw[OU,inv_pow,OU,hr,hr,hr]
     simp
    have h0:=aeA _ hk b
    simp only[YN,WA,XF,MonoidHom.inv_apply]at h0
    exact S7.mp h0)
  have hγ:∀ a b:P,γ a b=β (r a) (b:L1):= fun a b=>rfl
  have hAγ:h_ γ:=by
   intro a
   rw[hγ]
   conv_lhs=>rw[← hr a]
   rw[map_pow,hA (r a),one_pow]
  have hQ:(powMonoidHom p:L2→*L2).range≤ZA {w | ∃ a b:P,γ a b=w}:=by
    have h1:ZA (ZF (fun q:L1×L1=>β q.1 q.2))≤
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
        _=β (r ax^p) y:=(n9 β _ y p).symm
        _=β (x^p) y:=by rw[e1]
        _=(β x y)^p:=n9 β x y p
    rw[d5]at h1
    rintro _ ⟨z,rfl⟩
    exact h1 (ZQ z)
  calc ZB (powMonoidHom p:L2→*L2).range
      ≤ZB (ZA {w | ∃ a b:P,γ a b=w}):=YK hQ
    _≤p^δ.choose 2:=Dl hp γ hAγ hd
lemma E9 {L:Type*} [CommGroup L] [Finite L] {n:ℕ} (hn:0<n)
    (abZ:∀ z:L,z^n=1) (T:Finset L) (hT:ZA (T:Set L)=⊤):
    ZB L≤n^T.card:=by
 classical
 have main:∀ T:Finset L,ZB (ZA (T:Set L))≤n^T.card:=by
  intro T
  refine X5 T ?_ ?_
  · simp
  · intro x T hx ih
    rw [V5,Set.insert_eq,RQ,RG,
      if_neg hx,Xq,mul_comm]
    refine Wz (tq _ _) (Zt ?_ ih)
    rw[← Subgroup.zpowers_eq_closure,Oj]
    exact orderOf_le_of_pow_eq_one hn (abZ x)
 have h:=main T
 rwa[hT,Yq]at h
lemma acz [Finite L1] [Finite L2] {p δ:ℕ} (hp:p.Prime) (β:L1→*L1→*L2)
    (d5:ZA (ZF (fun q:L1×L1=>β q.1 q.2))=⊤)
    (hd:ZB (powMonoidHom p:L1→*L1).range=p^δ) (T:Finset L2)
    (hT:ZA (T:Set L2)=⊤):
    ZB L2≤p^((δ+1)*T.card):=by
  have hx:∀ x:L1,x^(p^(δ+1))=1:=by
   intro x
   have h1:(⟨x^p,x,rfl⟩:(powMonoidHom p:L1→*L1).range)^
       ZB (powMonoidHom p:L1→*L1).range=1:=Tz
   rw[hd]at h1
   have h2:= congrArg Y0 h1
   simp only[V7,RU]at h2
   rw[Vh,WP]
   exact h2
  have hz:∀ z:L2,z^(p^(δ+1))=1:=by
   have cT:ZA (ZF (fun q:L1×L1=>β q.1 q.2))≤
       (powMonoidHom (p^(δ+1)):L2→*L2).ker :=by
     rw[ZE]
     rintro _ ⟨⟨x,y⟩,rfl⟩
     show (β x y)^(p^(δ+1))=1
     rw[← n9,hx,WO,Ur]
   rw[d5]at cT
   intro z
   exact (Zm).1 (cT (ZQ z))
  have h:=E9 (Xl (S8 _ hp.ne_zero)) hz T hT
  rwa[← WP]at h
end BrLemma61
section BrGroup
variable {G:Type u} [Group G]
lemma zo {H:Type*} [Group H] (N:Subgroup H) [N.Normal] {x y:H}
    (h:x*y⁻¹∈N):ZG N x =ZG N y:=by
 have h1:ZG N (x*y⁻¹)=1:=by
  rw[← Zm,Yc]
  exact h
 rw[YN,WA]at h1
 exact S7.mp h1
lemma D4 {A B:Subgroup G} [(B.subgroupOf A).Normal]
    (h:∀ x∈A,∀ y∈A,⁅x,y⁆∈B) (a b:A⧸B.subgroupOf A):a*b=b*a:=by
 obtain ⟨x,rfl⟩:=YP (B.subgroupOf A) a
 obtain ⟨y,rfl⟩:=YP (B.subgroupOf A) b
 rw[← YN, ← YN]
 apply zo
 rw[ZU]
 show (x:G)*(y:G)*((y:G)*(x:G))⁻¹∈B
 have e:(x:G)*(y:G)*((y:G)*(x:G))⁻¹=⁅(x:G),(y:G)⁆:=by
  simp only[commutatorElement_def]
  group
 rw[e]
 exact h _ x.2 _ y.2
variable (G) in
def g9:Type u:=lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1)
variable (G) in
def pC:Type u:=lcs G 2⧸(lcs G 3).subgroupOf (lcs G 2)
noncomputable instance g9.instCommGroup:CommGroup (g9 G):=
  { (inferInstance:Group (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))) with
    mul_comm:=D4 (A:=lcs G 1) (B:=lcs G 2) (fun x hx y hy=>
      a9 (by norm_num) (d8 hx hy)) }
noncomputable instance pC.instCommGroup:CommGroup (pC G):=
  { (inferInstance:Group (lcs G 2⧸(lcs G 3).subgroupOf (lcs G 2))) with
    mul_comm:=D4 (A:=lcs G 2) (B:=lcs G 3) (fun x hx y hy=>
      a9 (by norm_num) (d8 hx hy)) }
instance g9.instFinite [Finite G]:Finite (g9 G):=
  inferInstanceAs (Finite (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1)))
instance pC.instFinite [Finite G]:Finite (pC G):=
  inferInstanceAs (Finite (lcs G 2⧸(lcs G 3).subgroupOf (lcs G 2)))
variable (G) in
noncomputable def gI:lcs G 1→*g9 G:=ZG ((lcs G 2).subgroupOf (lcs G 1))
variable (G) in
noncomputable def jY:lcs G 2→*pC G:=ZG ((lcs G 3).subgroupOf (lcs G 2))
lemma n6:Zu (gI G):=
  YP ((lcs G 2).subgroupOf (lcs G 1))
lemma j5 (w:lcs G 1):gI G w=1↔(w:G)∈lcs G 2:=by
 have hk:(gI G).ker=(lcs G 2).subgroupOf (lcs G 1):=
   Yc ((lcs G 2).subgroupOf (lcs G 1))
 rw[← Zm,hk,ZU]
lemma j7 (w:lcs G 2):jY G w=1↔(w:G)∈lcs G 3:=by
 have hk:(jY G).ker=(lcs G 3).subgroupOf (lcs G 2):=
   Yc ((lcs G 3).subgroupOf (lcs G 2))
 rw[← Zm,hk,ZU]
lemma Kt {a b:lcs G 1} (h:(a:G)*(b:G)⁻¹∈lcs G 2):
    gI G a=gI G b:=by
 have h1:gI G (a*b⁻¹)=1:=(j5 _).2 h
 rw[YN,WA]at h1
 exact S7.mp h1
lemma KM {a b:lcs G 2} (h:(a:G)*(b:G)⁻¹∈lcs G 3):
    jY G a=jY G b:=by
 have h1:jY G (a*b⁻¹)=1:=(j7 _).2 h
 rw[YN,WA]at h1
 exact S7.mp h1
def v7 (w:lcs G 1) (y:G):lcs G 2:=⟨⁅(w:G),y⁆,a8 w.2 y⟩
lemma Fo (x y z:G):
    gI G (cw x (y *z))=gI G (cw x y)*gI G (cw x z):=by
 rw[← YN]
 apply Kt
 show ⁅x,y *z⁆*(⁅x,y⁆*⁅x,z⁆)⁻¹∈lcs G 2
 rw[jW]
 have hc:⁅y,⁅x,z⁆⁆∈lcs G 2:=
   bD y (bD (n:=0) x (ZQ z))
 have e:⁅x,y⁆*⁅y,⁅x,z⁆⁆*⁅x,z⁆*(⁅x,y⁆*⁅x,z⁆)⁻¹=
     ⁅x,y⁆*⁅y,⁅x,z⁆⁆*⁅x,y⁆⁻¹:=by group
 rw[e]
 exact Tm inferInstance _ hc _
lemma Iq (x x' y:G):
    gI G (cw (x*x') y)=gI G (cw x y)*gI G (cw x' y):=by
 rw[mul_comm (gI G (cw x y)), ← YN]
 apply Kt
 show ⁅x*x',y⁆*(⁅x',y⁆*⁅x,y⁆)⁻¹∈lcs G 2
 rw[g6]
 have e:⁅x,⁅x',y⁆⁆*⁅x',y⁆*⁅x,y⁆*(⁅x',y⁆*⁅x,y⁆)⁻¹=⁅x,⁅x',y⁆⁆:=by group
 rw[e]
 exact bD x (bD (n:=0) x' (ZQ y))
lemma D5 (w:lcs G 1) (y z:G):
    jY G (v7 w (y *z))=jY G (v7 w y)*jY G (v7 w z):=by
 rw[← YN]
 apply KM
 show ⁅(w:G),y *z⁆*(⁅(w:G),y⁆*⁅(w:G),z⁆)⁻¹∈lcs G 3
 rw[jW]
 have hc:⁅y,⁅(w:G),z⁆⁆∈lcs G 3:=
   bD y (a8 w.2 z)
 have e:⁅(w:G),y⁆*⁅y,⁅(w:G),z⁆⁆*⁅(w:G),z⁆*(⁅(w:G),y⁆*⁅(w:G),z⁆)⁻¹=
     ⁅(w:G),y⁆*⁅y,⁅(w:G),z⁆⁆*⁅(w:G),y⁆⁻¹:=by group
 rw[e]
 exact Tm inferInstance _ hc _
lemma Fv (w w':lcs G 1) (y:G):
    jY G (v7 (w*w') y)=jY G (v7 w y)*jY G (v7 w' y):=by
 rw[mul_comm (jY G (v7 w y)), ← YN]
 apply KM
 show ⁅(w:G)*(w':G),y⁆*(⁅(w':G),y⁆*⁅(w:G),y⁆)⁻¹∈lcs G 3
 rw[g6]
 have e:⁅(w:G),⁅(w':G),y⁆⁆*⁅(w':G),y⁆*⁅(w:G),y⁆*
     (⁅(w':G),y⁆*⁅(w:G),y⁆)⁻¹=⁅(w:G),⁅(w':G),y⁆⁆:=by group
 rw[e]
 exact bD (w:G) (a8 w'.2 y)
noncomputable def xh (x:G):G→*g9 G:=
  Wl (fun y=>gI G (cw x y)) (fun y z=>Fo x y z)
noncomputable def wZ (w:lcs G 1):G→*pC G:=
  Wl (fun y=>jY G (v7 w y)) (fun y z=>D5 w y z)
lemma aaQ (x x':G):xh (x*x')=xh x*xh x':=by
 ext y
 rw[XF]
 exact Iq x x' y
lemma aaA (w w':lcs G 1):wZ (w*w')=wZ w*wZ w':=by
 ext y
 rw[XF]
 exact Fv w w' y
lemma Gh {A:Type*} [CommGroup A] (f f':G→*A):
    YU (f*f')=YU f*YU f':=by
 apply SK
 ext y
 simp only[Y5,XF,Abelianization.lift_apply_of]
variable (G) in
noncomputable def Cw:Abelianization G→*Abelianization G→*g9 G:=
  Abelianization.lift (Wl (fun x =>YU (xh x))
    (fun x x'=>by
      show YU (xh (x*x'))=
        YU (xh x)*YU (xh x')
      rw[aaQ,Gh]))
variable (G) in
noncomputable def IE:g9 G→*Abelianization G→*pC G:=
  QuotientGroup.lift ((lcs G 2).subgroupOf (lcs G 1))
    (MonoidHom.mk' (fun w=>YU (wZ w))
      (fun w w'=>by
        show YU (wZ (w*w'))=
          YU (wZ w)*YU (wZ w')
        rw[aaA,Gh]))
    (by
      intro w hw
      rw[Zm]
      apply SK
      ext y
      show jY G (v7 w y)=1
      rw[j7]
      rw[ZU]at hw
      exact a8 hw y)
lemma Bn (x y:G):
    Cw G (ZH x) (ZH y)=gI G (cw x y):=rfl
lemma rT (w:lcs G 1) (z:G):
    IE G (gI G w) (ZH z)=jY G (v7 w z):=rfl
lemma jG:Zu (ZH:G→*Abelianization G):=
  fun a=>QuotientGroup.induction_on a fun x => ⟨x,rfl⟩
instance ac7 [Finite G]:Finite (Abelianization G):=
  Zl _ jG
lemma NX:h_ (Cw G):=by
 intro a
 obtain ⟨x,rfl⟩:=jG a
 rw[Bn,j5]
 show ⁅x,x⁆∈lcs G 2
 rw[commutatorElement_self]
 exact Ym _
lemma Ea:
    ZA (ZF (fun q:Abelianization G×Abelianization G=>
      Cw G q.1 q.2))=⊤:=by
  set K:=ZA (ZF (fun q:Abelianization G×Abelianization G=>
      Cw G q.1 q.2)) with hK
  have hcw:∀ a b:G,cw a b∈K.comap (gI G):=by
   intro a b
   rw[Zd]
   exact ZD ⟨(ZH a,ZH b),rfl⟩
  have cT:commutator G≤(K.comap (gI G)).map (lcs G 1).subtype:=by
   rw[commutator_eq_closure,ZE]
   rintro _ ⟨a,b,rfl⟩
   exact Zp.2 ⟨cw a b,hcw a b,rfl⟩
  rw[Yn]
  intro q _
  obtain ⟨w,rfl⟩:=n6 q
  have hw:(w:G)∈commutator G:=by
   rw[dG]
   exact w.2
  obtain ⟨w',Gk,hww⟩:=Zp.1 (cT hw)
  have:w'=w:=Zn hww
  rw[← this]
  exact Gk
lemma Qm (a b c:G):
    ⁅⁅a,b⁆,b*c*b⁻¹⁆*⁅⁅b,c⁆,c*a*c⁻¹⁆*⁅⁅c,a⁆,a*b*a⁻¹⁆=1:=by
 simp only[commutatorElement_def]
 group
lemma qz {w:G} (hw:w∈lcs G 1) (y z:G):
    ⁅w,z⁆*⁅w,y *z*y⁻¹⁆⁻¹∈lcs G 3:=by
 have e:y *z*y⁻¹=⁅y,z⁆*z:=by
  simp only[commutatorElement_def]
  group
 rw[e,jW]
 have h1:⁅w,⁅y,z⁆⁆∈lcs G 3:=
   d8 (a:=1) (b:=1) hw (cI y z)
 have h2:⁅⁅y,z⁆,⁅w,z⁆⁆∈lcs G 3:=
   a9 (show 3≤1+2+1 by norm_num) (d8 (a:=1) (b:=2)
     (cI y z) (a8 hw z))
 have e2:⁅w,z⁆*(⁅w,⁅y,z⁆⁆*⁅⁅y,z⁆,⁅w,z⁆⁆*⁅w,z⁆)⁻¹=
     ⁅⁅y,z⁆,⁅w,z⁆⁆⁻¹*⁅w,⁅y,z⁆⁆⁻¹:=by group
 rw[e2]
 exact mul_mem (inv_mem h2) (inv_mem h1)
lemma aa9:f6 (Cw G) (IE G):=by
 intro a b c
 obtain ⟨x,rfl⟩:=jG a
 obtain ⟨y,rfl⟩:=jG b
 obtain ⟨z,rfl⟩:=jG c
 rw [Bn,Bn,Bn,rT,rT,rT, ← YN, ← YN,
   j7]
 show ⁅⁅x,y⁆,z⁆*⁅⁅y,z⁆,x⁆*⁅⁅z,x⁆,y⁆∈lcs G 3
 have h1:=qz (cI x y) y z
 have h2:=qz (cI y z) z x
 have h3:=qz (cI z x) x y
 have key:ZG (lcs G 3) (⁅⁅x,y⁆,z⁆*⁅⁅y,z⁆,x⁆*⁅⁅z,x⁆,y⁆)=1:=by
  rw [YN,YN,zo _ h1,zo _ h2,zo _ h3, ← YN, ← YN,
    Qm,WO]
 rwa[← Zm,Yc]at key
variable {p:ℕ} [hp:Fact p.Prime] [Finite G]
lemma y5:ZB (lcs G 1)=ZB (lcs G 2)*ZB (g9 G):=by
 have h1:=Zq ((lcs G 2).subgroupOf (lcs G 1))
 have h2:=Z9 (XQ
   (a9 (D:=G) (show 1≤2 by norm_num))).toEquiv
 rw[h2]at h1
 exact h1.symm
lemma aav (hG:IsPGroup p G):
    ZB (powMonoidHom p:g9 G→*g9 G).range *p^r2 p G=ZB (g9 G):=by
 have hQ:IsPGroup p (g9 G):=(hG.to_subgroup (lcs G 1)).to_quotient _
 have h1:(bZ p (g9 G)).index =p^ZP (g9 G):= oT hQ
 have h2:ZP (g9 G)=r2 p G:=nU hG
 have h3:bZ p (g9 G)=(powMonoidHom p:g9 G→*g9 G).range:=by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw[ZE]
      rintro _ ⟨g,rfl⟩
      exact ⟨g,rfl⟩
    · rw[Wa,YC]
      intro g1 _ g2 _
      rw[commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm g1 g2)]
      exact Ym _
  · rintro _ ⟨g,rfl⟩
    exact ZL (ZD ⟨g,rfl⟩)
 rw[h3,h2]at h1
 rw[← h1]
 exact Zq _
lemma FJ (hG:IsPGroup p G):
    ZB (powMonoidHom p:Abelianization G→*Abelianization G).range=
      p^kH p G:=by
 have hK:kS p G (bZ p G)=(powMonoidHom p:Abelianization G→*Abelianization G).range:=by
  apply le_antisymm _ YA
  refine sup_le ?_ YI
  rw[Subgroup.map_sup]
  refine sup_le ?_ ?_
  · rw[Xb,ZE]
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨ZH g,(map_pow ZH g p).symm⟩
  · rw[Subgroup.map_le_iff_le_comap]
    intro x hx
    rw[Zd]
    have h1:ZH x =1:=by
     rw[← Zm,X6]
     exact hx
    rw[h1]
    exact Ym _
 have hV:(kS p G (bZ p G)).index =p^ZP G:=z9 hG
 have hAb:ZB (Abelianization G)=p^(ZP G+kH p G):=by
  rw[← qw hG, ← dG]
  rfl
 have h1:=Zq (kS p G (bZ p G))
 rw[hV,hAb,hK,XI,mul_comm (p^ZP G)]at h1
 exact YF (Xl (S8 _ hp.out.ne_zero)) h1
lemma Ho (hG:IsPGroup p G):
    ZB (lcs G 1)≤ZB (lcs G 2)*p^(r2 p G+(kH p G).choose 2):=by
 have h61:=aaP hp.out (Cw G) NX Ea (FJ hG)
 rw[y5, ← aav hG,XI,mul_comm (p^r2 p G)]
 exact Vq _ (Za _ h61)
lemma Ll (hG:IsPGroup p G):
    ZB (lcs G 1)≤ZB (lcs G 2)*p^(r2 p G*(kH p G+1)):=by
 obtain ⟨T,J4,hT⟩:=Sj (g9 G)
 have h:=acz hp.out (Cw G) Ea (FJ hG) T hT
 have hr :ZP (g9 G)=r2 p G:=nU hG
 rw[J4,hr,mul_comm]at h
 rw[y5]
 exact Vq _ h
end BrGroup
section BrTransport
variable {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2] [CommGroup L3]
noncomputable def rS (e1:Abelianization G≃*L1) (e2:g9 G≃*L2):L1→*L1→*L2:=
  MonoidHom.mk' (fun x => (e2.toMonoidHom.comp (Cw G (e1.symm x))).comp e1.symm.toMonoidHom)
    (fun x x'=>by
      ext z
      simp[Y5,XF,YN])
noncomputable def vI (e1:Abelianization G≃*L1) (e2:g9 G≃*L2) (e3:pC G≃*L3):
    L2→*L1→*L3:=
  MonoidHom.mk' (fun x => (e3.toMonoidHom.comp (IE G (e2.symm x))).comp e1.symm.toMonoidHom)
    (fun x x'=>by
      ext z
      simp[Y5,XF,YN])
variable (e1:Abelianization G≃*L1) (e2:g9 G≃*L2) (e3:pC G≃*L3)
lemma qW (x y:L1):rS e1 e2 x y=e2 (Cw G (e1.symm x) (e1.symm y)):=rfl
lemma rG (z:L2) (x:L1):vI e1 e2 e3 z x =e3 (IE G (e2.symm z) (e1.symm x)):=
  rfl
lemma Ez (a b:G):
    rS e1 e2 (e1 (ZH a)) (e1 (ZH b))=e2 (gI G (cw a b)):=by
 rw[qW,Yz,Yz,Bn]
lemma aah (w:lcs G 1) (c:G):
    vI e1 e2 e3 (e2 (gI G w)) (e1 (ZH c))=e3 (jY G (v7 w c)):=by
 rw[rG,Yz,Yz,rT]
lemma ach:h_ (rS e1 e2):=by
 intro x
 rw[qW,NX,WO]
lemma Jj:f6 (rS e1 e2) (vI e1 e2 e3):=by
 intro x y z
 rw [qW,qW,qW,rG,rG,rG,
   Yz,Yz,Yz,
   ← YN e3, ← YN e3,aa9 (G:=G) (e1.symm x) (e1.symm y) (e1.symm z),WO]
lemma ME {G':Type u} [Group G'] (e1':Abelianization G'≃*L1)
    (e2':g9 G'≃*L2) (hT:rS e1 e2=rS e1' e2') {ι:Type*} (a:ι→G) (a':ι→G')
    (ha:∀ i,e1 (ZH (a i))=e1' (ZH (a' i))) (j k:ι):
    e2 (gI G (cw (a j) (a k)))=e2' (gI G' (cw (a' j) (a' k))):=by
 rw[← Ez e1 e2, ← Ez e1' e2',hT,ha j,ha k]
lemma MO {G':Type u} [Group G'] (e1':Abelianization G'≃*L1)
    (e2':g9 G'≃*L2) (e3':pC G'≃*L3) (hT:vI e1 e2 e3=vI e1' e2' e3')
    (w:lcs G 1) (w':lcs G' 1) (hw:e2 (gI G w)=e2' (gI G' w')) (c:G) (c':G')
    (hc:e1 (ZH c)=e1' (ZH c')):
    e3 (jY G (v7 w c))=e3' (jY G' (v7 w' c')):=by
 rw[← aah e1 e2 e3, ← aah e1' e2' e3',hT,hw,hc]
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
    Set (Quotient (Zi FiniteGrp.{0})):=
  Y6 (Zi FiniteGrp.{0}) '' eO m r1 r2 s lam m2 m3 r3
def lG (r1 r2 r3 lam m2 m3:ℕ):ℕ:=
  (r1*m2+(r1 - 1)*lam)+(r2*m3+(r2 - 1)*(m2 - m3 - r2))+(r3 - 1)*(m3 - r3)
noncomputable def lB (r1 r2 s m2 m3 b2:ℕ):ℝ:=
  ((r1.choose 2:ℝ) - r2)*m2+
    (b2:ℝ)*((s:ℝ)*((r2:ℝ)+m3 - b2+1) - ((r1 - s).choose 2:ℝ))
def zA (r1 r2 s lam m2 m3:ℕ):Prop:=
  2 ≤ s∧s≤ r1∧s - 1≤ r2∧r2≤ s.choose 2∧m2 - m3 - r2≤lam.choose 2∧
    m2 - m3≤ r2*(lam+1)
def Mv:Prop:=
  ∀ m r1 r2 s lam m2 m3 r3:ℕ,¬ zA r1 r2 s lam m2 m3→
    fG m r1 r2 s lam m2 m3 r3= ∅
end CNT3Defs
section CNT3Bridge
variable (G:Type u) [Group G] [Finite G]
noncomputable def zG:ℕ:=
  sInf {k | ∃ H:Subgroup G,lcs G 1=⁅H,H⁆⊔lcs G 2∧ZP H=k}
lemma H7 (H:Subgroup G):⁅H,H⁆⊔lcs G 2≤lcs G 1:=by
 refine sup_le ?_ (a9 (by norm_num))
 rw[← dG,Wa]
 exact XK le_top le_top
lemma A9:zG G=b8 G:=by
 apply le_antisymm
 · have d6:{k | ∃ u:Fin k→G,
       lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
         lcs G 2}.Nonempty:=by
     let e:Fin (ZB G)→G:=(WI G).symm
     have he:ZF e=W5:=TK _
     refine ⟨ZB G,e,?_⟩
     rw[he,WJ]
     exact Wq
   obtain ⟨u,hu⟩:=Wt d6
   have cO:ZP (ZA (ZF u))∈
       {k | ∃ H:Subgroup G,lcs G 1=⁅H,H⁆⊔lcs G 2∧ZP H=k}:=
     ⟨_,le_antisymm hu (H7 G _),rfl⟩
   have h1:=Wi cO
   have h2:=(R6 (congrArg ZA (wn u))).le.trans
     (wJ (Cv u) _)
   unfold zG b8
   exact h1.trans h2
 · have afh:{k | ∃ H:Subgroup G,lcs G 1=⁅H,H⁆⊔lcs G 2∧ZP H=k}.Nonempty:=
     ⟨_,⊤,(sup_eq_left.mpr (a9 (by norm_num):lcs G 2≤lcs G 1)).symm,rfl⟩
   obtain ⟨H,hH,hk⟩:=Wt afh
   obtain ⟨x,hx⟩:=nV H
   unfold zG b8
   apply Wi
   refine ⟨fun i=>x i.val,?_⟩
   have e:ZF (fun i:Fin (sInf {k | ∃ H:Subgroup G,
       lcs G 1=⁅H,H⁆⊔lcs G 2∧ZP H=k})=>x i.val)=
       x '' ZI (ZP H):=by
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
lemma Bv [Fact (Xi 2)] (hG:IsPGroup 2 G):
    ZP (lcs G 1⧸(lcs G 2).subgroupOf (lcs G 1))=r2 2 G:=
  nU hG
lemma w7 [Fact (Xi 2)] (hG:IsPGroup 2 G) (lam:ℕ):
    (lcs G 1).index =2^(ZP G+lam)↔kH 2 G=lam:=by
 constructor
 · intro h
   have h':=(qw hG).symm.trans h
   have:=Zj (UE 2) h'
   omega
 · rintro rfl
   exact qw hG
end CNT3Bridge
section CNT3Mem
variable {m r1 r2 s lam m2 m3 r3:ℕ}
lemma ju [Fact (Xi 2)] (G:FiniteGrp.{0}):
    G ∈ eO m r1 r2 s lam m2 m3 r3↔
      ZB G=2^m∧lcs G 2≠⊥∧lcs G 3=⊥∧ZP G=r1∧OMA.SimsLite.r2 2 G=r2∧
        b8 G=s∧kH 2 G=lam∧ZB (lcs G 1)=2^m2∧
        ZB (lcs G 2)=2^m3∧ZP (lcs G 2)=r3:=by
 unfold eO
 constructor
 · rintro ⟨hc,h3,h4,gC,qP,hs,GZ,s7,F6,hr3⟩
   have hp:IsPGroup 2 G:=Z8 hc
   refine ⟨hc,h3,h4,gC,(Bv hp).symm.trans qP,
     (A9 G).symm.trans hs,?_,s7,F6,hr3⟩
   have h:(lcs G 1).index =2^(ZP G+lam):=by
    rw[gC]
    exact GZ
   exact (w7 hp lam).mp h
 · rintro ⟨hc,h3,h4,gC,qP,hs,hl,s7,F6,hr3⟩
   have hp:IsPGroup 2 G:=Z8 hc
   refine ⟨hc,h3,h4,gC,(Bv hp).trans qP,(A9 G).trans hs,?_,
     s7,F6,hr3⟩
   have h:=(w7 hp lam).mpr hl
   rw[gC]at h
   exact h
lemma t9 {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s lam m2 m3 r3):
    m=r1+lam+m2:=by
 obtain ⟨hc, -, -, -, -, -,GZ,s7, -, -⟩:=hG
 have h:=Zq ((⊤:Subgroup G).lowerCentralSeries 1)
 rw[GZ,s7,hc, ← XI]at h
 have:=Zj (UE 2) h
 omega
lemma oK:(fG m r1 r2 s lam m2 m3 r3).Finite:=by
 unfold fG
 refine KY (m:=m) ZM _ ?_
 intro G hG
 refine ⟨hG.1,?_⟩
 intro h
 apply hG.2.1
 rw[eq_bot_iff, ← h]
 exact a9 (by norm_num)
end CNT3Mem
section Mv
lemma zP [Fact (Xi 2)] {G:Type u} [Group G] [Finite G] {m:ℕ}
    (cZ:ZB G=2^m) (h3:lcs G 2≠⊥):
    2 ≤b8 G∧b8 G≤ZP G∧b8 G - 1≤ r2 2 G∧
      r2 2 G≤(b8 G).choose 2∧
      ZB (lcs G 1)≤ZB (lcs G 2)*2^(r2 2 G+(kH 2 G).choose 2)∧
      ZB (lcs G 1)≤ZB (lcs G 2)*2^(r2 2 G*(kH 2 G+1)):=by
 have hG:IsPGroup 2 G:=Z8 cZ
 have w8:lcs G 1≠⊥:=by
  intro h
  apply h3
  rw[eq_bot_iff, ← h]
  exact a9 (by norm_num)
 obtain ⟨u,d,X,r,bR, -⟩:=r6 ZM cZ w8
 obtain ⟨h1,h2,h3'⟩:=Alt2.Je (p:=2) hG
 exact ⟨bR,h3',by omega,h2,Ho hG,Ll hG⟩
variable {m r1 r2 s lam m2 m3 r3:ℕ}
lemma xZ {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s lam m2 m3 r3):
    zA r1 r2 s lam m2 m3:=by
 have:Fact (Xi 2):=⟨ZM⟩
 have hG':=(ju G).mp hG
 obtain ⟨hc,h3, -,gC,qP,hs,hl,s7,F6, -⟩:=hG'
 obtain ⟨c1,c2,c3,c4,c5,c6⟩:=zP hc h3
 rw[hs]at c1 c2 c3 c4
 rw[gC]at c2
 rw[qP]at c3 c4 c5 c6
 rw[hl]at c5 c6
 rw[s7,F6, ← XI]at c5 c6
 have e5:= OMA.SimsLite.g8 (p:=2) (UE 2) c5
 have e6:= OMA.SimsLite.g8 (p:=2) (UE 2) c6
 refine ⟨c1,c2,c3,c4,?_,?_⟩<;>omega
end Mv
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section Mult3Defs
def fq (m r1 r2 s lam m2 m3 r3 z k:ℕ):Set FiniteGrp.{0}:=
  {G | G ∈ eO m r1 r2 s lam m2 m3 r3∧
    ∃ H : Subgroup G,(⊤:Subgroup G).lowerCentralSeries 1=
        ⁅H,H⁆⊔(⊤:Subgroup G).lowerCentralSeries 2∧ZP H=s∧
      Nat.card {g:G//∀ h∈H,⁅g,h⁆∈(⊤:Subgroup G).lowerCentralSeries 2⊔
          ZA (ZF (fun x:(⊤:Subgroup G).lowerCentralSeries 1=>
            (x:G)^2))}*2^r1=2^k*ZB G∧
      ∃ A B:Subgroup G,(⊤:Subgroup G).lowerCentralSeries 1≤A∧
        (⊤:Subgroup G).lowerCentralSeries 1≤B∧
        A⊓B=(⊤:Subgroup G).lowerCentralSeries 1∧A⊔B=⊤∧H≤B∧
        (∀ a∈A,a^2∈(⊤:Subgroup G).lowerCentralSeries 1)∧
        ZB A=2^z*2^m2}
def iQ (m r1 r2 s lam m2 m3 r3 z k:ℕ):
    Set (Quotient (Zi FiniteGrp.{0})):=
  Y6 (Zi FiniteGrp.{0}) ''
    fq m r1 r2 s lam m2 m3 r3 z k
end Mult3Defs
section Mult3Bridge
variable {m r1 r2 s lam m2 m3 r3 z k:ℕ}
lemma lM:fq m r1 r2 s lam m2 m3 r3 z k⊆eO m r1 r2 s lam m2 m3 r3:=
  fun _ hG=>hG.1
lemma sO:
    iQ m r1 r2 s lam m2 m3 r3 z k⊆fG m r1 r2 s lam m2 m3 r3:=
  TI lM
lemma Ds:(iQ m r1 r2 s lam m2 m3 r3 z k).Finite:=
  oK.subset sO
end Mult3Bridge
namespace Mult3
open Module
section CoreCent
variable {F V W:Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
def dV (B:V→ₗ[F] V→ₗ[F] W) (U:Submodule F V):Submodule F V where
  carrier :={v | ∀ u∈U,B v u=0}
  add_mem':=by
    intro a b ha hb u hu
    rw[map_add,Wf,ha u hu,hb u hu,add_zero]
  zero_mem':=by
    intro u _
    rw[map_zero,LinearMap.zero_apply]
  smul_mem':=by
    intro c a ha u hu
    rw[map_smul,Rh,ha u hu,smul_zero]
lemma oz {B:V→ₗ[F] V→ₗ[F] W} {U:Submodule F V} {v:V}:
    v∈dV B U↔∀ u∈U,B v u=0:=Vt
lemma z4 (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) (x y:V):
    B x y= - B y x:=by
 have h:=hB (x+y)
 simp only[map_add,Wf,hB,zero_add,add_zero]at h
 exact eq_neg_of_add_eq_zero_right h
lemma Dm [FiniteDimensional F V] (B:V→ₗ[F] V→ₗ[F] W)
    (hB:∀ x,B x x =0) (U:Submodule F V) (hU:Alt2.jz B U)
    (oD:∀ U':Submodule F V,Alt2.jz B U'→ finrank F U≤finrank F U'):
    dV B U⊓U=⊥:=by
 rw[eq_bot_iff]
 intro v hv
 rw[WL]
 by_contra hv0
 obtain ⟨hvK,hvU⟩:=WM.mp hv
 have ad1:= oz.mp hvK
 have ae3:(⟨v,hvU⟩:U)≠0:=by
  intro h
  apply hv0
  have:= congrArg Y0 h
  exact this
 obtain ⟨C,hC⟩:=Wm (F ∙ (⟨v,hvU⟩:U))
 have BL:finrank F (F ∙ (⟨v,hvU⟩:U))+finrank F C= finrank F U:=
   Wn hC
 rw[finrank_span_singleton ae3]at BL
 have KD:finrank F (C.map U.subtype)= finrank F C:=Submodule.finrank_map_subtype_eq U C
 have acW:∀ c∈C.map U.subtype,c∈U:=by
  intro c hc
  obtain ⟨c', -,rfl⟩:=Xk.mp hc
  exact c'.2
 have adU:∀ x∈U,∃ a:F,∃ c∈C.map U.subtype,x =a•v+ c:=by
  intro x hx
  have cO:(⟨x,hx⟩:U)∈(F ∙ (⟨v,hvU⟩:U))⊔C:=by
   rw[hC.sup_eq_top]
   exact XE
  obtain ⟨y,hy,c,hc,hyc⟩:=TU.mp cO
  obtain ⟨a,rfl⟩:=Submodule.mem_span_singleton.mp hy
  refine ⟨a,(c:V),Wj hc,?_⟩
  have:= congrArg Y0 hyc
  rw[Submodule.coe_add,Submodule.coe_smul]at this
  exact this.symm
 have hsk:∀ y∈U,B y v=0:=by
  intro y hy
  rw[z4 B hB y v,ad1 y hy,neg_zero]
 have hG':Alt2.jz B (C.map U.subtype):=by
  unfold Alt2.jz at hU⊢
  rw[Yn, ← hU,YJ]
  rintro w ⟨x,hx,y,hy,rfl⟩
  obtain ⟨a,c1,l7,rfl⟩:=adU x hx
  obtain ⟨b,c2,vP,rfl⟩:=adU y hy
  have e:B (a•v+ c1) (b•v+ c2)=B c1 c2:=by
   simp only[map_add,map_smul,Wf,Rh,hB v,
     ad1 c2 (acW c2 vP),hsk c1 (acW c1 l7),smul_zero,zero_add,add_zero]
  rw[e]
  exact Z3 ⟨c1,l7,c2,vP,rfl⟩
 have:= oD _ hG'
 omega
end CoreCent
section Prop131
variable {F V W:Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
def AH (B:V→ₗ[F] V→ₗ[F] W) {s z:ℕ} (u:Fin s→V) (x:Fin z→V):
    Fin z→Fin s→ W:=
  fun l j=>B (u j) (x l)
lemma zH (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) {s z:ℕ}
    (u:Fin s→V) {x y:Fin z→V} (h:AH B u x =AH B u y) (l:Fin z):
    x l - y l∈dV B (ZS F (ZF u)):=by
 rw[oz]
 have cT:ZS F (ZF u)≤WH (B (x l - y l)):=by
  rw[YJ]
  rintro _ ⟨j,rfl⟩
  have hj:B (u j) (x l)=B (u j) (y l):= congrFun (congrFun h l) j
  show B (x l - y l) (u j)=0
  rw[z4 B hB (x l - y l) (u j),map_sub,hj,sub_self,neg_zero]
 intro w hw
 exact WK.mp (cT hw)
lemma jQ {α β:Type*} [Finite α] (f:α→β) (M:ℕ)
    (h:∀ a:α,ZB {a':α//f a'= f a}≤M):
    ZB α≤ZB (ZF f)*M:=by
 classical
 have:=SD α
 have h1:=Finset.card_le_mul_card_image (f:= f) (Zb:Finset α) M (by
  intro b hb
  obtain ⟨a, -,rfl⟩:=X8.mp hb
  have e:(Zb.filter fun x =>f x = f a).card=ZB {a':α//f a'= f a}:=by
    rw[YD,R4]
  rw[e]
  exact h a)
 have e2:ZB (ZF f)=(Zb.image f).card:=by
  rw [show ZF f=((Zb.image f:Finset β):Set β) by
    rw[SJ,Vd,RZ],WB,
    Xy]
 rw[Y9, ← YD]at h1
 rw[e2,mul_comm]
 exact h1
lemma K9 {q:ℕ} (hq:2≤q) (z:ℕ):
    q^(z*(z - 1))≤∏ i:Fin z,(q^z - q^(i:ℕ)):=by
 have key:∀ A B X:ℕ,2*X≤A→B≤X→X≤A - B:=by
  intro A B X h1 h2
  omega
 have hi:∀ i∈(Zb:Finset (Fin z)),q^(z - 1)≤q^z - q^(i:ℕ):=by
  intro i _
  have h1:q^(i:ℕ)≤q^(z - 1):=Zk (by omega) (by omega)
  have h2:q^z=q*q^(z - 1):=by
   rw[← Vh]
   congr 1
   have:=i.2
   omega
  have h3:2*q^(z - 1)≤q*q^(z - 1):=Za _ hq
  exact key _ _ _ (h2▸h3) h1
 calc q ^(z*(z - 1))=∏ _i:Fin z,q^(z - 1):=by
       rw[Finset.prod_const,Y9,Z4, ← WP,mul_comm]
   _≤∏ i:Fin z,(q^z - q^(i:ℕ)):=U3 hi
lemma Nc [Fintype F] [Finite V] (Z:Submodule F V):
    ZB F^(finrank F Z*(finrank F Z - 1))≤
      ZB {x:Fin (finrank F Z)→Z//LinearIndependent F x}:=by
 rw [card_linearIndependent (K:=F) (V:=Z) (k:= finrank F Z) YI,
   YD]
 exact K9 (Fintype.one_lt_card) _
lemma Jx [Fintype F] [Finite V] [FiniteDimensional F V]
    (B:V→ₗ[F] V→ₗ[F] W) (hB:∀ x,B x x =0) {s:ℕ} (u:Fin s→V)
    (Z:Submodule F V):
    Nat.card F^(finrank F Z*(finrank F Z - 1))≤
      ZB (ZF (fun x:{x:Fin (finrank F Z)→Z//LinearIndependent F x}=>
        AH B u (fun l=> (x.1 l:V))))*
        ZB F^(finrank F Z*finrank F (dV B (ZS F (ZF u)))):=by
  set K:=dV B (ZS F (ZF u))
  set f:= fun x:{x:Fin (finrank F Z)→Z//LinearIndependent F x}=>
    AH B u (fun l=> (x.1 l:V))
  have oC : ∀ a,ZB {a'//f a'= f a}≤ZB F^(finrank F Z*finrank F K):=by
   intro a
   let g:{a'//f a'= f a}→(Fin (finrank F Z)→K):= fun y l=>
     ⟨(y.1.1 l:V) - (a.1 l:V),zH B hB u y.2 l⟩
   have hg:Zw g:=by
    intro y y' Km
    apply Zn
    apply Zn
    funext l
    have h1:= congrArg Y0 (congrFun Km l)
    have h2:(y.1.1 l:V)=(y'.1.1 l:V):=sub_left_injective h1
    exact Zn h2
   calc Nat.card {a'//f a'= f a}≤ZB (Fin (finrank F Z)→K):=
         Z7 g hg
     _ = ZB F^(finrank F Z*finrank F K):=by
         rw [Xz,Xx,YO (K:=F) (V:=K),
           ← WP,mul_comm]
  exact (Nc Z).trans (jQ f _ oC)
end Prop131
section Rem64
variable {F X Y:Type*} [Field F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
end Rem64
section Cor141
lemma Nr {ι α:Type*} [DecidableEq α] (S:Finset ι) (P:ι→Finset α)
    (CH:∀ x∈S,∀ y∈S,x≠y→Disjoint (P x) (P y)) (E:Finset α)
    (gX:∀ i∈S,P i⊆E) (T:ℕ) (hT:∀ i∈S,T≤(P i).card):
    S.card*T≤E.card:=by
 calc S.card*T=∑ _i∈S,T:=by rw[XB,smul_eq_mul]
   _≤∑ i∈S,(P i).card:=YS hT
   _=(S.biUnion P).card:=(Finset.card_biUnion CH).symm
   _≤E.card:=Vf (Finset.biUnion_subset.mpr gX)
lemma Fp (r1 r2 s z k:ℝ):
    (k*(r1 - k) - s*k*r2) - (z^2 - z*k)= - z^2+k*(r1+z - k - s*r2):=by
 ring
end Cor141
end Mult3
namespace Mult3
open Module
section GroupCore
variable {p:ℕ} [Fact p.Prime] {G:Type u} [Group G]
def bT {k:ℕ} (u:Fin k→G):Submodule (ZMod p) (Additive (VQ p G)):=
  ZS (ZMod p) (ZF (fun i=>ZC (b9 p G (u i))))
lemma BV (x:Additive (VQ p G)):cD (p:=p) (G:=G) x x =0:=FK x
lemma yJ {k:ℕ} (u:Fin k→G) {h:G}
    (hh:h∈ZA (ZF u)):
    ZC (b9 p G h)∈bT (p:=p) u:=by
 have cT:ZA (ZF u)≤Alt2.aax (p:=p) (bT (p:=p) u):=by
  rw[ZE]
  rintro _ ⟨i,rfl⟩
  exact Z3 ⟨i,rfl⟩
 exact cT hh
lemma xW {k:ℕ} (u:Fin k→G) (g:G):
    (∀ h∈ZA (ZF u),⁅g,h⁆∈pN p G)↔
      ZC (b9 p G g)∈dV (cD (p:=p) (G:=G)) (bT (p:=p) u):=by
 constructor
 · intro hg
   rw[oz]
   have cT:bT (p:=p) u≤
       WH (cD (p:=p) (G:=G) (ZC (b9 p G g))):=by
    unfold bT
    rw[YJ]
    rintro _ ⟨i,rfl⟩
    show ZC (b9 p G (u i))∈
      WH (cD (p:=p) (G:=G) (ZC (b9 p G g)))
    rw [WK,t6,
      qu (a:= cw g (u i)) (hg (u i) (ZD ⟨i,rfl⟩))]
    rfl
   intro w hw
   exact WK.mp (cT hw)
 · intro hg h hh
   have h0:=(oz.mp hg) _ (yJ (p:=p) u hh)
   rw[t6]at h0
   have h1:jF p G (cw g h)=1:= congrArg ZK h0
   have h2:cw g h∈(jF p G).ker :=Zm.mpr h1
   rw[Ew,ZU]at h2
   exact h2
lemma jq [Finite G] (hG:IsPGroup p G) {k:ℕ} (u:Fin k→G)
    (dC:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
      lcs G 2) (hk:k=b8 G):
    dV (cD (p:=p) (G:=G)) (bT (p:=p) u)⊓bT (p:=p) u=⊥∧
      finrank (ZMod p) (bT (p:=p) u)=k:=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yv (ZMod p) (Additive (VQ p G)):=inferInstance
 have d5:Alt2.jz (cD (p:=p) (G:=G)) (bT (p:=p) u):=
   Alt2.yZ (p:=p) u dC
 have adp:∀ U':Submodule (ZMod p) (Additive (VQ p G)),
     Alt2.jz (cD (p:=p) (G:=G)) U'→k≤finrank (ZMod p) U':=by
  intro U' KD
  rw[hk, ← Alt2.w5 (p:=p) hG]
  exact Wi ⟨U',rfl,KD⟩
 have hup:finrank (ZMod p) (bT (p:=p) u)≤k:=by
  have h2:finrank (ZMod p) (bT (p:=p) u)≤Zy (Fin k):=
    finrank_range_le_card (fun i=>ZC (b9 p G (u i)))
  rw[Z4]at h2
  exact h2
 have heq:finrank (ZMod p) (bT (p:=p) u)=k:=le_antisymm hup (adp _ d5)
 refine ⟨Dm _ BV _ d5 ?_,heq⟩
 intro U' KD
 rw[heq]
 exact adp U' KD
lemma wL [Finite G] (hG:IsPGroup p G) {k:ℕ} (u:Fin k→G)
    (dC:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
      lcs G 2) (hk:k=b8 G):
    finrank (ZMod p) (dV (cD (p:=p) (G:=G)) (bT (p:=p) u))+b8 G≤
      ZP G:=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yv (ZMod p) (Additive (VQ p G)):=inferInstance
 obtain ⟨s9,BL⟩:=jq hG u dC hk
 have h:=Yp
   (dV (cD (p:=p) (G:=G)) (bT (p:=p) u)) (bT (p:=p) u)
 rw[s9,finrank_bot,BL]at h
 have h2:=Rd
   (dV (cD (p:=p) (G:=G)) (bT (p:=p) u)⊔bT (p:=p) u)
 rw[Mm hG]at h2
 omega
def QY {k:ℕ} (u:Fin k→G):Subgroup (VQ p G) where
  carrier :={x | ZC x∈dV (cD (p:=p) (G:=G)) (bT (p:=p) u)}
  mul_mem':=by
    intro a b ha hb
    exact (dV (cD (p:=p) (G:=G)) (bT (p:=p) u)).add_mem ha hb
  one_mem':=(dV (cD (p:=p) (G:=G)) (bT (p:=p) u)).zero_mem
  inv_mem':=by
    intro a ha
    exact (dV (cD (p:=p) (G:=G)) (bT (p:=p) u)).neg_mem ha
lemma o_ [Finite G] (hG:IsPGroup p G) {k:ℕ} (u:Fin k→G):
    Nat.card {g:G//∀ h∈ZA (ZF u),⁅g,h⁆∈pN p G}*
        p^ZP G=
      p ^finrank (ZMod p) (dV (cD (p:=p) (G:=G)) (bT (p:=p) u))*
        ZB G:=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yv (ZMod p) (Additive (VQ p G)):=inferInstance
 set KS:=QY (p:=p) u
 have e1:ZB {g:G//∀ h∈ZA (ZF u),⁅g,h⁆∈pN p G}=
     ZB (KS.comap (b9 p G)):=
   Z9 (Equiv.subtypeEquivRight (q:= fun g=>g∈KS.comap (b9 p G))
     (fun g=> (xW (p:=p) u g).trans Vt))
 have e2:=Zq (KS.comap (b9 p G))
 have e3:(KS.comap (b9 p G)).index =KS.index:=
   Ww (H:=KS) cV
 have e4:=Zq KS
 rw[z9 hG]at e4
 let eK:KS≃dV (cD (p:=p) (G:=G)) (bT (p:=p) u):=
   { toFun:= fun x => ⟨ZC x.1,x.2⟩
     invFun:= fun x => ⟨ZK x.1,x.2⟩
     left_inv:= fun _=>rfl
     right_inv:= fun _=>rfl }
 have e5:ZB KS=
     p^finrank (ZMod p) (dV (cD (p:=p) (G:=G)) (bT (p:=p) u)):=by
  rw[Z9 eK,YO (K:=ZMod p),Xf]
 rw[e1, ← e4,e5, ← e2,e3]
 ring
end GroupCore
section Mult3Group
variable {m r1 r2 s lam m2 m3 r3 z k:ℕ}
lemma IG {G:FiniteGrp.{0}} (hG:G∈fq m r1 r2 s lam m2 m3 r3 z k):
    k+s≤ r1:=by
 have:Fact (Xi 2):=⟨ZM⟩
 obtain ⟨hc,H,hH,FU,hK, -⟩:=hG
 obtain ⟨cZ, -, -,gC, -,hs, -⟩:=(ju G).mp hc
 have hP:IsPGroup 2 G:=Z8 cZ
 obtain ⟨x,hx⟩:=nV H
 let u:Fin s→G:= fun i=>x i.val
 have hu:ZA (ZF u)=H:=by
  have e:ZF u=x '' ZI (ZP H):=by
   rw[FU]
   ext y
   constructor
   · rintro ⟨i,rfl⟩
     exact ⟨i.val,i.isLt,rfl⟩
   · rintro ⟨i,hi,rfl⟩
     exact ⟨⟨i,hi⟩,rfl⟩
  rw[e,hx]
 have dC:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
     lcs G 2:=by
  rw[hu]
  exact hH.le
 have k4:=wL hP u dC hs.symm
 have uL:= o_ hP u
 rw[hu,gC]at uL
 have heq:2^k*ZB G=2^finrank (ZMod 2)
     (dV (cD (p:=2) (G:=G)) (bT (p:=2) u))*ZB G:=
   hK.symm.trans uL
 have mO:0<ZB G:=XJ
 have h2:=YF mO heq
 have h3:=Zj (UE 2) h2
 rw[gC,hs]at k4
 omega
end Mult3Group
section Summand
variable {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Group G]
lemma jS:Zu (ZH:G→*Abelianization G):=by
 intro x
 obtain ⟨g,hg⟩:=Z1 (x:G⧸commutator G)
 exact ⟨g,hg⟩
lemma jX {g:G}:ZH g=1↔g∈lcs G 1:=by
 rw[← Zm,X6,dG]
lemma qN {g:G} (hg:g∈lcs G 1):b9 p G g=1:=by
 rw[← Zm,Bc]
 exact oE (p:=p) (G:=G) (by rw[dG]; exact hg)
lemma uW:ZB (Abelianization G)=(lcs G 1).index:=
  (rfl:ZB (Abelianization G)=(commutator G).index).trans
    (congrArg Subgroup.index dG)
abbrev lU (p:ℕ) (G:Type u) [Group G]:Subgroup (Abelianization G):=
  (powMonoidHom p:Abelianization G→*Abelianization G).ker
lemma aal (x:lU p G):(x:Abelianization G)^p=1:=Zm.mp x.2
lemma abw (x:Additive (lU p G)):p•x =0:=by
 show ZC (ZK x^p)=ZC 1
 have h:ZK x^p=1:=Zn (by
  rw[V7,RU]
  exact aal _)
 rw[h]
instance aes:Module (ZMod p) (Additive (lU p G)):=
  letI:NeZero p:=⟨hp.out.ne_zero⟩
  Vi abw
def eJ:Additive (lU p G)→ₗ[ZMod p] Additive (VQ p G):=
  AddMonoidHom.toZModLinearMap p (MonoidHom.toAdditive
    ((ZG (kS p G (bZ p G))).comp (lU p G).subtype))
lemma QQ (x:Additive (lU p G)):
    eJ x =ZC (ZG (kS p G (bZ p G))
      ((ZK x:lU p G):Abelianization G)):=rfl
lemma QG {w:Additive (lU p G)} {g:G}
    (h:((ZK w:lU p G):Abelianization G)=ZH g):
    eJ w=ZC (b9 p G g):=
  (QQ w).trans
    (congrArg (fun y=>ZC (ZG (kS p G (bZ p G)) y)) h)
def kN (Z:Submodule (ZMod p) (Additive (lU p G))):Subgroup (Abelianization G) where
  carrier :={x | ∃ w∈Z,((ZK w:lU p G):Abelianization G)=x}
  mul_mem':=by
    rintro _ _ ⟨w1,h1,rfl⟩ ⟨w2,h2,rfl⟩
    exact ⟨w1+w2,Z.add_mem h1 h2,rfl⟩
  one_mem':=⟨0,Z.zero_mem,rfl⟩
  inv_mem':=by
    rintro _ ⟨w,h,rfl⟩
    exact ⟨-w,Z.neg_mem h,rfl⟩
lemma oW {Z:Submodule (ZMod p) (Additive (lU p G))} {x:Abelianization G}:
    x∈kN Z↔∃ w∈Z,((ZK w:lU p G):Abelianization G)=x:=Vt
def aaD (C:Submodule (ZMod p) (Additive (VQ p G))):Subgroup (VQ p G) where
  carrier :={v | ZC v∈C}
  mul_mem':=by
    intro a b ha hb
    exact C.add_mem ha hb
  one_mem':=C.zero_mem
  inv_mem':=by
    intro a ha
    exact C.neg_mem ha
lemma B6 {C:Submodule (ZMod p) (Additive (VQ p G))} {v:VQ p G}:
    v∈aaD C↔ZC v∈C:=Vt
def AQ (K:Subgroup G):Submodule (ZMod p) (Additive (VQ p G)) where
  carrier :={x | ∃ b∈K,ZC (b9 p G b)=x}
  add_mem':=by
    rintro _ _ ⟨b1,h1,rfl⟩ ⟨b2,h2,rfl⟩
    exact ⟨b1*b2,K.mul_mem h1 h2,by rw[YN,ofMul_mul]⟩
  zero_mem':=⟨1,K.one_mem,by rw[WO,ofMul_one]⟩
  smul_mem':=by
    rintro c _ ⟨b,hb,rfl⟩
    refine ⟨b^c.val,K.pow_mem hb _,?_⟩
    rw[jC,map_pow,ofMul_pow]
lemma rO {K:Subgroup G} {x:Additive (VQ p G)}:
    x∈AQ (p:=p) K↔∃ b∈K,ZC (b9 p G b)=x:=Vt
lemma G7 [Finite G]:
    ZB (Abelianization G)=ZB (VQ p G)*ZB (kS p G (bZ p G)):=
  Xj _
lemma GO [Finite G]:
    ZB (Abelianization G)≤ZB (kS p G (bZ p G))*ZB (lU p G):=by
 have:Finite (Abelianization G):=Zl _ jS
 have h :=jQ (fun x:Abelianization G=>x^p) (ZB (lU p G)) (by
   intro a
   let g:{a':Abelianization G// a' ^p=a^p}→lU p G:= fun y=>
     ⟨y.1*a⁻¹,by
       rw[Zm,powMonoidHom_apply,OU,inv_pow,y.2,mul_inv_cancel]⟩
   have hg:Zw g:=by
    intro y y' Km
    apply Zn
    have h1:y.1*a⁻¹=y'.1*a⁻¹:= congrArg Y0 Km
    exact Wb h1
   exact Z7 g hg)
 have gX:ZF (fun x:Abelianization G=>x^p)⊆
     ((kS p G (bZ p G):Subgroup (Abelianization G)):Set (Abelianization G)):=by
   rintro _ ⟨x,rfl⟩
   exact ZO (Uq.mpr ⟨x,rfl⟩)
 have hr :ZB (ZF (fun x:Abelianization G=>x^p))≤
     ZB ((kS p G (bZ p G):Subgroup (Abelianization G)):Set (Abelianization G)):=
   Nat.card_mono (Zr _) gX
 exact h.trans (Za _ hr)
lemma Fz [Finite G]:
    ZB (WH (eJ (p:=p) (G:=G)))≤ZB (kS p G (bZ p G)):=by
 have:Finite (Abelianization G):=Zl _ jS
 let g : WH (eJ (p:=p) (G:=G))→kS p G (bZ p G):= fun w=>
   ⟨((Additive.toMul w.1:lU p G):Abelianization G),by
     have h0:eJ (p:=p) (G:=G) w.1=0:=WK.mp w.2
     have h1:((((ZK w.1:lU p G):Abelianization G)):
         Abelianization G⧸kS p G (bZ p G))=1:= congrArg ZK h0
     exact (Yb _).mp h1⟩
 have hg:Zw g:=by
  intro w w' h
  apply Zn
  have h1:((ZK w.1:lU p G):Abelianization G)=
      ((ZK w'.1:lU p G):Abelianization G):=
    congrArg (fun x:kS p G (bZ p G)=> (x:Abelianization G)) h
  exact ZK.injective (Zn h1)
 exact Z7 g hg
lemma sI [Finite G] (H:Subgroup G) {s:ℕ} (FU:ZP H=s):
    ∃ u:Fin s→G,ZA (ZF u)=H:=by
 obtain ⟨x,hx⟩:=nV H
 refine ⟨fun i=>x i.val,?_⟩
 have e:ZF (fun i:Fin s=>x i.val)=x '' ZI (ZP H):=by
   rw[FU]
   ext y
   constructor
   · rintro ⟨i,rfl⟩
     exact ⟨i.val,i.isLt,rfl⟩
   · rintro ⟨i,hi,rfl⟩
     exact ⟨⟨i,hi⟩,rfl⟩
 rw[e,hx]
lemma K4 [Finite G] (hG:IsPGroup p G)
    (U:Submodule (ZMod p) (Additive (VQ p G))) {r1 lam t:ℕ} (gC:ZP G=r1)
    (GZ:(lcs G 1).index =p^(r1+lam)) (hU:finrank (ZMod p) U≤t):
    ∃ A B:Subgroup G,lcs G 1≤A∧lcs G 1≤B∧A⊓B=lcs G 1∧A⊔B=⊤∧
      (∀ g:G,ZC (b9 p G g)∈U→ g∈B)∧(∀ a∈A,a^p∈lcs G 1)∧
      ∃ z:ℕ,r1≤z+t+lam∧ZB A=p^z*ZB (lcs G 1):=by
 have:Finite (Abelianization G):=Zl _ jS
 have:Finite (VQ p G):=Zl _ cV
 have hp2:2≤p:=hp.out.two_le
 have abg:0<p:=hp.out.pos
 have hQ:ZB (Abelianization G)=p^(r1+lam):=uW.trans GZ
 have hV:ZB (VQ p G)=p^r1:=by rw[z9 hG,gC]
 have hK:ZB (kS p G (bZ p G))=p^lam:=by
  have h:=G7 (p:=p) (G:=G)
  rw[hQ,hV,XI]at h
  exact (Xr (Y7 abg _) h).symm
 have hX:p^r1≤ZB (Additive (lU p G)):=by
  have h:=GO (p:=p) (G:=G)
  rw[hQ,hK,XI,mul_comm (p^r1)]at h
  exact Nat.le_of_mul_le_mul_left h (Y7 abg _)
 have hfX:ZB (Additive (lU p G))=p^finrank (ZMod p) (Additive (lU p G)):=by
  rw[YO (K:=ZMod p),Xf]
 have hrX:r1≤finrank (ZMod p) (Additive (lU p G)):=by
  rw[hfX]at hX
  exact g8 hp2 hX
 obtain ⟨Z,hZ⟩:=Wm (U.comap (eJ (p:=p) (G:=G)))
 have hZT:=Wn hZ
 have adr :ZB (U.comap (eJ (p:=p) (G:=G)))≤
     ZB U*ZB (WH (eJ (p:=p) (G:=G))):=by
  have h :=jQ (fun x:U.comap (eJ (p:=p) (G:=G))=>eJ x.1)
    (Nat.card (WH (eJ (p:=p) (G:=G)))) (by
      intro a
      let g:{a':U.comap (eJ (p:=p) (G:=G))//eJ a'.1=eJ a.1}→
          WH (eJ (p:=p) (G:=G)):= fun y=>
        ⟨y.1.1 - a.1,by rw[WK,map_sub,y.2,sub_self]⟩
      have hg:Zw g:=by
       intro y y' Km
       have h1:y.1.1 - a.1=y'.1.1 - a.1:= congrArg Y0 Km
       exact Zn (Zn (sub_left_injective h1))
      exact Z7 g hg)
  have gX:ZF (fun x:U.comap (eJ (p:=p) (G:=G))=>eJ x.1)⊆
      (U:Set (Additive (VQ p G))):=by
    rintro _ ⟨x,rfl⟩
    exact x.2
  have hr :ZB (ZF (fun x:U.comap (eJ (p:=p) (G:=G))=>eJ x.1))≤
      ZB (U:Set (Additive (VQ p G))):=Nat.card_mono (Zr _) gX
  exact h.trans (Za _ hr)
 have hfT:ZB (U.comap (eJ (p:=p) (G:=G)))=
     p^finrank (ZMod p) (U.comap (eJ (p:=p) (G:=G))):=by
  rw[YO (K:=ZMod p),Xf]
 have hfU:ZB U=p^finrank (ZMod p) U:=by
  rw[YO (K:=ZMod p),Xf]
 have KD:ZB U≤p^t:=by
  rw[hfU]
  exact Zk abg hU
 have afT:finrank (ZMod p) (U.comap (eJ (p:=p) (G:=G)))≤t+lam:=by
  have h1:ZB (U.comap (eJ (p:=p) (G:=G)))≤p^t *p^lam:=
    adr.trans (Zt KD ((Fz (p:=p) (G:=G)).trans hK.le))
  rw[hfT, ← XI]at h1
  exact g8 hp2 h1
 have hz:r1≤finrank (ZMod p) Z+t+lam:=by omega
 have ac0:∀ w∈Z,eJ (p:=p) (G:=G) w∈U→w=0:=by
  intro w hw hwU
  have cO:w∈U.comap (eJ (p:=p) (G:=G))⊓Z:=WM.mpr ⟨hwU,hw⟩
  rw[hZ.inf_eq_bot,WL]at cO
  exact cO
 have hZU:Z.map (eJ (p:=p) (G:=G))⊓U=⊥:=by
  rw[eq_bot_iff]
  intro v hv
  obtain ⟨QC,hv2⟩:=WM.mp hv
  obtain ⟨w,hw,rfl⟩:=Xk.mp QC
  rw[ac0 w hw hv2,map_zero]
  exact XV _
 obtain ⟨C0,LX⟩:=Wm (Z.map (eJ (p:=p) (G:=G))⊔U)
 have r4:Z.map (eJ (p:=p) (G:=G))⊔(U⊔C0)=⊤:=by
  rw[← sup_assoc]
  exact LX.sup_eq_top
 have aeQ:Z.map (eJ (p:=p) (G:=G))⊓(U⊔C0)=⊥:=by
  have d1:=Yp (Z.map (eJ (p:=p) (G:=G))) U
  rw[hZU,finrank_bot]at d1
  have d2:=Wn LX
  have d3:=Yp U C0
  have d4:=Yp (Z.map (eJ (p:=p) (G:=G)))
    (U⊔C0)
  rw[r4,TV]at d4
  rw[← Submodule.finrank_eq_zero]
  omega
 have hA1:lcs G 1≤(kN Z).comap ZH:=by
  intro g hg
  exact Zd.mpr (oW.mpr ⟨0,Z.zero_mem,(jX.mpr hg).symm⟩)
 have hB1:lcs G 1≤(aaD (U⊔C0)).comap (b9 p G):=by
  intro g hg
  apply Zd.mpr
  apply B6.mpr
  rw[qN hg,ofMul_one]
  exact XV _
 refine ⟨(kN Z).comap ZH,(aaD (U⊔C0)).comap (b9 p G),hA1,hB1,
   ?_,?_,?_,?_,finrank (ZMod p) Z,hz,?_⟩
 ·
   refine le_antisymm ?_ (le_inf hA1 hB1)
   intro g hg
   obtain ⟨hgA,hgB⟩:=Py.mp hg
   obtain ⟨w,hw,hwg⟩:= oW.mp (Zd.mp hgA)
   have hψ:eJ w=ZC (b9 p G g):=QG hwg
   have aex:ZC (b9 p G g)∈U⊔C0:=B6.mp (Zd.mp hgB)
   have hψC:eJ w∈U⊔C0:=by
    rw[hψ]
    exact aex
   have cO:eJ w∈Z.map (eJ (p:=p) (G:=G))⊓(U⊔C0):=
     WM.mpr ⟨Wj hw,hψC⟩
   rw[aeQ,WL]at cO
   have hw0:w=0:=ac0 w hw (by rw[cO]; exact U.zero_mem)
   have h1:ZH g=1:=by
    have h2:=hwg
    subst hw0
    exact h2.symm
   exact jX.mp h1
 ·
   rw[Yn]
   intro g _
   have hv:ZC (b9 p G g)∈Z.map (eJ (p:=p) (G:=G))⊔(U⊔C0):=by
    rw[r4]
    exact XE
   obtain ⟨y,hy,c,hc,hyc⟩:=TU.mp hv
   obtain ⟨w,hw,rfl⟩:=Xk.mp hy
   obtain ⟨a,ha⟩:=jS ((ZK w:lU p G):Abelianization G)
   have haA:a∈(kN Z).comap ZH:=
     Zd.mpr (oW.mpr ⟨w,hw,ha.symm⟩)
   have hψ:eJ w=ZC (b9 p G a):=QG ha.symm
   have e:ZC (b9 p G (a⁻¹*g))= c:=by
    rw[YN,WA,ofMul_mul,ofMul_inv, ← hψ, ← hyc,neg_add_cancel_left]
   have hb:a⁻¹*g∈(aaD (U⊔C0)).comap (b9 p G):=by
    apply Zd.mpr
    apply B6.mpr
    rw[e]
    exact hc
   have hm:=VR haA hb
   rwa[mul_inv_cancel_left]at hm
 ·
   intro g hg
   exact Zd.mpr (B6.mpr (RI hg))
 ·
   intro a ha
   obtain ⟨w, -,hwa⟩:= oW.mp (Zd.mp ha)
   apply jX.mp
   rw[map_pow, ← hwa]
   exact aal _
 ·
   have hZQ:ZB (kN Z)=ZB Z:=by
    symm
    apply Z9
    refine T8 (fun w:Z=> (⟨((ZK w.1:lU p G):
      Abelianization G),oW.mpr ⟨w.1,w.2,rfl⟩⟩:kN Z)) ⟨?_,?_⟩
    · intro w w' h
      have h1:((ZK w.1:lU p G):Abelianization G)=
          ((ZK w'.1:lU p G):Abelianization G):=
        congrArg (fun x:kN Z=> (x:Abelianization G)) h
      exact Zn (ZK.injective (Zn h1))
    · rintro ⟨x,hx⟩
      obtain ⟨w,hw,rfl⟩:= oW.mp hx
      exact ⟨⟨w,hw⟩,rfl⟩
   have hZc:ZB Z=p^finrank (ZMod p) Z:=by
    rw[YO (K:=ZMod p),Xf]
   have e1:=Zq ((kN Z).comap ZH)
   have e2:((kN Z).comap ZH).index =(kN Z).index:=
     Ww (H:=kN Z) jS
   have e3:=Zq (kN Z)
   have e4:=Zq (lcs G 1)
   have hcQ:=uW (G:=G)
   have :Finite (Abelianization G⧸kN Z):=
     Zl (fun x:Abelianization G=> (x:Abelianization G⧸kN Z))
       Z1
   have mO:0< (kN Z).index:=Xl TZ
   rw[e2]at e1
   rw[← hZc, ← hZQ]
   apply YF mO
   rw[e1, ← e4, ← hcQ, ← e3]
   ring
lemma Ee {A B:Subgroup G} (hB:lcs G 1≤B) (r4:A⊔B=⊤)
    (Nt:∀ a∈A,a^p∈lcs G 1):bZ p G≤B:=by
 have hcB:commutator G≤B:=by
  rw[dG]
  exact hB
 have:B.Normal:= o8 hcB
 refine sup_le ?_ hcB
 rw[ZE]
 rintro _ ⟨g,rfl⟩
 have hg:g∈A⊔B:=by
  rw[r4]
  exact ZQ g
 obtain ⟨a,ha,b,hb,rfl⟩:=Subgroup.mem_sup_of_normal_right.mp hg
 have h1:ZH ((a*b)^p*(b^p)⁻¹)=1:=by
  rw [YN,WA,map_pow,map_pow,YN,OU,
    ← map_pow ZH a p,jX.mpr (Nt a ha),Ws,
    mul_inv_cancel]
 have h2:(a*b)^p*(b^p)⁻¹∈B:=hB (jX.mp h1)
 have h3:=B.mul_mem h2 (B.pow_mem hb p)
 rwa[S9]at h3
lemma KV [Finite G] (hG:IsPGroup p G) {A B:Subgroup G}
    (QK:A⊓B=lcs G 1) (hB:lcs G 1≤B) (r4:A⊔B=⊤)
    (Nt:∀ a∈A,a^p∈lcs G 1) (U:Submodule (ZMod p) (Additive (VQ p G)))
    (hUB:∀ x∈U,∃ b∈B,ZC (b9 p G b)=x) {z:ℕ}
    (hz:ZB A=p^z*ZB (lcs G 1)):
    z+finrank (ZMod p) U≤ZP G:=by
 have:Finite (VQ p G):=Zl _ cV
 have hp2:2≤p:=hp.out.two_le
 have hΦ:=Ee hB r4 Nt
 have key:∀ a∈A,∀ b∈B,b9 p G a=b9 p G b→a∈lcs G 1:=by
  intro a ha b hb hab
  have h1:a*b⁻¹∈B:=hΦ (v8.mp hab)
  have h2:a∈B:=by
   have h3:=B.mul_mem h1 hb
   rwa[S9]at h3
  rw[← QK]
  exact Py.mpr ⟨ha,h2⟩
 have abr :ZB A≤
     ZB (ZF (fun a:A=>ZC (b9 p G (a:G))))*
       ZB (lcs G 1):=by
   apply jQ
   intro a
   let g:{a':A//ZC (b9 p G (a':G))=ZC (b9 p G (a:G))}→
       lcs G 1:= fun y=>
     ⟨(y.1:G)*(a:G)⁻¹,key _ (A.mul_mem y.1.2 (A.inv_mem a.2)) 1 B.one_mem (by
       rw[WO,YN,WA,S7]
       exact ZC.injective y.2)⟩
   have hg:Zw g:=by
    intro y y' Km
    have h1:(y.1:G)*(a:G)⁻¹=(y'.1:G)*(a:G)⁻¹:= congrArg Y0 Km
    exact Zn (Zn (Wb h1))
   exact Z7 g hg
 have hR:p^z≤ZB (ZF (fun a:A=>ZC (b9 p G (a:G)))):=by
   rw[hz]at abr
   exact Rb abr XJ
 have eW:Zw
     (fun q:ZF (fun a:A=>ZC (b9 p G (a:G)))×U=>
       (q.1:Additive (VQ p G))+(q.2:Additive (VQ p G))):=by
   rintro ⟨⟨x,a,rfl⟩,y⟩ ⟨⟨x',a',rfl⟩,y'⟩ h
   have h':ZC (b9 p G (a:G))+(y:Additive (VQ p G))=
       ZC (b9 p G (a':G))+(y':Additive (VQ p G)):=h
   have hd:ZC (b9 p G (a:G)) - ZC (b9 p G (a':G))=
       (y':Additive (VQ p G)) - y:=by
    rw[sub_eq_sub_iff_add_eq_add,h',add_comm]
   have hd':ZC (b9 p G ((a:G)*(a':G)⁻¹))=(y':Additive (VQ p G)) - y:=by
    rw[YN,WA,ofMul_mul,ofMul_inv, ← sub_eq_add_neg]
    exact hd
   obtain ⟨b,hb,hbe⟩:=hUB _ (U.sub_mem y'.2 y.2)
   have hpa:b9 p G ((a:G)*(a':G)⁻¹)=b9 p G b:=
     ZC.injective (hd'.trans hbe.symm)
   have h1:=key _ (A.mul_mem a.2 (A.inv_mem a'.2)) b hb hpa
   have h2:b9 p G ((a:G)*(a':G)⁻¹)=1:=qN h1
   have haa:b9 p G (a:G)=b9 p G (a':G):=by
    rw[YN,WA,S7]at h2
    exact h2
   have hxa:ZC (b9 p G (a:G))=ZC (b9 p G (a':G)):=
     congrArg ZC haa
   have Km:(y:Additive (VQ p G))=y':=by
    rw[hxa]at h'
    exact add_left_cancel h'
   exact Vw (Zn hxa) (Zn Km)
 have cZ:=Z7 _ eW
 rw[W2]at cZ
 have hUc:ZB U=p^finrank (ZMod p) U:=by
  rw[YO (K:=ZMod p),Xf]
 have hVc:ZB (Additive (VQ p G))=p^ZP G:=z9 hG
 rw[hUc,hVc]at cZ
 have h3:p^(z+finrank (ZMod p) U)≤p^ZP G:=by
  rw[XI]
  exact (Za _ hR).trans cZ
 exact g8 hp2 h3
end Summand
section Mult3Cover
variable {m r1 r2 s lam m2 m3 r3 z k:ℕ}
lemma IZ {G:FiniteGrp.{0}} (hG:G∈fq m r1 r2 s lam m2 m3 r3 z k):
    z+s≤ r1:=by
 have:Fact (Xi 2):=⟨ZM⟩
 obtain ⟨hc,H,hH,FU, -,A,B, -,hB,QK,r4,hHB,Nt,hAc⟩:=hG
 obtain ⟨cZ, -, -,gC, -,hs, -,s7, -⟩:=(ju G).mp hc
 have hP:IsPGroup 2 G:=Z8 cZ
 obtain ⟨u,hu⟩:=sI H FU
 have dC:lcs G 1≤⁅ZA (ZF u),ZA (ZF u)⁆⊔
     lcs G 2:=by
  rw[hu]
  exact hH.le
 have BL:=(jq hP u dC hs.symm).2
 have cT:bT (p:=2) u≤AQ (p:=2) B:=by
  unfold bT
  rw[YJ]
  rintro _ ⟨i,rfl⟩
  exact (rO (p:=2) (K:=B)).mpr
    ⟨u i,hHB (by rw[← hu]; exact ZD ⟨i,rfl⟩),rfl⟩
 have hUB:∀ x∈bT (p:=2) u,∃ b∈B,ZC (b9 2 G b)=x:=
   fun x hx =>rO.mp (cT hx)
 have hz:ZB A=2^z*ZB (lcs G 1):=
   hAc.trans (congrArg (fun x =>2^z*x) s7.symm)
 have h:=KV hP QK hB r4 Nt (bT (p:=2) u) hUB hz
 rw[BL,gC]at h
 exact h
lemma GI {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s lam m2 m3 r3)
    (H :Subgroup G) (hH:(⊤:Subgroup G).lowerCentralSeries 1=
      ⁅H,H⁆⊔(⊤:Subgroup G).lowerCentralSeries 2) (FU:ZP H=s):
    ∃ z k:ℕ,r1≤z+s+lam∧z+s≤ r1∧G∈fq m r1 r2 s lam m2 m3 r3 z k:=by
 have:Fact (Xi 2):=⟨ZM⟩
 have hG0:=hG
 obtain ⟨cZ, -, -,gC, -, -,GZ,s7, -, -⟩:=hG
 have hP:IsPGroup 2 G:=Z8 cZ
 obtain ⟨u,hu⟩:=sI H FU
 have acg:finrank (ZMod 2) (bT (p:=2) u)≤ s:=by
  have h2:finrank (ZMod 2) (bT (p:=2) u)≤Zy (Fin s):=
    finrank_range_le_card (fun i=>ZC (b9 2 G (u i)))
  rw[Z4]at h2
  exact h2
 obtain ⟨A,B,hA,hB,QK,r4,hUB,Nt,z,hz,hAc⟩:=
   K4 hP (bT (p:=2) u) gC GZ acg
 have hHB:H≤B:=by
  intro h hh
  apply hUB
  exact yJ (p:=2) u (by rw[hu]; exact hh)
 have uL:= o_ hP u
 rw[hu,gC]at uL
 have cO:G∈fq m r1 r2 s lam m2 m3 r3 z
     (finrank (ZMod 2) (dV (cD (p:=2) (G:=G)) (bT (p:=2) u))):=
   ⟨hG0,H,hH,FU,uL,A,B,hA,hB,QK,r4,hHB,Nt,
     hAc.trans (congrArg (fun x =>2^z*x) s7)⟩
 exact ⟨z,_,hz,IZ cO,cO⟩
lemma B9 {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s lam m2 m3 r3):
    ∃ z k:ℕ,r1≤z+s+lam∧z+s≤ r1∧G∈fq m r1 r2 s lam m2 m3 r3 z k:=by
 have d6:{k | ∃ H:Subgroup G,(⊤:Subgroup G).lowerCentralSeries 1=
     ⁅H,H⁆⊔(⊤:Subgroup G).lowerCentralSeries 2∧ZP H=k}.Nonempty:=
   ⟨_,⊤,(sup_eq_left.mpr (a9 (by norm_num):lcs G 2≤lcs G 1)).symm,rfl⟩
 obtain ⟨H,hH,hk⟩:=Wt d6
 have hG0:=hG
 obtain ⟨-, -, -, -, -,hs, -⟩:=hG0
 exact GI hG H hH (hk.trans hs)
end Mult3Cover
end Mult3
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section NSer
variable {G:Type u} [Group G]
structure afE (F:ℕ→ Subgroup G):Prop where
  normal:∀ i,(F i).Normal
  succ_le:∀ i,F (i+1)≤F i
  afF:∀ a b,⁅F a,F b⁆≤F (a+b+1)
variable {F:ℕ→ Subgroup G}
lemma Nw (g:G):g∈lcs G 0:=by
 rw[lcs_zero]
 exact ZQ g
abbrev grK (F:ℕ→ Subgroup G) (i:ℕ):Subgroup (F i):=(F (i+1)).subgroupOf (F i)
abbrev GrL (F:ℕ→ Subgroup G) (i:ℕ):Type u:=Additive (jP 0 (F i) (grK F i))
instance aek [Finite G] (F:ℕ→ Subgroup G) (i:ℕ):Finite (GrL F i):=by
 have:Finite (jP 0 (F i) (grK F i)):=
   Zl _ (j_ (p:=0) (grK F i))
 exact inferInstanceAs (Finite (Additive (jP 0 (F i) (grK F i))))
section Remark26
variable {p:ℕ}
end Remark26
lemma aY.sK {p c:ℕ} {r :Fin c→ℕ}
    {a:aR c r→ℕ} {g:aR c r→G} (S:aY p a g) (i:Fin c)
    (j v:Fin (r i)) (h:j.val≤v.val):(S.dH ⟨i,j⟩ ⟨i,v⟩).val=0:=
  S.Ec.supp ⟨i,j⟩ ⟨i,v⟩ (Ut _) (fun h'=> (not_lt.mpr h) h'.2)
lemma tA {i n:ℕ} (X:Fin n→G) (hX:∀ v,X v∈lcs G i)
    (d5:ZA (ZF fun v=>
      (YB (⟨X v,hX v⟩:lcs G i):fo G i))=⊤):
    lcs G i≤ZA (ZF X)⊔lcs G (i+1):=by
  intro x hx
  have Qy:(ZA (ZF fun v=> (⟨X v,hX v⟩:lcs G i))).map
      (ZG ((lcs G (i+1)).subgroupOf (lcs G i)))=⊤:=by
    rw[Xb, ← Wh]
    exact d5
  have cO:ZG ((lcs G (i+1)).subgroupOf (lcs G i)) (⟨x,hx⟩:lcs G i)∈
      (ZA (ZF fun v=> (⟨X v,hX v⟩:lcs G i))).map
        (ZG ((lcs G (i+1)).subgroupOf (lcs G i))):=by
    rw[Qy]
    exact ZQ _
  obtain ⟨y,hy,hyx⟩:=Zp.mp cO
  rw [Yh,Yh,W6,
    ZU]at hyx
  have cT:(ZA (ZF fun v=> (⟨X v,hX v⟩:lcs G i))).map
      (lcs G i).subtype≤ZA (ZF X):=by
    rw[Xb,ZE]
    rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
    exact ZD ⟨v,rfl⟩
  have hyc:(y:G)∈ZA (ZF X):= cT ⟨y,hy,rfl⟩
  have e:x =(y:G)*((y⁻¹*⟨x,hx⟩:lcs G i):G):=by simp
  rw[e]
  exact VR hyc hyx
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
lemma aa8 {β1:L1→*L1→*L2} {β2:L2→*L1→*L3} (hJ:f6 β1 β2)
    (C:Subgroup L1) (aei:ZA {w | ∃ u∈C,∃ v∈C,β1 u v=w}=⊤)
    (BZ:ZA {w | ∃ z x,β2 z x =w}=⊤):
    ZA {w | ∃ z,∃ u∈C,β2 z u=w}=⊤:=by
  set K:=ZA {w | ∃ z,∃ u∈C,β2 z u=w} with hK
  have hx:∀ x:L1,∀ z:L2,β2 z x∈K:=by
   intro x
   have cT:ZA {w | ∃ u∈C,∃ v∈C,β1 u v=w}≤K.comap (β2.flip x):=by
     rw[ZE]
     rintro _ ⟨u,hu,v,hv,rfl⟩
     rw[Xm,Zd,YG]
     have e:=hJ u v x
     have hA:β2 (β1 v x) u∈K:=ZD ⟨_,u,hu,rfl⟩
     have hB:β2 (β1 x u) v∈K:=ZD ⟨_,v,hv,rfl⟩
     have e':β2 (β1 u v) x =(β2 (β1 v x) u*β2 (β1 x u) v)⁻¹:=by
      rw[UB]at e
      exact TE e
     rw[e']
     exact K.inv_mem (K.mul_mem hA hB)
   rw[aei]at cT
   intro z
   have h:= cT (ZQ z)
   rwa[Zd,YG]at h
  rw[Yn, ← BZ,ZE]
  rintro _ ⟨z,x,rfl⟩
  exact hx x z
lemma og (G:Type u) [Group G]:Zu (jY G):=
  YP ((lcs G 3).subgroupOf (lcs G 2))
lemma J8 (G:Type u) [Group G]:
    ZA {w | ∃ z x,IE G z x =w}=⊤:=by
  set K:=ZA {w | ∃ z x,IE G z x =w} with hK
  have cT:⁅lcs G 1,(⊤:Subgroup G)⁆≤(K.comap (jY G)).map (lcs G 2).subtype:=by
   rw[Subgroup.commutator_def,ZE]
   rintro _ ⟨w,hw,y, -,rfl⟩
   refine Zp.2 ⟨v7 ⟨w,hw⟩ y,?_,rfl⟩
   rw[Zd, ← rT]
   exact ZD ⟨_,_,rfl⟩
  rw[Yn]
  intro q _
  obtain ⟨w,rfl⟩:= og G q
  obtain ⟨w',Gk,hww⟩:=Zp.1 (cT w.2)
  have:w'=w:=Zn hww
  rw[← this]
  exact Gk
end LfCore
section LfTransport
lemma Gw {G:Type u} [Group G] {L1:Type*} [CommGroup L1]
    (e1:Abelianization G≃*L1) {r s:ℕ} (X:Fin r→G) {a:G}
    (ha:a∈ZA (X '' {j | (j:ℕ)<s})):
    e1 (ZH a)∈
      ZA ((fun j=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}):=by
  have cT:ZA (X '' {j | (j:ℕ)<s})≤
      (ZA ((fun j=>e1 (ZH (X j))) '' {j | (j:ℕ)<s})).comap
        (e1.toMonoidHom.comp ZH):=by
    rw[ZE]
    rintro _ ⟨j,hj,rfl⟩
    rw[Xm,Zd]
    exact ZD ⟨j,hj,rfl⟩
  exact Zd.mp (cT ha)
lemma DY {G:Type u} [Group G] {L1 L2:Type*} [CommGroup L1] [CommGroup L2]
    (e1:Abelianization G≃*L1) (e2:g9 G≃*L2) {r s:ℕ} (X:Fin r→G)
    (dC:lcs G 1≤⁅ZA (X '' {j | (j:ℕ)<s}),
      ZA (X '' {j | (j:ℕ)<s})⁆⊔lcs G 2):
    Subgroup.closure {w | ∃ u∈ZA
        ((fun j=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}),
      ∃ u'∈ZA ((fun j=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}),
        rS e1 e2 u u'=w}=⊤:=by
  set K :=ZA {w | ∃ u∈ZA
        ((fun j=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}),
      ∃ u'∈ZA ((fun j=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}),
        rS e1 e2 u u'=w} with hK
  have hM :lcs G 1≤(K.comap (e2.toMonoidHom.comp (gI G))).map (lcs G 1).subtype:=by
   refine dC.trans (sup_le ?_ ?_)
   · rw [YC]
     intro a ha b hb
     refine Zp.2 ⟨cw a b,?_,rfl⟩
     rw[Zd,Y5]
     have e:e2.toMonoidHom (gI G (cw a b))=
         rS e1 e2 (e1 (ZH a)) (e1 (ZH b)):=
       (Ez e1 e2 a b).symm
     rw[e]
     exact ZD ⟨_,Gw e1 X ha,_,Gw e1 X hb,rfl⟩
   · intro x hx
     have Mz:x∈lcs G 1:=a9 (by norm_num) hx
     refine Zp.2 ⟨⟨x,Mz⟩,?_,rfl⟩
     rw[Zd,Y5]
     have h1:gI G ⟨x,Mz⟩=1:=(j5 _).2 hx
     rw[h1,WO]
     exact K.one_mem
  rw[Yn]
  intro q _
  obtain ⟨w,hw⟩:=n6 (e2.symm q)
  obtain ⟨w',Gk,hww⟩:=Zp.1 (hM w.2)
  have ae7:w'=w:=Zn hww
  rw[ae7,Zd,Y5,hw]at Gk
  simpa using Gk
lemma Ql {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2]
    [CommGroup L3] (e1:Abelianization G≃*L1) (e2:g9 G≃*L2) (e3:pC G≃*L3):
    ZA {w | ∃ z x,vI e1 e2 e3 z x =w}=⊤:=by
  have cT:ZA {w | ∃ z x,IE G z x =w}≤
      (ZA {w | ∃ z x,vI e1 e2 e3 z x =w}).comap e3.toMonoidHom:=by
    rw[ZE]
    rintro _ ⟨z,x,rfl⟩
    rw[Xm,Zd]
    refine ZD ⟨e2 z,e1 x,?_⟩
    simp[rG]
  rw[J8 G]at cT
  rw[Yn]
  intro q _
  have h:= cT (ZQ (e3.symm q))
  rw[Zd]at h
  simpa using h
lemma O7 {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2]
    [CommGroup L3] (e1:Abelianization G≃*L1) (e2:g9 G≃*L2) (e3:pC G≃*L3)
    {r s:ℕ} (X:Fin r→G)
    (dC:lcs G 1≤⁅ZA (X '' {j | (j:ℕ)<s}),
      ZA (X '' {j | (j:ℕ)<s})⁆⊔lcs G 2):
    Subgroup.closure {w | ∃ z,∃ u∈ZA
        ((fun j=>e1 (ZH (X j))) '' {j | (j:ℕ)<s}),
      vI e1 e2 e3 z u=w}=⊤:=
  aa8 (Jj e1 e2 e3) _ (DY e1 e2 X dC) (Ql e1 e2 e3)
def EE {L1 L2:Type*} [CommGroup L1] [CommGroup L2] (L3:Type*) [CommGroup L3] {r :ℕ}
    (s:ℕ) (g:Fin r→ L1) (D:Finset (Fin r×Fin r)) (v:Fin r×Fin r→ L2):
    Set ((L1→*L1→*L2)×(L2→*L1→*L3)):=
  {β | h_ β.1∧
    ZA {w | ∃ u∈ZA (g '' {j | (j:ℕ)<s}),
      ∃ u'∈ZA (g '' {j | (j:ℕ)<s}),β.1 u u'=w}=⊤∧
    f6 β.1 β.2∧
    ZA
      {w | ∃ z,∃ u∈ZA (g '' {j | (j:ℕ)<s}),β.2 z u=w}=⊤∧
    ∀ q∈D,β.1 (g q.1) (g q.2)=v q}
lemma aaN {G:Type u} [Group G] {L1 L2 L3:Type*} [CommGroup L1] [CommGroup L2]
    [CommGroup L3] (e1:Abelianization G≃*L1) (e2:g9 G≃*L2) (e3:pC G≃*L3)
    {r s:ℕ} (X:Fin r→G) (g:Fin r→ L1) (hg:∀ j,e1 (ZH (X j))=g j)
    (dC:lcs G 1≤⁅ZA (X '' {j | (j:ℕ)<s}),
      ZA (X '' {j | (j:ℕ)<s})⁆⊔lcs G 2)
    (D:Finset (Fin r×Fin r)) (v:Fin r×Fin r→ L2)
    (hv:∀ q∈D,e2 (gI G (cw (X q.1) (X q.2)))=v q):
    (rS e1 e2,vI e1 e2 e3)∈EE L3 s g D v:=by
  have hgX:g= fun j=>e1 (ZH (X j)):= funext fun j=> (hg j).symm
  subst hgX
  rw[EE,UU]
  refine ⟨ach e1 e2,DY e1 e2 X dC,Jj e1 e2 e3,
    O7 e1 e2 e3 X dC,fun q hq=>?_⟩
  show rS e1 e2 (e1 (ZH (X q.1))) (e1 (ZH (X q.2)))=v q
  rw[Ez]
  exact hv q hq
end LfTransport
section LfPresent
def lJ {n:ℕ} (p:ℕ) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) (j:Fin n):Fin n→ℤ:=
  fun i=>if i=j then (p:ℤ)^a j else if i<j then -(b j i:ℤ) else 0
def iW {n:ℕ} (p:ℕ) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):AddSubgroup (Fin n→ℤ):=
  AddSubgroup.closure (ZF (lJ p a b))
lemma aaS {n p:ℕ} (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) (j:Fin n):
    lJ p a b j j=(p:ℤ)^a j:=by
 unfold lJ
 rw[if_pos rfl]
lemma QV {n p:ℕ} (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) {i j:Fin n} (h:j< i):
    lJ p a b j i=0:=by
 unfold lJ
 rw[if_neg h.ne',if_neg (not_lt.mpr h.le)]
lemma abP {n p:ℕ} (hp:0<p) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ)
    (x :Fin n→ℤ):∃ w:Fin n→ℤ,(∀ j,0≤w j∧w j< (p:ℤ)^a j)∧
      x - w∈iW p a b:=by
 have key : ∀ k:ℕ,∃ w:Fin n→ℤ,
     (∀ j:Fin n,n≤(j:ℕ)+k→0≤w j∧w j< (p:ℤ)^a j)∧
       x - w∈iW p a b:=by
  intro k
  induction k with
  | zero=>
    refine ⟨x,fun j hj=>absurd hj (by have:=j.isLt; omega),?_⟩
    rw[sub_self]
    exact (iW p a b).zero_mem
  | succ k ih=>
    obtain ⟨w,hw,hx⟩:=ih
    by_cases hk:k<n
    · obtain ⟨jk,afe⟩:∃ jk:Fin n,(jk:ℕ)=n - 1 - k:=⟨⟨n - 1 - k,by omega⟩,rfl⟩
      have acQ:(0:ℤ)< (p:ℤ)^a jk:=Y7 (by exact_mod_cast hp) _
      obtain ⟨q,hq⟩:∃ q:ℤ,q=w jk/(p:ℤ)^a jk:=⟨_,rfl⟩
      refine ⟨w - q•lJ p a b jk,fun j hj=>?_,?_⟩
      · by_cases Gb:j=jk
        · rw[Gb]
          have e:(w - q•lJ p a b jk) jk=w jk % (p:ℤ)^a jk:=by
           rw[Sa,T9,aaS,smul_eq_mul,hq]
           have h:=Int.mul_ediv_add_emod (w jk) ((p:ℤ)^a jk)
           linear_combination -h
          rw[e]
          exact ⟨Ot _ acQ.ne',ON _ acQ⟩
        · have d6:(j:ℕ)≠n - 1 - k:= fun h=>Gb (YQ (h.trans afe.symm))
          have f9:jk<j:=XS.mpr (by omega)
          have h0:(w - q•lJ p a b jk) j=w j:=by
           rw[Sa,T9,QV a b f9,smul_zero,sub_zero]
          rw[h0]
          exact hw j (by omega)
      · have e:x - (w - q•lJ p a b jk)=(x - w)+q•lJ p a b jk:=by abel
        rw[e]
        have cO:lJ p a b jk∈iW p a b:=AddSubgroup.subset_closure ⟨jk,rfl⟩
        exact (iW p a b).add_mem hx (zsmul_mem cO q)
    · exact ⟨w,fun j hj=>hw j (by omega),hx⟩
 obtain ⟨w,hw,hx⟩:=key n
 exact ⟨w,fun j=>hw j (by omega),hx⟩
lemma Gv {n p:ℕ} (hp:0<p) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):
    Zu (fun e:(j:Fin n)→Fin (p^a j)=>
      (ZR (fun j=> ((e j:ℕ):ℤ)):(Fin n→ℤ)⧸iW p a b)):=by
    intro q
    obtain ⟨x,rfl⟩:=Uh q
    obtain ⟨w,hw,hxw⟩:=abP hp a b x
    have adC:∀ j,((w j).toNat:ℤ)=w j:= fun j=>Int.toNat_of_nonneg (hw j).1
    have f9:∀ j,(w j).toNat<p^a j:=by
     intro j
     have h1:((w j).toNat:ℤ)< ((p^a j:ℕ):ℤ):=by
      rw[adC j,Nat.cast_pow]
      exact (hw j).2
     exact_mod_cast h1
    refine ⟨fun j=> ⟨(w j).toNat,f9 j⟩,?_⟩
    have abY:(fun j=> (((w j).toNat:ℕ):ℤ))=w:= funext adC
    show ZR (fun j=> (((w j).toNat:ℕ):ℤ))=ZR x
    rw[abY,Ow]
    have e: -w+x =x - w:=by abel
    rw[e]
    exact hxw
lemma nO {n p:ℕ} (a:Fin n→ℕ):
    ZB ((j:Fin n)→Fin (p^a j))=p^∑ j,a j:=by
 rw[YD,OL]
 simp only[Z4]
 rw[XG]
lemma n3 {n p:ℕ} (hp:0<p) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):
    Finite ((Fin n→ℤ)⧸iW p a b)∧
      ZB ((Fin n→ℤ)⧸iW p a b)≤p^∑ j,a j:=by
 have kC:=Gv hp a b
 refine ⟨Zl _ kC,?_⟩
 rw[← nO (p:=p) a]
 exact YV _ kC
variable {L:Type*} [CommGroup L]
def j4 {n:ℕ} (y:Fin n→ L):(Fin n→ℤ)→+Additive L where
  toFun x:=∑ j,x j•ZC (y j)
  map_zero':=by simp
  map_add' x x':=by simp only[V0,add_smul,WG]
lemma zS {n:ℕ} (y:Fin n→ L) (x:Fin n→ℤ):
    j4 y x =∑ j,x j•ZC (y j):=rfl
lemma rD {n:ℕ} (y:Fin n→ L) (j:Fin n):
    j4 y (Y4 j 1)=ZC (y j):=by
 rw[zS,U4 j]
 · simp
 · intro i _ hi
   simp[hi]
 · intro h
   exact absurd (Ze j) h
lemma abz {n p:ℕ} (y:Fin n→ L) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ) (j:Fin n):
    j4 y (lJ p a b j)=((p:ℤ)^a j)•ZC (y j) -
      ∑ i∈Zb.filter (fun i=>i<j),(b j i:ℤ)•ZC (y i):=by
  have hpt:∀ i,lJ p a b j i•ZC (y i)=
      (if i=j then ((p:ℤ)^a i)•ZC (y i) else 0) -
        (if i<j then (b j i:ℤ)•ZC (y i) else 0):=by
    intro i
    unfold lJ
    by_cases h1:i=j
    · subst h1
      simp
    · by_cases h2:i<j
      · simp[h1,h2]
      · simp[h1,h2]
  rw [zS,Z6 rfl (fun i _=>hpt i),Rr,
    Finset.sum_ite_eq',if_pos (Ze j),Xo]
lemma FH {n p:ℕ} (y:Fin n→ L) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ)
    (j :Fin n) (nW:(p^a j)•ZC (y j)=
      ∑ i∈Zb.filter (fun i=>i<j),b j i•ZC (y i)):
    j4 y (lJ p a b j)=0:=by
  rw[abz, ← Nat.cast_pow,natCast_zsmul]
  simp only[natCast_zsmul]
  rw[nW,sub_self]
lemma M8 [Finite L] {n p:ℕ} (hp:0<p) (a:Fin n→ℕ)
    (b:Fin n→Fin n→ℕ) (y:Fin n→ L) (hy:ZA (ZF y)=⊤)
    (hL:ZB L=p^∑ j,a j) (nW:∀ j,j4 y (lJ p a b j)=0):
    ∃ φ :((Fin n→ℤ)⧸iW p a b)≃+Additive L,
      (∀ j,φ (ZR (Y4 j 1))=ZC (y j))∧
        ∀ x,φ (ZR x)=j4 y x:=by
 have cT:iW p a b≤(j4 y).ker :=by
  rw[iW,AddSubgroup.closure_le]
  rintro _ ⟨j,rfl⟩
  exact AddMonoidHom.mem_ker.2 (nW j)
 let φ:= Ox (iW p a b) (j4 y) cT
 have hs :∀ z:L,∃ x,j4 y x =ZC z:=by
  let T :Subgroup L:=
    { carrier :={z | ∃ x,j4 y x =ZC z}
      mul_mem':=by
        rintro z z' ⟨x,hx⟩ ⟨x',pW⟩
        exact ⟨x+x',by rw[map_add,hx,pW,ofMul_mul]⟩
      one_mem':=⟨0,by rw[map_zero,ofMul_one]⟩
      inv_mem':=by
        rintro z ⟨x,hx⟩
        exact ⟨-x,by rw[map_neg,hx,ofMul_inv]⟩ }
  have hT:ZA (ZF y)≤T:=by
   rw[ZE]
   rintro _ ⟨j,rfl⟩
   exact ⟨Y4 j 1,rD y j⟩
  rw[hy]at hT
  intro z
  obtain ⟨x,hx⟩:=hT (ZQ z)
  exact ⟨x,hx⟩
 have kC:Zu φ:=by
  intro z
  obtain ⟨x,hx⟩:=hs (ZK z)
  exact ⟨ZR x,hx⟩
 obtain ⟨Iz,cZ⟩:=n3 hp a b
 have hLA:ZB L=ZB (Additive L):=Z9 ZC
 have acH:TB φ:=by
  refine (Te φ).2 ⟨kC,le_antisymm ?_ ?_⟩
  · rw[← hLA,hL]
    exact cZ
  · exact YV φ kC
 refine ⟨AddEquiv.ofBijective φ acH,fun j=>?_,fun x =>rfl⟩
 have h1:φ (ZR (Y4 j 1))=j4 y (Y4 j 1):=rfl
 show φ (ZR (Y4 j 1))=ZC (y j)
 rw[h1,rD]
lemma JZ {n p:ℕ} (hp:0<p) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ)
    (φ:((Fin n→ℤ)⧸iW p a b)≃+Additive L) (hL:ZB L=p^∑ j,a j)
    (e e':Fin n→ℕ) (he:∀ j,e j<p^a j) (he':∀ j,e' j<p^a j)
    (h :(ZR (fun j=> (e j:ℤ)):(Fin n→ℤ)⧸iW p a b)=
      ZR (fun j=> (e' j:ℤ))):e=e':=by
  have cZ:ZB ((j:Fin n)→Fin (p^a j))=
      ZB ((Fin n→ℤ)⧸iW p a b):=by
   rw[nO, ← hL]
   exact (Z9 (ZC:L≃ Additive L)).trans
     (Z9 φ.toEquiv).symm
  have acH:=(Te _).2 ⟨Gv hp a b,cZ⟩
  have key:(fun j=> (⟨e j,he j⟩:Fin (p^a j)))= fun j=> ⟨e' j,he' j⟩:=acH.1 h
  funext j
  exact congrArg SN (congrFun key j)
end LfPresent
section LfSimsLift
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
  {g:aR c r→G}
lemma aY.vN (S:aY p a g) (i:Fin c) {x:G}
    (hx:x∈lcs G i):x∈Ao g i (r i):=by
 have h:=tA (fun v:Fin (r i)=>g ⟨i,v⟩)
   (fun v=>S.mem ⟨i,v⟩) (S.gen i) hx
 have qg:ZA (ZF fun v:Fin (r i)=>g ⟨i,v⟩)≤
     ZA {x | ∃ v:Fin (r i),v.val< r i∧g ⟨i,v⟩=x}:=by
   apply ZW
   rintro _ ⟨v,rfl⟩
   exact ⟨v,v.isLt,rfl⟩
 exact sup_le_sup_right qg (lcs G ((i:ℕ)+1)) h
lemma aY.oG (S:aY p a g) (i:Fin c) {x:G}
    (hx:x∈lcs G i):
    x = c9 g (fun h=> (S.nf.coord x h).val) i*
      (ZV fun u:Fin c=>
        if i<u then c9 g (fun h=> (S.nf.coord x h).val) u else 1).prod:=by
  obtain ⟨Nq,qv⟩:=S.nf.rP i (r i) x (S.vN i hx)
  refine qv.symm.trans
    (kF c (c9 g fun h=> (S.nf.coord x h).val) i fun u hu=>?_)
  unfold c9
  refine WC fun z hz=>?_
  rw[XH]at hz
  obtain ⟨v,rfl⟩:=hz
  have h0:(S.nf.coord x ⟨u,v⟩).val=0:=Nq ⟨u,v⟩ (XD hu)
  show g ⟨u,v⟩^(S.nf.coord x ⟨u,v⟩).val=1
  rw[h0,XC]
def wP (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩)
    (dc:(h:aR c r)→Fin (p^a h)):(h:aR c r)→Fin (p^a h)
  | ⟨i',v⟩=>if hh:i'=i then ⟨e (hh▸v),by subst hh; exact he v⟩
      else if i< i' then dc ⟨i',v⟩ else ⟨0,Y7 hp _⟩
lemma aad (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩)
    (dc:(h:aR c r)→Fin (p^a h)) (v:Fin (r i)):
    (wP hp i e he dc ⟨i,v⟩).val=e v:=by
 rw[wP,dif_pos rfl]
 try rfl
lemma abL (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩)
    (dc:(h:aR c r)→Fin (p^a h)) {u:Fin c} (hu:u< i) (v:Fin (r u)):
    (wP hp i e he dc ⟨u,v⟩).val=0:=by
 rw[wP,dif_neg hu.ne,if_neg (not_lt.mpr hu.le)]
lemma abJ (hp:0<p) (i:Fin c) (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩)
    (dc:(h:aR c r)→Fin (p^a h)) {u:Fin c} (hu:i<u) (v:Fin (r u)):
    wP hp i e he dc ⟨u,v⟩=dc ⟨u,v⟩:=by
 rw[wP,dif_neg hu.ne',if_pos hu]
lemma aY.Br (S:aY p a g) (hp:0<p) (i:Fin c)
    (e:Fin (r i)→ℕ) (he:∀ v,e v<p^a ⟨i,v⟩) {d:G} (hd:d∈lcs G ((i:ℕ)+1))
    (hlast:(i:ℕ)+1<c∨lcs G ((i:ℕ)+1)=⊥) (v:Fin (r i)):
    (S.nf.coord ((ZV fun w=>g ⟨i,w⟩^e w).prod*d) ⟨i,v⟩).val=e v:=by
  have hdi:d∈lcs G i:=a9 (Xd _) hd
  have ady:jK g (fun h=> (S.nf.coord d h).val)=d:=
    (S.nf.rP i (r i) d (S.vN i hdi)).2
  have hdc:∀ h:aR c r,h.1≤ i→(S.nf.coord d h).val=0:=by
   rcases hlast with h1 | s9
   · intro h hh
     have r4:=(S.nf.rP ⟨(i:ℕ)+1,h1⟩ (r ⟨(i:ℕ)+1,h1⟩) d
       (S.vN ⟨(i:ℕ)+1,h1⟩ hd)).1
     exact r4 h (XD (XS.mpr (VL (T7.mp hh))))
   · have hd1:d=1:=by
       rw[s9]at hd
       exact WV.mp hd
     intro h _
     have hZ:jK g (fun h=> ((⟨0,Y7 hp _⟩:Fin (p^a h)):ℕ))=1:=by
       unfold jK
       refine WC fun z hz=>?_
       rw[XH]at hz
       obtain ⟨u,rfl⟩:=hz
       unfold c9
       refine WC fun z hz=>?_
       rw[XH]at hz
       obtain ⟨w,rfl⟩:=hz
       exact XC _
     have hu:S.nf.coord (jK g (fun h=> ((⟨0,Y7 hp _⟩:Fin (p^a h)):ℕ)))=
         fun h=> ⟨0,Y7 hp _⟩:=S.nf.uniq _
     rw[hZ, ← hd1]at hu
     rw[hu]
  obtain ⟨E,hE⟩:∃ E,E=wP hp i e he (S.nf.coord d):=⟨_,rfl⟩
  have hEi:∀ w,(E ⟨i,w⟩).val=e w:=by
   intro w
   rw[hE]
   exact aad hp i e he _ w
  have aeS:∀ u,u< i→∀ w,(E ⟨u,w⟩).val=0:=by
   intro u hu w
   rw[hE]
   exact abL hp i e he _ hu w
  have ae4:∀ u,i<u→∀ w,E ⟨u,w⟩=S.nf.coord d ⟨u,w⟩:=by
   intro u hu w
   rw[hE]
   exact abJ hp i e he _ hu w
  have hs:=kF c (c9 g fun h=> (E h).val) i fun u hu=>by
    unfold c9
    refine WC fun z hz=>?_
    rw[XH]at hz
    obtain ⟨w,rfl⟩:=hz
    show g ⟨u,w⟩^(E ⟨u,w⟩).val=1
    rw[aeS u hu w,XC]
  have hd':=kF c (c9 g fun h=> (S.nf.coord d h).val) i fun u hu=>by
    unfold c9
    refine WC fun z hz=>?_
    rw[XH]at hz
    obtain ⟨w,rfl⟩:=hz
    show g ⟨u,w⟩^(S.nf.coord d ⟨u,w⟩).val=1
    rw[hdc ⟨u,w⟩ hu.le,XC]
  have t7:c9 g (fun h=> (S.nf.coord d h).val) i=1:=by
    unfold c9
    refine WC fun z hz=>?_
    rw[XH]at hz
    obtain ⟨w,rfl⟩:=hz
    show g ⟨i,w⟩^(S.nf.coord d ⟨i,w⟩).val=1
    rw[hdc ⟨i,w⟩ YI,XC]
  have hbi:c9 g (fun h=> (E h).val) i=(ZV fun w=>g ⟨i,w⟩^e w).prod:=by
    simp only[c9,hEi]
  have gd:(ZV fun u:Fin c=>
        if i<u then c9 g (fun h=> (E h).val) u else 1).prod=
      (ZV fun u:Fin c=>
        if i<u then c9 g (fun h=> (S.nf.coord d h).val) u else 1).prod:=by
    congr 2
    funext u
    by_cases hu:i<u
    · rw[if_pos hu,if_pos hu]
      simp only[c9,ae4 u hu]
    · rw[if_neg hu,if_neg hu]
  have hdd:d=(ZV fun u:Fin c=>
        if i<u then c9 g (fun h=> (S.nf.coord d h).val) u else 1).prod:=by
    have h2:=ady.symm.trans hd'
    rwa[t7,Ws]at h2
  have aep :jK g (fun h=> (E h).val)=(ZV fun w=>g ⟨i,w⟩^e w).prod*d:=by
    calc jK g (fun h=> (E h).val)
        = c9 g (fun h=> (E h).val) i*(ZV fun u:Fin c=>
          if i<u then c9 g (fun h=> (E h).val) u else 1).prod:=hs
      _=_:=by rw[hbi,gd, ← hdd]
  have hu:=S.nf.uniq E
  rw[aep]at hu
  rw[hu]
  exact hEi v
lemma aY.CS (S:aY p a g) (hp:0<p) (i:Fin c)
    (hlast:(i:ℕ)+1<c∨lcs G ((i:ℕ)+1)=⊥):
    ZB (fo G i)=p^∑ v:Fin (r i),a ⟨i,v⟩:=by
 have hB:∀ e:(v:Fin (r i))→Fin (p^a ⟨i,v⟩),
     (ZV fun w=>g ⟨i,w⟩^(e w).val).prod∈lcs G i:= fun e=>
   W8 _ fun z hz=>by
     rw[XH]at hz
     obtain ⟨w,rfl⟩:=hz
     exact X4 _ (S.mem ⟨i,w⟩) _
 let β:((v:Fin (r i))→Fin (p^a ⟨i,v⟩))→ fo G i:= fun e=>
   YB (⟨(ZV fun w=>g ⟨i,w⟩^(e w).val).prod,hB e⟩:lcs G i)
 have eW :Zw β:=by
  intro e e' hee
  have afb:(YB (⟨(ZV fun w=>g ⟨i,w⟩^(e w).val).prod,hB e⟩:
      lcs G i):fo G i)=
      YB (⟨(ZV fun w=>g ⟨i,w⟩^(e' w).val).prod,hB e'⟩:
        lcs G i):=hee
  have h1:=ZU.mp (W6.mp afb)
  have hd:((ZV fun w=>g ⟨i,w⟩^(e w).val).prod)⁻¹*
      (ZV fun w=>g ⟨i,w⟩^(e' w).val).prod∈lcs G ((i:ℕ)+1):=h1
  funext v
  apply YQ
  have l7:=S.Br hp i (fun w=> (e w).val) (fun w=> (e w).isLt) hd hlast v
  have vP:=S.Br hp i (fun w=> (e' w).val) (fun w=> (e' w).isLt)
    (Ym _) hlast v
  beta_reduce at l7 vP
  rw[Uj]at vP
  rw[mul_inv_cancel_left]at l7
  exact l7.symm.trans vP
 have kC : Zu β:=by
  intro q
  obtain ⟨⟨x,hx⟩,rfl⟩:=Z1 q
  refine ⟨fun w=>S.nf.coord x ⟨i,w⟩,?_⟩
  show (YB _:fo G i)=YB _
  rw[W6,ZU]
  have hl:=S.oG i hx
  have gd:=m5 g S.mem (fun h=> (S.nf.coord x h).val) i
  show (c9 g (fun h=> (S.nf.coord x h).val) i)⁻¹*x∈lcs G ((i:ℕ)+1)
  have e1 : (c9 g (fun h=> (S.nf.coord x h).val) i)⁻¹*x =
      (ZV fun u:Fin c=>if i<u then
        c9 g (fun h=> (S.nf.coord x h).val) u else 1).prod:=by
    calc _ = (c9 g (fun h=> (S.nf.coord x h).val) i)⁻¹*
          (c9 g (fun h=> (S.nf.coord x h).val) i*(ZV fun u:Fin c=>
            if i<u then c9 g (fun h=> (S.nf.coord x h).val) u else 1).prod):=by
          rw[← hl]
      _=_:=inv_mul_cancel_left _ _
  rw[e1]
  exact gd
 rw [← Z9 (T8 β ⟨eW,kC⟩),YD,
   OL]
 simp only[Z4]
 rw[XG]
lemma Iw {K:Subgroup G} {M:Type*} [Monoid M] (π:K→*M) {n:ℕ}
    (f:Fin n→G) (hf:∀ v,f v∈K) (h:(ZV f).prod∈K):
    π ⟨(ZV f).prod,h⟩=(ZV fun v=>π ⟨f v,hf v⟩).prod:=by
  have e:(⟨(ZV f).prod,h⟩:K)=(ZV fun v=> (⟨f v,hf v⟩:K)).prod:=by
    apply Zn
    rw[SubmonoidClass.coe_list_prod,UG]
    try rfl
  rw[e,Ri,UG]
  try rfl
lemma aY.pI (S:aY p a g) (i:Fin c) {L:Type*} [CommGroup L]
    (π:lcs G i→*L) (kD:∀ x:lcs G i,(x:G)∈lcs G ((i:ℕ)+1)→π x =1)
    (e:Fin (r i)→ℕ) {d:G} (hd:d∈lcs G ((i:ℕ)+1)) {x:G} (hx:x∈lcs G i)
    (DM:x =(ZV fun v=>g ⟨i,v⟩^e v).prod*d):
    π ⟨x,hx⟩=∏ v,π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩^e v:=by
  have hf:∀ v,g ⟨i,v⟩^e v∈lcs G i:= fun v=>X4 _ (S.mem ⟨i,v⟩) _
  have hB:(ZV fun v=>g ⟨i,v⟩^e v).prod∈lcs G i:=
    W8 _ fun z hz=>by
      rw[XH]at hz
      obtain ⟨v,rfl⟩:=hz
      exact hf v
  have hdi:d∈lcs G i:=a9 (Xd _) hd
  have e1:(⟨x,hx⟩:lcs G i)=⟨_,hB⟩*⟨d,hdi⟩:=Zn DM
  rw[e1,YN,kD ⟨d,hdi⟩ hd,Uj,Iw π _ hf hB,Ov]
  refine Tv rfl fun v _=>?_
  rw[← map_pow]
  exact congrArg π (Zn (by simp))
lemma aY.abp (S:aY p a g) (i:Fin c) {L:Type*} [CommGroup L]
    (π:lcs G i→*L) (kD:∀ x:lcs G i,(x:G)∈lcs G ((i:ℕ)+1)→π x =1)
    (j:Fin (r i)):
    π ⟨g ⟨i,j⟩,S.mem ⟨i,j⟩⟩^(p^a ⟨i,j⟩)=
      ∏ v∈Zb.filter (fun v:Fin (r i)=>v<j),
        π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩^(S.dH ⟨i,j⟩ ⟨i,v⟩).val:=by
  have hpow:=S.Ec.pow i j
  have gd:=m5 g S.mem (fun h=> (S.dH ⟨i,j⟩ h).val) i
  have cO:g ⟨i,j⟩^p^a ⟨i,j⟩∈lcs G i:=X4 _ (S.mem ⟨i,j⟩) _
  have hb:=S.pI i π kD (fun v=> (S.dH ⟨i,j⟩ ⟨i,v⟩).val) gd cO hpow
  rw[← map_pow]
  have e1:(⟨g ⟨i,j⟩,S.mem ⟨i,j⟩⟩:lcs G i)^(p^a ⟨i,j⟩)=⟨_,cO⟩:=
    Zn (V7 _ _)
  rw[e1,hb,Finset.prod_filter]
  refine Tv rfl fun v _=>?_
  by_cases hv:v<j
  · rw[if_pos hv]
  · rw[if_neg hv,S.sK i j v (not_lt.mp hv),XC]
lemma aY.vO (S:aY p a g) (hp:0<p) (i:Fin c)
    (hlast:(i:ℕ)+1<c∨lcs G ((i:ℕ)+1)=⊥) {L:Type*} [CommGroup L]
    (π:lcs G i→*L) (hπ:Zu π)
    (kD:∀ x:lcs G i,π x =1↔(x:G)∈lcs G ((i:ℕ)+1)):
    ZB L=p^∑ v:Fin (r i),a ⟨i,v⟩:=by
 have adf:π.ker=(lcs G ((i:ℕ)+1)).subgroupOf (lcs G i):=by
  ext x
  rw[Zm,ZU,kD]
 rw[← S.CS hp i hlast]
 exact (Z9 ((QuotientGroup.quotientMulEquivOfEq adf).symm.trans
   (Xw π hπ)).toEquiv).symm
lemma aY.tJ (S:aY p a g) (hp:0<p) (i:Fin c)
    (hlast:(i:ℕ)+1<c∨lcs G ((i:ℕ)+1)=⊥) {L:Type*} [CommGroup L] [Finite L]
    (π:lcs G i→*L) (hπ:Zu π)
    (kD:∀ x:lcs G i,π x =1↔(x:G)∈lcs G ((i:ℕ)+1))
    (b:Fin (r i)→Fin (r i)→ℕ) (hb:∀ j v,(S.dH ⟨i,j⟩ ⟨i,v⟩).val=b j v):
    ∃ φ :((Fin (r i)→ℤ)⧸iW p (fun v=>a ⟨i,v⟩) b)≃+Additive L,
      ∀ x:Fin (r i)→ℤ,φ (ZR x)=
        j4 (fun v=>π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩) x:=by
  have ac2:∀ x:lcs G i,(x:G)∈lcs G ((i:ℕ)+1)→π x =1:=
    fun x hx => (kD x).2 hx
  have d5:ZA (ZF fun v=>π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩)=⊤:=by
    rw[Yn]
    intro z _
    obtain ⟨⟨x,hx⟩,rfl⟩:=hπ z
    rw [S.pI i π ac2 (fun v=> (S.nf.coord x ⟨i,v⟩).val)
      (m5 g S.mem (fun h=> (S.nf.coord x h).val) i) hx (S.oG i hx)]
    exact Subgroup.prod_mem _ fun v _=>
      X4 _ (ZD (SG v)) _
  have cZ:=S.vO hp i hlast π hπ kD
  have nW:∀ j,j4 (fun v=>π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩)
      (lJ p (fun v=>a ⟨i,v⟩) b j)=0:=by
    intro j
    apply FH
    beta_reduce
    rw[← ofMul_pow,S.abp i π ac2 j,ofMul_prod]
    simp only[ofMul_pow,hb]
  obtain ⟨φ, -,hφ⟩:=M8 hp _ b _ d5 cZ nW
  exact ⟨φ,hφ⟩
lemma aY.q6 (S:aY p a g) (i:Fin c) {L:Type*}
    [CommGroup L] (π:lcs G i→*L)
    (kD:∀ x:lcs G i,(x:G)∈lcs G ((i:ℕ)+1)→π x =1)
    (b:Fin (r i)→Fin (r i)→ℕ)
    (φ:((Fin (r i)→ℤ)⧸iW p (fun v=>a ⟨i,v⟩) b)≃+Additive L)
    (hφ:∀ x:Fin (r i)→ℤ,φ (ZR x)=
      j4 (fun v=>π ⟨g ⟨i,v⟩,S.mem ⟨i,v⟩⟩) x) {x:G} (hx:x∈lcs G i):
    φ (ZR (fun v=> ((S.nf.coord x ⟨i,v⟩:ℕ):ℤ)))=
      ZC (π ⟨x,hx⟩):=by
  rw [hφ,zS,S.pI i π kD (fun v=> (S.nf.coord x ⟨i,v⟩).val)
    (m5 g S.mem (fun h=> (S.nf.coord x h).val) i) hx (S.oG i hx),ofMul_prod]
  simp only[ofMul_pow,natCast_zsmul]
lemma aY.M5 [Finite G] (S:aY p a g) (hp:0<p) (h0:0<c)
    (hlast:1<c∨lcs G 1=⊥) (b:Fin (r ⟨0,h0⟩)→Fin (r ⟨0,h0⟩)→ℕ)
    (hb:∀ j v,(S.dH ⟨⟨0,h0⟩,j⟩ ⟨⟨0,h0⟩,v⟩).val=b j v):
    ∃ φ :((Fin (r ⟨0,h0⟩)→ℤ)⧸iW p (fun v=>a ⟨⟨0,h0⟩,v⟩) b)≃+
        Additive (Abelianization G),
      ∀ x,φ (ZR x)=j4 (fun v=>
        (ZH.comp (lcs G 0).subtype) ⟨g ⟨⟨0,h0⟩,v⟩,S.mem ⟨⟨0,h0⟩,v⟩⟩) x:=by
  refine S.tJ hp ⟨0,h0⟩ hlast (ZH.comp (lcs G 0).subtype)
    ?_ ?_ b hb
  · intro z
    obtain ⟨x,rfl⟩:=jG z
    exact ⟨⟨x,Nw x⟩,rfl⟩
  · intro x
    rw [Y5,Ue, ← Zm,X6,
      dG]
    try exact Vt
lemma aY.M9 [Finite G] (S:aY p a g) (hp:0<p) (h1:1<c)
    (hlast:2<c∨lcs G 2=⊥) (b:Fin (r ⟨1,h1⟩)→Fin (r ⟨1,h1⟩)→ℕ)
    (hb:∀ j v,(S.dH ⟨⟨1,h1⟩,j⟩ ⟨⟨1,h1⟩,v⟩).val=b j v):
    ∃ φ :((Fin (r ⟨1,h1⟩)→ℤ)⧸iW p (fun v=>a ⟨⟨1,h1⟩,v⟩) b)≃+Additive (g9 G),
      ∀ x,φ (ZR x)=
        j4 (fun v=>gI G ⟨g ⟨⟨1,h1⟩,v⟩,S.mem ⟨⟨1,h1⟩,v⟩⟩) x:=
  S.tJ hp ⟨1,h1⟩ hlast (gI G) n6 (fun x =>j5 x) b hb
lemma aY.MS [Finite G] (S:aY p a g) (hp:0<p) (h2:2<c)
    (hlast:3<c∨lcs G 3=⊥) (b:Fin (r ⟨2,h2⟩)→Fin (r ⟨2,h2⟩)→ℕ)
    (hb:∀ j v,(S.dH ⟨⟨2,h2⟩,j⟩ ⟨⟨2,h2⟩,v⟩).val=b j v):
    ∃ φ :((Fin (r ⟨2,h2⟩)→ℤ)⧸iW p (fun v=>a ⟨⟨2,h2⟩,v⟩) b)≃+Additive (pC G),
      ∀ x,φ (ZR x)=
        j4 (fun v=>jY G ⟨g ⟨⟨2,h2⟩,v⟩,S.mem ⟨⟨2,h2⟩,v⟩⟩) x:=
  S.tJ hp ⟨2,h2⟩ hlast (jY G) (og G) (fun x =>j7 x)
    b hb
end LfSimsLift
section LfFiber
variable {p:ℕ}
def jt {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:bC m)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):
    Set (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):=
  {C | ∃ G∈T,dW hp m G (⟨D,(B,C)⟩:bU p m)}
end LfFiber
section LfLead
def dM {Q L:Type*} [AddCommGroup Q] [CommGroup L] (φ:Q≃+Additive L):
    L≃*Multiplicative Q where
  toFun x:=Zo (φ.symm (ZC x))
  invFun y:=ZK (φ (UA y))
  left_inv x:=by simp
  right_inv y:=by simp
  map_mul' x y:=by
    show Zo (φ.symm (ZC x+ZC y))=_
    exact (congrArg Zo (map_add φ.symm _ _)).trans (ofAdd_add _ _)
lemma QO {Q L:Type*} [AddCommGroup Q] [CommGroup L] (φ:Q≃+Additive L) (x:L):
    dM φ x =Zo (φ.symm (ZC x)):=rfl
lemma yP {Q L:Type*} [AddCommGroup Q] [CommGroup L] (φ:Q≃+Additive L) {x:L}
    {q:Q} (h:φ q=ZC x):dM φ x =Zo q:=by
 rw[QO, ← h,AddEquiv.symm_apply_apply]
abbrev kT {n:ℕ} (p:ℕ) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):Type:=
  (Fin n→ℤ)⧸iW p a b
lemma KW {n:ℕ} (x:Fin n→ℤ) (j:Fin n):
    Y4 j (x j)=x j•(Y4 j (1:ℤ):Fin n→ℤ):=by
 funext i
 by_cases h:i=j
 · subst h
   simp
 · simp[U9,h]
lemma vX {n:ℕ} (p:ℕ) (a:Fin n→ℕ) (b:Fin n→Fin n→ℕ):
    ZA (ZF fun j:Fin n=>
      Zo (ZR (Y4 j (1:ℤ)):kT p a b))=⊤:=by
  rw[Yn]
  rintro z -
  obtain ⟨x,hx⟩:=Uh (UA z)
  have hz:z=Zo (ZR x:kT p a b):=by
   rw[hx]
   rfl
  rw[hz]
  have key:∀ s:Finset (Fin n),Zo
      (ZR (∑ j∈s,Y4 j (x j)):kT p a b)∈
      ZA (ZF fun j:Fin n=>
        Zo (ZR (Y4 j (1:ℤ)):kT p a b)):=by
    intro s
    refine X5 s ?_ ?_
    · rw[OM,Oy,ofAdd_zero]
      exact Ym _
    · intro j s hj ih
      rw[Tx hj,Oz,ofAdd_add]
      refine Yw _ ?_ ih
      rw[KW x j,O0,ofAdd_zsmul]
      exact PN _ (ZD (SG j)) _
  have h:=key Zb
  rwa[Finset.univ_sum_single]at h
lemma Eb {n p:ℕ} {a:Fin n→ℕ} {b:Fin n→Fin n→ℕ} {L:Type*} [CommGroup L]
    (φ:kT p a b≃+Additive L) {N:ℕ} (hL:ZB L=N):
    ZB (Multiplicative (kT p a b))=N:=by
 rw [← hL,Z9 (UA:Multiplicative (kT p a b)≃_),
   Z9 φ.toEquiv]
 exact Z9 ZK
abbrev aP {c:ℕ} (h2:2<c):Fin c:=⟨0,by omega⟩
abbrev a7 {c:ℕ} (h2:2<c):Fin c:=⟨1,by omega⟩
abbrev cE {c:ℕ} (h2:2<c):Fin c:=⟨2,h2⟩
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
  {g:aR c r→G}
def aY.jc (S:aY p a g) (h2:2<c):
    Fin (r (aP h2))→Fin (r (aP h2))→Fin (r (a7 h2))→ℕ:=
  fun j k v=> (S.nf.coord ⁅g ⟨aP h2,j⟩,g ⟨aP h2,k⟩⁆ ⟨a7 h2,v⟩).val
def aY.l9 (S:aY p a g) (h2:2<c):
    Fin (r (a7 h2))→Fin (r (aP h2))→Fin (r (cE h2))→ℕ:=
  fun j k v=> (S.nf.coord ⁅g ⟨a7 h2,j⟩,g ⟨aP h2,k⟩⁆ ⟨cE h2,v⟩).val
structure aY.k7 (S:aY p a g) (h2:2<c)
    (b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ)
    (b1:Fin (r (a7 h2))→Fin (r (a7 h2))→ℕ)
    (b2:Fin (r (cE h2))→Fin (r (cE h2))→ℕ) where
  φ1:kT p (fun v=>a ⟨aP h2,v⟩) b0≃+Additive (Abelianization G)
  φ2:kT p (fun v=>a ⟨a7 h2,v⟩) b1≃+Additive (g9 G)
  φ3:kT p (fun v=>a ⟨cE h2,v⟩) b2≃+Additive (pC G)
  ad6:∀ x,φ1 (ZR x)=j4 (fun v=>
    (ZH.comp (lcs G 0).subtype) ⟨g ⟨aP h2,v⟩,S.mem ⟨aP h2,v⟩⟩) x
  acV:∀ x,φ2 (ZR x)=
    j4 (fun v=>gI G ⟨g ⟨a7 h2,v⟩,S.mem ⟨a7 h2,v⟩⟩) x
  aee:∀ x,φ3 (ZR x)=
    j4 (fun v=>jY G ⟨g ⟨cE h2,v⟩,S.mem ⟨cE h2,v⟩⟩) x
  acO:ZB (g9 G)=p^∑ v,a ⟨a7 h2,v⟩
  acU:ZB (pC G)=p^∑ v,a ⟨cE h2,v⟩
lemma aY.vW [Finite G] (S:aY p a g) (hp:0<p)
    (h2:2<c) (hlast:3<c∨lcs G 3=⊥)
    (b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ)
    (b1:Fin (r (a7 h2))→Fin (r (a7 h2))→ℕ)
    (b2:Fin (r (cE h2))→Fin (r (cE h2))→ℕ)
    (F3:∀ j v,(S.dH ⟨aP h2,j⟩ ⟨aP h2,v⟩).val=b0 j v)
    (t7:∀ j v,(S.dH ⟨a7 h2,j⟩ ⟨a7 h2,v⟩).val=b1 j v)
    (v6:∀ j v,(S.dH ⟨cE h2,j⟩ ⟨cE h2,v⟩).val=b2 j v):
    Nonempty (S.k7 h2 b0 b1 b2):=by
 obtain ⟨φ1,h1⟩:=S.M5 hp (by omega) (XD (by omega)) b0 F3
 obtain ⟨φ2,jN⟩:=S.M9 hp (by omega) (XD h2) b1 t7
 obtain ⟨φ3,h3⟩:=S.MS hp h2 hlast b2 v6
 have c2:=S.vO hp (a7 h2) (XD (show (1:ℕ)+1<c by omega)) (gI G)
   n6 (fun x =>j5 x)
 have c3:=S.vO hp (cE h2) hlast (jY G) (og G)
   (fun x =>j7 x)
 exact ⟨⟨φ1,φ2,φ3,h1,jN,h3,c2,c3⟩⟩
variable {S:aY p a g} {h2:2<c} {b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ}
  {b1:Fin (r (a7 h2))→Fin (r (a7 h2))→ℕ} {b2:Fin (r (cE h2))→Fin (r (cE h2))→ℕ}
lemma aY.k7.NL (I:S.k7 h2 b0 b1 b2) (v:Fin (r (aP h2))):
    dM I.φ1 (ZH (g ⟨aP h2,v⟩))=
      Zo (ZR (Y4 v (1:ℤ))):=
  yP _ ((I.ad6 _).trans (rD _ v))
lemma aY.k7.abE (I:S.k7 h2 b0 b1 b2) (v:Fin (r (a7 h2))):
    dM I.φ2 (gI G ⟨g ⟨a7 h2,v⟩,S.mem ⟨a7 h2,v⟩⟩)=
      Zo (ZR (Y4 v (1:ℤ))):=
  yP _ ((I.acV _).trans (rD _ v))
lemma aY.k7.G8 (I:S.k7 h2 b0 b1 b2) {x:G} (hx:x∈lcs G 1):
    dM I.φ2 (gI G ⟨x,hx⟩)=Zo
      (ZR (fun v=> ((S.nf.coord x ⟨a7 h2,v⟩:ℕ):ℤ))):=
  yP _ (S.q6 (a7 h2) (gI G) (fun y hy=> (j5 y).2 hy)
    b1 I.φ2 I.acV hx)
lemma aY.k7.Qg (I:S.k7 h2 b0 b1 b2) {x:G} (hx:x∈lcs G 2):
    dM I.φ3 (jY G ⟨x,hx⟩)=Zo
      (ZR (fun v=> ((S.nf.coord x ⟨cE h2,v⟩:ℕ):ℤ))):=
  yP _ (S.q6 (cE h2) (jY G) (fun y hy=> (j7 y).2 hy)
    b2 I.φ3 I.aee hx)
variable {G':Type u} [Group G'] {g':aR c r→G'} {S':aY p a g'}
lemma aY.abi (hp:0<p) (I:S.k7 h2 b0 b1 b2)
    (I':S'.k7 h2 b0 b1 b2)
    (hT1:rS (dM I.φ1) (dM I.φ2)=rS (dM I'.φ1) (dM I'.φ2))
    (hT2:vI (dM I.φ1) (dM I.φ2) (dM I.φ3)=
      vI (dM I'.φ1) (dM I'.φ2) (dM I'.φ3)):
    S.jc h2=S'.jc h2∧S.l9 h2=S'.l9 h2:=by
 have ha:∀ i,dM I.φ1 (ZH (g ⟨aP h2,i⟩))=
     dM I'.φ1 (ZH (g' ⟨aP h2,i⟩)):= fun i=>
   (I.NL i).trans (I'.NL i).symm
 constructor
 · funext j k
   have hc:=ME (dM I.φ1) (dM I.φ2) (dM I'.φ1) (dM I'.φ2) hT1
     (fun i=>g ⟨aP h2,i⟩) (fun i=>g' ⟨aP h2,i⟩) ha j k
   have hc':=((I.G8 (cw (g ⟨aP h2,j⟩) (g ⟨aP h2,k⟩)).2).symm.trans hc).trans
     (I'.G8 (cw (g' ⟨aP h2,j⟩) (g' ⟨aP h2,k⟩)).2)
   exact JZ hp _ b1 I.φ2 I.acO (S.jc h2 j k) (S'.jc h2 j k)
     (fun v=> (S.nf.coord ⁅g ⟨aP h2,j⟩,g ⟨aP h2,k⟩⁆ ⟨a7 h2,v⟩).isLt)
     (fun v=> (S'.nf.coord ⁅g' ⟨aP h2,j⟩,g' ⟨aP h2,k⟩⁆ ⟨a7 h2,v⟩).isLt)
     (Zo.injective hc')
 · funext j k
   have hw:dM I.φ2 (gI G ⟨g ⟨a7 h2,j⟩,S.mem ⟨a7 h2,j⟩⟩)=
       dM I'.φ2 (gI G' ⟨g' ⟨a7 h2,j⟩,S'.mem ⟨a7 h2,j⟩⟩):=
     (I.abE j).trans (I'.abE j).symm
   have hc:=MO (dM I.φ1) (dM I.φ2) (dM I.φ3) (dM I'.φ1)
     (dM I'.φ2) (dM I'.φ3) hT2 _ _ hw (g ⟨aP h2,k⟩) (g' ⟨aP h2,k⟩) (ha k)
   have hc':=((I.Qg (v7 ⟨g ⟨a7 h2,j⟩,S.mem ⟨a7 h2,j⟩⟩
       (g ⟨aP h2,k⟩)).2).symm.trans hc).trans
     (I'.Qg (v7 ⟨g' ⟨a7 h2,j⟩,S'.mem ⟨a7 h2,j⟩⟩ (g' ⟨aP h2,k⟩)).2)
   exact JZ hp _ b2 I.φ3 I.acU (S.l9 h2 j k) (S'.l9 h2 j k)
     (fun v=> (S.nf.coord ⁅g ⟨a7 h2,j⟩,g ⟨aP h2,k⟩⁆ ⟨cE h2,v⟩).isLt)
     (fun v=> (S'.nf.coord ⁅g' ⟨a7 h2,j⟩,g' ⟨aP h2,k⟩⁆ ⟨cE h2,v⟩).isLt)
     (Zo.injective hc')
end LfLead
section LfLeadCount
variable {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
lemma wX (hp:p.Prime) (h2:2<c)
    (b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ)
    (b1:Fin (r (a7 h2))→Fin (r (a7 h2))→ℕ)
    (b2:Fin (r (cE h2))→Fin (r (cE h2))→ℕ) {s:ℕ} (hs:s≤ r (aP h2))
    (D:Finset (Fin (r (aP h2))×Fin (r (aP h2))))
    (hD:∀ q∈D,q.1<q.2∧(q.1:ℕ)<s)
    (w:Fin (r (aP h2))×Fin (r (aP h2))→Fin (r (a7 h2))→ℕ)
    (Λ :Set ((Fin (r (aP h2))→Fin (r (aP h2))→Fin (r (a7 h2))→ℕ)×
      (Fin (r (a7 h2))→Fin (r (aP h2))→Fin (r (cE h2))→ℕ)))
    (hΛ :∀ x∈Λ,∃ (G:Type u) (_:Group G) (_:Finite G) (g:aR c r→G)
      (S:aY p a g),
      (∀ j v,(S.dH ⟨aP h2,j⟩ ⟨aP h2,v⟩).val=b0 j v)∧
      (∀ j v,(S.dH ⟨a7 h2,j⟩ ⟨a7 h2,v⟩).val=b1 j v)∧
      (∀ j v,(S.dH ⟨cE h2,j⟩ ⟨cE h2,v⟩).val=b2 j v)∧
      (3<c∨lcs G 3=⊥)∧
      lcs G 1≤⁅ZA ((fun j=>g ⟨aP h2,j⟩) '' {j | (j:ℕ)<s}),
        ZA ((fun j=>g ⟨aP h2,j⟩) '' {j | (j:ℕ)<s})⁆⊔lcs G 2∧
      (∀ q∈D,S.jc h2 q.1 q.2=w q)∧
      x =(S.jc h2,S.l9 h2)):
    Λ.ncard≤∑ β∈(ZT (min (∑ v,a ⟨a7 h2,v⟩) (∑ v,a ⟨cE h2,v⟩)+1)).filter
        (fun β=> (∑ v,a ⟨cE h2,v⟩)≤ s*β),
      p ^ (s*(β *(r (a7 h2)+(∑ v,a ⟨cE h2,v⟩)+1 - β)))*
        p ^(((r (aP h2)).choose 2 - D.card)*(∑ v,a ⟨a7 h2,v⟩) -
          (r (aP h2) - s).choose 2*β):=by
  classical
  have oF:=hp.pos
  have:Finite (kT p (fun v=>a ⟨aP h2,v⟩) b0):=(n3 oF _ b0).1
  have:Finite (kT p (fun v=>a ⟨a7 h2,v⟩) b1):=(n3 oF _ b1).1
  have:Finite (kT p (fun v=>a ⟨cE h2,v⟩) b2):=(n3 oF _ b2).1
  have:Finite (Multiplicative (kT p (fun v=>a ⟨aP h2,v⟩) b0)):=
    Sb _ Zo
  have:Finite (Multiplicative (kT p (fun v=>a ⟨a7 h2,v⟩) b1)):=
    Sb _ Zo
  have:Finite (Multiplicative (kT p (fun v=>a ⟨cE h2,v⟩) b2)):=
    Sb _ Zo
  rcases Λ.eq_empty_or_nonempty with hE | ⟨x0,kV⟩
  · rw[hE,Y8]
    exact Z5 _
  obtain ⟨G0,_,_,g0,S0,F3,t7,v6,hl, -, -, -⟩:=hΛ x0 kV
  obtain ⟨I0⟩:=S0.vW oF h2 hl b0 b1 b2 F3 t7 v6
  have lV:=Eb I0.φ2 I0.acO
  have jU:=Eb I0.φ3 I0.acU
  have:=qX (L1:=Multiplicative (kT p (fun v=>a ⟨aP h2,v⟩) b0))
    (L2:=Multiplicative (kT p (fun v=>a ⟨a7 h2,v⟩) b1))
    (L3:=Multiplicative (kT p (fun v=>a ⟨cE h2,v⟩) b2))
  let gg:Fin (r (aP h2))→Multiplicative (kT p (fun v=>a ⟨aP h2,v⟩) b0):=
    fun j=>Zo (ZR (Y4 j (1:ℤ)))
  let yy:Fin (r (a7 h2))→Multiplicative (kT p (fun v=>a ⟨a7 h2,v⟩) b1):=
    fun j=>Zo (ZR (Y4 j (1:ℤ)))
  let vv:Fin (r (aP h2))×Fin (r (aP h2))→
      Multiplicative (kT p (fun v=>a ⟨a7 h2,v⟩) b1):=
    fun q=>Zo (ZR (fun v=> ((w q v:ℕ):ℤ)))
  obtain ⟨R, hR⟩:∃ R:((Fin (r (aP h2))→Fin (r (aP h2))→Fin (r (a7 h2))→ℕ)×
      (Fin (r (a7 h2))→Fin (r (aP h2))→Fin (r (cE h2))→ℕ))→
      ((Multiplicative (kT p (fun v=>a ⟨aP h2,v⟩) b0)→*
          Multiplicative (kT p (fun v=>a ⟨aP h2,v⟩) b0)→*
            Multiplicative (kT p (fun v=>a ⟨a7 h2,v⟩) b1))×
        (Multiplicative (kT p (fun v=>a ⟨a7 h2,v⟩) b1)→*
          Multiplicative (kT p (fun v=>a ⟨aP h2,v⟩) b0)→*
            Multiplicative (kT p (fun v=>a ⟨cE h2,v⟩) b2)))→Prop,R=
    fun x β=> ∃ (G:Type u) (_:Group G) (g:aR c r→G) (S:aY p a g)
      (I :S.k7 h2 b0 b1 b2),x =(S.jc h2,S.l9 h2)∧
        β=(rS (dM I.φ1) (dM I.φ2),vI (dM I.φ1) (dM I.φ2) (dM I.φ3)):=
    ⟨_,rfl⟩
  have abY:∀ x x' β,R x β→R x' β→x =x':=by
   intro x x' β h h'
   rw[hR]at h h'
   obtain ⟨G,_,g,S,I,rfl,rfl⟩:=h
   obtain ⟨G',_,g',S',I',rfl,hβ⟩:=h'
   obtain ⟨h1,jN⟩:=SI.inj hβ
   obtain ⟨e1,e2⟩:=aY.abi oF I I' h1 jN
   rw[e1,e2]
  have nZ:∀ x∈Λ,∃ β,β∈EE (Multiplicative (kT p (fun v=>a ⟨cE h2,v⟩) b2))
      s gg D vv∧R x β:=by
    intro x hx
    obtain ⟨G,_,_,g,S,F3,t7,v6,hl,dC,hDw,rfl⟩:=hΛ x hx
    obtain ⟨I⟩:=S.vW oF h2 hl b0 b1 b2 F3 t7 v6
    refine ⟨_,aaN (dM I.φ1) (dM I.φ2) (dM I.φ3)
      (fun j=>g ⟨aP h2,j⟩) gg (fun j=>I.NL j) dC D vv (fun q hq=>?_),?_⟩
    swap
    · rw[hR]
      exact ⟨G,inferInstance,g,S,I,rfl,rfl⟩
    refine (I.G8 (cw (g ⟨aP h2,q.1⟩) (g ⟨aP h2,q.2⟩)).2).trans ?_
    show _=Zo (ZR (fun v=> ((w q v:ℕ):ℤ)))
    rw[← hDw q hq]
    rfl
  let F:= fun x =>if h:x∈Λ then XT (nZ x h) else 1
  have hF:∀ x (h:x∈Λ),F x =XT (nZ x h):= fun x h=>dif_pos h
  have oR:∀ x∈Λ,F x∈EE (Multiplicative (kT p (fun v=>a ⟨cE h2,v⟩) b2))
      s gg D vv:= fun x h=>by
    rw[hF x h]
    exact (Yo (nZ x h)).1
  have eW:WT F Λ:=by
   intro x hx x' pW he
   refine abY x x' (F x) ?_ ?_
   · rw[hF x hx]
     exact (Yo (nZ x hx)).2
   · rw[he,hF x' pW]
     exact (Yo (nZ x' pW)).2
  refine (YL F oR eW (Zr _)).trans ?_
  exact Q5 hp hs lV jU yy (vX p _ b1) gg (vX p _ b0)
    D hD vv
end LfLeadCount
section LfFlat
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G}
  {r :ℕ→ℕ}
lemma aE.MH [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ}
    (hn:d.n=aD r c) (t k:Fin d.n) (hrec:d.s8 t k) (k':aR c (m9 r c)):
    ((hS.toaY hp hn).nf.coord ⁅X t,X k⁆ k').val=d.c t k (hS.aV hn k'):=by
 have wC:⁅X t,X k⁆=gQ X (d.c t k):=by
  rcases hrec with ⟨h1,h2,h3⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact hS.fF.EY t k h1 h2 h3
  · exact hS.fF.J9 t k h1 h2
  · exact hS.fF.Jy t k h1 h2
 have hx:=Yo (hS.lN ⁅X t,X k⁆)
 have h2:=hS.uY _ (d.c t k) hx.1 (fun v=>hS.bounded.2 t k v) (hx.2.symm.trans wC)
 show XT (hS.lN ⁅X t,X k⁆) (hS.aV hn k')=_
 rw[h2]
lemma aE.xd [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ}
    (hn:d.n=aD r c) (k1 k2 k3:aR c (m9 r c))
    (hrec:d.s8 (hS.aV hn k1) (hS.aV hn k2)):
    jv d (hS.aV hn k1).val (hS.aV hn k2).val (hS.aV hn k3).val=
      ((hS.toaY hp hn).nf.coord
        ⁅X (hS.aV hn k1),X (hS.aV hn k2)⁆ k3).val:=by
 unfold jv
 rw [dif_pos (show _∧_∧_ from
   ⟨(hS.aV hn k1).isLt,(hS.aV hn k2).isLt,(hS.aV hn k3).isLt⟩)]
 refine (if_pos ?_).trans ?_
 · exact hrec
 · exact (hS.MH hp hn _ _ hrec k3).symm
lemma aE.LI (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c) (h0:0<c)
    (dC:lcs G 1≤⁅ZA (u '' ZI d.s),
      ZA (u '' ZI d.s)⁆⊔lcs G 2):
    d.s ≤ r 0∧lcs G 1≤⁅ZA ((fun j:Fin (m9 r c ⟨0,h0⟩)=>
        X (hS.aV hn ⟨⟨0,h0⟩,j⟩)) '' {j | (j:ℕ)<d.s}),
      ZA ((fun j:Fin (m9 r c ⟨0,h0⟩)=>
        X (hS.aV hn ⟨⟨0,h0⟩,j⟩)) '' {j | (j:ℕ)<d.s})⁆⊔lcs G 2:=by
  have e0:aD r 0=0:=rfl
  have hsn:=hS.valid.zE
  have kZ:d.s≤ r 0:=by
   rcases Yl d.s with h | h
   · omega
   · have hl:=hS.valid.core ⟨d.s - 1,by omega⟩ (show d.s - 1<d.s by omega)
     have:=((hS.f4 ⟨d.s - 1,by omega⟩ 0).mp hl).2
     rw[e0]at this
     show d.s≤ r 0
     have h':d.s - 1< r 0:=by simpa using this
     omega
  have hX:∀ (k:ℕ) (hk:k<d.s) (hkr :k< m9 r c ⟨0,h0⟩),
      X (hS.aV hn ⟨⟨0,h0⟩,⟨k,hkr⟩⟩)=u k:=by
   intro k hk hkr
   have hv:hS.aV hn ⟨⟨0,h0⟩,⟨k,hkr⟩⟩=⟨k,by omega⟩:=by
     apply YQ
     rw[hS.p9 hn]
     show aD r 0+k=k
     rw[e0,zero_add]
   rw[hv]
   exact hS.core ⟨k,by omega⟩ hk
  have ab2:u '' ZI d.s=(fun j:Fin (m9 r c ⟨0,h0⟩)=>
      X (hS.aV hn ⟨⟨0,h0⟩,j⟩)) '' {j | (j:ℕ)<d.s}:=by
    ext z
    constructor
    · rintro ⟨k,hk,rfl⟩
      have k4:k<d.s:=hk
      exact ⟨⟨k,show k< r 0 by omega⟩,k4,hX k k4 _⟩
    · rintro ⟨j,hj,rfl⟩
      have m_:(j:ℕ)<d.s:=hj
      exact ⟨j.val,m_,(hX j.val m_ j.isLt).symm⟩
  rw[ab2]at dC
  exact ⟨kZ,dC⟩
lemma aE.wW [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ}
    (hn:d.n=aD r c) (h2:2<c) (j k:Fin (m9 r c (aP h2))) (v5:j<k)
    (v:Fin (m9 r c (a7 h2))):
    jv d (hS.aV hn ⟨aP h2,j⟩).val (hS.aV hn ⟨aP h2,k⟩).val
        (hS.aV hn ⟨a7 h2,v⟩).val=(hS.toaY hp hn).jc h2 j k v:=
  hS.xd hp hn _ _ _ (XD ⟨hS.kA hn _,hS.kA hn _,by
    rw[XS,hS.p9 hn,hS.p9 hn]
    exact Vm v5 _⟩)
lemma aE.I7 [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ}
    (hn:d.n=aD r c) (h2:2<c) (j:Fin (m9 r c (a7 h2)))
    (k:Fin (m9 r c (aP h2)))
    (hk:(k:ℕ)≤(d.df (hS.aV hn ⟨a7 h2,j⟩)).2.val) (v:Fin (m9 r c (cE h2))):
    jv d (hS.aV hn ⟨a7 h2,j⟩).val (hS.aV hn ⟨aP h2,k⟩).val
        (hS.aV hn ⟨cE h2,v⟩).val=(hS.toaY hp hn).l9 h2 j k v:=
  hS.xd hp hn _ _ _ (XU (XD ⟨hS.kA hn _,by
    rw[hS.p9 hn]
    show 0+(k:ℕ)≤_
    omega⟩))
end LfFlat
section LfCBGen
lemma Q7 (d:aO) (t k w:Fin d.n) (hrec:d.s8 t k):
    jv d t.val k.val w.val=d.c t k w:=by
 unfold jv
 rw[dif_pos ⟨t.isLt,k.isLt,w.isLt⟩]
 exact if_pos hrec
lemma abb {p:ℕ} (oF:0<p) {d:aO} (hb:d.Bounded p) (i j k:ℕ):
    jv d i j k<p^l6 d k:=by
 unfold jv l6
 by_cases h:i<d.n∧j<d.n∧k<d.n
 · rw[dif_pos h,dif_pos h.2.2]
   split_ifs
   · exact hb.2 _ _ _
   · exact Y7 oF _
 · rw[dif_neg h]
   exact Y7 oF _
end LfCBGen
section LfCBGroup
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G}
  {r :ℕ→ℕ}
lemma aE.wQ (hS:aE p u d X r):
    lcs G 1≤⁅ZA (u '' ZI d.s),ZA (u '' ZI d.s)⁆⊔
      lcs G 2:=by
 refine (hS.y6 1).trans (sup_le_sup_right ?_ _)
 rw[ZE]
 rintro _ ⟨t,ht,rfl⟩
 have jf:d.lv t=1:=ht
 have l_:=hS.fF.HW t (by omega)
 have h1:(d.df t).1< (d.df t).2:=hS.valid.pU t jf
 have h2:((d.df t).2:ℕ)<d.s:=hS.valid.k_ t (by omega)
 have hf:((d.df t).1:ℕ)<d.s:=U7 (XS.mp h1) h2
 rw[Xm,l_,hS.core _ hf,hS.core _ h2]
 exact Zv (ZD ⟨_,hf,rfl⟩)
   (ZD ⟨_,h2,rfl⟩)
lemma aE.JQ (hS:aE p u d X r) {c:ℕ} (hn:d.n=aD r c)
    (hc:1≤ c):lcs G c=⊥:=by
 rw[eq_bot_iff]
 refine (hS.LL c hc).trans ?_
 rw[ZE]
 rintro _ ⟨t,ht,rfl⟩
 exfalso
 have h1:=hS.JH hn t
 have h2:c≤d.lv t:=ht
 omega
lemma aE.wB (hS:aE p u d X r) (hn:d.n=aD r 3) {i j k:ℕ}
    (h:jv d i j k≠0):
    (i < j∧j<aD r 1∧aD r 1≤k∧k<aD r 3)∨
      (aD r 1≤ i∧i<aD r 2∧j<aD r 1∧j≤ cQ d r (i - aD r 1)∧
        aD r 2≤k∧k<aD r 3):=by
 unfold jv at h
 by_cases hr :i<d.n∧j<d.n∧k<d.n
 swap
 · rw[dif_neg hr]at h
   exact absurd rfl h
 rw[dif_pos hr]at h
 by_cases hrec:d.s8 ⟨i,hr.1⟩ ⟨j,hr.2.1⟩
 swap
 · rw[if_neg hrec]at h
   exact absurd rfl h
 rw[if_pos hrec]at h
 have Nq:=hS.valid.A3 _ _ _ h
 have hk3:=hS.JH hn ⟨k,hr.2.2⟩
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
   have CY:aD r 1≤aD r (d.lv ⟨k,hr.2.2⟩):=iw r (by omega)
   have h3':i<j:=h3
   exact ⟨h3',by omega,by omega,hkn⟩
 · right
   obtain ⟨i1,i2⟩:=(hS.f4 ⟨i,hr.1⟩ 1).mp h1
   have i1':aD r 1≤ i:=i1
   have i2':i<aD r 1+r 1:=i2
   have hlk:d.lv ⟨k,hr.2.2⟩=2:=by omega
   rw[hlk]at ki1'
   have Gp:=k9 d r ⟨i,hr.1⟩ (i - aD r 1)
     (by show aD r 1+(i - aD r 1)=i; omega)
   have LY:=hS.valid.k_ ⟨i,hr.1⟩ (by omega)
   have hc0:=hS.valid.core (d.df ⟨i,hr.1⟩).2 LY
   obtain ⟨-,c2⟩:=(hS.f4 _ 0).mp hc0
   have c2':((d.df ⟨i,hr.1⟩).2:ℕ)<aD r 0+r 0:= c2
   have jN:j≤((d.df ⟨i,hr.1⟩).2:ℕ):=h2
   refine ⟨i1',by omega,by omega,?_,ki1',hkn⟩
   rw[Gp]
   exact jN
 · exfalso
   omega
lemma aE.N5 (hp:p.Prime) (hS:aE p u d X r) (t:Fin d.n)
    (hl:d.lv t=1) (k:ℕ):
    jv d (d.df t).1.val (d.df t).2.val k=if k=t.val then 1 else 0:=by
  have f9:(d.df t).1< (d.df t).2:=hS.valid.pU t hl
  have LY:((d.df t).2:ℕ)<d.s:=hS.valid.k_ t (by omega)
  have hl0:d.lv (d.df t).1=0:=by
   have:=hS.valid.yF t (by omega)
   omega
  have adh:d.lv (d.df t).2=0:=hS.valid.core _ LY
  have wC:=hS.fF.EY _ _ hl0 adh f9
  have l_:=hS.fF.HW t (by omega)
  have hbd:∀ v,delta t 1 v<p^d.a v:=by
   intro v
   unfold delta
   split_ifs
   · exact one_lt_pow' hp.one_lt (by have:=hS.a_pos v; omega)
   · exact Y7 hp.pos _
  have heq:=hS.uY (d.c (d.df t).1 (d.df t).2) (delta t 1)
    (fun v=>hS.bounded.2 _ _ v) hbd
    (wC.symm.trans (l_.symm.trans (by rw[L8,pow_one])))
  by_cases hk:k<d.n
  · show jv d (d.df t).1.val (d.df t).2.val (⟨k,hk⟩:Fin d.n).val=_
    rw[Q7 d (d.df t).1 (d.df t).2 ⟨k,hk⟩ (XD ⟨hl0,adh,f9⟩),heq]
    show (if (⟨k,hk⟩:Fin d.n)=t then 1 else 0)=_
    by_cases rJ:k=t.val
    · rw[if_pos (YQ rJ:(⟨k,hk⟩:Fin d.n)=t),if_pos rJ]
    · rw[if_neg (fun h'=>rJ (congrArg SN h')),if_neg rJ]
  · have h1:jv d (d.df t).1.val (d.df t).2.val k=0:=by
      unfold jv
      rw[dif_neg (fun h'=>hk h'.2.2)]
    rw[h1,if_neg (by have:=t.isLt; omega)]
lemma aE.JM (hp:p.Prime) (hS:aE p u d X r) (bR:2≤d.s) {j:ℕ}
    (hj:j< r 1) (k:ℕ):
    jv d (vE d r j) (cQ d r j) k=if k=aD r 1+j then 1 else 0:=by
  obtain ⟨h,hl⟩:=hS.qK bR j hj
  rw[tB d r ⟨aD r 1+j,h⟩ j rfl,k9 d r ⟨aD r 1+j,h⟩ j rfl]
  exact hS.N5 hp ⟨aD r 1+j,h⟩ hl k
lemma aE.r5 (hS:aE p u d X r) (bR:2≤d.s) {j:ℕ}
    (hj:j< r 1):vE d r j<cQ d r j:=by
 obtain ⟨h,hl⟩:=hS.qK bR j hj
 rw[tB d r ⟨aD r 1+j,h⟩ j rfl,k9 d r ⟨aD r 1+j,h⟩ j rfl]
 exact hS.valid.pU _ hl
lemma aE.zY (hS:aE p u d X r) (bR:2≤d.s) {j j':ℕ}
    (hj:j< r 1) (m_:j'< r 1) (h1:vE d r j=vE d r j')
    (h2:cQ d r j= cQ d r j'):j=j':=by
 obtain ⟨h,hl⟩:=hS.qK bR j hj
 obtain ⟨h',hl'⟩:=hS.qK bR j' m_
 rw[tB d r ⟨aD r 1+j,h⟩ j rfl,tB d r ⟨aD r 1+j',h'⟩ j' rfl]at h1
 rw[k9 d r ⟨aD r 1+j,h⟩ j rfl,k9 d r ⟨aD r 1+j',h'⟩ j' rfl]at h2
 have e:=hS.Mw _ _ hl hl' (YQ h1) (YQ h2)
 have e':aD r 1+j=aD r 1+j':= congrArg SN e
 omega
lemma aE.aaL [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ}
    (hn:d.n=aD r c) (h2:2<c) (r':Fin c→ℕ) (hr :∀ i:Fin c,r i.val=r' i)
    (a':aR c r'→ℕ) (ha:∀ k:aR c r',a' k=l6 d (aD r k.1.val+k.2.val)):
    ∃ (g':aR c r'→G) (S:aY p a' g'),
      (∀ (i:Fin c) (j v:Fin (r' i)),(S.dH ⟨i,j⟩ ⟨i,v⟩).val=
        t5 d (aD r i.val+j.val) (aD r i.val+v.val))∧
      (∀ (j k:Fin (r' (aP h2))) (v:Fin (r' (a7 h2))),j<k→
        S.jc h2 j k v=jv d (aD r 0+j.val) (aD r 0+k.val) (aD r 1+v.val))∧
      (∀ (j:Fin (r' (a7 h2))) (k:Fin (r' (aP h2))) (v:Fin (r' (cE h2))),
        k.val≤ cQ d r j.val→
        S.l9 h2 j k v=jv d (aD r 1+j.val) (aD r 0+k.val) (aD r 2+v.val))∧
      lcs G 1≤⁅ZA ((fun j=>g' ⟨aP h2,j⟩) '' {j | (j:ℕ)<d.s}),
        ZA ((fun j=>g' ⟨aP h2,j⟩) '' {j | (j:ℕ)<d.s})⁆⊔lcs G 2:=by
  have hr':m9 r c=r':= funext hr
  subst hr'
  have vY:a'= fun k=>d.a (hS.aV hn k):=
    funext fun k=> (ha k).trans (hS.tW hn k)
  subst vY
  refine ⟨fun k=>X (hS.aV hn k),hS.toaY hp hn,fun i j v=>?_,
    fun j k v v5=>?_,fun j k v hk=>?_,?_⟩
  · exact (hS.vQ hp hn ⟨i,j⟩ ⟨i,v⟩).symm
  · exact (hS.wW hp hn h2 j k v5 v).symm
  · have k4:(k:ℕ)≤(d.df (hS.aV hn ⟨a7 h2,j⟩)).2.val:=by
      rw[← k9 d r (hS.aV hn ⟨a7 h2,j⟩) j.val rfl]
      exact hk
    exact (hS.I7 hp hn h2 j k k4 v).symm
  · exact (hS.LI hn (by omega) hS.wQ).2
end LfCBGroup
section LfCBCount
def k5 {p m:ℕ} (D:bC m)
    (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)) (i j k:ℕ):ℕ:=
  if h:i<D.2.2.1.tot∧j<D.2.2.1.tot∧k<D.2.2.1.tot then
    (C ⟨i,h.1⟩ ⟨j,h.2.1⟩ ⟨k,h.2.2⟩).val
  else 0
def adL {p m:ℕ} (D:bC m) (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))
    (i j:ℕ):ℕ:=
  if h:i<D.2.2.1.tot∧j<D.2.2.1.tot then (B ⟨i,h.1⟩ ⟨j,h.2⟩).val else 0
def ad2 {m:ℕ} (D:bC m) (k:ℕ):ℕ:=
  if h:k<D.2.1.val - 1 then (D.2.2.2.1.1 ⟨k,h⟩).val else 0
def dY {m:ℕ} (D:bC m) (j:ℕ):ℕ:=
  if h:j<D.2.2.1.r2 then (D.2.2.2.2.1.1 ⟨j,h⟩).val else 0
lemma NW {p m:ℕ} (D:bC m)
    (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))
    (i j k:Fin D.2.2.1.tot):k5 D C i.val j.val k.val=(C i j k).val:=by
 unfold k5
 rw[dif_pos ⟨i.isLt,j.isLt,k.isLt⟩]
lemma aE.k8 {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO}
    {X:Fin d.n→G} {r :ℕ→ℕ} [Finite G] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bY:d.n≤ m) (bR:2≤d.s) (hsum:∑ t,d.a t=m) {D:bC m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.lD hp m bY bR hsum=⟨D,(B,C)⟩):
    hS.nL=D.1.val∧d.s=D.2.1.val∧(∀ i<hS.nL,r i=aW D i)∧l6 d=r8 D ∧
      k5 D C=jv d∧adL D B=t5 d∧(∀ k<d.s - 1,oO d r k=ad2 D k)∧
      (∀ j< r 1,vE d r j=dY D j):=by
 refine ⟨(hS.Lr hp bY bR hsum).symm.trans (congrArg rdC e),
   (hS.K_ hp bY bR hsum).symm.trans (congrArg rdS e),fun i hi=>?_,?_,?_,?_,
   fun k hk=>?_,fun j hj=>?_⟩
 · have h:= congrFun (congrArg rdR e) i
   rw[hS.EZ hp bY bR hsum,dif_pos hi]at h
   exact h
 · funext j
   exact (hS.E0 hp bY bR hsum j).symm.trans (congrFun (congrArg rdA e) j)
 · funext i j k
   exact ((hS.GG hp bY bR hsum i j k).symm.trans
     (congrFun (congrFun (congrFun (congrArg aaw e) i) j) k)).symm
 · funext i j
   exact ((hS.ED hp bY bR hsum i j).symm.trans
     (congrFun (congrFun (congrArg rdB e) i) j)).symm
 · have h:= congrFun (congrArg aa_ e) k
   rw[hS.DJ hp bY bR hsum,dif_pos hk]at h
   exact h
 · have h:= congrFun (congrArg rdF e) j
   rw [hS.La hp bY bR hsum,dif_pos (show j< (hS.gz hp bY).r2 by
     rw[hS.oQ hp bY bR]; exact hj)]at h
   exact h
lemma Bl {G₁ G₂:Type u} [Group G₁] [Group G₂] {p:ℕ} {u₁:ℕ→G₁}
    {d₁:aO} {X₁:Fin d₁.n→G₁} {r₁:ℕ→ℕ} {u₂:ℕ→G₂} {d₂:aO}
    {X₂:Fin d₂.n→G₂} {r₂:ℕ→ℕ} (jR:aE p u₁ d₁ X₁ r₁)
    (l5:aE p u₂ d₂ X₂ r₂) (o7:2≤d₁.s) (hs:d₁.s=d₂.s) (gC:r₁ 1=r₂ 1)
    (oC:∀ k<d₁.s - 1,oO d₁ r₁ k= oO d₂ r₂ k):
    ∀ j< r₁ 1,cQ d₁ r₁ j= cQ d₂ r₂ j:=by
 have p8:2≤d₂.s:=by omega
 have ad5 :∀ k,((ZT (r₁ 1)).filter (fun j=>cQ d₁ r₁ j=k)).card=
     ((ZT (r₁ 1)).filter (fun j=>cQ d₂ r₂ j=k)).card:=by
   intro k
   by_cases hk:1≤k∧k<d₁.s
   · have h:= oC (k - 1) (by omega)
     unfold oO at h
     rw[← gC,show k - 1+1=k by omega]at h
     exact h
   · have e1:(ZT (r₁ 1)).filter (fun j=>cQ d₁ r₁ j=k)= ∅ :=
       WX.mpr fun j hj=>by
         have:=jR.jO o7 j (Zz.mp hj)
         omega
     have e2:(ZT (r₁ 1)).filter (fun j=>cQ d₂ r₂ j=k)= ∅ :=
       WX.mpr fun j hj=>by
         have m_:j< r₂ 1:=by rw[← gC]; exact Zz.mp hj
         have:=l5.jO p8 j m_
         omega
     rw[e1,e2]
 intro j hj
 exact w6 _ _ _ (fun i j hij hj=>jR.x8 o7 i j hij hj)
   (fun i j hij hj=>l5.x8 p8 i j hij (by rw[← gC]; exact hj)) ad5 j hj
abbrev kM {m:ℕ} (D:bC m) (h2:2<D.1.val):Type:=
  (Fin (aF D (aP h2))→Fin (aF D (aP h2))→Fin (aF D (a7 h2))→ℕ)×
    (Fin (aF D (a7 h2))→Fin (aF D (aP h2))→Fin (aF D (cE h2))→ℕ)
abbrev EW (p:ℕ) {m:ℕ} (D:bC m) (h2:2<D.1.val):Type:=
  (v:Fin (aF D (cE h2)))→Fin (p^cP D ⟨cE h2,v⟩)
def jV {p m:ℕ} (D:bC m) (h2:2<D.1.val)
    (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):kM D h2:=
  (fun j k v=>k5 D C (aD (aW D) 0+j.val) (aD (aW D) 0+k.val)
      (aD (aW D) 1+v.val),
    fun j k v=>k5 D C (aD (aW D) 1+j.val) (aD (aW D) 0+k.val)
      (aD (aW D) 2+v.val))
def qZ {p m:ℕ} (oF:0<p) (D:bC m) (h2:2<D.1.val)
    (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):
    Fin (aF D (aP h2))×Fin (aF D (aP h2))→EW p D h2:=
  fun q v=> ⟨k5 D C (aD (aW D) 0+q.1.val) (aD (aW D) 0+q.2.val)
      (aD (aW D) 2+v.val) % p^cP D ⟨cE h2,v⟩,VY _ (Y7 oF _)⟩
def nQ {m:ℕ} (D:bC m) (h2:2<D.1.val) (co:ℕ→ℕ) (x:kM D h2):
    kM D h2:=
  (fun j k v=>if j<k then x.1 j k v else 0,
    fun j k v=>if k.val≤ co j.val then x.2 j k v else 0)
def gT {m:ℕ} (D:bC m) (h2:2<D.1.val) (f co:ℕ→ℕ):
    Finset (Fin (aF D (aP h2))×Fin (aF D (aP h2))):=
  Zb.filter (fun q=> ∃ j:Fin (aF D (a7 h2)),q.1.val= f j.val∧q.2.val= co j.val)
def Dw {m:ℕ} (D:bC m) (h2:2<D.1.val) (f co:ℕ→ℕ)
    (q:Fin (aF D (aP h2))×Fin (aF D (aP h2))) (v:Fin (aF D (a7 h2))):ℕ:=
  if q.1.val= f v.val∧q.2.val= co v.val then 1 else 0
def iO {p m:ℕ} (D:bC m) (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))
    (i:Fin D.1.val) (j v:Fin (aF D i)):ℕ:=
  adL D B (aD (aW D) i.val+j.val) (aD (aW D) i.val+v.val)
def yW (p:ℕ) {m:ℕ} (D:bC m) (h2:2<D.1.val)
    (b0:Fin (aF D (aP h2))→Fin (aF D (aP h2))→ℕ)
    (b1:Fin (aF D (a7 h2))→Fin (aF D (a7 h2))→ℕ)
    (b2:Fin (aF D (cE h2))→Fin (aF D (cE h2))→ℕ)
    (Dp:Finset (Fin (aF D (aP h2))×Fin (aF D (aP h2))))
    (w:Fin (aF D (aP h2))×Fin (aF D (aP h2))→Fin (aF D (a7 h2))→ℕ):
    Set (kM D h2):=
  {x | (∃ (G:Type) (_:Group G) (_:Finite G) (g:aR D.1.val (aF D)→G)
      (S:aY p (cP D) g),
      (∀ j v,(S.dH ⟨aP h2,j⟩ ⟨aP h2,v⟩).val=b0 j v)∧
      (∀ j v,(S.dH ⟨a7 h2,j⟩ ⟨a7 h2,v⟩).val=b1 j v)∧
      (∀ j v,(S.dH ⟨cE h2,j⟩ ⟨cE h2,v⟩).val=b2 j v)∧
      (3<D.1.val∨lcs G 3=⊥)∧
      lcs G 1≤⁅ZA ((fun j=>g ⟨aP h2,j⟩) '' {j | (j:ℕ)<D.2.1.val}),
        ZA ((fun j=>g ⟨aP h2,j⟩) '' {j | (j:ℕ)<D.2.1.val})⁆⊔lcs G 2∧
      (∀ q∈Dp,S.jc h2 q.1 q.2=w q)∧
      x =(S.jc h2,S.l9 h2))∧
    (∀ j k v,x.1 j k v<p^cP D ⟨a7 h2,v⟩)∧
    (∀ j k v,x.2 j k v<p^cP D ⟨cE h2,v⟩)}
def l4 (p:ℕ) {m:ℕ} (oF:0<p) (D:bC m) (h2:2<D.1.val)
    (Dp:Finset (Fin (aF D (aP h2))×Fin (aF D (aP h2)))):
    Set (Fin (aF D (aP h2))×Fin (aF D (aP h2))→EW p D h2):=
  {c | ∀ q,q∉(Zb.filter
      (fun q:Fin (aF D (aP h2))×Fin (aF D (aP h2))=>q.1<q.2)) \ Dp→
    c q= fun _=> ⟨0,Y7 oF _⟩}
structure Ej (p:ℕ) {m:ℕ} (oF:0<p) (D:bC m) (h2:2<D.1.val)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)) (co:ℕ→ℕ)
    (C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):Prop where
  zero : ∀ i j k,k5 D C i j k≠0→
    (i < j∧j<aD (aW D) 1∧aD (aW D) 1≤k∧k<aD (aW D) 3)∨
      (aD (aW D) 1≤ i∧i<aD (aW D) 2∧j<aD (aW D) 1∧
        aD (aW D) 2≤k∧k<aD (aW D) 3)
  bd:∀ i j k,k5 D C i j k<p^r8 D k
  adZ :∃ x∈yW p D h2 (iO D B (aP h2)) (iO D B (a7 h2)) (iO D B (cE h2))
      (gT D h2 (dY D) co) (Dw D h2 (dY D) co),jV D h2 C=nQ D h2 co x
  LL:qZ oF D h2 C∈l4 p oF D h2 (gT D h2 (dY D) co)
lemma aE.aaf {G:Type} [Group G] [Finite G] {p:ℕ} {u:ℕ→G} {d:aO}
    {X:Fin d.n→G} {r :ℕ→ℕ} (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bY:d.n≤ m) (bR:2≤d.s) (hsum:∑ t,d.a t=m) {D:bC m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.lD hp m bY bR hsum=⟨D,(B,C)⟩) (h2:2<D.1.val) (h3:D.1.val=3)
    (co:ℕ→ℕ) (Gp:∀ j< r 1,cQ d r j= co j):
    Ej p hp.pos D h2 B co C:=by
 obtain ⟨cf1,cf2,cf3,cf4,cf5,cf6, -,cf8⟩:=hS.k8 hp bY bR hsum e
 have hn:d.n=aD r D.1.val:=by rw[← cf1]; exact hS.iE.symm
 have y4:∀ w≤D.1.val,aD r w=aD (aW D) w:=
   lL (fun w hw=>cf3 w (by rw[cf1]; exact hw))
 have hn3:d.n=aD r 3:=by rw[hn,h3]
 have f1:=y4 1 (by omega)
 have f2:=y4 2 (by omega)
 have f3:=y4 3 (by omega)
 have e0:aD r 0=0:=rfl
 have e0':aD (aW D) 0=0:=rfl
 have e01:aD r 1=aD r 0+r 0:=dO r 0
 have e12:aD r 2=aD r 1+r 1:=dO r 1
 have kG:r 0=aW D 0:= cf3 0 (by rw[cf1]; omega)
 have gC:r 1=aW D 1:= cf3 1 (by rw[cf1]; omega)
 obtain ⟨g',S,hpw,KE,hl2,dC⟩:=hS.aaL hp hn h2 (aF D)
   (fun i=>cf3 i.val (by rw[cf1]; exact i.isLt)) (cP D) (fun k=>by
     show r8 D (aD (aW D) k.1.val+k.2.val)=_
     rw[cf4,y4 _ k.1.isLt.le])
 have acD:∀ (i:Fin D.1.val) (j v:Fin (aF D i)),
     (S.dH ⟨i,j⟩ ⟨i,v⟩).val=iO D B i j v:=by
  intro i j v
  rw[hpw, ← cf6]
  unfold iO
  rw[y4 _ i.isLt.le]
 refine ⟨fun i j k h=>?_,fun i j k=>?_,
   ⟨(S.jc h2,S.l9 h2),⟨⟨G,inferInstance,inferInstance,g',S,acD (aP h2),
     acD (a7 h2),acD (cE h2),?_,?_,?_,rfl⟩,fun j k v=>Fin.isLt _,
     fun j k v=>Fin.isLt _⟩,?_⟩,?_⟩
 ·
   rw[cf5]at h
   have hz:=hS.wB hn3 h
   rw[f1,f2,f3]at hz
   rcases hz with ⟨a1,a2,a3,a4⟩ | ⟨b1,b2,b3, -,b5,b6⟩
   · exact XD ⟨a1,a2,a3,a4⟩
   · exact XU ⟨b1,b2,b3,b5,b6⟩
 ·
   rw[cf5, ← cf4]
   exact abb hp.pos hS.bounded i j k
 ·
   have hb:=hS.JQ hn (by omega)
   rw[h3]at hb
   exact XU hb
 ·
   rw[← cf2]
   exact dC
 ·
   intro q hq
   obtain ⟨j,uh,Bk⟩:=(ZJ.mp hq).2
   have ko:j.val< r 1:=by
    have:j.val<aW D 1:=j.isLt
    omega
   rw[← cf8 _ ko]at uh
   rw[← Gp _ ko]at Bk
   have f9:q.1<q.2:=by
    show q.1.val<q.2.val
    rw[uh,Bk]
    exact hS.r5 bR ko
   funext v
   have hv:v.val< r 1:=by
    have:v.val<aW D 1:=v.isLt
    omega
   rw [KE q.1 q.2 v f9,e0,XP,XP,uh,Bk,
     hS.JM hp bR ko]
   unfold Dw
   rw[uh,Bk, ← cf8 _ hv, ← Gp _ hv]
   by_cases hvj:v.val=j.val
   · rw[if_pos (by omega),if_pos ⟨by rw[hvj],by rw[hvj]⟩]
   · rw[if_neg (by omega),if_neg]
     rintro ⟨n5,jN⟩
     exact hvj (hS.zY bR hv ko n5.symm jN.symm)
 ·
   refine Vw (funext fun j=>funext fun k=>funext fun v=>?_)
     (funext fun j=>funext fun k=>funext fun v=>?_)
   · show k5 D C (aD (aW D) 0+j.val) (aD (aW D) 0+k.val)
         (aD (aW D) 1+v.val)=if j<k then S.jc h2 j k v else 0
     rw[cf5,e0', ← f1]
     split_ifs with v5
     · rw[KE j k v v5,e0]
     · by_contra d6
       have hj0:j.val<aW D 0:=j.isLt
       rcases hS.wB hn3 d6 with ⟨a1, -⟩ | ⟨b1, -⟩
       · exact v5 (by show j.val<k.val; omega)
       · omega
   · show k5 D C (aD (aW D) 1+j.val) (aD (aW D) 0+k.val)
         (aD (aW D) 2+v.val)=if k.val≤ co j.val then S.l9 h2 j k v else 0
     have uh:j.val< r 1:=by
      have:j.val<aW D 1:=j.isLt
      omega
     rw[cf5,e0', ← f1, ← f2, ← Gp j.val uh]
     split_ifs with hk
     · rw[hl2 j k v hk,e0]
     · by_contra d6
       have C7:k.val<aW D 0:=k.isLt
       rcases hS.wB hn3 d6 with ⟨a1,a2, -, -⟩ | ⟨-, -, -,b4, -, -⟩
       · omega
       · rw[Yj]at b4
         exact hk (by omega)
 ·
   simp only[l4,Set.mem_ofPred_eq]
   intro q hq
   funext v
   apply YQ
   have hz:jv d q.1.val q.2.val (aD r 2+v.val)=0:=by
    by_cases f9:q.1<q.2
    · have hqD:q∈gT D h2 (dY D) co:=by
        by_contra hc
        exact hq (X9.mpr ⟨ZJ.mpr ⟨Ze _,f9⟩,hc⟩)
      obtain ⟨j,uh,Bk⟩:=(ZJ.mp hqD).2
      have ko:j.val< r 1:=by
       have:j.val<aW D 1:=j.isLt
       omega
      rw[uh,Bk, ← cf8 _ ko, ← Gp _ ko,hS.JM hp bR ko,if_neg (by omega)]
    · by_contra d6
      have hq0:q.1.val<aW D 0:=q.1.isLt
      rcases hS.wB hn3 d6 with ⟨a1, -⟩ | ⟨b1, -⟩
      · exact f9 a1
      · omega
   show k5 D C (aD (aW D) 0+q.1.val) (aD (aW D) 0+q.2.val)
       (aD (aW D) 2+v.val) % p^cP D ⟨cE h2,v⟩=0
   rw[cf5,e0',XP,XP, ← f2,hz,Nat.zero_mod]
lemma KQ {p m:ℕ} (oF:0<p) {D:bC m} (h2:2<D.1.val)
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)} {co:ℕ→ℕ}
    {C C':Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (hC:Ej p oF D h2 B co C) (hC':Ej p oF D h2 B co C')
    (h1:jV D h2 C=jV D h2 C') (h3:qZ oF D h2 C=qZ oF D h2 C'):
    C=C':=by
 have e0:aD (aW D) 0=0:=rfl
 have e01:aD (aW D) 1=aD (aW D) 0+aW D 0:=dO _ 0
 have e12:aD (aW D) 2=aD (aW D) 1+aW D 1:=dO _ 1
 have e23:aD (aW D) 3=aD (aW D) 2+aW D 2:=dO _ 2
 have K1:∀ j0 k0 v (hj:j0<aW D 0) (hk:k0<aW D 0) (hv:v<aW D 1),
     k5 D C (aD (aW D) 0+j0) (aD (aW D) 0+k0) (aD (aW D) 1+v)=
       k5 D C' (aD (aW D) 0+j0) (aD (aW D) 0+k0) (aD (aW D) 1+v):=
   fun j0 k0 v hj hk hv=>congrFun (congrFun (congrFun (congrArg Ve h1)
     (⟨j0,hj⟩:Fin (aF D (aP h2)))) (⟨k0,hk⟩:Fin (aF D (aP h2))))
     (⟨v,hv⟩:Fin (aF D (a7 h2)))
 have K2:∀ j0 k0 v (hj:j0<aW D 1) (hk:k0<aW D 0) (hv:v<aW D 2),
     k5 D C (aD (aW D) 1+j0) (aD (aW D) 0+k0) (aD (aW D) 2+v)=
       k5 D C' (aD (aW D) 1+j0) (aD (aW D) 0+k0) (aD (aW D) 2+v):=
   fun j0 k0 v hj hk hv=>congrFun (congrFun (congrFun (congrArg Pq h1)
     (⟨j0,hj⟩:Fin (aF D (a7 h2)))) (⟨k0,hk⟩:Fin (aF D (aP h2))))
     (⟨v,hv⟩:Fin (aF D (cE h2)))
 have K3 :∀ j0 k0 v (hj:j0<aW D 0) (hk:k0<aW D 0) (hv:v<aW D 2),
     k5 D C (aD (aW D) 0+j0) (aD (aW D) 0+k0) (aD (aW D) 2+v) %
         p^r8 D (aD (aW D) 2+v)=
       k5 D C' (aD (aW D) 0+j0) (aD (aW D) 0+k0) (aD (aW D) 2+v) %
         p^r8 D (aD (aW D) 2+v):=
   fun j0 k0 v hj hk hv=>congrArg SN (congrFun (congrFun h3
     ((⟨j0,hj⟩:Fin (aF D (aP h2))),(⟨k0,hk⟩:Fin (aF D (aP h2)))))
     (⟨v,hv⟩:Fin (aF D (cE h2))))
 have key:∀ i j k,k5 D C i j k=k5 D C' i j k:=by
  intro i j k
  by_cases h0:k5 D C i j k=0∧k5 D C' i j k=0
  · rw[h0.1,h0.2]
  have hz:(i<j∧j<aD (aW D) 1∧aD (aW D) 1≤k∧k<aD (aW D) 3)∨
      (aD (aW D) 1≤ i∧i<aD (aW D) 2∧j<aD (aW D) 1∧
        aD (aW D) 2≤k∧k<aD (aW D) 3):=by
   rcases not_and_or.mp h0 with h | h
   · exact hC.zero i j k h
   · exact hC'.zero i j k h
  rcases hz with ⟨a1,a2,a3,a4⟩ | ⟨b1,b2,b3,b4,b5⟩
  · by_cases hk:k<aD (aW D) 2
    · have:=K1 i j (k - aD (aW D) 1) (by omega) (by omega) (by omega)
      rwa[e0,XP,XP,VN a3]at this
    · have:=K3 i j (k - aD (aW D) 2) (by omega) (by omega) (by omega)
      rw [e0,XP,XP,
        VN (show aD (aW D) 2≤k by omega)]at this
      rwa[WD (hC.bd i j k),WD (hC'.bd i j k)]at this
  · have:=K2 (i - aD (aW D) 1) j (k - aD (aW D) 2) (by omega) (by omega) (by omega)
    rwa[e0,XP,VN b1,VN b4]at this
 funext i j k
 apply YQ
 rw[← NW D C i j k, ← NW D C' i j k]
 exact key _ _ _
lemma zO {p m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0})
    (D:bC m) (h2:2<D.1.val) (h3:D.1.val=3)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):
    (jt hp T D B).ncard≤
      (∑ β ∈(ZT (min (∑ v,cP D ⟨a7 h2,v⟩)
          (∑ v,cP D ⟨cE h2,v⟩)+1)).filter
          (fun β=> (∑ v,cP D ⟨cE h2,v⟩)≤D.2.1.val*β),
        p ^(D.2.1.val*(β *(aF D (a7 h2)+(∑ v,cP D ⟨cE h2,v⟩)+1 - β)))*
          p ^ (((aF D (aP h2)).choose 2 - aF D (a7 h2))*
              (∑ v,cP D ⟨a7 h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β))*
        p ^(((aF D (aP h2)).choose 2 - aF D (a7 h2))*
          ∑ v,cP D ⟨cE h2,v⟩):=by
  rcases (jt hp T D B).eq_empty_or_nonempty with hE | ⟨C0,LX⟩
  · rw[hE,Y8]
    exact Z5 _
  obtain ⟨G0, -,u0,d0,X0,r0,nF,ab4,lH,aa2,e0⟩:=LX
  obtain ⟨c1,c2,c3, -, -, -,c7,c8⟩:=nF.k8 hp ab4 lH aa2 e0
  have hn0:d0.n=aD r0 D.1.val:=by rw[← c1]; exact nF.iE.symm
  have G9:r0 0=aW D 0:= c3 0 (by rw[c1]; omega)
  have acw:r0 1=aW D 1:= c3 1 (by rw[c1]; omega)
  have acs:=(nF.LI hn0 (by omega) nF.wQ).1
  have wA:∀ C∈jt hp T D B,Ej p hp.pos D h2 B (cQ d0 r0) C:=by
   rintro C ⟨G, -,u,d,X,r,hS,bY,bR,hsum,e⟩
   obtain ⟨g1,g2,g3, -, -, -,g7, -⟩:=hS.k8 hp bY bR hsum e
   refine hS.aaf hp bY bR hsum e h2 h3 _
     (Bl hS nF bR (g2.trans c2.symm) ?_ ?_)
   · rw[g3 1 (by rw[g1]; omega),acw]
   · intro k hk
     rw[g7 k hk,c7 k (by rw[c2, ← g2]; exact hk)]
  have ko:∀ j:Fin (aF D (a7 h2)),j.val< r0 1:= fun j=>by
    have:j.val<aW D 1:=j.isLt
    omega
  have Gd:∀ q∈gT D h2 (dY D) (cQ d0 r0),q.1<q.2∧(q.1:ℕ)<D.2.1.val:=by
   intro q hq
   obtain ⟨j,uh,Bk⟩:=(ZJ.mp hq).2
   rw[← c8 _ (ko j)]at uh
   refine ⟨?_,?_⟩
   · show q.1.val<q.2.val
     rw[uh,Bk]
     exact nF.r5 lH (ko j)
   · rw[uh, ← c2]
     have:=nF.EO lH j.val (ko j)
     omega
  have t7:∀ j:Fin (aF D (a7 h2)),dY D j.val<aF D (aP h2):=by
   intro j
   show dY D j.val<aW D 0
   rw[← c8 _ (ko j), ← G9]
   have:=nF.EO lH j.val (ko j)
   omega
  have v6:∀ j:Fin (aF D (a7 h2)),cQ d0 r0 j.val<aF D (aP h2):=by
   intro j
   show cQ d0 r0 j.val<aW D 0
   rw[← G9]
   have:=nF.jO lH j.val (ko j)
   omega
  obtain ⟨F,hF⟩:∃ F:Fin (aF D (a7 h2))→
      Fin (aF D (aP h2))×Fin (aF D (aP h2)),
      ∀ j,(F j).1.val=dY D j.val∧(F j).2.val= cQ d0 r0 j.val:=
    ⟨fun j=> (⟨_,t7 j⟩,⟨_,v6 j⟩),fun j=> ⟨rfl,rfl⟩⟩
  have aaG:Zw F:=by
   intro j j' Gb
   have e1:dY D j.val=dY D j'.val:=by rw[← (hF j).1, ← (hF j').1,Gb]
   have e2:cQ d0 r0 j.val= cQ d0 r0 j'.val:=by rw[← (hF j).2, ← (hF j').2,Gb]
   rw[← c8 _ (ko j), ← c8 _ (ko j')]at e1
   exact YQ (nF.zY lH (ko j) (ko j') e1 e2)
  have r9:gT D h2 (dY D) (cQ d0 r0)=Zb.image F:=by
   ext q
   simp only[gT,ZJ,Ze,true_and,X8]
   constructor
   · rintro ⟨j,h1,jN⟩
     exact ⟨j,Vw (YQ ((hF j).1.trans h1.symm)) (YQ ((hF j).2.trans jN.symm))⟩
   · rintro ⟨j,rfl⟩
     exact ⟨j,(hF j).1,(hF j).2⟩
  have AS:(gT D h2 (dY D) (cQ d0 r0)).card=aF D (a7 h2):=by
   rw[r9,XM _ aaG,Y9,Z4]
  have acL:=wX (p:=p) (c:=D.1.val) (r :=aF D) (a:= cP D) hp h2
    (iO D B (aP h2)) (iO D B (a7 h2)) (iO D B (cE h2)) (s:=D.2.1.val)
    (by show D.2.1.val≤aW D 0; rw[← c2, ← G9]; exact acs)
    (gT D h2 (dY D) (cQ d0 r0)) Gd (Dw D h2 (dY D) (cQ d0 r0))
    (yW p D h2 (iO D B (aP h2)) (iO D B (a7 h2)) (iO D B (cE h2))
      (gT D h2 (dY D) (cQ d0 r0)) (Dw D h2 (dY D) (cQ d0 r0))) (fun x hx =>hx.1)
  rw[AS]at acL
  have JO:=sP (Γ:=EW p D h2)
    (nO (p:=p) (fun v:Fin (aF D (cE h2))=>cP D ⟨cE h2,v⟩))
    (gT D h2 (dY D) (cQ d0 r0)) (fun q hq=> (Gd q hq).1)
    (fun _ _=> ⟨0,Y7 hp.pos _⟩)
  rw[AS]at JO
  have hΛfin:(yW p D h2 (iO D B (aP h2)) (iO D B (a7 h2)) (iO D B (cE h2))
      (gT D h2 (dY D) (cQ d0 r0)) (Dw D h2 (dY D) (cQ d0 r0))).Finite:=by
   refine (Oq (fun y:(Fin (aF D (aP h2))→Fin (aF D (aP h2))→
       (v:Fin (aF D (a7 h2)))→Fin (p^cP D ⟨a7 h2,v⟩))×
       (Fin (aF D (a7 h2))→Fin (aF D (aP h2))→
         (v:Fin (aF D (cE h2)))→Fin (p^cP D ⟨cE h2,v⟩))=>
       ((fun j k v=> (y.1 j k v).val,fun j k v=> (y.2 j k v).val):kM D h2))).subset ?_
   rintro x ⟨-,Mz,hx2⟩
   exact ⟨(fun j k v=> ⟨x.1 j k v,Mz j k v⟩,fun j k v=> ⟨x.2 j k v,hx2 j k v⟩),rfl⟩
  have eW:WT (fun C=> (jV D h2 C,qZ hp.pos D h2 C))
      (jt hp T D B):=by
    intro C hC C' hC' he
    exact KQ hp.pos h2 (wA C hC) (wA C' hC') (congrArg Ve he)
      (congrArg Pq he)
  have oR:∀ C∈jt hp T D B,(fun C=> (jV D h2 C,qZ hp.pos D h2 C)) C∈
      (nQ D h2 (cQ d0 r0) '' yW p D h2 (iO D B (aP h2)) (iO D B (a7 h2))
        (iO D B (cE h2)) (gT D h2 (dY D) (cQ d0 r0))
        (Dw D h2 (dY D) (cQ d0 r0)))×ˢ
        l4 p hp.pos D h2 (gT D h2 (dY D) (cQ d0 r0)):=by
    intro C hC
    obtain ⟨x,hx,DM⟩:=(wA C hC).adZ
    show (jV D h2 C,qZ hp.pos D h2 C)∈_
    exact O1 ⟨x,hx,DM.symm⟩ (wA C hC).LL
  calc (jt hp T D B).ncard
      ≤ ((nQ D h2 (cQ d0 r0) '' yW p D h2 (iO D B (aP h2)) (iO D B (a7 h2))
          (iO D B (cE h2)) (gT D h2 (dY D) (cQ d0 r0))
          (Dw D h2 (dY D) (cQ d0 r0)))×ˢ
          l4 p hp.pos D h2 (gT D h2 (dY D) (cQ d0 r0))).ncard:=
        YL _ oR eW
          ((hΛfin.image (nQ D h2 (cQ d0 r0))).prod (Zr _))
    _= (nQ D h2 (cQ d0 r0) '' yW p D h2 (iO D B (aP h2)) (iO D B (a7 h2))
          (iO D B (cE h2)) (gT D h2 (dY D) (cQ d0 r0))
          (Dw D h2 (dY D) (cQ d0 r0))).ncard*
          (l4 p hp.pos D h2 (gT D h2 (dY D) (cQ d0 r0))).ncard:=Set.ncard_prod
    _ ≤ (yW p D h2 (iO D B (aP h2)) (iO D B (a7 h2))
          (iO D B (cE h2)) (gT D h2 (dY D) (cQ d0 r0))
          (Dw D h2 (dY D) (cQ d0 r0))).ncard*
          (l4 p hp.pos D h2 (gT D h2 (dY D) (cQ d0 r0))).ncard:=
        Za _ (OT hΛfin)
    _≤_:=Zt acL JO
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
  {g:aR c r→G} {S:aY p a g} {h2:2<c}
  {b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ}
  {b1:Fin (r (a7 h2))→Fin (r (a7 h2))→ℕ} {b2:Fin (r (cE h2))→Fin (r (cE h2))→ℕ}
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
def q7 {m:ℕ} (r1 r2 s m2 m3:ℕ) (D:bC m):Prop:=
  ∃ h2:2<D.1.val,D.1.val=3∧D.2.1.val=s∧aF D (aP h2)=r1∧
    aF D (a7 h2)=r2∧(∑ v,cP D ⟨a7 h2,v⟩)=m2 - m3∧
    (∑ v,cP D ⟨cE h2,v⟩)=m3
def gW (s m2 m3:ℕ):Finset ℕ:=
  (ZT (min (m2 - m3) m3+1)).filter (fun β=>m3≤ s*β)
def gO (r1 r2 s m2 m3 b2:ℕ):ℕ:=
  2 ^ (s*(b2*(r2+m3+1 - b2)))*
    2 ^((r1.choose 2 - r2)*(m2 - m3) - (r1 - s).choose 2*b2)*
      2^((r1.choose 2 - r2)*m3)
def acT:Prop:=
  ∀ m r1 r2 s lam m2 m3 r3:ℕ,∀ G∈eO m r1 r2 s lam m2 m3 r3,
    ∃ D:bU 2 m,dW ZM m G D ∧q7 r1 r2 s m2 m3 D.1∧
      oc (cP D.1)≤lG r1 r2 r3 lam m2 m3
def ac9:Prop:=
  ∃ C0:ℝ,∀ m:ℕ,1≤ m→
    (Zy (bC m):ℝ)≤(2:ℝ)^(C0*m*((Yf 2 m:ℝ)+1))
end CNT3MainDefs
section CNT3MainArith
lemma Gi {s m2 m3 β:ℕ}:
    β∈gW s m2 m3↔β≤ min (m2 - m3) m3∧m3≤ s*β:=by
 unfold gW
 rw[ZJ,Zz,Nat.lt_add_one_iff]
lemma x7 (s m2 m3:ℕ):(gW s m2 m3).card≤ min (m2 - m3) m3+1:=
  (Rz _ _).trans (Xp _).le
lemma rE (n:ℕ):(n+1).choose 2=n+n.choose 2:=by
 have h:=TA n 1
 rw[TQ]at h
 exact h
lemma zB (a b:ℕ):a.choose 2+b.choose 2≤(a+b).choose 2:=by
 induction b with
 | zero=>rw[SU,Nat.choose_eq_zero_of_lt (by norm_num:0<2),SU]
 | succ b ih=>
   rw[← Nat.add_assoc,rE (a+b),rE b]
   omega
lemma pj (e:ℕ):((2^e:ℕ):ℝ)=(2:ℝ)^(e:ℝ):=by
 rw[Xv]
 norm_cast
lemma Lh {r1 r2 s m2 m3 β:ℕ} (kZ:s≤ r1) (qP:r2≤ s.choose 2)
    (QN:m3≤ m2) (v6:β≤ m2 - m3) (hb3:β≤ m3):
    (gO r1 r2 s m2 m3 β:ℝ)=(2:ℝ)^(lB r1 r2 s m2 m3 β):=by
 have hK:(r1 - s).choose 2+s.choose 2≤ r1.choose 2:=by
  have:=zB (r1 - s) s
  rwa[V6 kZ]at this
 have hC:r2≤ r1.choose 2:=by omega
 have hKb:(r1 - s).choose 2*β≤(r1.choose 2 - r2)*(m2 - m3):=
   Zt (by omega) v6
 have t7:β≤ r2+m3+1:=by omega
 have e :gO r1 r2 s m2 m3 β=2^(s*(β *(r2+m3+1 - β))+
     ((r1.choose 2 - r2)*(m2 - m3) - (r1 - s).choose 2*β)+
       (r1.choose 2 - r2)*m3):=by
  unfold gO
  rw[XI,XI]
 rw[e,pj]
 congr 1
 unfold lB
 push_cast[Vv hKb,Vv hC,Vv QN,Vv t7]
 ring
lemma IQ {I:Finset ℕ} {n:ℕ} (hI:I.card≤n+1) (g e:ℕ→ℝ) (b:ℕ)
    (hg:∀ β∈I,g β≤(2:ℝ)^(e β)) (hb:∀ β∈I,e β≤e b):
    ∑ β∈I,g β≤((n:ℝ)+1)*(2:ℝ)^(e b):=by
 calc ∑ β∈I,g β≤∑ _β∈I,(2:ℝ)^(e b):=YS fun β h=>
       (hg β h).trans (VK (by norm_num) (hb β h))
   _=(I.card:ℝ)*(2:ℝ)^(e b):=by rw[XB,nsmul_eq_mul]
   _ ≤ ((n:ℝ)+1)*(2:ℝ)^(e b):=by
       gcongr
       exact_mod_cast hI
lemma abj {N m n PW:ℕ} {C0 E:ℝ}
    (hD:∀ m:ℕ,1≤ m→
      (Zy (bC m):ℝ)≤(2:ℝ)^(C0*m*((Yf 2 m:ℝ)+1)))
    (hm:1≤ m) (hn:n≤ m) (hN:1≤N)
    (h:(N:ℝ)≤(Zy (bC m):ℝ)*2^PW*(((n:ℝ)+1)*(2:ℝ)^E)):
    R7 2 (N:ℝ)≤(C0+1)*(m:ℝ)*((Yf 2 m:ℝ)+1)+(PW:ℝ)+E:=by
 have h1:=hD m hm
 have h2n:n+1≤2^(Yf 2 m+1):=by
  have h':m<2^(Yf 2 m+1):=UL (by norm_num) m
  omega
 have hL:(n:ℝ)+1≤(2:ℝ)^((Yf 2 m:ℝ)+1):=by
  have h':((n+1:ℕ):ℝ)≤((2^(Yf 2 m+1):ℕ):ℝ):=by exact_mod_cast h2n
  rw[pj]at h'
  push_cast at h'
  exact h'
 have afz:(2:ℝ)^PW=(2:ℝ)^(PW:ℝ):=(Xv 2 PW).symm
 have ad9:(0:ℝ)<N:=by exact_mod_cast hN
 have hm':(1:ℝ)≤ m:=by exact_mod_cast hm
 have Aa:(0:ℝ)≤(Yf 2 m:ℝ):=VB _
 rw[Real.logb_le_iff_le_rpow (by norm_num) ad9]
 calc (N :ℝ)≤(Zy (bC m):ℝ)*2^PW*(((n:ℝ)+1)*(2:ℝ)^E):=h
   _ ≤ (2 :ℝ)^(C0*m*((Yf 2 m:ℝ)+1))*(2:ℝ)^(PW:ℝ)*
         ((2:ℝ)^((Yf 2 m:ℝ)+1)*(2:ℝ)^E):=by
       rw[afz]
       gcongr
   _ = (2 :ℝ)^(C0*m*((Yf 2 m:ℝ)+1)+(PW:ℝ)+
         (((Yf 2 m:ℝ)+1)+E)):=by
       rw [← UH (by norm_num), ← UH (by norm_num),
         ← UH (by norm_num)]
   _ ≤ (2:ℝ)^((C0+1)*(m:ℝ)*((Yf 2 m:ℝ)+1)+(PW:ℝ)+E):=by
       apply VK (by norm_num)
       nlinarith[mul_nonneg (sub_nonneg.mpr hm') Aa]
lemma ac3:ac9:=by
 refine ⟨7,fun m hm=>?_⟩
 have h1:=Dq m hm
 have f9:m<2^(Yf 2 m+1):=UL (by norm_num) m
 have h2:(m+1)^(5*m+2)≤2^((Yf 2 m+1)*(5*m+2)):=by
  rw[WP]
  exact XX (by omega) _
 have h3:(Yf 2 m+1)*(5*m+2)≤7*m*(Yf 2 m+1):=by
  rw[Nat.mul_comm (Yf 2 m+1)]
  exact Za _ (by omega)
 have h4:Zy (bC m)≤2^(7*m*(Yf 2 m+1)):=
   h1.trans (h2.trans (Zk (by norm_num) h3))
 calc (Zy (bC m):ℝ)≤((2^(7*m*(Yf 2 m+1)):ℕ):ℝ):=by
       exact_mod_cast h4
   _ = (2:ℝ)^((7:ℝ)*m*((Yf 2 m:ℝ)+1)):=by
       rw[pj]
       congr 1
       norm_num
end CNT3MainArith
section CNT3MainCount
variable {m r1 r2 s lam m2 m3 r3:ℕ}
lemma LR (D:bC m) (hL:q7 r1 r2 s m2 m3 D)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)):
    (jt ZM (eO m r1 r2 s lam m2 m3 r3) D B).ncard≤
      ∑ β∈gW s m2 m3,gO r1 r2 s m2 m3 β:=by
 obtain ⟨h2,h3,hs,gC,qP,bR,NG⟩:=hL
 have h:=zO ZM (eO m r1 r2 s lam m2 m3 r3) D h2 h3 B
 rw[bR,NG,gC,qP]at h
 refine h.trans (VG ?_)
 rw[hs,S6]
 rfl
lemma JL (hPW:acT) (d6:(eO m r1 r2 s lam m2 m3 r3).Nonempty):
    1 ≤ m∧s≤ r1∧r2≤ s.choose 2∧m3≤ m2∧r2≤ m2 - m3∧
      (gW s m2 m3).Nonempty∧1≤(fG m r1 r2 s lam m2 m3 r3).ncard:=by
 obtain ⟨G,hG⟩:=d6
 have hm:=t9 hG
 obtain ⟨c1,c2, -,c4, -, -⟩:=xZ hG
 have:Fact (Xi 2):=⟨ZM⟩
 obtain ⟨-, -, -, -, -, -, -,s7,F6, -⟩:=(ju G).mp hG
 have QN:m3≤ m2:=by
  have cT:ZB (lcs G 2)≤ZB (lcs G 1):=
    YK (a9 (by norm_num))
  rw[s7,F6]at cT
  exact g8 (p:=2) (UE 2) cT
 obtain ⟨Df,sw,hL, -⟩:=hPW m r1 r2 s lam m2 m3 r3 G hG
 have ad3:r2≤ m2 - m3:=by
  obtain ⟨h2, -, -, -,qP,bR, -⟩:=hL
  have hsum:∑ _v:Fin (aF Df.1 (a7 h2)),1≤∑ v,cP Df.1 ⟨a7 h2,v⟩:=
    YS fun v _=>Ep Df.1 _
  have cZ:∑ _v:Fin (aF Df.1 (a7 h2)),(1:ℕ)=aF Df.1 (a7 h2):=by
   rw[XB,Y9,Z4,smul_eq_mul,Uj]
  omega
 have hC:Df.2.2∈jt ZM (eO m r1 r2 s lam m2 m3 r3) Df.1 Df.2.1:=
   ⟨G,hG,sw⟩
 have hA:=LR (lam:=lam) (r3:=r3) Df.1 hL Df.2.1
 have mO:0<
     (jt ZM (eO m r1 r2 s lam m2 m3 r3) Df.1 Df.2.1).ncard:=
   (Set.ncard_pos (Zr _)).mpr ⟨Df.2.2,hC⟩
 have Qv:(gW s m2 m3).Nonempty:=by
  rcases Finset.eq_empty_or_nonempty (gW s m2 m3) with h | h
  · rw[h,OM]at hA
    omega
  · exact h
 have Kh:1≤(fG m r1 r2 s lam m2 m3 r3).ncard:=
   (Set.ncard_pos oK).mpr ⟨_,G,hG,rfl⟩
 exact ⟨by omega,c2,c4,QN,ad3,Qv,Kh⟩
end CNT3MainCount
section CNT3MainThm
end CNT3MainThm
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
universe u
section C3PWArith
lemma E4 {c:ℕ} {r :Fin c→ℕ} (a:aR c r→ℕ) (hc:c=3)
    (R0 R1 R2 S0 S1 S2:ℕ)
    (hr :∀ i:Fin c,r i=if i.val=0 then R0 else if i.val=1 then R1 else R2)
    (hs:∀ i:Fin c,sL a i=if i.val=0 then S0 else if i.val=1 then S1 else S2):
    oc a=(R0*(S1+S2)+(R0 - 1)*(S0 - R0))+(R1*S2+(R1 - 1)*(S1 - R1))+
      (R2 - 1)*(S2 - R2):=by
  subst hc
  have kG:r 0=R0:=by simp +decide [hr]
  have gC:r 1=R1:=by simp +decide [hr]
  have qP:r 2=R2:=by simp +decide [hr]
  have lH:sL a 0=S0:=by simp +decide [hs]
  have hs1:sL a 1=S1:=by simp +decide [hs]
  have bR:sL a 2=S2:=by simp +decide [hs]
  have hm0:oq a 0=S1+S2:=by
   unfold oq
   rw[Xo,V8]
   simp +decide [hs1,bR]
  have hm1:oq a 1=S2:=by
   unfold oq
   rw[Xo,V8]
   simp +decide [bR]
  have s7:oq a 2=0:=by
   unfold oq
   rw[Xo,V8]
   simp +decide
  unfold oc
  simp only[V8,hm0,hm1,s7,lH,hs1,bR,kG,gC,qP]
  ring
end C3PWArith
section C3Layer
lemma ow {H:Type u} [Group H] (i:ℕ):
    ZB (fo H i)*ZB (lcs H (i+1))=ZB (lcs H i):=by
 have h1:=Zq ((lcs H (i+1)).subgroupOf (lcs H i))
 have h2:=Z9 (XQ
   (a9 (Xd i):lcs H (i+1)≤lcs H i)).toEquiv
 rw[h2]at h1
 rw[mul_comm]
 exact h1
lemma ov {p m:ℕ} (hp:p.Prime) {H:Type u} [Group H] [Finite H]
    {D:bC m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (hc:dW hp m H (⟨D,(B,C)⟩:bU p m)) (i:Fin D.1.val)
    (hlast:i.val+1<D.1.val∨lcs H (i.val+1)=⊥):
    ZB (fo H i.val)=p^sL (cP D) i:=by
 obtain ⟨u,d,X,r,hS,bY,bR,hsum,e⟩:=hc
 obtain ⟨c1, -,c3,c4, -⟩:=hS.k8 hp bY bR hsum e
 have hn:d.n=aD r hS.nL:=hS.iE.symm
 have hi:i.val<hS.nL:=by rw[c1]; exact i.isLt
 have hl:i.val+1<hS.nL∨lcs H (i.val+1)=⊥:=by rw[c1]; exact hlast
 have h:=(hS.toaY hp hn).CS hp.pos ⟨i.val,hi⟩ hl
 refine h.trans ?_
 congr 1
 show ∑ v:Fin (r i.val),d.a (hS.aV hn ⟨⟨i.val,hi⟩,v⟩)=
   ∑ v:Fin (aW D i.val),r8 D (aD (aW D) i.val+v.val)
 have e1:∑ v:Fin (r i.val),d.a (hS.aV hn ⟨⟨i.val,hi⟩,v⟩)=
     ∑ v:Fin (r i.val),l6 d (aD r i.val+v.val):=
   Z6 rfl (fun v _=> (hS.tW hn ⟨⟨i.val,hi⟩,v⟩).symm)
 rw [e1,XL (fun v=>l6 d (aD r i.val+v)) (r i.val),
   XL (fun v=>r8 D (aD (aW D) i.val+v)) (aW D i.val),
   c3 i.val hi,lL (c:=i.val) (fun w hw=>c3 w (by omega)) i.val YI,c4]
end C3Layer
section C3Ranks
variable {G:Type u} [Group G] [Finite G] {p:ℕ} {u:ℕ→G} {d:aO}
  {X:Fin d.n→G} {r :ℕ→ℕ}
lemma aE.acy (hp:p.Prime) (hS:aE p u d X r) (bR:2≤d.s)
    (h3:lcs G 2≠⊥) (h4:lcs G 3=⊥):hS.nL=3:=by
 have h1:=hS.vk bR
 rcases Xc hS.nL 4 with f9 | Gq
 · rcases (show hS.nL=2∨hS.nL=3 by omega) with h | h
   · exfalso
     have hb:=hS.JQ hS.iE.symm (by omega)
     rw[h]at hb
     exact h3 hb
   · exact h
 · exfalso
   have mO:=hS.Nz hp 3 (by omega)
   have cZ:=hS.lw 3
   rw[h4,VA]at cZ
   have hK:1≤ZB (dK p G 3):=XJ
   have hP:p≤p^r 3:=by
    calc p=p^1:=(pow_one p).symm
      _≤p^r 3:=Zk hp.pos mO
   have hm:=Zt hP hK
   rw[Uj,cZ]at hm
   have:=hp.two_le
   omega
lemma aE.ab1 (hp:p.Prime) (hS:aE p u d X r):r 0=ZP G:=by
 have:Fact p.Prime:=⟨hp⟩
 have qV:IsPGroup p G:=Z8 hS.fF.card
 have h1:p^r 0*ZB (bZ p G)=ZB (lcs G 0):=hS.lw 0
 have h2:=Xj (frattini G)
 rw[lK qV,eD qV]at h2
 have h3:ZB (lcs G 0)=ZB G:=by rw[lcs_zero,Yq]
 have h4:0<ZB (bZ p G):=XJ
 have h6:p^r 0*ZB (bZ p G)=p^ZP G*ZB (bZ p G):=by
  rw[← h2, ← h3,h1]
 exact Zj hp.two_le (YF h4 h6)
lemma aE.aci [hp:Fact p.Prime] (hS:aE p u d X r):r 1=r2 p G:=by
 have h1:p^r 1*ZB (pN p G)=ZB (lcs G 1):=hS.lw 1
 have h2:ZB (lcs G 1)=ZB (pN p G)*p^r2 p G:=x9
 have h4:0<ZB (pN p G):=XJ
 have h6:p^r 1*ZB (pN p G)=p^r2 p G*ZB (pN p G):=by
  rw[h1,h2,mul_comm]
 exact Zj hp.out.two_le (YF h4 h6)
omit [Finite G] in
lemma tj (h4:lcs G 3=⊥):commutator (lcs G 2)=⊥:=by
 rw[eq_bot_iff,Wa,YC]
 intro x _ y _
 rw[WV]
 have h:⁅(x:G),(y:G)⁆∈lcs G 3:=a8 x.2 (y:G)
 rw[h4,WV]at h
 have e:((⁅x,y⁆:lcs G 2):G)=⁅(x:G),(y:G)⁆:=by
  simp only[commutatorElement_def,Subgroup.coe_mul,Subgroup.coe_inv]
 exact Zn (e.trans h)
lemma aE.acJ (hp:p.Prime) (hS:aE p u d X r) (h4:lcs G 3=⊥):
    r 2=ZP (lcs G 2):=by
 have:Fact p.Prime:=⟨hp⟩
 have qV:IsPGroup p G:=Z8 hS.fF.card
 have hK:IsPGroup p (lcs G 2):=qV.to_subgroup _
 have wC:=tj h4
 have Qy:(bZ p (lcs G 2)).map (lcs G 2).subtype=dK p G 2:=by
  show (ZA (ZF (fun g:lcs G 2=>g^p))⊔
      commutator (lcs G 2)).map (lcs G 2).subtype=
    lcs G 3⊔ZA (ZF (fun g:lcs G 2=> (g:G)^p))
  rw[wC,sup_bot_eq,h4,bot_sup_eq,Xb, ← Wh]
  refine congrArg ZA (congrArg ZF ?_)
  funext g
  exact map_pow (lcs G 2).subtype g p
 have l7:ZB ((bZ p (lcs G 2)).map (lcs G 2).subtype)=
     ZB (bZ p (lcs G 2)):=
   (Z9 (Subgroup.equivMapOfInjective _ _ (lcs G 2).subtype_injective).toEquiv).symm
 rw[Qy]at l7
 have h1:p^r 2*ZB (dK p G 2)=ZB (lcs G 2):=hS.lw 2
 have h2:=Zq (bZ p (lcs G 2))
 have h3:(bZ p (lcs G 2)).index =p^ZP (lcs G 2):= oT hK
 rw[h3]at h2
 have h5:0<ZB (bZ p (lcs G 2)):=XJ
 have h6:p^r 2*ZB (bZ p (lcs G 2))=
     p^ZP (lcs G 2)*ZB (bZ p (lcs G 2)):=
   calc p^r 2*ZB (bZ p (lcs G 2))=p^r 2*ZB (dK p G 2):=by rw[l7]
     _=ZB (lcs G 2):=h1
     _=ZB (bZ p (lcs G 2))*p^ZP (lcs G 2):=h2.symm
     _=p^ZP (lcs G 2)*ZB (bZ p (lcs G 2)):=mul_comm _ _
 exact Zj hp.two_le (YF h5 h6)
omit [Finite G] in
lemma aE.K8 (hS:aE p u d X r):b8 G≤d.s:=by
 unfold b8
 apply Wi
 refine ⟨fun i:Fin d.s=>u i.val,?_⟩
 have e:ZF (fun i:Fin d.s=>u i.val)=u '' ZI d.s:=by
   ext y
   constructor
   · rintro ⟨i,rfl⟩
     exact ⟨i.val,i.isLt,rfl⟩
   · rintro ⟨i,hi,rfl⟩
     exact ⟨⟨i,hi⟩,rfl⟩
 rw[e]
 exact hS.wQ
end C3Ranks
section CNT3Codes
variable {m r1 r2 s lam m2 m3 r3:ℕ}
noncomputable def jg (m r1 r2 s lam m2 m3 r3:ℕ):Finset (bC m):=by
 classical
 exact Zb.filter (fun D =>D.2.1.val=s∧∃ G∈eO m r1 r2 s lam m2 m3 r3,
   ∃ x:(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m))×
     (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)),
     dW ZM m G (⟨D,x⟩:bU 2 m))
lemma vq {D:bC m}:
    D ∈ jg m r1 r2 s lam m2 m3 r3↔D.2.1.val=s∧∃ G∈eO m r1 r2 s lam m2 m3 r3,
      ∃ x:(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m))×
        (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)),
        dW ZM m G (⟨D,x⟩:bU 2 m):=by
 simp only[jg,ZJ,Ze,true_and]
lemma ac8:∀ G∈eO m r1 r2 s lam m2 m3 r3,∃ D:bU 2 m,
    dW ZM m G D ∧D.1∈jg m r1 r2 s lam m2 m3 r3:=by
 intro G hG
 have:Fact (Xi 2):=⟨ZM⟩
 have QF:b8 G=s:=((ju G).mp hG).2.2.2.2.2.1
 have w8:lcs G 1≠⊥:=by
  intro h
  apply hG.2.1
  rw[eq_bot_iff, ← h]
  exact a9 (by norm_num)
 obtain ⟨u,d,X,r,bR,pO, -, -, -, -,bY, -,hS⟩:=r6 ZM hG.1 w8
 have hsum:∑ t,d.a t=m:=by
  have h1:=hS.fF.card
  rw[hG.1]at h1
  exact (Zj (UE 2) h1).symm
 have Lc:2≤d.s:=by rw[pO]; exact bR
 have hc:dW ZM m G (hS.lD ZM m bY Lc hsum):=
   ⟨u,d,X,r,hS,bY,Lc,hsum,rfl⟩
 have hDs:(hS.lD ZM m bY Lc hsum).1.2.1.val=s:=pO.trans QF
 exact ⟨_,hc,vq.mpr ⟨hDs,G,hG,(hS.lD ZM m bY Lc hsum).2,hc⟩⟩
lemma yA {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s lam m2 m3 r3)
    {D:bC m} {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)}
    (hc:dW ZM m G (⟨D,(B,C)⟩:bU 2 m)):
    D.1.val=3∧aW D 0=r1∧aW D 1=r2∧aW D 2=r3∧s≤D.2.1.val∧m3≤ m2∧
      (∀ h:0<D.1.val,sL (cP D) ⟨0,h⟩=r1+lam)∧
      (∀ h:1<D.1.val,sL (cP D) ⟨1,h⟩=m2 - m3)∧
      (∀ h:2<D.1.val,sL (cP D) ⟨2,h⟩=m3):=by
 have:Fact (Xi 2):=⟨ZM⟩
 obtain ⟨cZ,h3,h4,gC,qP,hs, -,s7,F6,hr3⟩:=(ju G).mp hG
 have hm:=t9 hG
 have hc':=hc
 obtain ⟨u,d,X,r,hS,bY,bR,hsum,e⟩:=hc
 obtain ⟨c1,c2,c3, -⟩:=hS.k8 ZM bY bR hsum e
 have hnL:=hS.acy ZM bR h3 h4
 have hD3:D.1.val=3:= c1.symm.trans hnL
 have L1:∀ h:1<D.1.val,sL (cP D) ⟨1,h⟩+m3=m2:=by
  intro h
  have a1:ZB (fo G 1)=2^sL (cP D) ⟨1,h⟩:=
    ov ZM hc' ⟨1,h⟩ (XD (show 1+1<D.1.val by omega))
  have a2:ZB (fo G 1)*ZB (lcs G 2)=ZB (lcs G 1):=
    ow 1
  rw[a1,s7,F6, ← XI]at a2
  exact Zj (UE 2) a2
 have h1D:1<D.1.val:=by omega
 have aeu:m3≤ m2:=by
  have:=L1 h1D
  omega
 refine ⟨hD3,?_,?_,?_,?_,aeu,?_,?_,?_⟩
 · rw[← c3 0 (by omega),hS.ab1 ZM,gC]
 · rw[← c3 1 (by omega),hS.aci,qP]
 · rw[← c3 2 (by omega),hS.acJ ZM h4,hr3]
 · rw[← c2, ← hs]
   exact hS.K8
 · intro h
   have a1:ZB (fo G 0)=2^sL (cP D) ⟨0,h⟩:=
     ov ZM hc' ⟨0,h⟩ (XD (show 0+1<D.1.val by omega))
   have a2:ZB (fo G 0)*ZB (lcs G 1)=ZB (lcs G 0):=
     ow 0
   rw[a1,s7,lcs_zero,Yq,cZ, ← XI]at a2
   have:=Zj (UE 2) a2
   omega
 · intro h
   have:=L1 h
   omega
 · intro h
   have a1:ZB (fo G 2)=2^sL (cP D) ⟨2,h⟩:=
     ov ZM hc' ⟨2,h⟩ (XU h4)
   have a2:ZB (fo G 2)*ZB (lcs G 3)=ZB (lcs G 2):=
     ow 2
   rw[a1,h4,VA,Uj,F6]at a2
   exact Zj (UE 2) a2
lemma m7 {D:bC m} (hD:D∈jg m r1 r2 s lam m2 m3 r3):
    D.1.val=3∧aW D 0=r1∧aW D 1=r2∧aW D 2=r3∧D.2.1.val=s∧m3≤ m2∧
      (∀ h:0<D.1.val,sL (cP D) ⟨0,h⟩=r1+lam)∧
      (∀ h:1<D.1.val,sL (cP D) ⟨1,h⟩=m2 - m3)∧
      (∀ h:2<D.1.val,sL (cP D) ⟨2,h⟩=m3):=by
 obtain ⟨hDs,G,hG,⟨B,C⟩,hc⟩:=vq.mp hD
 obtain ⟨a1,a2,a3,a4, -,a6⟩:=yA hG hc
 exact ⟨a1,a2,a3,a4,hDs,a6⟩
lemma Da {D:bC m} (hD:D∈jg m r1 r2 s lam m2 m3 r3)
    (h2:2<D.1.val):
    aF D (aP h2)=r1∧aF D (a7 h2)=r2∧aF D (cE h2)=r3∧
      D.2.1.val=s∧m3≤ m2∧
      ∑ v,cP D ⟨aP h2,v⟩=r1+lam∧∑ v,cP D ⟨a7 h2,v⟩=m2 - m3∧
      ∑ v,cP D ⟨cE h2,v⟩=m3:=by
 obtain ⟨-,hR0,hR1,hR2,hs,hm,nF,NR,NV⟩:=m7 hD
 exact ⟨hR0,hR1,hR2,hs,hm,nF (by omega),NR (by omega),NV h2⟩
lemma Ja {D:bC m} (hD:D∈jg m r1 r2 s lam m2 m3 r3):
    oc (cP D)=lG r1 r2 r3 lam m2 m3:=by
 obtain ⟨h3,hR0,hR1,hR2, -,hm,nF,NR,NV⟩:=m7 hD
 rw[E4 (cP D) h3 r1 r2 r3 (r1+lam) (m2 - m3) m3 ?_ ?_]
 · unfold lG
   rw[V6 hm,Yj]
 · rintro ⟨i,hi⟩
   have:i<3:=by omega
   interval_cases i
   · show aW D 0=_
     simp[hR0]
   · show aW D 1=_
     simp[hR1]
   · show aW D 2=_
     simp[hR2]
 · rintro ⟨i,hi⟩
   have:i<3:=by omega
   interval_cases i
   · rw[nF hi]
     simp
   · rw[NR hi]
     simp
   · rw[NV hi]
     simp
lemma aa3 {D:bC m} (hD:D∈jg m r1 r2 s lam m2 m3 r3):
    oc (cP D)≤lG r1 r2 r3 lam m2 m3:=
  (Ja hD).le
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
def EH {r n:ℕ} {M:Type*} [Neg M] [Zero M] (y:Fin r→Fin r→Fin n→M):
    Fin n→Matrix (Fin r) (Fin r) M:=
  fun v j k=>if j<k then y j k v else if k<j then -y k j v else 0
def g4 (p:ℕ) {r n:ℕ} (x:Fin r→Fin r→Fin n→ℕ):
    Fin n→Matrix (Fin r) (Fin r) (ZMod p):=
  EH (fun j k v=> (x j k v:ZMod p))
lemma Nk {r n:ℕ} {M:Type*} [Neg M] [Zero M] {y y':Fin r→Fin r→Fin n→M}
    (h:∀ j k,j<k→∀ v,y j k v=y' j k v):EH y=EH y':=by
 funext v
 ext j k
 show (if j<k then y j k v else if k<j then -y k j v else 0)=
   (if j<k then y' j k v else if k<j then -y' k j v else 0)
 split_ifs with h1 h2
 · exact h j k h1 v
 · rw[h k j h2 v]
 · rfl
lemma Fn {F:Type*} [Field F] {r n:ℕ} (y:Fin r→Fin r→Fin n→F)
    (M:Fin n→Matrix (Fin r) (Fin r) F) (hA:∀ v,Alt2.kO (M v))
    (h:∀ j k,j<k→∀ v,M v j k=y j k v):EH y=M:=by
 funext v
 ext j k
 show (if j<k then y j k v else if k<j then -y k j v else 0)=M v j k
 split_ifs with h1 h2
 · exact (h j k h1 v).symm
 · rw[(hA v).2 k j,h k j h2 v]
 · have v5:j=k:=le_antisymm (not_lt.1 h2) (not_lt.1 h1)
   subst v5
   exact ((hA v).1 _).symm
lemma MU (p:ℕ) {m:ℕ} (D:bC m) (h2:2<D.1.val) (co:ℕ→ℕ)
    (x:kM D h2):g4 p (nQ D h2 co x).1=g4 p x.1:=
  Nk fun j k v5 v=>by
    show (((if j<k then x.1 j k v else 0:ℕ)):ZMod p)=_
    rw[if_pos v5]
end CbtTup
section CbtLead
variable {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
end CbtLead
section CbtBasis
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
  {g:aR c r→G}
lemma aY.abk [hp:Fact p.Prime] [Finite G] (S:aY p a g)
    (h0:0<c) (kG:p^r ⟨0,h0⟩*ZB (bZ p G)=ZB G):
    ∃ bV:Basis (Fin (r ⟨0,h0⟩)) (ZMod p) (Additive (VQ p G)),
      ∀ j,bV j=ZC (b9 p G (g ⟨⟨0,h0⟩,j⟩)):=by
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yv (ZMod p) (Additive (VQ p G)):=inferInstance
 let w:Fin (r ⟨0,h0⟩)→ Additive (VQ p G):= fun j=>
   ZC (b9 p G (g ⟨⟨0,h0⟩,j⟩))
 have key : ∀ x:G,ZC (b9 p G x)∈ZS (ZMod p) (ZF w):=by
  intro x
  have hx:x∈lcs G ((⟨0,h0⟩:Fin c):ℕ):=ZQ x
  have hb:=S.pI ⟨0,h0⟩ ((b9 p G).comp (lcs G ((⟨0,h0⟩:Fin c):ℕ)).subtype)
    (fun y hy=>by
      show b9 p G (y:G)=1
      refine (Zm).1 ?_
      rw[Bc]
      exact dD p 0 hy)
    (fun v=> (S.nf.coord x ⟨⟨0,h0⟩,v⟩).val)
    (m5 g S.mem (fun h=> (S.nf.coord x h).val) ⟨0,h0⟩) hx
    (S.oG ⟨0,h0⟩ hx)
  have e : ZC (b9 p G x)=∑ v,(S.nf.coord x ⟨⟨0,h0⟩,v⟩).val•w v:=by
   calc Additive.ofMul (b9 p G x)=ZC
         ((b9 p G).comp (lcs G ((⟨0,h0⟩:Fin c):ℕ)).subtype ⟨x,hx⟩):=rfl
     _ = ZC (∏ v:Fin (r ⟨0,h0⟩),
         (b9 p G).comp (lcs G ((⟨0,h0⟩:Fin c):ℕ)).subtype
           ⟨g ⟨⟨0,h0⟩,v⟩,S.mem ⟨⟨0,h0⟩,v⟩⟩^(S.nf.coord x ⟨⟨0,h0⟩,v⟩).val):=
         congrArg ZC hb
     _ = _:=by
         rw[ofMul_prod]
         exact Z6 rfl fun v _=>ofMul_pow _ _
  rw[e]
  exact sum_mem fun v _=>nsmul_mem (Z3 (SG (f:=w) v):
    w v∈ZS (ZMod p) (ZF w)) _
 have o3:⊤≤ZS (ZMod p) (ZF w):=by
  intro y _
  obtain ⟨x,hx⟩:= cV (p:=p) (G:=G) (ZK y)
  have e:y=ZC (b9 p G x):=by
   rw[hx]
   rfl
  rw[e]
  exact key x
 have cZ:Zy (Fin (r ⟨0,h0⟩))=WU (ZMod p) (Additive (VQ p G)):=by
  rw[Z4]
  have h1:=jh (p:=p) (bZ p G)
  rw[zv (p:=p) (G:=G)]at h1
  have h3:=Zq (bZ p G)
  rw[h1, ← kG,mul_comm (p^r ⟨0,h0⟩)]at h3
  have mO:0<ZB (bZ p G):=XJ
  exact (Zj hp.out.two_le (Xr mO h3)).symm
 refine ⟨basisOfTopLeSpanOfCardEqFinrank w o3 cZ,fun j=>?_⟩
 rw[Rj]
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
  {g:aR c r→G} {S:aY p a g} {h2:2<c}
  {b0:Fin (r (aP h2))→Fin (r (aP h2))→ℕ}
  {b1:Fin (r (a7 h2))→Fin (r (a7 h2))→ℕ}
  {b2:Fin (r (cE h2))→Fin (r (cE h2))→ℕ}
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
lemma acX:acT:=by
 intro m r1 r2 s lam m2 m3 r3 G hG
 obtain ⟨D,hc,hD⟩:=ac8 G hG
 have h3:D.1.1.val=3:=(m7 hD).1
 have h2:2<D.1.1.val:=by omega
 obtain ⟨gC,qP, -,hs, -, -,bR,NG⟩:=Da hD h2
 exact ⟨D,hc,⟨h2,h3,hs,gC,qP,bR,NG⟩,aa3 hD⟩
variable {m r1 r2 s lam m2 m3 r3:ℕ}
end CNT3Final
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
section Mult3FinalDefs
abbrev mD:Type 1:=(m k:ℕ)→FiniteGrp.{0}→ bU 2 m→Prop
abbrev E3 {m:ℕ} (D:bC m):Type:=
  Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)
def nI (F:mD) (m r1 r2 s m2 m3 r3 k:ℕ) (D:bC m)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m)):Set (E3 D):=
  {C | ∃ G∈fq m r1 r2 s 0 m2 m3 r3 (r1 - s) k,F m k G (⟨D,(B,C)⟩:bU 2 m)}
def K7 (F:mD):Prop:=
  ∃ C :ℕ,∀ m r1 r2 s m2 m3 r3 k:ℕ,∀ G∈fq m r1 r2 s 0 m2 m3 r3 (r1 - s) k,
    (∀ x:bU 2 m,F m k G x→dW ZM m G x∧x.1.2.1.val=s)∧
      2^((r1 - s)^2)≤{x:bU 2 m | F m k G x}.ncard*2^((r1 - s)*k+C*m)
def KZ (F : mD):Prop:=
  ∃ C : ℕ, ∀ m r1 r2 s m2 m3 r3 k:ℕ,∀ D:bC m,q7 r1 r2 s m2 m3 D→
    ∀ B : Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m),
      ∃ S : ℕ→ Set (E3 D),
        nI F m r1 r2 s m2 m3 r3 k D B⊆ ⋃ β∈gW s m2 m3,S β∧
          ∀ β∈gW s m2 m3,(S β).ncard*2^(s*k*r2)≤
            gO r1 r2 s m2 m3 β *2^(k*(r1 - k)+C*m)
def Q9 : Prop:=
  ∃ C : ℝ, ∀ m r1 r2 s m2 m3 r3:ℕ,(eO m r1 r2 s 0 m2 m3 r3).Nonempty→
    ∃ b2 k : ℕ,m3≤ s*b2∧b2≤ m2 - m3∧b2≤ m3∧k≤ r1 - s∧
      Real.logb 2 ((fG m r1 r2 s 0 m2 m3 r3).ncard:ℝ)≤
        C * (m:ℝ)*((Yf 2 m:ℝ)+1)+(lG r1 r2 r3 0 m2 m3:ℝ)+
          lB r1 r2 s m2 m3 b2 - ((r1 - s:ℕ):ℝ)^2+
            (k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2)
end Mult3FinalDefs
namespace Mult3
section M3FDecomp
variable {m r1 r2 s m2 m3 r3:ℕ}
lemma acA {lam z k:ℕ} {G:FiniteGrp.{0}}
    (hG:G∈fq m r1 r2 s lam m2 m3 r3 z k):k≤ r1 - s:=by
 have:=IG hG
 omega
lemma abd {G:FiniteGrp.{0}} (hG:G∈eO m r1 r2 s 0 m2 m3 r3):
    ∃ k:ℕ,k≤ r1 - s∧G∈fq m r1 r2 s 0 m2 m3 r3 (r1 - s) k:=by
 obtain ⟨z,k,h1,h2,hz⟩:=B9 hG
 have F9:z=r1 - s:=by omega
 rw[F9]at hz
 exact ⟨k,acA hz,hz⟩
lemma zL:
    (fG m r1 r2 s 0 m2 m3 r3).ncard≤
      ∑ k∈ZT (r1 - s+1),(iQ m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:=by
 have gX:fG m r1 r2 s 0 m2 m3 r3⊆
     ⋃ k∈ZT (r1 - s+1),iQ m r1 r2 s 0 m2 m3 r3 (r1 - s) k:=by
  rintro _ ⟨G,hG,rfl⟩
  obtain ⟨k,hk,hGk⟩:=abd hG
  exact U6.2 ⟨k,Zz.2 (by omega),G,hGk,rfl⟩
 have Iz:(⋃ k∈ZT (r1 - s+1),
     iQ m r1 r2 s 0 m2 m3 r3 (r1 - s) k).Finite:=
   oK.subset (Set.iUnion₂_subset fun k _=>sO)
 exact (YW gX Iz).trans (nT _ _)
end M3FDecomp
end Mult3
section M3FBook
lemma zX {β:Type*} [Fintype β] (T:Set FiniteGrp.{0})
    (hT:(Y6 (Zi FiniteGrp.{0}) '' T).Finite)
    (R:FiniteGrp.{0}→β→Prop)
    (ND:∀ G∈T,∀ H∈T,∀ d,R G d→R H d→Nonempty (G≃*H)) (M:ℕ)
    (hM:∀ G∈T,M≤{d | R G d}.ncard):
    (Y6 (Zi FiniteGrp.{0}) '' T).ncard*M≤
      {d | ∃ G∈T,R G d}.ncard:=by
  classical
  let P:Quotient (Zi FiniteGrp.{0})→Finset β:= fun q=>
    Zb.filter (fun d=> ∃ G∈T,
      Y6 (Zi FiniteGrp.{0}) G=q∧R G d)
  have CH:∀ x∈hT.toFinset,∀ y∈hT.toFinset,x≠y→Disjoint (P x) (P y):=by
   intro x _ y _ A7
   rw[PI]
   intro d hdx hdy
   simp only[P,ZJ,Ze,true_and]at hdx hdy
   obtain ⟨G,hG,rfl,hGd⟩:=hdx
   obtain ⟨H,hH,rfl,hHd⟩:=hdy
   apply A7
   obtain ⟨e⟩:=ND G hG H hH d hGd hHd
   exact OF ⟨VJ (PY e)⟩
  have gX:∀ q∈hT.toFinset,P q⊆(Zr {d | ∃ G∈T,R G d}).toFinset:=by
    intro q _ d hd
    simp only[P,ZJ,Ze,true_and]at hd
    obtain ⟨G,hG, -,hGd⟩:=hd
    rw[Sz]
    exact ⟨G,hG,hGd⟩
  have hTq:∀ q∈hT.toFinset,M≤(P q).card:=by
   intro q hq
   rw[Sz]at hq
   obtain ⟨G,hG,rfl⟩:=hq
   refine (hM G hG).trans ?_
   calc {d | R G d}.ncard≤((P (Y6 (Zi FiniteGrp.{0})
         G):Finset β):Set β).ncard:=by
         refine YW (fun d hd=>?_) (Finset.finite_toSet _)
         exact Yt.2 (ZJ.2 ⟨Ze _,G,hG,rfl,hd⟩)
     _=_:=Xy _
  have h:=Mult3.Nr hT.toFinset P CH _ gX M hTq
  rw[Yy _ hT,Yy _ (Zr _)]
  exact h
lemma D6 {β:Type*} [Fintype β] (T:Set FiniteGrp.{0})
    (hT:(Y6 (Zi FiniteGrp.{0}) '' T).Finite)
    (R:FiniteGrp.{0}→β→Prop)
    (ND:∀ G∈T,∀ H∈T,∀ d,R G d→R H d→Nonempty (G≃*H)) (M:ℝ)
    (hM:∀ G∈T,M≤({d | R G d}.ncard:ℝ)):
    ((Y6 (Zi FiniteGrp.{0}) '' T).ncard:ℝ)*M≤
      ({d | ∃ G∈T,R G d}.ncard:ℝ):=by
  rcases lt_or_ge M 0 with hM0 | hM0
  · have h1:((Y6 (Zi FiniteGrp.{0}) '' T).ncard:ℝ)*
        M≤ 0:=mul_nonpos_of_nonneg_of_nonpos (VB _) hM0.le
    exact h1.trans (VB _)
  · have h:=zX T hT R ND ⌈M⌉₊
      (fun G hG=>Nat.ceil_le.mpr (hM G hG))
    have h':((Y6 (Zi FiniteGrp.{0}) '' T).ncard:ℝ)*
        (⌈M⌉₊ :ℝ)≤({d | ∃ G∈T,R G d}.ncard:ℝ):=by exact_mod_cast h
    exact (Os (Nat.le_ceil M) (VB _)).trans h'
variable {m r1 r2 s lam m2 m3 r3:ℕ}
lemma aaJ {D:bC m} (hD:D∈jg m r1 r2 s lam m2 m3 r3):
    q7 r1 r2 s m2 m3 D:=by
 have h3:D.1.val=3:=(m7 hD).1
 have h2:2<D.1.val:=by omega
 obtain ⟨gC,qP, -,hs, -, -,bR,NG⟩:=Da hD h2
 exact ⟨h2,h3,hs,gC,qP,bR,NG⟩
noncomputable def nC (m r1 r2 s m2 m3 r3:ℕ):
    Finset (Σ D:bC m,(Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m))):=
  (jg m r1 r2 s 0 m2 m3 r3).sigma
    (fun D => (Zr (y7 ZM (eO m r1 r2 s 0 m2 m3 r3) D)).toFinset)
lemma Ld:
    (nC m r1 r2 s m2 m3 r3).card≤Zy (bC m)*2^lG r1 r2 r3 0 m2 m3:=by
 have:Fact (Xi 2):=⟨ZM⟩
 unfold nC
 rw[P8]
 have hD:∀ D∈jg m r1 r2 s 0 m2 m3 r3,
     (Zr (y7 ZM (eO m r1 r2 s 0 m2 m3 r3) D)).toFinset.card≤
       2^lG r1 r2 r3 0 m2 m3:=by
  intro D hD
  rw[← Yy, ← Ja hD]
  exact (D9 ZM _ D).trans
    (Lg D.1.val (aF D) (cP D) (Ep D))
 refine (YS hD).trans ?_
 rw[XB,smul_eq_mul]
 exact Za _ (Finset.card_le_univ _)
lemma GW (F:mD) {k:ℕ}
    (acr :∀ G∈fq m r1 r2 s 0 m2 m3 r3 (r1 - s) k,∀ x:bU 2 m,F m k G x→
      dW ZM m G x∧x.1.2.1.val=s):
    {x : bU 2 m | ∃ G∈fq m r1 r2 s 0 m2 m3 r3 (r1 - s) k,F m k G x}.ncard≤
      ∑ i∈nC m r1 r2 s m2 m3 r3,
        (Zr (nI F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset.card:=by
  refine Dh (β:= fun i=>E3 i.1) (nC m r1 r2 s m2 m3 r3)
    (fun i=> (Zr (nI F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset)
    (fun i x c=>x =(⟨i.1,(i.2,c)⟩:bU 2 m)) ?_ ?_
  · intro x hx
    obtain ⟨G,hG,hF⟩:=hx
    obtain ⟨sw,hs⟩:=acr G hG x hF
    have hGc:=lM hG
    have cO:(⟨x.1,x.2.1⟩:Σ D:bC m,(Fin D.2.2.1.tot→Fin D.2.2.1.tot→
        Fin (2^m)))∈nC m r1 r2 s m2 m3 r3:=by
     unfold nC
     rw[SH]
     exact ⟨vq.2 ⟨hs,G,hGc,x.2,sw⟩,
       (Zr _).mem_toFinset.2 ⟨G,hGc,x.2.2,sw⟩⟩
    exact ⟨⟨x.1,x.2.1⟩,cO,x.2.2,(Zr _).mem_toFinset.2 ⟨G,hG,hF⟩,rfl⟩
  · intro x1 _ x2 _ i c h1 h2
    exact h1.trans h2.symm
lemma D8 (F:mD) {k:ℕ}
    (acr :∀ G∈fq m r1 r2 s 0 m2 m3 r3 (r1 - s) k,∀ x:bU 2 m,F m k G x→
      dW ZM m G x∧x.1.2.1.val=s)
    (M:ℝ) (hM0:0≤M)
    (hM:∀ D∈jg m r1 r2 s 0 m2 m3 r3,∀ B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→
      Fin (2^m),((nI F m r1 r2 s m2 m3 r3 k D B).ncard:ℝ)≤M):
    ({x:bU 2 m | ∃ G∈fq m r1 r2 s 0 m2 m3 r3 (r1 - s) k,F m k G x}.ncard:ℝ)≤
      (Zy (bC m):ℝ)*2^lG r1 r2 r3 0 m2 m3*M:=by
  have h1:=GW F acr
  have cT:∀ i∈nC m r1 r2 s m2 m3 r3,
      ((Zr (nI F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset.card:ℝ)≤M:=by
   intro i hi
   rw[← Yy]
   have gJ:i.1∈jg m r1 r2 s 0 m2 m3 r3:=by
    unfold nC at hi
    exact (SH.1 hi).1
   exact hM i.1 gJ i.2
  have h2:(∑ i∈nC m r1 r2 s m2 m3 r3,
      ((Zr (nI F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset.card:ℝ))≤
        ((nC m r1 r2 s m2 m3 r3).card:ℝ)*M:=by
   refine (YS cT).trans (VG ?_)
   rw[XB,nsmul_eq_mul]
  have h3:((nC m r1 r2 s m2 m3 r3).card:ℝ)≤
      (Zy (bC m):ℝ)*2^lG r1 r2 r3 0 m2 m3:=by
   exact_mod_cast Ld
  have n5:({x:bU 2 m | ∃ G∈fq m r1 r2 s 0 m2 m3 r3 (r1 - s) k,
      F m k G x}.ncard:ℝ)≤∑ i∈nC m r1 r2 s m2 m3 r3,
        ((Zr (nI F m r1 r2 s m2 m3 r3 k i.1 i.2)).toFinset.card:ℝ):=by
    exact_mod_cast h1
  exact n5.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hM0))
end M3FBook
section M3FAssembly
lemma aaF {x a:ℝ} {u v:ℕ} (h:x*(2:ℝ)^u≤(2:ℝ)^a*(2:ℝ)^v):
    x≤(2:ℝ)^(a+(v:ℝ) - (u:ℝ)):=by
 rw [Ru (by norm_num),UH (by norm_num),Xv,
   Xv,le_div_iff₀ (by positivity)]
 exact h
lemma MY {n a b:ℕ} (h:2^a≤n*2^b):
    (2:ℝ)^((a:ℝ) - (b:ℝ))≤(n:ℝ):=by
 rw [Ru (by norm_num),Xv,Xv,
   div_le_iff₀ (by positivity)]
 exact_mod_cast h
variable {m r1 r2 s m2 m3 r3:ℕ}
lemma GF (F :mD) {Cs Cm k b2:ℕ}
    (hS : ∀ D :bC m,q7 r1 r2 s m2 m3 D→
      ∀ B : Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (2^m),
        ∃ S : ℕ→ Set (E3 D),
          nI F m r1 r2 s m2 m3 r3 k D B⊆ ⋃ β∈gW s m2 m3,S β∧
            ∀ β∈gW s m2 m3,(S β).ncard*2^(s*k*r2)≤
              gO r1 r2 s m2 m3 β *2^(k*(r1 - k)+Cs*m))
    (hM :∀ G∈fq m r1 r2 s 0 m2 m3 r3 (r1 - s) k,
      (∀ x:bU 2 m,F m k G x→dW ZM m G x∧x.1.2.1.val=s)∧
        2^((r1 - s)^2)≤{x:bU 2 m | F m k G x}.ncard*2^((r1 - s)*k+Cm*m))
    (kZ:s≤ r1) (ab3:r2≤ s.choose 2) (QN:m3≤ m2) (hk:k≤ r1 - s)
    (B8:∀ β∈gW s m2 m3,lB r1 r2 s m2 m3 β≤lB r1 r2 s m2 m3 b2):
    ((iQ m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:ℝ)≤
      (Fintype.card (bC m):ℝ)*2^lG r1 r2 r3 0 m2 m3*
        ((((min (m2 - m3) m3:ℕ):ℝ)+1)*(2:ℝ)^(lB r1 r2 s m2 m3 b2+
          ((Cs+Cm:ℕ):ℝ)*m - ((r1 - s:ℕ):ℝ)^2+
            (k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2))):=by
  have hkr :k≤ r1:=by omega
  have oC :∀ D∈jg m r1 r2 s 0 m2 m3 r3,∀ B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→
      Fin (2^m),((nI F m r1 r2 s m2 m3 r3 k D B).ncard:ℝ)≤
        (((min (m2 - m3) m3:ℕ):ℝ)+1)*(2:ℝ)^(lB r1 r2 s m2 m3 b2+
          ((k*(r1 - k)+Cs*m:ℕ):ℝ) - ((s*k*r2:ℕ):ℝ)):=by
   intro D hD B
   obtain ⟨S,Cr,hSb⟩:=hS D (aaJ hD) B
   have h1:(nI F m r1 r2 s m2 m3 r3 k D B).ncard≤∑ β∈gW s m2 m3,(S β).ncard:=
     (YW Cr (Zr _)).trans (nT _ _)
   have n5:((nI F m r1 r2 s m2 m3 r3 k D B).ncard:ℝ)≤
       ∑ β∈gW s m2 m3,((S β).ncard:ℝ):=by exact_mod_cast h1
   refine n5.trans (IQ (x7 s m2 m3) (fun β=> ((S β).ncard:ℝ))
     (fun β=>lB r1 r2 s m2 m3 β+((k*(r1 - k)+Cs*m:ℕ):ℝ) -
       ((s*k*r2:ℕ):ℝ)) b2 (fun β hβ=>?_) (fun β hβ=>by
         show lB r1 r2 s m2 m3 β+_ - _≤lB r1 r2 s m2 m3 b2+_ - _
         linarith[B8 β hβ]))
   obtain ⟨hβa, -⟩:=Gi.mp hβ
   have eA:=Lh (β:=β) kZ ab3 QN (le_min_iff.mp hβa).1 (le_min_iff.mp hβa).2
   have h2:((S β).ncard:ℝ)*(2:ℝ)^(s*k*r2)≤
       (gO r1 r2 s m2 m3 β:ℝ)*(2:ℝ)^(k*(r1 - k)+Cs*m):=by
    exact_mod_cast hSb β hβ
   rw[eA]at h2
   exact aaF h2
  have hX:=D8 F (fun G hG=> (hM G hG).1) _ (by positivity) oC
  have ND:∀ G∈fq m r1 r2 s 0 m2 m3 r3 (r1 - s) k,
      ∀ H∈fq m r1 r2 s 0 m2 m3 r3 (r1 - s) k,∀ d,F m k G d→F m k H d→
        Nonempty (G≃*H):= fun G hG H hH d hGd hHd=>
    Ak ZM ((hM G hG).1 d hGd).1 ((hM H hH).1 d hHd).1
  have hmul:=D6 (fq m r1 r2 s 0 m2 m3 r3 (r1 - s) k)
    Ds (F m k) ND
    ((2:ℝ)^((((r1 - s)^2:ℕ):ℝ) - (((r1 - s)*k+Cm*m:ℕ):ℝ)))
    (fun G hG=>MY (hM G hG).2)
  have mO:(0:ℝ)< (2:ℝ)^((((r1 - s)^2:ℕ):ℝ) - (((r1 - s)*k+Cm*m:ℕ):ℝ)):=
    Real.rpow_pos_of_pos (by norm_num) _
  have hNk :((iQ m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:ℝ)≤
      (Fintype.card (bC m):ℝ)*2^lG r1 r2 r3 0 m2 m3*
        ((((min (m2 - m3) m3:ℕ):ℝ)+1)*(2:ℝ)^(lB r1 r2 s m2 m3 b2+
          ((k*(r1 - k)+Cs*m:ℕ):ℝ) - ((s*k*r2:ℕ):ℝ)))/
        (2:ℝ)^((((r1 - s)^2:ℕ):ℝ) - (((r1 - s)*k+Cm*m:ℕ):ℝ)):=by
   rw[le_div_iff₀ mO]
   exact hmul.trans hX
  refine hNk.trans (VG ?_)
  have hE:=Mult3.Fp (r1:ℝ) r2 s ((r1:ℝ) - s) k
  have abZ:lB r1 r2 s m2 m3 b2+((k*(r1 - k)+Cs*m:ℕ):ℝ) -
      ((s*k*r2:ℕ):ℝ) - ((((r1 - s)^2:ℕ):ℝ) - (((r1 - s)*k+Cm*m:ℕ):ℝ))=
      lB r1 r2 s m2 m3 b2+((Cs+Cm:ℕ):ℝ)*m - ((r1 - s:ℕ):ℝ)^2+
        (k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2):=by
   push_cast[Vv hkr,Vv kZ]
   linear_combination hE
  have oL:∀ a b:ℝ,(2:ℝ)^(a - b)=(2:ℝ)^a/(2:ℝ)^b:=
    fun a b=>Ru (by norm_num) a b
  rw [← abZ,oL (lB r1 r2 s m2 m3 b2+((k*(r1 - k)+Cs*m:ℕ):ℝ) -
    ((s*k*r2:ℕ):ℝ))]
  ring
lemma ab0 (F:mD) (hS:KZ F) (hM:K7 F):Q9:=by
 obtain ⟨Cs,hCs⟩:=hS
 obtain ⟨Cm,hCm⟩:=hM
 obtain ⟨C0,LX⟩:=ac3
 refine ⟨C0+1+(((Cs+Cm:ℕ):ℝ)+1),fun m r1 r2 s m2 m3 r3 d6=>?_⟩
 obtain ⟨hm,kZ,ab3,QN, -,Qv,hN⟩:=JL acX d6
 obtain ⟨b2,v6,B8⟩:=
   W3 (gW s m2 m3) (fun β=>lB r1 r2 s m2 m3 β) Qv
 obtain ⟨adz,aeW⟩:=Gi.mp v6
 obtain ⟨k0,C7,aet⟩:=W3 (ZT (r1 - s+1))
   (fun k:ℕ=> (k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2)) ⟨0,Zz.2 (by omega)⟩
 have aeJ:k0≤ r1 - s:=by
  rw[Zz]at C7
  omega
 refine ⟨b2,k0,aeW,(le_min_iff.mp adz).1,(le_min_iff.mp adz).2,aeJ,?_⟩
 have afR:=t9 d6.some_mem
 set n:=min (m2 - m3) m3 with hn
 set P:ℝ:=(Zy (bC m):ℝ)*2^lG r1 r2 r3 0 m2 m3*((n:ℝ)+1)
   with hP
 set Ψ:ℕ→ℝ:= fun k=>lB r1 r2 s m2 m3 b2+((Cs+Cm:ℕ):ℝ)*m -
   ((r1 - s:ℕ):ℝ)^2+(k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2) with hΨ
 have hP0:0≤P:=by
  rw[hP]
  positivity
 have pG :∀ k∈ZT (r1 - s+1),
     ((iQ m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:ℝ)≤P*(2:ℝ)^(Ψ k0):=by
  intro k hk
  have k4:k≤ r1 - s:=by
   rw[Zz]at hk
   omega
  have h:=GF F (hCs m r1 r2 s m2 m3 r3 k) (hCm m r1 r2 s m2 m3 r3 k) kZ ab3
    QN k4 (b2:=b2) B8
  have hk2:(k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2)≤
      (k0:ℝ)*(2*(r1:ℝ) - s - k0 - (s:ℝ)*r2):=aet k hk
  have qg:(2:ℝ)^(Ψ k)≤(2:ℝ)^(Ψ k0):=by
   apply VK (by norm_num)
   simp only[hΨ]
   linarith[hk2]
  calc ((iQ m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:ℝ)≤P*(2:ℝ)^(Ψ k):=by
        rw[hP,UB _ ((n:ℝ)+1)]
        exact h
    _≤P*(2:ℝ)^(Ψ k0):= Os qg hP0
 have hsum:((fG m r1 r2 s 0 m2 m3 r3).ncard:ℝ)≤
     ∑ k∈ZT (r1 - s+1),((iQ m r1 r2 s 0 m2 m3 r3 (r1 - s) k).ncard:ℝ):=by
  exact_mod_cast (Mult3.zL (m:=m) (r1:=r1) (r2:=r2) (s:=s)
    (m2:=m2) (m3:=m3) (r3:=r3))
 have abf:((fG m r1 r2 s 0 m2 m3 r3).ncard:ℝ)≤
     ((r1 - s+1:ℕ):ℝ)*(P*(2:ℝ)^(Ψ k0)):=by
  refine hsum.trans ((YS pG).trans (VG ?_))
  rw[XB,Xp,nsmul_eq_mul]
 have hz2:((r1 - s+1:ℕ):ℝ)≤(2:ℝ)^((Yf 2 m:ℝ)+1):=by
  have h':m<2^(Yf 2 m+1):=UL (by norm_num) m
  have h'':r1 - s+1≤2^(Yf 2 m+1):=by omega
  have e:(2:ℝ)^((Yf 2 m:ℝ)+1)=(2:ℝ)^(Yf 2 m+1):=by
   rw[← Xv,Nat.cast_add,PO]
  rw[e]
  exact_mod_cast h''
 have adu:((fG m r1 r2 s 0 m2 m3 r3).ncard:ℝ)≤
     (Zy (bC m):ℝ)*2^lG r1 r2 r3 0 m2 m3*
       (((n:ℝ)+1)*(2:ℝ)^(Ψ k0+((Yf 2 m:ℝ)+1))):=by
  refine abf.trans ?_
  calc ((r1 - s+1:ℕ):ℝ)*(P*(2:ℝ)^(Ψ k0))
      ≤ (2:ℝ)^((Yf 2 m:ℝ)+1)*(P*(2:ℝ)^(Ψ k0)):=
        mul_le_mul_of_nonneg_right hz2 (mul_nonneg hP0 (Real.rpow_nonneg (by norm_num) _))
    _ = _:=by
        rw[UH (by norm_num) (Ψ k0) ((Yf 2 m:ℝ)+1),hP]
        ring
 have bY:n≤ m:=by omega
 have Iz:=abj LX hm bY hN adu
 have hm':(1:ℝ)≤ m:=by exact_mod_cast hm
 have Aa:(0:ℝ)≤(Yf 2 m:ℝ):=VB _
 have hCC:(0:ℝ)≤((Cs+Cm:ℕ):ℝ):=VB _
 have key:((Cs+Cm:ℕ):ℝ)*m+((Yf 2 m:ℝ)+1)≤
     (((Cs+Cm:ℕ):ℝ)+1)*m*((Yf 2 m:ℝ)+1):=by
  nlinarith[mul_nonneg (mul_nonneg hCC (by linarith:(0:ℝ)≤ m)) Aa,
    mul_nonneg (sub_nonneg.mpr hm') (by linarith:(0:ℝ)≤(Yf 2 m:ℝ)+1)]
 simp only[hΨ]at Iz
 linarith[Iz,key]
end M3FAssembly
section M3FRedA
open CategoryTheory
lemma M4 (F:mD) (hSv:KZ F) (hMt:K7 F):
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
      Real.logb 2 ((Y6 (isIsomorphicSetoid FiniteGrp.{0}) '' S).ncard:ℝ)≤
        C*(m:ℝ)*((Yf 2 m:ℝ)+1)+
        ((r1*m2+(r1 - 1)*(s1 - r1)+(r2*m3+(r2 - 1)*(m2 - m3 - r2))+
          (r3 - 1)*(m3 - r3):ℕ):ℝ)+
        (((r1.choose 2:ℝ) - r2)*m2+
          (b2:ℝ)*((s:ℝ)*((r2:ℝ)+m3 - b2+1) - ((r1 - s).choose 2:ℝ))) -
        ((r1 - s:ℕ):ℝ)^2+(k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2):=by
  obtain ⟨C,hC⟩:=ab0 F hSv hMt
  refine ⟨C,fun m r1 r2 s s1 m2 m3 r3 S hS hs1 _ d6=>?_⟩
  have adg:S=eO m r1 r2 s 0 m2 m3 r3:=by
   rw[hS,hs1,eO,SU]
  have ab9:(eO m r1 r2 s 0 m2 m3 r3).Nonempty:=by
   rw[← adg]
   exact d6
  obtain ⟨b2,k,h1,h2,h3,h4,ab7⟩:=hC m r1 r2 s m2 m3 r3 ab9
  refine ⟨b2,k,h1,h2,h3,h4,?_⟩
  have e1:fG m r1 r2 s 0 m2 m3 r3=
      Y6 (isIsomorphicSetoid FiniteGrp.{0}) '' S:=by
   unfold fG
   rw[adg]
  rw[e1]at ab7
  rw[hs1,Nat.sub_self]
  unfold lG lB at ab7
  exact ab7
end M3FRedA
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
open Module
universe u
section M3tPivot
variable {F:Type*} [Field F] {n:ℕ}
def oZ (s:ℕ):(Fin n→F)→ₗ[F] (Fin n→F) where
  toFun w:= fun t=>if s≤t.val then w t else 0
  map_add':=by
    intro a b
    funext t
    simp only[V0]
    split_ifs<;>simp
  map_smul':=by
    intro c a
    funext t
    simp only[T9,smul_eq_mul,OC]
    split_ifs<;>simp
lemma m4 (s:ℕ) (w:Fin n→F) (t:Fin n):
    oZ (F:=F) s w t=if s≤t.val then w t else 0:=rfl
lemma Fy (s:ℕ) (K:Submodule F (Fin n→F))
    (hK:∀ w∈K,(∀ t:Fin n,s≤t.val→w t=0)→w=0):
    ∃ P:Finset (Fin n),P.card= finrank F K∧(∀ t∈P,s≤t.val)∧
      ∀ t∈P,∃ w∈K,∀ t'∈P,w t'=if t'=t then 1 else 0:=by
  classical
  set f:= oZ (F:=F) (n:=n) s with hf
  have eW:Zw (f.comp K.subtype):=by
   intro a b hab
   apply Zn
   have h:=hK ((a:Fin n→F) - b) (K.sub_mem a.2 b.2) (fun t ht=>by
     have h1:= congrFun hab t
     have e1:(f.comp K.subtype) a t=(a:Fin n→F) t:=by
      show oZ s (a:Fin n→F) t=_
      rw[m4,if_pos ht]
     have e2:(f.comp K.subtype) b t=(b:Fin n→F) t:=by
      show oZ s (b:Fin n→F) t=_
      rw[m4,if_pos ht]
     rw[e1,e2]at h1
     rw[Sa,h1,sub_self])
   exact sub_eq_zero.mp h
  have BL:finrank F (Pz (f.comp K.subtype))= finrank F K:=
    LinearMap.finrank_range_of_inj eW
  obtain ⟨S,hS, -,kC⟩:=Alt2.Db (Pz (f.comp K.subtype))
  have aaB:∀ t∈S,s≤t.val:=by
   intro t ht
   by_contra f9
   obtain ⟨v,hv,hvt⟩:=kC (fun i=>if i=⟨t,ht⟩ then 1 else 0)
   obtain ⟨w,rfl⟩:=Rw.mp hv
   have h1:=hvt ⟨t,ht⟩
   rw[if_pos rfl]at h1
   have h2:(f.comp K.subtype) w t=0:=by
    show oZ s (w:Fin n→F) t=0
    rw[m4,if_neg f9]
   exact zero_ne_one (h2.symm.trans h1)
  refine ⟨S,hS.trans BL,aaB,fun t ht=>?_⟩
  obtain ⟨v,hv,hvt⟩:=kC (fun i=>if i=⟨t,ht⟩ then 1 else 0)
  obtain ⟨w,rfl⟩:=Rw.mp hv
  refine ⟨w,w.2,fun t' jf=>?_⟩
  have h1:=hvt ⟨t',jf⟩
  have h2:(f.comp K.subtype) w t'=(w:Fin n→F) t':=by
   show oZ s (w:Fin n→F) t'=_
   rw[m4,if_pos (aaB t' jf)]
  rw[← h2]
  refine h1.trans ?_
  by_cases Mr :t'=t
  · rw[if_pos (Zn Mr),if_pos Mr]
  · rw[if_neg (fun h=>Mr (congrArg Y0 h)),if_neg Mr]
lemma Ci {V:Type*} [AddCommGroup V] [Module F V] [Finite V]:
    Finite (Submodule F V):=
  YM (fun q:Submodule F V=>fun x:V=>x∈q)
    (fun _ _ hpq=>SetLike.ext fun x =>Iff.of_eq (congrFun hpq x))
end M3tPivot
section M3tKC
def BT (p:ℕ) {r1 r2:ℕ} (s:ℕ) (K:Submodule (ZMod p) (Fin r1→ZMod p))
    (M:Fin r2→Matrix (Fin r1) (Fin r1) (ZMod p)):Prop:=
  ∀ w∈K,∀ j:Fin r1,(j:ℕ)<s→∀ v,∑ t,M v j t *w t=0
def jp (r1 s:ℕ):Finset (Fin r1×Fin r1):=
  Zb.filter (fun q=>q.1<q.2∧(q.1:ℕ)<s)
lemma mo {r1 s:ℕ} {q:Fin r1×Fin r1}:
    q∈jp r1 s↔q.1<q.2∧(q.1:ℕ)<s:=by
 unfold jp
 rw[ZJ]
 exact ⟨fun h=>h.2,fun h=> ⟨Ze _,h⟩⟩
lemma QX (r1 s:ℕ):(jp r1 s).card+(r1 - s).choose 2=r1.choose 2:=by
 classical
 set T:=(Zb:Finset (Fin r1×Fin r1)).filter (fun q=>q.1<q.2) with rW
 have J4:T.card=r1.choose 2:=by
  have h0:=kd r1 0
  rw[Um]at h0
  rw[← h0,rW]
  congr 1
  ext q
  simp
 have hPc:jp r1 s=T.filter (fun q=> (q.1:ℕ)<s):=by
   ext q
   rw[mo,rW,ZJ,ZJ]
   simp
 have F7:(T.filter (fun q=> ¬ (q.1:ℕ)<s)).card=(r1 - s).choose 2:=by
   rw[← kd r1 s,rW]
   congr 1
   ext q
   simp
 rw[hPc, ← F7,U5,J4]
lemma m8 (p:ℕ) {r n:ℕ} (x:Fin r→Fin r→Fin n→ℕ) (v:Fin n)
    (j k:Fin r):g4 p x v j k=
      if j<k then ((x j k v:ℕ):ZMod p) else if k<j then -((x k j v:ℕ):ZMod p) else 0:=
  rfl
variable {p:ℕ} [hpf:Fact p.Prime]
lemma aaz {r1 r2 s:ℕ} {K:Submodule (ZMod p) (Fin r1→ZMod p)} {P:Finset (Fin r1)}
    (hP:∀ t∈P,s≤t.val) {x x':Fin r1→Fin r1→Fin r2→ℕ}
    (hx:BT p s K (g4 p x)) (pW:BT p s K (g4 p x'))
    (Jp:∀ j t',(j,t')∈jp r1 s→t'∉P→x j t'=x' j t')
    {t:Fin r1} (ht:t∈P) {w:Fin r1→ZMod p} (hwK:w∈K)
    (hw:∀ t'∈P,w t'=if t'=t then 1 else 0) {j:Fin r1} (hj:(j:ℕ)<s)
    (v:Fin r2):((x j t v:ℕ):ZMod p)=((x' j t v:ℕ):ZMod p):=by
  have e1:=hx w hwK j hj v
  have e2:=pW w hwK j hj v
  have hst:=hP t ht
  have hjt:j<t:=XS.mpr (by omega)
  have key : ∑ t',(g4 p x v j t' - g4 p x' v j t')*w t'=
      (g4 p x v j t - g4 p x' v j t)*w t:=by
   refine U4 t (fun t' _ jf=>?_) (fun h=>absurd (Ze t) h)
   by_cases htP:t'∈P
   · rw[hw t' htP,if_neg jf,mul_zero]
   · have hc :g4 p x v j t'=g4 p x' v j t':=by
       rw[m8,m8]
       by_cases h1:j<t'
       · rw[if_pos h1,if_pos h1,Jp j t' (mo.mpr ⟨h1,hj⟩) htP]
       · by_cases h2:t'<j
         · have hq:(t',j)∈jp r1 s:=
             mo.mpr ⟨h2,show (t':ℕ)<s by have:=XS.mp h2; omega⟩
           have hjP:j∉P:= fun hjP=>by have:=hP j hjP; omega
           rw[if_neg h1,if_pos h2,if_neg h1,if_pos h2,Jp t' j hq hjP]
         · rw[if_neg h1,if_neg h2,if_neg h1,if_neg h2]
     rw[hc,sub_self,zero_mul]
  have hsum:∑ t',(g4 p x v j t' - g4 p x' v j t')*w t'=0:=by
   simp only[sub_mul,Rr]
   rw[e1,e2,sub_self]
  rw [key,hw t ht,if_pos rfl,Uj,sub_eq_zero,m8,m8,
    if_pos hjt,if_pos hjt]at hsum
  exact hsum
lemma KI {y a:ℕ} (ha:1≤a) (hy:y<p^a):y/p<p^(a - 1):=by
 rw[VT hpf.out.pos, ← Xq,V6 ha]
 exact hy
lemma MZ {r1 r2 s:ℕ} (hs:s≤ r1) (a:Fin r2→ℕ) (ha:∀ v,1≤a v)
    (K:Submodule (ZMod p) (Fin r1→ZMod p))
    (hK:∀ w∈K,(∀ t:Fin r1,s≤t.val→w t=0)→w=0)
    (Dp:Finset (Fin r1×Fin r1)) (Gd:∀ q∈Dp,q.1<q.2∧(q.2:ℕ)<s)
    (wD:Fin r1×Fin r1→Fin r2→ℕ)
    (Λ:Set (Fin r1→Fin r1→Fin r2→ℕ))
    (hΛ:∀ x∈Λ,BT p s K (g4 p x)∧(∀ j k v,x j k v<p^a v)∧
      ∀ q∈Dp,x q.1 q.2=wD q):
    ((fun x:Fin r1→Fin r1→Fin r2→ℕ=>fun q:↥(jp r1 s)=>x q.1.1 q.1.2) '' Λ).ncard*
        p^(s*finrank (ZMod p) K*r2)≤
      p^((∑ v,a v)*((jp r1 s).card - Dp.card)):=by
  classical
  obtain ⟨P,hPc,F7,hPw⟩:=Fy (F:=ZMod p) s K hK
  choose! wv afw hwv using hPw
  set Pc:=jp r1 s with DX
  set Sc:Finset (Fin r1):=Zb.filter (fun j:Fin r1=> (j:ℕ)<s) with adk
  set Pv:Finset (Fin r1×Fin r1):=Sc×ˢ P with adv
  set A:=(Pc \ Pv) \ Dp with acR
  have acP:Pv⊆Pc:=by
   intro q hq
   obtain ⟨h1,h2⟩:=XN.mp hq
   have hj:((q.1:Fin r1):ℕ)<s:=(ZJ.mp h1).2
   have ht:=F7 q.2 h2
   exact mo.mpr ⟨XS.mpr (by omega),hj⟩
  have aen:Dp⊆Pc \ Pv:=by
   intro q hq
   obtain ⟨h1,h2⟩:=Gd q hq
   refine X9.mpr ⟨mo.mpr ⟨h1,by have:=XS.mp h1; omega⟩,?_⟩
   intro hv
   have:=F7 q.2 (XN.mp hv).2
   omega
  have adQ:Sc.card=s:=by
   have e:Sc=(Zb:Finset (Fin s)).map (Fin.castLEEmb hs):=by
    ext j
    rw[adk,ZJ,Finset.mem_map]
    constructor
    · rintro ⟨-,hj⟩
      exact ⟨⟨j,hj⟩,Ze _,YQ rfl⟩
    · rintro ⟨i, -,rfl⟩
      exact ⟨Ze _,i.isLt⟩
   rw[e,Finset.card_map,Y9,Z4]
  have ac4:Pv.card=s*finrank (ZMod p) K:=by
   rw[adv,Finset.card_product,adQ,hPc]
  have afJ:A.card+Dp.card+Pv.card=Pc.card:=by
   have h1:=Xg aen
   have h2:=Xg acP
   rw[acR]
   omega
  have afA:∀ q∈A,q∈Pc:= fun q hq=>
    (X9.mp (X9.mp hq).1).1
  let ψ:= fun x:Fin r1→Fin r1→Fin r2→ℕ=>fun q:↥Pc=>x q.1.1 q.1.2
  let Φ :(↥Pc→Fin r2→ℕ)→
      (↥A→(v:Fin r2)→Fin (p^a v))×(↥Pv→(v:Fin r2)→Fin (p^(a v - 1))):=
    fun y=> (fun q v=> ⟨y ⟨q.1,afA q.1 q.2⟩ v % p^a v,VY _ (Y7 hpf.out.pos _)⟩,
      fun q v=> ⟨(y ⟨q.1,acP q.2⟩ v/p) % p^(a v - 1),
        VY _ (Y7 hpf.out.pos _)⟩)
  have eW:WT Φ (ψ '' Λ):=by
   rintro _ ⟨x,hx,rfl⟩ _ ⟨x',pW,rfl⟩ hΦ
   obtain ⟨hkx,hbx,hdx⟩:=hΛ x hx
   obtain ⟨afq,adT,ae6⟩:=hΛ x' pW
   have aeC:∀ q (hq:q∈A),x q.1 q.2=x' q.1 q.2:=by
    intro q hq
    funext v
    have h:= congrArg (fun F=> ((F.1 ⟨q,hq⟩ v:Fin _):ℕ)) hΦ
    simp only[Φ,ψ]at h
    rwa[WD (hbx _ _ _),WD (adT _ _ _)]at h
   have Jp:∀ j t',(j,t')∈Pc→t'∉P→x j t'=x' j t':=by
    intro j t' hq jf
    by_cases hD:(j,t')∈Dp
    · exact (hdx _ hD).trans (ae6 _ hD).symm
    · refine aeC (j,t') ?_
      rw[acR,X9,X9]
      exact ⟨⟨hq,fun hv=>jf (XN.mp hv).2⟩,hD⟩
   funext q v
   show x q.1.1 q.1.2 v=x' q.1.1 q.1.2 v
   have adW:=mo.mp q.2
   by_cases hqv:q.1∈Pv
   · have ht:q.1.2∈P:=(XN.mp hqv).2
     have adx:=aaz F7 hkx afq Jp ht (afw _ ht) (hwv _ ht) adW.2 v
     rw[ZMod.natCast_eq_natCast_iff']at adx
     have abX:= congrArg (fun F=> ((F.2 ⟨q.1,hqv⟩ v:Fin _):ℕ)) hΦ
     simp only[Φ,ψ]at abX
     rw [WD (KI (ha v) (hbx _ _ _)),
       WD (KI (ha v) (adT _ _ _))]at abX
     rw [← W7 (x q.1.1 q.1.2 v) p, ← W7 (x' q.1.1 q.1.2 v) p,abX,
       adx]
   · refine congrFun (Jp q.1.1 q.1.2 q.2 (fun ht=>hqv ?_)) v
     exact XN.mpr ⟨ZJ.mpr ⟨Ze _,adW.2⟩,ht⟩
  have cT:=YL Φ (fun _ _=>PZ _) eW
    (Zr (W5:Set ((↥A→(v:Fin r2)→Fin (p^a v))×
      (↥Pv→(v:Fin r2)→Fin (p^(a v - 1))))))
  rw [Set.ncard_univ,W2,Xz,Xz,nO,nO,
    YD (α:=↥A),Wd,YD (α:=↥Pv),
    Wd]at cT
  have acN:∑ v,(a v - 1)+r2=∑ v,a v:=by
   have e1:∑ v,a v=∑ v,((a v - 1)+1):=
     Z6 rfl fun v _=>by have:=ha v; omega
   rw[e1,WG]
   simp
  have qP:r2≤∑ v,a v:=by omega
  calc (ψ '' Λ).ncard*p^(s*finrank (ZMod p) K*r2)
      ≤((p ^∑ v,a v)^A.card*(p^∑ v,(a v - 1))^Pv.card)*
          p^(s*finrank (ZMod p) K*r2):=Za _ cT
    _ = p^((∑ v,a v)*(Pc.card - Dp.card)):=by
        rw[← WP, ← WP, ← XI, ← XI]
        congr 1
        have e2:Pc.card - Dp.card=A.card+s*finrank (ZMod p) K:=by omega
        have e3:∑ v,(a v - 1)=∑ v,a v - r2:=by omega
        rw[e2,ac4,e3]
        obtain ⟨c,hc⟩:∃ c,∑ v,a v=r2+ c:=⟨∑ v,a v - r2,by omega⟩
        rw[hc,Yj]
        ring
end M3tKC
section M3tSaving
variable {p:ℕ}
def e7 {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:bC m)
    (h2:2<D.1.val) (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))
    (K:Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p)):
    Set (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)):=
  {C | C∈jt hp T D B∧BT p D.2.1.val K (g4 p (jV D h2 C).1)}
lemma aa7 (s2 r2 Pc X β:ℕ) (h1:r2≤Pc) (h2:β≤ s2):
    s2*(Pc - r2)+((Pc+X - Pc)*s2 - X*β)=(Pc+X - r2)*s2 - X*β:=by
 obtain ⟨e,rfl⟩:=PL h1
 obtain ⟨c,rfl⟩:=PL h2
 have e1:r2+e+X - (r2+e)=X:=by omega
 have e2:r2+e - r2=e:=by omega
 have e3:r2+e+X - r2=e+X:=by omega
 have e4:X*(β+ c) - X*β=X*c:=by
  rw[show X*(β+ c)=X*c+X*β by ring,XO]
 have e5:(e+X)*(β+ c) - X*β=e *(β+ c)+X*c:=by
  rw[show (e+X)*(β+ c)=e *(β+ c)+X*c+X*β by ring,XO]
 rw[e1,e2,e3,e4,e5]
 ring
lemma xP {m : ℕ} [Fact p.Prime] (hp:p.Prime) (T:Set FiniteGrp.{0})
    (D:bC m) (h2:2<D.1.val) (h3:D.1.val=3)
    (B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))
    (K:Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p))
    (hK:∀ w∈K,(∀ t:Fin (aF D (aP h2)),D.2.1.val≤t.val→w t=0)→w=0):
    (e7 hp T D h2 B K).ncard*
        p^(D.2.1.val*finrank (ZMod p) K*aF D (a7 h2))≤
      (∑ β ∈(ZT (min (∑ v,cP D ⟨a7 h2,v⟩)
          (∑ v,cP D ⟨cE h2,v⟩)+1)).filter
          (fun β=> (∑ v,cP D ⟨cE h2,v⟩)≤D.2.1.val*β),
        p ^(D.2.1.val*(β *(aF D (a7 h2)+(∑ v,cP D ⟨cE h2,v⟩)+1 - β)))*
          p ^ (((aF D (aP h2)).choose 2 - aF D (a7 h2))*
              (∑ v,cP D ⟨a7 h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β))*
        p ^(((aF D (aP h2)).choose 2 - aF D (a7 h2))*
          ∑ v,cP D ⟨cE h2,v⟩):=by
  classical
  rcases (e7 hp T D h2 B K).eq_empty_or_nonempty with hE | ⟨C0,LX⟩
  · rw[hE,Y8,Pa]
    exact Z5 _
  obtain ⟨G0, -,u0,d0,X0,r0,nF,ab4,lH,aa2,e0⟩:=LX.1
  obtain ⟨c1,c2,c3, -, -, -,c7,c8⟩:=nF.k8 hp ab4 lH aa2 e0
  have hn0:d0.n=aD r0 D.1.val:=by rw[← c1]; exact nF.iE.symm
  have G9:r0 0=aW D 0:= c3 0 (by rw[c1]; omega)
  have acw:r0 1=aW D 1:= c3 1 (by rw[c1]; omega)
  have acs:=(nF.LI hn0 (by omega) nF.wQ).1
  have kZ:D.2.1.val≤aF D (aP h2):=by
   show D.2.1.val≤aW D 0
   rw[← c2, ← G9]
   exact acs
  have wA:∀ C∈jt hp T D B,Ej p hp.pos D h2 B (cQ d0 r0) C:=by
   rintro C ⟨G, -,u,d,X,r,hS,bY,bR,hsum,e⟩
   obtain ⟨g1,g2,g3, -, -, -,g7, -⟩:=hS.k8 hp bY bR hsum e
   refine hS.aaf hp bY bR hsum e h2 h3 _
     (Bl hS nF bR (g2.trans c2.symm) ?_ ?_)
   · rw[g3 1 (by rw[g1]; omega),acw]
   · intro k hk
     rw[g7 k hk,c7 k (by rw[c2, ← g2]; exact hk)]
  have ko:∀ j:Fin (aF D (a7 h2)),j.val< r0 1:= fun j=>by
    have:j.val<aW D 1:=j.isLt
    omega
  have Gd:∀ q∈gT D h2 (dY D) (cQ d0 r0),q.1<q.2∧(q.2:ℕ)<D.2.1.val:=by
   intro q hq
   obtain ⟨j,uh,Bk⟩:=(ZJ.mp hq).2
   rw[← c8 _ (ko j)]at uh
   refine ⟨?_,?_⟩
   · show q.1.val<q.2.val
     rw[uh,Bk]
     exact nF.r5 lH (ko j)
   · rw[Bk, ← c2]
     exact (nF.jO lH j.val (ko j)).2
  have t7:∀ j:Fin (aF D (a7 h2)),dY D j.val<aF D (aP h2):=by
   intro j
   show dY D j.val<aW D 0
   rw[← c8 _ (ko j), ← G9]
   have:=nF.EO lH j.val (ko j)
   omega
  have v6:∀ j:Fin (aF D (a7 h2)),cQ d0 r0 j.val<aF D (aP h2):=by
   intro j
   show cQ d0 r0 j.val<aW D 0
   rw[← G9]
   have:=nF.jO lH j.val (ko j)
   omega
  obtain ⟨F,hF⟩:∃ F:Fin (aF D (a7 h2))→
      Fin (aF D (aP h2))×Fin (aF D (aP h2)),
      ∀ j,(F j).1.val=dY D j.val∧(F j).2.val= cQ d0 r0 j.val:=
    ⟨fun j=> (⟨_,t7 j⟩,⟨_,v6 j⟩),fun j=> ⟨rfl,rfl⟩⟩
  have aaG:Zw F:=by
   intro j j' Gb
   have e1:dY D j.val=dY D j'.val:=by rw[← (hF j).1, ← (hF j').1,Gb]
   have e2:cQ d0 r0 j.val= cQ d0 r0 j'.val:=by rw[← (hF j).2, ← (hF j').2,Gb]
   rw[← c8 _ (ko j), ← c8 _ (ko j')]at e1
   exact YQ (nF.zY lH (ko j) (ko j') e1 e2)
  have r9:gT D h2 (dY D) (cQ d0 r0)=Zb.image F:=by
   ext q
   simp only[gT,ZJ,Ze,true_and,X8]
   constructor
   · rintro ⟨j,h1,jN⟩
     exact ⟨j,Vw (YQ ((hF j).1.trans h1.symm)) (YQ ((hF j).2.trans jN.symm))⟩
   · rintro ⟨j,rfl⟩
     exact ⟨j,(hF j).1,(hF j).2⟩
  have AS:(gT D h2 (dY D) (cQ d0 r0)).card=aF D (a7 h2):=by
   rw[r9,XM _ aaG,Y9,Z4]
  set Λ:=yW p D h2 (iO D B (aP h2)) (iO D B (a7 h2)) (iO D B (cE h2))
    (gT D h2 (dY D) (cQ d0 r0)) (Dw D h2 (dY D) (cQ d0 r0)) with hΛdef
  set ΛK:Set (kM D h2):={x | x∈Λ∧BT p D.2.1.val K (g4 p x.1)} with hΛKdef
  set M := ∑ β ∈(ZT (min (∑ v,cP D ⟨a7 h2,v⟩)
          (∑ v,cP D ⟨cE h2,v⟩)+1)).filter
          (fun β=> (∑ v,cP D ⟨cE h2,v⟩)≤D.2.1.val*β),
        p ^(D.2.1.val*(β *(aF D (a7 h2)+(∑ v,cP D ⟨cE h2,v⟩)+1 - β)))*
          p ^ (((aF D (aP h2)).choose 2 -
              (jp (aF D (aP h2)) D.2.1.val).card)*
              (∑ v,cP D ⟨a7 h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β) with hM
  have oC:∀ y,(ΛK∩(fun x:kM D h2=>
      fun q:↥(jp (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) ⁻¹' {y}).ncard≤M:=by
    intro y
    refine wX (p:=p) (c:=D.1.val) (r :=aF D) (a:= cP D) hp h2
      (iO D B (aP h2)) (iO D B (a7 h2)) (iO D B (cE h2)) (s:=D.2.1.val) kZ
      (jp (aF D (aP h2)) D.2.1.val) (fun q hq=>mo.mp hq)
      (fun q v=>if h:q∈jp (aF D (aP h2)) D.2.1.val then y ⟨q,h⟩ v else 0)
      _ (fun x hx =>?_)
    have hy:(fun q:↥(jp (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2)=y:=hx.2
    obtain ⟨G,iG,iF,g,S,F3,afv,aeT,hl,dC, -,DM⟩:=hx.1.1.1
    refine ⟨G,iG,iF,g,S,F3,afv,aeT,hl,dC,fun q hq=>?_,DM⟩
    funext v
    show S.jc h2 q.1 q.2 v=
      (if h:q∈jp (aF D (aP h2)) D.2.1.val then y ⟨q,h⟩ v else 0)
    rw[dif_pos hq, ← hy]
    show S.jc h2 q.1 q.2 v=x.1 q.1 q.2 v
    rw[DM]
  have abl:=j8 ΛK (fun x:kM D h2=>
      fun q:↥(jp (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) M oC
  have ac1:=MZ (p:=p) kZ (fun v=>cP D ⟨a7 h2,v⟩)
    (fun v=>Ep D _) K hK (gT D h2 (dY D) (cQ d0 r0)) Gd
    (Dw D h2 (dY D) (cQ d0 r0)) (Ve '' ΛK) (by
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨⟨⟨G,iG,iF,g,S, -, -, -, -, -,hDw,DM⟩,hbd, -⟩,hkc⟩:=hx
      refine ⟨hkc,hbd,fun q hq=>?_⟩
      rw[← hDw q hq,DM])
  have hψ:(fun x:kM D h2=>
      fun q:↥(jp (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) '' ΛK=
      (fun x:Fin (aF D (aP h2))→Fin (aF D (aP h2))→Fin (aF D (a7 h2))→ℕ=>
        fun q:↥(jp (aF D (aP h2)) D.2.1.val)=>x q.1.1 q.1.2) '' (Ve '' ΛK):=by
    rw[Set.image_image]
  rw[← hψ,AS]at ac1
  have adP:=QX (aF D (aP h2)) D.2.1.val
  have aaR:gT D h2 (dY D) (cQ d0 r0)⊆jp (aF D (aP h2)) D.2.1.val:=
    fun q hq=>mo.mpr ⟨(Gd q hq).1,by
      have:=XS.mp (Gd q hq).1
      have:=(Gd q hq).2
      omega⟩
  have aem:aF D (a7 h2)≤(jp (aF D (aP h2)) D.2.1.val).card:=by
   rw[← AS]
   exact Vf aaR
  have hΛK : ΛK.ncard*p^(D.2.1.val*finrank (ZMod p) K*aF D (a7 h2))≤
      ∑ β ∈(ZT (min (∑ v,cP D ⟨a7 h2,v⟩)
          (∑ v,cP D ⟨cE h2,v⟩)+1)).filter
          (fun β=> (∑ v,cP D ⟨cE h2,v⟩)≤D.2.1.val*β),
        p ^(D.2.1.val*(β *(aF D (a7 h2)+(∑ v,cP D ⟨cE h2,v⟩)+1 - β)))*
          p ^ (((aF D (aP h2)).choose 2 - aF D (a7 h2))*
              (∑ v,cP D ⟨a7 h2,v⟩) - (aF D (aP h2) - D.2.1.val).choose 2*β):=by
    calc ΛK.ncard*p^(D.2.1.val*finrank (ZMod p) K*aF D (a7 h2))
        ≤ (((fun x:kM D h2=>
            fun q:↥(jp (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) '' ΛK).ncard*M)*
          p^(D.2.1.val*finrank (ZMod p) K*aF D (a7 h2)):=
          Za _ abl
      _ = (((fun x:kM D h2=>
            fun q:↥(jp (aF D (aP h2)) D.2.1.val)=>x.1 q.1.1 q.1.2) '' ΛK).ncard*
          p^(D.2.1.val*finrank (ZMod p) K*aF D (a7 h2)))*M:=by
          ring
      _ ≤ p ^((∑ v,cP D ⟨a7 h2,v⟩)*
            ((jp (aF D (aP h2)) D.2.1.val).card - aF D (a7 h2)))*M:=
          Za _ ac1
      _ = _ := by
          rw[hM,OX]
          refine Z6 rfl fun β hβ=>?_
          obtain ⟨hβ1, -⟩:=ZJ.mp hβ
          have hβs2:β≤∑ v,cP D ⟨a7 h2,v⟩:=by
           have:=Zz.mp hβ1
           have:=min_le_left (∑ v,cP D ⟨a7 h2,v⟩) (∑ v,cP D ⟨cE h2,v⟩)
           omega
          rw[mul_left_comm, ← XI]
          congr 2
          have hC:(aF D (aP h2)).choose 2=
              (jp (aF D (aP h2)) D.2.1.val).card+
                (aF D (aP h2) - D.2.1.val).choose 2:=adP.symm
          rw[hC]
          exact aa7 _ _ _ _ _ aem hβs2
  have JO:=sP (Γ:=EW p D h2)
    (nO (p:=p) (fun v:Fin (aF D (cE h2))=>cP D ⟨cE h2,v⟩))
    (gT D h2 (dY D) (cQ d0 r0)) (fun q hq=> (Gd q hq).1)
    (fun _ _=> ⟨0,Y7 hp.pos _⟩)
  rw[AS]at JO
  have hΛfin:ΛK.Finite:=by
   refine (Oq (fun y:(Fin (aF D (aP h2))→Fin (aF D (aP h2))→
       (v:Fin (aF D (a7 h2)))→Fin (p^cP D ⟨a7 h2,v⟩))×
       (Fin (aF D (a7 h2))→Fin (aF D (aP h2))→
         (v:Fin (aF D (cE h2)))→Fin (p^cP D ⟨cE h2,v⟩))=>
       ((fun j k v=> (y.1 j k v).val,fun j k v=> (y.2 j k v).val):kM D h2))).subset ?_
   rintro x ⟨⟨-,Mz,hx2⟩, -⟩
   exact ⟨(fun j k v=> ⟨x.1 j k v,Mz j k v⟩,fun j k v=> ⟨x.2 j k v,hx2 j k v⟩),rfl⟩
  have eW:WT (fun C=> (jV D h2 C,qZ hp.pos D h2 C))
      (e7 hp T D h2 B K):=by
    intro C hC C' hC' he
    exact KQ hp.pos h2 (wA C hC.1) (wA C' hC'.1) (congrArg Ve he)
      (congrArg Pq he)
  have oR:∀ C∈e7 hp T D h2 B K,
      (fun C=> (jV D h2 C,qZ hp.pos D h2 C)) C∈
      (nQ D h2 (cQ d0 r0) '' ΛK)×ˢ
        l4 p hp.pos D h2 (gT D h2 (dY D) (cQ d0 r0)):=by
    intro C hC
    obtain ⟨x,hx,DM⟩:=(wA C hC.1).adZ
    have hkc:BT p D.2.1.val K (g4 p x.1):=by
     have h:=hC.2
     rw[DM,MU]at h
     exact h
    show (jV D h2 C,qZ hp.pos D h2 C)∈_
    exact O1 ⟨x,⟨hx,hkc⟩,DM.symm⟩ (wA C hC.1).LL
  have hCB : (e7 hp T D h2 B K).ncard≤ΛK.ncard*
      (l4 p hp.pos D h2 (gT D h2 (dY D) (cQ d0 r0))).ncard:=
    calc (e7 hp T D h2 B K).ncard
        ≤ ((nQ D h2 (cQ d0 r0) '' ΛK)×ˢ
            l4 p hp.pos D h2 (gT D h2 (dY D) (cQ d0 r0))).ncard:=
          YL _ oR eW
            ((hΛfin.image (nQ D h2 (cQ d0 r0))).prod (Zr _))
      _= (nQ D h2 (cQ d0 r0) '' ΛK).ncard*
            (l4 p hp.pos D h2 (gT D h2 (dY D) (cQ d0 r0))).ncard:=Set.ncard_prod
      _ ≤ ΛK.ncard*(l4 p hp.pos D h2 (gT D h2 (dY D) (cQ d0 r0))).ncard:=
          Za _ (OT hΛfin)
  calc (e7 hp T D h2 B K).ncard*
        p^(D.2.1.val*finrank (ZMod p) K*aF D (a7 h2))
      ≤ (ΛK.ncard*(l4 p hp.pos D h2 (gT D h2 (dY D) (cQ d0 r0))).ncard)*
          p^(D.2.1.val*finrank (ZMod p) K*aF D (a7 h2)):=
        Za _ hCB
    _=(ΛK.ncard*p^(D.2.1.val*finrank (ZMod p) K*aF D (a7 h2)))*
          (l4 p hp.pos D h2 (gT D h2 (dY D) (cQ d0 r0))).ncard:=by ring
    _≤_:=Zt hΛK JO
end M3tSaving
section M3tBasis
variable {G:Type u} [Group G] {p c:ℕ} {r :Fin c→ℕ} {a:aR c r→ℕ}
  {g:aR c r→G}
lemma aY.aa6 [hp:Fact p.Prime] [Finite G] (S:aY p a g)
    (h1:1<c) (gC:p^r ⟨1,h1⟩*ZB (pN p G)=ZB (lcs G 1)):
    ∃ bW : Basis (Fin (r ⟨1,h1⟩)) (ZMod p) (Additive (WQ p G)),
      (∀ v,bW v=ZC (jF p G ⟨g ⟨⟨1,h1⟩,v⟩,S.mem ⟨⟨1,h1⟩,v⟩⟩))∧
      ∀ (x :G) (hx:x∈lcs G 1) (v:Fin (r ⟨1,h1⟩)),
        bW.repr (ZC (jF p G ⟨x,hx⟩)) v=
          ((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p):=by
 have:Finite (WQ p G):=Zl _ lZ
 have:Finite (Additive (WQ p G)):=inferInstance
 have:Yv (ZMod p) (Additive (WQ p G)):=inferInstance
 let w:Fin (r ⟨1,h1⟩)→ Additive (WQ p G):= fun v=>
   ZC (jF p G ⟨g ⟨⟨1,h1⟩,v⟩,S.mem ⟨⟨1,h1⟩,v⟩⟩)
 have key :∀ (x:G) (hx:x∈lcs G 1),ZC (jF p G ⟨x,hx⟩)=
     ∑ v,((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p)•w v:=by
  intro x hx
  have hb:=S.pI ⟨1,h1⟩ (jF p G) (fun y hy=>qu (dQ p hy))
    (fun v=> (S.nf.coord x ⟨⟨1,h1⟩,v⟩).val)
    (m5 g S.mem (fun h=> (S.nf.coord x h).val) ⟨1,h1⟩) hx
    (S.oG ⟨1,h1⟩ hx)
  calc Additive.ofMul (jF p G ⟨x,hx⟩)=ZC (∏ v:Fin (r ⟨1,h1⟩),
        jF p G ⟨g ⟨⟨1,h1⟩,v⟩,S.mem ⟨⟨1,h1⟩,v⟩⟩^(S.nf.coord x ⟨⟨1,h1⟩,v⟩).val):=
        congrArg ZC hb
    _ = ∑ v,((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p)•w v:=by
        rw[ofMul_prod]
        exact Z6 rfl fun v _=>
          (ofMul_pow _ _).trans (Uk (ZMod p) _ _).symm
 have o3:⊤≤ZS (ZMod p) (ZF w):=by
  intro y _
  obtain ⟨⟨x,hxm⟩,hx⟩:=lZ (p:=p) (G:=G) (ZK y)
  have e:y=ZC (jF p G ⟨x,hxm⟩):=by
   rw[hx]
   rfl
  rw[e,key x hxm]
  exact sum_mem fun v _=>Vg _ _ (Z3 ⟨v,rfl⟩)
 have cZ:Zy (Fin (r ⟨1,h1⟩))=WU (ZMod p) (Additive (WQ p G)):=by
  rw[Z4]
  have h:=x9 (p:=p) (G:=G)
  rw[← gC,mul_comm (p^r ⟨1,h1⟩)]at h
  have mO:0<ZB (pN p G):=XJ
  exact Zj hp.out.two_le (Xr mO h)
 have hbw:∀ v,basisOfTopLeSpanOfCardEqFinrank w o3 cZ v=w v:= fun v=>by
   rw[Rj]
 refine ⟨basisOfTopLeSpanOfCardEqFinrank w o3 cZ,hbw,fun x hx v=>?_⟩
 have hs:(∑ v,((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p)•w v)=
     ∑ v,((S.nf.coord x ⟨⟨1,h1⟩,v⟩:ℕ):ZMod p)•
       basisOfTopLeSpanOfCardEqFinrank w o3 cZ v:=
   Z6 rfl fun v _=>by rw[hbw v]
 rw[key x hx,hs,Basis.repr_sum_self]
end M3tBasis
section M3tReindex
variable {G:Type u} [Group G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G}
  {r :ℕ→ℕ}
lemma aE.Q0 [Finite G] (hp:p.Prime) (hS:aE p u d X r) {c:ℕ}
    (hn:d.n=aD r c) (h2:2<c) (r':Fin c→ℕ) (hr :∀ i:Fin c,r i.val=r' i)
    (a':aR c r'→ℕ) (ha:∀ k:aR c r',a' k=l6 d (aD r k.1.val+k.2.val)):
    ∃ (g':aR c r'→G) (S:aY p a' g'),
      (∀ (i:Fin c) (j v:Fin (r' i)),(S.dH ⟨i,j⟩ ⟨i,v⟩).val=
        t5 d (aD r i.val+j.val) (aD r i.val+v.val))∧
      (∀ (j k:Fin (r' (aP h2))) (v:Fin (r' (a7 h2))),j<k→
        S.jc h2 j k v=jv d (aD r 0+j.val) (aD r 0+k.val) (aD r 1+v.val))∧
      (∀ k:aR c r',g' k=dL d X (aD r k.1.val+k.2.val)):=by
 have hr':m9 r c=r':= funext hr
 subst hr'
 have vY:a'= fun k=>d.a (hS.aV hn k):=
   funext fun k=> (ha k).trans (hS.tW hn k)
 subst vY
 refine ⟨fun k=>X (hS.aV hn k),hS.toaY hp hn,fun i j v=>?_,
   fun j k v v5=>?_,fun k=>?_⟩
 · exact (hS.vQ hp hn ⟨i,j⟩ ⟨i,v⟩).symm
 · exact (hS.wW hp hn h2 j k v5 v).symm
 · show X (hS.aV hn k)=_
   rw[← hS.p9 hn k,Mt]
end M3tReindex
section M3tTuple
variable {G:Type} [Group G] [Finite G] {p:ℕ} {u:ℕ→G} {d:aO} {X:Fin d.n→G}
  {r :ℕ→ℕ}
lemma aE.Et [Fact p.Prime] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bY:d.n≤ m) (bR:2≤d.s) (hsum:∑ t,d.a t=m) {D:bC m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.lD hp m bY bR hsum=⟨D,(B,C)⟩) (h2:2<D.1.val) (hG:IsPGroup p G):
    ∃ (bV:Basis (Fin (aF D (aP h2))) (ZMod p) (Additive (VQ p G)))
      (bW:Basis (Fin (aF D (a7 h2))) (ZMod p) (Additive (WQ p G)))
      (hw:∀ v:Fin (aF D (a7 h2)),dL d X (aW D 0+v.val)∈lcs G 1),
      (∀ j:Fin (aF D (aP h2)),bV j=ZC (b9 p G (dL d X j.val)))∧
      (∀ v,bW v=ZC (jF p G ⟨dL d X (aW D 0+v.val),hw v⟩))∧
      g4 p (jV D h2 C).1=Alt2.g5 (cD (p:=p) (G:=G)) bV bW:=by
 obtain ⟨cf1, -,cf3,cf4,cf5,cf6, -, -⟩:=hS.k8 hp bY bR hsum e
 have hn:d.n=aD r D.1.val:=by rw[← cf1]; exact hS.iE.symm
 have y4:∀ w≤D.1.val,aD r w=aD (aW D) w:=
   lL (fun w hw=>cf3 w (by rw[cf1]; exact hw))
 have f1:=y4 1 (by omega)
 have e0:aD r 0=0:=rfl
 have e0':aD (aW D) 0=0:=rfl
 have f1r :aD r 1=aW D 0:=by
  rw[dO,e0,XP]
  exact cf3 0 (by rw[cf1]; omega)
 obtain ⟨g',S, -,KE,hg'⟩:=hS.Q0 hp hn h2 (aF D)
   (fun i=>cf3 i.val (by rw[cf1]; exact i.isLt)) (cP D) (fun k=>by
     show r8 D (aD (aW D) k.1.val+k.2.val)=_
     rw[cf4,y4 _ k.1.isLt.le])
 have hg0:∀ j:Fin (aF D (aP h2)),g' ⟨aP h2,j⟩=dL d X j.val:=by
  intro j
  rw[hg' ⟨aP h2,j⟩]
  show dL d X (aD r 0+j.val)=_
  rw[e0,XP]
 have hg1:∀ v:Fin (aF D (a7 h2)),g' ⟨a7 h2,v⟩=dL d X (aW D 0+v.val):=by
  intro v
  rw[hg' ⟨a7 h2,v⟩]
  show dL d X (aD r 1+v.val)=_
  rw[f1r]
 have kG:p^aF D ⟨0,by omega⟩*ZB (bZ p G)=ZB G:=by
   have h:=hS.lw 0
   rw[cf3 0 (by rw[cf1]; omega),lcs_zero,Yq]at h
   exact h
 have gC:p^aF D ⟨1,by omega⟩*ZB (pN p G)=ZB (lcs G 1):=by
   have h:=hS.lw 1
   rw[cf3 1 (by rw[cf1]; omega)]at h
   exact h
 obtain ⟨bW,ae0,hbW⟩:=S.aa6 (by omega) gC
 obtain ⟨bV,hbV⟩:=S.abk (by omega) kG
 have aef:∀ j k:Fin (aF D (aP h2)),j<k→∀ v:Fin (aF D (a7 h2)),
     (jV D h2 C).1 j k v=S.jc h2 j k v:=by
  intro j k v5 v
  rw[KE j k v v5]
  show k5 D C (aD (aW D) 0+j.val) (aD (aW D) 0+k.val)
    (aD (aW D) 1+v.val)=_
  rw[cf5,e0', ← f1,e0]
 have hM:=Alt2.s4 hG bV bW
 have heq:g4 p (jV D h2 C).1=Alt2.g5 (cD (p:=p) (G:=G)) bV bW:=by
  refine Fn _ _ hM.1 fun j k v5 v=>?_
  show bW.repr (cD (bV j) (bV k)) v=(((jV D h2 C).1 j k v:ℕ):ZMod p)
  rw[hbV j,hbV k,t6]
  refine (hbW _ (cw (g' ⟨aP h2,j⟩) (g' ⟨aP h2,k⟩)).2 v).trans ?_
  rw[aef j k v5 v]
  rfl
 have hw:∀ v:Fin (aF D (a7 h2)),dL d X (aW D 0+v.val)∈lcs G 1:=by
  intro v
  rw[← hg1 v]
  exact S.mem ⟨a7 h2,v⟩
 refine ⟨bV,bW,hw,fun j=>?_,fun v=>?_,heq⟩
 · rw[hbV j]
   show ZC (b9 p G (g' ⟨aP h2,j⟩))=_
   rw[hg0 j]
 · rw[ae0 v]
   exact congrArg (fun y:lcs G 1=>ZC (jF p G y)) (Zn (hg1 v))
lemma aE.adt [Fact p.Prime] (hp:p.Prime) (hS:aE p u d X r) {m:ℕ}
    (bY:d.n≤ m) (bR:2≤d.s) (hsum:∑ t,d.a t=m) {D:bC m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.lD hp m bY bR hsum=⟨D,(B,C)⟩) (h2:2<D.1.val) (hG:IsPGroup p G)
    (kZ:d.s=b8 G):
    ∃ K :Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p),
      finrank (ZMod p) K= finrank (ZMod p) (Mult3.dV (cD (p:=p) (G:=G))
        (Mult3.bT (p:=p) (fun j:Fin d.s=>u j.val)))∧
      (∀ w∈K,(∀ t:Fin (aF D (aP h2)),D.2.1.val≤t.val→w t=0)→w=0)∧
      BT p D.2.1.val K (g4 p (jV D h2 C).1):=by
  have:Finite (VQ p G):=Zl _ cV
  have:Finite (Additive (VQ p G)):=inferInstance
  have:Yv (ZMod p) (Additive (VQ p G)):=inferInstance
  obtain ⟨bV,bW, -,hbV, -,heq⟩:=hS.Et hp bY bR hsum e h2 hG
  obtain ⟨-,cf2, -⟩:=hS.k8 hp bY bR hsum e
  set U:=Mult3.bT (p:=p) (fun j:Fin d.s=>u j.val) with afK
  set KC:=Mult3.dV (cD (p:=p) (G:=G)) U with afH
  have hUb:∀ j:Fin (aF D (aP h2)),j.val<D.2.1.val→ bV j∈U:=by
   intro j hj
   have hjs:j.val<d.s:=by rw[cf2]; exact hj
   have hjn:j.val<d.n:=lt_of_lt_of_le hjs hS.valid.zE
   rw[hbV j,tM d X hjn,hS.core ⟨j.val,hjn⟩ hjs]
   exact Z3 ⟨⟨j.val,hjs⟩,rfl⟩
  have wY:ZF (fun j:Fin d.s=>u j.val)=u '' ZI d.s:=by
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨j.val,j.isLt,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  have dC:lcs G 1≤⁅ZA (ZF (fun j:Fin d.s=>u j.val)),
      ZA (ZF (fun j:Fin d.s=>u j.val))⁆⊔lcs G 2:=by
    rw[wY]
    exact hS.wQ
  have s9:=(Mult3.jq (p:=p) hG
    (fun j:Fin d.s=>u j.val) dC kZ).1
  refine ⟨KC.map (bV.equivFun:Additive (VQ p G)≃ₗ[ZMod p] _).toLinearMap,
    Vc _ _,fun w hw aaB=>?_,fun w hw j hj v=>?_⟩
  · obtain ⟨x,hx,rfl⟩:=Xk.mp hw
    have hxU:x∈U:=by
     have pW:x =∑ t,bV.equivFun x t•bV t:=(bV.sum_equivFun x).symm
     rw[pW]
     refine Submodule.sum_mem _ fun t _=>?_
     by_cases ht:D.2.1.val≤t.val
     · have h0:bV.equivFun x t=0:=aaB t ht
       rw[h0,zero_smul]
       exact XV _
     · exact Vg _ _ (hUb t (by omega))
    have kV:x∈KC⊓U:=WM.mpr ⟨hx,hxU⟩
    rw[s9,WL]at kV
    rw[kV,map_zero]
  · obtain ⟨x,hx,rfl⟩:=Xk.mp hw
    have key:∀ y:Additive (VQ p G),bW.repr (cD (p:=p) (G:=G) (bV j) y) v=
        ∑ t,Alt2.g5 (cD (p:=p) (G:=G)) bV bW v j t *bV.equivFun y t:=by
     intro y
     conv_lhs=>rw[← bV.sum_equivFun y]
     rw[map_sum,map_sum]
     simp only[map_smul,Finsupp.coe_finsetSum,OI,Finsupp.smul_apply,
       smul_eq_mul,Alt2.g5]
     exact Z6 rfl fun t _=>mul_comm _ _
    rw[heq]
    show ∑ t,Alt2.g5 (cD (p:=p) (G:=G)) bV bW v j t *bV.equivFun x t=0
    rw[← key x]
    have h0:cD (p:=p) (G:=G) x (bV j)=0:=
      (Mult3.oz.mp hx) _ (hUb j hj)
    rw [Mult3.z4 _ Mult3.BV (bV j) x,h0,neg_zero,map_zero,
      Finsupp.coe_zero,Pi.zero_apply]
end M3tTuple
section M3tStrat
variable {p:ℕ}
def adK {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (D:bC m) (h2:2<D.1.val)
    (k:ℕ):
    Set ((Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))×
      (Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m))):=
  {y | y.1∈y7 hp T D ∧∃ K:Submodule (ZMod p) (Fin (aF D (aP h2))→ZMod p),
    finrank (ZMod p) K=k∧
    (∀ w∈K,(∀ t:Fin (aF D (aP h2)),D.2.1.val≤t.val→w t=0)→w=0)∧
    y.2∈e7 hp T D h2 y.1 K}
lemma BW {ι α:Type*} [DecidableEq ι] (I:Finset ι) (S:ι→ Set α):
    (⋃ i∈I,S i).ncard≤∑ i∈I,(S i).ncard:=by
 refine X5 I ?_ ?_
 · simp
 · intro a J ha ih
   rw[RH,Tx ha]
   exact (SF _ _).trans (Tj ih _)
lemma aE.LJ {m:ℕ} [Fact p.Prime] (hp:p.Prime) (T:Set FiniteGrp.{0})
    {G:FiniteGrp.{0}} (hGT:G∈T) (hG:IsPGroup p G) {u:ℕ→G} {d:aO}
    {X:Fin d.n→G} {r :ℕ→ℕ} (hS:aE p u d X r)
    (bY:d.n≤ m) (bR:2≤d.s) (hsum:∑ t,d.a t=m) {D:bC m}
    {B:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e:hS.lD hp m bY bR hsum=⟨D,(B,C)⟩) (h2:2<D.1.val)
    (kZ:b8 G=D.2.1.val):
    (B, C)∈adK hp T D h2 (finrank (ZMod p) (Mult3.dV (cD (p:=p) (G:=G))
        (Mult3.bT (p:=p) (fun j:Fin d.s=>u j.val)))):=by
  obtain ⟨-,cf2, -⟩:=hS.k8 hp bY bR hsum e
  have sw:dW hp m G (⟨D,(B,C)⟩:bU p m):=⟨u,d,X,r,hS,bY,bR,hsum,e⟩
  obtain ⟨K,hKk,hK,hkc⟩:=hS.adt hp bY bR hsum e h2 hG (cf2.trans kZ.symm)
  exact ⟨⟨G,hGT,C,sw⟩,K,hKk,hK,⟨G,hGT,sw⟩,hkc⟩
end M3tStrat
section M3tMult
variable {p:ℕ}
lemma Bd [Fact p.Prime] (hp:p.Prime) {G:Type} [Group G] [Finite G]
    (hG:IsPGroup p G) {u₁:ℕ→G} {d₁:aO} {X₁:Fin d₁.n→G} {r₁:ℕ→ℕ}
    {u₂:ℕ→G} {d₂:aO} {X₂:Fin d₂.n→G} {r₂:ℕ→ℕ}
    (jR:aE p u₁ d₁ X₁ r₁) (l5:aE p u₂ d₂ X₂ r₂) {m:ℕ}
    (oB:d₁.n≤ m) (o7:2≤d₁.s) (m6:∑ t,d₁.a t=m)
    (oM:d₂.n≤ m) (p8:2≤d₂.s) (mL:∑ t,d₂.a t=m) {D:bC m}
    {B₁ B₂:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    {C:Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin D.2.2.1.tot→Fin (p^m)}
    (e₁:jR.lD hp m oB o7 m6=⟨D,(B₁,C)⟩)
    (e₂:l5.lD hp m oM p8 mL=⟨D,(B₂,C)⟩) (h2:2<D.1.val)
    (hW:∀ v<aW D 1,dL d₁ X₁ (aW D 0+v)=dL d₂ X₂ (aW D 0+v))
    {j t:ℕ} (hj:j<aW D 0) (ht:t<aW D 0):
    cD (p:=p) (G:=G) (ZC (b9 p G (dL d₁ X₁ j)))
        (ZC (b9 p G (dL d₁ X₁ t)))=
      cD (p:=p) (G:=G) (ZC (b9 p G (dL d₂ X₂ j)))
        (ZC (b9 p G (dL d₂ X₂ t))):=by
 obtain ⟨bV₁,bW₁,hw₁,adG,afg,afC⟩:=jR.Et hp oB o7 m6 e₁ h2 hG
 obtain ⟨bV₂,bW₂,hw₂,adn,ae9,aeI⟩:=l5.Et hp oM p8 mL e₂ h2 hG
 have hbW:∀ v,bW₁ v=bW₂ v:=by
  intro v
  rw[afg v,ae9 v]
  exact congrArg (fun y:lcs G 1=>ZC (jF p G y))
    (Zn (hW v.val v.isLt))
 let jj:Fin (aF D (aP h2)):=⟨j,hj⟩
 let tt:Fin (aF D (aP h2)):=⟨t,ht⟩
 have h1:cD (p:=p) (G:=G) (bV₁ jj) (bV₁ tt)=
     ∑ v,g4 p (jV D h2 C).1 v jj tt•bW₁ v:=by
  rw[afC]
  exact (bW₁.sum_repr _).symm
 have jN:cD (p:=p) (G:=G) (bV₂ jj) (bV₂ tt)=
     ∑ v,g4 p (jV D h2 C).1 v jj tt•bW₂ v:=by
  rw[aeI]
  exact (bW₂.sum_repr _).symm
 have e1:bV₁ jj=ZC (b9 p G (dL d₁ X₁ j)):=adG jj
 have e2:bV₁ tt=ZC (b9 p G (dL d₁ X₁ t)):=adG tt
 have e3:bV₂ jj=ZC (b9 p G (dL d₂ X₂ j)):=adn jj
 have e4:bV₂ tt=ZC (b9 p G (dL d₂ X₂ t)):=adn tt
 rw[e1,e2]at h1
 rw[e3,e4]at jN
 rw[h1,jN]
 exact Z6 rfl fun v _=>by rw[hbW v]
end M3tMult
section M3tDiv
variable {p:ℕ}
end M3tDiv
section M3tFamily
variable {G:Type u} [Group G]
lemma Ly (p s:ℕ) (u:ℕ→G) {L0 L0':lR G} (hs:0<s)
    (h:∀ a<s,L0.x a=L0'.x a) (w:ℕ):
    aZ p s u L0 (w+1)=aZ p s u L0' (w+1):=by
 induction w with
 | zero=>
   show aZ p s u L0 1=aZ p s u L0' 1
   rw[xQ,xQ]
   have hc:dS s u 0 L0=dS s u 0 L0':=by
    funext j
    unfold dS
    have e1:f7 s 0 j=j % s:=u8
    rw[e1,h (j % s) (VY _ hs)]
    by_cases hc:j % s<fO s 0 j<;>simp[hc]
   rw[hc,EU,EU]
 | succ w ih=>
   rw[qU p s u L0 (w+1),qU p s u L0' (w+1),ih]
lemma DZ [Finite G] {p m:ℕ} (hp:p.Prime) (hG:ZB G=p^m)
    {s:ℕ} (hs:2≤ s) (u:ℕ→G) (iz:cW (pN p G) u s)
    (hW:d7 (pN p G) u s=lcs G 1) (L0:lR G) (kV:∀ a<s,L0.x a=u a)
    (kG:s≤L0.r) (wc:ZA (L0.x '' ZI L0.r)=⊤)
    (aaI:∀ i<L0.r,L0.x i∉ZA (L0.x '' ZI i)⊔bZ p G):
    ∃ (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ),d.s=s∧d.n≤ m∧∑ t,d.a t=m∧
      r 0=L0.r∧r 1=(aZ p s u L0 1).r∧aE p u d X r∧
      (∀ i<L0.r,dL d X i=L0.x i)∧
      (∀ v< (aZ p s u L0 1).r,dL d X (L0.r+v)=(aZ p s u L0 1).x v):=by
 have:Fact p.Prime:=⟨hp⟩
 have qV:IsPGroup p G:=Z8 hG
 have:XR G:=qV.isNilpotent
 have lH:0<s:=by omega
 have dC:=Er hp hG hW
 have hU:=Qj p s u L0 hp hG lH kV (by rw[wc,Oe]) dC kG
 obtain ⟨N,hN⟩:∃ N,lcs G N=⊥:=Yk.mp inferInstance
 have hL:lcs G (N+1+1)=⊥:=
   le_bot_iff.mp (hN▸a9 (D:=G) (show N≤N+1+1 by omega))
 have BK:∀ w i,i< (aZ p s u L0 w).r→(aZ p s u L0 w).x i∉
     ZA ((aZ p s u L0 w).x '' ZI i)⊔dK p G w:=by
  intro w i hi
  rcases w with _ | w
  · exact aaI i hi
  · exact KJ p s u L0 w hi
 have Heq:∀ w,ZA ((aZ p s u L0 w).x '' ZI (aZ p s u L0 w).r)⊔
     dK p G w=lcs G w:=by
  intro w
  rcases w with _ | w
  · show ZA (L0.x '' ZI L0.r)⊔bZ p G=lcs G 0
    rw[wc,Oe,lcs_zero]
  · apply le_antisymm
    · refine sup_le ?_ (p7 p w)
      rw[ZE]
      rintro _ ⟨i, -,rfl⟩
      exact oA p s u L0 (w+1) i
    · exact (hU w).trans (UO (dD p (w+1)) _)
 have EI:∀ w,p^(aZ p s u L0 w).r*ZB (dK p G w)=ZB (lcs G w):=by
  intro w
  have cO:∀ i,(aZ p s u L0 w).x i∈lcs G w:= fun i=>oA p s u L0 w i
  have hN':∀ j,(ZA ((aZ p s u L0 w).x '' ZI j)⊔
      dK p G w).Normal:=
    fun j=>j6 p w _ (by rintro _ ⟨i, -,rfl⟩; exact cO i)
  have h1:=tL hp hG (dK p G w) (v:=(aZ p s u L0 w).x) (aZ p s u L0 w).r
    (fun k hk=>BK w k hk)
  have h2:=lQ hp.pos (dK p G w) (aZ p s u L0 w).x hN'
    (fun j=>sD p w _ (cO j)) (aZ p s u L0 w).r
  rw[Heq w]at h1 h2
  exact le_antisymm h1 h2
 have jD:∀ w i,i< (aZ p s u L0 (w+1)).r→
     (aZ p s u L0 (w+1)).lW i< (aZ p s u L0 w).r :=
   fun w i hi=> (mC p s u L0 lH kG w hi).1
 have jE:∀ w i,i< (aZ p s u L0 (w+1)).r→(aZ p s u L0 (w+1)).gN i<s:=
   fun w i hi=> (mC p s u L0 lH kG w hi).2.1
 have H1:∀ i,i< (aZ p s u L0 1).r→(aZ p s u L0 1).lW i< (aZ p s u L0 1).gN i:=
   fun i hi=> (mC p s u L0 lH kG 0 hi).2.2.1 rfl
 have Hx:∀ w i,i< (aZ p s u L0 (w+1)).r→(aZ p s u L0 (w+1)).x i=
     ⁅(aZ p s u L0 w).x ((aZ p s u L0 (w+1)).lW i),
       (aZ p s u L0 0).x ((aZ p s u L0 (w+1)).gN i)⁆:=by
  intro w i hi
  obtain ⟨-,hc, -,he⟩:=mC p s u L0 lH kG w hi
  have e0:(aZ p s u L0 0).x ((aZ p s u L0 (w+1)).gN i)=
      u ((aZ p s u L0 (w+1)).gN i):=kV _ hc
  rw[e0]
  exact he
 have Qb:∀ k≤ s,∀ a b,a<b→ b<k→⁅u a,u b⁆∈
     ZA ((aZ p s u L0 1).x ''
       {i | i< (aZ p s u L0 1).r∧(aZ p s u L0 1).gN i<k})⊔pN p G:=
   fun k hk a b hab hb=>nD p s u L0 lH kV hk hab hb
 have BX:∀ i i',i≤ i'→i'< (aZ p s u L0 1).r→
     (aZ p s u L0 1).gN i≤(aZ p s u L0 1).gN i':=
   fun i i' h gJ=>vT p s u L0 h gJ
 have GS:∀ i i',i< (aZ p s u L0 1).r→i'< (aZ p s u L0 1).r→
     (aZ p s u L0 1).lW i=(aZ p s u L0 1).lW i'→
     (aZ p s u L0 1).gN i=(aZ p s u L0 1).gN i'→i=i':=
   fun i i' hi gJ hp' hc=>DA p s u L0 hi gJ hp' hc
 have Hw3:∀ i,i< (aZ p s u L0 2).r→
     (aZ p s u L0 2).gN i≤(aZ p s u L0 1).gN ((aZ p s u L0 2).lW i):=
   fun i hi=>aam p s u L0 hi
 obtain ⟨d,X,pO,n8,mO⟩:=JP (L:=N+1)
   (r := fun w=> (aZ p s u L0 w).r) (xs:= fun w i=> (aZ p s u L0 w).x i)
   (pa:= fun w i=> (aZ p s u L0 w).lW i) (co:= fun w i=> (aZ p s u L0 w).gN i)
   hp hG u kG jD jE H1 Hx kV wc (fun w _=>hU w) hL (by omega) BK
   (fun w _=>EI w) Qb BX GS iz Hw3
 have hsum:∑ t,d.a t=m:=by
  have h1:=n8.fF.card
  rw[hG]at h1
  exact (Zj hp.two_le h1).symm
 refine ⟨d,X,bF (N+1) (fun w=> (aZ p s u L0 w).r),pO,?_,hsum,?_,?_,n8,?_,?_⟩
 · rw[← hsum]
   exact n8.GU
 · exact lC (Z5 _)
 · exact lC (by omega)
 · intro i hi
   have h:=mO 0 i (Z5 _) hi
   have e:∀ q:ℕ→ℕ,aD q 0+i=i:= fun q=>XP i
   rw[e]at h
   exact h
 · intro v hv
   have h:=mO 1 v (by omega) hv
   rw[qG]at h
   exact h
def j3 (s z:ℕ) (u y:ℕ→G):lR G where
  r :=s+z
  x:= fun i=>if i<s then u i else y (i - s)
  lW:=id
  gN:=id
lemma mK {s z:ℕ} {u y:ℕ→G} {i:ℕ} (h:i<s):(j3 s z u y).x i=u i:=
  if_pos h
lemma tQ {s z:ℕ} {u y:ℕ→G} (l:ℕ):(j3 s z u y).x (s+l)=y l:=by
 show (if s+l<s then u (s+l) else y (s+l - s))=y l
 rw[if_neg (by omega),Yj]
lemma Z_ [Finite G] {p:ℕ} [Fact p.Prime] (qV:IsPGroup p G) {s:ℕ} (u:ℕ→G)
    (jw:∀ k<s,u k∉ZA (u '' ZI k)⊔bZ p G)
    (Z:Submodule (ZMod p) (Additive (VQ p G)))
    (hZ:Z⊓Mult3.bT (p:=p) (fun j:Fin s=>u j.val)=⊥)
    (JI:Z⊔Mult3.bT (p:=p) (fun j:Fin s=>u j.val)=⊤)
    (z:ℕ) (hz:finrank (ZMod p) Z=z) (x:Fin z→Z) (hx:LinearIndependent (ZMod p) x)
    (y:ℕ→G)
    (hy:∀ l (hl:l<z),ZC (b9 p G (y l))=((x ⟨l,hl⟩:Z):Additive (VQ p G))):
    Subgroup.closure ((j3 s z u y).x '' ZI (j3 s z u y).r)=⊤∧
      ∀ i< (j3 s z u y).r,(j3 s z u y).x i∉
        ZA ((j3 s z u y).x '' ZI i)⊔bZ p G:=by
  have:Finite (VQ p G):=Zl _ cV
  have:Finite (Additive (VQ p G)):=inferInstance
  have:Yv (ZMod p) (Additive (VQ p G)):=inferInstance
  have aeb:∀ g∈bZ p G,ZC (b9 p G g)=0:=by
   intro g hg
   have h:g∈(b9 p G).ker :=by rw[Bc]; exact hg
   rw[Zm.mp h]
   rfl
  constructor
  · apply e8
    rw[eD qV,Yn]
    intro g _
    have acg:Mult3.bT (p:=p) (fun j:Fin s=>u j.val)≤Mult3.AQ (p:=p)
        (ZA ((j3 s z u y).x '' ZI (j3 s z u y).r)):=by
      unfold Mult3.bT
      rw[YJ]
      rintro _ ⟨j,rfl⟩
      refine Mult3.rO.mpr ⟨u j.val,ZD ⟨j.val,?_,mK j.isLt⟩,
        rfl⟩
      show j.val<s+z
      have:=j.isLt
      omega
    have o3:ZS (ZMod p) (ZF x)=⊤:=
      hx.span_eq_top_of_card_eq_finrank' (by rw[Z4,hz])
    have afd:Z≤Mult3.AQ (p:=p)
        (ZA ((j3 s z u y).x '' ZI (j3 s z u y).r)):=by
     intro v hv
     have h1:ZS (ZMod p) (ZF x)≤(Mult3.AQ (p:=p)
         (ZA ((j3 s z u y).x '' ZI (j3 s z u y).r))).comap
           Z.subtype:=by
      rw[YJ]
      rintro _ ⟨l,rfl⟩
      refine Submodule.mem_comap.mpr (Mult3.rO.mpr ⟨y l.val,
        ZD ⟨s+l.val,?_,tQ l.val⟩,hy l.val l.isLt⟩)
      show s+l.val<s+z
      have:=l.isLt
      omega
     have h2:(⟨v,hv⟩:Z)∈ZS (ZMod p) (ZF x):=by
      rw[o3]
      exact XE
     exact h1 h2
    have hv:ZC (b9 p G g)∈Mult3.AQ (p:=p)
        (ZA ((j3 s z u y).x '' ZI (j3 s z u y).r)):=by
     have h0:ZC (b9 p G g)∈
         Z⊔Mult3.bT (p:=p) (fun j:Fin s=>u j.val):=by
       rw[JI]
       exact XE
     exact (sup_le afd acg) h0
    obtain ⟨b,hb,hbg⟩:=Mult3.rO.mp hv
    have hpe:b9 p G g=b9 p G b:=(congrArg ZK hbg).symm
    rw[v8]at hpe
    rw[← S9 g b]
    exact Yw _ (ZO hpe) (ZL hb)
  · intro i hi cO
    have gJ:i<s+z:=hi
    by_cases L9:i<s
    · have r9:(j3 s z u y).x '' ZI i=u '' ZI i:=
        Set.image_congr (fun j hj=>mK (U7 (Y3.mp hj) L9))
      rw[mK L9,r9]at cO
      exact jw i L9 cO
    · obtain ⟨l,rfl⟩:∃ l,i=s+l:=⟨i - s,by omega⟩
      have hl:l<z:=by omega
      rw[tQ]at cO
      obtain ⟨Wv,hWv⟩:∃ Wv:Submodule (ZMod p) (Additive (VQ p G)),
          Wv = Mult3.bT (p:=p) (fun j:Fin s=>u j.val)⊔
            ZS (ZMod p) ((fun l':Fin z=> ((x l':Z):Additive (VQ p G))) ''
              {l' | l'.val<l}):=⟨_,rfl⟩
      have cT :ZA ((j3 s z u y).x '' ZI (s+l))⊔bZ p G≤
          Alt2.aax (p:=p) Wv:=by
       refine sup_le ?_ ?_
       · rw [ZE]
         rintro _ ⟨j,hj,rfl⟩
         have m_:j<s+l:=hj
         show ZC (b9 p G ((j3 s z u y).x j))∈Wv
         rw[hWv]
         by_cases hjs:j<s
         · rw[mK hjs]
           exact RI (Z3 ⟨⟨j,hjs⟩,rfl⟩)
         · obtain ⟨l',rfl⟩:∃ l',j=s+l':=⟨j - s,by omega⟩
           have hl':l'<z:=by omega
           rw[tQ,hy l' hl']
           exact Submodule.mem_sup_right (Z3
             ⟨⟨l',hl'⟩,show l'<l by omega,rfl⟩)
       · intro g hg
         show ZC (b9 p G g)∈Wv
         rw[aeb g hg]
         exact Wv.zero_mem
      have h1:((x ⟨l,hl⟩:Z):Additive (VQ p G))∈Wv:=by
       rw[← hy l hl]
       exact cT cO
      rw[hWv]at h1
      obtain ⟨a,ha,b,hb,hab⟩:=TU.mp h1
      have hbZ:b∈Z:=by
       refine (YJ.mpr ?_) hb
       rintro _ ⟨l', -,rfl⟩
       exact (x l').2
      have haZ:a∈Z:=by
       rw[eq_sub_of_add_eq hab]
       exact Z.sub_mem (x ⟨l,hl⟩).2 hbZ
      have Qk:a=0:=by
       have h0:a∈Z⊓Mult3.bT (p:=p) (fun j:Fin s=>u j.val):=
         WM.mpr ⟨haZ,ha⟩
       rw[hZ,WL]at h0
       exact h0
      rw[Qk,zero_add]at hab
      have hli:LinearIndependent (ZMod p)
          (fun l':Fin z=> ((x l':Z):Additive (VQ p G))):=
        hx.map' Z.subtype (Submodule.ker_subtype Z)
      apply hli.notMem_span_image (s:={l':Fin z | l'.val<l}) (x:=⟨l,hl⟩) (by simp)
      have h2:((x ⟨l,hl⟩:Z):Additive (VQ p G))∈ZS (ZMod p)
          ((fun l':Fin z=> ((x l':Z):Additive (VQ p G))) '' {l' | l'.val<l}):=
        hab▸hb
      exact h2
lemma Kp [Finite G] {p m:ℕ} [Fact p.Prime] (hp:p.Prime)
    (hG:ZB G=p^m) {s:ℕ} (hs:2≤ s) (u:ℕ→G)
    (iz:cW (pN p G) u s) (hW:d7 (pN p G) u s=lcs G 1)
    (jw:∀ k<s,u k∉ZA (u '' ZI k)⊔bZ p G)
    (Z:Submodule (ZMod p) (Additive (VQ p G)))
    (hZ:Z⊓Mult3.bT (p:=p) (fun j:Fin s=>u j.val)=⊥)
    (JI:Z⊔Mult3.bT (p:=p) (fun j:Fin s=>u j.val)=⊤)
    (x:Fin (finrank (ZMod p) Z)→Z) (hx:LinearIndependent (ZMod p) x):
    ∃ (d :aO) (X:Fin d.n→G) (r :ℕ→ℕ),d.s=s∧d.n≤ m∧∑ t,d.a t=m∧
      r 0=s+finrank (ZMod p) Z∧r 1=(aZ p s u (gG p s u) 1).r∧aE p u d X r∧
      (∀ j<s,dL d X j=u j)∧
      (∀ l:Fin (finrank (ZMod p) Z),
        ZC (b9 p G (dL d X (s+l.val)))=((x l:Z):Additive (VQ p G)))∧
      (∀ v< (aZ p s u (gG p s u) 1).r,
        dL d X (s+finrank (ZMod p) Z+v)=(aZ p s u (gG p s u) 1).x v):=by
  have qV:IsPGroup p G:=Z8 hG
  obtain ⟨y,hy⟩:∃ y:ℕ→G,∀ l (hl:l<finrank (ZMod p) Z),
      ZC (b9 p G (y l))=((x ⟨l,hl⟩:Z):Additive (VQ p G)):=
    ⟨fun l=>if h:l<finrank (ZMod p) Z then
        oP (ZK ((x ⟨l,h⟩:Z):Additive (VQ p G))) else 1,fun l hl=>by
      dsimp only
      rw[dif_pos hl,zz,ofMul_toMul]⟩
  obtain ⟨wc,aaI⟩:=Z_ qV u jw Z hZ JI (finrank (ZMod p) Z) rfl x hx y hy
  obtain ⟨d,X,r,pO,bY,hsum,kG,gC,hS,acM,aer⟩:=
    DZ hp hG hs u iz hW (j3 s (finrank (ZMod p) Z) u y)
      (fun a ha=>mK ha) (by show s≤ s+_; omega) wc aaI
  have aa5:aZ p s u (j3 s (finrank (ZMod p) Z) u y) 1=aZ p s u (gG p s u) 1:=
    Ly p s u (by omega) (fun a ha=>by rw[mK ha,oH p s u ha]) 0
  refine ⟨d,X,r,pO,bY,hsum,kG,gC.trans (by rw[aa5]),hS,fun j hj=>?_,
    fun l=>?_,fun v hv=>?_⟩
  · rw[acM j (by show j<s+_; omega),mK hj]
  · rw[acM (s+l.val) (by show s+l.val<s+_; have:=l.isLt; omega),tQ]
    exact hy l.val l.isLt
  · have h:=aer v (by rw[aa5]; exact hv)
    rw[aa5]at h
    exact h
end M3tFamily
section M3tFull
variable {p:ℕ}
lemma Dj [Fact p.Prime] (hp:p.Prime) {G:Type} [Group G] [Finite G]
    (hG:IsPGroup p G) {m s:ℕ} (u:Fin s→G) (Z:Submodule (ZMod p) (Additive (VQ p G)))
    (z0:ℕ) (y:ℕ→G)
    (F:{x:Fin (finrank (ZMod p) Z)→Z//LinearIndependent (ZMod p) x}→ bU p m)
    (hF :∀ x,∃ (u':ℕ→G) (d:aO) (X:Fin d.n→G) (r :ℕ→ℕ)
      (hS:aE p u' d X r) (bY:d.n≤ m) (bR:2≤d.s) (hsum:∑ t,d.a t=m),
      hS.lD hp m bY bR hsum=F x∧2< (F x).1.1.val∧s≤aW (F x).1 0∧
      z0+finrank (ZMod p) Z≤aW (F x).1 0∧(∀ j:Fin s,dL d X j.val=u j)∧
      (∀ l:Fin (finrank (ZMod p) Z),
        ZC (b9 p G (dL d X (z0+l.val)))=((x.1 l:Z):Additive (VQ p G)))∧
      ∀ v<aW (F x).1 1,dL d X (aW (F x).1 0+v)=y v):
    Nat.card (ZMod p)^(finrank (ZMod p) Z*(finrank (ZMod p) Z - 1))≤
      ZB (ZF F)*ZB (ZMod p)^(finrank (ZMod p) Z*
        finrank (ZMod p) (Mult3.dV (cD (p:=p) (G:=G)) (Mult3.bT (p:=p) u))):=by
 have:NeZero p:=⟨hp.ne_zero⟩
 have:Finite (VQ p G):=Zl _ cV
 have:Finite (Additive (VQ p G)):=inferInstance
 have:Yv (ZMod p) (Additive (VQ p G)):=inferInstance
 have hpc:=Mult3.Jx (cD (p:=p) (G:=G)) Mult3.BV
   (fun j=>ZC (b9 p G (u j))) Z
 refine hpc.trans (Za _ ?_)
 set R:= fun x:{x:Fin (finrank (ZMod p) Z)→Z//LinearIndependent (ZMod p) x}=>
   Mult3.AH (cD (p:=p) (G:=G)) (fun j=>ZC (b9 p G (u j)))
     (fun l=> (x.1 l:Additive (VQ p G))) with afL
 have hRF:∀ x x',F x =F x'→R x =R x':=by
  intro x x' hxx
  obtain ⟨u1,d1,X1,r1',NR,aeY,aeV,acN,e1,h2a,hsa,hza,l7,hz1,FO⟩:=hF x
  obtain ⟨u2,d2,X2,r2',NV,aez,ae8,abf,e2, -, -, -,vP,hz2,Kz⟩:=hF x'
  rw[hxx]at e1 h2a hsa hza FO
  funext l j
  show cD (p:=p) (G:=G) (ZC (b9 p G (u j))) (x.1 l:Additive (VQ p G))=
    cD (p:=p) (G:=G) (ZC (b9 p G (u j))) (x'.1 l:Additive (VQ p G))
  conv_lhs=>rw[← hz1 l, ← l7 j]
  conv_rhs=>rw[← hz2 l, ← vP j]
  revert e1 e2 h2a hsa hza FO Kz
  generalize F x'=q
  obtain ⟨D,B,C⟩:=q
  intro e1 h2a hsa hza FO e2 Kz
  have jN:2<D.1.val:=h2a
  have afQ:s≤aW D 0:=hsa
  have afM:z0+finrank (ZMod p) Z≤aW D 0:=hza
  exact Bd hp hG NR NV aeY aeV acN aez ae8 abf
    (D:=D) (B₁:=B) (B₂:=B) (C:=C) e1 e2 jN
    (fun v hv=> (FO v hv).trans (Kz v hv).symm) (by have:=j.isLt; omega)
    (by have:=l.isLt; omega)
 let g:ZF F→ZF R:= fun yy=> ⟨R (XT yy.2),_,rfl⟩
 have hg:Zu g:=by
  rintro ⟨_,x,rfl⟩
  refine ⟨⟨F x,x,rfl⟩,Zn ?_⟩
  exact hRF _ _ (Yo (⟨x,rfl⟩:∃ x',F x'=F x))
 exact YV g hg
def Qw {m:ℕ} (hp:p.Prime) (T:Set FiniteGrp.{0}) (s k:ℕ):Set (bU p m):=
  {y | y.1.2.1.val=s∧∃ h2:2<y.1.1.val,y.2∈adK hp T y.1 h2 k}
lemma Kd {m:ℕ} [Fact p.Prime] (hp:p.Prime) (T:Set FiniteGrp.{0})
    {G:FiniteGrp.{0}} (hGT:G∈T) (hG:ZB G=p^m) {s:ℕ} (hs:2≤ s)
    (kZ:b8 G=s) (u:ℕ→G) (iz:cW (pN p G) u s)
    (hW:d7 (pN p G) u s=lcs G 1)
    (jw:∀ k<s,u k∉ZA (u '' ZI k)⊔bZ p G)
    (Z:Submodule (ZMod p) (Additive (VQ p G)))
    (hZ:Z⊓Mult3.bT (p:=p) (fun j:Fin s=>u j.val)=⊥)
    (JI:Z⊔Mult3.bT (p:=p) (fun j:Fin s=>u j.val)=⊤)
    (h3:∀ y:bU p m,dW hp m G y→2<y.1.1.val):
    ∃ P : Set (bU p m),P⊆Qw hp T s (finrank (ZMod p) (Mult3.dV
        (cD (p:=p) (G:=G)) (Mult3.bT (p:=p) (fun j:Fin s=>u j.val))))∧
      (∀ y∈P,dW hp m G y)∧
      p ^ (finrank (ZMod p) Z*(finrank (ZMod p) Z - 1))≤P.ncard*
        p ^(finrank (ZMod p) Z*finrank (ZMod p) (Mult3.dV (cD (p:=p) (G:=G))
          (Mult3.bT (p:=p) (fun j:Fin s=>u j.val)))):=by
  have qV:IsPGroup p G:=Z8 hG
  choose d X r pO bY hsum kG gC hS hc hz hw using
    fun x:{x:Fin (finrank (ZMod p) Z)→Z//LinearIndependent (ZMod p) x}=>
      Kp hp hG hs u iz hW jw Z hZ JI x.1 x.2
  have bR:∀ x,2≤(d x).s:= fun x =>by rw[pO x]; exact hs
  obtain ⟨F,hF⟩:∃ F:{x:Fin (finrank (ZMod p) Z)→Z//LinearIndependent (ZMod p) x}→
      bU p m,∀ x,F x =(hS x).lD hp m (bY x) (bR x) (hsum x):=⟨_,fun x =>rfl⟩
  have sw:∀ x,dW hp m G (F x):=
    fun x => ⟨u,d x,X x,r x,hS x,bY x,bR x,hsum x,(hF x).symm⟩
  have he:∀ x,(hS x).lD hp m (bY x) (bR x) (hsum x)=
      ⟨(F x).1,((F x).2.1,(F x).2.2)⟩:= fun x => (hF x).symm
  refine ⟨ZF F,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    have h2:=h3 _ (sw x)
    obtain ⟨-,c2, -⟩:=(hS x).k8 hp (bY x) (bR x) (hsum x) (he x)
    have cO:=(hS x).LJ hp T hGT qV (bY x) (bR x) (hsum x) (he x) h2
      (kZ.trans ((pO x).symm.trans c2))
    have LY:(F x).1.2.1.val=s:= c2.symm.trans (pO x)
    rw[pO x]at cO
    exact ⟨LY,h2,cO⟩
  · rintro _ ⟨x,rfl⟩
    exact sw x
  · have abl:=Dj hp qV (fun j:Fin s=>u j.val) Z s
      (aZ p s u (gG p s u) 1).x F (fun x =>by
        have h2:=h3 _ (sw x)
        obtain ⟨c1, -,c3, -⟩:=(hS x).k8 hp (bY x) (bR x) (hsum x) (he x)
        have hf0:aW (F x).1 0=s+finrank (ZMod p) Z:=
          (c3 0 (by rw[c1]; omega)).symm.trans (kG x)
        have hf1:aW (F x).1 1=(aZ p s u (gG p s u) 1).r :=
          (c3 1 (by rw[c1]; omega)).symm.trans (gC x)
        refine ⟨u,d x,X x,r x,hS x,bY x,bR x,hsum x,(hF x).symm,h2,?_,?_,
          fun j=>hc x j.val j.isLt,hz x,fun v hv=>?_⟩
        · rw[hf0]
          omega
        · rw[hf0]
        · rw[hf0]
          rw[hf1]at hv
          exact hw x v hv)
    rw[Xf,WB]at abl
    exact abl
end M3tFull
end OMA.SimsLite
namespace OMA.SimsLite
open scoped commutatorElement
open Module
section M3CloseA
abbrev Ac:mD:= fun m k G x =>
  dW ZM m G x∧x∈Qw ZM W5 (b8 G) k
lemma Bq [Fact (Xi 2)] {G:Type} [Group G] {a b:ℕ} (v:Fin a→G)
    (w:Fin b→G)
    (h:ZA (ZF v)≤ZA (ZF w)⊔bZ 2 G):
    Mult3.bT (p:=2) v≤Mult3.bT (p:=2) w:=by
 have cT:ZA (ZF w)⊔bZ 2 G≤
     Alt2.aax (p:=2) (Mult3.bT (p:=2) w):=by
  refine sup_le ?_ ?_
  · rw[ZE]
    rintro _ ⟨i,rfl⟩
    exact Z3 ⟨i,rfl⟩
  · intro g hg
    have h1:b9 2 G g=1:=by
     rw[← Zm,Bc]
     exact hg
    show ZC (b9 2 G g)∈Mult3.bT (p:=2) w
    rw[h1,ofMul_one]
    exact XV _
 refine YJ.2 ?_
 rintro _ ⟨i,rfl⟩
 exact cT (h (ZD ⟨i,rfl⟩))
lemma abS (z:ℕ):z^2≤z*(z - 1)+z:=by
 rcases z with _ | n
 · simp
 · rw[XO]
   nlinarith
lemma JJ (n:ℕ):n+1≤2^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
   rw[Xq]
   omega
lemma QZ:K7 Ac:=by
 refine ⟨1,fun m r1 r2 s m2 m3 r3 k G hG=>?_⟩
 have:Fact (Xi 2):=⟨ZM⟩
 have hGc:=lM hG
 obtain ⟨cZ,h3n, -,gC, -,QF, -⟩:=(ju G).mp hGc
 have hm:=t9 hGc
 refine ⟨fun x hx => ⟨hx.1,hx.2.1.trans QF⟩,?_⟩
 obtain ⟨-,H,hH,FU,hK, -⟩:=hG
 have hP:IsPGroup 2 G:=Z8 cZ
 obtain ⟨u0,hu0⟩:=Mult3.sI H FU
 have dC:lcs G 1≤⁅ZA (ZF u0),ZA (ZF u0)⁆⊔
     lcs G 2:=by
  rw[hu0]
  exact hH.le
 have uL:=Mult3.o_ hP u0
 rw[hu0,gC]at uL
 have heq:2^k*ZB G=2^finrank (ZMod 2)
     (Mult3.dV (cD (p:=2) (G:=G)) (Mult3.bT (p:=2) u0))*ZB G:=
   hK.symm.trans uL
 have hkk:=Zj (UE 2) (YF XJ heq)
 have w8:lcs G 1≠⊥:= fun h=>
   h3n (le_bot_iff.mp ((a9 (D:=G) (by norm_num:1≤2)).trans h.le))
 have bR:2≤ s:=by
  have:=(FL ZM cZ w8).1
  omega
 have Qc:lcs G 1≤⁅ZA (Cv u0 '' ZI s),
     ZA (Cv u0 '' ZI s)⁆⊔pN 2 G:=by
  rw[← wn]
  exact dC.trans (UO (dQ 2) _)
 obtain ⟨u, -,iz,hW,jw,o3, -⟩:=Md ZM cZ (pN 2 G)
   (bZ 2 G) (dQ 2) (j9 2) (dD 2 0) (f8 2)
   (fun g y hy=>b7 (pD 2 hy g)) s (Cv u0) Qc
   (fun t ht v _=>O8 ZM cZ (by rw[QF]; exact ht) v)
 have wY:ZF (fun j:Fin s=>u j.val)=u '' ZI s:=by
   ext w
   constructor
   · rintro ⟨j,rfl⟩
     exact ⟨j.val,j.isLt,rfl⟩
   · rintro ⟨i,hi,rfl⟩
     exact ⟨⟨i,hi⟩,rfl⟩
 have e1:ZA (ZF (fun j:Fin s=>u j.val))⊔bZ 2 G=
     ZA (ZF u0)⊔bZ 2 G:=by
   rw[wY,wn]
   exact o3
 have hU:Mult3.bT (p:=2) (fun j:Fin s=>u j.val)=Mult3.bT (p:=2) u0:=
   le_antisymm (Bq _ _ (Wq.trans e1.le))
     (Bq _ _ (Wq.trans e1.ge))
 have BL:=(Mult3.jq (p:=2) hP u0 dC QF.symm).2
 have:Finite (VQ 2 G):=Zl _ cV
 have:Yv (ZMod 2) (Additive (VQ 2 G)):=inferInstance
 obtain ⟨Z,hZ⟩:=Wm
   (Mult3.bT (p:=2) (fun j:Fin s=>u j.val))
 have hfr :finrank (ZMod 2) (Additive (VQ 2 G))=ZP G:=
   Zj (UE 2)
     ((jh (p:=2) (bZ 2 G)).symm.trans (z9 hP))
 have hZd:=Yp Z
   (Mult3.bT (p:=2) (fun j:Fin s=>u j.val))
 rw[hZ.symm.inf_eq_bot,hZ.symm.sup_eq_top,finrank_bot,TV,hU,BL]at hZd
 have hz:finrank (ZMod 2) Z=r1 - s:=by omega
 have h3:∀ y:bU 2 m,dW ZM m G y→2<y.1.1.val:=by
  rintro ⟨D,B,C⟩ hy
  have:=(yA hGc hy).1
  show 2<D.1.val
  omega
 obtain ⟨P,hPE,hPc,hPA⟩:=Kd ZM W5 (PZ G) cZ
   bR QF u iz hW jw Z hZ.symm.inf_eq_bot hZ.symm.sup_eq_top h3
 rw[hU, ← hkk]at hPE hPA
 rw[hz]at hPA
 have hPn:P.ncard≤{x:bU 2 m | Ac m k G x}.ncard:=
   YW (fun y hy=> ⟨hPc y hy,by rw[QF]; exact hPE hy⟩) (Zr _)
 calc 2 ^((r1 - s)^2)≤2^((r1 - s)*(r1 - s - 1)+(r1 - s)):=
       Zk (by norm_num) (abS _)
   _=2^((r1 - s)*(r1 - s - 1))*2^(r1 - s):=XI _ _ _
   _≤P.ncard*2^((r1 - s)*k)*2^(r1 - s):=Za _ hPA
   _ ≤ {x:bU 2 m | Ac m k G x}.ncard*2^((r1 - s)*k)*2^m:=
       Zt (Za _ hPn) (Zk (by norm_num) (by omega))
   _=_:=by rw[Ws,XI,UB]
lemma aaa:KZ Ac:=by
 refine ⟨2,fun m r1 r2 s m2 m3 r3 k D hL B=>?_⟩
 classical
 have:Fact (Xi 2):=⟨ZM⟩
 set X:=nI Ac m r1 r2 s m2 m3 r3 k D B with hX
 rcases X.eq_empty_or_nonempty with hE | ⟨C0,G0,hG0, -⟩
 · refine ⟨fun _=> ∅,by rw[hE]; exact Set.empty_subset _,fun β _=>?_⟩
   rw[Y8,Pa]
   exact Z5 _
 have hm:=t9 (lM hG0)
 obtain ⟨-, -, -, -, -,Qv, -⟩:=JL acX ⟨G0,lM hG0⟩
 obtain ⟨h2,h3,hs,gC,qP,bR,NG⟩:=hL
 obtain ⟨β0,hβ0,B8⟩:=W3 (gW s m2 m3)
   (fun β=>gO r1 r2 s m2 m3 β) Qv
 have:Finite (Submodule (ZMod 2) (Fin (aF D (aP h2))→ZMod 2)):=
   Ci (F:=ZMod 2)
 set Gr :Set (Submodule (ZMod 2) (Fin (aF D (aP h2))→ZMod 2)):=
   {K | finrank (ZMod 2) K=k∧
     ∀ w∈K,(∀ t:Fin (aF D (aP h2)),D.2.1.val≤t.val→w t=0)→w=0} with hGr
 set IK:=(Zr Gr).toFinset with hIK
 have gX:X⊆ ⋃ K∈IK,e7 ZM W5 D h2 B K:=by
  intro C hC
  obtain ⟨G, -, -,hE⟩:=hC
  obtain ⟨-,jN,cO⟩:=hE
  obtain ⟨-,K,hKk,hK,hCK⟩:= cO
  exact U6.2 ⟨K,(Zr _).mem_toFinset.2 ⟨hKk,hK⟩,hCK⟩
 have hb:∀ K∈IK,(e7 ZM W5 D h2 B K).ncard*
     2^(s*k*r2)≤∑ β∈gW s m2 m3,gO r1 r2 s m2 m3 β:=by
  intro K hK
  obtain ⟨hKk,hK'⟩:=(Zr _).mem_toFinset.1 hK
  have hR:=xP ZM W5 D h2 h3 B K hK'
  rw[hKk]at hR
  generalize (e7 ZM W5 D h2 B K).ncard=n at hR⊢
  rw[bR,NG,gC,qP,hs]at hR
  refine hR.trans (VG ?_)
  rw[S6]
  rfl
 have acd:IK.card≤2^aF D (aP h2)*2^(k*(aF D (aP h2) - k)):=by
  have h:=Alt2.Cc (F:=ZMod 2) (n:=aF D (aP h2)) k
  rw[Xf]at h
  calc IK.card=Gr.ncard:=(Yy Gr (Zr Gr)).symm
    _≤_:=YW (fun K hK=>hK.1) (Zr _)
    _≤_:=h
 have ael:IK.card≤2^r1*2^(k*(r1 - k)):=by
  generalize IK.card= c at acd⊢
  rw[gC]at acd
  exact acd
 have hA:∑ β∈gW s m2 m3,gO r1 r2 s m2 m3 β≤
     (m+1)*gO r1 r2 s m2 m3 β0:=by
  refine (Finset.sum_le_card_nsmul _ _ _ B8).trans ?_
  rw[smul_eq_mul]
  refine Za _ ((x7 s m2 m3).trans ?_)
  omega
 have hXb :X.ncard*2^(s*k*r2)≤
     gO r1 r2 s m2 m3 β0*2^(k*(r1 - k)+2*m):=by
  calc X.ncard*2^(s*k*r2)
      ≤ (∑ K∈IK,(e7 ZM W5 D h2 B K).ncard)*
          2^(s*k*r2):=
        Za _ ((YW gX (Zr _)).trans
          (BW IK _))
    _ ≤ ∑ _K∈IK,∑ β∈gW s m2 m3,gO r1 r2 s m2 m3 β:=by
        rw[S6]
        exact YS hb
    _ ≤ (2^r1*2^(k*(r1 - k)))*((m+1)*gO r1 r2 s m2 m3 β0):=by
        rw[XB,smul_eq_mul]
        exact Zt ael hA
    _ ≤ (2 ^m*2^(k*(r1 - k)))*(2^m*gO r1 r2 s m2 m3 β0):=
        Zt (Za _ (Zk (by norm_num) (by omega)))
          (Za _ (JJ m))
    _=_:=by rw[XI,two_mul,XI]; ring
 refine ⟨fun β=>if β=β0 then X else ∅,fun C hC=>?_,fun β _=>?_⟩
 · refine U6.2 ⟨β0,hβ0,?_⟩
   show C∈(if β0=β0 then X else ∅)
   rw[if_pos rfl]
   exact hC
 · show (if β=β0 then X else ∅).ncard*_≤_
   split_ifs with hβ
   · subst hβ
     exact hXb
   · rw[Y8,Pa]
     exact Z5 _
end M3CloseA
section M3CloseAH2
open CategoryTheory
lemma m3cA_H2:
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
      Real.logb 2 ((Y6 (isIsomorphicSetoid FiniteGrp.{0}) '' S).ncard:ℝ)≤
        C*(m:ℝ)*((Yf 2 m:ℝ)+1)+
        ((r1*m2+(r1 - 1)*(s1 - r1)+(r2*m3+(r2 - 1)*(m2 - m3 - r2))+
          (r3 - 1)*(m3 - r3):ℕ):ℝ)+
        (((r1.choose 2:ℝ) - r2)*m2+
          (b2:ℝ)*((s:ℝ)*((r2:ℝ)+m3 - b2+1) - ((r1 - s).choose 2:ℝ))) -
        ((r1 - s:ℕ):ℝ)^2+(k:ℝ)*(2*(r1:ℝ) - s - k - (s:ℝ)*r2):=
  M4 Ac aaa QZ
end M3CloseAH2
end OMA.SimsLite
theorem OMA.solution:OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1.H2:= OMA.SimsLite.m3cA_H2
