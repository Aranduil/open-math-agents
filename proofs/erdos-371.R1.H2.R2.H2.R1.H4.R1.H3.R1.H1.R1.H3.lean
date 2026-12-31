import OMAReductions.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1
/-!
改编自 OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15 的 JD。
使用截范数采样、行矩界和算术核的逼近。
-/
namespace OAI
namespace JD
open ArithmeticFunction Finset
noncomputable def xbU (z:ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if Squarefree n then z^cardFactors n else 0,by simp⟩
noncomputable def xaY (E:Finset ℕ) (z:ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if n=0 then 0 else
    if n.primeFactors ⊆ E then (-z)^cardFactors n else 0,by simp⟩
@[simp] theorem xpF (E:Finset ℕ) (z:ℝ) :
    xaY E z 1=1:=by simp [xaY]
theorem xpD (E:Finset ℕ) (z:ℝ) :
    (xaY E z).IsMultiplicative:=by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨xpF E z,fun {m n} hm hn _ => ?_⟩
  simp only [xaY,coe_mk,hm,hn,mul_ne_zero hm hn,
    ↓reduceIte,Nat.primeFactors_mul hm hn,union_subset_iff,
    cardFactors_mul hm hn,pow_add,ite_zero_mul_ite_zero]
noncomputable def xaX (E:Finset ℕ) (z:ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if Disjoint n.primeFactors E then xbU z n else 0,by simp⟩
theorem xpG (E:Finset ℕ) (z:ℝ) {p k:ℕ}
    (hp:p.Prime) (hk:k ≠ 0) :
    xaY E z (p^k)=if p ∈ E then (-z)^k else 0:=by
  rw [xaY,coe_mk,if_neg (pow_ne_zero k hp.ne_zero),
    Nat.primeFactors_pow p hk,hp.primeFactors]
  simp [cardFactors_apply_prime_pow hp]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xpT (z Y:ℝ):ℝ:=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊,xbU z n
noncomputable def xaL (z:ℝ):ℝ:=
  (∏' p : {p:ℕ // p.Prime},
    (1+z/(p.val:ℝ))*(1 - 1/(p.val:ℝ))^z)/Real.Gamma z
namespace PI
def xqE:Prop:=
  ∀ z:ℝ,z=1/4 ∨ z=1/2 →
    ∃ c:ℕ → ℝ,c 0=xaL z ∧ 0 < c 0 ∧
      ∀ H:ℕ,∃ C:ℝ,0≤C ∧ ∀ Y:ℝ,3≤Y →
        |xpT z Y -
          Y * ∑ j ∈ range (H+1),c j*(Real.log Y)^(z - 1 - j)| ≤
            C*Y*(Real.log Y)^(z - 2 - H)
def xao:Prop:=
  ∃ M C:ℝ,0≤C ∧ ∀ x:ℝ,2≤x →
    |(∑ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ)) -
      Real.log (Real.log x) - M| ≤ C/Real.log x
def xaM:Prop:=
  Tendsto (fun x:ℝ => Real.log x *
    ∏ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime,(1 - 1/(p:ℝ)))
    atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant)))
end PI
end JD
end OAI

namespace OAI
namespace JD
open Filter Asymptotics
open scoped Topology
noncomputable def xdL:ℝ:=(1 - Real.log 2)/2
noncomputable def xaF (τ:ℝ):ℝ:=xdL+τ*Real.log 2
noncomputable def xbm:ℝ:=1/1000
theorem xqt:0 < xdL:=by
  have h:=Real.log_two_lt_d9
  unfold xdL
  linarith
theorem xhR:Monotone xaF:=by
  intro a b hab
  unfold xaF
  have hmul:=mul_le_mul_of_nonneg_right hab
    (Real.log_nonneg (show (1:ℝ)≤2 by norm_num))
  linarith
theorem xot :
    2*xaF xbm < (32/100:ℝ) ∧
      (7/100:ℝ) < 1 - 6*xaF xbm ∧
      (229/1000:ℝ) < 1 - 5*xaF xbm:=by
  have hlo:=Real.log_two_gt_d9
  have hhi:=Real.log_two_lt_d9
  unfold xaF xdL xbm
  constructor
  · linarith
  constructor <;> linarith
theorem xqu {τ:ℝ} (hτ:τ≤xbm) :
    2*xaF τ < (32/100:ℝ) ∧
      (7/100:ℝ) < 1 - 6*xaF τ ∧
      (229/1000:ℝ) < 1 - 5*xaF τ:=by
  have hm:=xhR hτ
  obtain ⟨h₂,h₆,h₅⟩:=xot
  constructor
  · linarith
  constructor <;> linarith
theorem xmW {a b:ℝ} (hab:a < b) :
    (fun B:ℝ => B^a*Real.log B) =o[atTop] (fun B => B^b):=by
  have h:=(isLittleO_log_rpow_atTop (sub_pos.mpr hab)).mul_isBigO
    (isBigO_refl (fun B:ℝ => B^a) atTop)
  apply h.congr'
  · exact Eventually.of_forall (fun B => mul_comm _ _)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
    rw [← Real.rpow_add hB]
    congr 1
    ring
theorem xmV {a b:ℝ} (hab:a < b) :
    Tendsto (fun B:ℝ => (B^a*Real.log B)/B^b)
      atTop (𝓝 0):=
  (xmW hab).tendsto_div_nhds_zero
theorem xkT {a b c:ℝ}
    (hab:a < b) (hb:0 < b) (hc:0 < c) (C:ℝ) :
    Tendsto (fun B:ℝ => Real.exp (C*(B^a*Real.log B) - c*B^b))
      atTop (𝓝 0):=by
  have hquot:Tendsto (fun B:ℝ => C*((B^a*Real.log B)/B^b) - c)
      atTop (𝓝 (-c)):=by
    simpa using ((xmV hab).const_mul C).sub_const c
  have hexponent:=hquot.neg_mul_atTop (by linarith) (tendsto_rpow_atTop hb)
  have heq:(fun B:ℝ => (C*((B^a*Real.log B)/B^b) - c)*B^b)
      =ᶠ[atTop] (fun B => C*(B^a*Real.log B) - c*B^b):=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
    have hpow:=(Real.rpow_pos_of_pos hB b).ne'
    field_simp
  exact Real.tendsto_exp_atBot.comp (hexponent.congr' heq)
theorem xoB {c:ℝ} (hc:0 < c) (C:ℝ) :
    Tendsto (fun B:ℝ => Real.exp
      (C*(B^(14/100:ℝ)*Real.log B) - c*B^(18/100:ℝ)))
      atTop (𝓝 0):=
  xkT (by norm_num) (by norm_num) hc C
theorem xdn {a b:ℝ} (hab:a < b) :
    Tendsto (fun B:ℝ => B^a/B^b) atTop (𝓝 0):=by
  have h:=tendsto_rpow_neg_atTop (sub_pos.mpr hab)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
  rw [← Real.rpow_sub hB]
  congr 1
  ring
theorem xhd {k:ℕ} (hk:k < 1000) :
    Tendsto (fun B:ℝ => B^k/B^(1000:ℕ)) atTop (𝓝 0):=by
  have h:(k:ℝ) < (1000:ℝ):=by exact_mod_cast hk
  have hlim:=xdn h
  change Tendsto (fun B:ℝ => B^(k:ℝ)/B^((1000:ℕ):ℝ))
    atTop (𝓝 0) at hlim
  simpa only [Real.rpow_natCast] using hlim
theorem xgY (r:ℝ) {s:ℝ} (hs:0 < s) :
    Tendsto (fun B:ℝ => (Real.log B)^r/B^s) atTop (𝓝 0):=
  (isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology BigOperators
noncomputable def xaP (N y:ℝ):Finset ℕ:=
  (Nat.primesLE ⌊N⌋₊).filter (fun p => y < (p:ℝ))
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xbI (x:ℝ):ℝ:=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊,1/(p:ℝ)
theorem xdE (N:ℕ) :
    Nat.primesLE N=(Icc 2 N).filter Nat.Prime:=by
  apply Finset.ext
  intro p
  simp only [Nat.mem_primesLE,mem_filter,mem_Icc]
  constructor
  · rintro ⟨hle,hp⟩
    exact ⟨⟨hp.two_le,hle⟩,hp⟩
  · rintro ⟨⟨_,hle⟩,hp⟩
    exact ⟨hle,hp⟩
theorem xmt {N y:ℝ} (hy:0≤y) :
    xaP N y=Nat.primesLE ⌊N⌋₊ \ Nat.primesLE ⌊y⌋₊:=by
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff]
  simp only [xaP,Finset.mem_filter,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpN,hp⟩,hpy⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    rintro ⟨hpy',_⟩
    exact (not_le_of_gt hpy) ((Nat.le_floor_iff hy).mp hpy')
  · rintro ⟨⟨hpN,hp⟩,hnot⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    by_contra h
    exact hnot ⟨Nat.le_floor (le_of_not_gt h),hp⟩
theorem xmu {N y:ℝ} (hy:0≤y) (hyN:y≤N) :
    (∑ p ∈ xaP N y,1/(p:ℝ))=xbI N - xbI y:=by
  have hsub:Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊N⌋₊:=by
    intro p hp
    obtain ⟨hpy,hp⟩:=Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpy.trans (Nat.floor_mono hyN),hp⟩
  rw [xmt hy]
  exact eq_sub_of_add_eq (sum_sdiff hsub)
namespace PI
end PI
end JD
end OAI

namespace OAI
namespace JD
open scoped BigOperators
noncomputable def xaf {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (S:Finset α):ℝ:=
  (∏ p ∈ S,q p) * ∏ p ∈ P \ S,(1 - q p)
theorem xcT {α:Type*} [DecidableEq α]
    {P S:Finset α} {q:α → ℝ} (hS:S ⊆ P)
    (hq : ∀ p ∈ P,0≤q p ∧ q p≤1) :
    0≤xaf P q S:=by
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun p hp => (hq p (hS hp)).1)
  · exact Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hq p
      (Finset.mem_sdiff.mp hp).1).2)
theorem xdv {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) :
    ∑ S ∈ P.powerset,xaf P q S=1:=by
  simp only [xaf]
  rw [← Finset.prod_add]
  simp
theorem xej {α:Type*} [DecidableEq α]
    (P:Finset α) (q v:α → ℝ) :
    ∑ S ∈ P.powerset,xaf P q S*(∏ p ∈ S,v p) =
      ∏ p ∈ P,(1 - q p+q p*v p):=by
  calc
    _ = ∑ S ∈ P.powerset,
        (∏ p ∈ S,q p*v p) * ∏ p ∈ P \ S,(1 - q p):=by
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.prod_mul_distrib]
      unfold xaf
      ring
    _ = _:=by rw [← Finset.prod_add]; congr 1; ext p; ring
theorem xfq {P:Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    {S T:Finset ℕ} (hS:S ⊆ P) (hT:T ⊆ P)
    (heq:(∏ p ∈ S,p) = ∏ p ∈ T,p):S=T:=by
  have hSF:=Nat.primeFactors_prod (fun p hp => hP p (hS hp))
  have hTF:=Nat.primeFactors_prod (fun p hp => hP p (hT hp))
  rw [← hSF,← hTF,heq]
noncomputable def xcs (P:Finset ℕ) (z:ℝ) (n:ℕ):ℝ:=
  ∑ S ∈ P.powerset,if (∏ p ∈ S,p)=n then
    xaf P (fun p => z/p) S else 0
theorem xnj {P S:Finset ℕ} (z:ℝ)
    (hP : ∀ p ∈ P,p.Prime) (hS:S ⊆ P) :
    xcs P z (∏ p ∈ S,p) =
      xaf P (fun p => z/p) S:=by
  classical
  unfold xcs
  rw [Finset.sum_eq_single S]
  · simp
  · intro T hT hTS
    have hne:(∏ p ∈ T,p) ≠ ∏ p ∈ S,p:=
      fun heq => hTS (xfq hP (Finset.mem_powerset.mp hT) hS heq)
    simp [hne]
  · intro hn
    exact False.elim (hn (Finset.mem_powerset.mpr hS))
theorem xnk {P:Finset ℕ} (z:ℝ) (n:ℕ)
    (hn:n ∉ P.powerset.image (fun S => ∏ p ∈ S,p)) :
    xcs P z n=0:=by
  classical
  apply Finset.sum_eq_zero
  intro S hS
  have hne:(∏ p ∈ S,p) ≠ n:=fun heq =>
    hn (Finset.mem_image.mpr ⟨S,hS,heq⟩)
  simp [hne]
theorem xlf {α:Type*} [DecidableEq α]
    {S T:Finset α} (hT:T ⊆ S) (L R:ℝ) (hR:0≤R) :
    (L*Real.sqrt R*(1/2:ℝ)^T.card) *
        (Real.sqrt R*(1/2:ℝ)^(S \ T).card) =
      L*R*(1/2:ℝ)^S.card:=by
  calc
    _=L*(Real.sqrt R*Real.sqrt R) *
        ((1/2:ℝ)^T.card*(1/2:ℝ)^(S \ T).card):=by ring
    _ = _:=by
      rw [Real.mul_self_sqrt hR,← pow_add,add_comm T.card,
        Finset.card_sdiff_add_card_eq_card hT]
end JD
end OAI

namespace OAI
namespace JD
open scoped BigOperators
noncomputable def xaR {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (S:Finset α):ℝ:=
  (if S = ∅ then 1 - ∑ i ∈ P,q i else 0) +
    ∑ i ∈ P,if S = {i} then q i else 0
private theorem xhL {α:Type*} [DecidableEq α]
    (P:Finset α) (w:α → ℝ) :
    (∑ S ∈ P.powerset,∑ i ∈ P,if S = {i} then w i else 0) = ∑ i ∈ P,w i:=by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_powerset,Finset.singleton_subset_iff,hi]
@[simp] theorem xjz {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) :
    xaR P q ∅ = 1 - ∑ i ∈ P,q i:=by
  simp [xaR]
theorem xjB {α:Type*} [DecidableEq α]
    {P:Finset α} (q:α → ℝ) {i:α} (hi:i ∈ P) :
    xaR P q {i} = q i:=by
  classical
  simp [xaR,Finset.singleton_inj,hi]
theorem xfY {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) :
    ∑ S ∈ P.powerset,xaR P q S=1:=by
  classical
  unfold xaR
  rw [Finset.sum_add_distrib,xhL]
  simp
theorem xjA {α:Type*} [DecidableEq α]
    {P S:Finset α} {q:α → ℝ} (hq : ∀ i ∈ P,0≤q i)
    (hsum : ∑ i ∈ P,q i≤1):0≤xaR P q S:=by
  unfold xaR
  apply add_nonneg
  · split_ifs <;> linarith
  · exact Finset.sum_nonneg (fun i hi => by split_ifs <;> simp_all)
private theorem xgd {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (hq : ∀ i ∈ P,0≤q i ∧ q i≤1) :
    1 - ∑ i ∈ P,q i ≤ ∏ i ∈ P,(1 - q i):=by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert i P hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have hqi:=hq i (Finset.mem_insert_self _ _)
    have hqP : ∀ j ∈ P,0≤q j ∧ q j≤1:=fun j hj => hq j (Finset.mem_insert_of_mem hj)
    have hmul:=mul_le_mul_of_nonneg_left (ih hqP) (sub_nonneg.mpr hqi.2)
    have hsum0:0 ≤ ∑ j ∈ P,q j:=Finset.sum_nonneg (fun j hj => (hqP j hj).1)
    nlinarith
private theorem xiq {α:Type*} [DecidableEq α]
    {P:Finset α} {q:α → ℝ} (hq : ∀ i ∈ P,0≤q i ∧ q i≤1)
    {i:α} (hi:i ∈ P):xaf P q {i} ≤ q i:=by
  have hp:(∏ j ∈ P \ {i},(1 - q j))≤1:=by
    apply Finset.prod_le_one
    · intro j hj
      exact sub_nonneg.mpr (hq j (Finset.mem_sdiff.mp hj).1).2
    · intro j hj
      linarith [(hq j (Finset.mem_sdiff.mp hj).1).1]
  simpa [xaf] using mul_le_mul_of_nonneg_left hp (hq i hi).1
private theorem xoO {α:Type*} [DecidableEq α]
    {P:Finset α} {q:α → ℝ} (hq : ∀ i ∈ P,0≤q i ∧ q i≤1)
    {i:α} (hi:i ∈ P) :
    q i - xaf P q {i} ≤ q i*(∑ j ∈ P,q j):=by
  have hqsub : ∀ j ∈ P \ {i},0≤q j ∧ q j≤1:=
    fun j hj => hq j (Finset.mem_sdiff.mp hj).1
  have hprod:=xgd (P \ {i}) q hqsub
  have hsum:(∑ j ∈ P \ {i},q j) ≤ ∑ j ∈ P,q j:=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun j hj _ => (hq j hj).1)
  have hmul:=mul_le_mul_of_nonneg_left hprod (hq i hi).1
  have hmul':=mul_le_mul_of_nonneg_left hsum (hq i hi).1
  simp only [xaf,Finset.prod_singleton] at *
  nlinarith
theorem xjC {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (hq : ∀ i ∈ P,0≤q i ∧ q i≤1) :
    (∑ S ∈ P.powerset,|xaR P q S - xaf P q S|) =
      2 * ∑ i ∈ P,(q i - xaf P q {i}):=by
  classical
  have hpoint (S:Finset α) (hS:S ∈ P.powerset) :
      |xaR P q S - xaf P q S| =
      2*(∑ i ∈ P,if S = {i} then q i - xaf P q {i} else 0) -
        (xaR P q S - xaf P q S):=by
    by_cases hS0:S = ∅
    · subst S
      have he:=xgd P q hq
      simp only [xjz,xaf,Finset.prod_empty,
        Finset.sdiff_empty,one_mul] at *
      rw [abs_of_nonpos (by linarith)]
      simp
    · by_cases hs : ∃ i ∈ P,S = {i}
      · obtain ⟨i,hi,rfl⟩:=hs
        rw [xjB q hi,
          abs_of_nonneg (sub_nonneg.mpr (xiq hq hi))]
        simp only [Finset.singleton_inj]
        simp [hi]
        ring
      · have hne (i:α) (hi:i ∈ P):S ≠ {i}:=fun heq => hs ⟨i,hi,heq⟩
        have hcat:xaR P q S=0:=by
          simp only [xaR,if_neg hS0,zero_add]
          exact Finset.sum_eq_zero (fun i hi => by simp [hne i hi])
        have hd:(∑ i ∈ P,if S = {i} then q i - xaf P q {i} else 0)=0:=
          Finset.sum_eq_zero (fun i hi => by simp [hne i hi])
        rw [hcat,hd,zero_sub,abs_neg,
          abs_of_nonneg (xcT (Finset.mem_powerset.mp hS) hq)]
        ring
  calc
    _ = ∑ S ∈ P.powerset,
        (2*(∑ i ∈ P,if S = {i} then q i - xaf P q {i} else 0) -
          (xaR P q S - xaf P q S)):=
      Finset.sum_congr rfl hpoint
    _ = _:=by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,xhL]
      simp only [Finset.sum_sub_distrib,xfY,xdv]
      ring
theorem xjD {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (hq : ∀ i ∈ P,0≤q i ∧ q i≤1) :
    (∑ S ∈ P.powerset,|xaR P q S - xaf P q S|) ≤
      2*(∑ i ∈ P,q i)^2:=by
  rw [xjC P q hq]
  have h:=Finset.sum_le_sum (s:=P) (fun i hi => xoO hq hi)
  rw [← Finset.sum_mul] at h
  nlinarith
end JD
end OAI

namespace OAI
namespace JD
open scoped BigOperators
noncomputable def xak {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    (a : ∀ i,Ω i → ℝ) (x : ∀ i,Ω i):ℝ:=∏ i,a i (x i)
theorem xgz {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    (a : ∀ i,Ω i → ℝ) (ha : ∀ i x,0≤a i x) (x : ∀ i,Ω i) :
    0≤xak a x:=
  Finset.prod_nonneg (fun i _ => ha i (x i))
theorem xfi {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    [∀ i,Fintype (Ω i)] (a : ∀ i,Ω i → ℝ)
    (ha : ∀ i,∑ x,a i x=1) : ∑ x,xak a x=1:=by
  classical
  unfold xak
  rw [← Fintype.prod_sum]
  simp only [ha,Finset.prod_const_one]
private theorem xlq {ι:Type*} [Fintype ι] [DecidableEq ι]
    {Ω:ι → Type*} [∀ i,Fintype (Ω i)]
    (a b : ∀ i,Ω i → ℝ) (i:ι)
    (ha : ∀ j x,0≤a j x) (ha1 : ∀ j,∑ x,a j x=1)
    (hab : ∀ j,j ≠ i → ∀ x,a j x=b j x) :
    (∑ x,|xak a x - xak b x|) =
      ∑ y,|a i y - b i y|:=by
  classical
  let c : ∀ j,Ω j → ℝ:=fun j y => if j=i then |a j y - b j y| else a j y
  have hp (x : ∀ j,Ω j) :
      |xak a x - xak b x| = xak c x:=by
    have hr:(∏ j ∈ Finset.univ.erase i,a j (x j)) =
        ∏ j ∈ Finset.univ.erase i,b j (x j):=by
      apply Finset.prod_congr rfl
      intro j hj
      exact hab j (Finset.ne_of_mem_erase hj) (x j)
    have hcr:(∏ j ∈ Finset.univ.erase i,c j (x j)) =
        ∏ j ∈ Finset.univ.erase i,a j (x j):=by
      apply Finset.prod_congr rfl
      intro j hj
      simp [c,Finset.ne_of_mem_erase hj]
    unfold xak
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => b j (x j)) (Finset.mem_univ i),← hr,
      ← sub_mul,abs_mul,abs_of_nonneg (Finset.prod_nonneg (fun j _ => ha j (x j))),
      ← Finset.mul_prod_erase _ (fun j => c j (x j)) (Finset.mem_univ i),hcr]
    simp [c]
  simp_rw [hp]
  unfold xak
  rw [← Fintype.prod_sum]
  have hc (j:ι):(∑ y,c j y)=if j=i then (∑ y,|a j y - b j y|) else 1:=by
    by_cases hj:j=i
    · simp [c,hj]
    · simp [c,hj,ha1]
  simp_rw [hc]
  exact Fintype.prod_ite_eq' i (fun j => ∑ y,|a j y - b j y|)
theorem xlr {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    [∀ i,Fintype (Ω i)] (a b : ∀ i,Ω i → ℝ)
    (ha : ∀ i x,0≤a i x) (hb : ∀ i x,0≤b i x)
    (ha1 : ∀ i,∑ x,a i x=1) (hb1 : ∀ i,∑ x,b i x=1) :
    (∑ x,|xak a x - xak b x|) ≤
      ∑ i,∑ y,|a i y - b i y|:=by
  classical
  let mix (s:Finset ι) : ∀ i,Ω i → ℝ:=fun i y => if i ∈ s then a i y else b i y
  have hm (s:Finset ι) (i:ι) (y:Ω i):0 ≤ mix s i y:=by
    dsimp [mix]
    split_ifs <;> [exact ha i y; exact hb i y]
  have hm1 (s:Finset ι) (i:ι) : ∑ y,mix s i y=1:=by
    by_cases hi:i ∈ s <;> simp [mix,hi,ha1,hb1]
  have h (s:Finset ι) :
      (∑ x,|xak (mix s) x - xak b x|) ≤
        ∑ i ∈ s,∑ y,|a i y - b i y|:=by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s hi ih =>
      have heq:=xlq (mix (insert i s)) (mix s) i
        (hm _) (hm1 _) (by
          intro j hji y
          simp [mix,hji])
      have ht:(∑ x,|xak (mix (insert i s)) x - xak b x|) ≤
          (∑ x,|xak (mix (insert i s)) x - xak (mix s) x|) +
            ∑ x,|xak (mix s) x - xak b x|:=by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro x _
        exact abs_sub_le _ _ _
      rw [heq] at ht
      simp only [mix,Finset.mem_insert_self,↓reduceIte,hi] at ht
      rw [Finset.sum_insert hi]
      linarith
  simpa [mix] using h Finset.univ
theorem xlt {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    [∀ i,Fintype (Ω i)] (a b : ∀ i,Ω i → ℝ)
    (ha : ∀ i x,0≤a i x) (hb : ∀ i x,0≤b i x)
    (ha1 : ∀ i,∑ x,a i x=1) (hb1 : ∀ i,∑ x,b i x=1)
    (F:(∀ i,Ω i) → ℂ) {L:ℝ} (hL:0≤L) (hF : ∀ x,‖F x‖ ≤ L) :
    ‖(∑ x,(xak a x:ℂ)*F x) -
      (∑ x,(xak b x:ℂ)*F x)‖ ≤
      L * ∑ i,∑ y,|a i y - b i y|:=by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x,‖(xak a x:ℂ)*F x -
        (xak b x:ℂ)*F x‖:=norm_sum_le _ _
    _ ≤ ∑ x,|xak a x - xak b x| * L:=by
      apply Finset.sum_le_sum
      intro x _
      rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hF x) (abs_nonneg _)
    _=L * ∑ x,|xak a x - xak b x|:=by
      rw [← Finset.sum_mul,mul_comm]
    _ ≤ _:=mul_le_mul_of_nonneg_left (xlr a b ha hb ha1 hb1) hL
noncomputable def xdy {ι α:Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P:Finset α) (q:ι → α → ℝ) (x:ι → P.powerset):ℝ:=
  xak (fun i S => xaR P (q i) S.val) x
noncomputable def xdg {ι α:Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P:Finset α) (q:ι → α → ℝ) (x:ι → P.powerset):ℝ:=
  xak (fun i S => xaf P (q i) S.val) x
theorem xjy {ι α:Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P:Finset α) (q:ι → α → ℝ)
    (hq : ∀ i j,j ∈ P → 0≤q i j ∧ q i j≤1)
    (hsum : ∀ i,∑ j ∈ P,q i j≤1)
    (F:(ι → P.powerset) → ℂ) {L:ℝ} (hL:0≤L) (hF : ∀ x,‖F x‖ ≤ L) :
    ‖(∑ x,(xdy P q x:ℂ)*F x) -
      (∑ x,(xdg P q x:ℂ)*F x)‖ ≤
      2*L * ∑ i,(∑ j ∈ P,q i j)^2:=by
  classical
  have h:=xlt
    (fun i (S:P.powerset) => xaR P (q i) S.val)
    (fun i (S:P.powerset) => xaf P (q i) S.val)
    (fun i _ => xjA (fun j hj => (hq i j hj).1) (hsum i))
    (fun i S => xcT (Finset.mem_powerset.mp S.property) (hq i))
    (fun i => by simpa only [Finset.sum_coe_sort] using xfY P (q i))
    (fun i => by simpa only [Finset.sum_coe_sort] using xdv P (q i))
    F hL hF
  refine h.trans ?_
  calc
    _≤L * ∑ i,2*(∑ j ∈ P,q i j)^2:=by
      apply mul_le_mul_of_nonneg_left _ hL
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = ∑ S ∈ P.powerset,|xaR P (q i) S -
            xaf P (q i) S|:=Finset.sum_coe_sort _ _
        _ ≤ _:=xjD P (q i) (hq i)
    _ = _:=by rw [← Finset.mul_sum]; ring
private theorem xnq {α:Type*}
    (P:Finset α) (Q:Finset ℕ) :
    (∑ p:Q,(∑ _j ∈ P,1/(p.val:ℝ))^2) =
      (P.card:ℝ)^2 * ∑ p ∈ Q,1/(p:ℝ)^2:=by
  classical
  rw [show (∑ p:Q,(∑ _j ∈ P,1/(p.val:ℝ))^2) =
    ∑ p ∈ Q,(∑ _j ∈ P,1/(p:ℝ))^2 from
      Finset.sum_coe_sort Q (fun p => (∑ _j ∈ P,1/(p:ℝ))^2),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one_div,div_pow]
theorem xjx {α:Type*} [DecidableEq α]
    (P:Finset α) (Q:Finset ℕ)
    (hQ : ∀ p ∈ Q,p.Prime) (hcard : ∀ p ∈ Q,P.card≤p)
    (F:(Q → P.powerset) → ℂ) {L:ℝ} (hL:0≤L) (hF : ∀ x,‖F x‖ ≤ L) :
    ‖(∑ x,(xdy P (fun (p:Q) _ => 1/(p.val:ℝ)) x:ℂ)*F x) -
      (∑ x,(xdg P (fun (p:Q) _ => 1/(p.val:ℝ)) x:ℂ)*F x)‖ ≤
      2*L*(P.card:ℝ)^2 * ∑ p ∈ Q,1/(p:ℝ)^2:=by
  classical
  have hq (p:Q) (j:α) (_hj:j ∈ P) :
      0≤1/(p.val:ℝ) ∧ 1/(p.val:ℝ)≤1:=by
    have hp:=hQ p.val p.property
    have hp0:(0:ℝ) < p.val:=by exact_mod_cast hp.pos
    have hp1:(1:ℝ)≤p.val:=by exact_mod_cast hp.one_le
    exact ⟨by positivity,(div_le_one hp0).mpr hp1⟩
  have hs (p:Q):(∑ _j ∈ P,1/(p.val:ℝ))≤1:=by
    have hp0:(0:ℝ) < p.val:=by exact_mod_cast (hQ p.val p.property).pos
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one_div]
    exact (div_le_one hp0).mpr (by exact_mod_cast hcard p.val p.property)
  have h:=xjy P (fun (p:Q) _ => 1/(p.val:ℝ)) hq hs F hL hF
  rw [xnq] at h
  simpa only [mul_assoc] using h
noncomputable def xbz (q:ℝ) (b:Bool):ℝ:=if b then q else 1 - q
noncomputable def xbf {α:Type*} [DecidableEq α] (P:Finset α) :
    P.powerset ≃ (P → Bool) where
  toFun S i:=decide (i.val ∈ S.val)
  invFun f:=⟨P.filter (fun i => ∃ hi:i ∈ P,f ⟨i,hi⟩ = true),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  left_inv S:=by
    apply Subtype.ext
    ext i
    simp only [Finset.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨_,_,hi⟩
      exact hi
    · intro hi
      have hiP:=Finset.mem_powerset.mp S.property hi
      exact ⟨hiP,hiP,hi⟩
  right_inv f:=by
    funext i
    change decide (i.val ∈ P.filter (fun j => ∃ hj:j ∈ P,f ⟨j,hj⟩ = true))=f i
    cases hf:f i <;> simp [Finset.mem_filter,i.property,hf]
theorem xei {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (S:P.powerset) :
    xak (fun (i:P) => xbz (q i.val)) (xbf P S) =
      xaf P q S.val:=by
  classical
  have hp:xak (fun (i:P) => xbz (q i.val))
      (xbf P S) = ∏ i:P,if i.val ∈ S.val then q i.val else 1 - q i.val:=by
    unfold xak
    apply Finset.prod_congr rfl
    intro i _
    simp [xbz,xbf]
  rw [hp,show (∏ i:P,if i.val ∈ S.val then q i.val else 1 - q i.val) =
    ∏ i ∈ P,if i ∈ S.val then q i else 1 - q i from
      Finset.prod_coe_sort P (fun i => if i ∈ S.val then q i else 1 - q i),Finset.prod_ite]
  have hs:P.filter (fun i => i ∈ S.val)=S.val:=by
    ext i
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hi => Finset.mem_powerset.mp S.property hi)
  have hc:P.filter (fun i => i ∉ S.val)=P \ S.val:=by
    ext i
    simp
  rw [hs,hc]
  rfl
end JD
end OAI

namespace OAI
namespace JD
open scoped BigOperators
noncomputable def xcK {A B:Type*} [Fintype A]
    (a:A → ℝ) (f:A → B) (y:B):ℝ:=by
  classical
  exact ∑ x,if f x=y then a x else 0
theorem xlu {A B:Type*} [Fintype A] [Fintype B]
    (a:A → ℝ) (f:A → B) (F:B → ℂ) :
    (∑ y,(xcK a f y:ℂ)*F y) = ∑ x,(a x:ℂ)*F (f x):=by
  classical
  calc
    _ = ∑ y,∑ x,if f x=y then (a x:ℂ)*F y else 0:=by
      apply Finset.sum_congr rfl
      intro y _
      rw [xcK,Complex.ofReal_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp
    _ = ∑ x,∑ y,if f x=y then (a x:ℂ)*F y else 0:=Finset.sum_comm
    _ = _:=by
      apply Finset.sum_congr rfl
      intro x _
      simp
theorem xls {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A B:ι → Type*} [∀ i,Fintype (A i)] [∀ i,Fintype (B i)]
    (a : ∀ i,A i → ℝ) (f : ∀ i,A i → B i) (y : ∀ i,B i) :
    xak (fun i => xcK (a i) (f i)) y =
      xcK (xak a) (fun x i => f i (x i)) y:=by
  classical
  unfold xak xcK
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h:(fun i => f i (x i))=y
  · rw [if_pos h]
    apply Finset.prod_congr rfl
    intro i _
    rw [if_pos (congrFun h i)]
  · rw [if_neg h]
    have hne : ∃ i,f i (x i) ≠ y i:=by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨i,hi⟩:=hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
theorem xgB {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A B:ι → Type*} [∀ i,Fintype (A i)] [∀ i,Fintype (B i)]
    (a : ∀ i,A i → ℝ) (f : ∀ i,A i → B i) (F:(∀ i,B i) → ℂ) :
    (∑ y,(xak (fun i => xcK (a i) (f i)) y:ℂ)*F y) =
      ∑ x,(xak a x:ℂ)*F (fun i => f i (x i)):=by
  simp_rw [xls]
  exact xlu _ _ _
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xfD (Q:Finset ℕ) {N:ℕ} (hN:N ≠ 0)
    (hQ : ∀ q ∈ Q,N < q):(∑ q ∈ Q,1/(q:ℝ)^2)≤1/(N:ℝ):=by
  let M:=max N (Q.sup id)
  have hsub:Q ⊆ Ioc N M:=by
    intro q hq
    exact mem_Ioc.mpr ⟨hQ q hq,(le_sup (f:=id) hq).trans (le_max_right _ _)⟩
  calc
    _ ≤ ∑ q ∈ Ioc N M,1/(q:ℝ)^2:=
      sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
    _≤1/(N:ℝ) - 1/(M:ℝ):=by
      simpa only [one_div] using (sum_Ioc_inv_sq_le_sub (α:=ℝ) hN (le_max_left _ _))
    _ ≤ _:=sub_le_self _ (by positivity)
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xfp {x:ℝ} (hx:0≤x) (hxhalf:x≤1/2) :
    |Real.log (1 - x)+x| ≤ 2*x^2:=by
  have habs : |x| < 1:=by rw [abs_of_nonneg hx]; linarith
  have h:=Real.abs_log_sub_add_sum_range_le habs 1
  have hbase : |Real.log (1 - x)+x| ≤ x^2/(1 - x):=by
    simpa [abs_of_nonneg hx,add_comm] using h
  have hden:0 < 1 - x:=by linarith
  apply hbase.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith [sq_nonneg x,mul_nonneg (sq_nonneg x) (show 0≤1 - 2*x by linarith)]
theorem xlz {ι:Type*} (P:Finset ι) (x:ι → ℝ)
    (hx : ∀ i ∈ P,0≤x i ∧ x i≤1/2) :
    |Real.log (∏ i ∈ P,(1 - x i)) + ∑ i ∈ P,x i| ≤ 2 * ∑ i ∈ P,(x i)^2:=by
  rw [Real.log_prod (fun i hi => by linarith [(hx i hi).2]),← sum_add_distrib]
  calc
    _ ≤ ∑ i ∈ P,|Real.log (1 - x i)+x i|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ P,2*(x i)^2:=sum_le_sum fun i hi =>
      xfp (hx i hi).1 (hx i hi).2
    _ = _:=(mul_sum _ _ _).symm
theorem xno (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    {z:ℝ} (hz:0≤z) (hz1:z≤1) {N:ℕ} (hN:N ≠ 0)
    (hcut : ∀ p ∈ P,N < p) :
    |Real.log (∏ p ∈ P,(1 - z/(p:ℝ)))+z * ∑ p ∈ P,1/(p:ℝ)| ≤
      2*z^2/(N:ℝ):=by
  have hx (p:ℕ) (hp:p ∈ P):0≤z/(p:ℝ) ∧ z/(p:ℝ)≤1/2:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).pos
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (hP p hp).two_le
    exact ⟨div_nonneg hz hp0.le,(div_le_iff₀ hp0).mpr (by linarith)⟩
  have h:=xlz P (fun p => z/(p:ℝ)) hx
  have heq:(∑ p ∈ P,(z/(p:ℝ))^2)=z^2 * ∑ p ∈ P,1/(p:ℝ)^2:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    simp only [div_pow,mul_one_div]
  rw [heq] at h
  have hlin:(∑ p ∈ P,z/(p:ℝ))=z * ∑ p ∈ P,1/(p:ℝ):=by
    simp only [mul_sum,mul_one_div]
  rw [hlin] at h
  calc
    _≤2*(z^2 * ∑ p ∈ P,1/(p:ℝ)^2):=h
    _≤2*(z^2*(1/(N:ℝ))):=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (xfD P hN hcut) (sq_nonneg z))
        (by norm_num)
    _ = _:=by ring
theorem xfm {ι:Type*} (P:Finset ι) (x:ι → ℝ)
    (hx : ∀ i ∈ P,0≤x i ∧ x i≤1/2) :
    (∏ i ∈ P,(1 - x i)⁻¹)≤Real.exp (2 * ∑ i ∈ P,x i):=by
  have hpoint (i:ι) (hi:i ∈ P):(1 - x i)⁻¹≤Real.exp (2*x i):=by
    have hpos:0 < 1 - x i:=by linarith [(hx i hi).2]
    have herr:=xfp (hx i hi).1 (hx i hi).2
    have hlog:Real.log ((1 - x i)⁻¹)≤2*x i:=by
      rw [Real.log_inv]
      have hmul:=mul_nonneg (hx i hi).1 (show 0≤1 - 2*x i by linarith [(hx i hi).2])
      nlinarith [(abs_le.mp herr).1]
    calc
      _=Real.exp (Real.log ((1 - x i)⁻¹)):=(Real.exp_log (inv_pos.mpr hpos)).symm
      _ ≤ _:=Real.exp_le_exp.mpr hlog
  calc
    _ ≤ ∏ i ∈ P,Real.exp (2*x i):=Finset.prod_le_prod
      (fun i hi => inv_nonneg.mpr (by linarith [(hx i hi).2])) hpoint
    _=Real.exp (∑ i ∈ P,2*x i):=(Real.exp_sum P (fun i => 2*x i)).symm
    _ = _:=by rw [← mul_sum]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xaz (P:Finset ℕ) (z:ℝ):ℝ:=
  ∏ p ∈ P,(1 - z/(p:ℝ))
theorem xhm
    (hM:PI.xao) :
    ∃ C:ℝ,0≤C ∧ ∀ X Y:ℝ,2≤X → X≤Y →
      |(∑ p ∈ xaP Y X,1/(p:ℝ)) -
        (Real.log (Real.log Y) - Real.log (Real.log X))| ≤
        C/Real.log Y+C/Real.log X:=by
  obtain ⟨M,C,hC,hbound⟩:=hM
  refine ⟨C,hC,fun X Y hX hXY => ?_⟩
  have hY:2≤Y:=hX.trans hXY
  have h₁ : |xbI X - Real.log (Real.log X) - M| ≤ C/Real.log X:=by
    simpa [xbI,xdE] using hbound X hX
  have h₂ : |xbI Y - Real.log (Real.log Y) - M| ≤ C/Real.log Y:=by
    simpa [xbI,xdE] using hbound Y hY
  rw [xmu (by linarith) hXY]
  calc
    _ = |(xbI Y - Real.log (Real.log Y) - M) -
        (xbI X - Real.log (Real.log X) - M)|:=by congr 1; ring
    _ ≤ |xbI Y - Real.log (Real.log Y) - M| +
        |xbI X - Real.log (Real.log X) - M|:=abs_sub _ _
    _ ≤ _:=add_le_add h₂ h₁
theorem xnf
    (hM:PI.xao) :
    ∃ C:ℝ,0≤C ∧ ∀ (N:ℕ) (Y z:ℝ),2≤N → (N:ℝ)≤Y →
      0≤z → z≤1 →
      |Real.log (xaz (xaP Y N) z) +
        z*Real.log (Real.log Y/Real.log N)| ≤
        2*z^2/(N:ℝ)+z*(C/Real.log Y+C/Real.log N):=by
  obtain ⟨C,hC,hinterval⟩:=xhm hM
  refine ⟨C,hC,fun N Y z hN hNY hz hz1 => ?_⟩
  have hNreal:(2:ℝ)≤N:=by exact_mod_cast hN
  have hlogN:0 < Real.log N:=Real.log_pos (by linarith)
  have hlogY:0 < Real.log Y:=Real.log_pos (by linarith)
  have hP : ∀ p ∈ xaP Y (N:ℝ),p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hcut : ∀ p ∈ xaP Y (N:ℝ),N < p:=by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2
  have h₁:=xno (xaP Y N) hP hz hz1
    (show N ≠ 0 by omega) hcut
  have h₂:=hinterval (N:ℝ) Y hNreal hNY
  have hlog:Real.log (Real.log Y/Real.log N) =
      Real.log (Real.log Y) - Real.log (Real.log N):=
    Real.log_div hlogY.ne' hlogN.ne'
  let S:=∑ p ∈ xaP Y (N:ℝ),1/(p:ℝ)
  change |Real.log (xaz (xaP Y N) z)+z*Real.log (Real.log Y/Real.log N)| ≤ _
  calc
    _ = |(Real.log (xaz (xaP Y N) z)+z*S) +
        z*(Real.log (Real.log Y/Real.log N) - S)|:=by congr 1; ring
    _ ≤ |Real.log (xaz (xaP Y N) z)+z*S| +
        |z*(Real.log (Real.log Y/Real.log N) - S)|:=abs_add_le _ _
    _≤2*z^2/(N:ℝ)+z*(C/Real.log Y+C/Real.log N):=by
      apply add_le_add h₁
      rw [abs_mul,abs_of_nonneg hz,abs_sub_comm,hlog]
      exact mul_le_mul_of_nonneg_left h₂ hz
theorem xng
    (hM:PI.xao)
    (N:ℕ → ℕ) (Y:ℕ → ℝ) (hN:Tendsto N atTop atTop)
    (hY:Tendsto Y atTop atTop) (hNY : ∀ᶠ B in atTop,(N B:ℝ)≤Y B)
    {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    Tendsto (fun B => xaz (xaP (Y B) (N B)) z *
      (Real.log (Y B)/Real.log (N B))^z) atTop (𝓝 1):=by
  obtain ⟨C,_,hbound⟩:=xnf hM
  have hNreal:Tendsto (fun B => (N B:ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp hN
  have hlim:Tendsto (fun B => 2*z^2/(N B:ℝ) +
      z*(C/Real.log (Y B)+C/Real.log (N B))) atTop (𝓝 0):=by
    have h₁:=(tendsto_const_nhds:Tendsto (fun _:ℕ => 2*z^2) atTop (𝓝 (2*z^2))).div_atTop hNreal
    have h₂:=(tendsto_const_nhds:Tendsto (fun _:ℕ => C) atTop (𝓝 C)).div_atTop
      (Real.tendsto_log_atTop.comp hY)
    have h₃:=(tendsto_const_nhds:Tendsto (fun _:ℕ => C) atTop (𝓝 C)).div_atTop
      (Real.tendsto_log_atTop.comp hNreal)
    simpa using h₁.add ((h₂.add h₃).const_mul z)
  let E:=fun B => Real.log (xaz (xaP (Y B) (N B)) z) +
    z*Real.log (Real.log (Y B)/Real.log (N B))
  have hE:Tendsto E atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
    filter_upwards [hN.eventually (eventually_ge_atTop 2),hNY] with B hNB hNYB
    simpa [E,Real.norm_eq_abs] using hbound (N B) (Y B) z hNB hNYB hz hz1
  have hexp:=Real.continuous_exp.continuousAt.tendsto.comp hE
  have heq:(fun B => Real.exp (E B)) =ᶠ[atTop]
      (fun B => xaz (xaP (Y B) (N B)) z *
        (Real.log (Y B)/Real.log (N B))^z):=by
    filter_upwards [hN.eventually (eventually_ge_atTop 2),hNY] with B hNB hNYB
    have hN2:(2:ℝ)≤N B:=by exact_mod_cast hNB
    have hlogN:0 < Real.log (N B):=Real.log_pos (by linarith)
    have hlogY:0 < Real.log (Y B):=Real.log_pos (by linarith)
    have hprod:0 < xaz (xaP (Y B) (N B)) z:=by
      apply prod_pos
      intro p hp
      have hprime:=(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
      have hp0:(0:ℝ) < p:=by exact_mod_cast hprime.pos
      have hp2:(2:ℝ)≤p:=by exact_mod_cast hprime.two_le
      have hfrac:z/(p:ℝ) < 1:=(div_lt_one hp0).mpr (by linarith)
      linarith
    dsimp [E]
    rw [Real.exp_add,Real.exp_log hprod,
      Real.rpow_def_of_pos (div_pos hlogY hlogN)]
    congr 1
    congr 1
    ring
  simpa using hexp.congr' heq
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xco (P:Finset ℕ) (q:ℕ → ℝ) (S:Finset ℕ):ℝ:=
  (∏ p ∈ P,(1 - q p)) * ∏ p ∈ S,q p
theorem xqq {P S:Finset ℕ} (q:ℕ → ℝ) (hS:S ⊆ P) :
    xco P q S=xaf P q S * ∏ p ∈ S,(1 - q p):=by
  unfold xco xaf
  rw [← prod_sdiff hS (f:=fun p => 1 - q p)]
  ring
end JD
end OAI

namespace OAI
namespace JD
open Finset ArithmeticFunction
theorem xhj (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
    Squarefree (∏ p ∈ S,p):=by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
  · exact fun p hp => (hS p hp).squarefree
theorem xeE (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
    cardFactors (∏ p ∈ S,p)=S.card:=by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
      have hpprime:=hS p (mem_insert_self p S)
      have hrest : ∀ q ∈ S,q.Prime:=fun q hq => hS q (mem_insert_of_mem hq)
      rw [prod_insert hp,cardFactors_mul hpprime.ne_zero
        (prod_ne_zero_iff.mpr (fun q hq => (hrest q hq).ne_zero)),
        cardFactors_apply_prime hpprime,ih hrest,card_insert_of_notMem hp]
      omega
theorem xqp {P S E:Finset ℕ} (z:ℝ)
    (hP : ∀ p ∈ P,p.Prime) (hS:S ⊆ P) (hE:Disjoint S E) :
    xco P (fun p => z/p) S =
      xaz P z*xaX E z (∏ p ∈ S,p)/(∏ p ∈ S,p:ℕ):=by
  have hSP : ∀ p ∈ S,p.Prime:=fun p hp => hP p (hS hp)
  have hrough:xaX E z (∏ p ∈ S,p)=z^S.card:=by
    simp only [xaX,ArithmeticFunction.coe_mk,Nat.primeFactors_prod hSP,
      hE,if_pos,xbU,xhj S hSP,
      xeE S hSP]
  rw [hrough]
  simp only [xco,xaz,prod_div_distrib,prod_const,Nat.cast_prod]
  ring
noncomputable def xeR (P:Finset ℕ) (z:ℝ) (n:ℕ):ℝ:=
  ∑ S ∈ P.powerset,if (∏ p ∈ S,p)=n then
    xco P (fun p => z/p) S else 0
theorem xhP {P S:Finset ℕ} (z:ℝ)
    (hP : ∀ p ∈ P,p.Prime) (hS:S ⊆ P) :
    xeR P z (∏ p ∈ S,p)=xco P (fun p => z/p) S:=by
  classical
  unfold xeR
  rw [sum_eq_single S]
  · simp
  · intro T hT hTS
    have hne:(∏ p ∈ T,p) ≠ ∏ p ∈ S,p:=
      fun heq => hTS (xfq hP (mem_powerset.mp hT) hS heq)
    simp [hne]
  · intro hn
    exact False.elim (hn (mem_powerset.mpr hS))
theorem xqn {P:Finset ℕ} (z:ℝ) (n:ℕ)
    (hn:n ∉ P.powerset.image (fun S => ∏ p ∈ S,p)) :
    xeR P z n=0:=by
  classical
  apply sum_eq_zero
  intro S hS
  have hne:(∏ p ∈ S,p) ≠ n:=fun heq => hn (mem_image.mpr ⟨S,hS,heq⟩)
  simp [hne]
theorem xqo {U:ℝ} {N n:ℕ}
    (hnU:(n:ℝ)≤U) (z:ℝ) :
    xeR (xaP U N) z n =
      xaz (xaP U N) z*xaX (Nat.primesLE N) z n/n:=by
  classical
  let P:=xaP U N
  have hP : ∀ p ∈ P,p.Prime:=fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  by_cases hn:n ∈ P.powerset.image (fun S => ∏ p ∈ S,p)
  · obtain ⟨S,hSP,hSn⟩:=mem_image.mp hn
    have hS:S ⊆ P:=mem_powerset.mp hSP
    have hd:Disjoint S (Nat.primesLE N):=by
      apply disjoint_left.mpr
      intro p hp hsmall
      have hgt:(N:ℝ) < p:=(mem_filter.mp (hS hp)).2
      have hle:p≤N:=(Nat.mem_primesLE.mp hsmall).1
      exact (not_lt_of_ge (by exact_mod_cast hle)) hgt
    rw [← hSn,xhP z hP hS]
    exact xqp z hP hS hd
  · rw [xqn z n hn]
    by_cases hd:Disjoint n.primeFactors (Nat.primesLE N)
    · by_cases hsq:Squarefree n
      · have hsub:n.primeFactors ⊆ P:=by
          intro p hp
          have hpprime:=Nat.prime_of_mem_primeFactors hp
          have hpn:p≤n:=Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)
          have hpU:(p:ℝ)≤U:=(by exact_mod_cast hpn:(p:ℝ)≤n).trans hnU
          have hpN:N < p:=by
            by_contra hnot
            exact disjoint_left.mp hd hp (Nat.mem_primesLE.mpr ⟨by omega,hpprime⟩)
          exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpU,hpprime⟩,by exact_mod_cast hpN⟩
        exact False.elim (hn (mem_image.mpr ⟨n.primeFactors,mem_powerset.mpr hsub,
          Nat.prod_primeFactors_of_squarefree hsq⟩))
      · simp [xaX,hd,xbU,hsq]
    · simp [xaX,hd]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xbD (z:ℝ) (p:ℕ):ℝ:=
  (1+z/(p:ℝ))*(1 - 1/(p:ℝ))^z
noncomputable def xcl (z:ℝ) (n:ℕ):ℝ:=
  if n.Prime then xbD z n else 1
theorem xmF {x:ℝ} (hx:0≤x) (hxhalf:x≤1/2) :
    |Real.log (1+x) - x| ≤ 2*x^2:=by
  have h:=Real.abs_log_sub_add_sum_range_le
    (show |-x| < 1 by rw [abs_neg,abs_of_nonneg hx]; linarith) 1
  have hbase : |Real.log (1+x) - x| ≤ x^2/(1 - x):=by
    simpa [abs_neg,abs_of_nonneg hx,sub_neg_eq_add,sub_eq_add_neg,add_comm] using h
  apply hbase.trans
  apply (div_le_iff₀ (show 0 < 1 - x by linarith)).mpr
  nlinarith [mul_nonneg (sq_nonneg x) (show 0≤1 - 2*x by linarith)]
theorem xpP {z:ℝ} (hz:0≤z) {p:ℕ} (hp:p.Prime) :
    0 < xbD z p:=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
  have hp1:(1:ℝ) < p:=by exact_mod_cast hp.one_lt
  apply mul_pos
  · have h:=div_nonneg hz hp0.le
    linarith
  · apply Real.rpow_pos_of_pos
    have h:=(div_lt_one hp0).mpr hp1
    linarith
theorem xpO {z:ℝ} (hz:0≤z) (hz1:z≤1)
    {p:ℕ} (hp:p.Prime) :
    |Real.log (xbD z p)| ≤ 4/(p:ℝ)^2:=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
  have hp1:(1:ℝ) < p:=by exact_mod_cast hp.one_lt
  have hp2:(2:ℝ)≤p:=by exact_mod_cast hp.two_le
  have hsub:0 < 1 - 1/(p:ℝ):=by
    have h:=(div_lt_one hp0).mpr hp1
    linarith
  have hadd:0 < 1+z/(p:ℝ):=by positivity
  have hfrac:z/(p:ℝ)≤1/2:=(div_le_iff₀ hp0).mpr (by linarith)
  have hrec:1/(p:ℝ)≤1/2:=(div_le_iff₀ hp0).mpr (by linarith)
  have h₁:=xmF (div_nonneg hz hp0.le) hfrac
  have h₂:=xfp (by positivity:(0:ℝ)≤1/p) hrec
  have heq:Real.log (xbD z p) =
      (Real.log (1+z/(p:ℝ)) - z/p)+z *
        (Real.log (1 - 1/(p:ℝ))+1/p):=by
    rw [xbD,Real.log_mul hadd.ne' (Real.rpow_pos_of_pos hsub z).ne',
      Real.log_rpow hsub]
    ring
  rw [heq]
  calc
    _ ≤ |Real.log (1+z/(p:ℝ)) - z/p| +
        |z*(Real.log (1 - 1/(p:ℝ))+1/p)|:=abs_add_le _ _
    _≤2*(z/(p:ℝ))^2+z*(2*(1/(p:ℝ))^2):=by
      rw [abs_mul,abs_of_nonneg hz]
      exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hz)
    _≤4/(p:ℝ)^2:=by
      have hzsq:z^2≤1:=by nlinarith
      field_simp
      nlinarith
theorem xhh {z:ℝ} (hz:0≤z) (n:ℕ) :
    0 < xcl z n:=by
  by_cases hn:n.Prime
  · simpa only [xcl,if_pos hn] using xpP hz hn
  · simp [xcl,hn]
theorem xhg {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    Summable (fun n => Real.log (xcl z n)):=by
  have hsum:=(Real.summable_one_div_nat_pow.mpr (by norm_num:1 < (2:ℕ))).mul_left 4
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hsum
  intro n
  rw [Real.norm_eq_abs]
  by_cases hn:n.Prime
  · simpa only [xcl,if_pos hn,mul_one_div] using xpO hz hz1 hn
  · simp [xcl,hn]
theorem xnc {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    Multipliable (xcl z):=
  Real.multipliable_of_summable_log (xhh hz) (xhg hz hz1)
theorem xpS {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    0 < ∏' n:ℕ,xcl z n:=by
  rw [← Real.rexp_tsum_eq_tprod (xhh hz) (xhg hz hz1)]
  exact Real.exp_pos _
theorem xhK (z:ℝ) :
    (∏' n:ℕ,xcl z n) =
      ∏' p : {p:ℕ // p.Prime},xbD z p:=by
  calc
    _ = ∏' n:ℕ,({p:ℕ | p.Prime}.mulIndicator (xbD z)) n:=by
      apply tprod_congr
      intro n
      by_cases hn:n.Prime <;> simp [xcl,Set.mulIndicator,hn]
    _ = _:=(tprod_subtype {p:ℕ | p.Prime} (xbD z)).symm
theorem xpQ (z:ℝ) (N:ℕ) :
    (∏ n ∈ range (N+1),xcl z n) =
      ∏ p ∈ Nat.primesLE N,xbD z p:=by
  have hset:(range (N+1)).filter Nat.Prime=Nat.primesLE N:=by
    ext p
    simp only [mem_filter,mem_range,Nat.mem_primesLE]
    constructor
    · rintro ⟨hpN,hp⟩
      exact ⟨by omega,hp⟩
    · rintro ⟨hpN,hp⟩
      exact ⟨by omega,hp⟩
  simp only [xcl]
  rw [← prod_filter,hset]
theorem xpR {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    Tendsto (fun N => ∏ p ∈ Nat.primesLE N,xbD z p)
      atTop (𝓝 (∏' p : {p:ℕ // p.Prime},xbD z p)):=by
  have h:=(xnc hz hz1).tendsto_prod_tprod_nat.comp
    (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,xpQ,xhK] using h
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xbb (E:Finset ℕ) (z s:ℝ) (n:ℕ):ℝ:=
  xaY E z n/(n:ℝ)^s
@[simp] theorem xpL (E:Finset ℕ) (z s:ℝ) :
    xbb E z s 1=1:=by
  simp [xbb]
theorem xpK (E:Finset ℕ) (z s:ℝ) {m n:ℕ}
    (hmn:m.Coprime n) :
    xbb E z s (m*n) =
      xbb E z s m*xbb E z s n:=by
  simp only [xbb,(xpD E z).map_mul_of_coprime hmn,
    Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring
theorem xhI (E:Finset ℕ) (z s:ℝ) {p:ℕ}
    (hp:p.Prime) (k:ℕ) :
    xbb E z s (p^k) =
      (if p ∈ E then -z/(p:ℝ)^s else 0)^k:=by
  by_cases hk:k=0
  · simp [hk]
  simp only [xbb,xpG E z hp hk,Nat.cast_pow,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg p),mul_comm (k:ℝ) s,
    Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  split_ifs <;> simp [div_pow,hk]
theorem xhJ (E:Finset ℕ) {z s:ℝ}
    (hz : |z| < 1) (hs:0≤ s) {p:ℕ} (hp:p.Prime) :
    ‖(if p ∈ E then -z/(p:ℝ)^s else 0)‖ < 1:=by
  by_cases hpE:p ∈ E
  · have hp1:(1:ℝ)≤p:=by exact_mod_cast hp.one_lt.le
    have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
    have hpow:(1:ℝ)≤(p:ℝ)^s:=Real.one_le_rpow hp1 hs
    simp only [hpE,if_pos,Real.norm_eq_abs,abs_div,abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos hp0 s)]
    exact (div_lt_one (Real.rpow_pos_of_pos hp0 s)).mpr (hz.trans_le hpow)
  · simp [hpE]
theorem xpM (E:Finset ℕ) (z s:ℝ) :
    Function.support (xbb E z s) ⊆ Nat.factoredNumbers E:=by
  intro n hn
  rw [Function.mem_support] at hn
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
  have hn0:n ≠ 0:=by
    intro h
    subst n
    simp [xbb] at hn
  refine ⟨hn0,?_⟩
  by_contra h
  simp [xbb,xaY,hn0,h] at hn
theorem xhG (E:Finset ℕ) {z s:ℝ}
    (hz : |z| < 1) (hs:0≤ s) :
    Summable (fun n => ‖xbb E z s n‖) ∧
      HasSum (xbb E z s)
        (∏ p ∈ E with p.Prime,(1+z/(p:ℝ)^s)⁻¹):=by
  have hlocal : ∀ {p:ℕ},p.Prime →
      Summable (fun k => ‖xbb E z s (p^k)‖):=by
    intro p hp
    simp_rw [xhI E z s hp]
    exact summable_norm_geometric_of_norm_lt_one
      (xhJ E hz hs hp)
  obtain ⟨hnorm,hsum⟩:=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      (xpL E z s) (xpK E z s) hlocal E
  have hsupport:=xpM E z s
  have habs_support:Function.support (fun n => ‖xbb E z s n‖) ⊆
      Nat.factoredNumbers E:=by
    intro n hn
    apply hsupport
    simpa only [Function.mem_support,norm_ne_zero_iff] using hn
  refine ⟨((hasSum_subtype_iff_of_support_subset habs_support).mp hnorm.hasSum).summable,?_⟩
  apply (hasSum_subtype_iff_of_support_subset hsupport).mp
  convert! hsum using 1
  apply prod_congr rfl
  intro p hp
  obtain ⟨_,hprime⟩:=mem_filter.mp hp
  simp_rw [xhI E z s hprime]
  rw [(hasSum_geometric_of_norm_lt_one
    (xhJ E hz hs hprime)).tsum_eq]
  simp [mem_of_mem_filter p hp,sub_eq_add_neg,neg_div]
theorem xpI (E:Finset ℕ) {z:ℝ} (hz : |z| < 1) :
    HasSum (fun n => xaY E z n/(n:ℝ))
      (∏ p ∈ E with p.Prime,(1+z/(p:ℝ))⁻¹):=by
  have h:=(xhG E hz (by norm_num:(0:ℝ)≤1)).2
  have hf:xbb E z 1=fun n => xaY E z n/(n:ℝ):=by
    funext n
    simp [xbb]
  rw [hf] at h
  simpa using h
theorem xpJ (E:Finset ℕ) {z:ℝ} (hz:0≤z)
    (s:ℝ) (n:ℕ) :
    |xbb E z s n| = xbb E (-z) s n:=by
  simp only [xbb,abs_div,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s),
    xaY,ArithmeticFunction.coe_mk]
  split_ifs <;> simp [abs_pow,abs_neg,abs_of_nonneg hz]
theorem xhF (E:Finset ℕ) {z s:ℝ}
    (hz:0≤z) (hz1:z < 1) (hs:0≤ s) :
    HasSum (fun n => |xaY E z n| / (n:ℝ)^s)
      (∏ p ∈ E with p.Prime,(1 - z/(p:ℝ)^s)⁻¹):=by
  have hz' : |-z| < 1:=by simpa [abs_of_nonneg hz] using hz1
  have h:=(xhG E hz' hs).2
  have hf:xbb E (-z) s =
      fun n => |xaY E z n| / (n:ℝ)^s:=by
    funext n
    rw [← xpJ E hz]
    simp [xbb,abs_div,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s)]
  rw [hf] at h
  simpa [neg_div,sub_eq_add_neg] using h
theorem xpC (E S:Finset ℕ) {z s:ℝ}
    (hz:0≤z) (hzhalf:z≤1/2) (hs:0≤ s) :
    (∑ n ∈ S,|xaY E z n| / (n:ℝ)^s) ≤
      Real.exp (2*z * ∑ p ∈ E with p.Prime,1/(p:ℝ)^s):=by
  have hsum:=xhF E hz (by linarith) hs
  calc
    _ ≤ ∏ p ∈ E with p.Prime,(1 - z/(p:ℝ)^s)⁻¹:=by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum S (fun n _ =>
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) s))
    _≤Real.exp (2 * ∑ p ∈ E with p.Prime,z/(p:ℝ)^s):=by
      apply xfm
      intro p hp
      have hp1:(1:ℝ)≤p:=by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
      have hpow:=Real.one_le_rpow hp1 hs
      refine ⟨div_nonneg hz (by positivity),?_⟩
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    _ = _:=by
      congr 1
      simp only [div_eq_mul_inv,one_mul,← mul_sum]
      ring
end JD
end OAI

namespace OAI
namespace JD
open Filter Asymptotics
open scoped Topology
def xac (B:ℕ):ℕ:=B^1000
noncomputable def xcv (B:ℕ):ℝ:=Real.exp (4*(B:ℝ))
noncomputable def xaq (B:ℕ):ℝ:=
  (B:ℝ)/(1000*Real.log B)
noncomputable def xab (B:ℕ):Finset ℕ:=
  xaP (xcv B) (xac B)
theorem xdN:Tendsto xac atTop atTop:=
  tendsto_pow_atTop (by norm_num:(1000:ℕ) ≠ 0)
theorem xid:Tendsto xcv atTop atTop:=
  Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:(0:ℝ) < 4))
theorem xic :
    ∀ᶠ B in atTop,(xac B:ℝ)≤xcv B:=by
  have h:=(isLittleO_pow_exp_pos_mul_atTop 1000 (by norm_num:(0:ℝ) < 4)).def
    (by norm_num:(0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with B hB
  have hpow:(0:ℝ)≤(B:ℝ)^1000:=pow_nonneg (Nat.cast_nonneg B) _
  simpa only [Real.norm_eq_abs,abs_of_nonneg hpow,
    abs_of_pos (Real.exp_pos _),one_mul,xac,xcv,
    Nat.cast_pow] using hB
theorem xcS {B:ℕ} (hB:1 < B):0 < xaq B:=by
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  exact div_pos (by linarith) (mul_pos (by norm_num) (Real.log_pos hBreal))
theorem xfL:Tendsto xaq atTop atTop:=by
  have hlim:Tendsto (fun B:ℕ => 1000*(Real.log B/(B:ℝ)))
      atTop (𝓝 0):=by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul 1000
  have hpos : ∀ᶠ B:ℕ in atTop,0 < 1000*(Real.log B/(B:ℝ)):=by
    filter_upwards [eventually_gt_atTop 1] with B hB
    have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
    exact mul_pos (by norm_num) (div_pos (Real.log_pos hBreal) (by linarith))
  have hgt:Tendsto (fun B:ℕ => 1000*(Real.log B/(B:ℝ)))
      atTop (𝓝[>] 0):=tendsto_nhdsWithin_iff.mpr ⟨hlim,hpos⟩
  convert! hgt.inv_tendsto_nhdsGT_zero using 1
  ext B
  simp only [xaq,Pi.inv_apply,mul_inv_rev,inv_div]
  ring
theorem xif (B:ℕ) :
    Real.log (xcv B)/Real.log (xac B) =
      4*xaq B:=by
  simp only [xcv,Real.log_exp,xac,Nat.cast_pow,
    Real.log_pow,xaq]
  ring
theorem xeh
    (hM:PI.xao)
    {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    Tendsto (fun B => xaz (xab B) z *
      xaq B^z) atTop (𝓝 ((4:ℝ)^(-z))):=by
  have h:=xng hM xac xcv
    xdN xid xic hz hz1
  simp_rw [xif] at h
  have hdiv:=h.div_const ((4:ℝ)^z)
  have heq:(fun B => xaz (xaP (xcv B)
      (xac B)) z*(4*xaq B)^z/(4:ℝ)^z)
      =ᶠ[atTop] (fun B => xaz (xab B) z*xaq B^z):=by
    filter_upwards [eventually_gt_atTop 1] with B hB
    rw [Real.mul_rpow (by norm_num:(0:ℝ)≤4) (xcS hB).le]
    change _=xaz (xaP (xcv B) (xac B)) z*_
    have hfour:(4:ℝ)^z ≠ 0:=(Real.rpow_pos_of_pos (by norm_num) z).ne'
    field_simp
  simpa [Real.rpow_neg (by norm_num:(0:ℝ)≤4)] using hdiv.congr' heq
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xoJ {p P:ℝ} (hp:0 < p) (hpP:p≤P)
    (hlog:0 < Real.log P) :
    1/p^(1 - 1/Real.log P)≤Real.exp 1/p:=by
  have hpow:p^(1/Real.log P)≤Real.exp 1:=by
    rw [Real.rpow_def_of_pos hp]
    apply Real.exp_le_exp.mpr
    have hle:Real.log p≤Real.log P:=Real.log_le_log hp hpP
    simpa only [mul_one_div] using (div_le_one hlog).mpr hle
  rw [Real.rpow_sub hp,Real.rpow_one]
  simpa only [one_div_div] using div_le_div_of_nonneg_right hpow hp.le
theorem xoI (P:ℕ) (hlog:0 < Real.log P) :
    (∑ p ∈ Nat.primesLE P,1/(p:ℝ)^(1 - 1/Real.log P)) ≤
      Real.exp 1*xbI P:=by
  simp only [xbI,Nat.floor_natCast,mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpP,hprime⟩:=Nat.mem_primesLE.mp hp
  simpa only [mul_one_div] using xoJ
    (by exact_mod_cast hprime.pos) (by exact_mod_cast hpP) hlog
theorem xpH
    (hM:PI.xao) :
    ∃ A:ℝ,0 < A ∧ ∀ (P:ℕ) (S:Finset ℕ) (z:ℝ),
      2≤P → 1≤Real.log P → 0≤z → z≤1/2 →
      (∑ n ∈ S,|xaY (Nat.primesLE P) z n| /
        (n:ℝ)^(1 - 1/Real.log P)) ≤
        A*(Real.log P)^(Real.exp 1):=by
  obtain ⟨M,C,hC,hbound⟩:=hM
  refine ⟨Real.exp (Real.exp 1*(|M| + C)),Real.exp_pos _,?_⟩
  intro P S z hP hlog hz hzhalf
  have hlogpos:0 < Real.log P:=by linarith
  have hshift:0≤1 - 1/Real.log P:=by
    have h:=(div_le_one hlogpos).mpr hlog
    linarith
  have hMertens:xbI P≤Real.log (Real.log P) + |M| + C:=by
    have h:=(abs_le.mp (hbound P (by exact_mod_cast hP))).2
    have hCdiv:C/Real.log P≤C:=(div_le_iff₀ hlogpos).mpr (by nlinarith)
    have hMabs:=le_abs_self M
    simp only [← xdE] at h
    change xbI P - Real.log (Real.log P) - M≤C/Real.log P at h
    linarith
  have hprime:(Nat.primesLE P).filter Nat.Prime=Nat.primesLE P:=
    filter_true_of_mem (fun p hp => (Nat.mem_primesLE.mp hp).2)
  calc
    _≤Real.exp (2*z * ∑ p ∈ Nat.primesLE P,
        1/(p:ℝ)^(1 - 1/Real.log P)):=by
      simpa only [hprime] using xpC
        (Nat.primesLE P) S hz hzhalf hshift
    _≤Real.exp (∑ p ∈ Nat.primesLE P,1/(p:ℝ)^(1 - 1/Real.log P)):=by
      apply Real.exp_le_exp.mpr
      have hsum:0 ≤ ∑ p ∈ Nat.primesLE P,1/(p:ℝ)^(1 - 1/Real.log P):=
        sum_nonneg (fun p _ => by positivity)
      nlinarith
    _≤Real.exp (Real.exp 1*xbI P):=
      Real.exp_le_exp.mpr (xoI P hlogpos)
    _≤Real.exp (Real.exp 1*(Real.log (Real.log P) + |M| + C)):=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hMertens (Real.exp_pos _).le)
    _ = _:=by
      rw [show Real.exp 1*(Real.log (Real.log P) + |M| + C) =
        Real.exp 1*(|M| + C)+Real.log (Real.log P)*Real.exp 1 by ring,
        Real.exp_add,← Real.rpow_def_of_pos hlogpos]
theorem xmG (k:ℕ) {v ε:ℝ} (hv:1≤v) (hε:0 < ε) :
    (Real.log v)^k≤((k.factorial:ℝ)/ε^k)*v^ε:=by
  have hv0:0 < v:=lt_of_lt_of_le zero_lt_one hv
  have hfact:(0:ℝ) < k.factorial:=by exact_mod_cast k.factorial_pos
  have h:=(div_le_iff₀ hfact).mp
    (Real.pow_div_factorial_le_exp (ε*Real.log v) (mul_nonneg hε.le (Real.log_nonneg hv)) k)
  have hexp:Real.exp (ε*Real.log v)=v^ε:=by
    rw [Real.rpow_def_of_pos hv0,mul_comm]
  rw [mul_pow,hexp] at h
  calc
    (Real.log v)^k≤(v^ε*(k.factorial:ℝ))/ε^k:=
      (le_div_iff₀ (pow_pos hε k)).mpr (by nlinarith [h])
    _ = _:=by ring
theorem xhH (E S:Finset ℕ) (k:ℕ)
    (z:ℝ) {ε:ℝ} (hε:0 < ε) :
    (∑ n ∈ S,|xaY E z n| / (n:ℝ)*(Real.log n)^k) ≤
      ((k.factorial:ℝ)/ε^k) *
        ∑ n ∈ S,|xaY E z n| / (n:ℝ)^(1 - ε):=by
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  by_cases hn0:n=0
  · simp [hn0]
  have hnpos:(0:ℝ) < n:=by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hn1:(1:ℝ)≤n:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  calc
    _≤(|xaY E z n| / (n:ℝ)) *
        (((k.factorial:ℝ)/ε^k)*(n:ℝ)^ε):=
      mul_le_mul_of_nonneg_left (xmG k hn1 hε) (by positivity)
    _ = _:=by
      rw [Real.rpow_sub hnpos,Real.rpow_one]
      field_simp
theorem xpE
    (hM:PI.xao) :
    ∃ A:ℝ,0 < A ∧ ∀ (P:ℕ) (S:Finset ℕ) (z:ℝ) (k:ℕ),
      2≤P → 1≤Real.log P → 0≤z → z≤1/2 →
      (∑ n ∈ S,|xaY (Nat.primesLE P) z n| / (n:ℝ) *
        (Real.log n)^k) ≤
        A*(k.factorial:ℝ)*(Real.log P)^(Real.exp 1+k):=by
  obtain ⟨A,hA,hbound⟩:=xpH hM
  refine ⟨A,hA,fun P S z k hP hlog hz hzhalf => ?_⟩
  have hlogpos:0 < Real.log P:=by linarith
  calc
    _≤((k.factorial:ℝ)/(1/Real.log P)^k) *
        ∑ n ∈ S,|xaY (Nat.primesLE P) z n| /
          (n:ℝ)^(1 - 1/Real.log P):=
      xhH _ _ k z (by positivity)
    _≤((k.factorial:ℝ)/(1/Real.log P)^k) *
        (A*(Real.log P)^(Real.exp 1)):=
      mul_le_mul_of_nonneg_left (hbound P S z hP hlog hz hzhalf) (by positivity)
    _ = _:=by
      rw [Real.rpow_add hlogpos,Real.rpow_natCast]
      simp only [one_div,inv_pow,div_inv_eq_mul]
      ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xdi (E:Finset ℕ) (z:ℝ) (k n:ℕ):ℝ:=
  xaY E z n/(n:ℝ)*(Real.log n)^k
noncomputable def xdA (E:Finset ℕ) (z:ℝ) (k:ℕ):ℝ:=
  ∑' n,xdi E z k n
theorem xge (E:Finset ℕ) (z:ℝ) (k n:ℕ) :
    ‖xdi E z k n‖ =
      |xaY E z n| / (n:ℝ)*(Real.log n)^k:=by
  rw [xdi,Real.norm_eq_abs,abs_mul,abs_div,
    abs_of_nonneg (Nat.cast_nonneg n:(0:ℝ)≤n),
    abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) k)]
theorem xkd (E:Finset ℕ) {z:ℝ}
    (hz:0≤z) (hz1:z < 1) (k:ℕ) :
    Summable (fun n => ‖xdi E z k n‖):=by
  have hbase:=(xhF E hz hz1 (by norm_num:(0:ℝ)≤1/2)).summable
  have hdom:Summable (fun n => ((k.factorial:ℝ)/(1/2:ℝ)^k) *
      (|xaY E z n| / (n:ℝ)^(1 - (1/2:ℝ)))):=by
    simpa only [show (1:ℝ) - 1/2=1/2 by norm_num] using
      hbase.mul_left ((k.factorial:ℝ)/(1/2:ℝ)^k)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hdom
  intro n
  rw [xge]
  simpa using xhH E {n} k z (by norm_num:(0:ℝ) < 1/2)
theorem xkc (E:Finset ℕ) {z:ℝ} (hz : |z| < 1) :
    xdA E z 0 =
      ∏ p ∈ E with p.Prime,(1+z/(p:ℝ))⁻¹:=by
  simpa [xdA,xdi] using
    (xpI E hz).tsum_eq
theorem xkb
    (hM:PI.xao) :
    ∃ A:ℝ,0 < A ∧ ∀ (P:ℕ) (z:ℝ) (k:ℕ),
      2≤P → 1≤Real.log P → 0≤z → z≤1/2 →
      |xdA (Nat.primesLE P) z k| ≤
        A*(k.factorial:ℝ)*(Real.log P)^(Real.exp 1+k):=by
  obtain ⟨A,hA,hbound⟩:=xpE hM
  refine ⟨A,hA,fun P z k hP hlog hz hzhalf => ?_⟩
  have hsum:=xkd (Nat.primesLE P) hz (by linarith) k
  have hnorm:=hsum.tsum_le_of_sum_le (fun S => by
    simpa only [xge] using hbound P S z k hP hlog hz hzhalf)
  calc
    _ = ‖∑' n,xdi (Nat.primesLE P) z k n‖:=by
      rw [Real.norm_eq_abs,xdA]
    _ ≤ ∑' n,‖xdi (Nat.primesLE P) z k n‖:=norm_tsum_le_tsum_norm hsum
    _ ≤ _:=hnorm
end JD
end OAI

namespace OAI
namespace JD
open Finset Set
noncomputable def xdH (a:ℝ) (k:ℕ):ℝ:=
  (k.factorial:ℝ)⁻¹ *
    iteratedDerivWithin k (fun t:ℝ => (1 - t)^a) (Icc 0 (1/2)) 0
@[simp] theorem shiftCoeffZero (a:ℝ):xdH a 0=1:=by simp [xdH]
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xdp (c:ℕ → ℝ) (E:Finset ℕ) (z:ℝ) (ν:ℕ):ℝ:=
  ∑ j ∈ range (ν+1),c j*xdH (z - 1 - j) (ν - j) *
    xdA E z (ν - j)
theorem xoa (c:ℕ → ℝ) (E:Finset ℕ) {z:ℝ} (hz : |z| < 1) :
    xdp c E z 0=c 0 *
      ∏ p ∈ E with p.Prime,(1+z/(p:ℝ))⁻¹:=by
  simp [xdp,xkc E hz]
theorem xnZ
    (hM:PI.xao) (c:ℕ → ℝ)
    {z:ℝ} (hz:0≤z) (hzhalf:z≤1/2) (ν:ℕ) :
    ∃ C:ℝ,0≤C ∧ ∀ P:ℕ,2≤P → 1≤Real.log P →
      |xdp c (Nat.primesLE P) z ν| ≤
        C*(Real.log P)^(Real.exp 1+ν):=by
  obtain ⟨A,hA,hmom⟩:=xkb hM
  let C:=∑ j ∈ range (ν+1),
    |c j*xdH (z - 1 - j) (ν - j)| * A*((ν - j).factorial:ℝ)
  have hC:0≤C:=sum_nonneg (fun _ _ => by positivity)
  refine ⟨C,hC,fun P hP hlog => ?_⟩
  unfold xdp
  calc
    _ ≤ ∑ j ∈ range (ν+1),
        |c j*xdH (z - 1 - j) (ν - j) *
          xdA (Nat.primesLE P) z (ν - j)|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (ν+1),
        (|c j*xdH (z - 1 - j) (ν - j)| * A*((ν - j).factorial:ℝ)) *
          (Real.log P)^(Real.exp 1+ν):=by
      apply sum_le_sum
      intro j hj
      rw [abs_mul]
      have hpow:(Real.log P)^(Real.exp 1+(ν - j:ℕ)) ≤
          (Real.log P)^(Real.exp 1+ν):=by
        apply Real.rpow_le_rpow_of_exponent_le hlog
        have hsub:((ν - j:ℕ):ℝ) ≤ ν:=by exact_mod_cast Nat.sub_le ν j
        linarith
      calc
        _ ≤ |c j*xdH (z - 1 - j) (ν - j)| *
            (A*((ν - j).factorial:ℝ)*(Real.log P)^(Real.exp 1+(ν - j:ℕ))):=
          mul_le_mul_of_nonneg_left (hmom P z (ν - j) hP hlog hz hzhalf) (abs_nonneg _)
        _ ≤ |c j*xdH (z - 1 - j) (ν - j)| *
            (A*((ν - j).factorial:ℝ)*(Real.log P)^(Real.exp 1+ν)):=by
          gcongr
        _ = _:=by ring
    _ = _:=by rw [← sum_mul]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xeH (z:ℝ) (P:ℕ):ℝ:=
  xaL z * ∏ p ∈ Nat.primesLE P,(1+z/(p:ℝ))⁻¹
theorem xoc {z:ℝ} (hz:0≤z) (P:ℕ) :
    xeH z P*(Real.log P)^z =
      (xaL z / ∏ p ∈ Nat.primesLE P,xbD z p) *
        (Real.log P * ∏ p ∈ Nat.primesLE P,(1 - 1/(p:ℝ)))^z:=by
  let S:=Nat.primesLE P
  have hlocal (p:ℕ) (hp:p ∈ S):0 < 1 - 1/(p:ℝ):=by
    have hprime:=(Nat.mem_primesLE.mp hp).2
    have hp0:(0:ℝ) < p:=by exact_mod_cast hprime.pos
    have hp1:(1:ℝ) < p:=by exact_mod_cast hprime.one_lt
    have hh:=(div_lt_one hp0).mpr hp1
    linarith
  have hU:0 < ∏ p ∈ S,(1 - 1/(p:ℝ)):=prod_pos hlocal
  have hA:0 < ∏ p ∈ S,(1+z/(p:ℝ)):=by
    apply prod_pos
    intro p hp
    have hp0:(0:ℝ) < p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
    have hh:=div_nonneg hz hp0.le
    linarith
  have hF:(∏ p ∈ S,xbD z p) =
      (∏ p ∈ S,(1+z/(p:ℝ)))*(∏ p ∈ S,(1 - 1/(p:ℝ)))^z:=by
    simp only [xbD,prod_mul_distrib]
    rw [Real.finsetProd_rpow S _ (fun p hp => (hlocal p hp).le)]
  change (xaL z * ∏ p ∈ S,(1+z/(p:ℝ))⁻¹) *
    (Real.log P)^z=(xaL z / ∏ p ∈ S,xbD z p) *
      (Real.log P * ∏ p ∈ S,(1 - 1/(p:ℝ)))^z
  rw [hF,Real.mul_rpow (Real.log_natCast_nonneg P) hU.le,prod_inv_distrib]
  have hUz:=(Real.rpow_pos_of_pos hU z).ne'
  field_simp [hA.ne',hUz]
theorem xod
    (hM:PI.xaM) {z:ℝ}
    (hz:0 < z) (hz1:z≤1) :
    Tendsto (fun P => xeH z P*(Real.log P)^z) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)):=by
  let G:=∏' p : {p:ℕ // p.Prime},xbD z p
  have hG:0 < G:=by
    dsimp only [G]
    rw [← xhK]
    exact xpS hz.le hz1
  have hprod:Tendsto (fun P:ℕ => Real.log P *
      ∏ p ∈ Nat.primesLE P,(1 - 1/(p:ℝ))) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))):=by
    simpa only [← xdE,Function.comp_def,Nat.floor_natCast] using
      hM.comp tendsto_natCast_atTop_atTop
  have h:=((tendsto_const_nhds:Tendsto (fun _:ℕ => xaL z) atTop
      (𝓝 (xaL z))).div
        (xpR hz.le hz1) hG.ne').mul
          (hprod.rpow_const (Or.inr hz.le))
  have hconstant:xaL z/G *
      Real.exp (-Real.eulerMascheroniConstant)^z =
        Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z:=by
    change (G/Real.Gamma z)/G*_ = _
    rw [← Real.exp_mul]
    field_simp [hG.ne',(Real.Gamma_pos_of_pos hz).ne']
  rw [hconstant] at h
  exact h.congr' (Eventually.of_forall (fun P => (xoc hz.le P).symm))
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xbe (c:ℕ → ℝ) (z:ℝ) (j B:ℕ):ℝ:=
  xaz (xab B) z *
    xdp c (Nat.primesLE (xac B)) z j*(B:ℝ)^(z - j)
theorem xnd (E:Finset ℕ) (hE : ∀ p ∈ E,p.Prime)
    {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    0≤xaz E z ∧ xaz E z≤1:=by
  have hlocal (p:ℕ) (hp:p ∈ E):0≤1 - z/(p:ℝ) ∧ 1 - z/(p:ℝ)≤1:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hE p hp).pos
    have hp1:(1:ℝ)≤p:=by exact_mod_cast (hE p hp).one_le
    have hdiv:z/(p:ℝ)≤1:=(div_le_one hp0).mpr (hz1.trans hp1)
    constructor
    · linarith
    · linarith [div_nonneg hz hp0.le]
  exact ⟨prod_nonneg (fun p hp => (hlocal p hp).1),
    prod_le_one (fun p hp => (hlocal p hp).1) (fun p hp => (hlocal p hp).2)⟩
theorem xbX (B:ℕ) : ∀ p ∈ xab B,p.Prime:=by
  intro p hp
  exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
theorem xob (c:ℕ → ℝ) {z:ℝ}
    (hc:c 0=xaL z) (hz : |z| < 1) (P:ℕ) :
    xdp c (Nat.primesLE P) z 0=xeH z P:=by
  rw [xoa c _ hz,hc]
  have hp:(Nat.primesLE P).filter Nat.Prime=Nat.primesLE P:=
    filter_true_of_mem (fun p hp => (Nat.mem_primesLE.mp hp).2)
  simp only [xeH,hp]
theorem xdu {B:ℕ} (hB:1 < B) :
    xaq B*Real.log (xac B)=B:=by
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  have hlog:Real.log B ≠ 0:=(Real.log_pos hBreal).ne'
  simp only [xaq,xac,Nat.cast_pow,Real.log_pow]
  norm_num
  field_simp
theorem xhw
    (hM:PI.xao)
    (hMP:PI.xaM)
    (c:ℕ → ℝ) {z:ℝ} (hc:c 0=xaL z)
    (hz:0 < z) (hz1:z < 1) :
    Tendsto (fun B => xbe c z 0 B) atTop
      (𝓝 ((4:ℝ)^(-z) *
        (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z))):=by
  have hlead:=(xod hMP hz hz1.le).comp xdN
  have h:=(xeh hM hz.le hz1.le).mul hlead
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with B hB
  have hR:0≤xaq B:=(xcS hB).le
  have hlog:0≤Real.log (xac B):=Real.log_natCast_nonneg _
  have hpow:(xaq B)^z*(Real.log (xac B))^z=(B:ℝ)^z:=by
    rw [← Real.mul_rpow hR hlog,xdu hB]
  unfold xbe
  rw [Nat.cast_zero,sub_zero,
    xob c hc (by rwa [abs_of_pos hz])]
  dsimp only [Function.comp_def]
  rw [mul_mul_mul_comm,hpow]
theorem xhv
    (hM:PI.xao)
    (c:ℕ → ℝ) {z:ℝ} (hz:0≤z) (hzhalf:z≤1/2) (j:ℕ) :
    Tendsto (fun B => xbe c z (j+1) B) atTop (𝓝 0):=by
  obtain ⟨C,hC,hbound⟩:=xnZ hM c hz hzhalf (j+1)
  let a:ℝ:=(j+1:ℕ) - z
  let r:ℝ:=Real.exp 1+(j+1:ℕ)
  have ha:0 < a:=by dsimp [a]; push_cast; linarith [Nat.cast_nonneg j (α:=ℝ)]
  have hlimit:=((xgY r ha).const_mul
    (C*(1000:ℝ)^r)).comp tendsto_natCast_atTop_atTop
  simp only [mul_zero] at hlimit
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlimit
  have hP : ∀ᶠ B:ℕ in atTop,2≤xac B:=
    xdN.eventually (eventually_ge_atTop 2)
  have hlogP : ∀ᶠ B:ℕ in atTop,1≤Real.log (xac B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xdN)).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hP,hlogP,eventually_gt_atTop 1] with B hp hlog hB
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  have hB0:(0:ℝ) < B:=by linarith
  have hQ:=xnd _ (xbX B) hz (by linarith:z≤1)
  have hb:=hbound (xac B) hp hlog
  rw [Real.norm_eq_abs,xbe,abs_mul,abs_mul,
    abs_of_nonneg hQ.1,abs_of_pos (Real.rpow_pos_of_pos hB0 _)]
  calc
    _≤1*(C*(Real.log (xac B))^(Real.exp 1+(j+1:ℕ))) *
        (B:ℝ)^(z - (j+1:ℕ)):=by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hQ.2 hb (abs_nonneg _) (by norm_num)) (Real.rpow_nonneg hB0.le _)
    _=C*(1000:ℝ)^r*((Real.log B)^r/(B:ℝ)^a):=by
      have hcut:Real.log (xac B)=1000*Real.log B:=by
        simp only [xac,Nat.cast_pow,Real.log_pow]; norm_num
      rw [one_mul,hcut,Real.mul_rpow (by norm_num:(0:ℝ)≤1000) (Real.log_pos hBreal).le]
      have hexp:z - (j+1:ℕ) = -a:=by dsimp [a]; ring
      rw [hexp,Real.rpow_neg hB0.le]
      dsimp [r]
      ring
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xft (c:ℕ → ℝ) (E:Finset ℕ)
    (z:ℝ) (H:ℕ) (L:ℝ):ℝ:=
  ∑ j ∈ range (H+1),xdp c E z j *
    (L^(z - 1 - j)+(z - 1 - j)*L^(z - 2 - j))
noncomputable def xdq (c:ℕ → ℝ) (z:ℝ) (H B:ℕ) (s:ℝ):ℝ:=
  (∑ j ∈ range (H+1),xbe c z j B*s^(z - 1 - j)) +
    ∑ j ∈ range (H+1),
      (xbe c z j B/B*(z - 1 - j))*s^(z - 2 - j)
theorem xoF (c:ℕ → ℝ) (z:ℝ) (H B:ℕ) {s:ℝ}
    (hB:0 < B) (hs:0 < s) :
    xdq c z H B s =
      B*xaz (xab B) z *
        xft c (Nat.primesLE (xac B)) z H (B*s):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  unfold xdq xft
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold xbe
  have hfirst:(B:ℝ)^(z - j)=B*(B:ℝ)^(z - 1 - j):=by
    rw [show z - (j:ℝ)=1+(z - 1 - j) by ring,Real.rpow_add hB0,Real.rpow_one]
  have hsecond:(B:ℝ)^(z - 1 - j)=B*(B:ℝ)^(z - 2 - j):=by
    rw [show z - 1 - (j:ℝ)=1+(z - 2 - j) by ring,Real.rpow_add hB0,Real.rpow_one]
  rw [Real.mul_rpow hB0.le hs.le,Real.mul_rpow hB0.le hs.le,hfirst]
  have hBn:(B:ℝ) ≠ 0:=hB0.ne'
  field_simp
  rw [hsecond]
  ring
theorem xoC {a δ c:ℝ} {u:ℕ → ℝ}
    (ha:a≤0) (hδ:0 < δ) (hu:Tendsto u atTop (𝓝 c)) :
    TendstoUniformlyOn (fun (B:ℕ) (s:ℝ) => u B*s^a)
      (fun s => c*s^a) atTop (Set.Ici δ):=by
  have hnorm:Tendsto (fun n:ℕ => |u n - c| * δ^a) atTop (𝓝 0):=by
    simpa using ((hu.sub_const c).abs.mul_const (δ^a))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hsmall:=hnorm.eventually (eventually_lt_nhds hε)
  filter_upwards [hsmall] with B hB
  intro s hs
  have hs0:0 < s:=hδ.trans_le hs
  have hp:=Real.rpow_le_rpow_of_nonpos hδ hs ha
  calc
    dist (c*s^a) (u B*s^a) = |u B - c| * s^a:=by
      rw [Real.dist_eq,← sub_mul,abs_mul,abs_sub_comm,
        abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    _ ≤ |u B - c| * δ^a:=mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    _ < ε:=hB
theorem xet (S:Finset ℕ) (a c:ℕ → ℝ) (u:ℕ → ℕ → ℝ)
    {δ:ℝ} (hδ:0 < δ) (ha : ∀ j ∈ S,a j≤0)
    (hu : ∀ j ∈ S,Tendsto (fun B => u B j) atTop (𝓝 (c j))) :
    TendstoUniformlyOn (fun B s => ∑ j ∈ S,u B j*s^a j)
      (fun s => ∑ j ∈ S,c j*s^a j) atTop (Set.Ici δ):=by
  induction S using Finset.induction_on with
  | empty =>
      simpa using (tendsto_const_nhds:Tendsto (fun _:ℕ => (0:ℝ)) atTop (𝓝 0)).tendstoUniformlyOn_const (Set.Ici δ)
  | @insert i S hi ih =>
      have hfirst:=xoC (ha i (mem_insert_self i S)) hδ (hu i (mem_insert_self i S))
      have hrest:=ih (fun j hj => ha j (mem_insert_of_mem hj))
        (fun j hj => hu j (mem_insert_of_mem hj))
      convert! hfirst.add hrest using 1 <;> ext <;> simp [sum_insert hi]
theorem xoG
    (hM:PI.xao)
    (hMP:PI.xaM)
    (c:ℕ → ℝ) {z δ:ℝ} (hc:c 0=xaL z)
    (hz:0 < z) (hzhalf:z≤1/2) (hδ:0 < δ) (H:ℕ) :
    TendstoUniformlyOn (fun B s => xdq c z H B s)
      (fun s => ((4:ℝ)^(-z) *
        (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z))*s^(z - 1))
      atTop (Set.Ici δ):=by
  let k:=(4:ℝ)^(-z)*(Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)
  let b:ℕ → ℝ:=fun j => if j=0 then k else 0
  have hcoef (j:ℕ):Tendsto (fun B => xbe c z j B) atTop (𝓝 (b j)):=by
    cases j with
    | zero => exact xhw hM hMP c hc hz (by linarith)
    | succ j => simpa [b] using xhv hM c hz.le hzhalf j
  have hfirst:=xet (range (H+1)) (fun j => z - 1 - j) b
    (fun B j => xbe c z j B) hδ
    (fun j _ => by linarith [Nat.cast_nonneg j (α:=ℝ)]) (fun j _ => hcoef j)
  have hsecond:=xet (range (H+1)) (fun j => z - 2 - j) (fun _ => 0)
    (fun B j => xbe c z j B/B*(z - 1 - j)) hδ
    (fun j _ => by linarith [Nat.cast_nonneg j (α:=ℝ)]) (fun j _ => by
      simpa using ((hcoef j).div_atTop tendsto_natCast_atTop_atTop).mul_const (z - 1 - j))
  convert! hfirst.add hsecond using 1
  · funext s
    simp [b,k]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xfw (c:ℕ → ℝ) (z:ℝ) (H B:ℕ) (s:ℝ):ℝ:=
  (∑ j ∈ range (H+1),(xbe c z j B*(z - 1 - j))*s^(z - 2 - j)) +
    ∑ j ∈ range (H+1),
      (xbe c z j B/B*(z - 1 - j)*(z - 2 - j))*s^(z - 3 - j)
theorem xlV (c:ℕ → ℝ) (z:ℝ) (H B:ℕ)
    {s:ℝ} (hs:0 < s) :
    HasDerivAt (xdq c z H B) (xfw c z H B s) s:=by
  have hfirst : ∀ j ∈ range (H+1),
      HasDerivAt (fun t => xbe c z j B*t^(z - 1 - j))
        ((xbe c z j B*(z - 1 - j))*s^(z - 2 - j)) s:=by
    intro j _
    convert! (Real.hasDerivAt_rpow_const (p:=z - 1 - j) (Or.inl hs.ne')).const_mul
      (xbe c z j B) using 1
    rw [show z - 1 - (j:ℝ) - 1=z - 2 - j by ring]
    ring
  have hsecond : ∀ j ∈ range (H+1),
      HasDerivAt (fun t => (xbe c z j B/B*(z - 1 - j))*t^(z - 2 - j))
        ((xbe c z j B/B*(z - 1 - j)*(z - 2 - j))*s^(z - 3 - j)) s:=by
    intro j _
    convert! (Real.hasDerivAt_rpow_const (p:=z - 2 - j) (Or.inl hs.ne')).const_mul
      (xbe c z j B/B*(z - 1 - j)) using 1
    rw [show z - 2 - (j:ℝ) - 1=z - 3 - j by ring]
    ring
  exact (HasDerivAt.fun_sum hfirst).add (HasDerivAt.fun_sum hsecond)
theorem xoD
    (hM:PI.xao)
    (hMP:PI.xaM)
    (c:ℕ → ℝ) {z δ:ℝ} (hc:c 0=xaL z)
    (hz:0 < z) (hzhalf:z≤1/2) (hδ:0 < δ) (H:ℕ) :
    TendstoUniformlyOn (fun B s => xfw c z H B s)
      (fun s => ((4:ℝ)^(-z) *
        (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)) *
          (z - 1)*s^(z - 2)) atTop (Set.Ici δ):=by
  let k:=(4:ℝ)^(-z)*(Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)
  let b:ℕ → ℝ:=fun j => if j=0 then k else 0
  have hcoef (j:ℕ):Tendsto (fun B => xbe c z j B) atTop (𝓝 (b j)):=by
    cases j with
    | zero => exact xhw hM hMP c hc hz (by linarith)
    | succ j => simpa [b] using xhv hM c hz.le hzhalf j
  have hfirst:=xet (range (H+1)) (fun j => z - 2 - j)
    (fun j => b j*(z - 1 - j)) (fun B j => xbe c z j B*(z - 1 - j))
    hδ (fun j _ => by linarith [Nat.cast_nonneg j (α:=ℝ)])
    (fun j _ => (hcoef j).mul_const _)
  have hsecond:=xet (range (H+1)) (fun j => z - 3 - j) (fun _ => 0)
    (fun B j => xbe c z j B/B*(z - 1 - j)*(z - 2 - j)) hδ
    (fun j _ => by linarith [Nat.cast_nonneg j (α:=ℝ)]) (fun j _ => by
      simpa using (((hcoef j).div_atTop tendsto_natCast_atTop_atTop).mul_const
        (z - 1 - j)).mul_const (z - 2 - j))
  convert! hfirst.add hsecond using 1
  · funext s
    simp [b,k]
end JD
end OAI

namespace OAI
namespace JD
open scoped BigOperators
noncomputable def xcI (hit retained:Bool):ℝ:=
  if hit then xbz (1/2) retained else if retained then 0 else 1
theorem xla (hit retained:Bool) :
    0≤xcI hit retained:=by
  cases hit <;> cases retained <;> norm_num [xcI,xbz]
theorem xlb (hit:Bool) : ∑ retained,xcI hit retained=1:=by
  cases hit <;> norm_num [xcI,xbz,Fintype.sum_bool]
theorem xkZ (q:ℝ) (b:Bool) :
    (∑ hit,xbz q hit*xcI hit b)=xbz (q/2) b:=by
  cases b <;> simp [xcI,xbz] <;> ring
noncomputable def xeV {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι → ℝ) (x:ι → Bool):ℝ:=xak (fun i => xbz (q i)) x
noncomputable def xcA {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x y:ι → Bool):ℝ:=xak (fun i => xcI (x i)) y
theorem xgp {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x y:ι → Bool):0≤xcA x y:=
  xgz _ (fun i => xla (x i)) y
theorem xle {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x:ι → Bool) : ∑ y,xcA x y=1:=
  xfi _ (fun i => xlb (x i))
theorem xlc {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι → ℝ) (y:ι → Bool) :
    (∑ x,xeV q x*xcA x y) =
      xeV (fun i => q i/2) y:=by
  classical
  simp only [xeV,xcA,xak,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i hit => xbz (q i) hit *
    xcI hit (y i))]
  simp_rw [xkZ]
noncomputable def xhs (Q:Finset ℕ) (y:Q → Bool):ℕ:=
  ∏ p,if y p then p.val else 1
end JD
end OAI

namespace OAI
namespace JD
open scoped BigOperators
section
variable {C E A:Type*} [Fintype C] [Fintype E] [Fintype A] [DecidableEq A]
noncomputable def xeA (v:E → ℝ) (cell:E → Option A) (a:A):ℝ:=
  ∑ e,if cell e=some a then v e else 0
omit [Fintype A] in
theorem xmO (v:E → ℝ) (cell:E → Option A)
    (hv : ∀ e,0≤v e) (a:A):0≤xeA v cell a:=by
  apply Finset.sum_nonneg
  intro e _
  split_ifs <;> [exact hv e; exact le_rfl]
theorem xmP (v:E → ℝ) (cell:E → Option A)
    (hv : ∀ e,0≤v e):(∑ a,xeA v cell a) ≤ ∑ e,v e:=by
  unfold xeA
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e _
  cases h:cell e with
  | none => simpa [h] using hv e
  | some a => simp
end
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xpN {q:ℕ}
    (χ:DirichletCharacter ℂ q) (z Y:ℝ):ℂ:=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊,(xbU z n:ℂ)*χ (n:ZMod q)
namespace PI
def xqD:Prop:=
  ∀ z:ℝ,z=1/4 ∨ z=1/2 →
    ∀ C D:ℝ,0 < C → 0≤D → ∃ K:ℝ,0≤K ∧
      ∀ Y:ℝ,3≤Y → ∀ q:ℕ,∀ [NeZero q],
        (q:ℝ)≤(Real.log Y)^C →
        ∀ χ:DirichletCharacter ℂ q,χ ≠ 1 →
          ‖xpN χ z Y‖ ≤ K*Y*(Real.log Y)^(-D)
end PI
end JD
end OAI

namespace OAI
namespace JD
open Finset
open Classical in
noncomputable def xmE {D:Type*} (B q:ℕ) (lower upper:D → ℝ)
    (n:ℕ):Option (D × (ZMod q)ˣ):=
  if hn:n.Coprime q then
    if hi : ∃ d,Real.log n/B ∈ Set.Ioc (lower d) (upper d) then
      some (hi.choose,ZMod.unitOfCoprime n hn)
    else none
  else none
end JD
end OAI

namespace OAI
namespace JD
open MeasureTheory
open scoped NNReal
noncomputable def xbO (a b x:ℝ):ℝ:=
  (min b (max a x) - a)/(b - a)
theorem xih {a b:ℝ} (hab:a < b) (x:ℝ) :
    0≤xbO a b x ∧ xbO a b x≤1:=by
  have hlo:a ≤ min b (max a x):=le_min hab.le (le_max_left _ _)
  have hhi:min b (max a x)≤b:=min_le_left _ _
  unfold xbO
  constructor
  · exact div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hab).le
  · apply (div_le_one (sub_pos.mpr hab)).mpr
    linarith
theorem xii {a b:ℝ} (hab:a < b) :
    LipschitzWith ⟨1/(b - a),by positivity⟩ (xbO a b):=by
  have hclip:=(LipschitzWith.id.const_max a).const_min b
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hc:=hclip.dist_le_mul x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hc
  change |xbO a b x - xbO a b y| ≤ (1/(b - a)) * |x - y|
  have heq:xbO a b x - xbO a b y =
      (min b (max a x) - min b (max a y))/(b - a):=by unfold xbO; ring
  rw [heq,abs_div,abs_of_pos (sub_pos.mpr hab),one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hc (sub_pos.mpr hab).le
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xas (B:ℕ):ℝ:=
  Real.log (xac B)*xaq B^(1/2:ℝ)
noncomputable def xal (B n:ℕ):ℝ:=
  xas B*xaX (Nat.primesLE (xac B)) (1/2) n
noncomputable def xbr (c:ℕ → ℝ) (H B:ℕ) (s:ℝ):ℝ:=
  xas B*xft c (Nat.primesLE (xac B)) (1/2) H (B*s)
theorem xcx (B:ℕ):0≤xas B:=by
  unfold xas
  exact mul_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg
    (div_nonneg (Nat.cast_nonneg B) (mul_nonneg (by norm_num) (Real.log_natCast_nonneg B))) _)
theorem xbc (B n:ℕ):0≤xal B n:=by
  have hs:=xcx B
  unfold xal xaX xbU
  simp only [ArithmeticFunction.coe_mk]
  split_ifs <;> positivity
theorem xjO : ∀ᶠ B:ℕ in atTop,xas B≤B:=by
  filter_upwards [xfL.eventually_ge_atTop 1,eventually_gt_atTop 1] with B hR hB
  have hp:xaq B^(1/2:ℝ)≤xaq B:=by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hR (by norm_num:(1/2:ℝ)≤1))
  calc
    xas B≤Real.log (xac B)*xaq B:=
      mul_le_mul_of_nonneg_left hp (Real.log_natCast_nonneg _)
    _=B:=by rw [mul_comm,xdu hB]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
def xbJ (Z:ℕ):Finset ℕ:=(Nat.primesLE Z).filter (fun p => 6≤p)
noncomputable def xbq (P p:ℕ):ℝ:=if p≤P then 0 else 1/2
noncomputable def xbp (P p:ℕ):ℝ:=(1 - xbq P p)/p
theorem xbx (P p:ℕ) :
    0≤xbq P p ∧ xbq P p≤1:=by
  unfold xbq
  split_ifs <;> norm_num
theorem xdG (P p:ℕ) (hp:p.Prime) :
    0≤xbp P p ∧ xbp P p≤1/(p:ℝ) ∧
      xbp P p≤1:=by
  have hp1:(1:ℝ)≤p:=by exact_mod_cast hp.one_le
  have hp0:(0:ℝ) < p:=by linarith
  have hθ:=xbx P p
  have hle:xbp P p≤1/(p:ℝ):=by
    unfold xbp
    exact div_le_div_of_nonneg_right (by linarith) hp0.le
  exact ⟨div_nonneg (by linarith) hp0.le,hle,
    hle.trans ((div_le_one hp0).mpr hp1)⟩
theorem xoi {P Z:ℕ} (hPZ:P≤Z) :
    (∑ p ∈ Nat.primesLE Z,xbp P p)=(1/2:ℝ) *
      ((∑ p ∈ Nat.primesLE Z,1/(p:ℝ))+(∑ p ∈ Nat.primesLE P,1/(p:ℝ))):=by
  classical
  have hfilter:(Nat.primesLE Z).filter (fun p => p≤P)=Nat.primesLE P:=by
    ext p
    simp only [mem_filter,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_,hp⟩,hle⟩
      exact ⟨hle,hp⟩
    · rintro ⟨hle,hp⟩
      exact ⟨⟨hle.trans hPZ,hp⟩,hle⟩
  have heq (p:ℕ):xbp P p=(1/2:ℝ)*(1/(p:ℝ)) +
      (1/2:ℝ)*(if p≤P then 1/(p:ℝ) else 0):=by
    unfold xbp xbq
    split_ifs <;> ring
  simp_rw [heq]
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,hfilter]
  ring
theorem xoh (P Z:ℕ) :
    (∑ p ∈ Nat.primesLE Z,xbp P p) ≤
      (∑ p ∈ xbJ Z,xbp P p)+6:=by
  classical
  let S:=(Nat.primesLE Z).filter (fun p => ¬6≤p)
  have hcard:S.card≤6:=by
    apply le_trans (card_le_card (show S ⊆ range 6 from fun p hp =>
      mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp hp).2)))
    simp
  have hsum:(∑ p ∈ S,xbp P p)≤6:=by
    calc
      _ ≤ ∑ _p ∈ S,(1:ℝ):=sum_le_sum (fun p hp =>
        (xdG P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
      _=S.card:=by simp
      _≤6:=by exact_mod_cast hcard
  have heq:=sum_filter_add_sum_filter_not (Nat.primesLE Z) (fun p => 6≤p)
    (xbp P)
  change (∑ p ∈ xbJ Z,xbp P p)+(∑ p ∈ S,xbp P p) = _ at heq
  linarith
noncomputable def xcf (P Z:ℕ):ℝ:=
  ∏ p ∈ xbJ Z,(1 - xbp P p)
theorem xog
    (hM:PI.xao) :
    ∃ C:ℝ,0 < C ∧ ∀ P Z:ℕ,2≤P → P≤Z →
      xcf P Z^2*Real.log P*Real.log Z≤C:=by
  obtain ⟨M,A,hA,hMertens⟩:=hM
  let K:=M - A/Real.log 2
  have hlow (N:ℕ) (hN:2≤N) :
      Real.log (Real.log N)+K ≤ ∑ p ∈ Nat.primesLE N,1/(p:ℝ):=by
    have hN2:(2:ℝ)≤N:=by exact_mod_cast hN
    have h:=(abs_le.mp (hMertens N hN2)).1
    rw [Nat.floor_natCast,← xdE] at h
    have hdiv:=div_le_div_of_nonneg_left hA (Real.log_pos (by norm_num:(1:ℝ) < 2))
      (Real.log_le_log (by norm_num) hN2)
    dsimp [K]
    linarith
  refine ⟨Real.exp (12 - 2*K),Real.exp_pos _,?_⟩
  intro P Z hP hPZ
  have hZ:2≤Z:=hP.trans hPZ
  have hlP:0 < Real.log P:=Real.log_pos (by exact_mod_cast (by omega:1 < P))
  have hlZ:0 < Real.log Z:=Real.log_pos (by exact_mod_cast (by omega:1 < Z))
  let S:=∑ p ∈ xbJ Z,xbp P p
  have hS:(1/2:ℝ)*(Real.log (Real.log P)+Real.log (Real.log Z))+K - 6≤S:=by
    have hrem:=xoh P Z
    rw [xoi hPZ] at hrem
    dsimp [S]
    linarith [hlow P hP,hlow Z hZ]
  have hd0:0≤xcf P Z:=prod_nonneg (fun p hp =>
    sub_nonneg.mpr (xdG P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
  have hd:xcf P Z≤Real.exp (-S):=by
    calc
      _ ≤ ∏ p ∈ xbJ Z,Real.exp (-xbp P p):=Finset.prod_le_prod
        (fun p hp => sub_nonneg.mpr
          (xdG P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
        (fun p _ => Real.one_sub_le_exp_neg _)
      _=Real.exp (-S):=by rw [← Real.exp_sum,sum_neg_distrib]
  calc
    _≤Real.exp (-S)^2*Real.log P*Real.log Z:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hd0 hd 2) hlP.le) hlZ.le
    _=Real.exp (-2*S+Real.log (Real.log P)+Real.log (Real.log Z)):=by
      rw [Real.exp_add,Real.exp_add,Real.exp_log hlP,Real.exp_log hlZ]
      have he:Real.exp (-S)^2=Real.exp (-2*S):=by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [he]
    _ ≤ _:=Real.exp_le_exp.mpr (by linarith)
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xjQ {B:ℕ} (hB:1 < B) :
    xas B^2=(B:ℝ)*Real.log (xac B):=by
  have hR:=xcS hB
  have hpow:(xaq B^(1/2:ℝ))^2=xaq B:=by
    rw [← Real.rpow_natCast,← Real.rpow_mul hR.le]
    norm_num
  rw [xas,mul_pow,hpow]
  have hmul:=xdu hB
  nlinarith
theorem xfu (P Z:ℕ):0≤xcf P Z:=
  prod_nonneg (fun p hp => sub_nonneg.mpr
    (xdG P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
theorem xgb
    (hM:PI.xao) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C ∧ ∀ B Z:ℕ,1 < B → xac B≤Z →
      δ*B≤Real.log Z →
      xas B*xcf (xac B) Z≤C:=by
  obtain ⟨K,hK,hbound⟩:=xog hM
  refine ⟨Real.sqrt (K/δ),Real.sqrt_pos.mpr (div_pos hK hδ),?_⟩
  intro B Z hB hPZ hlog
  have hP:2≤xac B:=by
    exact one_lt_pow₀ hB (by decide:(1000:ℕ) ≠ 0)
  have hb:=hbound (xac B) Z hP hPZ
  have hδmul:=mul_le_mul_of_nonneg_left hlog
    (mul_nonneg (sq_nonneg (xcf (xac B) Z))
      (Real.log_natCast_nonneg (xac B)))
  have hsq:(xas B*xcf (xac B) Z)^2≤K/δ:=by
    apply (le_div_iff₀ hδ).mpr
    rw [mul_pow,xjQ hB]
    nlinarith
  apply (sq_le_sq₀ (mul_nonneg (xcx B) (xfu _ _))
    (Real.sqrt_nonneg _)).mp
  rwa [Real.sq_sqrt (div_pos hK hδ).le]
noncomputable def xbT (c:ℝ) (B:ℕ):ℕ:=⌊Real.exp (c*B)⌋₊
theorem xfx {c:ℝ} (hc:0 < c) :
    ∀ᶠ B:ℕ in atTop,2≤xbT c B ∧ xac B≤xbT c B ∧
      (c/2)*B≤Real.log (xbT c B) ∧
      (xbT c B:ℝ)≤Real.exp (c*B):=by
  have hlarge : ∀ᶠ B:ℕ in atTop,2≤Real.exp ((c/2)*B):=
    (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith:0 < c/2))).eventually_ge_atTop 2
  have hpoly : ∀ᶠ B:ℕ in atTop,(B:ℝ)^1000≤Real.exp ((c/2)*B):=by
    have h:=(isLittleO_pow_exp_pos_mul_atTop 1000 (by linarith:0 < c/2)).def
      (by norm_num:(0:ℝ) < 1)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with B hB
    simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg B:(0:ℝ)≤B) 1000),
      abs_of_pos (Real.exp_pos _),one_mul] using hB
  filter_upwards [hlarge,hpoly] with B hlargeB hpolyB
  have hfloor:Real.exp ((c/2)*B)≤(xbT c B:ℝ):=by
    have heq:Real.exp (c*B)=Real.exp ((c/2)*B)^2:=by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h:=Nat.lt_floor_add_one (Real.exp (c*B))
    change Real.exp (c*B) < (xbT c B:ℝ)+1 at h
    rw [heq] at h
    nlinarith
  refine ⟨?_,?_,?_,Nat.floor_le (Real.exp_pos _).le⟩
  · exact_mod_cast hlargeB.trans hfloor
  · have h:=hpolyB.trans hfloor
    exact_mod_cast h
  · have h:=Real.log_le_log (Real.exp_pos ((c/2)*B)) hfloor
    simpa only [Real.log_exp] using h
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology BigOperators
private def xnH (q:ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun i:=(i.val:ZMod q)
  invFun a:=⟨a.val,ZMod.val_lt a⟩
  left_inv i:=by ext; exact ZMod.val_natCast_of_lt i.isLt
  right_inv a:=ZMod.natCast_zmod_val a
theorem xeG {q:ℕ} [NeZero q] (f:ZMod q → ℂ) :
    (∑ a:ZMod q,f a) = ∑ n ∈ Finset.range q,f (n:ZMod q):=by
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  exact Fintype.sum_equiv (xnH q) _ _ (fun _ => rfl)
theorem xmS {q:ℕ} (f:ZMod q → ℂ) (k r:ℕ) :
    (∑ n ∈ Finset.range (k*q+r),f (n:ZMod q)) =
      (k:ℂ)*(∑ n ∈ Finset.range q,f (n:ZMod q)) +
        ∑ n ∈ Finset.range r,f (n:ZMod q):=by
  have hshift (k n:ℕ):f ((k*q+n:ℕ):ZMod q)=f (n:ZMod q):=by
    simp
  have hblocks : ∀ k:ℕ,(∑ n ∈ Finset.range (k*q),f (n:ZMod q)) =
      (k:ℂ)*(∑ n ∈ Finset.range q,f (n:ZMod q)):=by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,Finset.sum_range_add,ih]
      simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add,
        Nat.cast_one]
      ring
  rw [Finset.sum_range_add,hblocks]
  simp only [hshift]
theorem xmT {q:ℕ} (f:ZMod q → ℂ) (N:ℕ) :
    (∑ n ∈ Finset.range N,f (n:ZMod q)) =
      (N/q:ℕ)*(∑ n ∈ Finset.range q,f (n:ZMod q)) +
        ∑ n ∈ Finset.range (N % q),f (n:ZMod q):=by
  have hsplit:N/q*q+N % q=N:=by
    simpa only [Nat.mul_comm] using Nat.div_add_mod N q
  simpa only [hsplit] using xmS f (N/q) (N % q)
end JD
end OAI

namespace OAI
namespace JD
open Finset
private theorem xny {q:ℕ} (f:ZMod q → ℝ) (N:ℕ) :
    (∑ n ∈ range N,f n) =
      (N/q:ℕ)*(∑ n ∈ range q,f n) + ∑ n ∈ range (N % q),f n:=by
  have h:=xmT (fun a => (f a:ℂ)) N
  exact_mod_cast h
theorem xhc {q:ℕ} (hq:0 < q)
    (f:ZMod q → ℝ) (hf : ∀ a,0≤f a) (N:ℕ) :
    |(∑ n ∈ range N,f n) - (N:ℝ)/q * ∑ n ∈ range q,f n| ≤
      ∑ n ∈ range q,f n:=by
  have hqR:(0:ℝ) < q:=by exact_mod_cast hq
  have hr:N % q < q:=Nat.mod_lt N hq
  have hrR:((N % q:ℕ):ℝ)≤q:=by exact_mod_cast hr.le
  have hfull:0 ≤ ∑ n ∈ range q,f n:=sum_nonneg (fun n _ => hf n)
  have hpart:0 ≤ ∑ n ∈ range (N % q),f n:=sum_nonneg (fun n _ => hf n)
  have hle:(∑ n ∈ range (N % q),f n) ≤ ∑ n ∈ range q,f n:=
    sum_le_sum_of_subset_of_nonneg (range_mono hr.le) (fun n _ _ => hf n)
  have hcoef:0≤((N % q:ℕ):ℝ)/q:=by positivity
  have hcoef1:((N % q:ℕ):ℝ)/q≤1:=(div_le_one hqR).mpr hrR
  have hdecomp:(N:ℝ)=(N/q:ℕ)*(q:ℝ)+(N % q:ℕ):=by
    exact_mod_cast (by simpa only [Nat.mul_comm] using (Nat.div_add_mod N q).symm:N=N/q*q+N % q)
  rw [xny]
  have hid:(N/q:ℕ)*(∑ n ∈ range q,f n) + ∑ n ∈ range (N % q),f n -
      (N:ℝ)/q * ∑ n ∈ range q,f n =
      (∑ n ∈ range (N % q),f n) -
        ((N % q:ℕ):ℝ)/q * ∑ n ∈ range q,f n:=by
    rw [hdecomp]
    field_simp
    ring
  rw [hid,abs_le]
  constructor <;> nlinarith
theorem xmM {q:ℕ} (hq:0 < q)
    (f:ZMod q → ℝ) (hf : ∀ a,0≤f a) {a b:ℕ} (hab:a≤b) :
    |(∑ n ∈ Ico a b,f n) - ((b:ℝ) - a)/q * ∑ n ∈ range q,f n| ≤
      2 * ∑ n ∈ range q,f n:=by
  have ha:=xhc hq f hf a
  have hb:=xhc hq f hf b
  rw [sum_Ico_eq_sub (fun n:ℕ => f (n:ZMod q)) hab]
  calc
    _ = |((∑ n ∈ range b,f n) - (b:ℝ)/q * ∑ n ∈ range q,f n) -
        ((∑ n ∈ range a,f n) - (a:ℝ)/q * ∑ n ∈ range q,f n)|:=by
      congr 1
      ring
    _ ≤ _:=abs_sub _ _
    _ ≤ _:=by linarith
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xkx {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι → ℕ) [∀ i,NeZero (m i)] (hm : ∀ i,0 < m i)
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (f : ∀ i,ZMod (m i) → ℝ) :
    (∑ n ∈ range (∏ i,m i),∏ i,f i (n:ZMod (m i))) =
      ∏ i,∑ a:ZMod (m i),f i a:=by
  classical
  let:NeZero (∏ i,m i):=⟨prod_ne_zero_iff.mpr (fun i _ => (hm i).ne')⟩
  let e:=ZMod.prodEquivPi m hcop
  have hsum:(∑ a:ZMod (∏ i,m i),∏ i,f i (e a i)) =
      ∏ i,∑ b:ZMod (m i),f i b:=by
    rw [Fintype.sum_equiv e.toEquiv (fun a => ∏ i,f i (e a i))
      (fun b => ∏ i,f i (b i)) (fun _ => rfl)]
    exact (Fintype.prod_sum f).symm
  have hperiod:(∑ a:ZMod (∏ i,m i),∏ i,f i (e a i)) =
      ∑ n ∈ range (∏ i,m i),∏ i,f i (n:ZMod (m i)):=by
    have h:=xeG (fun a:ZMod (∏ i,m i) =>
      ((∏ i,f i (e a i):ℝ):ℂ))
    have heval (n:ℕ):e (n:ZMod (∏ i,m i))=(n : ∀ i,ZMod (m i)):=
      map_natCast e n
    simp only [heval,Pi.natCast_apply] at h
    exact_mod_cast h
  exact hperiod.symm.trans hsum
theorem xkz {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι → ℕ) (hm : ∀ i,0 < m i)
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (A : ∀ i,Finset (ZMod (m i))) :
    (∑ n ∈ range (∏ i,m i),
      if ∀ i,(n:ZMod (m i)) ∈ A i then (1:ℝ) else 0) =
      ∏ i,((A i).card:ℝ):=by
  classical
  have hind (n:ℕ):(∏ i,if (n:ZMod (m i)) ∈ A i then (1:ℝ) else 0) =
      if ∀ i,(n:ZMod (m i)) ∈ A i then 1 else 0:=by
    split_ifs with h
    · exact prod_eq_one (fun i _ => if_pos (h i))
    · push Not at h
      obtain ⟨i,hi⟩:=h
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  simp_rw [← hind]
  let : ∀ i,NeZero (m i):=fun i => ⟨(hm i).ne'⟩
  rw [xkx m hm hcop (fun i a => if a ∈ A i then (1:ℝ) else 0)]
  apply prod_congr rfl
  intro i _
  let:NeZero (m i):=⟨(hm i).ne'⟩
  simp
theorem xky {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι → ℕ) (hm : ∀ i,0 < m i)
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (A : ∀ i,Finset (ZMod (m i))) {a b:ℕ} (hab:a≤b) :
    |(∑ n ∈ Ico a b,if ∀ i,(n:ZMod (m i)) ∈ A i then (1:ℝ) else 0) -
      ((b:ℝ) - a) * ∏ i,((A i).card:ℝ)/(m i)| ≤
        2 * ∏ i,((A i).card:ℝ):=by
  classical
  let : ∀ i,NeZero (m i):=fun i => ⟨(hm i).ne'⟩
  have hM:0 < ∏ i,m i:=prod_pos (fun i _ => hm i)
  let:NeZero (∏ i,m i):=⟨hM.ne'⟩
  let e:=ZMod.prodEquivPi m hcop
  let F:=fun n:ZMod (∏ i,m i) => if ∀ i,e n i ∈ A i then (1:ℝ) else 0
  have hF (n:ℕ):F n=if ∀ i,(n:ZMod (m i)) ∈ A i then 1 else 0:=by
    have heval:e (n:ZMod (∏ i,m i))=(n : ∀ i,ZMod (m i)):=map_natCast e n
    simp [F,heval]
  have hmass:(∑ n ∈ range (∏ i,m i),F n) = ∏ i,((A i).card:ℝ):=by
    simp_rw [hF]
    exact xkz m hm hcop A
  have h:=xmM hM F
    (fun n => by dsimp [F]; split_ifs <;> norm_num) hab
  rw [hmass] at h
  simp_rw [hF] at h
  convert! h using 1
  congr 2
  rw [prod_div_distrib,Nat.cast_prod]
  ring
theorem xnp (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (A : ∀ p:ℕ,Finset (ZMod p)) {a b:ℕ} (hab:a≤b) :
    |(∑ n ∈ Ico a b,if ∀ p ∈ P,(n:ZMod p) ∈ A p then (1:ℝ) else 0) -
      ((b:ℝ) - a) * ∏ p ∈ P,((A p).card:ℝ)/p| ≤
        2 * ∏ p ∈ P,((A p).card:ℝ):=by
  have hcop:Pairwise (fun p q:P => (p:ℕ).Coprime (q:ℕ)):=by
    intro p q hpq
    exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  have h:=xky (fun p:P => (p:ℕ))
    (fun p => (hP p p.property).pos) hcop (fun p => A p) hab
  simpa only [P.prod_coe_sort (fun p:ℕ => ((A p).card:ℝ)/p),
    P.prod_coe_sort (fun p:ℕ => ((A p).card:ℝ)),Subtype.forall] using h
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xbi {ι:Type*} [DecidableEq ι]
    (S E:Finset ι):ℝ:=if Disjoint S E then 1 else 0
private theorem xik {ι:Type*} [DecidableEq ι]
    (S E:Finset ι):xbi S E = ∏ i ∈ S,if i ∈ E then (0:ℝ) else 1:=by
  classical
  by_cases h:Disjoint S E
  · rw [xbi,if_pos h]
    symm
    apply prod_eq_one
    intro i hi
    have hn:i ∉ E:=fun he => Finset.disjoint_left.mp h hi he
    simp [hn]
  · rw [xbi,if_neg h]
    symm
    obtain ⟨i,hi,he⟩:=Finset.not_disjoint_iff.mp h
    exact prod_eq_zero hi (by simp [he])
theorem xfM {ι:Type*} [DecidableEq ι]
    (P E:Finset ι) (hE:E ⊆ P) (θ:ι → ℝ) :
    (∑ S ∈ P.powerset,xaf P (fun i => 1 - θ i) S*xbi S E) =
      ∏ i ∈ E,θ i:=by
  simp_rw [xik]
  rw [xej]
  calc
    (∏ i ∈ P,(1 - (1 - θ i)+(1 - θ i)*if i ∈ E then (0:ℝ) else 1)) =
        ∏ i ∈ P,if i ∈ E then θ i else 1:=by
      apply prod_congr rfl
      intro i _
      split_ifs <;> ring
    _ = ∏ i ∈ E,θ i:=by
      rw [← prod_subset hE]
      · apply prod_congr rfl
        intro i hi
        simp [hi]
      · intro i _ hi
        simp [hi]
theorem xnw {ι X:Type*} [DecidableEq ι] [Fintype X]
    (P:Finset ι) (E:X → Finset ι) (hE : ∀ x,E x ⊆ P)
    (w:X → ℝ) (θ:ι → ℝ) :
    (∑ S ∈ P.powerset,xaf P (fun i => 1 - θ i) S *
      ∑ x,w x*xbi S (E x)) = ∑ x,w x * ∏ i ∈ E x,θ i:=by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  calc
    (∑ S ∈ P.powerset,xaf P (fun i => 1 - θ i) S *
        (w x*xbi S (E x))) =
      w x * ∑ S ∈ P.powerset,xaf P (fun i => 1 - θ i) S *
        xbi S (E x):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro S _
      ring
    _ = _:=by rw [xfM P (E x) (hE x)]
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xeL {X:Type*} [Fintype X]
    (E:X → Finset ℕ) (w:X → ℝ) (D:Finset ℕ):ℝ:=
  ∑ x,if D ⊆ E x then w x else 0
noncomputable def xch {X:Type*} [Fintype X]
    (E:X → Finset ℕ) (w:X → ℝ) (M:ℝ) (g:ℕ → ℝ)
    (D:Finset ℕ):ℝ:=xeL E w D - M * ∏ p ∈ D,g p
def xcq (P:Finset ℕ) (g:ℕ → ℝ) (κ A z:ℝ):Prop:=
  ∀ y v:ℝ,2≤y → y≤v → v≤z →
    (∏ p ∈ P.filter (fun p:ℕ => y≤(p:ℝ) ∧ (p:ℝ)≤v),(1 - g p)⁻¹) ≤
      (Real.log v/Real.log y)^κ*Real.exp (A/Real.log y)
namespace PI
def xaK:Prop:=
  ∀ κ A:ℝ,0 < κ → 0≤A → ∃ C:ℝ,0 < C ∧
    ∀ (X:Type) [Fintype X] (P:Finset ℕ) (E:X → Finset ℕ)
      (w:X → ℝ) (M z:ℝ) (g:ℕ → ℝ),
      2≤z → 0≤M → (∀ x,0≤w x) →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ)≤z) →
      (∀ p ∈ P,0≤g p ∧ g p < 1) →
      xcq P g κ A z →
      (∑ x,w x*xbi P (E x)) ≤
        C*M*(∏ p ∈ P,(1 - g p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤z),
            |xch E w M g D|
end PI
theorem xcq.subset {P S:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hd:xcq P g κ A z) (hS:S ⊆ P)
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1) :
    xcq S g κ A z:=by
  intro y v hy hyv hvz
  apply le_trans _ (hd y v hy hyv hvz)
  apply prod_le_prod_of_subset_of_one_le
  · intro p hp
    exact mem_filter.mpr ⟨hS (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  · intro p hp
    exact inv_nonneg.mpr (by linarith [(hg p (hS (mem_filter.mp hp).1)).2])
  · intro p hp _
    exact (one_le_inv₀ (by linarith [(hg p (mem_filter.mp hp).1).2])).mpr
      (by linarith [(hg p (mem_filter.mp hp).1).1])
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xjI
    (hM:PI.xao) :
    ∃ K:ℝ,0≤K ∧ ∀ (P:Finset ℕ) (y v:ℝ),
      (∀ p ∈ P,p.Prime) → 2≤y → y≤v →
      (∑ p ∈ P.filter (fun p:ℕ => y≤(p:ℝ) ∧ (p:ℝ)≤v),
        1/(p:ℝ))≤Real.log (Real.log v/Real.log y)+K/Real.log y:=by
  obtain ⟨C,hC,hbound⟩:=xhm hM
  refine ⟨2*C+1,by positivity,?_⟩
  intro P y v hP hy hyv
  have hy0:0≤y:=by linarith
  have hly:0 < Real.log y:=Real.log_pos (by linarith)
  have hlv:0 < Real.log v:=Real.log_pos (by linarith)
  have hlogle:Real.log y≤Real.log v:=Real.log_le_log (by linarith) hyv
  have hnle:(⌊y⌋₊ : ℝ)≤y:=Nat.floor_le hy0
  have hln:Real.log y≤(⌊y⌋₊ : ℝ):=by
    linarith [Real.log_le_sub_one_of_pos (show 0 < y by linarith),Nat.lt_floor_add_one y]
  have hnpos:(0:ℝ) < ⌊y⌋₊:=hly.trans_le hln
  have hnot : ⌊y⌋₊ ∉ xaP v y:=by
    intro hn
    exact (not_lt_of_ge hnle) (mem_filter.mp hn).2
  have hsub:P.filter (fun p:ℕ => y≤(p:ℝ) ∧ (p:ℝ)≤v) ⊆
      insert ⌊y⌋₊ (xaP v y):=by
    intro p hp
    obtain ⟨hpP,hpy,hpv⟩:=mem_filter.mp hp
    by_cases hlt:y < (p:ℝ)
    · apply mem_insert_of_mem
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpv,hP p hpP⟩,hlt⟩
    · have heq:(p:ℝ)=y:=le_antisymm (le_of_not_gt hlt) hpy
      apply mem_insert.mpr
      left
      rw [← heq,Nat.floor_natCast]
  calc
    _ ≤ ∑ p ∈ insert ⌊y⌋₊ (xaP v y),1/(p:ℝ):=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _=1/(⌊y⌋₊ : ℝ) + ∑ p ∈ xaP v y,1/(p:ℝ):=sum_insert hnot
    _≤1/Real.log y +
        ((Real.log (Real.log v) - Real.log (Real.log y)) +
          (C/Real.log v+C/Real.log y)):=by
      apply add_le_add
      · exact one_div_le_one_div_of_le hly hln
      · linarith [(abs_le.mp (hbound y v hy hyv)).2]
    _≤Real.log (Real.log v/Real.log y)+(2*C+1)/Real.log y:=by
      rw [Real.log_div hlv.ne' hly.ne']
      have hd:=div_le_div_of_nonneg_left hC hly hlogle
      simp only [add_div,mul_div_assoc]
      linarith
theorem xoK
    (hM:PI.xao) {k:ℝ} (hk:0 < k) :
    ∃ A:ℝ,0≤A ∧ ∀ (P:Finset ℕ) (g:ℕ → ℝ) (z:ℝ),
      (∀ p ∈ P,p.Prime) →
      (∀ p ∈ P,0≤g p ∧ g p≤1/2 ∧ g p≤k/(p:ℝ)) →
      xcq P g (2*k) A z:=by
  obtain ⟨K,hK,hbound⟩:=xjI hM
  refine ⟨2*k*K,by positivity,?_⟩
  intro P g z hP hg y v hy hyv _
  let S:=P.filter (fun p:ℕ => y≤(p:ℝ) ∧ (p:ℝ)≤v)
  have hsub:S ⊆ P:=filter_subset _ _
  have hsum:(∑ p ∈ S,g p)≤k * ∑ p ∈ S,1/(p:ℝ):=by
    rw [mul_sum]
    exact sum_le_sum (fun p hp => by simpa only [mul_one_div] using (hg p (hsub hp)).2.2)
  calc
    _≤Real.exp (2 * ∑ p ∈ S,g p):=
      xfm S g (fun p hp => ⟨(hg p (hsub hp)).1,(hg p (hsub hp)).2.1⟩)
    _≤Real.exp (2*k *
        (Real.log (Real.log v/Real.log y)+K/Real.log y)):=by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (hbound P y v hP hy hyv) hk.le]
    _=(Real.log v/Real.log y)^(2*k) *
        Real.exp ((2*k*K)/Real.log y):=by
      have hp:0 < Real.log v/Real.log y:=
        div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))
      rw [Real.rpow_def_of_pos hp,← Real.exp_add]
      congr 1
      ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xlC (hFord:PI.xaK)
    {κ A:ℝ} (hκ:0 < κ) (hA:0≤A) :
    ∃ C:ℝ,0 < C ∧ ∀ (X:Type) [Fintype X]
      (P:Finset ℕ) (E:X → Finset ℕ) (w:X → ℝ) (M z:ℝ)
      (g θ:ℕ → ℝ),2≤z → 0≤M → (∀ x,0≤w x) →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ)≤z) → (∀ x,E x ⊆ P) →
      (∀ p ∈ P,0≤g p ∧ g p < 1) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p≤1) → xcq P g κ A z →
      (∑ x,w x * ∏ p ∈ E x,θ p) ≤
        C*M*(∏ p ∈ P,(1 - g p+g p*θ p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤z),
            |xch E w M g D|:=by
  classical
  obtain ⟨C,hC,hbound⟩:=hFord κ A hκ hA
  refine ⟨C,hC,?_⟩
  intro X _ P E w M z g θ hz hM hw hP hE hg hθ hd
  let R:=∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤z),
    |xch E w M g D|
  have hq : ∀ p ∈ P,0≤1 - θ p ∧ 1 - θ p≤1:=by
    intro p hp
    constructor <;> linarith [(hθ p hp).1,(hθ p hp).2]
  have hupper (S:Finset ℕ) (hS:S ⊆ P) :
      (∑ x,w x*xbi S (E x)) ≤
        C*M*(∏ p ∈ S,(1 - g p))+R:=by
    apply (hbound X S E w M z g hz hM hw (fun p hp => hP p (hS hp))
      (fun p hp => hg p (hS hp)) (hd.subset hS hg)).trans
    apply add_le_add le_rfl
    apply sum_le_sum_of_subset_of_nonneg
    · intro D hD
      obtain ⟨hDS,hDz⟩:=mem_filter.mp hD
      exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hDS).trans hS),hDz⟩
    · intro D _ _
      exact abs_nonneg _
  calc
    _ = ∑ S ∈ P.powerset,xaf P (fun p => 1 - θ p) S *
        ∑ x,w x*xbi S (E x):=
      (xnw P E hE w θ).symm
    _ ≤ ∑ S ∈ P.powerset,xaf P (fun p => 1 - θ p) S *
        (C*M*(∏ p ∈ S,(1 - g p))+R):=by
      apply sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_left (hupper S (mem_powerset.mp hS))
        (xcT (mem_powerset.mp hS) hq)
    _=C*M*(∑ S ∈ P.powerset,
          xaf P (fun p => 1 - θ p) S * ∏ p ∈ S,(1 - g p)) +
        R*(∑ S ∈ P.powerset,xaf P (fun p => 1 - θ p) S):=by
      simp_rw [mul_add,sum_add_distrib,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro S _ <;> ring
    _=C*M*(∏ p ∈ P,(1 - g p+g p*θ p))+R:=by
      rw [xej,xdv,mul_one]
      congr 2
      apply prod_congr rfl
      intro p _
      ring
theorem xqC
    (hFord:PI.xaK)
    (hM:PI.xao)
    {k:ℝ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (X:Type) [Fintype X]
      (P:Finset ℕ) (E:X → Finset ℕ) (w:X → ℝ) (M z:ℝ)
      (g θ:ℕ → ℝ),2≤z → 0≤M → (∀ x,0≤w x) →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ)≤z) → (∀ x,E x ⊆ P) →
      (∀ p ∈ P,0≤g p ∧ g p≤1/2 ∧ g p≤k/(p:ℝ)) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p≤1) →
      (∑ x,w x * ∏ p ∈ E x,θ p) ≤
        C*M*(∏ p ∈ P,(1 - g p+g p*θ p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤z),
            |xch E w M g D|:=by
  obtain ⟨A,hA,hdim⟩:=xoK hM hk
  obtain ⟨C,hC,hbound⟩:=xlC hFord
    (show 0 < 2*k by positivity) hA
  refine ⟨C,hC,?_⟩
  intro X _ P E w M z g θ hz hM hw hP hE hg hθ
  exact hbound X P E w M z g θ hz hM hw hP hE
    (fun p hp => ⟨(hg p hp).1,by linarith [(hg p hp).2.1]⟩) hθ
    (hdim P g z (fun p hp => (hP p hp).1) hg)
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xnn (D:Finset ℕ)
    (hD : ∀ p ∈ D,p.Prime) (k:ℕ) :
    k^D.card≤(∏ p ∈ D,p)^k:=by
  calc
    _ = ∏ _p ∈ D,k:=by simp
    _ ≤ ∏ p ∈ D,p^k:=Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
      k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (hD p hp).two_le k))
    _ = _:=prod_pow D k id
theorem xoL (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (k N:ℕ) :
    (∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p)≤N),k^D.card) ≤
      (N+1)*N^k:=by
  classical
  let S:=P.powerset.filter (fun D => (∏ p ∈ D,p)≤N)
  have hinj:Set.InjOn (fun D:Finset ℕ => ∏ p ∈ D,p) (↑S:Set (Finset ℕ)):=by
    intro D hD E hE heq
    exact xfq hP
      (mem_powerset.mp (mem_filter.mp hD).1)
      (mem_powerset.mp (mem_filter.mp hE).1) heq
  have hsub:S.image (fun D => ∏ p ∈ D,p) ⊆ range (N+1):=by
    intro d hd
    obtain ⟨D,hD,rfl⟩:=mem_image.mp hd
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hD).2)
  calc
    _ ≤ ∑ D ∈ S,(∏ p ∈ D,p)^k:=by
      apply sum_le_sum
      intro D hD
      exact xnn D
        (fun p hp => hP p (mem_powerset.mp (mem_filter.mp hD).1 hp)) k
    _ = ∑ d ∈ S.image (fun D => ∏ p ∈ D,p),d^k:=(sum_image (f:=fun d:ℕ => d^k) hinj).symm
    _ ≤ ∑ d ∈ range (N+1),d^k:=sum_le_sum_of_subset hsub
    _ ≤ ∑ _d ∈ range (N+1),N^k:=by
      apply sum_le_sum
      intro d hd
      exact Nat.pow_le_pow_left (Nat.le_of_lt_succ (mem_range.mp hd)) k
    _ = _:=by simp
theorem xoM (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (r:ℕ → ℕ) (k N:ℕ) (hr : ∀ p ∈ P,r p≤k) :
    (∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p)≤N),∏ p ∈ D,r p) ≤
      (N+1)*N^k:=by
  apply le_trans _ (xoL P hP k N)
  apply sum_le_sum
  intro D hD
  calc
    _ ≤ ∏ _p ∈ D,k:=Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
      hr p (mem_powerset.mp (mem_filter.mp hD).1 hp))
    _ = _:=by simp
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def rootEvents (P:Finset ℕ) (A : ∀ p:ℕ,Finset (ZMod p))
    (n:ℕ):Finset ℕ:=P.filter (fun p => (n:ZMod p) ∈ A p)
theorem xnV (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (A : ∀ p:ℕ,Finset (ZMod p)) {a b:ℕ} (hab:a≤b)
    {D:Finset ℕ} (hD:D ⊆ P) :
    |xch (fun n:Ico a b => rootEvents P A n) (fun _ => 1)
      ((b:ℝ) - a) (fun p => ((A p).card:ℝ)/p) D| ≤
        2 * ∏ p ∈ D,((A p).card:ℝ):=by
  classical
  have hcond (n:Ico a b):D ⊆ rootEvents P A n ↔
      ∀ p ∈ D,(n.val:ZMod p) ∈ A p:=by
    constructor
    · intro h p hp
      exact (mem_filter.mp (h hp)).2
    · intro h p hp
      exact mem_filter.mpr ⟨hD hp,h p hp⟩
  have hid:xch (fun n:Ico a b => rootEvents P A n) (fun _ => 1)
      ((b:ℝ) - a) (fun p => ((A p).card:ℝ)/p) D =
      (∑ n ∈ Ico a b,if ∀ p ∈ D,(n:ZMod p) ∈ A p then (1:ℝ) else 0) -
        ((b:ℝ) - a) * ∏ p ∈ D,((A p).card:ℝ)/p:=by
    unfold xch xeL
    simp_rw [hcond]
    rw [(Ico a b).sum_coe_sort (fun n:ℕ =>
      if ∀ p ∈ D,(n:ZMod p) ∈ A p then (1:ℝ) else 0)]
  rw [hid]
  exact xnp D (fun p hp => hP p (hD hp)) A hab
theorem xqA (hFord:PI.xaK)
    (hM:PI.xao) {k:ℝ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ) (A : ∀ p:ℕ,Finset (ZMod p))
      (θ:ℕ → ℝ) (a b:ℕ) (z:ℝ),a≤b → 2≤z →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ)≤z ∧ 2*k≤p) →
      (∀ p ∈ P,((A p).card:ℝ)≤k) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p≤1) →
      (∑ n ∈ Ico a b,∏ p ∈ rootEvents P A n,θ p) ≤
        C*((b:ℝ) - a) *
          (∏ p ∈ P,(1 - ((A p).card:ℝ)/p+((A p).card:ℝ)/p*θ p)) +
        2 * ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤z),
          ∏ p ∈ D,((A p).card:ℝ):=by
  classical
  obtain ⟨C,hC,hbound⟩:=xqC hFord hM hk
  refine ⟨C,hC,?_⟩
  intro P A θ a b z hab hz hP hA hθ
  let E:=fun n:Ico a b => rootEvents P A n
  let g:=fun p => ((A p).card:ℝ)/p
  have hg : ∀ p ∈ P,0≤g p ∧ g p≤1/2 ∧ g p≤k/(p:ℝ):=by
    intro p hp
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).1.pos
    dsimp [g]
    refine ⟨by positivity,?_,div_le_div_of_nonneg_right (hA p hp) hp0.le⟩
    apply (div_le_iff₀ hp0).mpr
    linarith [(hP p hp).2.2,hA p hp]
  have h:=hbound (Ico a b) P E (fun _ => 1) ((b:ℝ) - a) z g θ hz
    (sub_nonneg.mpr (by exact_mod_cast hab)) (by intros; norm_num)
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩)
    (fun n => filter_subset _ _) hg hθ
  simp only [one_mul] at h
  dsimp only [E,g] at h
  rw [(Ico a b).sum_coe_sort (fun n:ℕ => ∏ p ∈ rootEvents P A n,θ p)] at h
  apply h.trans
  apply add_le_add le_rfl
  rw [mul_sum]
  apply sum_le_sum
  intro D hD
  exact xnV P (fun p hp => (hP p hp).1) A hab
    (mem_powerset.mp (mem_filter.mp hD).1)
theorem xqB
    (hFord:PI.xaK)
    (hM:PI.xao) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ) (A : ∀ p:ℕ,Finset (ZMod p))
      (θ:ℕ → ℝ) (a b Z:ℕ),a≤b → 2≤Z →
      (∀ p ∈ P,p.Prime ∧ p≤Z ∧ 2*k≤p) →
      (∀ p ∈ P,(A p).card≤k) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p≤1) →
      (∑ n ∈ Ico a b,∏ p ∈ rootEvents P A n,θ p) ≤
        C*((b:ℝ) - a) *
          (∏ p ∈ P,(1 - ((A p).card:ℝ)/p+((A p).card:ℝ)/p*θ p)) +
        2*(Z+1:ℝ)*(Z:ℝ)^k:=by
  obtain ⟨C,hC,hbound⟩:=xqA hFord hM
    (show (0:ℝ) < k by exact_mod_cast hk)
  refine ⟨C,hC,?_⟩
  intro P A θ a b Z hab hZ hP hA hθ
  have h:=hbound P A θ a b Z hab (by exact_mod_cast hZ)
    (fun p hp => ⟨(hP p hp).1,by exact_mod_cast (hP p hp).2.1,
      by exact_mod_cast (hP p hp).2.2⟩)
    (fun p hp => by exact_mod_cast hA p hp) hθ
  apply h.trans
  apply add_le_add le_rfl
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have heq:P.powerset.filter (fun D => ((∏ p ∈ D,p:ℕ):ℝ)≤(Z:ℝ)) =
      P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤Z):=by
    ext D
    simp only [mem_filter,Nat.cast_le]
  rw [heq]
  exact_mod_cast xoM P (fun p hp => (hP p hp).1)
    (fun p => (A p).card) k Z hA
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xgA {ι:Type*} [Fintype ι] [DecidableEq ι]
    {Ω:ι → Type*} [∀ i,Fintype (Ω i)] (μ F : ∀ i,Ω i → ℝ) :
    (∑ ω,xak μ ω * ∏ i,F i (ω i)) =
      ∏ i,∑ x,μ i x*F i x:=by
  simp_rw [xak,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => μ i x*F i x)).symm
theorem xnv
    (hFord:PI.xaK)
    (hM:PI.xao) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ) (Ω:P → Type) [∀ p,Fintype (Ω p)]
      (μ : ∀ p,Ω p → ℝ) (A : ∀ p:P,Ω p → Finset (ZMod p.val))
      (a b Z:ℕ),a≤b → 2≤Z →
      (∀ p ∈ P,p.Prime ∧ p≤Z ∧ 2*k≤p) →
      (∀ p x,0 ≤ μ p x) → (∀ p,∑ x,μ p x=1) →
      (∀ p x,(A p x).card≤k) →
      (∑ n ∈ Ico a b,∏ p:P,∑ x,μ p x *
        (if (n:ZMod p.val) ∈ A p x then 0 else 1)) ≤
      C*((b:ℝ) - a)*(∏ p:P,∑ x,μ p x *
        (1 - ((A p x).card:ℝ)/p.val)) +
      2*(Z+1:ℝ)*(Z:ℝ)^k:=by
  classical
  obtain ⟨C,hC,hbound⟩:=xqB hFord hM hk
  refine ⟨C,hC,?_⟩
  intro P Ω _ μ A a b Z hab hZ hP hμ hμ1 hA
  let roots (ω : ∀ p,Ω p) (q:ℕ):Finset (ZMod q):=
    if hq:q ∈ P then A ⟨q,hq⟩ (ω ⟨q,hq⟩) else ∅
  have hroot (ω : ∀ p,Ω p) (p:P):roots ω p.val=A p (ω p):=by
    simp [roots,p.property]
  have hprod (ω : ∀ p,Ω p) (n:ℕ) :
      (∏ p ∈ rootEvents P (roots ω) n,(0:ℝ)) =
        ∏ p:P,if (n:ZMod p.val) ∈ A p (ω p) then 0 else 1:=by
    calc
      _ = ∏ p ∈ P,if (n:ZMod p) ∈ roots ω p then (0:ℝ) else 1:=by
        simp only [rootEvents,prod_filter]
      _ = ∏ p:P,if (n:ZMod p.val) ∈ roots ω p.val then (0:ℝ) else 1:=
        (P.prod_coe_sort (fun p:ℕ => if (n:ZMod p) ∈ roots ω p then (0:ℝ) else 1)).symm
      _ = _:=by simp_rw [hroot]
  have hpoint (ω : ∀ p,Ω p) :
      (∑ n ∈ Ico a b,∏ p:P,
        if (n:ZMod p.val) ∈ A p (ω p) then (0:ℝ) else 1) ≤
        C*((b:ℝ) - a) *
          (∏ p:P,(1 - ((A p (ω p)).card:ℝ)/p.val)) +
        2*(Z+1:ℝ)*(Z:ℝ)^k:=by
    have h:=hbound P (roots ω) (fun _ => 0) a b Z hab hZ hP
      (fun p hp => by simpa [roots,hp] using hA ⟨p,hp⟩ (ω ⟨p,hp⟩))
      (by intros; norm_num)
    simp_rw [hprod] at h
    simpa only [mul_zero,add_zero,
      ← P.prod_coe_sort (fun p:ℕ => 1 - ((roots ω p).card:ℝ)/p),hroot] using h
  calc
    _ = ∑ ω,xak μ ω*(∑ n ∈ Ico a b,∏ p:P,
        if (n:ZMod p.val) ∈ A p (ω p) then (0:ℝ) else 1):=by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro n _
      exact (xgA μ
        (fun p x => if (n:ZMod p.val) ∈ A p x then 0 else 1)).symm
    _ ≤ ∑ ω,xak μ ω *
        (C*((b:ℝ) - a)*(∏ p:P,(1 - ((A p (ω p)).card:ℝ)/p.val)) +
          2*(Z+1:ℝ)*(Z:ℝ)^k):=by
      apply sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (hpoint ω) (xgz μ hμ ω)
    _ = _:=by
      simp_rw [mul_add,sum_add_distrib]
      have hfirst:(∑ ω,xak μ ω *
          (C*((b:ℝ) - a) * ∏ p:P,(1 - ((A p (ω p)).card:ℝ)/p.val))) =
          C*((b:ℝ) - a) * ∏ p:P,∑ x,μ p x *
            (1 - ((A p x).card:ℝ)/p.val):=by
        rw [← xgA,mul_sum]
        apply sum_congr rfl
        intro ω _
        ring
      rw [hfirst,← sum_mul,xfi μ hμ1,one_mul]
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xfN {ι α:Type*} [DecidableEq ι] [DecidableEq α]
    (I:Finset ι) (root:ι → α) (θ:ι → ℝ) (x:α) :
    (∑ S ∈ I.powerset,xaf I (fun i => 1 - θ i) S *
      (if x ∈ S.image root then 0 else 1)) =
      ∏ i ∈ I.filter (fun i => root i=x),θ i:=by
  classical
  let E:=I.filter (fun i => root i=x)
  have hid (S:Finset ι) (hS:S ⊆ I) :
      xbi S E=if x ∈ S.image root then 0 else 1:=by
    have hiff:Disjoint S E ↔ x ∉ S.image root:=by
      constructor
      · intro h hx
        obtain ⟨i,hiS,hi⟩:=mem_image.mp hx
        exact disjoint_left.mp h hiS (mem_filter.mpr ⟨hS hiS,hi⟩)
      · intro h
        apply disjoint_left.mpr
        intro i hiS hiE
        exact h (mem_image.mpr ⟨i,hiS,(mem_filter.mp hiE).2⟩)
    unfold xbi
    by_cases hx:x ∈ S.image root
    · have hn : ¬ Disjoint S E:=fun h => (hiff.mp h) hx
      simp [hn,hx]
    · simp [hiff.mpr hx,hx]
  have h:=xfM I E (filter_subset _ _) θ
  apply Eq.trans _ h
  apply sum_congr rfl
  intro S hS
  rw [hid S (mem_powerset.mp hS)]
theorem xnY {α:Type*} [Fintype α] [DecidableEq α]
    (hα:0 < Fintype.card α) (T:Finset α) :
    (∑ x:α,(if x ∈ T then (0:ℝ) else 1))/Fintype.card α =
      1 - (T.card:ℝ)/Fintype.card α:=by
  have hx (x:α):(if x ∈ T then (0:ℝ) else 1) =
      1 - (if x ∈ T then (1:ℝ) else 0):=by split_ifs <;> norm_num
  simp_rw [hx]
  rw [sum_sub_distrib]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,
    sum_ite_mem,sum_const]
  have hcard:(Fintype.card α:ℝ) ≠ 0:=by exact_mod_cast hα.ne'
  simp [sub_div,hcard]
theorem xip {ι α:Type*} [DecidableEq ι]
    [Fintype α] [DecidableEq α] (hα:0 < Fintype.card α)
    (I:Finset ι) (root:ι → α) (θ:ι → ℝ) :
    (∑ S ∈ I.powerset,xaf I (fun i => 1 - θ i) S *
      (1 - ((S.image root).card:ℝ)/Fintype.card α)) =
      (∑ x:α,∏ i ∈ I.filter (fun i => root i=x),θ i)/Fintype.card α:=by
  simp_rw [← xnY hα,← mul_div_assoc]
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact xfN I root θ x
end JD
end OAI

namespace OAI
namespace JD
open Finset
open Classical in
noncomputable def xaj {α:Type*} (t:ℝ) (a x:α):ℝ:=
  if x=a then t else 1
open Classical in
theorem xqa {α:Type*} [Fintype α] (t u:ℝ) (a b:α)
    (hab:a ≠ b) :
    ∑ x:α,xaj t a x*xaj u b x =
      (Fintype.card α:ℝ) - 2+t+u:=by
  have heq (x:α):xaj t a x*xaj u b x =
      1+(if x=a then t - 1 else 0)+(if x=b then u - 1 else 0):=by
    by_cases ha:x=a <;> by_cases hb:x=b
    · exact False.elim (hab (ha.symm.trans hb))
    all_goals simp [xaj,ha,hb,hab,Ne.symm hab]
  simp_rw [heq]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xce {α:Type*} (a x:α) {t:ℝ} (ht:0≤t) :
    0≤xaj t a x:=by
  classical
  unfold xaj
  split_ifs <;> positivity
theorem xeF {α:Type*} (a x:α) {t:ℝ} (ht:t≤1) :
    xaj t a x≤1:=by
  classical
  unfold xaj
  split_ifs <;> linarith
theorem xmN {x d:ℝ} (hx:0≤x) (hxhalf:x≤1/2)
    (hd:0≤d) (hd1:d≤1) :
    1≤(1 - d*x)^3*(1+24*x):=by
  have hdx:0≤d*x:=mul_nonneg hd hx
  have hdxle:d*x≤x:=mul_le_of_le_one_left hx hd1
  have hcube:(1/8:ℝ)≤(1 - d*x)^3:=by
    have h:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1/2)
      (show (1/2:ℝ)≤1 - d*x by linarith) 3
    norm_num at h
    exact h
  have hbernoulli:1 - 3*x≤(1 - d*x)^3:=by
    have hprod:=mul_nonneg (sq_nonneg (d*x)) (show 0≤3 - d*x by linarith)
    nlinarith
  have hextra:=mul_le_mul_of_nonneg_left hcube (show 0≤24*x by positivity)
  nlinarith
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem primeProduct_dvd_iff (D:Finset ℕ) (hD : ∀ p ∈ D,p.Prime) (n:ℕ) :
    (∏ p ∈ D,p) ∣ n ↔ ∀ p ∈ D,p ∣ n:=by
  refine ⟨fun h p hp => (dvd_prod_of_mem id hp).trans h,?_⟩
  intro h
  by_cases hn:n=0
  · simp [hn]
  have hsub:D ⊆ n.primeFactors:=fun p hp => (hD p hp).mem_primeFactors (h p hp) hn
  exact (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)
open Classical in
theorem xkE (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (b:ℕ → ℝ) (n:ℕ) :
    (∏ p ∈ P,if p ∣ n then 1+b p else 1) =
      ∑ D ∈ P.powerset,if (∏ p ∈ D,p) ∣ n then ∏ p ∈ D,b p else 0:=by
  have heq (p:ℕ):(if p ∣ n then 1+b p else 1) =
      1+(if p ∣ n then b p else 0):=by split_ifs <;> simp
  simp_rw [heq]
  rw [prod_one_add]
  apply sum_congr rfl
  intro D hD
  rw [prod_ite_zero]
  simp only [primeProduct_dvd_iff D (fun p hp => hP p (mem_powerset.mp hD hp))]
open Classical in
theorem xkF (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (b:ℕ → ℝ) (hb : ∀ p ∈ P,0≤b p) (U:ℕ) :
    (∑ n ∈ Ioc 0 U,∏ p ∈ P,if p ∣ n then 1+b p else 1) ≤
      (U:ℝ) * ∏ p ∈ P,(1+b p/p):=by
  simp_rw [xkE P hP b]
  rw [sum_comm]
  calc
    _ = ∑ D ∈ P.powerset,
        ((U/(∏ p ∈ D,p):ℕ):ℝ) * ∏ p ∈ D,b p:=by
      apply sum_congr rfl
      intro D _
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ D ∈ P.powerset,((U:ℝ)/(∏ p ∈ D,p)) * ∏ p ∈ D,b p:=by
      apply sum_le_sum
      intro D hD
      apply mul_le_mul_of_nonneg_right Nat.cast_div_le
      exact prod_nonneg (fun p hp => hb p (mem_powerset.mp hD hp))
    _=(U:ℝ) * ∑ D ∈ P.powerset,∏ p ∈ D,(b p/p):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro D _
      rw [prod_div_distrib,Nat.cast_prod]
      ring
    _ = _:=by rw [← prod_one_add]
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xae (C:ℝ) (j:ℕ):ℝ:=
  ∏ p ∈ j.primeFactors,(1+C/p)
theorem xbC {C:ℝ} (hC:0≤C) (j:ℕ) :
    1≤xae C j:=by
  exact Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (div_nonneg hC (Nat.cast_nonneg p)))
theorem xgX {C:ℝ} (hC:0≤C) (r:ℕ)
    {p:ℕ} (hp:1≤p) :
    0≤(1+C/p)^r - 1 ∧
      (1+C/p)^r - 1≤((r:ℝ)*C*(1+C)^(r - 1))/p:=by
  have hp1:(1:ℝ)≤p:=by exact_mod_cast hp
  have hx:1≤1+C/p:=le_add_of_nonneg_right (div_nonneg hC (Nat.cast_nonneg p))
  have hupper:1+C/p≤1+C:=by
    linarith [div_le_self hC hp1]
  have hn:0≤(1+C/p)^r - 1:=by
    exact sub_nonneg.mpr (one_le_pow₀ hx)
  refine ⟨hn,?_⟩
  have h:=abs_pow_sub_pow_le (1+C/(p:ℝ)) 1 r
  simp only [one_pow,abs_of_nonneg hn,abs_of_nonneg (by positivity:0≤1+C/(p:ℝ)),
    abs_one,max_eq_left hx,add_sub_cancel_left,abs_of_nonneg (by positivity:0≤C/(p:ℝ))] at h
  calc
    _≤C/(p:ℝ)*r*(1+C/p)^(r - 1):=h
    _≤C/(p:ℝ)*r*(1+C)^(r - 1):=by gcongr
    _ = _:=by ring
open Classical in
theorem xeN {C:ℝ} (hC:0≤C) (r U:ℕ) :
    (∑ j ∈ Ioc 0 U,xae C j^r) ≤
      Real.exp ((r:ℝ)*C*(1+C)^(r - 1))*U:=by
  let P:=Nat.primesLE U
  let b:=fun p:ℕ => (1+C/(p:ℝ))^r - 1
  let K:=(r:ℝ)*C*(1+C)^(r - 1)
  have hK:0≤K:=by dsimp [K]; positivity
  have hP (p:ℕ) (hp:p ∈ P):p.Prime:=(Nat.mem_primesLE.mp hp).2
  have hb (p:ℕ) (hp:p ∈ P):0≤b p:=
    (xgX hC r (hP p hp).one_le).1
  have hbBound (p:ℕ) (hp:p ∈ P):b p/p≤K/(p:ℝ)^2:=by
    have h:=div_le_div_of_nonneg_right
      (xgX hC r (hP p hp).one_le).2 (Nat.cast_nonneg p)
    simpa [b,K,div_div,pow_two] using h
  have hsum:(∑ p ∈ P,b p/p)≤K:=by
    calc
      _ ≤ ∑ p ∈ P,K/(p:ℝ)^2:=sum_le_sum hbBound
      _=K * ∑ p ∈ P,1/(p:ℝ)^2:=by simp_rw [div_eq_mul_inv]; rw [mul_sum]; simp
      _≤K*1:=mul_le_mul_of_nonneg_left
        (by
          simpa using xfD P (by norm_num:(1:ℕ) ≠ 0)
            (fun p hp => (hP p hp).one_lt)) hK
      _=K:=mul_one _
  have hprod:(∏ p ∈ P,(1+b p/p))≤Real.exp K:=by
    calc
      _ ≤ ∏ p ∈ P,Real.exp (b p/p):=Finset.prod_le_prod
        (fun p hp => by have:=hb p hp; positivity)
        (fun p _ => by simpa [add_comm] using Real.add_one_le_exp (b p/p))
      _=Real.exp (∑ p ∈ P,b p/p):=(Real.exp_sum _ _).symm
      _ ≤ _:=Real.exp_le_exp.mpr hsum
  have heq (j:ℕ) (hj:j ∈ Ioc 0 U):xae C j^r =
      ∏ p ∈ P,if p ∣ j then 1+b p else 1:=by
    have hj0:j ≠ 0:=Nat.ne_of_gt (mem_Ioc.mp hj).1
    have hfac:j.primeFactors=P.filter (fun p => p ∣ j):=by
      ext p
      simp only [P,mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp,hd,_⟩
        exact ⟨⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hd).trans (mem_Ioc.mp hj).2,hp⟩,hd⟩
      · rintro ⟨⟨_,hp⟩,hd⟩
        exact ⟨hp,hd,hj0⟩
    rw [xae,hfac,← prod_pow,prod_filter]
    apply prod_congr rfl
    intro p _
    simp [b]
  calc
    _ = ∑ j ∈ Ioc 0 U,∏ p ∈ P,if p ∣ j then 1+b p else 1:=sum_congr rfl heq
    _≤(U:ℝ) * ∏ p ∈ P,(1+b p/p):=xkF P hP b hb U
    _≤(U:ℝ)*Real.exp K:=mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg U)
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xho {p:ℕ} [NeZero p] (f:ZMod p → ℝ) :
    (∑ r:ZMod p,f r) = ∑ n ∈ range p,f n:=by
  have h:=xeG (fun r => (f r:ℂ))
  exact_mod_cast h
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xcu (P Z n:ℕ):ℝ:=
  ∏ p ∈ xbJ Z,xaj (xbq P p) 0 (n:ZMod p)
theorem xeM (P Z n:ℕ):0≤xcu P Z n:=
  prod_nonneg (fun p _ => xce _ _ (xbx P p).1)
theorem xoj (P Z n:ℕ) :
    xaX (Nat.primesLE P) (1/2) n≤xcu P Z n:=by
  classical
  by_cases hd:Disjoint n.primeFactors (Nat.primesLE P)
  · by_cases hsq:Squarefree n
    · have hcard:ArithmeticFunction.cardFactors n=n.primeFactors.card:=by
        calc
          _=ArithmeticFunction.cardFactors (∏ p ∈ n.primeFactors,p):=
            congrArg ArithmeticFunction.cardFactors (Nat.prod_primeFactors_of_squarefree hsq).symm
          _ = _:=xeE _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
      have heq (p:ℕ) (hp:p ∈ xbJ Z) :
          xaj (xbq P p) 0 (n:ZMod p) =
            if p ∣ n then (1/2:ℝ) else 1:=by
        have hpprime:=(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
        by_cases hpn:p ∣ n
        · have hpP : ¬ p≤P:=by
            intro h
            exact disjoint_left.mp hd (hpprime.mem_primeFactors hpn hsq.ne_zero)
              (Nat.mem_primesLE.mpr ⟨h,hpprime⟩)
          simp [xaj,ZMod.natCast_eq_zero_iff,hpn,xbq,hpP]
        · simp [xaj,ZMod.natCast_eq_zero_iff,hpn]
      have hsub:(xbJ Z).filter (fun p => p ∣ n) ⊆ n.primeFactors:=by
        intro p hp
        have hmem:=mem_filter.mp hp
        exact (Nat.mem_primesLE.mp (mem_filter.mp hmem.1).1).2.mem_primeFactors hmem.2 hsq.ne_zero
      have hsieve:xcu P Z n =
          (1/2:ℝ)^((xbJ Z).filter (fun p => p ∣ n)).card:=by
        unfold xcu
        simp_rw [prod_congr rfl heq,← prod_filter]
        simp
      rw [xaX,ArithmeticFunction.coe_mk,if_pos hd,
        xbU,ArithmeticFunction.coe_mk,if_pos hsq,hcard,hsieve]
      exact pow_le_pow_of_le_one (by norm_num:(0:ℝ)≤1/2)
        (by norm_num:(1/2:ℝ)≤1) (card_le_card hsub)
    · simpa [xaX,xbU,hd,hsq] using xeM P Z n
  · simpa [xaX,hd] using xeM P Z n
theorem xeo (B Z n:ℕ) :
    xal B n≤xas B*xcu (xac B) Z n:=
  mul_le_mul_of_nonneg_left (xoj _ _ _) (xcx B)
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xcE (B:ℕ):ℝ:=Real.log (xaq B)
noncomputable def primePrefix (B:ℕ) (g:ℝ) (S:Finset ℕ):Finset ℕ:=
  if g < 1 then S.filter (fun p:ℕ => Real.log p≤(B:ℝ)^g) else S
noncomputable def xhl (B i:ℕ):ℝ:=
  (2:ℝ)^i*Real.log (xac B)
def xbh (B L:ℕ) (τ C:ℝ) (S:Finset ℕ):Prop:=
  (∀ i ∈ Icc 1 L,(((i:ℝ)/L)/2 - τ)*xcE B ≤
      (primePrefix B ((i:ℝ)/L) S).card ∧
    ((primePrefix B ((i:ℝ)/L) S).card:ℝ) ≤
      (((i:ℝ)/L)/2+τ)*xcE B) ∧
  (∀ i:ℕ,(2/5:ℝ)*Real.log ((B:ℝ)/xhl B i) - C ≤
    ((S.filter (fun p:ℕ => xhl B i < Real.log p)).card:ℝ))
noncomputable def xbj (B n:ℕ):Finset ℕ:=
  (xab B).filter (fun p => p ∣ n)
noncomputable def xbl (B:ℕ) (S:Finset ℕ):ℝ:=
  xaq B^(1/2:ℝ)*(1/2:ℝ)^S.card
open Classical in
noncomputable def xaE (B L:ℕ) (τ C:ℝ) (S:Finset ℕ):ℝ:=
  if xbh B L τ C S then xbl B S else 0
open Classical in
noncomputable def xaA (B L:ℕ) (τ C:ℝ) (n:ℕ):ℝ:=
  if xbh B L τ C (xbj B n) then xal B n else 0
theorem xbh.total_lower {B L:ℕ} {τ C:ℝ} {S:Finset ℕ}
    (h:xbh B L τ C S) (hL:1≤L) :
    (1/2 - τ)*xcE B≤(S.card:ℝ):=by
  have hL0:(L:ℝ) ≠ 0:=by exact_mod_cast (by omega:L ≠ 0)
  simpa only [div_self hL0,primePrefix,lt_self_iff_false,ite_false] using
    (h.1 L (mem_Icc.mpr ⟨hL,le_rfl⟩)).1
theorem xhr {B:ℕ} {τ:ℝ} {S:Finset ℕ}
    (hB:1 < B) (hS:(1/2 - τ)*xcE B≤(S.card:ℝ)) :
    xbl B S≤xaq B^xaF τ:=by
  have hR:=xcS hB
  have hlog:Real.log (1/2:ℝ) = -Real.log 2:=by
    rw [one_div,Real.log_inv]
  have he:(1/2:ℝ)^S.card=Real.exp (-Real.log 2*(S.card:ℝ)):=by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num),hlog]
  rw [xbl,he,Real.rpow_def_of_pos hR,← Real.exp_add,
    Real.rpow_def_of_pos hR]
  apply Real.exp_le_exp.mpr
  have hmul:=mul_le_mul_of_nonneg_left hS (Real.log_nonneg (by norm_num:(1:ℝ)≤2))
  dsimp [xcE,xaF,xdL] at *
  nlinarith
theorem xdc (B L:ℕ) (τ C:ℝ) (S:Finset ℕ) :
    0≤xaE B L τ C S:=by
  unfold xaE xbl
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (by unfold xaq; positivity) _) (by positivity)
  · rfl
theorem xdb (B L:ℕ) (τ C:ℝ) (n:ℕ) :
    0≤xaA B L τ C n:=by
  unfold xaA
  split_ifs
  · exact xbc _ _
  · rfl
theorem xjR {B n:ℕ} (hn:n ≠ 0) :
    xal B n≤Real.log (xac B)*xbl B (xbj B n):=by
  classical
  have hs0:0≤xas B:=xcx B
  have hright:0≤Real.log (xac B)*xbl B (xbj B n):=by
    exact mul_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (Real.rpow_nonneg (by unfold xaq; positivity) _) (by positivity))
  by_cases hd:Disjoint n.primeFactors (Nat.primesLE (xac B))
  · by_cases hsq:Squarefree n
    · have hcard:ArithmeticFunction.cardFactors n=n.primeFactors.card:=by
        calc
          _=ArithmeticFunction.cardFactors (∏ p ∈ n.primeFactors,p):=
            congrArg ArithmeticFunction.cardFactors (Nat.prod_primeFactors_of_squarefree hsq).symm
          _ = _:=xeE _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
      have hsub:xbj B n ⊆ n.primeFactors:=by
        intro p hp
        obtain ⟨hpP,hpn⟩:=mem_filter.mp hp
        exact (Nat.mem_primesLE.mp (mem_filter.mp hpP).1).2.mem_primeFactors hpn hn
      have hpow:=pow_le_pow_of_le_one (by norm_num:(0:ℝ)≤1/2)
        (by norm_num:(1/2:ℝ)≤1) (card_le_card hsub)
      simpa only [xal,xaX,ArithmeticFunction.coe_mk,
        if_pos hd,xbU,if_pos hsq,hcard,xbl,
        xas,mul_assoc] using mul_le_mul_of_nonneg_left hpow hs0
    · simpa [xal,xaX,xbU,hd,hsq] using hright
  · simpa [xal,xaX,hd] using hright
theorem xjJ {B n:ℕ} (hn:n ≠ 0) :
    xbj B n=n.primeFactors ∩ xab B:=by
  classical
  ext p
  simp only [xbj,mem_filter,mem_inter]
  constructor
  · rintro ⟨hp,hpn⟩
    exact ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.mem_primeFactors hpn hn,hp⟩
  · rintro ⟨hp,hP⟩
    exact ⟨hP,(Nat.mem_primeFactors.mp hp).2.1⟩
end JD
end OAI

namespace OAI
namespace JD
open Finset
@[simp] theorem xjT (B:ℕ):xal B 0=0:=by
  simp [xal,xaX,xbU]
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xhx (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
    (S.card:ℝ)*Real.log 2≤Real.log (∏ p ∈ S,p:ℕ):=by
  rw [Nat.cast_prod,Real.log_prod (fun p hp => by exact_mod_cast (hS p hp).ne_zero)]
  calc
    _ = ∑ _p ∈ S,Real.log 2:=by simp
    _ ≤ _:=sum_le_sum (fun p hp => Real.log_le_log (by norm_num)
      (by exact_mod_cast (hS p hp).two_le))
theorem xgM {P z:ℝ} (hP:0 < P)
    (hz:0≤z) (hz1:z≤1) (S:Finset ℕ)
    (hS : ∀ p ∈ S,p.Prime) (hcut : ∀ p ∈ S,P≤p) :
    (∏ p ∈ S,(1 - z/(p:ℝ))⁻¹)≤Real.exp (2*(S.card:ℝ)/P):=by
  have hx (p:ℕ) (hp:p ∈ S):0≤z/(p:ℝ) ∧ z/(p:ℝ)≤1/2:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hS p hp).pos
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (hS p hp).two_le
    exact ⟨div_nonneg hz hp0.le,(div_le_iff₀ hp0).mpr (by linarith)⟩
  have hsum:(∑ p ∈ S,z/(p:ℝ))≤(S.card:ℝ)/P:=by
    calc
      _ ≤ ∑ _p ∈ S,1/P:=sum_le_sum (fun p hp => by
        have hp0:(0:ℝ) < p:=hP.trans_le (hcut p hp)
        exact (div_le_div_of_nonneg_right hz1 hp0.le).trans
          (one_div_le_one_div_of_le hP (hcut p hp)))
      _ = _:=by simp [div_eq_mul_inv]
  exact (xfm S (fun p => z/(p:ℝ)) hx).trans
    (Real.exp_le_exp.mpr (by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hsum (by norm_num:(0:ℝ)≤2)))
theorem xin {P S:Finset ℕ} (q:ℕ → ℝ)
    (hS:S ⊆ P) (hq : ∀ p ∈ S,1 - q p ≠ 0) :
    xaf P q S =
      xco P q S * ∏ p ∈ S,(1 - q p)⁻¹:=by
  rw [xqq q hS,prod_inv_distrib,mul_assoc,
    mul_inv_cancel₀ (prod_ne_zero_iff.mpr hq),mul_one]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xjP {B:ℕ} (hB:1 < B) :
    xas B*xaq B^(1/2:ℝ)=B:=by
  unfold xas
  rw [mul_assoc,← Real.rpow_add (xcS hB)]
  norm_num only [show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]
  rw [mul_comm,xdu hB]
theorem xne
    (hM:PI.xao) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,
      xaz (xab B) (1/2)≤C*xas B/B:=by
  let C:ℝ:=(4:ℝ)^(-(1/2:ℝ))+1
  have hC:0 < C:=by unfold C; positivity
  refine ⟨C,hC,?_⟩
  have ht:=xeh hM (z:=1/2) (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (Iio_mem_nhds (show (4:ℝ)^(-(1/2:ℝ)) < C by
      dsimp [C]; linarith)),eventually_gt_atTop 1] with B hQ hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (Nat.zero_lt_of_lt hB)
  apply (le_div_iff₀ hB0).mpr
  calc
    _=(xaz (xab B) (1/2)*xaq B^(1/2:ℝ)) *
        xas B:=by rw [mul_right_comm,mul_assoc,xjP hB]
    _≤C*xas B:=
      mul_le_mul_of_nonneg_right hQ.le (xcx B)
theorem xig :
    ∀ᶠ B:ℕ in atTop,∀ S:Finset ℕ,S ⊆ xab B →
      (∏ p ∈ S,p:ℕ)≤Real.exp ((16/5:ℝ)*B) →
      (∏ p ∈ S,(1 - (1/2:ℝ)/p)⁻¹)≤Real.exp 1:=by
  have ht:Tendsto (fun B:ℕ => (32/(5*Real.log 2)) *
      ((B:ℝ)/(xac B:ℝ))) atTop (𝓝 0):=by
    have hp:=((xhd (k:=1) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (32/(5*Real.log 2))
    simpa only [Function.comp_def,xac,Nat.cast_pow,pow_one,mul_zero] using hp
  filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 1] with B hsmall hB
  intro S hS hn
  have hP:(0:ℝ) < xac B:=by
    exact_mod_cast (pow_pos (Nat.zero_lt_of_lt hB) 1000)
  have hprime : ∀ p ∈ S,p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp (hS hp)).1).2
  have hcut : ∀ p ∈ S,(xac B:ℝ)≤p:=by
    intro p hp
    exact (mem_filter.mp (hS hp)).2.le
  have hlog2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hcard:(S.card:ℝ)≤(16/5:ℝ)*B/Real.log 2:=by
    apply (le_div_iff₀ hlog2).mpr
    refine (xhx S hprime).trans ?_
    have hn0:(0:ℝ) < (∏ p ∈ S,p:ℕ):=by
      exact_mod_cast prod_pos (fun p hp => (hprime p hp).pos)
    simpa only [Real.log_exp] using Real.log_le_log hn0 hn
  apply (xgM hP (by norm_num) (by norm_num) S hprime hcut).trans
  apply Real.exp_le_exp.mpr
  calc
    2*(S.card:ℝ)/xac B ≤
        2*((16/5:ℝ)*B/Real.log 2)/xac B:=by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) hP.le
    _=(32/(5*Real.log 2))*((B:ℝ)/(xac B:ℝ)):=by ring
    _≤1:=hsmall.le
end JD
end OAI

namespace OAI
namespace JD
open Finset
open Classical in
noncomputable def xbN {α:Type*} [DecidableEq α]
    (S T:Finset α):ℝ:=if T ⊆ S then (1/2:ℝ)^S.card else 0
theorem xld {α:Type*} [DecidableEq α]
    (P:Finset α) (S T:P.powerset) :
    xcA (xbf P S) (xbf P T) =
      xbN S.val T.val:=by
  classical
  have heq:xcA (xbf P S) (xbf P T) =
      ∏ p ∈ P,if p ∈ S.val then (1/2:ℝ) else if p ∈ T.val then 0 else 1:=by
    unfold xcA xak
    calc
      _ = ∏ p:P,if p.val ∈ S.val then (1/2:ℝ) else if p.val ∈ T.val then 0 else 1:=by
        apply prod_congr rfl
        intro p _
        by_cases hs:p.val ∈ S.val <;> by_cases ht:p.val ∈ T.val <;>
          norm_num [xbf,xcI,xbz,hs,ht]
      _ = _:=prod_coe_sort P (fun p => if p ∈ S.val then (1/2:ℝ) else if p ∈ T.val then 0 else 1)
  rw [heq]
  by_cases ht:T.val ⊆ S.val
  · rw [xbN,if_pos ht]
    have hp (p:α):(if p ∈ S.val then (1/2:ℝ) else if p ∈ T.val then 0 else 1) =
        if p ∈ S.val then (1/2:ℝ) else 1:=by
      by_cases hs:p ∈ S.val
      · simp [hs]
      · have hn:p ∉ T.val:=fun h => hs (ht h)
        simp [hs,hn]
    simp_rw [hp]
    rw [← prod_filter]
    have hf:P.filter (fun p => p ∈ S.val)=S.val:=by
      ext p
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hp => (mem_powerset.mp S.property) hp)
    rw [hf,prod_const]
  · rw [xbN,if_neg ht]
    obtain ⟨p,hpT,hpS⟩:=not_subset.mp ht
    apply prod_eq_zero (mem_powerset.mp T.property hpT)
    simp only [hpT,hpS,ite_false,ite_true]
theorem xpV {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) {T:Finset α} (hT:T ⊆ P) :
    (∑ S ∈ P.powerset,xaf P q S*xbN S T) =
      xaf P (fun p => q p/2) T:=by
  classical
  let t:P.powerset:=⟨T,mem_powerset.mpr hT⟩
  have h:=xlc (fun p:P => q p.val) (xbf P t)
  rw [← (xbf P).sum_comp] at h
  change (∑ s:P.powerset,
    xak (fun p:P => xbz (q p.val)) (xbf P s) *
      xcA (xbf P s) (xbf P t)) =
    xak (fun p:P => xbz (q p.val/2)) (xbf P t) at h
  simp_rw [xei,xld] at h
  rw [xei P (fun p => q p/2) t] at h
  exact (sum_coe_sort P.powerset (fun S => xaf P q S*xbN S T)).symm.trans h
theorem xpU {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (F:Finset α → ℝ) :
    (∑ S ∈ P.powerset,xaf P q S *
      ∑ T ∈ P.powerset,xbN S T*F T) =
      ∑ T ∈ P.powerset,xaf P (fun p => q p/2) T*F T:=by
  classical
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  rw [← sum_mul,xpV P q (mem_powerset.mp hT)]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xhp (B L:ℕ) (τ C:ℝ) (n:ℕ) :
    xaA B L τ C n≤xal B n:=by
  unfold xaA
  split_ifs
  · exact le_rfl
  · exact xbc B n
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
open Classical in
theorem xhi
    (hM:PI.xao) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,∀ n:ℕ,0 < n →
      (n:ℝ)≤Real.exp ((16/5:ℝ)*B) →
      xcs (xab B) (1/2) n ≤
        C*xal B n/((B:ℝ)*n):=by
  obtain ⟨C,hC,hQ⟩:=xne hM
  refine ⟨Real.exp 1*C,mul_pos (Real.exp_pos _) hC,?_⟩
  filter_upwards [hQ,xig,eventually_gt_atTop 1] with B hQB hodds hB
  intro n hn hsize
  have hB0:(0:ℝ) < B:=by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn
  have hr:0≤xaX (Nat.primesLE (xac B)) (1/2) n:=by
    unfold xaX xbU
    simp only [ArithmeticFunction.coe_mk]
    split_ifs <;> positivity
  by_cases hs:n ∈ (xab B).powerset.image (fun S => ∏ p ∈ S,p)
  · obtain ⟨S,hSP,hSn⟩:=mem_image.mp hs
    have hS:S ⊆ xab B:=mem_powerset.mp hSP
    have hprime : ∀ p ∈ xab B,p.Prime:=by
      intro p hp
      exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    have hnonzero : ∀ p ∈ S,1 - (1/2:ℝ)/p ≠ 0:=by
      intro p hp
      have hp2:(2:ℝ)≤p:=by exact_mod_cast (hprime p (hS hp)).two_le
      have hp0:(0:ℝ) < p:=by linarith
      have hf:(1/2:ℝ)/p < 1:=(div_lt_one hp0).mpr (by linarith)
      linarith
    have hmass:xcs (xab B) (1/2) n =
        xco (xab B) (fun p => (1/2:ℝ)/p) S *
          ∏ p ∈ S,(1 - (1/2:ℝ)/p)⁻¹:=by
      rw [← hSn,xnj (1/2) hprime hS,
        xin _ hS hnonzero]
    have hnU:(n:ℝ)≤xcv B:=by
      refine hsize.trans (Real.exp_le_exp.mpr ?_)
      nlinarith
    have hunc:xco (xab B) (fun p => (1/2:ℝ)/p) S =
        xaz (xab B) (1/2) *
          xaX (Nat.primesLE (xac B)) (1/2) n/n:=by
      rw [← xhP (1/2) hprime hS,hSn]
      exact xqo hnU (1/2)
    have hunc0:0≤xco (xab B) (fun p => (1/2:ℝ)/p) S:=by
      unfold xco
      apply mul_nonneg
      · apply prod_nonneg
        intro p hp
        have hp2:(2:ℝ)≤p:=by exact_mod_cast (hprime p hp).two_le
        have hf:(1/2:ℝ)/p≤1:=(div_le_one (by linarith:(0:ℝ) < p)).mpr (by linarith)
        linarith
      · exact prod_nonneg (fun p _ => div_nonneg (by norm_num) (Nat.cast_nonneg p))
    rw [hmass]
    calc
      _≤xco (xab B) (fun p => (1/2:ℝ)/p) S*Real.exp 1:=
        mul_le_mul_of_nonneg_left (hodds S hS (by simpa only [hSn] using hsize)) hunc0
      _=Real.exp 1*xaz (xab B) (1/2) *
          xaX (Nat.primesLE (xac B)) (1/2) n/n:=by rw [hunc]; ring
      _≤Real.exp 1*(C*xas B/B) *
          xaX (Nat.primesLE (xac B)) (1/2) n/n:=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQB (Real.exp_pos _).le) hr) hn0.le
      _ = _:=by unfold xal; ring
  · rw [xnk (1/2) n hs]
    exact div_nonneg (mul_nonneg (mul_pos (Real.exp_pos _) hC).le (xbc B n))
      (mul_nonneg hB0.le hn0.le)
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology NNReal
theorem xhQ {u:ℕ → ℝ → ℝ} {k a δ:ℝ}
    (hδ:0 < δ) (ha:a≤0)
    (hu:TendstoUniformlyOn u (fun s => k*s^a) atTop (Set.Ici δ)) :
    ∀ᶠ B:ℕ in atTop,∀ s ∈ Set.Ici δ,|u B s| ≤ |k| * δ^a+1:=by
  have h:=(Metric.tendstoUniformlyOn_iff.mp hu) 1 (by norm_num)
  filter_upwards [h] with B hB
  intro s hs
  have hs0:0 < s:=hδ.trans_le hs
  have hdist:=hB s hs
  rw [Real.dist_eq] at hdist
  have hpow:=Real.rpow_le_rpow_of_nonpos hδ hs ha
  calc
    |u B s| = |(u B s - k*s^a)+k*s^a|:=by congr 1; ring
    _ ≤ |u B s - k*s^a| + |k*s^a|:=abs_add_le _ _
    _ = |k*s^a - u B s| + |k| * s^a:=by
      rw [abs_sub_comm,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    _ ≤ |k| * δ^a+1:=by nlinarith [mul_le_mul_of_nonneg_left hpow (abs_nonneg k)]
theorem xoE
    (hM:PI.xao)
    (hMP:PI.xaM)
    (c:ℕ → ℝ) {z δ:ℝ} (hc:c 0=xaL z)
    (hz:0 < z) (hzhalf:z≤1/2) (hδ:0 < δ) (H:ℕ) :
    ∃ M:ℝ,0≤M ∧ ∃ L:ℝ≥0,∀ᶠ B:ℕ in atTop,
      (∀ s ∈ Set.Ici δ,|xdq c z H B s| ≤ M) ∧
      LipschitzOnWith L (xdq c z H B) (Set.Ici δ):=by
  let k:=(4:ℝ)^(-z)*(Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)
  let M:=|k| * δ^(z - 1)+1
  let L:ℝ≥0:=⟨|k*(z - 1)| * δ^(z - 2)+1,by positivity⟩
  have hfun:=xhQ hδ (by linarith:z - 1≤0)
    (xoG hM hMP c hc hz hzhalf hδ H)
  have hder:=xhQ hδ (by linarith:z - 2≤0)
    (xoD hM hMP c hc hz hzhalf hδ H)
  refine ⟨M,by dsimp [M]; positivity,L,?_⟩
  filter_upwards [hfun,hder] with B hf hd
  refine ⟨hf,?_⟩
  apply (convex_Ici δ).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun s hs => (xlV c z H B (hδ.trans_le hs)).hasDerivWithinAt)
  intro s hs
  change ‖xfw c z H B s‖₊ ≤ L
  exact_mod_cast hd s hs
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xeU {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xab B):Disjoint A (Nat.primesLE (xac B)):=by
  apply disjoint_left.mpr
  intro p hp hsmall
  have hp0:xac B < p:=by exact_mod_cast (mem_filter.mp (hA hp)).2
  exact (not_lt_of_ge (Nat.mem_primesLE.mp hsmall).1) hp0
theorem xjL {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xab B):xbj B (∏ p ∈ A,p)=A:=by
  have hp : ∀ p ∈ A,p.Prime:=fun p hp => xbX B p (hA hp)
  have hn:(∏ p ∈ A,p) ≠ 0:=prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  rw [xjJ hn,Nat.primeFactors_prod hp,inter_eq_left.mpr hA]
theorem xjS {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xab B) :
    xal B (∏ p ∈ A,p)=Real.log (xac B)*xbl B A:=by
  have hp : ∀ p ∈ A,p.Prime:=fun p hp => xbX B p (hA hp)
  simp only [xal,xas,xbl,
    xaX,ArithmeticFunction.coe_mk,Nat.primeFactors_prod hp,
    xeU hA,ite_true,xbU,
    xhj A hp,xeE A hp]
  ring
open Classical in
theorem xnB {B L:ℕ} {τ C:ℝ} {A:Finset ℕ}
    (hA:A ⊆ xab B) :
    xaA B L τ C (∏ p ∈ A,p) =
      Real.log (xac B)*xaE B L τ C A:=by
  rw [xaA,xjL hA]
  by_cases hr:xbh B L τ C A <;>
    simp only [xaE,hr,ite_true,ite_false,mul_zero]
  exact xjS hA
open Classical in
theorem xhq {B L:ℕ} {τ C:ℝ} {S A:Finset ℕ}
    (hB:1 < B) (hS:S ⊆ xab B) (hA:A ⊆ S) :
    xaA B L τ C (∏ p ∈ A,p)*xaE B L τ C (S \ A) =
      (B:ℝ)*xbN S A *
        (if xbh B L τ C A ∧ xbh B L τ C (S \ A) then 1 else 0):=by
  rw [xnB (hA.trans hS)]
  have he:=xlf hA (Real.log (xac B)) (xaq B)
    (xcS hB).le
  have he' : (Real.log (xac B)*xbl B A) *
      xbl B (S \ A)=(B:ℝ)*xbN S A:=by
    unfold xbl xbN
    rw [if_pos hA,← Real.sqrt_eq_rpow]
    calc
      _=Real.log (xac B)*xaq B*(1/2:ℝ)^S.card:=by
        convert! he using 1; ring
      _ = _:=by rw [mul_comm (Real.log _) _,xdu hB]
  by_cases ha:xbh B L τ C A <;>
    by_cases hr:xbh B L τ C (S \ A)
  all_goals simp only [xaE,ha,hr,and_self,and_false,false_and,
    ite_true,ite_false,mul_zero,zero_mul,mul_one]
  exact he'
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xaQ (B:ℕ):ℕ:=
  (∏ p ∈ xab B,p)^2
theorem xeT (B:ℕ):0 < xaQ B:=by
  unfold xaQ
  exact pow_pos (prod_pos (fun p hp => (xbX B p hp).pos)) _
instance (B:ℕ):NeZero (xaQ B):=
  ⟨(xeT B).ne'⟩
theorem xfK {B p:ℕ} {A:Finset ℕ}
    (hp:p ∈ xab B) (hA:A ⊆ xab B) :
    (∏ p ∈ A,p)*p ∣ xaQ B:=by
  unfold xaQ
  rw [pow_two]
  exact Nat.mul_dvd_mul (prod_dvd_prod_of_subset A (xab B) id hA)
    (dvd_prod_of_mem id hp)
theorem xjM {B n m:ℕ} {A:Finset ℕ}
    (h:n ≡ m [MOD xaQ B]) (hA:A ⊆ xab B)
    (ha:(∏ p ∈ A,p) ∣ n) (hb:(∏ p ∈ A,p) ∣ m) :
    xbj B (n/(∏ p ∈ A,p)) =
      xbj B (m/(∏ p ∈ A,p)):=by
  ext p
  simp only [xbj,mem_filter]
  constructor
  · rintro ⟨hp,hn⟩
    refine ⟨hp,(Nat.dvd_div_iff_mul_dvd hb).mpr ?_⟩
    exact (h.dvd_iff (xfK hp hA)).mp
      ((Nat.dvd_div_iff_mul_dvd ha).mp hn)
  · rintro ⟨hp,hm⟩
    refine ⟨hp,(Nat.dvd_div_iff_mul_dvd ha).mpr ?_⟩
    exact (h.dvd_iff (xfK hp hA)).mpr
      ((Nat.dvd_div_iff_mul_dvd hb).mp hm)
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xgi {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι → ℕ) [∀ i,NeZero (m i)]
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (F:(∀ i,ZMod (m i)) → ℝ) :
    (∑ n ∈ range (∏ i,m i),F (fun i => (n:ZMod (m i))))/(∏ i,(m i:ℝ)) =
      ∑ x,xak (fun i (_:ZMod (m i)) => 1/(m i:ℝ)) x*F x:=by
  classical
  let:NeZero (∏ i,m i):=⟨prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (m i))⟩
  let e:=ZMod.prodEquivPi m hcop
  have heval (n:ℕ):e (n:ZMod (∏ i,m i))=(n : ∀ i,ZMod (m i)):=map_natCast e n
  have hr:=xeG (fun a:ZMod (∏ i,m i) => (F (e a):ℂ))
  simp only [heval] at hr
  have hr' : (∑ a:ZMod (∏ i,m i),F (e a)) =
      ∑ n ∈ range (∏ i,m i),F (fun i => (n:ZMod (m i))):=by exact_mod_cast hr
  have hs:(∑ a:ZMod (∏ i,m i),F (e a)) = ∑ x,F x:=
    e.toEquiv.sum_comp F
  rw [← hr',hs,sum_div]
  apply sum_congr rfl
  intro x _
  simp only [xak,prod_div_distrib,prod_const_one]
  ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xby:ContDiffBump (11/8:ℝ) where
  rIn:=1/8
  rOut:=1/4
  rIn_pos:=by norm_num
  rIn_lt_rOut:=by norm_num
theorem xcj (x:ℝ):0≤xby x ∧ xby x≤1:=
  ⟨xby.nonneg,xby.le_one⟩
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
theorem xnE {τ ε:ℝ} (hτ:0 ≤ τ) (hε:0 < ε) :
    ∀ᶠ B:ℕ in atTop,
      xaq B^xaF τ≤(B:ℝ)^xaF τ ∧
      Real.log (xac B)*xaq B^xaF τ ≤
        (B:ℝ)^(xaF τ+ε):=by
  have hh:0≤xaF τ:=by
    have h:=xhR hτ
    have hz:xaF 0=xdL:=by simp [xaF]
    rw [hz] at h
    exact xqt.le.trans h
  have hlim:Tendsto (fun B:ℕ => 1000*(Real.log B/(B:ℝ)^ε)) atTop (𝓝 0):=by
    simpa only [mul_zero,Function.comp_def] using
      (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop |>.const_mul 1000
  have hloglarge : ∀ᶠ B:ℕ in atTop,1≤Real.log (xac B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xdN)).eventually_ge_atTop 1
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    hloglarge,eventually_gt_atTop 1] with B hsmall hlog hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hR0:=(xcS hB).le
  have hr:xaq B=(B:ℝ)/Real.log (xac B):=by
    simp [xaq,xac,Nat.cast_pow,Real.log_pow]
  have hRB:xaq B≤B:=by
    rw [hr]
    exact div_le_self hB0.le hlog
  have hpow:=Real.rpow_le_rpow hR0 hRB hh
  refine ⟨hpow,?_⟩
  have hlogsmall:Real.log (xac B)≤(B:ℝ)^ε:=by
    have h:=(div_le_one (Real.rpow_pos_of_pos hB0 ε)).mp
      (show (1000*Real.log B)/(B:ℝ)^ε≤1 by simpa only [mul_div_assoc] using hsmall)
    simpa only [xac,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] using h
  calc
    _≤(B:ℝ)^ε*(B:ℝ)^xaF τ:=
      mul_le_mul hlogsmall hpow (Real.rpow_nonneg hR0 _) (by positivity)
    _ = _:=by rw [← Real.rpow_add hB0]; congr 1; ring
theorem xnG {L:ℕ} (hL:1≤L) {τ ε:ℝ}
    (hτ:0 ≤ τ) (hε:0 < ε) :
    ∀ᶠ B:ℕ in atTop,∀ C:ℝ,
      (∀ S:Finset ℕ,xaE B L τ C S≤(B:ℝ)^(xaF τ+ε)) ∧
      (∀ n:ℕ,xaA B L τ C n≤(B:ℝ)^(xaF τ+ε)):=by
  filter_upwards [xnE hτ hε,eventually_gt_atTop 1] with B hcap hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  intro C
  constructor
  · intro S
    unfold xaE
    split_ifs with hreg
    · have hbase:=xhr hB (hreg.total_lower hL)
      have he:(B:ℝ)^xaF τ≤(B:ℝ)^(xaF τ+ε):=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega:1≤B)) (by linarith)
      exact hbase.trans (hcap.1.trans he)
    · positivity
  · intro n
    unfold xaA
    split_ifs with hreg
    · by_cases hn:n=0
      · subst n
        simp [xal,xaX,xbU]
        positivity
      · calc
          _≤Real.log (xac B)*xbl B (xbj B n):=
            xjR hn
          _≤Real.log (xac B)*xaq B^xaF τ:=
            mul_le_mul_of_nonneg_left (xhr hB (hreg.total_lower hL))
              (Real.log_natCast_nonneg _)
          _ ≤ _:=hcap.2
    · positivity
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
noncomputable def xag (B:ℕ):ℕ:=⌊(B:ℝ)^(8/25:ℝ)⌋₊
theorem xcR : ∀ᶠ B:ℕ in atTop,
    0 < xag B ∧
      (B:ℝ)^(8/25:ℝ)/2≤xag B ∧
      (xag B:ℝ)≤(B:ℝ)^(8/25:ℝ):=by
  have hp:=(tendsto_rpow_atTop (by norm_num:(0:ℝ) < 8/25)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [hp.eventually_ge_atTop 2] with B hB
  change 2≤(B:ℝ)^(8/25:ℝ) at hB
  have hl:=Nat.lt_floor_add_one ((B:ℝ)^(8/25:ℝ))
  have hpos:0 < xag B:=by
    apply Nat.floor_pos.mpr
    linarith
  exact ⟨hpos,by dsimp [xag]; linarith,
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩
theorem xhV : ∀ᶠ B:ℕ in atTop,
    0 < xag B ∧
      (xag B:ℝ)≤Real.exp ((1/10:ℝ)*B):=by
  have hlim:=((isLittleO_rpow_exp_pos_mul_atTop (8/25:ℝ)
    (by norm_num:(0:ℝ) < 1/10)).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  filter_upwards [xcR,
    hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1))] with B hB he
  refine ⟨hB.1,hB.2.2.trans ?_⟩
  exact (div_le_one (Real.exp_pos _)).mp he
theorem xmU {r:ℝ} (hr:r < 8/25) :
    Tendsto (fun B:ℕ => (B:ℝ)^r/xag B) atTop (nhds 0):=by
  have hp:=(xdn hr).comp tendsto_natCast_atTop_atTop
  have hu : ∀ᶠ B:ℕ in atTop,
      (B:ℝ)^r/xag B≤2*((B:ℝ)^r/(B:ℝ)^(8/25:ℝ)):=by
    filter_upwards [xcR,eventually_gt_atTop 0] with B hB hB0
    have hpow:0 < (B:ℝ)^(8/25:ℝ):=Real.rpow_pos_of_pos (by exact_mod_cast hB0) _
    have hT:(0:ℝ) < xag B:=by exact_mod_cast hB.1
    apply (div_le_iff₀ hT).mpr
    have hnon:=Real.rpow_nonneg (Nat.cast_nonneg B) r
    calc
      _=2*((B:ℝ)^r/(B:ℝ)^(8/25:ℝ))*((B:ℝ)^(8/25:ℝ)/2):=by
        field_simp
      _ ≤ _:=mul_le_mul_of_nonneg_left hB.2.1 (by positivity)
  apply squeeze_zero' (Eventually.of_forall fun B => div_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)) hu
  simpa using hp.const_mul 2
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
noncomputable def xdt (B c:ℕ):ℝ:=
  xby (Real.log c/B)
noncomputable def xds (T a c:ℕ):ℝ:=
  xby ((a:ℝ)/((T:ℝ)*c))
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
theorem xbh.total_upper {B L:ℕ} {τ C:ℝ} {S:Finset ℕ}
    (h:xbh B L τ C S) (hL:1≤L) :
    (S.card:ℝ)≤(1/2+τ)*xcE B:=by
  have hL0:(L:ℝ) ≠ 0:=by exact_mod_cast (by omega:L ≠ 0)
  simpa only [div_self hL0,primePrefix,lt_self_iff_false,ite_false] using
    (h.1 L (mem_Icc.mpr ⟨hL,le_rfl⟩)).2
theorem xnF {B L:ℕ} {τ C:ℝ} {S R:Finset ℕ}
    (hS:xbh B L τ C S) (hR:xbh B L τ C R) (hL:1≤L) :
    ((S ∪ R).card:ℝ)≤(1+2*τ)*xcE B:=by
  have hcard:((S ∪ R).card:ℝ)≤(S.card:ℝ)+(R.card:ℝ):=by
    exact_mod_cast card_union_le S R
  have hs:=hS.total_upper hL
  have hr:=hR.total_upper hL
  nlinarith only [hcard,hs,hr]
theorem xnD {L:ℕ} (hL:1≤L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ≤xbm) :
    ∀ᶠ B:ℕ in atTop,∀ C:ℝ,∀ S R:Finset ℕ,
      xbh B L τ C S → xbh B L τ C R →
        2^(S ∪ R).card≤B:=by
  have hlog2:=Real.log_two_lt_d9
  have hlog20:0≤Real.log 2:=Real.log_nonneg (by norm_num)
  have hc0:0≤(1+2*τ)*Real.log 2:=mul_nonneg (by linarith) hlog20
  have hc1:(1+2*τ)*Real.log 2≤1:=by
    have ht:τ≤1/1000:=hτsmall
    have hm:=mul_le_mul_of_nonneg_right ht hlog20
    nlinarith
  filter_upwards [xfL.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_gt_atTop 1] with B hR hlog hB
  intro C S R hS hSR
  change 1≤Real.log (B:ℝ) at hlog
  have hB0:(0:ℝ) < B:=by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have hB1:(1:ℝ)≤B:=by exact_mod_cast hB.le
  have hRB:xaq B≤(B:ℝ):=by
    unfold xaq
    apply div_le_self hB0.le
    linarith only [hlog]
  have hcount:=xnF hS hSR hL
  have hp:(2:ℝ)^(S ∪ R).card≤(B:ℝ):=by
    calc
      _=Real.exp (Real.log 2*((S ∪ R).card:ℝ)):=by
        rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num)]
      _≤Real.exp (Real.log 2*((1+2*τ)*xcE B)):=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcount hlog20)
      _=(xaq B)^((1+2*τ)*Real.log 2):=by
        rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hR)]
        unfold xcE
        congr 1
        ring
      _≤(B:ℝ)^((1+2*τ)*Real.log 2):=
        Real.rpow_le_rpow (by linarith only [hR]) hRB hc0
      _≤(B:ℝ)^((1:ℝ)):=Real.rpow_le_rpow_of_exponent_le hB1 hc1
      _ = _:=Real.rpow_one _
  exact_mod_cast hp
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
theorem xpz {L:ℕ} (hL:1≤L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ≤xbm) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (a b c:ℕ) (S₀ S₁ S₂:Finset ℕ),
      (xaA B L τ C a*xaE B L τ C S₀ *
        (xaA B L τ C b*xaE B L τ C S₁) *
        (xaA B L τ C c*xaE B L τ C S₂))/(B:ℝ) ≤
          (B:ℝ)^(-(7/100:ℝ)):=by
  let ε:=(1-6*xaF τ-(7/100:ℝ))/12
  have hm:=(xqu hτsmall).2.1
  have hε:0 < ε:=by dsimp [ε]; linarith
  have hexp:6*(xaF τ+ε)-1 ≤ -(7/100:ℝ):=by dsimp [ε]; linarith
  filter_upwards [xnG hL hτ hε,eventually_gt_atTop 1] with B hcap hB
  intro C a b c S₀ S₁ S₂
  have hBpos:(0:ℝ) < B:=by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have hB1:(1:ℝ)≤B:=by exact_mod_cast hB.le
  let Q:=(B:ℝ)^(xaF τ+ε)
  have hQ:0≤Q:=Real.rpow_nonneg (Nat.cast_nonneg B) _
  have hpair (n:ℕ) (S:Finset ℕ) :
      xaA B L τ C n*xaE B L τ C S≤Q*Q:=
    mul_le_mul ((hcap C).2 n) ((hcap C).1 S)
      (xdc B L τ C S) hQ
  have hprod:xaA B L τ C a*xaE B L τ C S₀ *
      (xaA B L τ C b*xaE B L τ C S₁) *
      (xaA B L τ C c*xaE B L τ C S₂)≤Q^6:=by
    have h:=mul_le_mul (mul_le_mul (hpair a S₀) (hpair b S₁)
      (mul_nonneg (xdb B L τ C b)
        (xdc B L τ C S₁)) (mul_nonneg hQ hQ)) (hpair c S₂)
      (mul_nonneg (xdb B L τ C c)
        (xdc B L τ C S₂)) (by positivity)
    convert! h using 1; ring
  calc
    _≤Q^6/(B:ℝ):=div_le_div_of_nonneg_right hprod hBpos.le
    _=(B:ℝ)^(6*(xaF τ+ε)-1):=by
      dsimp [Q]
      rw [Real.rpow_sub hBpos,Real.rpow_one,
        show 6*(xaF τ+ε)=(xaF τ+ε)*(6:ℝ) by ring,
        Real.rpow_mul hBpos.le]
      norm_num
    _ ≤ _:=Real.rpow_le_rpow_of_exponent_le hB1 hexp
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
open Classical in
noncomputable def xar (B L:ℕ) (τ C:ℝ) (S:Finset ℕ):Finset (Finset ℕ):=
  S.powerset.filter (fun A => xbh B L τ C A ∧ xbh B L τ C (S \ A))
theorem xdC {B L:ℕ} {τ C:ℝ} {S A:Finset ℕ} :
    A ∈ xar B L τ C S ↔
      A ⊆ S ∧ xbh B L τ C A ∧ xbh B L τ C (S \ A):=by
  classical
  simp [xar]
theorem xkN {L:ℕ} (hL:1≤L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ≤xbm) :
    ∀ᶠ B:ℕ in atTop,∀ C:ℝ,∀ S:Finset ℕ,
      (xar B L τ C S).card≤B:=by
  classical
  filter_upwards [xnD hL hτ hτsmall] with B hB
  intro C S
  by_cases hn:(xar B L τ C S).Nonempty
  · obtain ⟨A,hA⟩:=hn
    obtain ⟨hAS,hreg,hrem⟩:=xdC.mp hA
    have hcount:=hB C A (S \ A) hreg hrem
    have he:A ∪ (S \ A)=S:=union_sdiff_of_subset hAS
    rw [he] at hcount
    exact (card_le_card (filter_subset _ _)).trans (by simpa only [card_powerset] using hcount)
  · simp only [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le B
abbrev xah (M:ℕ):=(Fin M × Fin M) × (Finset ℕ × Finset ℕ)
noncomputable def xbn {M:ℕ} (e:xah M):ℕ:=∏ p ∈ e.2.1,p
noncomputable def xbs {M:ℕ} (e:xah M):ℕ:=∏ p ∈ e.2.2,p
def xcU {M:ℕ} (e:xah M):ℕ:=e.1.2.val-e.1.1.val
noncomputable def xaB {M:ℕ} (e:xah M):ℕ:=
  (xbs e-xbn e)/xcU e
open Classical in
noncomputable def xdO (B L M:ℕ) (τ C:ℝ) (S:Fin M → Finset ℕ) :
    Finset (xah M):=
  (univ:Finset (Fin M × Fin M)).biUnion (fun ik =>
    ((xar B L τ C (S ik.1)).product (xar B L τ C (S ik.2))).image
      (fun ab => (ik,ab)))
def xcP {M:ℕ} (B L T H:ℕ) (τ C:ℝ)
    (e:xah M):Prop:=
  e.1.1 < e.1.2 ∧ H < xcU e ∧ xcU e < T ∧
  0 < xaB e ∧
  xbs e=xbn e+xcU e*xaB e ∧
  (xbn e).Coprime (xbs e) ∧
  (xbn e).Coprime (xaB e) ∧
  (xbs e).Coprime (xaB e) ∧
  xaB e = ∏ p ∈ xbj B (xaB e),p ∧
  xbh B L τ C (xbj B (xaB e)) ∧
  (B:ℝ)≤Real.log (xaB e) ∧
  Real.log (xaB e)≤2*B ∧
  T*xaB e≤xbn e ∧ xbn e≤2*T*xaB e ∧
  T*xaB e≤xbs e ∧ xbs e≤2*T*xaB e
open Classical in
noncomputable def xaV (B L T H M:ℕ) (τ C:ℝ) (S:Fin M → Finset ℕ) :
    Finset (xah M):=
  (xdO B L M τ C S).filter (xcP B L T H τ C)
theorem xir {L:ℕ} (hL:1≤L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ≤xbm) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (M:ℕ) (S:Fin M → Finset ℕ),
      (xdO B L M τ C S).card≤M^2*B^2:=by
  classical
  filter_upwards [xkN hL hτ hτsmall] with B hB
  intro C M S
  unfold xdO
  calc
    _ ≤ ∑ ik:Fin M × Fin M,
        (((xar B L τ C (S ik.1)).product
          (xar B L τ C (S ik.2))).image (fun ab => (ik,ab))).card:=card_biUnion_le
    _ ≤ ∑ _ik:Fin M × Fin M,B*B:=by
      apply sum_le_sum
      intro ik _
      exact card_image_le.trans (by
        rw [Finset.product_eq_sprod,Finset.card_product]
        exact Nat.mul_le_mul (hB C (S ik.1)) (hB C (S ik.2)))
    _ = _:=by simp [pow_two,mul_assoc]
theorem xis {L:ℕ} (hL:1≤L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ≤xbm) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ) (S:Fin M → Finset ℕ),
      (xaV B L T H M τ C S).card≤M^2*B^2:=by
  classical
  filter_upwards [xir hL hτ hτsmall] with B hB
  intro C T H M S
  exact (card_le_card (filter_subset _ _)).trans (hB C M S)
end JD
end OAI

namespace OAI
namespace JD
open Finset
open Classical in
theorem xmK {B L M:ℕ} {τ C:ℝ} {S:Fin M → Finset ℕ}
    {e:xah M} :
    e ∈ xdO B L M τ C S ↔
      e.2.1 ∈ xar B L τ C (S e.1.1) ∧
      e.2.2 ∈ xar B L τ C (S e.1.2):=by
  unfold xdO
  constructor
  · intro h
    obtain ⟨ik,_,h⟩:=mem_biUnion.mp h
    obtain ⟨ab,hab,he⟩:=mem_image.mp h
    subst e
    simpa only [Finset.product_eq_sprod,mem_product] using hab
  · rintro ⟨hlo,hhi⟩
    apply mem_biUnion.mpr
    refine ⟨e.1,mem_univ _,mem_image.mpr ⟨e.2,?_,by cases e; rfl⟩⟩
    simpa only [Finset.product_eq_sprod,mem_product] using And.intro hlo hhi
open Classical in
theorem xez {B L T H M:ℕ} {τ C:ℝ} {S:Fin M → Finset ℕ}
    {e:xah M} :
    e ∈ xaV B L T H M τ C S ↔
      (e.2.1 ∈ xar B L τ C (S e.1.1) ∧
        e.2.2 ∈ xar B L τ C (S e.1.2)) ∧
      xcP B L T H τ C e:=by
  simp only [xaV,mem_filter,xmK]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xmf {p:ℕ} (hp:p.Prime) {d:ℝ}
    (hd:0≤d) (hd1:d≤1) :
    ((1 - d/p)⁻¹)^2≤1+24/(p:ℝ):=by
  have hp2:(2:ℝ)≤p:=by exact_mod_cast hp.two_le
  have hp0:(0:ℝ) < p:=by linarith
  have hx:1/(p:ℝ)≤1/2:=one_div_le_one_div_of_le (by norm_num) hp2
  have hs0:0 < 1 - d/(p:ℝ):=by
    have:d/(p:ℝ)≤1/2:=(div_le_iff₀ hp0).mpr (by linarith)
    linarith
  have hs1:1 - d/(p:ℝ)≤1:=sub_le_self _ (div_nonneg hd hp0.le)
  have hcube:1≤(1 - d/(p:ℝ))^3*(1+24/(p:ℝ)):=by
    simpa only [div_eq_mul_inv,one_mul] using
      xmN (by positivity:(0:ℝ)≤1/p) hx hd hd1
  have hsquare:(1 - d/(p:ℝ))^3≤(1 - d/(p:ℝ))^2:=by
    exact pow_le_pow_of_le_one hs0.le hs1 (by norm_num)
  have hsq:1≤(1 - d/(p:ℝ))^2*(1+24/(p:ℝ)):=
    hcube.trans (mul_le_mul_of_nonneg_right hsquare (by positivity))
  rw [inv_pow]
  exact (inv_le_iff_one_le_mul₀ (sq_pos_of_pos hs0)).mpr (by simpa only [mul_comm] using hsq)
open Classical in
theorem xkB (P:Finset ℕ) (a b:ℕ → Prop) (f:ℕ → ℝ)
    (hf : ∀ p ∈ P,0 < f p ∧ f p≤1) :
    (∏ p ∈ P.filter (fun p => ¬a p ∧ ¬b p),f p)^2 ≤
      (∏ p ∈ P,f p)^2*(∏ p ∈ P.filter a,(f p)⁻¹)^2 *
        (∏ p ∈ P.filter b,(f p)⁻¹)^2:=by
  rw [← prod_pow,prod_filter]
  have hlocal (p:ℕ) (hp:p ∈ P) :
      (if ¬a p ∧ ¬b p then f p^2 else 1) ≤
        f p^2*(if a p then (f p)⁻¹^2 else 1)*(if b p then (f p)⁻¹^2 else 1):=by
    have heq:f p^2*(f p)⁻¹^2=1:=by
      rw [← mul_pow,mul_inv_cancel₀ (hf p hp).1.ne',one_pow]
    have hinv:1≤(f p)⁻¹^2:=one_le_pow₀ ((one_le_inv₀ (hf p hp).1).mpr (hf p hp).2)
    by_cases ha:a p <;> by_cases hb:b p <;>
      simp only [ha,hb,not_true_eq_false,not_false_eq_true,and_self,and_false,
        false_and,ite_true,ite_false,mul_one,heq,one_mul] <;>
      first | exact hinv | exact le_rfl
  calc
    _ ≤ ∏ p ∈ P,f p^2*(if a p then (f p)⁻¹^2 else 1) *
        (if b p then (f p)⁻¹^2 else 1):=by
      apply Finset.prod_le_prod
      · intro p _
        split_ifs <;> positivity
      · exact hlocal
    _ = _:=by
      simp only [prod_mul_distrib,← prod_pow,← prod_filter]
open Classical in
theorem xkC (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (d:ℕ → ℝ) (hd : ∀ p ∈ P,0≤d p ∧ d p≤1) {j:ℕ} (hj:j ≠ 0) :
    (∏ p ∈ P.filter (fun p => p ∣ j),(1 - d p/p)⁻¹)^2≤xae 24 j:=by
  rw [← prod_pow]
  calc
    _ ≤ ∏ p ∈ P.filter (fun p => p ∣ j),(1+24/(p:ℝ)):=by
      apply Finset.prod_le_prod (fun _ _ => sq_nonneg _)
      intro p hp
      exact xmf (hP p (mem_filter.mp hp).1)
        (hd p (mem_filter.mp hp).1).1 (hd p (mem_filter.mp hp).1).2
    _ ≤ _:=by
      apply prod_le_prod_of_subset_of_one_le
      · intro p hp
        exact (hP p (mem_filter.mp hp).1).mem_primeFactors (mem_filter.mp hp).2 hj
      · intros; positivity
      · intro p _ _
        exact le_add_of_nonneg_right (by positivity)
theorem xmv (κ:ℝ) :
    ∀ᶠ B:ℕ in atTop,∀ (b:ℕ) (S:Finset ℕ),b ≠ 0 →
      (b:ℝ)≤Real.exp (κ*B) → S ⊆ b.primeFactors →
      (∀ p ∈ S,xac B≤p) →
      (∏ p ∈ S,(1 - 1/(p:ℝ))⁻¹)^2≤Real.exp 1:=by
  have hlim:Tendsto (fun B:ℕ => (4*κ/Real.log 2) *
      ((B:ℝ)/(xac B:ℝ))) atTop (𝓝 0):=by
    have h:=((xhd (k:=1) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (4*κ/Real.log 2)
    simpa only [Function.comp_def,xac,Nat.cast_pow,pow_one,mul_zero] using h
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 1] with B hsmall hB
  intro b S hb hbsize hS hcut
  have hP0:(0:ℝ) < xac B:=by exact_mod_cast pow_pos (Nat.zero_lt_of_lt hB) 1000
  have hprime : ∀ p ∈ S,p.Prime:=fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
  have hprod:(∏ p ∈ S,p) ∣ b:=
    (prod_dvd_prod_of_subset _ _ id hS).trans (Nat.prod_primeFactors_dvd b)
  have hcard:(S.card:ℝ)*Real.log 2 ≤ κ*B:=by
    refine (xhx S hprime).trans ?_
    have hle:(∏ p ∈ S,p:ℕ)≤b:=Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hprod
    have hp0:(0:ℝ) < (∏ p ∈ S,p:ℕ):=by exact_mod_cast prod_pos (fun p hp => (hprime p hp).pos)
    have hle' : (∏ p ∈ S,p:ℕ)≤(b:ℝ):=by exact_mod_cast hle
    have hbpos:(0:ℝ) < b:=by exact_mod_cast Nat.pos_of_ne_zero hb
    exact (Real.log_le_log hp0 hle').trans
      (by simpa only [Real.log_exp] using Real.log_le_log hbpos hbsize)
  have hinv:=xgM hP0 (by norm_num:(0:ℝ)≤1)
    le_rfl S hprime (fun p hp => by exact_mod_cast hcut p hp)
  have hs0:0 ≤ ∏ p ∈ S,(1 - 1/(p:ℝ))⁻¹:=by
    apply prod_nonneg
    intro p hp
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (hprime p hp).two_le
    have hinvp:1/(p:ℝ)≤1/2:=one_div_le_one_div_of_le (by norm_num) hp2
    exact inv_nonneg.mpr (by linarith)
  calc
    _≤(Real.exp (2*(S.card:ℝ)/xac B))^2:=pow_le_pow_left₀ hs0 hinv 2
    _=Real.exp (4*(S.card:ℝ)/xac B):=by rw [← Real.exp_nat_mul]; congr 1; ring
    _≤Real.exp 1:=by
      apply Real.exp_le_exp.mpr
      have hlog2:0 < Real.log 2:=Real.log_pos (by norm_num)
      have hcard':=(le_div_iff₀ hlog2).mpr hcard
      have h:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard' (by norm_num:(0:ℝ)≤4)) hP0.le
      apply h.trans
      calc
        _=(4*κ/Real.log 2)*((B:ℝ)/(xac B:ℝ)):=by ring
        _≤1:=hsmall
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def rootHitSet {ι:Type*} [DecidableEq ι]
    (I:Finset ι) {p:ℕ} (root:ι → ZMod p) (r:ZMod p):Finset ι:=
  I.filter (fun i => root i=r)
theorem xnT {ι:Type*} [DecidableEq ι]
    (I:Finset ι) {p:ℕ} (root:ι → ZMod p) (hinj:Set.InjOn root I)
    {i:ι} (hi:i ∈ I):rootHitSet I root (root i) = {i}:=by
  classical
  ext j
  simp only [rootHitSet,mem_filter,mem_singleton]
  constructor
  · rintro ⟨hj,he⟩
    exact hinj hj hi he
  · rintro rfl
    exact ⟨hi,rfl⟩
theorem xnU {ι:Type*} [DecidableEq ι]
    (I:Finset ι) {p:ℕ} (root:ι → ZMod p) (hinj:Set.InjOn root I)
    (F:Finset ι → ℝ) (r:ZMod p) :
    F (rootHitSet I root r)=F ∅+
      ∑ i ∈ I,if root i=r then F {i}-F ∅ else 0:=by
  classical
  by_cases h : ∃ i ∈ I,root i=r
  · obtain ⟨i,hi,rfl⟩:=h
    rw [xnT I root hinj hi]
    have he (j:ι) (hj:j ∈ I) :
        (if root j=root i then F {j}-F ∅ else 0) =
          if j=i then F {j}-F ∅ else 0:=by
      have hh:root j=root i ↔ j=i:=⟨hinj hj hi,fun h => congrArg root h⟩
      simp only [hh]
    rw [sum_congr rfl he]
    simp [hi]
  · have hh (i:ι) (hi:i ∈ I):root i ≠ r:=fun he => h ⟨i,hi,he⟩
    have hzero:rootHitSet I root r = ∅:=by
      apply filter_eq_empty_iff.mpr
      exact hh
    rw [hzero]
    have hs:(∑ i ∈ I,if root i=r then F {i}-F ∅ else 0)=0:=
      sum_eq_zero (fun i hi => if_neg (hh i hi))
    rw [hs,add_zero]
theorem xjE {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (q:ι → ℝ) (F:Finset ι → ℝ) :
    (∑ S ∈ I.powerset,xaR I q S*F S) =
      (1-∑ i ∈ I,q i)*F ∅+∑ i ∈ I,q i*F {i}:=by
  classical
  unfold xaR
  simp only [add_mul,sum_add_distrib,sum_mul,ite_mul,zero_mul]
  congr 1
  · simp
  · rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    simp [mem_powerset,singleton_subset_iff,hi]
theorem xnX {ι:Type*} [DecidableEq ι]
    (I:Finset ι) {p:ℕ} [NeZero p] (root:ι → ZMod p)
    (hinj:Set.InjOn root I) (F:Finset ι → ℝ) :
    (∑ r:ZMod p,F (rootHitSet I root r))/(p:ℝ) =
      ∑ S ∈ I.powerset,xaR I (fun _ => 1/(p:ℝ)) S*F S:=by
  classical
  simp_rw [xnU I root hinj F]
  rw [sum_add_distrib,sum_comm,xjE]
  have he (i:ι):(∑ r:ZMod p,if root i=r then F {i}-F ∅ else 0) =
      F {i}-F ∅:=by simp [eq_comm]
  simp_rw [he]
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_sub_distrib,
    ← mul_sum]
  have hp:(p:ℝ) ≠ 0:=by exact_mod_cast (NeZero.ne p)
  field_simp
  ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xfs {ι:Type*} [DecidableEq ι]
    (I:Finset ι) {p:ℕ} (root:ι → ZMod p) (r:ZMod p):I.powerset:=
  ⟨rootHitSet I root r,mem_powerset.mpr (filter_subset _ _)⟩
theorem xnW {ι:Type*} [DecidableEq ι]
    (I:Finset ι) {p:ℕ} [NeZero p] (root:ι → ZMod p)
    (hinj:Set.InjOn root I) :
    xcK (fun (_:ZMod p) => 1/(p:ℝ)) (xfs I root) =
      fun S => xaR I (fun _ => 1/(p:ℝ)) S.val:=by
  classical
  funext S
  have h:=xnX I root hinj
    (fun R => if R=S.val then (1:ℝ) else 0)
  have hr:(∑ R ∈ I.powerset,xaR I (fun _ => 1/(p:ℝ)) R *
      (if R=S.val then (1:ℝ) else 0)) =
      xaR I (fun _ => 1/(p:ℝ)) S.val:=by
    simp only [mul_ite,mul_one,mul_zero]
    exact sum_ite_eq' I.powerset S.val _ |>.trans (if_pos S.property)
  rw [hr] at h
  simpa only [xcK,xfs,Subtype.ext_iff,sum_div,
    ite_div,zero_div] using h
noncomputable def xdP (M p:ℕ) (i:Fin M):ZMod p:=
  -((i.val+1:ℕ):ZMod p)
theorem xiz (M p:ℕ) (hp:M < p) :
    Function.Injective (xdP M p):=by
  intro i k hik
  have hcast:((i.val+1:ℕ):ZMod p)=((k.val+1:ℕ):ZMod p):=
    neg_injective hik
  have hv:=congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hv
  apply Fin.ext
  omega
noncomputable def xcw (M p:ℕ) (r:ZMod p):(univ:Finset (Fin M)).powerset:=
  xfs univ (xdP M p) r
theorem xix (M p n:ℕ) (i:Fin M) :
    i ∈ (xcw M p (n:ZMod p)).val ↔ p ∣ n+(i.val+1):=by
  change (i ∈ rootHitSet univ (xdP M p) (n:ZMod p)) ↔ _
  unfold rootHitSet
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,xdP]
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add,Nat.cast_one]
  constructor
  · intro h
    rw [← h]
    ring
  · intro h
    exact (eq_neg_of_add_eq_zero_left h).symm
theorem xfO (M p:ℕ) [NeZero p] (hp:M < p) :
    xcK (fun (_:ZMod p) => 1/(p:ℝ)) (xcw M p) =
      fun S => xaR univ (fun _:Fin M => 1/(p:ℝ)) S.val:=
  xnW univ (xdP M p)
    (fun _ _ _ _ h => xiz M p hp h)
end JD
end OAI

namespace OAI
open scoped BigOperators ComplexConjugate
namespace JD
def cutSign (b:Bool):ℝ:=if b then 1 else -1
theorem xeS (b:Bool) : |cutSign b| = 1:=by
  cases b <;> norm_num [cutSign]
noncomputable def xaT {ι:Type*} [Fintype ι]
    (K:ι → ι → ℝ) (f g:ι → ℝ):ℝ:=
  ∑ i,∑ j,K i j*f i*g j
end JD
end OAI

namespace OAI
open scoped BigOperators
open Finset
namespace JD
open scoped Classical
noncomputable def xbB (x:ℝ):ℝ:=if 0≤x then 1 else -1
@[simp] theorem absResponse (x:ℝ):|xbB x|=1:=by unfold xbB; split <;> norm_num
theorem xmL (x:ℝ):x*xbB x = |x|:=by
  unfold xbB
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (lt_of_not_ge h)]
theorem xnL {a:ℝ} (ha:0 < a) (x:ℝ) :
    xbB (a*x)=xbB x:=by
  simp [xbB,mul_nonneg_iff_of_pos_left ha]
theorem xnK (x y:ℝ) :
    |x| - x*xbB y≤2 * |x - y|:=by
  by_cases hx:0≤x <;> by_cases hy:0≤y
  · simp [xbB,hy,abs_of_nonneg hx,abs_nonneg]
  · rw [xbB,if_neg hy,abs_of_nonneg hx,
      abs_of_nonneg (sub_nonneg.mpr (le_trans (le_of_not_ge hy) hx))]
    linarith
  · rw [xbB,if_pos hy,abs_of_neg (lt_of_not_ge hx),
      abs_of_nonpos (sub_nonpos.mpr (le_trans (le_of_not_ge hx) hy))]
    linarith
  · simp [xbB,hy,abs_of_neg (lt_of_not_ge hx),abs_nonneg]
theorem xpW {ι:Type*} [Fintype ι] (f:ι → ℝ) :
    (∑ i,|f i|)≤Real.sqrt ((Fintype.card ι:ℝ) * ∑ i,f i^2):=by
  have h:=Finset.sum_mul_sq_le_sq_mul_sq (univ:Finset ι)
    (fun _ => (1:ℝ)) (fun i => |f i|)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,
    sq_abs] at h
  exact (Real.le_sqrt (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).2 h
theorem xpZ {ι:Type*} [Fintype ι] (r q:ι → ℝ) :
    (∑ i,|r i|)≤(∑ i,r i*xbB (q i)) +
      2*Real.sqrt ((Fintype.card ι:ℝ) * ∑ i,(r i - q i)^2):=by
  have h:=sum_le_sum (s:=(univ:Finset ι)) (fun i _ => xnK (r i) (q i))
  rw [sum_sub_distrib,← mul_sum] at h
  have hs:=xpW (fun i => r i - q i)
  linarith
private theorem xgo {J A:Type*} [Fintype J] [DecidableEq J] [Fintype A]
    (f:J → A → ℝ) :
    (𝔼 σ:J → A,∏ j,f j (σ j)) = ∏ j,𝔼 a:A,f j a:=by
  simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib,prod_const,card_univ,
    Fintype.card_fun,Nat.cast_pow]
  congr 1
  simpa using (prod_univ_sum (fun _:J => (univ:Finset A)) f).symm
private theorem xkV {J A:Type*} [Fintype J] [DecidableEq J] [Fintype A] [Nonempty A]
    (j:J) (f:A → ℝ):(𝔼 σ:J → A,f (σ j)) = 𝔼 a:A,f a:=by
  classical
  have h:=xgo (fun k a => if k=j then f a else 1)
  have hl (σ:J → A):(∏ k,if k=j then f (σ k) else 1)=f (σ j):=by simp
  have hr:(∏ k:J,𝔼 a:A,if k=j then f a else 1) = 𝔼 a:A,f a:=by
    rw [prod_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj]
    · simp
  simpa only [hl,hr] using h
private theorem xkW {J A:Type*} [Fintype J] [DecidableEq J] [Fintype A]
    [Nonempty A] {j k:J} (hjk:j ≠ k) (f g:A → ℝ) :
    (𝔼 σ:J → A,f (σ j)*g (σ k))=(𝔼 a:A,f a)*𝔼 a:A,g a:=by
  classical
  let w:J → A → ℝ:=fun l a => if l=j then f a else if l=k then g a else 1
  have hw (σ:J → A):(∏ l,w l (σ l))=f (σ j)*g (σ k):=by
    rw [Finset.prod_eq_mul_of_mem j k (mem_univ _) (mem_univ _) hjk]
    · simp [w,hjk.symm]
    · intro l _ ⟨hlj,hlk⟩
      simp [w,hlj,hlk]
  have he:(∏ l,𝔼 a:A,w l a)=(𝔼 a:A,f a)*𝔼 a:A,g a:=by
    rw [Finset.prod_eq_mul_of_mem j k (mem_univ _) (mem_univ _) hjk]
    · simp [w,hjk.symm]
    · intro l _ ⟨hlj,hlk⟩
      simp [w,hlj,hlk]
  simpa only [hw,he] using xgo w
theorem xkY {J A:Type*} [Fintype J] [DecidableEq J] [Fintype A] [Nonempty A]
    (f:A → ℝ) (hf:(𝔼 a:A,f a)=0) :
    (𝔼 σ:J → A,(∑ j,f (σ j))^2) =
      (Fintype.card J:ℝ)*(𝔼 a:A,f a^2):=by
  classical
  simp_rw [pow_two,sum_mul,mul_sum]
  rw [expect_sum_comm]
  simp_rw [expect_sum_comm]
  have hpair (j k:J):(𝔼 σ:J → A,f (σ j)*f (σ k)) =
      if j=k then (𝔼 a:A,f a^2) else 0:=by
    by_cases h:j=k
    · subst k
      simpa only [pow_two,ite_true] using
        (xkV (J:=J) j (fun a => f a*f a))
    · rw [xkW h,hf,zero_mul,if_neg h]
  simp_rw [hpair]
  simp [pow_two]
theorem xkU {A:Type*} [Fintype A] [Nonempty A] (f:A → ℝ) :
    (𝔼 a:A,(f a - (𝔼 b:A,f b))^2) =
      (𝔼 a:A,f a^2) - (𝔼 a:A,f a)^2:=by
  simp_rw [sub_sq,expect_add_distrib,expect_sub_distrib]
  rw [Fintype.expect_const,← Finset.expect_mul,← mul_expect]
  ring
theorem xkX {A:Type*} [Fintype A] [Nonempty A]
    (f:A → ℝ) (m:ℕ) (hm:0 < m) :
    (𝔼 σ:Fin m → A,
      ((∑ j,f (σ j))/m - (𝔼 a:A,f a))^2) ≤
        (𝔼 a:A,f a^2)/m:=by
  let μ:=𝔼 a:A,f a
  have hm0:(m:ℝ) ≠ 0:=by exact_mod_cast hm.ne'
  have hmpos:(0:ℝ) < m:=by exact_mod_cast hm
  have hc:(𝔼 a:A,(f a - μ))=0:=by
    rw [expect_sub_distrib,Fintype.expect_const]
    exact sub_self _
  have he (σ:Fin m → A) :
      (∑ j,f (σ j))/m - μ=(∑ j,(f (σ j) - μ))/m:=by
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  change (𝔼 σ:Fin m → A,((∑ j,f (σ j))/m - μ)^2) ≤ _
  simp_rw [he,div_pow]
  rw [← expect_div,xkY (J:=Fin m) (fun a => f a - μ) hc]
  simp only [Fintype.card_fin]
  rw [show (𝔼 a:A,(f a - μ)^2)=(𝔼 a:A,f a^2) - μ^2 from
    xkU f]
  calc
    _=((𝔼 a:A,f a^2) - μ^2)/m:=by field_simp
    _ ≤ _:=div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg μ)) hmpos.le
theorem xkQ {ι:Type*} [Fintype ι] [Nonempty ι]
    (K:ι → ι → ℝ) (δ:ι → ℝ) (hδ : ∀ j,|δ j| = 1)
    (m:ℕ) (hm:0 < m) :
    ∃ σ:Fin m → ι,
      (∑ i,((∑ j,K i j*δ j) -
        (Fintype.card ι:ℝ)/m * ∑ a,K i (σ a)*δ (σ a))^2) ≤
          (Fintype.card ι:ℝ)/m * ∑ i,∑ j,K i j^2:=by
  classical
  have hN:(Fintype.card ι:ℝ) ≠ 0:=by
    exact_mod_cast Fintype.card_ne_zero
  have hm0:(m:ℝ) ≠ 0:=by exact_mod_cast hm.ne'
  have hrow (i:ι) :
      (𝔼 σ:Fin m → ι,((∑ j,K i j*δ j) -
        (Fintype.card ι:ℝ)/m * ∑ a,K i (σ a)*δ (σ a))^2) ≤
          (Fintype.card ι:ℝ)/m * ∑ j,K i j^2:=by
    have hh:=xkX (fun j => K i j*δ j) m hm
    have hd (j:ι):(K i j*δ j)^2=K i j^2:=by
      have hs:(δ j)^2=1:=by nlinarith [sq_abs (δ j),hδ j]
      rw [mul_pow,hs,mul_one]
    have he (σ:Fin m → ι) :
        ((∑ j,K i j*δ j) -
          (Fintype.card ι:ℝ)/m * ∑ a,K i (σ a)*δ (σ a))^2 =
        (Fintype.card ι:ℝ)^2 *
          ((∑ a,K i (σ a)*δ (σ a))/m -
            (𝔼 j:ι,K i j*δ j))^2:=by
      rw [Fintype.expect_eq_sum_div_card]
      field_simp
      ring
    simp_rw [he]
    rw [← mul_expect]
    refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq ?_
    simp_rw [hd]
    rw [Fintype.expect_eq_sum_div_card]
    field_simp
  have hmean :
      (𝔼 σ:Fin m → ι,∑ i,((∑ j,K i j*δ j) -
        (Fintype.card ι:ℝ)/m * ∑ a,K i (σ a)*δ (σ a))^2) ≤
          (Fintype.card ι:ℝ)/m * ∑ i,∑ j,K i j^2:=by
    rw [expect_sum_comm,mul_sum]
    exact sum_le_sum (fun i _ => hrow i)
  obtain ⟨σ,_,hσ⟩:=exists_le_of_expect_le (s:=(univ:Finset (Fin m → ι)))
    univ_nonempty hmean
  exact ⟨σ,hσ⟩
theorem xkA {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K:ι → ι → ℝ) (hsym : ∀ i j,K i j=K j i)
    (d:ℝ) (hrow : ∀ i,(∑ j,|K i j|)≤d)
    (T:Finset ι) (f g:ι → ℝ)
    (hf : ∀ i,|f i| ≤ 1) (hg : ∀ i,|g i| ≤ 1) :
    xaT K f g ≤
      (∑ i ∈ univ \ T,∑ j ∈ univ \ T,K i j*f i*g j) +
        2*T.card*d:=by
  let R:=univ \ T
  have hpart (a:ι → ℝ):(∑ i,a i)=(∑ i ∈ R,a i) + ∑ i ∈ T,a i:=by
    exact (sum_sdiff (f:=a) (subset_univ T)).symm
  have hterm (i j:ι) : |K i j*f i*g j| ≤ |K i j|:=by
    rw [abs_mul,abs_mul]
    calc
      |K i j| * |f i| * |g j| ≤ |K i j| * 1*1:=
        mul_le_mul (mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)) (hg j)
          (abs_nonneg _) (by positivity)
      _ = |K i j|:=by ring
  have hremoved:(∑ i ∈ T,∑ j,K i j*f i*g j)≤T.card*d:=by
    calc
      _ ≤ ∑ i ∈ T,∑ j,|K i j|:=by
        exact sum_le_sum fun i _ => sum_le_sum fun j _ => (le_abs_self _).trans (hterm i j)
      _ ≤ ∑ _i ∈ T,d:=sum_le_sum fun i _ => hrow i
      _ = _:=by simp
  have hcross:(∑ i ∈ R,∑ j ∈ T,K i j*f i*g j)≤T.card*d:=by
    rw [sum_comm]
    calc
      _ ≤ ∑ j ∈ T,∑ i ∈ R,|K j i|:=by
        apply sum_le_sum
        intro j _
        apply sum_le_sum
        intro i _
        rw [← hsym i j]
        exact (le_abs_self _).trans (hterm i j)
      _ ≤ ∑ j ∈ T,∑ i,|K j i|:=by
        exact sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg (subset_univ R)
          (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ _j ∈ T,d:=sum_le_sum fun j _ => hrow j
      _ = _:=by simp
  have he:xaT K f g =
      (∑ i ∈ R,∑ j ∈ R,K i j*f i*g j) +
      (∑ i ∈ R,∑ j ∈ T,K i j*f i*g j) +
      (∑ i ∈ T,∑ j,K i j*f i*g j):=by
    unfold xaT
    rw [hpart]
    conv_lhs => arg 1; arg 2; ext i; rw [hpart]
    rw [sum_add_distrib]
  change _≤(∑ i ∈ R,∑ j ∈ R,K i j*f i*g j)+_
  linarith
noncomputable def xdI {ι:Type*} {m:ℕ}
    (K:ι → ι → ℝ) (δ:ι → ℝ) (σ:Fin m → ι) (i:ι):ℝ:=
  xbB (∑ a,K i (σ a)*δ (σ a))
noncomputable def xdo {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K:ι → ι → ℝ) (T:Finset ι) (g:ι → ℝ):ℝ:=
  ∑ j ∈ univ \ T,|∑ i ∈ univ \ T,K i j*g i|
theorem xkR {ι:Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (K:ι → ι → ℝ) (hsym : ∀ i j,K i j=K j i)
    (d:ℝ) (hrow : ∀ i,(∑ j,|K i j|)≤d)
    (δ:ι → ℝ) (hδ : ∀ j,|δ j| = 1) (m:ℕ) (hm:0 < m) :
    ∃ σ:Fin m → ι,
      (∑ i,|∑ j,K i j*δ j|) ≤
        xdo K (univ.image σ) (xdI K δ σ) +
        2*Real.sqrt ((Fintype.card ι:ℝ) *
          ((Fintype.card ι:ℝ)/m * ∑ i,∑ j,K i j^2))+2*m*d:=by
  obtain ⟨σ,hσ⟩:=xkQ K δ hδ m hm
  refine ⟨σ,?_⟩
  let g:=xdI K δ σ
  let T:=univ.image σ
  have hg (i:ι) : |g i| ≤ 1:=by simp [g,xdI]
  have hd:0≤d:=(sum_nonneg fun _ _ => abs_nonneg _).trans (hrow (Classical.arbitrary ι))
  have hcard:(T.card:ℝ) ≤ m:=by
    exact_mod_cast (show (univ.image σ).card ≤ m by simpa using card_image_le (f:=σ) (s:=univ))
  have hpos:0 < (Fintype.card ι:ℝ)/m:=by positivity
  have hresp:(∑ i,|∑ j,K i j*δ j|)≤xaT K g δ +
      2*Real.sqrt ((Fintype.card ι:ℝ) *
        ((Fintype.card ι:ℝ)/m * ∑ i,∑ j,K i j^2)):=by
    have hl:=xpZ (fun i => ∑ j,K i j*δ j)
      (fun i => (Fintype.card ι:ℝ)/m * ∑ a,K i (σ a)*δ (σ a))
    have he:(∑ i,(∑ j,K i j*δ j) *
        xbB ((Fintype.card ι:ℝ)/m * ∑ a,K i (σ a)*δ (σ a))) =
        xaT K g δ:=by
      simp only [xnL hpos,xaT,g,xdI,sum_mul]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    rw [he] at hl
    have hroot:=Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hσ (Nat.cast_nonneg (Fintype.card ι)))
    linarith
  have hdelete:=xkA K hsym d hrow T g δ hg (fun j => (hδ j).le)
  have hremaining:(∑ i ∈ univ \ T,∑ j ∈ univ \ T,K i j*g i*δ j) ≤
      xdo K T g:=by
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    rw [← sum_mul]
    calc
      (∑ i ∈ univ \ T,K i j*g i)*δ j ≤
          |(∑ i ∈ univ \ T,K i j*g i)*δ j|:=le_abs_self _
      _ = |∑ i ∈ univ \ T,K i j*g i|:=by rw [abs_mul,hδ,mul_one]
  dsimp only [T,g] at hdelete hremaining ⊢
  nlinarith [mul_le_mul_of_nonneg_right hcard hd]
theorem xkS {ι:Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (K:ι → ι → ℝ) (hsym : ∀ i j,K i j=K j i)
    (d:ℝ) (hrow : ∀ i,(∑ j,|K i j|)≤d) (m:ℕ) (hm:0 < m) :
    ∃ δ:ι → Bool,∃ σ:Fin m → ι,
      (univ.image σ).card ≤ m ∧ ∀ s t:ι → Bool,
        |xaT K (fun i => cutSign (s i)) (fun j => cutSign (t j))| ≤
          xdo K (univ.image σ)
            (xdI K (fun j => cutSign (δ j)) σ) +
          2*Real.sqrt ((Fintype.card ι:ℝ) *
            ((Fintype.card ι:ℝ)/m * ∑ i,∑ j,K i j^2))+2*m*d:=by
  classical
  let F:(ι → Bool) → ℝ:=fun t => ∑ i,|∑ j,K i j*cutSign (t j)|
  obtain ⟨δ,_,hmax⟩:=(univ:Finset (ι → Bool)).exists_max_image F univ_nonempty
  obtain ⟨σ,hσ⟩:=xkR K hsym d hrow
    (fun j => cutSign (δ j)) (fun j => xeS (δ j)) m hm
  refine ⟨δ,σ,by simpa using card_image_le (f:=σ) (s:=univ),?_⟩
  intro s t
  have he:xaT K (fun i => cutSign (s i)) (fun j => cutSign (t j)) =
      ∑ i,(∑ j,K i j*cutSign (t j))*cutSign (s i):=by
    simp only [xaT,sum_mul]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  calc
    _ ≤ ∑ i,|(∑ j,K i j*cutSign (t j))*cutSign (s i)|:=by
      rw [he]
      exact abs_sum_le_sum_abs _ _
    _=F t:=by simp [F,abs_mul,xeS]
    _≤F δ:=hmax t (mem_univ _)
    _ ≤ _:=hσ
end JD
end OAI

namespace OAI
open Finset
open scoped BigOperators
namespace JD
section Extension
variable {ι A:Type*} [Fintype ι] [DecidableEq A]
noncomputable def xcL (G:Finset (ι → A)) (hG:G.Nonempty)
    (f:(ι → A) → ℝ) (c L:ℝ) (x:ι → A):ℝ:=
  min L (G.inf' hG (fun y => f y+c*hammingDist x y))
theorem xlO (G:Finset (ι → A)) (hG:G.Nonempty)
    (f:(ι → A) → ℝ) (c L:ℝ) (x:ι → A) :
    xcL G hG f c L x≤L:=min_le_left _ _
theorem xgF (G:Finset (ι → A)) (hG:G.Nonempty)
    (f:(ι → A) → ℝ) {c L:ℝ}
    (hlip : ∀ x ∈ G,∀ y ∈ G,|f x - f y| ≤ c*hammingDist x y)
    (hupper : ∀ x ∈ G,f x≤L) {x:ι → A} (hx:x ∈ G) :
    xcL G hG f c L x=f x:=by
  have hlow:f x≤G.inf' hG (fun y => f y+c*hammingDist x y):=by
    apply Finset.le_inf'
    intro y hy
    have h:=(le_abs_self (f x - f y)).trans (hlip x hx y hy)
    linarith
  have hhigh:G.inf' hG (fun y => f y+c*hammingDist x y)≤f x:=by
    calc
      _≤f x+c*(hammingDist x x:ℝ):=
        Finset.inf'_le (fun y => f y+c*(hammingDist x y:ℝ)) hx
      _=f x:=by simp
  unfold xcL
  rw [le_antisymm hhigh hlow,min_eq_right (hupper x hx)]
private theorem xhb {L a b r:ℝ} (hr:0≤r) (hab:a≤b+r) :
    min L a ≤ min L b+r:=by
  by_cases h:L≤b
  · rw [min_eq_left h]
    exact (min_le_left L a).trans (le_add_of_nonneg_right hr)
  · rw [min_eq_right (le_of_not_ge h)]
    exact (min_le_right L a).trans hab
theorem xlP (G:Finset (ι → A)) (hG:G.Nonempty)
    (f:(ι → A) → ℝ) {c:ℝ} (hc:0≤c) (L:ℝ) (x y:ι → A) :
    |xcL G hG f c L x - xcL G hG f c L y| ≤
      c*hammingDist x y:=by
  have hone (x y:ι → A) :
      G.inf' hG (fun z => f z+c*hammingDist x z) ≤
        G.inf' hG (fun z => f z+c*hammingDist y z)+c*hammingDist x y:=by
    suffices h:G.inf' hG (fun z => f z+c*hammingDist x z) -
        c*hammingDist x y≤G.inf' hG (fun z => f z+c*hammingDist y z) by
      linarith
    apply Finset.le_inf'
    intro z hz
    have hinf:=Finset.inf'_le (fun z => f z+c*(hammingDist x z:ℝ)) hz
    have htri:(hammingDist x z:ℝ)≤hammingDist x y+hammingDist y z:=by
      exact_mod_cast hammingDist_triangle x y z
    have hmul:=mul_le_mul_of_nonneg_left htri hc
    linarith
  have hxy:=xhb (L:=L) (mul_nonneg hc (Nat.cast_nonneg _)) (hone x y)
  have hyx:=xhb (L:=L) (mul_nonneg hc (Nat.cast_nonneg _)) (hone y x)
  rw [hammingDist_comm y x] at hyx
  unfold xcL
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end Extension
section FiniteProbability
variable {Ω:Type*} [Fintype Ω]
noncomputable def xaa (w:Ω → ℝ) (f:Ω → ℝ):ℝ:=
  ∑ x,w x*f x
noncomputable def xam (w:Ω → ℝ) (E:Ω → Prop):ℝ:=
  by classical exact ∑ x,if E x then w x else 0
theorem xes (w:Ω → ℝ) (hw : ∀ x,0≤w x)
    {E F:Ω → Prop} (hEF : ∀ x,E x → F x) :
    xam w E≤xam w F:=by
  classical
  apply sum_le_sum
  intro x _
  by_cases hE:E x
  · simp [hE,hEF x hE]
  · by_cases hF:F x <;> simp [hE,hF,hw x]
theorem xgy {J:Type*} [Fintype J]
    (w:Ω → ℝ) (hw : ∀ x,0≤w x) (E:J → Ω → Prop) :
    xam w (fun x => ∃ j,E j x) ≤ ∑ j,xam w (E j):=by
  classical
  unfold xam
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases h : ∃ j,E j x
  · obtain ⟨j,hj⟩:=h
    simp only [show (∃ j,E j x) from ⟨j,hj⟩,ite_true]
    have ht:(if E j x then w x else 0) ≤ ∑ k,if E k x then w x else 0:=
      single_le_sum (f:=fun k => if E k x then w x else 0)
        (fun k _ => by by_cases hk:E k x <;> simp [hk,hw x]) (mem_univ j)
    simpa [hj] using ht
  · simp only [h,ite_false]
    exact sum_nonneg (fun j _ => by by_cases hj:E j x <;> simp [hj,hw x])
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
theorem xlQ (G:Finset (ι → A)) (hG:G.Nonempty)
    (f:(ι → A) → ℝ) {c L:ℝ}
    (hlip : ∀ x ∈ G,∀ y ∈ G,|f x - f y| ≤ c*hammingDist x y)
    (hupper : ∀ x ∈ G,f x≤L) (hf : ∀ x,0≤f x)
    (w:(ι → A) → ℝ) (hw : ∀ x,0≤w x) :
    xaa w (xcL G hG f c L) ≤
      xaa w f+L*xam w (fun x => x ∉ G):=by
  have hpoint (x:ι → A):xcL G hG f c L x ≤
      f x+L*(if x ∉ G then 1 else 0):=by
    by_cases hx:x ∈ G
    · rw [xgF G hG f hlip hupper hx]
      simp [hx]
    · have hu:=xlO G hG f c L x
      simp only [hx,not_false_eq_true,if_pos,mul_one]
      linarith [hf x]
  calc
    _ ≤ ∑ x,w x*(f x+L*(if x ∉ G then 1 else 0)):=by
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (hw x)
    _ = _:=by
      simp only [xaa,xam,mul_add,sum_add_distrib,mul_sum]
      congr 1
      apply sum_congr rfl
      intro x _
      split_ifs <;> ring
end FiniteProbability
namespace PI
noncomputable def xad {ι A:Type*} [Fintype ι]
    (p:ι → A → ℝ) (x:ι → A):ℝ:=∏ i,p i (x i)
def xcp (ι A:Type*) [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] : Prop:=
  ∀ (p:ι → A → ℝ),(∀ i a,0≤p i a) → (∀ i,∑ a,p i a=1) →
    ∀ (f:(ι → A) → ℝ) (c:ℝ),0≤c →
      (∀ x y,|f x - f y| ≤ c*hammingDist x y) →
      ∀ a:ℝ,0 < a →
        xam (xad p)
          (fun x => a < f x - xaa (xad p) f) ≤
          Real.exp (-2*a^2/((Fintype.card ι:ℝ)*c^2))
end PI
section TailBound
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
theorem xhS (L x y:ℝ) : |min L x - min L y| ≤ |x - y|:=by
  simpa using abs_min_sub_min_le_max L x L y
theorem xlR (hMC:PI.xcp ι A)
    (p:ι → A → ℝ) (hp : ∀ i a,0≤p i a) (hpone : ∀ i,∑ a,p i a=1)
    (G:Finset (ι → A)) (hG:G.Nonempty) (Z:(ι → A) → ℝ)
    {c L u a:ℝ} (hc:0≤c) (hL:0≤L) (ha:0 < a)
    (hZ : ∀ x,0≤Z x)
    (hlip : ∀ x ∈ G,∀ y ∈ G,|Z x - Z y| ≤ c*hammingDist x y)
    (hmean:xaa (PI.xad p) Z +
      L*xam (PI.xad p) (fun x => x ∉ G)≤u)
    (hcut:u+a < L) :
    xam (PI.xad p)
      (fun x => x ∈ G ∧ u+a < Z x) ≤
        Real.exp (-2*a^2/((Fintype.card ι:ℝ)*c^2)):=by
  let f:(ι → A) → ℝ:=fun x => min L (Z x)
  let W:=xcL G hG f c L
  have hw (x:ι → A):0≤PI.xad p x:=
    prod_nonneg fun i _ => hp i (x i)
  have hf (x:ι → A):0≤f x:=le_min hL (hZ x)
  have hupper (x:ι → A) (_:x ∈ G):f x≤L:=min_le_left _ _
  have hflips : ∀ x ∈ G,∀ y ∈ G,|f x - f y| ≤ c*hammingDist x y:=by
    intro x hx y hy
    exact (xhS L (Z x) (Z y)).trans (hlip x hx y hy)
  have hEW:xaa (PI.xad p) W≤u:=by
    have hext:=xlQ G hG f hflips hupper hf
      (PI.xad p) hw
    have hfZ:xaa (PI.xad p) f ≤
        xaa (PI.xad p) Z:=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hw x)
    linarith
  have hWlip : ∀ x y,|W x - W y| ≤ c*hammingDist x y:=
    xlP G hG f hc L
  have htail:=hMC p hp hpone W c hc hWlip a ha
  refine (xes _ hw ?_).trans htail
  intro x ⟨hxG,hxZ⟩
  have heq:W x=f x:=xgF G hG f hflips hupper hxG
  have hxf:u+a < f x:=lt_min hcut hxZ
  rw [heq]
  linarith
end TailBound
section SparseKernel
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
private theorem xka (K K' : ι → ι → ℝ) :
    |(∑ j,|∑ i,K i j|) - (∑ j,|∑ i,K' i j|)| ≤
      ∑ j,∑ i,|K i j - K' i j|:=by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _)
theorem xlY (K K' H:ι → ι → ℝ) (T:Finset ι)
    (hsym : ∀ i j,H i j=H j i) (hH : ∀ i j,0≤H i j)
    (d:ℝ) (hrow : ∀ i,(∑ j,H i j)≤d)
    (hbound : ∀ i j,|K i j - K' i j| ≤ H i j)
    (heq : ∀ i ∉ T,∀ j ∉ T,K i j=K' i j) :
    (∑ j,∑ i,|K i j - K' i j|)≤2*T.card*d:=by
  let b:ι → ℝ:=fun i => if i ∈ T then 1 else 0
  have hterm (i j:ι) : |K i j - K' i j| ≤ H i j*b i+H i j*b j:=by
    by_cases hi:i ∈ T <;> by_cases hj:j ∈ T
    · simp only [b,hi,hj,if_pos,mul_one]
      linarith [hbound i j,hH i j]
    · simpa [b,hi,hj]
        using hbound i j
    · simpa [b,hi,hj]
        using hbound i j
    · simp [b,hi,hj,heq i hi j hj]
  have hfirst:(∑ j,∑ i,H i j*b i)≤T.card*d:=by
    rw [sum_comm]
    simp_rw [← sum_mul]
    calc
      _ = ∑ i ∈ T,∑ j,H i j:=by simp [b]
      _ ≤ ∑ _i ∈ T,d:=sum_le_sum fun i _ => hrow i
      _ = _:=by simp
  have hsecond:(∑ j,∑ i,H i j*b j)≤T.card*d:=by
    simp_rw [← sum_mul]
    calc
      _ = ∑ j ∈ T,∑ i,H i j:=by simp [b]
      _ = ∑ j ∈ T,∑ i,H j i:=by simp_rw [hsym]
      _ ≤ ∑ _j ∈ T,d:=sum_le_sum fun j _ => hrow j
      _ = _:=by simp
  have hs:=sum_le_sum (s:=(univ:Finset ι))
    (fun j _ => sum_le_sum (s:=(univ:Finset ι)) (fun i _ => hterm i j))
  simp only [sum_add_distrib] at hs
  linarith
variable {A:Type*} [DecidableEq A]
noncomputable def xbK (E:ι → ι → A → A → ℝ)
    (g:ι → A → ℝ) (x:ι → A):ℝ:=
  ∑ j,|∑ i,E i j (x i) (x j)*g i (x i)|
theorem xoX
    (E H:ι → ι → A → A → ℝ) (g:ι → A → ℝ)
    (hsym : ∀ i j a b,H i j a b=H j i b a)
    (hdom : ∀ i j a b,|E i j a b| ≤ H i j a b)
    (hg : ∀ i a,|g i a| ≤ 1) (d:ℝ) (x y:ι → A)
    (hx : ∀ i,(∑ j,H i j (x i) (x j))≤d)
    (hy : ∀ i,(∑ j,H i j (y i) (y j))≤d) :
    |xbK E g x - xbK E g y| ≤
      (4*d)*hammingDist x y:=by
  let K:ι → ι → ℝ:=fun i j => E i j (x i) (x j)*g i (x i)
  let K' : ι → ι → ℝ:=fun i j => E i j (y i) (y j)*g i (y i)
  let V:ι → ι → ℝ:=fun i j => H i j (x i) (x j)+H i j (y i) (y j)
  let T:Finset ι:=univ.filter (fun i => x i ≠ y i)
  have hV (i j:ι):0≤V i j:=add_nonneg
    ((abs_nonneg _).trans (hdom i j (x i) (x j)))
    ((abs_nonneg _).trans (hdom i j (y i) (y j)))
  have hrow (i:ι):(∑ j,V i j)≤2*d:=by
    simp only [V,sum_add_distrib]
    linarith [hx i,hy i]
  have hmul (i j:ι) (a b:A) : |E i j a b*g i a| ≤ H i j a b:=by
    rw [abs_mul]
    exact ((mul_le_mul_of_nonneg_left (hg i a) (abs_nonneg _)).trans_eq (mul_one _)).trans
      (hdom i j a b)
  have hbound (i j:ι) : |K i j - K' i j| ≤ V i j:=
    (abs_sub _ _).trans (add_le_add (hmul i j (x i) (x j)) (hmul i j (y i) (y j)))
  have heq (i:ι) (hi:i ∉ T) (j:ι) (hj:j ∉ T):K i j=K' i j:=by
    have hei:x i=y i:=by simpa [T] using hi
    have hej:x j=y j:=by simpa [T] using hj
    simp [K,K',hei,hej]
  have hmass:=xlY K K' V T
    (fun i j => by simp only [V,hsym]) hV (2*d) hrow hbound heq
  have hcol:=xka K K'
  change |xbK E g x - xbK E g y| ≤ _ at hcol
  have hc:T.card=hammingDist x y:=rfl
  rw [hc] at hmass
  nlinarith
end SparseKernel
end JD
end OAI

namespace OAI
open Finset
open scoped BigOperators
open JD.PI
namespace JD
section Expectation
variable {Ω:Type*} [Fintype Ω]
theorem xdk (w f g:Ω → ℝ) :
    xaa w (fun x => f x+g x)=xaa w f+xaa w g:=by
  simp [xaa,mul_add,sum_add_distrib]
theorem xgu (w f g:Ω → ℝ) :
    xaa w (fun x => f x - g x)=xaa w f - xaa w g:=by
  simp [xaa,mul_sub,sum_sub_distrib]
theorem xff (w f:Ω → ℝ) (c:ℝ) :
    xaa w (fun x => c*f x)=c*xaa w f:=by
  simp only [xaa,mul_sum]
  apply sum_congr rfl
  intro x _
  ring
theorem xfg (w f:Ω → ℝ) (c:ℝ) :
    xaa w (fun x => f x*c)=xaa w f*c:=by
  simp only [xaa,sum_mul,mul_assoc]
theorem xcJ (w:Ω → ℝ) (hw:(∑ x,w x)=1) (c:ℝ) :
    xaa w (fun _ => c)=c:=by
  rw [xaa,← sum_mul,hw,one_mul]
theorem xcb {J:Type*} [Fintype J] (w:Ω → ℝ) (f:J → Ω → ℝ) :
    xaa w (fun x => ∑ j,f j x) = ∑ j,xaa w (f j):=by
  simp only [xaa,mul_sum]
  exact sum_comm
theorem xbd (w:Ω → ℝ) (hw : ∀ x,0≤w x)
    {f g:Ω → ℝ} (hfg : ∀ x,f x≤g x):xaa w f≤xaa w g:=by
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x) (hw x)
theorem xlh (w f:Ω → ℝ)
    (hw : ∀ x,0≤w x) (hwone:(∑ x,w x)=1) :
    xaa w (fun x => |f x|)≤Real.sqrt (xaa w (fun x => f x^2)):=by
  have h:=Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ:Finset Ω)
    (f:=w) (g:=fun x => w x*f x^2) (r:=fun x => w x * |f x|)
    (fun x _ => hw x) (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
    (fun x _ => by rw [mul_pow,sq_abs]; ring_nf; exact le_rfl)
  rw [hwone,one_mul] at h
  exact Real.le_sqrt_of_sq_le h
theorem xgs (w f:Ω → ℝ) (hwone:(∑ x,w x)=1) :
    xaa w (fun x => (f x - xaa w f)^2) =
      xaa w (fun x => f x^2) - (xaa w f)^2:=by
  simp_rw [sub_sq,xdk,xgu]
  rw [xcJ w hwone,xfg,
    xff]
  ring
end Expectation
section IndependentSites
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
omit [DecidableEq ι] [Fintype A] in
theorem xci (p:ι → A → ℝ) (hp : ∀ i a,0≤p i a) (x:ι → A) :
    0≤xad p x:=prod_nonneg fun i _ => hp i (x i)
theorem xfz (p f:ι → A → ℝ) :
    xaa (xad p) (fun x => ∏ i,f i (x i)) =
      ∏ i,xaa (p i) (f i):=by
  simp only [xaa,xad,← prod_mul_distrib]
  simpa using (prod_univ_sum (fun _:ι => (univ:Finset A))
    (fun i a => p i a*f i a)).symm
theorem xee (p:ι → A → ℝ) (hpone : ∀ i,∑ a,p i a=1) :
    (∑ x,xad p x)=1:=by
  have h:=xfz p (fun _ _ => 1)
  simpa [xaa,hpone] using h
theorem xdJ (p:ι → A → ℝ)
    (hpone : ∀ i,∑ a,p i a=1) (i:ι) (f:A → ℝ) :
    xaa (xad p) (fun x => f (x i))=xaa (p i) f:=by
  classical
  let g:ι → A → ℝ:=fun j a => if j=i then f a else 1
  have hl (x:ι → A):(∏ j,g j (x j))=f (x i):=by simp [g]
  have hr:(∏ j,xaa (p j) (g j))=xaa (p i) f:=by
    rw [prod_eq_single i]
    · simp [g]
    · intro j _ hji
      simp [g,hji,xaa,hpone]
    · simp
  simpa only [hl,hr] using xfz p g
theorem xpg (p:ι → A → ℝ)
    (hpone : ∀ i,∑ a,p i a=1) {i j:ι} (hij:i ≠ j) (f g:A → ℝ) :
    xaa (xad p) (fun x => f (x i)*g (x j)) =
      xaa (p i) f*xaa (p j) g:=by
  classical
  let h:ι → A → ℝ:=fun k a => if k=i then f a else if k=j then g a else 1
  have hl (x:ι → A):(∏ k,h k (x k))=f (x i)*g (x j):=by
    rw [prod_eq_mul_of_mem i j (mem_univ _) (mem_univ _) hij]
    · simp [h,hij.symm]
    · intro k _ ⟨hki,hkj⟩
      simp [h,hki,hkj]
  have hr:(∏ k,xaa (p k) (h k)) =
      xaa (p i) f*xaa (p j) g:=by
    rw [prod_eq_mul_of_mem i j (mem_univ _) (mem_univ _) hij]
    · simp [h,hij.symm]
    · intro k _ ⟨hki,hkj⟩
      simp [h,hki,hkj,xaa,hpone]
  simpa only [hl,hr] using xfz p h
theorem xpf (p f:ι → A → ℝ)
    (hpone : ∀ i,∑ a,p i a=1) (hf : ∀ i,xaa (p i) (f i)=0) :
    xaa (xad p) (fun x => (∑ i,f i (x i))^2) =
      ∑ i,xaa (p i) (fun a => f i a^2):=by
  simp_rw [pow_two,sum_mul,mul_sum]
  rw [xcb]
  simp_rw [xcb]
  have hp (i j:ι) :
      xaa (xad p) (fun x => f i (x i)*f j (x j)) =
        if i=j then xaa (p i) (fun a => f i a*f i a) else 0:=by
    by_cases hij:i=j
    · subst j
      simp only [ite_true]
      exact xdJ p hpone i (fun a => f i a*f i a)
    · rw [xpg p hpone hij,hf,hf,zero_mul,if_neg hij]
  simp_rw [hp]
  simp
theorem xph (p f:ι → A → ℝ)
    (hpone : ∀ i,∑ a,p i a=1) :
    xaa (xad p)
      (fun x => ((∑ i,f i (x i)) - ∑ i,xaa (p i) (f i))^2) =
      ∑ i,(xaa (p i) (fun a => f i a^2) -
        (xaa (p i) (f i))^2):=by
  have hc (i:ι):xaa (p i)
      (fun a => f i a - xaa (p i) (f i))=0:=by
    rw [xgu,xcJ _ (hpone i),sub_self]
  have he (x:ι → A):(∑ i,f i (x i)) - ∑ i,xaa (p i) (f i) =
      ∑ i,(f i (x i) - xaa (p i) (f i)):=by rw [sum_sub_distrib]
  simp_rw [he]
  rw [xpf _ _ hpone hc]
  apply sum_congr rfl
  intro i _
  exact xgs _ _ (hpone i)
theorem xhC (p f:ι → A → ℝ)
    (hpone : ∀ i,∑ a,p i a=1) :
    xaa (xad p)
      (fun x => ((∑ i,f i (x i)) - ∑ i,xaa (p i) (f i))^2) ≤
      ∑ i,xaa (p i) (fun a => f i a^2):=by
  rw [xph p f hpone]
  exact sum_le_sum fun i _ => sub_le_self _ (sq_nonneg _)
theorem xhD (p f:ι → A → ℝ)
    (hpone : ∀ i,∑ a,p i a=1) :
    xaa (xad p) (fun x => ∑ i,f i (x i)) =
      ∑ i,xaa (p i) (f i):=by
  rw [xcb]
  apply sum_congr rfl
  intro i _
  exact xdJ p hpone i (f i)
theorem xpi (p f:ι → A → ℝ)
    (hpone : ∀ i,∑ a,p i a=1) :
    xaa (xad p) (fun x => (∑ i,f i (x i))^2) ≤
      (∑ i,xaa (p i) (f i))^2 +
        ∑ i,xaa (p i) (fun a => f i a^2):=by
  have hvar:=xhC p f hpone
  have he:=xgs (xad p)
    (fun x => ∑ i,f i (x i)) (xee p hpone)
  rw [xhD p f hpone] at he
  linarith
end IndependentSites
section ConditionalSite
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
def insertSite (k:ι) (a:A) (x : {i:ι // i ≠ k} → A) (i:ι):A:=
  if h:i=k then a else x ⟨i,h⟩
omit [Fintype ι] [Fintype A] in
@[simp] theorem xgL (k:ι) (a:A) (x : {i:ι // i ≠ k} → A) :
    insertSite k a x k=a:=by simp [insertSite]
omit [Fintype ι] [Fintype A] in
@[simp] theorem xqF (k:ι) (a:A) (x : {i:ι // i ≠ k} → A)
    (i : {i:ι // i ≠ k}):insertSite k a x i=x i:=by simp [insertSite,i.property]
omit [Fintype ι] [Fintype A] in
theorem xmd (k:ι) (x:ι → A) :
    insertSite k (x k) (fun i => x i)=x:=by
  funext i
  by_cases hi:i=k <;> simp [insertSite,hi]
omit [Fintype A] in
theorem xpd (p:ι → A → ℝ) (k:ι) (a:A)
    (x : {i:ι // i ≠ k} → A) :
    xad p (insertSite k a x) =
      p k a*xad (fun i : {i:ι // i ≠ k} => p i) x:=by
  unfold xad
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ k]
  simp
theorem xeO (p:ι → A → ℝ) (k:ι) (F:(ι → A) → ℝ) :
    xaa (xad p) F =
      xaa (p k) (fun a =>
        xaa (xad (fun i : {i:ι // i ≠ k} => p i))
          (fun x => F (insertSite k a x))):=by
  classical
  unfold xaa
  calc
    _ = ∑ z:A × ({i:ι // i ≠ k} → A),
        xad p (insertSite k z.1 z.2)*F (insertSite k z.1 z.2):=by
      refine Fintype.sum_equiv (Equiv.funSplitAt k A) _ _ ?_
      intro x
      change xad p x*F x =
        xad p (insertSite k (x k) (fun i => x i)) *
          F (insertSite k (x k) (fun i => x i))
      rw [xmd]
    _ = _:=by
      rw [Fintype.sum_prod_type]
      simp only [xpd,mul_sum,mul_assoc]
theorem xfA (p:ι → A → ℝ)
    (hpone : ∀ i,∑ a,p i a=1) {k j:ι} (hkj:k ≠ j) (F:A → A → ℝ) :
    xaa (xad p) (fun x => F (x k) (x j)) =
      xaa (p k) (fun a => xaa (p j) (F a)):=by
  rw [xeO p k]
  congr 1
  funext a
  have hj:j ≠ k:=hkj.symm
  have hh:=xdJ
    (fun i : {i:ι // i ≠ k} => p i) (fun i => hpone i) ⟨j,hj⟩ (F a)
  simpa [insertSite,hj] using hh
noncomputable def siteRowSum (K:ι → ι → A → A → ℝ) (k:ι) (x:ι → A):ℝ:=
  ∑ j,K k j (x k) (x j)
noncomputable def xat (p:ι → A → ℝ) (K:ι → ι → A → A → ℝ)
    (k:ι) (a:A):ℝ:=
  ∑ j : {j:ι // j ≠ k},xaa (p j) (fun b => K k j a b)
noncomputable def xap (p:ι → A → ℝ) (K:ι → ι → A → A → ℝ)
    (k:ι):ℝ:=
  xaa (p k) (fun a =>
    ∑ j : {j:ι // j ≠ k},xaa (p j) (fun b => K k j a b^2))
omit [Fintype A] in
theorem xfC (K:ι → ι → A → A → ℝ)
    (hdiag : ∀ i a,K i i a a=0) (k:ι) (a:A)
    (x : {i:ι // i ≠ k} → A) :
    siteRowSum K k (insertSite k a x) =
      ∑ j : {j:ι // j ≠ k},K k j a (x j):=by
  unfold siteRowSum
  rw [Fintype.sum_eq_add_sum_subtype_ne _ k]
  simp [hdiag]
theorem xfB (p:ι → A → ℝ)
    (hpone : ∀ i,∑ a,p i a=1) (K:ι → ι → A → A → ℝ)
    (hdiag : ∀ i a,K i i a a=0) (k:ι) :
    xap p K k =
      ∑ j,xaa (xad p) (fun x => K k j (x k) (x j)^2):=by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ k]
  have hz:xaa (xad p) (fun x => K k k (x k) (x k)^2)=0:=by
    simp [xaa,hdiag]
  rw [hz,zero_add]
  unfold xap
  rw [xcb]
  apply sum_congr rfl
  intro j _
  exact (xfA p hpone (Ne.symm j.property)
    (fun a b => K k j a b^2)).symm
theorem xhE (p:ι → A → ℝ)
    (hp : ∀ i a,0≤p i a) (hpone : ∀ i,∑ a,p i a=1)
    (K:ι → ι → A → A → ℝ) (hdiag : ∀ i a,K i i a a=0) (k:ι) :
    xaa (xad p)
      (fun x => (siteRowSum K k x - xat p K k (x k))^2) ≤
        xap p K k:=by
  rw [xeO p k]
  unfold xap
  apply xbd (p k) (hp k)
  intro a
  simp only [xfC K hdiag,xgL,xat]
  exact xhC
    (fun i : {i:ι // i ≠ k} => p i) (fun j b => K k j a b) (fun i => hpone i)
theorem xpo (p:ι → A → ℝ)
    (hp : ∀ i a,0≤p i a) (hpone : ∀ i,∑ a,p i a=1)
    (K:ι → ι → A → A → ℝ) (hdiag : ∀ i a,K i i a a=0) (k:ι) :
    xaa (xad p)
      (fun x => |siteRowSum K k x - xat p K k (x k)|) ≤
        Real.sqrt (xap p K k):=by
  exact (xlh _ _ (xci p hp)
    (xee p hpone)).trans
      (Real.sqrt_le_sqrt (xhE p hp hpone K hdiag k))
theorem xpp (p:ι → A → ℝ)
    (hp : ∀ i a,0≤p i a) (hpone : ∀ i,∑ a,p i a=1)
    (K:ι → ι → A → A → ℝ) (hdiag : ∀ i a,K i i a a=0) (k:ι) :
    xaa (xad p) (fun x => |siteRowSum K k x|) ≤
      xaa (p k) (fun a => |xat p K k a|) +
        Real.sqrt (xap p K k):=by
  have htriangle (x:ι → A) : |siteRowSum K k x| ≤
      |siteRowSum K k x - xat p K k (x k)| + |xat p K k (x k)|:=by
    simpa using abs_add_le (siteRowSum K k x - xat p K k (x k))
      (xat p K k (x k))
  have ht:=xbd (xad p) (xci p hp) htriangle
  rw [xdk,xdJ p hpone k
    (fun a => |xat p K k a|)] at ht
  have he:=xpo p hp hpone K hdiag k
  linarith
theorem xps (p:ι → A → ℝ)
    (hp : ∀ i a,0≤p i a) (hpone : ∀ i,∑ a,p i a=1)
    (K:ι → ι → A → A → ℝ) (hdiag : ∀ i a,K i i a a=0)
    (k:ι) (C:ℝ) (hmean : ∀ a,|xat p K k a| ≤ C) :
    xaa (xad p) (fun x => siteRowSum K k x^2) ≤
      C^2+xap p K k:=by
  rw [xeO p k]
  have hb (a:A):xaa
      (xad (fun j : {j:ι // j ≠ k} => p j))
      (fun x => siteRowSum K k (insertSite k a x)^2) ≤
        C^2 + ∑ j : {j:ι // j ≠ k},xaa (p j) (fun b => K k j a b^2):=by
    simp only [xfC K hdiag]
    have hs:=xpi (fun j : {j:ι // j ≠ k} => p j)
      (fun j b => K k j a b) (fun j => hpone j)
    have hm:xat p K k a^2≤C^2:=by
      have hC:0≤C:=(abs_nonneg _).trans (hmean a)
      nlinarith [sq_abs (xat p K k a),
        (sq_le_sq₀ (abs_nonneg (xat p K k a)) hC).mpr (hmean a)]
    change _≤C^2+_
    change _≤xat p K k a^2+_ at hs
    linarith
  calc
    _≤xaa (p k) (fun a => C^2 +
        ∑ j : {j:ι // j ≠ k},xaa (p j) (fun b => K k j a b^2)):=
      xbd (p k) (hp k) hb
    _ = _:=by rw [xdk,xcJ _ (hpone k)]; rfl
theorem xpt (p:ι → A → ℝ)
    (hp : ∀ i a,0≤p i a) (hpone : ∀ i,∑ a,p i a=1)
    (K:ι → ι → A → A → ℝ) (hdiag : ∀ i a,K i i a a=0) :
    xaa (xad p) (fun x => ∑ k,|siteRowSum K k x|) ≤
      (∑ k,xaa (p k) (fun a => |xat p K k a|)) +
        ∑ k,Real.sqrt (xap p K k):=by
  rw [xcb,← sum_add_distrib]
  exact sum_le_sum fun k _ => xpp p hp hpone K hdiag k
theorem xpr (p:ι → A → ℝ)
    (hpone : ∀ i,∑ a,p i a=1) (K:ι → ι → A → A → ℝ)
    (hdiag : ∀ i a,K i i a a=0) (k:ι) (h:A → ℝ) :
    xaa (xad p) (fun x => siteRowSum K k x*h (x k)) =
      xaa (p k) (fun a => xat p K k a*h a):=by
  rw [xeO p k]
  congr 1
  funext a
  simp only [xfC K hdiag,xgL]
  rw [xfg,
    xhD (fun j : {j:ι // j ≠ k} => p j)
      (fun j b => K k j a b) (fun j => hpone j)]
  rfl
theorem xpu (p:ι → A → ℝ)
    (hp : ∀ i a,0≤p i a) (hpone : ∀ i,∑ a,p i a=1)
    (K:ι → ι → A → A → ℝ) (hdiag : ∀ i a,K i i a a=0) (C:ℝ)
    (htest : ∀ h:ι → A → ℝ,(∀ i a,|h i a| ≤ 1) →
      xaa (xad p) (fun x => ∑ k,siteRowSum K k x*h k (x k))≤C) :
    xaa (xad p) (fun x => ∑ k,|siteRowSum K k x|) ≤
      C + ∑ k,Real.sqrt (xap p K k):=by
  let h:ι → A → ℝ:=fun k a => xbB (xat p K k a)
  have hb:=htest h (fun i a => by simp [h])
  have he:xaa (xad p)
      (fun x => ∑ k,siteRowSum K k x*h k (x k)) =
        ∑ k,xaa (p k) (fun a => |xat p K k a|):=by
    rw [xcb]
    apply sum_congr rfl
    intro k _
    rw [xpr p hpone K hdiag k (h k)]
    simp only [h,xmL]
  rw [he] at hb
  have hh:=xpt p hp hpone K hdiag
  linarith
end ConditionalSite
end JD
end OAI

namespace OAI
namespace JD
open Finset
open Classical in
theorem xio {α:Type*} [DecidableEq α]
    (P A:Finset α) (q:α → ℝ) (hA:A ⊆ P) :
    (∑ S ∈ P.powerset,if A ⊆ S then xaf P q S else 0) =
      ∏ p ∈ A,q p:=by
  have hm {S:Finset α} (hS:S ⊆ P) (hAS:A ⊆ S) :
      xaf P q S =
        (∏ p ∈ A,q p)*xaf (P \ A) q (S \ A):=by
    have he:(P \ A) \ (S \ A)=P \ S:=by
      ext p
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hp,ha⟩,hs⟩
        exact ⟨hp,fun h => hs ⟨h,ha⟩⟩
      · rintro ⟨hp,hs⟩
        exact ⟨⟨hp,fun h => hs (hAS h)⟩,fun h => hs h.1⟩
    unfold xaf
    rw [he,← prod_sdiff hAS]
    ring
  calc
    _ = ∑ S ∈ P.powerset.filter (fun S => A ⊆ S),xaf P q S:=by
      rw [sum_filter]
    _ = ∑ T ∈ (P \ A).powerset,(∏ p ∈ A,q p)*xaf (P \ A) q T:=by
      apply sum_bij (fun S _ => S \ A)
      · intro S hS
        apply mem_powerset.mpr
        intro p hp
        exact Finset.mem_sdiff.mpr ⟨(mem_powerset.mp (mem_filter.mp hS).1)
          (Finset.mem_sdiff.mp hp).1,(Finset.mem_sdiff.mp hp).2⟩
      · intro S hS T hT he
        have hAS:=(mem_filter.mp hS).2
        have hAT:=(mem_filter.mp hT).2
        have hs:=sdiff_union_of_subset hAS
        have ht:=sdiff_union_of_subset hAT
        rw [he] at hs
        exact hs.symm.trans ht
      · intro T hT
        have ht:=mem_powerset.mp hT
        refine ⟨A ∪ T,mem_filter.mpr ⟨mem_powerset.mpr (union_subset hA (ht.trans sdiff_subset)),
          subset_union_left⟩,?_⟩
        ext p
        have hp:p ∈ T → p ∉ A:=fun h => (Finset.mem_sdiff.mp (ht h)).2
        simp only [Finset.mem_sdiff,mem_union]
        tauto
      · intro S hS
        exact hm (mem_powerset.mp (mem_filter.mp hS).1) (mem_filter.mp hS).2
    _ = _:=by rw [← mul_sum,xdv,mul_one]
end JD
end OAI

namespace OAI
open Finset
open scoped BigOperators
open JD.PI
namespace JD
section ProbabilityTransfer
variable {Ω:Type*} [Fintype Ω]
theorem xlo (w:Ω → ℝ) (hw : ∀ x,0≤w x) (E:Ω → Prop) :
    0≤xam w E:=by
  classical
  exact sum_nonneg fun x _ => by by_cases h:E x <;> simp [h,hw x]
theorem xdY (w f:Ω → ℝ) (hw : ∀ x,0≤w x)
    (hf : ∀ x,0≤f x):0≤xaa w f:=
  sum_nonneg fun x _ => mul_nonneg (hw x) (hf x)
theorem xli (w A:Ω → ℝ) (hw : ∀ x,0≤w x)
    (B:Ω → Prop) [DecidablePred B] :
    xaa w (fun x => if B x then A x else 0) ≤
      Real.sqrt (xaa w (fun x => A x^2)*xam w B):=by
  classical
  have h:=Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ:Finset Ω)
    (f:=fun x => w x*A x^2) (g:=fun x => if B x then w x else 0)
    (r:=fun x => w x*(if B x then A x else 0))
    (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
    (fun x _ => by by_cases hb:B x <;> simp [hb,hw x])
    (fun x _ => by
      by_cases hb:B x
      · simp only [hb,ite_true]
        ring_nf
        exact le_rfl
      · simp [hb])
  have hprob:(∑ x,if B x then w x else 0)=xam w B:=by
    unfold xam
    apply sum_congr rfl
    intro x _
    by_cases hx:B x <;> simp [hx]
  rw [hprob] at h
  exact Real.le_sqrt_of_sq_le h
theorem xlm {J:Type*} [Fintype J]
    (w:Ω → ℝ) (hw : ∀ x,0≤w x) (G:Ω → Prop) (E:J → Ω → Prop) :
    xam w (fun x => ¬ G x ∨ ∃ j,E j x) ≤
      xam w (fun x => ¬ G x) +
        ∑ j,xam w (fun x => G x ∧ E j x):=by
  classical
  have hs:xam w (fun x => ¬ G x ∨ ∃ j,E j x) =
      xam w (fun x => ¬ G x) +
        xam w (fun x => ∃ j,G x ∧ E j x):=by
    unfold xam
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hg:G x <;> simp [hg]
  rw [hs]
  have hu:=xgy w hw (fun j x => G x ∧ E j x)
  linarith
theorem xlk {J:Type*} [Fintype J]
    (w:Ω → ℝ) (hw : ∀ x,0≤w x) (hwone:(∑ x,w x)=1)
    (X A:Ω → ℝ) (Z:J → Ω → ℝ) (G:Ω → Prop)
    (e u V t:ℝ) (hthreshold:0≤u+e) (hV:0≤V)
    (hdom : ∀ x,X x≤A x)
    (hgood : ∀ x,G x → ∃ j,X x≤Z j x+e)
    (htail : ∀ j,xam w (fun x => G x ∧ u < Z j x)≤t)
    (hmoment:xaa w (fun x => A x^2)≤V) :
    xaa w X≤u+e +
      Real.sqrt (V*(xam w (fun x => ¬ G x)+(Fintype.card J:ℝ)*t)):=by
  classical
  let B:Ω → Prop:=fun x => ¬ G x ∨ ∃ j,u < Z j x
  have hB:xam w B ≤
      xam w (fun x => ¬ G x)+(Fintype.card J:ℝ)*t:=by
    have hu:=xlm w hw G (fun j x => u < Z j x)
    have hs:=sum_le_sum (s:=(univ:Finset J)) (fun j _ => htail j)
    simp only [sum_const,card_univ,nsmul_eq_mul] at hs
    exact hu.trans (by linarith)
  have hpoint (x:Ω):X x≤u+e+(if B x then A x else 0):=by
    by_cases hb:B x
    · simp only [hb,ite_true]
      linarith [hdom x]
    · have hg:G x:=by
        by_contra hng
        exact hb (Or.inl hng)
      obtain ⟨j,hj⟩:=hgood x hg
      have hz:Z j x≤u:=by
        by_contra hzu
        exact hb (Or.inr ⟨j,lt_of_not_ge hzu⟩)
      simp only [hb,ite_false,add_zero]
      linarith
  have hE:=xbd w hw hpoint
  rw [xdk,xcJ w hwone] at hE
  have hcs:=xli w A hw B
  have hmul:xaa w (fun x => A x^2)*xam w B ≤
      V*(xam w (fun x => ¬ G x)+(Fintype.card J:ℝ)*t):=
    mul_le_mul hmoment hB (xlo w hw B) hV
  have hsqrt:=Real.sqrt_le_sqrt hmul
  linarith
end ProbabilityTransfer
section CutFamily
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
noncomputable def xdm (K:ι → ι → ℝ):ℝ:=
  (univ:Finset ((ι → Bool) × (ι → Bool))).sup' univ_nonempty
    (fun st => |xaT K (fun i => cutSign (st.1 i)) (fun j => cutSign (st.2 j))|)
theorem xfn (K:ι → ι → ℝ) (C:ℝ)
    (hC : ∀ s t:ι → Bool,
      |xaT K (fun i => cutSign (s i)) (fun j => cutSign (t j))| ≤ C) :
    xdm K≤C:=by
  apply Finset.sup'_le
  intro st _
  exact hC st.1 st.2
theorem xml (K:ι → ι → ℝ):0≤xdm K:=by
  exact (abs_nonneg _).trans (Finset.le_sup'
    (fun st:(ι → Bool) × (ι → Bool) =>
      |xaT K (fun i => cutSign (st.1 i)) (fun j => cutSign (st.2 j))|)
    (mem_univ ((fun _ => false),(fun _ => false))))
theorem xmk (K:ι → ι → ℝ) :
    xdm K ≤ ∑ i,∑ j,|K i j|:=by
  apply xfn
  intro s t
  unfold xaT
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp [abs_mul,xeS]
abbrev xbE (m:ℕ):=(Fin m → ι) × (Fin m → Bool)
omit [DecidableEq ι] in
theorem xjw (m:ℕ) :
    Fintype.card (xbE (ι:=ι) m)=(2*Fintype.card ι)^m:=by
  simp only [xbE,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool]
  rw [← Nat.mul_pow,Nat.mul_comm]
noncomputable def xjZ {m:ℕ} (K:ι → ι → ℝ)
    (s:xbE (ι:=ι) m) (i:ι):ℝ:=
  xbB (∑ a,K i (s.1 a)*cutSign (s.2 a))
noncomputable def xgc {m:ℕ} (K:ι → ι → ℝ)
    (s:xbE (ι:=ι) m):ℝ:=
  xdo K (univ.image s.1) (xjZ K s)
theorem xmm [Nonempty ι] (K:ι → ι → ℝ)
    (hsym : ∀ i j,K i j=K j i) (d Q:ℝ)
    (hrow : ∀ i,(∑ j,|K i j|)≤d) (hsquare:(∑ i,∑ j,K i j^2)≤Q)
    (m:ℕ) (hm:0 < m) :
    ∃ s:xbE (ι:=ι) m,xdm K≤xgc K s +
      (2*Real.sqrt ((Fintype.card ι:ℝ)*((Fintype.card ι:ℝ)/m*Q))+2*m*d):=by
  obtain ⟨δ,σ,_,hσ⟩:=xkS K hsym d hrow m hm
  refine ⟨(σ,fun a => δ (σ a)),?_⟩
  have hc:=xfn K _ hσ
  have hmult:(Fintype.card ι:ℝ) *
      ((Fintype.card ι:ℝ)/m * ∑ i,∑ j,K i j^2) ≤
        (Fintype.card ι:ℝ)*((Fintype.card ι:ℝ)/m*Q):=by
    gcongr
  have hsqrt:=Real.sqrt_le_sqrt hmult
  change xdm K ≤
    xdo K (univ.image σ) (xdI K (fun j => cutSign (δ j)) σ)+_
  linarith
noncomputable def xav (K:ι → ι → ℝ):ℝ:=
  xdm K/Fintype.card ι
noncomputable def xaG (K:ι → ι → ℝ):ℝ:=
  (∑ i,∑ j,|K i j|)/Fintype.card ι
noncomputable def xcG {m:ℕ} (K:ι → ι → ℝ)
    (s:xbE (ι:=ι) m):ℝ:=xgc K s/Fintype.card ι
noncomputable def xcg (d Q:ℝ) (m:ℕ):ℝ:=
  (2*Real.sqrt ((Fintype.card ι:ℝ)*((Fintype.card ι:ℝ)/m*Q)) +
    2*m*d)/Fintype.card ι
theorem xex (K:ι → ι → ℝ) :
    xav K≤xaG K:=
  div_le_div_of_nonneg_right (xmk K) (Nat.cast_nonneg _)
theorem xmo [Nonempty ι] (K:ι → ι → ℝ)
    (hsym : ∀ i j,K i j=K j i) (d Q:ℝ)
    (hrow : ∀ i,(∑ j,|K i j|)≤d) (hsquare:(∑ i,∑ j,K i j^2)≤Q)
    (m:ℕ) (hm:0 < m) :
    ∃ s:xbE (ι:=ι) m,
      xav K≤xcG K s+xcg (ι:=ι) d Q m:=by
  obtain ⟨s,hs⟩:=xmm K hsym d Q hrow hsquare m hm
  refine ⟨s,?_⟩
  have hh:=div_le_div_of_nonneg_right hs (Nat.cast_nonneg (Fintype.card ι):(0:ℝ) ≤ _)
  simpa only [xav,xcG,xcg,add_div] using hh
end CutFamily
section RandomMatrix
variable {Ω ι:Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem xnu
    (w:Ω → ℝ) (hw : ∀ x,0≤w x) (hwone:(∑ x,w x)=1)
    (K:Ω → ι → ι → ℝ) (G:Ω → Prop) (d Q u V t:ℝ)
    (m:ℕ) (hm:0 < m) (hV:0≤V)
    (hthreshold:0≤u+xcg (ι:=ι) d Q m)
    (hsym : ∀ x,G x → ∀ i j,K x i j=K x j i)
    (hrow : ∀ x,G x → ∀ i,(∑ j,|K x i j|)≤d)
    (hsquare : ∀ x,G x → (∑ i,∑ j,K x i j^2)≤Q)
    (htail : ∀ s:xbE (ι:=ι) m,
      xam w (fun x => G x ∧ u < xcG (K x) s)≤t)
    (hmoment:xaa w (fun x => xaG (K x)^2)≤V) :
    xaa w (fun x => xav (K x)) ≤
      u+xcg (ι:=ι) d Q m +
        Real.sqrt (V*(xam w (fun x => ¬ G x) +
          (((2*Fintype.card ι)^m:ℕ):ℝ)*t)):=by
  have hh:=xlk w hw hwone
    (fun x => xav (K x)) (fun x => xaG (K x))
    (fun s x => xcG (K x) s) G
    (xcg (ι:=ι) d Q m) u V t hthreshold hV
    (fun x => xex (K x))
    (fun x hx => xmo (K x) (hsym x hx) d Q (hrow x hx) (hsquare x hx) m hm)
    htail hmoment
  simpa only [xjw] using hh
end RandomMatrix
section KernelMoments
variable {Ω ι:Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem xgt (w f:Ω → ℝ) (c:ℝ) :
    xaa w (fun x => f x/c)=xaa w f/c:=by
  simp only [div_eq_mul_inv,xfg]
omit [DecidableEq ι] in
theorem xmj (K:ι → ι → ℝ) :
    xaG K^2 ≤
      (∑ i,(∑ j,|K i j|)^2)/Fintype.card ι:=by
  have hN:(Fintype.card ι:ℝ) ≠ 0:=by exact_mod_cast Fintype.card_ne_zero
  have hcs:=Finset.sum_mul_sq_le_sq_mul_sq (univ:Finset ι)
    (fun _ => (1:ℝ)) (fun i => ∑ j,|K i j|)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hcs
  unfold xaG
  calc
    _=(∑ i,∑ j,|K i j|)^2/(Fintype.card ι:ℝ)^2:=div_pow _ _ _
    _≤((Fintype.card ι:ℝ) * ∑ i,(∑ j,|K i j|)^2) /
        (Fintype.card ι:ℝ)^2:=div_le_div_of_nonneg_right hcs (sq_nonneg _)
    _ = _:=by field_simp
omit [DecidableEq ι] in
theorem xmi
    (w:Ω → ℝ) (hw : ∀ x,0≤w x) (K:Ω → ι → ι → ℝ) (V:ℝ)
    (hrow : ∀ i,xaa w (fun x => (∑ j,|K x i j|)^2)≤V) :
    xaa w (fun x => xaG (K x)^2)≤V:=by
  have hN:(0:ℝ) < Fintype.card ι:=by exact_mod_cast Fintype.card_pos
  calc
    _≤xaa w
        (fun x => (∑ i,(∑ j,|K x i j|)^2)/Fintype.card ι):=
      xbd w hw (fun x => xmj (K x))
    _=(∑ i,xaa w (fun x => (∑ j,|K x i j|)^2)) /
        Fintype.card ι:=by rw [xgt,xcb]
    _≤(∑ _i:ι,V)/Fintype.card ι:=
      div_le_div_of_nonneg_right (sum_le_sum (fun i _ => hrow i)) hN.le
    _=V:=by simp [hN.ne']
end KernelMoments
section SiteKernel
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype A]
def xaw (E:ι → ι → A → A → ℝ) (x:ι → A) (i j:ι):ℝ:=
  E i j (x i) (x j)
theorem xnz
    (p:ι → A → ℝ) (hp : ∀ i a,0≤p i a) (hpone : ∀ i,∑ a,p i a=1)
    (E H:ι → ι → A → A → ℝ)
    (hdom : ∀ i j a b,|E i j a b| ≤ H i j a b)
    (hdiag : ∀ i a,H i i a a=0) (C q:ℝ)
    (hmean : ∀ i a,|xat p H i a| ≤ C)
    (hsquare : ∀ i,(∑ j,xaa (xad p)
      (fun x => H i j (x i) (x j)^2))≤q) :
    xaa (xad p)
      (fun x => xaG (xaw E x)^2)≤C^2+q:=by
  apply xmi _ (xci p hp)
  intro i
  have hrow:xaa (xad p) (fun x => siteRowSum H i x^2) ≤
      C^2+q:=by
    have hh:=xps p hp hpone H hdiag i C (hmean i)
    rw [xfB p hpone H hdiag i] at hh
    linarith [hsquare i]
  refine (xbd (xad p) (xci p hp) ?_).trans hrow
  intro x
  have hsum:(∑ j,|xaw E x i j|)≤ siteRowSum H i x:=
    sum_le_sum fun j _ => hdom i j (x i) (x j)
  exact sq_le_sq₀ (sum_nonneg fun _ _ => abs_nonneg _)
    ((sum_nonneg fun _ _ => abs_nonneg _).trans hsum) |>.mpr hsum
theorem xpb
    (p:ι → A → ℝ) (hp : ∀ i a,0≤p i a) (hpone : ∀ i,∑ a,p i a=1)
    (E H:ι → ι → A → A → ℝ) (G:(ι → A) → Prop)
    (hdom : ∀ i j a b,|E i j a b| ≤ H i j a b)
    (hdiag : ∀ i a,H i i a a=0) (hsym : ∀ i j a b,E i j a b=E j i b a)
    (C q d Q u t:ℝ) (m:ℕ) (hm:0 < m) (hq:0≤q)
    (hmean : ∀ i a,|xat p H i a| ≤ C)
    (hsquare : ∀ i,(∑ j,xaa (xad p)
      (fun x => H i j (x i) (x j)^2))≤q)
    (hthreshold:0≤u+xcg (ι:=ι) d Q m)
    (hrowG : ∀ x,G x → ∀ i,(∑ j,|E i j (x i) (x j)|)≤d)
    (hsquareG : ∀ x,G x → (∑ i,∑ j,E i j (x i) (x j)^2)≤Q)
    (htail : ∀ s:xbE (ι:=ι) m,
      xam (xad p)
        (fun x => G x ∧ u < xcG (xaw E x) s)≤t) :
    xaa (xad p) (fun x => xav (xaw E x)) ≤
      u+xcg (ι:=ι) d Q m +
        Real.sqrt ((C^2+q)*(xam (xad p) (fun x => ¬ G x) +
          (((2*Fintype.card ι)^m:ℕ):ℝ)*t)):=by
  apply xnu _ (xci p hp) (xee p hpone)
    (xaw E) G d Q u (C^2+q) t m hm (add_nonneg (sq_nonneg C) hq) hthreshold
  · intro x _ i j
    exact hsym i j (x i) (x j)
  · exact hrowG
  · exact hsquareG
  · exact htail
  · exact xnz p hp hpone E H hdom hdiag C q hmean hsquare
end SiteKernel
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xnx {ι κ:Type*} [Fintype ι] [Fintype κ]
    (K:ι → κ → κ → ℝ) (f g:κ → ℝ) :
    xaT (fun i k => ∑ e,K e i k) f g = ∑ e,xaT (K e) f g:=by
  unfold xaT
  simp only [sum_mul]
  calc
    _ = ∑ i,∑ e,∑ k,K e i k*f i*g k:=by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _:=by rw [sum_comm]
noncomputable def xbo {ι κ:Type*} [Fintype ι] [DecidableEq κ]
    (row col:ι → κ) (v:ι → ℝ) (i k:κ):ℝ:=
  ∑ e,((if i=row e then if k=col e then v e else 0 else 0)+
    (if i=col e then if k=row e then v e else 0 else 0))
theorem xjk {ι κ:Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (row col:ι → κ) (v:ι → ℝ) (f g:κ → ℝ) :
    xaT (xbo row col v) f g =
      ∑ e,v e*(f (row e)*g (col e)+f (col e)*g (row e)):=by
  unfold xbo
  rw [xnx]
  apply sum_congr rfl
  intro e _
  simp [xaT,add_mul,ite_mul,sum_add_distrib]; ring
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open PI
open scoped Topology
noncomputable def xbZ {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xah M → ℝ)
    (e:xah M) (R:Finset ℕ):ℝ:=
  (xaA B L τ C (xbn e) *
    xaE B L τ C (S e.1.1 \ e.2.1) *
    (xaA B L τ C (xbs e) *
      xaE B L τ C (S e.1.2 \ e.2.2)) *
    (xaA B L τ C (xaB e) *
      xaE B L τ C R))/(B:ℝ)*χ e
noncomputable def xau (B:ℕ) (R:(xab B).powerset):ℝ:=
  xaf (xab B) (fun p => 1/(p:ℝ)) R.val
theorem xcY (B:ℕ) (R:(xab B).powerset) :
    0≤xau B R:=by
  apply xcT (mem_powerset.mp R.property)
  intro p hp
  have hp1:(1:ℝ)≤p:=by exact_mod_cast (xbX B p hp).one_le
  exact ⟨by positivity,(div_le_one (by linarith:(0:ℝ) < p)).mpr hp1⟩
theorem xgJ (B:ℕ):(∑ R,xau B R)=1:=by
  exact (sum_coe_sort _ _).trans (xdv _ _)
theorem xfb {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xah M → ℝ)
    (hχ : ∀ e,0 ≤ χ e) (e:xah M) (R:Finset ℕ) :
    0≤xbZ B L τ C S χ e R:=by
  unfold xbZ
  exact mul_nonneg (div_nonneg
    (mul_nonneg
      (mul_nonneg (mul_nonneg (xdb _ _ _ _ _)
        (xdc _ _ _ _ _))
        (mul_nonneg (xdb _ _ _ _ _)
          (xdc _ _ _ _ _)))
      (mul_nonneg (xdb _ _ _ _ _)
        (xdc _ _ _ _ _))) (Nat.cast_nonneg B)) (hχ e)
theorem xjp {L:ℕ} (hL:1≤L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ≤xbm) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (M:ℕ) (S:Fin M → Finset ℕ)
      (χ:xah M → ℝ),(∀ e,χ e≤1) →
      ∀ (e:xah M) (R:Finset ℕ),
        xbZ B L τ C S χ e R≤(B:ℝ)^(-(7/100:ℝ)):=by
  filter_upwards [xpz hL hτ hτsmall] with B hB
  intro C M S χ hχ e R
  have hn:=xfb B L τ C S (fun _ => 1) (by simp) e R
  have he:xbZ B L τ C S χ e R =
      xbZ B L τ C S (fun _ => 1) e R*χ e:=by
    simp only [xbZ,mul_one]
  rw [he]
  exact (mul_le_of_le_one_right hn (hχ e)).trans
    (by simpa only [xbZ,mul_one] using
      hB C (xbn e) (xbs e) (xaB e)
          (S e.1.1 \ e.2.1) (S e.1.2 \ e.2.2) R)
noncomputable def xaD {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xah M → ℝ)
    (e:xah M):ℝ:=
  xaa (xau B)
    (fun R => xbZ B L τ C S χ e R.val)
noncomputable def xay (B L T H M:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xah M → ℝ):Fin M → Fin M → ℝ:=
  xbo (fun e:xaV B L T H M τ C S => e.val.1.1)
    (fun e => e.val.1.2) (fun e => xaD B L τ C S χ e.val)
noncomputable def xlZ (B L T H M:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xah M → ℝ)
    (R:xaV B L T H M τ C S → (xab B).powerset) :
    Fin M → Fin M → ℝ:=
  xbo (fun e:xaV B L T H M τ C S => e.val.1.1)
    (fun e => e.val.1.2) (fun e => xbZ B L τ C S χ e.val (R e).val)
theorem xjl {ι κ:Type*} [Fintype ι] [DecidableEq κ]
    (row col:ι → κ) (v w:ι → ℝ) (i k:κ) :
    xbo row col (fun e => v e-w e) i k =
      xbo row col v i k-xbo row col w i k:=by
  unfold xbo
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  split_ifs <;> ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xeW (M:ℕ) (P:Finset ℕ) (n:ℕ) :
    P → (univ:Finset (Fin M)).powerset:=
  fun p => xcw M p.val (n:ZMod p.val)
theorem xfP (M:ℕ) (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (hlarge : ∀ p ∈ P,M < p)
    (F:(P → (univ:Finset (Fin M)).powerset) → ℝ) :
    (∑ n ∈ range (∏ p ∈ P,p),F (xeW M P n))/
        (∏ p ∈ P,(p:ℝ)) =
      ∑ x,xdy univ (fun p:P => fun _:Fin M => 1/(p.val:ℝ)) x*F x:=by
  classical
  let : ∀ p:P,NeZero p.val:=fun p => ⟨(hP p.val p.property).ne_zero⟩
  have hcop:Pairwise (fun p q:P => p.val.Coprime q.val):=by
    intro p q hpq
    exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  have hc:=xgi (fun p:P => p.val) hcop
    (fun x => F (fun p => xcw M p.val (x p)))
  have hp:=xgB
    (fun (p:P) (_:ZMod p.val) => 1/(p.val:ℝ))
    (fun p:P => xcw M p.val) (fun x => (F x:ℂ))
  simp only [xfO M _ (hlarge _ (Subtype.property _))] at hp
  have hp' : (∑ x,xdy univ
      (fun p:P => fun _:Fin M => 1/(p.val:ℝ)) x*F x) =
      ∑ x,xak (fun (p:P) (_:ZMod p.val) => 1/(p.val:ℝ)) x *
        F (fun p => xcw M p.val (x p)):=by
    exact_mod_cast hp
  rw [P.prod_coe_sort (fun p:ℕ => p),P.prod_coe_sort (fun p:ℕ => (p:ℝ))] at hc
  exact hc.trans hp'.symm
theorem xiD (M:ℕ) (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (hlarge : ∀ p ∈ P,M < p)
    (F:(P → (univ:Finset (Fin M)).powerset) → ℝ)
    {L:ℝ} (hL:0≤L) (hF : ∀ x,|F x| ≤ L) :
    |(∑ n ∈ range (∏ p ∈ P,p),F (xeW M P n))/
        (∏ p ∈ P,(p:ℝ)) -
      ∑ x,xdg univ (fun p:P => fun _:Fin M => 1/(p.val:ℝ)) x*F x| ≤
        2*L*(M:ℝ)^2*(∑ p ∈ P,1/(p:ℝ)^2):=by
  have hcard : ∀ p ∈ P,(univ:Finset (Fin M)).card≤p:=by
    intro p hp
    simpa using (hlarge p hp).le
  have h:=xjx (univ:Finset (Fin M)) P hP hcard
    (fun x => (F x:ℂ)) hL
    (fun x => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hF x)
  rw [xfP M P hP hlarge F]
  simpa only [← Complex.ofReal_mul,← Complex.ofReal_sum,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,card_univ,Fintype.card_fin] using h
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xct {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (P:Finset ℕ):(P → I.powerset) ≃ (I → P.powerset):=
  (Equiv.piCongrRight (fun _:P => xbf I)).trans
    ((Equiv.piComm (fun (_:P) (_:I) => Bool)).trans
      (Equiv.piCongrRight (fun _:I => (xbf P).symm)))
theorem xhk {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (P:Finset ℕ) (x:P → I.powerset) (i:I) (p:P) :
    xbf P (xct I P x i) p=xbf I (x p) i:=by
  simp [xct]
  rfl
theorem xnm {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (P:Finset ℕ) (x:P → I.powerset) (i:I) (p:P) :
    p.val ∈ (xct I P x i).val ↔ i.val ∈ (x p).val:=by
  have h:=xhk I P x i p
  by_cases hp:p.val ∈ (xct I P x i).val <;>
    by_cases hi:i.val ∈ (x p).val <;> simp_all [xbf]
theorem xnl {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (P:Finset ℕ) (q:ℕ → ℝ) (x:P → I.powerset) :
    xdg I (fun p:P => fun _ => q p.val) x =
      xak (fun _:I => fun S:P.powerset => xaf P q S.val)
        (xct I P x):=by
  classical
  have hl (p:P):xaf I (fun _:ι => q p.val) (x p).val =
      ∏ i:I,xbz (q p.val) (xbf I (x p) i):=
    (xei I (fun _:ι => q p.val) (x p)).symm
  have hr (i:I):xaf P q (xct I P x i).val =
      ∏ p:P,xbz (q p.val) (xbf I (x p) i):=by
    rw [← xei P q (xct I P x i)]
    simp only [xak,xhk]
  change (∏ p:P,xaf I (fun _:ι => q p.val) (x p).val) =
    ∏ i:I,xaf P q (xct I P x i).val
  simp_rw [hl,hr]
  exact prod_comm
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical
abbrev xbV (B M:ℕ):=xab B → (univ:Finset (Fin M)).powerset
noncomputable def xeD {B M:ℕ} (H:xbV B M)
    (i:Fin M):Finset ℕ:=
  (xct univ (xab B) H ⟨i,mem_univ _⟩).val
theorem xni {B M:ℕ} (H:xbV B M)
    (p:xab B) (i:Fin M) :
    p.val ∈ xeD H i ↔ i ∈ (H p).val:=
  xnm univ (xab B) H ⟨i,mem_univ _⟩ p
noncomputable def xbW (B M u:ℕ):xbV B M:=
  fun p => xcw M p.val (u:ZMod p.val)
theorem xnh (B M u:ℕ) (i:Fin M) :
    xeD (xbW B M u) i =
      xbj B (u+(i.val+1)):=by
  ext p
  by_cases hp:p ∈ xab B
  · have hs:=xni (xbW B M u) ⟨p,hp⟩ i
    rw [hs]
    change i ∈ (xcw M p (u:ZMod p)).val ↔ _
    rw [xix]
    simp [xbj,hp]
  · have hs:p ∉ xeD (xbW B M u) i:=by
      intro h
      exact hp (mem_powerset.mp
        (xct univ (xab B) (xbW B M u)
          ⟨i,mem_univ _⟩).property h)
    simp [hs,xbj,hp]
end JD
end OAI

namespace OAI
namespace JD
open Finset PI Classical
noncomputable def xdD (B:ℕ) [∀ p:xab B,NeZero p.val]
    (t : ∀ p:xab B,ZMod p.val):ℝ:=
  xak (fun (p:xab B) (_:ZMod p.val) => 1/(p.val:ℝ)) t
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xcd (p:ℕ) (x:ZMod (p^2)):ZMod p × ZMod p:=
  ((x.val:ZMod p),(x.val/p:ZMod p))
noncomputable def xdZ (p:ℕ) (x:ZMod p × ZMod p):ZMod (p^2):=
  (x.1.val+p*x.2.val:ℕ)
theorem xhf {p:ℕ} [NeZero p] (x:ZMod p × ZMod p) :
    xcd p (xdZ p x)=x:=by
  have hp:0 < p:=NeZero.pos p
  have hb:x.1.val+p*x.2.val < p^2:=by
    have h1:=x.1.val_lt
    have h2:=x.2.val_lt
    nlinarith
  unfold xcd xdZ
  rw [ZMod.val_natCast_of_lt hb]
  apply Prod.ext
  · simp
  · rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt x.1.val_lt,zero_add]
    exact ZMod.natCast_zmod_val _
theorem xmg {p:ℕ} [NeZero p] (x:ZMod (p^2)) :
    xdZ p (xcd p x)=x:=by
  have hp:0 < p:=NeZero.pos p
  have hq:x.val/p < p:=(Nat.div_lt_iff_lt_mul hp).mpr (by
    simpa only [pow_two] using x.val_lt)
  unfold xdZ xcd
  rw [ZMod.val_natCast,ZMod.val_natCast_of_lt hq,Nat.mod_add_div]
  exact ZMod.natCast_zmod_val _
end JD
end OAI

namespace OAI
namespace JD
theorem xnb {p:ℕ} [NeZero p] (u:ℕ) :
    (xcd p (u:ZMod (p^2))).1=(u:ZMod p):=by
  change (((u:ZMod (p^2)).val:ℕ):ZMod p)=(u:ZMod p)
  rw [ZMod.val_natCast,← ZMod.natCast_mod _ p,← ZMod.natCast_mod u p]
  congr 1
  exact Nat.mod_mod_of_dvd u (dvd_pow_self _ (by omega:2 ≠ 0))
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical
noncomputable def xeg (B u:ℕ) : ∀ p:xab B,ZMod p.val:=
  fun p => (xcd p.val (u:ZMod (p.val^2))).1
noncomputable def xhX (B u:ℕ) : ∀ p:xab B,ZMod p.val:=
  fun p => (xcd p.val (u:ZMod (p.val^2))).2
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
theorem xfI (A:ℕ) :
    ∀ᶠ B:ℕ in atTop,A*xag B≤B^2:=by
  filter_upwards [xcR,eventually_ge_atTop A,
    eventually_ge_atTop 1] with B hT hA hB
  have hBreal:(1:ℝ)≤B:=by exact_mod_cast hB
  have hpow:(B:ℝ)^(8/25:ℝ)≤B:=by
    simpa using Real.rpow_le_rpow_of_exponent_le hBreal (show (8/25:ℝ)≤1 by norm_num)
  have hTB:xag B≤B:=by exact_mod_cast hT.2.2.trans hpow
  calc
    _≤B*B:=Nat.mul_le_mul hA hTB
    _ = _:=by ring
theorem xiB {B M:ℕ} (hB:1 < B) (hM:M≤B^2)
    {C:ℝ} (hC:0≤C) :
    2*(C*(B:ℝ)^10)*(M:ℝ)^2*(∑ p ∈ xab B,1/(p:ℝ)^2) ≤
      2*C/(B:ℝ):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hB1:(1:ℝ)≤B:=by exact_mod_cast (by omega:1≤B)
  have ht:=xfD (xab B)
    (show xac B ≠ 0 from pow_ne_zero _ (by omega)) (by
      intro p hp
      exact_mod_cast (mem_filter.mp hp).2)
  have hpow:(B:ℝ)^15≤(xac B:ℝ):=by
    simp only [xac,Nat.cast_pow]
    exact pow_le_pow_right₀ hB1 (by norm_num:15≤1000)
  have ht':=ht.trans (one_div_le_one_div_of_le (pow_pos hB0 15) hpow)
  have hMreal:(M:ℝ)≤(B:ℝ)^2:=by exact_mod_cast hM
  calc
    _≤2*(C*(B:ℝ)^10)*((B:ℝ)^2)^2*(1/(B:ℝ)^15):=by gcongr
    _ = _:=by field_simp
theorem xiC {B M:ℕ} (hB:1 < B) (hM:M≤B^2)
    (F:(xab B → (univ:Finset (Fin M)).powerset) → ℝ)
    {C:ℝ} (hC:0≤C) (hF : ∀ x,|F x| ≤ C*(B:ℝ)^10) :
    |(∑ n ∈ range (∏ p ∈ xab B,p),F (xeW M (xab B) n))/
        (∏ p ∈ xab B,(p:ℝ)) -
      ∑ x,xdg univ
        (fun p:xab B => fun _:Fin M => 1/(p.val:ℝ)) x*F x| ≤
      2*C/(B:ℝ):=by
  have hP : ∀ p ∈ xab B,p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hlarge : ∀ p ∈ xab B,M < p:=by
    intro p hp
    have hp' : (xac B:ℝ) < p:=(mem_filter.mp hp).2
    have hcut:B^2≤xac B:=by
      change B^2≤B^1000
      exact pow_le_pow_right₀ (Nat.le_of_lt hB) (by decide:2≤1000)
    have hpi:xac B < p:=by exact_mod_cast hp'
    exact (hM.trans hcut).trans_lt hpi
  exact (xiD M (xab B) hP hlarge F
    (by positivity) hF).trans (xiB hB hM hC)
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical
noncomputable def xdw {M:ℕ} (w:ℕ → ℝ) (v:ℕ → ℕ → ℝ)
    (e:xah M):ℝ:=
  w (xaB e)*v (xbs e) (xaB e)*
    v (xbn e) (xaB e)
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xmZ (P:Finset ℕ)
    [∀ p:P,NeZero p.val] :
    (∀ p:P,ZMod (p.val^2)) ≃ ((∀ p:P,ZMod p.val) × (∀ p:P,ZMod p.val)) where
  toFun x:=(fun p => (xcd p.val (x p)).1,fun p => (xcd p.val (x p)).2)
  invFun x:=fun p => xdZ p.val (x.1 p,x.2 p)
  left_inv x:=by funext p; exact xmg (x p)
  right_inv x:=by
    apply Prod.ext <;> funext p
    · exact congrArg Prod.fst (xhf (x.1 p,x.2 p))
    · exact congrArg Prod.snd (xhf (x.1 p,x.2 p))
theorem xns (P:Finset ℕ) [∀ p:P,NeZero p.val]
    (hP : ∀ p ∈ P,p.Prime)
    (F:(∀ p:P,ZMod p.val) → (∀ p:P,ZMod p.val) → ℝ) :
    (∑ n ∈ range (∏ p ∈ P,p^2),
      F (fun p => (xcd p.val (n:ZMod (p.val^2))).1)
        (fun p => (xcd p.val (n:ZMod (p.val^2))).2)) /
      (∏ p ∈ P,(p:ℝ)^2) =
    (∑ r,∑ t,F r t)/(∏ p ∈ P,(p:ℝ)^2):=by
  classical
  have hcop:Pairwise (fun p q:P => (p.val^2).Coprime (q.val^2)):=by
    intro p q hpq
    exact ((Nat.coprime_primes (hP p.val p.property) (hP q.val q.property)).mpr
      (fun h => hpq (Subtype.ext h))).pow _ _
  let G:=fun x : ∀ p:P,ZMod (p.val^2) =>
    F (fun p => (xcd p.val (x p)).1) (fun p => (xcd p.val (x p)).2)
  have h:=xgi (fun p:P => p.val^2) hcop G
  rw [P.prod_coe_sort (fun p:ℕ => p^2)] at h
  have hd:(∏ p:P,((p.val^2:ℕ):ℝ)) = ∏ p ∈ P,(p:ℝ)^2:=by
    simp only [Nat.cast_pow]
    exact prod_coe_sort P (fun p:ℕ => (p:ℝ)^2)
  rw [hd] at h
  have hw (x : ∀ p:P,ZMod (p.val^2)) :
      xak (fun p:P => fun _:ZMod (p.val^2) => 1/((p.val^2:ℕ):ℝ)) x =
        1/(∏ p ∈ P,(p:ℝ)^2):=by
    simp only [xak,prod_div_distrib,prod_const_one,hd]
  simp_rw [hw,one_div_mul_eq_div] at h
  rw [← sum_div] at h
  have hs:(∑ x,G x) = ∑ r,∑ t,F r t:=by
    have he:=(xmZ P).sum_comp (fun x => F x.1 x.2)
    exact he.trans (Fintype.sum_prod_type _)
  exact h.trans (congrArg (fun x => x/(∏ p ∈ P,(p:ℝ)^2)) hs)
end JD
end OAI

namespace OAI
namespace JD
open Finset PI Classical
theorem xqr (p:ℕ) [NeZero p] :
    (∑ _:ZMod p,(1:ℝ)/p)=1:=by
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have hp:(p:ℝ) ≠ 0:=by exact_mod_cast NeZero.ne p
  field_simp
theorem xna (B:ℕ) [∀ p:xab B,NeZero p.val] :
    (∑ r,xdD B r)=1:=
  xfi _ (fun p => xqr p.val)
noncomputable def xec {B M:ℕ}
    (r : ∀ p:xab B,ZMod p.val):xbV B M:=
  fun p => xcw M p.val (r p)
theorem xnI (B M u:ℕ) :
    xec (M:=M) (xeg B u)=xbW B M u:=by
  funext p
  let:NeZero p.val:=⟨(xbX B p.val p.property).ne_zero⟩
  simp only [xec,xeg,xnb,xbW]
theorem xnr (B:ℕ) [∀ p:xab B,NeZero p.val]
    (F:(∀ p:xab B,ZMod p.val) →
      (∀ p:xab B,ZMod p.val) → ℝ) :
    (∑ u ∈ range (∏ p ∈ xab B,p^2),
      F (xeg B u) (xhX B u)) /
        (∏ p ∈ xab B,(p:ℝ)^2) =
      xaa (xdD B)
        (fun r => xaa (xdD B) (F r)):=by
  trans (∑ r,∑ t,F r t)/(∏ p ∈ xab B,(p:ℝ)^2)
  · exact xns (xab B) (xbX B) F
  · have hw (r : ∀ p:xab B,ZMod p.val) :
        xdD B r=1/(∏ p ∈ xab B,(p:ℝ)):=by
      simp only [xdD,xak,prod_div_distrib,prod_const_one]
      rw [(xab B).prod_coe_sort]
    have hsq:(∏ p ∈ xab B,(p:ℝ)^2) =
        (∏ p ∈ xab B,(p:ℝ))^2:=prod_pow _ _ _
    simp only [xaa,hw,hsq]
    simp_rw [mul_sum,one_div_mul_eq_div,div_div]
    rw [sum_div]
    apply sum_congr rfl
    intro r _
    rw [sum_div]
    congr 1
    funext t
    ring
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical PI
noncomputable def xqs (α β:Type*) [Fintype α] :
    (↥(univ:Finset α) → β) ≃ (α → β) where
  toFun f a:=f ⟨a,mem_univ a⟩
  invFun f a:=f a.val
  left_inv f:=by funext a; rfl
  right_inv f:=rfl
noncomputable def xbF (B M:ℕ) :
    xbV B M ≃ (Fin M → (xab B).powerset):=
  (xct (univ:Finset (Fin M)) (xab B)).trans
    (xqs (Fin M) ((xab B).powerset))
theorem xiw {B M:ℕ} (H:xbV B M) (i:Fin M) :
    (xbF B M H i).val=xeD H i:=rfl
theorem xiu {B M:ℕ} (H:xbV B M) :
    xdg univ
      (fun p:xab B => fun _:Fin M => 1/(p.val:ℝ)) H =
    xad (fun _:Fin M => xau B) (xbF B M H):=by
  rw [xnl univ (xab B) (fun p:ℕ => 1/(p:ℝ)) H]
  change (∏ i:(univ:Finset (Fin M)),
    xau B (xbF B M H i.val)) =
      ∏ i:Fin M,xau B (xbF B M H i)
  exact (univ:Finset (Fin M)).prod_coe_sort
    (fun i => xau B (xbF B M H i))
theorem xiv {B M:ℕ}
    (F:(Fin M → (xab B).powerset) → ℝ) :
    (∑ H:xbV B M,xdg univ
      (fun p:xab B => fun _:Fin M => 1/(p.val:ℝ)) H *
        F (xbF B M H)) =
      xaa (xad (fun _:Fin M => xau B)) F:=by
  simp only [xiu]
  exact (xbF B M).sum_comp
    (fun S => xad (fun _:Fin M => xau B) S*F S)
end JD
end OAI

namespace OAI
namespace JD
open Finset PI Classical
noncomputable def xdM (B:ℕ) (f:ℕ → ℝ):ℝ:=
  (∑ u ∈ range (∏ p ∈ xab B,p^2),f u)/
    (∏ p ∈ xab B,(p:ℝ)^2)
end JD
end OAI

namespace OAI
namespace JD
open Finset PI Classical
theorem xnJ {B M:ℕ}
    [∀ p:xab B,NeZero p.val]
    (hsize : ∀ p ∈ xab B,M < p) (F:xbV B M → ℝ) :
    xaa (xdD B) (fun r => F (xec r)) =
      ∑ S:xbV B M,xdy univ
        (fun p:xab B => fun _:Fin M => 1/(p.val:ℝ)) S*F S:=by
  have ht:=xgB
    (fun (p:xab B) (_:ZMod p.val) => 1/(p.val:ℝ))
    (fun p:xab B => xcw M p.val) (fun S => (F S:ℂ))
  simp only [xfO M _ (hsize _ (Subtype.property _))] at ht
  exact_mod_cast ht.symm
theorem xib {B M:ℕ}
    (hsize : ∀ p ∈ xab B,M < p) (F:xbV B M → ℝ) :
    xdM B (fun u => F (xbW B M u)) =
      ∑ S:xbV B M,xdy univ
        (fun p:xab B => fun _:Fin M => 1/(p.val:ℝ)) S*F S:=by
  let : ∀ p:xab B,NeZero p.val:=
    fun p => ⟨(xbX B p.val p.property).ne_zero⟩
  have hh:=xnr B (fun r _ => F (xec r))
  change xdM B (fun u => F (xec (xeg B u))) = _ at hh
  simp only [xnI,xcJ _ (xna B)] at hh
  exact hh.trans (xnJ hsize F)
theorem xia {B M:ℕ}
    (hB:1 < B) (hM:M≤B^2) (hsize : ∀ p ∈ xab B,M < p)
    (F:xbV B M → ℝ) {C:ℝ} (hC:0≤C)
    (hF : ∀ S,|F S| ≤ C*(B:ℝ)^10) :
    |xdM B (fun u => F (xbW B M u))-
      xaa (xad (fun _:Fin M => xau B))
        (fun S => F ((xbF B M).symm S))| ≤ 2*C/(B:ℝ):=by
  have hc:=xiC hB hM F hC hF
  rw [xfP M (xab B) (xbX B) hsize] at hc
  rw [← xib hsize F] at hc
  have ht:=xiv (fun S => F ((xbF B M).symm S))
  simp only [Equiv.symm_apply_apply] at ht
  rwa [ht] at hc
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
theorem xiA {B M p:ℕ} (hB:2≤B) (hM:M≤B^2)
    (hp:p ∈ xab B):M < p ∧ 2*M≤p:=by
  have hcut:xac B < p:=by exact_mod_cast (mem_filter.mp hp).2
  have hpow:2*M≤xac B:=by
    change 2*M≤B^1000
    have hmul:B*B^2=B^3:=by rw [pow_succ]; exact Nat.mul_comm _ _
    have hpower:B^3≤B^1000:=
      pow_le_pow_right₀ (show 1≤B from Nat.le_trans (by decide:1≤2) hB)
        (show (3:ℕ)≤1000 by decide)
    exact (Nat.mul_le_mul_left 2 hM).trans
      ((Nat.mul_le_mul_right (B^2) hB).trans (hmul.le.trans hpower))
  exact ⟨by omega,(hpow.trans hcut.le)⟩
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter PI
open scoped Topology
theorem xlg {Ω:Type*} [Fintype Ω]
    (w f:Ω → ℝ) (hw : ∀ x,0≤w x) :
    |xaa w f| ≤ xaa w (fun x => |f x|):=by
  unfold xaa
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  rw [abs_mul,abs_of_nonneg (hw x)]
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open PI
open scoped Topology
theorem xfU {ι κ:Type*} [Fintype ι] [DecidableEq κ]
    (row col:ι → κ) (v:ι → ℝ) (hv : ∀ e,0≤v e) (i k:κ) :
    0≤xbo row col v i k:=by
  apply sum_nonneg
  intro e _
  apply add_nonneg <;> split_ifs <;> first | exact hv e | exact le_rfl
theorem xeZ {ι κ:Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (row col:ι → κ) (v:ι → ℝ) :
    (∑ i,∑ k,xbo row col v i k)=2*∑ e,v e:=by
  have h:=xjk row col v (fun _ => 1) (fun _ => 1)
  simp only [xaT,mul_one,one_add_one_eq_two] at h
  rw [← sum_mul] at h
  exact h.trans (mul_comm _ _)
theorem xfT {ι κ:Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (row col:ι → κ) (v:ι → ℝ) (hv : ∀ e,0≤v e ∧ v e≤1) :
    (∑ i,∑ k,|xbo row col v i k|)≤2*(Fintype.card ι:ℝ):=by
  simp_rw [abs_of_nonneg (xfU row col v (fun e => (hv e).1) _ _)]
  rw [xeZ]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (sum_le_sum (fun e _ => (hv e).2)).trans_eq (by simp)
theorem xem {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xah M → ℝ)
    (hχ : ∀ e,0 ≤ χ e) (e:xah M) :
    0≤xaD B L τ C S χ e:=by
  exact xdY _ _ (xcY B)
    (fun R => xfb B L τ C S χ hχ e R.val)
theorem xju {L:ℕ} (hL:1≤L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ≤xbm) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (M:ℕ) (S:Fin M → Finset ℕ)
      (χ:xah M → ℝ),(∀ e,0 ≤ χ e ∧ χ e≤1) →
      (∀ e R,xbZ B L τ C S χ e R≤1) ∧
      (∀ e,xaD B L τ C S χ e≤1):=by
  filter_upwards [xjp hL hτ hτsmall,eventually_ge_atTop 1] with B hB hB1
  intro C M S χ hχ
  have hw (e:xah M) (R:Finset ℕ) :
      xbZ B L τ C S χ e R≤1:=
    (hB C M S χ (fun e => (hχ e).2) e R).trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hB1) (by norm_num))
  refine ⟨hw,?_⟩
  intro e
  exact (xbd _ (xcY B)
    (fun R => hw e R.val)).trans_eq (by
      simp only [xaa,mul_one,xgJ])
theorem xfX {L:ℕ} (hL:1≤L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ≤xbm) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ) (S:Fin M → Finset ℕ)
      (χ:xah M → ℝ),(∀ e,0 ≤ χ e ∧ χ e≤1) →
      (∑ i,∑ k,|xay B L T H M τ C S χ i k|) ≤
        2*(M:ℝ)^2*(B:ℝ)^2 ∧
      ∀ R,(∑ i,∑ k,|xlZ B L T H M τ C S χ R i k|) ≤
        2*(M:ℝ)^2*(B:ℝ)^2:=by
  filter_upwards [xis hL hτ hτsmall,
    xju hL hτ hτsmall] with B hcard hweight
  intro C T H M S χ hχ
  have hcount:(Fintype.card (xaV B L T H M τ C S):ℝ)≤(M:ℝ)^2*(B:ℝ)^2:=by
    simpa only [Fintype.card_coe,Nat.cast_mul,Nat.cast_pow] using
      (show ((xaV B L T H M τ C S).card:ℝ)≤(M^2*B^2:ℕ) by
        exact_mod_cast hcard C T H M S)
  have hb:=hweight C M S χ hχ
  constructor
  · exact (xfT
      (fun e:xaV B L T H M τ C S => e.val.1.1)
      (fun e:xaV B L T H M τ C S => e.val.1.2)
      (fun e:xaV B L T H M τ C S => xaD B L τ C S χ e.val)
      (fun e =>
      ⟨xem B L τ C S χ (fun e => (hχ e).1) e.val,hb.2 e.val⟩)).trans
      (by nlinarith only [hcount])
  · intro R
    exact (xfT
      (fun e:xaV B L T H M τ C S => e.val.1.1)
      (fun e:xaV B L T H M τ C S => e.val.1.2)
      (fun e:xaV B L T H M τ C S => xbZ B L τ C S χ e.val (R e).val)
      (fun e =>
      ⟨xfb B L τ C S χ (fun e => (hχ e).1) e.val (R e).val,
        hb.1 e.val (R e).val⟩)).trans (by nlinarith only [hcount])
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
theorem xgP {ι:Type*} [Fintype ι] [DecidableEq ι] (K:ι → ι → ℝ) :
    0≤xav K:=div_nonneg (xml K) (Nat.cast_nonneg _)
theorem xmp {ι:Type*} [Fintype ι] (K L:ι → ι → ℝ) :
    (∑ i,∑ j,|K i j-L i j|)≤(∑ i,∑ j,|K i j|)+(∑ i,∑ j,|L i j|):=by
  simp only [← sum_add_distrib]
  exact sum_le_sum (fun i _ => sum_le_sum (fun j _ => abs_sub (K i j) (L i j)))
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open PI
open scoped Topology
noncomputable def xax (B L:ℕ) (τ C:ℝ):ℝ:=
  xaa (xau B)
    (fun R => xaE B L τ C R.val)
theorem xnC (B L:ℕ) (τ C:ℝ) (S:Finset ℕ) :
    xaE B L τ C S≤xbl B S:=by
  unfold xaE
  split_ifs
  · exact le_rfl
  · unfold xbl
    exact mul_nonneg (Real.rpow_nonneg (by unfold xaq; positivity) _) (by positivity)
theorem xmc (B:ℕ) :
    xaa (xau B) (fun R => xbl B R.val) =
      xaq B^(1/2:ℝ)*xaz (xab B) (1/2):=by
  have he:=xej (xab B)
    (fun p => 1/(p:ℝ)) (fun _ => (1/2:ℝ))
  simp only [prod_const] at he
  have hlocal (p:ℕ):1-1/(p:ℝ)+1/(p:ℝ)*(1/2)=1-(1/2)/(p:ℝ):=by ring
  simp_rw [hlocal] at he
  unfold xaa xau
  change (∑ x:(xab B).powerset,
    (fun R:Finset ℕ => xaf (xab B) (fun p => 1/(p:ℝ)) R *
      xbl B R) x.val) = _
  calc
    _ = ∑ R ∈ (xab B).powerset,
        xaf (xab B) (fun p => 1/(p:ℝ)) R*xbl B R:=
      Finset.sum_coe_sort _ _
    _=xaq B^(1/2:ℝ)*
        ∑ R ∈ (xab B).powerset,
          xaf (xab B) (fun p => 1/(p:ℝ)) R*(1/2:ℝ)^R.card:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro R _
      unfold xbl
      ring
    _ = _:=by rw [he]; rfl
theorem xcB (B L:ℕ) (τ C:ℝ) :
    0≤xax B L τ C:=
  xdY _ _ (xcY B)
    (fun R => xdc B L τ C R.val)
theorem xew (hM:xao) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (L:ℕ) (τ C:ℝ),
      xax B L τ C≤K:=by
  let K:ℝ:=(4:ℝ)^(-(1/2:ℝ))+1
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  have ht:=xeh hM (z:=1/2) (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (Iio_mem_nhds (show (4:ℝ)^(-(1/2:ℝ)) < K by
    dsimp [K]; linarith))] with B hB
  intro L τ C
  calc
    _≤xaa (xau B) (fun R => xbl B R.val):=
      xbd _ (xcY B)
        (fun R => xnC B L τ C R.val)
    _=xaq B^(1/2:ℝ)*xaz (xab B) (1/2):=
      xmc B
    _≤K:=by simpa only [mul_comm] using hB.le
theorem xdS {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xah M → ℝ)
    (e:xah M) :
    xaD B L τ C S χ e =
      (xaA B L τ C (xbn e)*
        xaE B L τ C (S e.1.1 \ e.2.1)*
        (xaA B L τ C (xbs e)*
          xaE B L τ C (S e.1.2 \ e.2.2))*
        xaA B L τ C (xaB e))/(B:ℝ)*χ e*
          xax B L τ C:=by
  unfold xaD xax xaa xbZ
  rw [mul_sum]
  apply sum_congr rfl
  intro R _
  ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
open Classical in
theorem xjv {M:ℕ} (B L T H:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (w:xah M → ℝ) (i k:Fin M) :
    (∑ e ∈ xaV B L T H M τ C S,
      if e.1=(i,k) then w e else 0) =
      ∑ A ∈ xar B L τ C (S i),
        ∑ D ∈ xar B L τ C (S k),
          if xcP B L T H τ C ((i,k),(A,D))
          then w ((i,k),(A,D)) else 0:=by
  rw [← sum_filter]
  let J:=((xar B L τ C (S i)).product
    (xar B L τ C (S k))).filter
      (fun ab => xcP B L T H τ C ((i,k),ab))
  have heq:(∑ e ∈ (xaV B L T H M τ C S).filter (fun e => e.1=(i,k)),w e) =
      ∑ ab ∈ J,w ((i,k),ab):=by
    apply sum_bij (fun e _ => e.2)
    · intro e he
      obtain ⟨he,hpair⟩:=mem_filter.mp he
      obtain ⟨hs,ha⟩:=xez.mp he
      apply mem_filter.mpr
      constructor
      · simp only [Finset.product_eq_sprod,mem_product]
        simpa only [hpair] using hs
      · have heq:e=((i,k),e.2):=Prod.ext hpair rfl
        exact heq ▸ ha
    · intro e he f hf hef
      have hepair:=(mem_filter.mp he).2
      have hfpair:=(mem_filter.mp hf).2
      exact Prod.ext (hepair.trans hfpair.symm) hef
    · intro ab hab
      obtain ⟨hs,ha⟩:=mem_filter.mp hab
      refine ⟨((i,k),ab),?_,rfl⟩
      apply mem_filter.mpr
      refine ⟨xez.mpr ⟨?_,ha⟩,rfl⟩
      simpa only [Finset.product_eq_sprod,mem_product] using hs
    · intro e he
      exact congrArg w (Prod.ext (mem_filter.mp he).2 rfl)
  rw [heq]
  dsimp [J]
  rw [sum_filter,sum_product]
open Classical in
theorem xea {M:ℕ} (B L T H:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xah M → ℝ) (i k:Fin M) (hik:i < k) :
    xay B L T H M τ C S χ i k =
      ∑ A ∈ xar B L τ C (S i),
        ∑ D ∈ xar B L τ C (S k),
          if xcP B L T H τ C ((i,k),(A,D))
          then xaD B L τ C S χ ((i,k),(A,D)) else 0:=by
  classical
  rw [← xjv B L T H τ C S (xaD B L τ C S χ) i k]
  unfold xay xbo
  change (∑ e:xaV B L T H M τ C S,
    (fun e:xah M =>
      (if i=e.1.1 then if k=e.1.2 then xaD B L τ C S χ e else 0 else 0)+
      (if i=e.1.2 then if k=e.1.1 then xaD B L τ C S χ e else 0 else 0)) e.val) = _
  trans ∑ e ∈ xaV B L T H M τ C S,
    ((if i=e.1.1 then if k=e.1.2 then xaD B L τ C S χ e else 0 else 0)+
      (if i=e.1.2 then if k=e.1.1 then xaD B L τ C S χ e else 0 else 0))
  · exact sum_coe_sort (xaV B L T H M τ C S)
      (fun (e:xah M) =>
        (if i=e.1.1 then if k=e.1.2 then xaD B L τ C S χ e else 0 else 0)+
        (if i=e.1.2 then if k=e.1.1 then xaD B L τ C S χ e else 0 else 0))
  · apply sum_congr rfl
    intro e he
    have heord:=(xez.mp he).2.1
    have hback : ¬(i=e.1.2 ∧ k=e.1.1):=by
      rintro ⟨hi,hk⟩
      rw [← hi,← hk] at heord
      exact (not_lt_of_ge hik.le) heord
    have hpair:e.1=(i,k) ↔ i=e.1.1 ∧ k=e.1.2:=by
      simp only [Prod.ext_iff]
      exact and_congr eq_comm eq_comm
    by_cases hi:i=e.1.1 <;> by_cases hk:k=e.1.2 <;>
      by_cases hi' : i=e.1.2 <;> by_cases hk' : k=e.1.1 <;>
      simp_all only [ite_true,ite_false,add_zero,not_true_eq_false,and_self,
        and_false,false_and,not_false_eq_true]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xcM (Z j b:ℕ):Finset ℕ:=
  (xbJ Z).filter (fun p => ¬p ∣ j ∧ ¬p ∣ b)
theorem xgG (κ:ℝ) :
    ∀ᶠ B:ℕ in atTop,∀ Z j b:ℕ,j ≠ 0 → b ≠ 0 →
      (b:ℝ)≤Real.exp (κ*B) → Disjoint b.primeFactors (Nat.primesLE (xac B)) →
      (∏ p ∈ xcM Z j b,(1 - xbp (xac B) p))^2 ≤
        xcf (xac B) Z^2*xae 24 j*Real.exp 1:=by
  classical
  filter_upwards [xmv κ] with B hlarge
  intro Z j b hj hb hbsize hbrough
  let P:=xbJ Z
  let d:=fun p => 1 - xbq (xac B) p
  let f:=fun p => 1 - xbp (xac B) p
  have hP (p:ℕ) (hp:p ∈ P):p.Prime:=(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hd (p:ℕ) (_hp:p ∈ P):0≤d p ∧ d p≤1:=by
    have h:=xbx (xac B) p
    dsimp [d]
    constructor <;> linarith
  have hf (p:ℕ) (hp:p ∈ P):0 < f p ∧ f p≤1:=by
    have h:=xdG (xac B) p (hP p hp)
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (hP p hp).two_le
    have hp0:(0:ℝ) < p:=by linarith
    have hinv:1/(p:ℝ)≤1/2:=one_div_le_one_div_of_le (by norm_num) hp2
    dsimp [f]
    constructor <;> linarith
  have hjfactor:(∏ p ∈ P.filter (fun p => p ∣ j),(f p)⁻¹)^2≤xae 24 j:=
    xkC P hP d hd hj
  let S:=P.filter (fun p => p ∣ b)
  have hS:S ⊆ b.primeFactors:=fun p hp =>
    (hP p (mem_filter.mp hp).1).mem_primeFactors (mem_filter.mp hp).2 hb
  have hcut (p:ℕ) (hp:p ∈ S):xac B≤p:=by
    by_contra h
    have hpP:p ∈ Nat.primesLE (xac B):=
      Nat.mem_primesLE.mpr ⟨Nat.le_of_lt (Nat.lt_of_not_ge h),hP p (mem_filter.mp hp).1⟩
    exact disjoint_left.mp hbrough (hS hp) hpP
  have hinv:=hlarge b S hb hbsize hS hcut
  have hbprod:(∏ p ∈ S,(f p)⁻¹) ≤ ∏ p ∈ S,(1 - 1/(p:ℝ))⁻¹:=by
    apply Finset.prod_le_prod
    · intro p hp
      exact inv_nonneg.mpr (hf p (mem_filter.mp hp).1).1.le
    · intro p hp
      have hp2:(2:ℝ)≤p:=by exact_mod_cast (hP p (mem_filter.mp hp).1).two_le
      have hinvp:1/(p:ℝ)≤1/2:=one_div_le_one_div_of_le (by norm_num) hp2
      apply (inv_le_inv₀ (hf p (mem_filter.mp hp).1).1 (by linarith:0 < 1 - 1/(p:ℝ))).mpr
      have h:=(xdG (xac B) p (hP p (mem_filter.mp hp).1)).2.1
      dsimp [f]
      linarith
  have hbfactor:(∏ p ∈ S,(f p)⁻¹)^2≤Real.exp 1:=
    (pow_le_pow_left₀ (prod_nonneg (fun p hp => inv_nonneg.mpr (hf p (mem_filter.mp hp).1).1.le)) hbprod 2).trans hinv
  have hdelete:=xkB P (fun p => p ∣ j) (fun p => p ∣ b) f hf
  have hpost:(∏ p ∈ P,f p)^2*(∏ p ∈ P.filter (fun p => p ∣ j),(f p)⁻¹)^2 *
      (∏ p ∈ S,(f p)⁻¹)^2 ≤
      xcf (xac B) Z^2*xae 24 j*Real.exp 1:=by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hjfactor (sq_nonneg _)
    · exact hbfactor
    · exact sq_nonneg _
    · exact mul_nonneg (sq_nonneg _) (zero_le_one.trans (xbC (by norm_num) j))
  have hdelete' : (∏ p ∈ xcM Z j b,f p)^2 ≤
      (∏ p ∈ P,f p)^2*(∏ p ∈ P.filter (fun p => p ∣ j),(f p)⁻¹)^2 *
        (∏ p ∈ S,(f p)⁻¹)^2:=by
    convert! hdelete using 1 <;> simp only [xcM,P,S] <;> congr!
  exact hdelete'.trans hpost
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xbu {k p:ℕ}
    (root:Fin k → ZMod p) (θ:Fin k → ℝ) (r:ZMod p):ℝ:=
  ∏ i ∈ univ.filter (fun i => root i=r),θ i
theorem xgC
    (hFord:PI.xaK)
    (hM:PI.xao) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ)
      (root : ∀ p:P,Fin k → ZMod p.val) (θ:P → Fin k → ℝ)
      (a b Z:ℕ),a≤b → 2≤Z →
      (∀ p ∈ P,p.Prime ∧ p≤Z ∧ 2*k≤p) →
      (∀ p i,0 ≤ θ p i ∧ θ p i≤1) →
      (∑ n ∈ Ico a b,∏ p:P,xbu (root p) (θ p) (n:ZMod p.val)) ≤
      C*((b:ℝ) - a) *
        (∏ p:P,(∑ r ∈ range p.val,
          xbu (root p) (θ p) (r:ZMod p.val))/p.val) +
        2*(Z+1:ℝ)*(Z:ℝ)^k:=by
  classical
  obtain ⟨C,hC,hbound⟩:=xnv hFord hM hk
  refine ⟨C,hC,?_⟩
  intro P root θ a b Z hab hZ hP hθ
  let I:Finset (Fin k):=univ
  let Ω:={S:Finset (Fin k) // S ∈ I.powerset}
  let μ (p:P) (S:Ω):=xaf I (fun i => 1 - θ p i) S.val
  let A (p:P) (S:Ω):=S.val.image (root p)
  have hμ (p:P) (S:Ω):0 ≤ μ p S:=
    xcT (mem_powerset.mp S.property) (by
      intro i _
      constructor <;> linarith [(hθ p i).1,(hθ p i).2])
  have hμ1 (p:P) : ∑ S:Ω,μ p S=1:=by
    rw [I.powerset.sum_coe_sort (fun S => xaf I (fun i => 1 - θ p i) S)]
    exact xdv I _
  have hA (p:P) (S:Ω):(A p S).card≤k:=by
    calc
      _≤S.val.card:=card_image_le
      _≤I.card:=card_le_card (mem_powerset.mp S.property)
      _=k:=by simp [I]
  have hpoint (p:P) (n:ℕ) :
      (∑ S:Ω,μ p S*(if (n:ZMod p.val) ∈ A p S then 0 else 1)) =
        xbu (root p) (θ p) (n:ZMod p.val):=by
    change (∑ S:Ω,xaf I (fun i => 1 - θ p i) S.val *
      (if (n:ZMod p.val) ∈ S.val.image (root p) then 0 else 1)) = _
    rw [I.powerset.sum_coe_sort (fun S => xaf I (fun i => 1 - θ p i) S *
      (if (n:ZMod p.val) ∈ S.image (root p) then 0 else 1))]
    exact xfN I (root p) (θ p) n
  have hdensity (p:P) :
      (∑ S:Ω,μ p S*(1 - ((A p S).card:ℝ)/p.val)) =
        (∑ r ∈ range p.val,xbu (root p) (θ p) (r:ZMod p.val))/p.val:=by
    let:NeZero p.val:=⟨(hP p.val p.property).1.ne_zero⟩
    have h:=xip (show 0 < Fintype.card (ZMod p.val) by
      rw [ZMod.card]; exact (hP p.val p.property).1.pos) I (root p) (θ p)
    simp only [ZMod.card] at h
    change (∑ S:Ω,xaf I (fun i => 1 - θ p i) S.val *
      (1 - ((S.val.image (root p)).card:ℝ)/p.val)) = _
    rw [I.powerset.sum_coe_sort (fun S => xaf I (fun i => 1 - θ p i) S *
      (1 - ((S.image (root p)).card:ℝ)/p.val)),h]
    congr 1
    have hp:=xeG (fun r:ZMod p.val =>
      (xbu (root p) (θ p) r:ℂ))
    exact_mod_cast hp
  have h:=hbound P (fun _ => Ω) μ A a b Z hab hZ hP hμ hμ1 hA
  simpa only [hpoint,hdensity] using h
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xhM {p:ℕ} [NeZero p]
    (t:ℝ) (a b:ZMod p) (hab:a ≠ b) :
    (∑ x:ZMod p,xaj t a x*xaj t b x)/p ≤
      (1 - (1 - t)/p)^2:=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  rw [xqa t t a b hab,ZMod.card]
  have heq:(1 - (1 - t)/(p:ℝ))^2 - ((p:ℝ) - 2+t+t)/p =
      ((1 - t)/p)^2:=by field_simp; ring
  nlinarith [sq_nonneg ((1 - t)/(p:ℝ))]
theorem xfG {p:ℕ} [Fact p.Prime] (b j x:ZMod p) (hj:j ≠ 0) :
    b+j*x=0 ↔ x = -b/j:=by
  rw [eq_div_iff hj]
  constructor <;> intro h <;> linear_combination h
open Classical in
theorem xeu {p:ℕ} (a b x:ZMod p) (t:ℝ) :
    xbu ![a,b] (fun _ => t) x=xaj t a x*xaj t b x:=by
  unfold xbu
  rw [prod_filter,Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,xaj]
  apply congrArg₂ (fun u v:ℝ => u*v)
  · exact @ite_cond_congr ℝ (a=x) (x=a) _ (Classical.propDecidable (x=a)) t 1 (propext eq_comm)
  · exact @ite_cond_congr ℝ (b=x) (x=b) _ (Classical.propDecidable (x=b)) t 1 (propext eq_comm)
theorem xqk
    (hFord:PI.xaK)
    (hM:PI.xao) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ) (θ:ℕ → ℝ) (j b u v Z:ℕ),
      u≤v → 2≤Z →
      (∀ p ∈ P,p.Prime ∧ p≤Z ∧ 4≤p ∧ ¬ p ∣ j ∧ ¬ p ∣ b) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p≤1) →
      (∑ n ∈ Ico u v,∏ p ∈ P,
        xaj (θ p) 0 (n:ZMod p) *
          xaj (θ p) 0 ((b:ZMod p)+j*n)) ≤
        C*((v:ℝ) - u)*(∏ p ∈ P,(1 - (1 - θ p)/p))^2 +
          2*(Z+1:ℝ)*(Z:ℝ)^2:=by
  obtain ⟨C,hC,hbound⟩:=xgC hFord hM (by norm_num:0 < (2:ℕ))
  refine ⟨C,hC,?_⟩
  intro P θ j b u v Z huv hZ hP hθ
  classical
  let : ∀ p:P,Fact p.val.Prime:=fun p => ⟨(hP p.val p.property).1⟩
  let root:(p:P) → Fin 2 → ZMod p.val:=fun p => ![0,-(b:ZMod p.val)/(j:ZMod p.val)]
  let t:P → Fin 2 → ℝ:=fun p _ => θ p.val
  have hroot (p:P):(0:ZMod p.val) ≠ -(b:ZMod p.val)/(j:ZMod p.val):=by
    let:Fact p.val.Prime:=⟨(hP p.val p.property).1⟩
    have hb:(b:ZMod p.val) ≠ 0:=by simpa only [ne_eq,ZMod.natCast_eq_zero_iff] using (hP p.val p.property).2.2.2.2
    have hj:(j:ZMod p.val) ≠ 0:=by simpa only [ne_eq,ZMod.natCast_eq_zero_iff] using (hP p.val p.property).2.2.2.1
    exact (div_ne_zero (neg_ne_zero.mpr hb) hj).symm
  have heq (p:P) (x:ZMod p.val):xbu (root p) (t p) x =
      xaj (θ p.val) 0 x*xaj (θ p.val) 0 ((b:ZMod p.val)+j*x):=by
    let:Fact p.val.Prime:=⟨(hP p.val p.property).1⟩
    have hj:(j:ZMod p.val) ≠ 0:=by simpa only [ne_eq,ZMod.natCast_eq_zero_iff] using (hP p.val p.property).2.2.2.1
    change xbu ![0,-(b:ZMod p.val)/(j:ZMod p.val)] (fun _ => θ p.val) x = _
    rw [xeu]
    congr 1
    by_cases hx:x = -(b:ZMod p.val)/(j:ZMod p.val)
    · simp [xaj,xfG _ _ _ hj,hx]
    · simp [xaj,xfG _ _ _ hj,hx]
  have hmean (p:P):(∑ x ∈ range p.val,xbu (root p) (t p) (x:ZMod p.val))/p.val ≤
      (1 - (1 - θ p.val)/p.val)^2:=by
    let:Fact p.val.Prime:=⟨(hP p.val p.property).1⟩
    have h:=xhM (θ p.val) (0:ZMod p.val)
      (-(b:ZMod p.val)/(j:ZMod p.val)) (hroot p)
    rw [xho] at h
    have hpoint (x:ZMod p.val):xbu (root p) (t p) x =
        xaj (θ p.val) 0 x*xaj (θ p.val) (-(b:ZMod p.val)/(j:ZMod p.val)) x:=by
      exact xeu _ _ _ _
    simpa only [hpoint] using h
  have hh:=hbound P root t u v Z huv hZ
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1,(hP p hp).2.2.1⟩)
    (fun p _ => hθ p.val p.property)
  simp_rw [heq] at hh
  have hprod:(∏ p:P,(∑ x ∈ range p.val,xbu (root p) (t p) (x:ZMod p.val))/p.val) ≤
      (∏ p ∈ P,(1 - (1 - θ p)/p))^2:=by
    calc
      _ ≤ ∏ p:P,(1 - (1 - θ p.val)/p.val)^2:=Finset.prod_le_prod
        (fun p _ => div_nonneg (sum_nonneg (fun x _ => by
          rw [heq]
          exact mul_nonneg (xce _ _ (hθ p.val p.property).1)
            (xce _ _ (hθ p.val p.property).1))) (Nat.cast_nonneg _))
        (fun p _ => hmean p)
      _ = _:=by rw [prod_pow,P.prod_coe_sort (fun p:ℕ => (1 - (1 - θ p)/p))]
  have hweight (n:ℕ):(∏ p:P,xaj (θ p.val) 0 (n:ZMod p.val) *
      xaj (θ p.val) 0 ((b:ZMod p.val)+j*n)) =
      ∏ p ∈ P,xaj (θ p) 0 (n:ZMod p)*xaj (θ p) 0 ((b:ZMod p)+j*n):=
    P.prod_coe_sort (fun p:ℕ => xaj (θ p) 0 (n:ZMod p) *
      xaj (θ p) 0 ((b:ZMod p)+j*n))
  simp_rw [hweight] at hh
  simp_rw [heq] at hprod
  refine hh.trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_left hprod (mul_nonneg hC.le (sub_nonneg.mpr (by exact_mod_cast huv)))
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xjU (B Z b j n:ℕ) :
    xal B n*xal B (b+j*n)≤xas B^2 *
      ∏ p ∈ xcM Z j b,xaj (xbq (xac B) p) 0 (n:ZMod p) *
        xaj (xbq (xac B) p) 0 ((b:ZMod p)+j*n):=by
  classical
  let f:=fun p => xaj (xbq (xac B) p) 0 (n:ZMod p) *
    xaj (xbq (xac B) p) 0 ((b:ZMod p)+j*n)
  have hf0 (p:ℕ):0≤f p:=mul_nonneg
    (xce _ _ (xbx (xac B) p).1)
    (xce _ _ (xbx (xac B) p).1)
  have hf1 (p:ℕ):f p≤1:=by
    have h:=mul_le_mul (xeF (0:ZMod p) n (xbx (xac B) p).2)
      (xeF (0:ZMod p) ((b:ZMod p)+j*n) (xbx (xac B) p).2)
      (xce _ _ (xbx (xac B) p).1) zero_le_one
    simpa only [mul_one] using h
  have hprod:(∏ p ∈ xbJ Z,f p) ≤ ∏ p ∈ xcM Z j b,f p:=
    prod_le_prod_of_subset_of_le_one (filter_subset _ _) (fun p _ => hf0 p) (fun p _ _ => hf1 p)
  calc
    _≤(xas B*xcu (xac B) Z n) *
        (xas B*xcu (xac B) Z (b+j*n)):=
      mul_le_mul (xeo B Z n) (xeo B Z (b+j*n))
        (xbc _ _) (mul_nonneg (xcx _) (xeM _ _ _))
    _=xas B^2 * ∏ p ∈ xbJ Z,f p:=by
      simp only [xcu,f,prod_mul_distrib,Nat.cast_add,Nat.cast_mul]
      ring
    _ ≤ _:=mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
theorem xga {δ:ℝ} (hδ:0 < δ) :
    ∀ᶠ B:ℕ in atTop,∀ L:ℝ,Real.exp (δ*B)≤L →
      xas B^2 *
        (2*(xbT (δ/8) B+1:ℝ)*(xbT (δ/8) B:ℝ)^2)≤L:=by
  have hlim:Tendsto (fun B:ℕ => 4*((B:ℝ)^2 /
      Real.exp ((5*δ/8)*B))) atTop (𝓝 0):=by
    have h:=(isLittleO_pow_exp_pos_mul_atTop 2 (by linarith:0 < 5*δ/8)).tendsto_div_nhds_zero
    simpa only [Function.comp_def,mul_zero] using
      (h.comp tendsto_natCast_atTop_atTop).const_mul 4
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    xjO,xfx (by linarith:0 < δ/8)]
    with B hsmall hscale hcut
  intro L hL
  have hF:1≤Real.exp ((δ/8)*B):=by
    have hZ1:(1:ℝ)≤xbT (δ/8) B:=by exact_mod_cast (show 1≤xbT (δ/8) B by omega)
    exact hZ1.trans hcut.2.2.2
  have hZ0:(0:ℝ)≤xbT (δ/8) B:=Nat.cast_nonneg _
  have hZF:(xbT (δ/8) B:ℝ)+1≤2*Real.exp ((δ/8)*B):=by linarith [hcut.2.2.2]
  have heq:Real.exp ((δ/8)*B)^3*Real.exp ((5*δ/8)*B)=Real.exp (δ*B):=by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    ring
  calc
    _≤(B:ℝ)^2*(2*(2*Real.exp ((δ/8)*B))*Real.exp ((δ/8)*B)^2):=by
      apply mul_le_mul (pow_le_pow_left₀ (xcx B) hscale 2)
      · gcongr
        exact hcut.2.2.2
      · positivity
      · positivity
    _=(4*((B:ℝ)^2/Real.exp ((5*δ/8)*B)))*Real.exp (δ*B):=by
      rw [← heq]
      field_simp
      ring
    _≤1*Real.exp (δ*B):=mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
    _≤L:=by simpa only [one_mul] using hL
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xjW
    (hFord:PI.xaK)
    (hM:PI.xao)
    {δ:ℝ} (hδ:0 < δ) (κ:ℝ) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,∀ j b u v:ℕ,
      j ≠ 0 → b ≠ 0 → (b:ℝ)≤Real.exp (κ*B) →
      Disjoint b.primeFactors (Nat.primesLE (xac B)) →
      u≤v → Real.exp (δ*B)≤(v:ℝ) - u →
      (∑ n ∈ Ico u v,xal B n*xal B (b+j*n)) ≤
        C*((v:ℝ) - u)*xae 24 j:=by
  classical
  obtain ⟨C,hC,hsieve⟩:=xqk hFord hM
  obtain ⟨M,hM0,hnorm⟩:=xgb hM
    (by linarith:0 < (δ/8)/2)
  refine ⟨C*M^2*Real.exp 1+1,by positivity,?_⟩
  filter_upwards [xfx (by linarith:0 < δ/8),
    xgG κ,xga hδ,
    eventually_gt_atTop 1] with B hcut hgood herror hB
  intro j b u v hj hb hbsize hbrough huv hL
  let Z:=xbT (δ/8) B
  let P:=xcM Z j b
  let θ:=xbq (xac B)
  have hP (p:ℕ) (hp:p ∈ P) :
      p.Prime ∧ p≤Z ∧ 4≤p ∧ ¬p ∣ j ∧ ¬p ∣ b:=by
    obtain ⟨hpS,hpj,hpb⟩:=mem_filter.mp hp
    obtain ⟨hpZ,hp6⟩:=mem_filter.mp hpS
    obtain ⟨hpZ,hpp⟩:=Nat.mem_primesLE.mp hpZ
    exact ⟨hpp,hpZ,by omega,hpj,hpb⟩
  have hs:=hsieve P θ j b u v Z huv hcut.1 hP (fun p _ => xbx _ p)
  have hg:=hgood Z j b hj hb hbsize hbrough
  have hn:=hnorm B Z hB hcut.2.1 hcut.2.2.1
  have hL0:0≤(v:ℝ) - u:=sub_nonneg.mpr (by exact_mod_cast huv)
  have hS0:0≤xae 24 j:=zero_le_one.trans (xbC (by norm_num) j)
  have hscaled:xas B^2*(∏ p ∈ P,(1 - (1 - θ p)/p))^2 ≤
      M^2*xae 24 j*Real.exp 1:=by
    calc
      _≤xas B^2 *
          (xcf (xac B) Z^2*xae 24 j*Real.exp 1):=
        mul_le_mul_of_nonneg_left hg (sq_nonneg _)
      _=(xas B*xcf (xac B) Z)^2 *
          xae 24 j*Real.exp 1:=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (xcx B) (xfu _ _)) hn 2) hS0)
        (Real.exp_pos _).le
  have herr:=herror ((v:ℝ) - u) hL
  calc
    _ ≤ ∑ n ∈ Ico u v,xas B^2 *
        ∏ p ∈ P,xaj (θ p) 0 (n:ZMod p) *
          xaj (θ p) 0 ((b:ZMod p)+j*n):=
      sum_le_sum (fun n _ => xjU B Z b j n)
    _=xas B^2*(∑ n ∈ Ico u v,
        ∏ p ∈ P,xaj (θ p) 0 (n:ZMod p) *
          xaj (θ p) 0 ((b:ZMod p)+j*n)):=by rw [mul_sum]
    _≤xas B^2 *
        (C*((v:ℝ) - u)*(∏ p ∈ P,(1 - (1 - θ p)/p))^2 +
          2*(Z+1:ℝ)*(Z:ℝ)^2):=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _≤C*((v:ℝ) - u)*(M^2*xae 24 j*Real.exp 1)+((v:ℝ) - u):=by
      rw [mul_add]
      apply add_le_add (b:=C*((v:ℝ) - u)*(M^2*xae 24 j*Real.exp 1)) ?_ herr
      calc
        _=C*((v:ℝ) - u)*(xas B^2*(∏ p ∈ P,(1 - (1 - θ p)/p))^2):=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_left hscaled (mul_nonneg hC.le hL0)
    _≤C*((v:ℝ) - u)*(M^2*xae 24 j*Real.exp 1) +
        ((v:ℝ) - u)*xae 24 j:=
      add_le_add le_rfl (le_mul_of_one_le_right hL0 (xbC (by norm_num) j))
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
theorem xqj
    (hFord:PI.xaK)
    (hM:PI.xao) {δ:ℝ} (hδ:0 < δ) (κ:ℝ) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T q j b:ℕ,
      0 < T → Real.exp (δ*B)≤(q:ℝ) → T*q≤b → j ≠ 0 →
      (b:ℝ)≤Real.exp (κ*B) →
      Disjoint b.primeFactors (Nat.primesLE (xac B)) →
      (∑ c ∈ Ico q (4*q),
        (xal B c*xal B (b+j*c))/(b+j*c:ℕ)) ≤
          K/(T:ℝ)*xae 24 j:=by
  obtain ⟨K,hK,hbound⟩:=xjW hFord hM hδ κ
  refine ⟨3*K,by positivity,?_⟩
  filter_upwards [hbound] with B hB
  intro T q j b hT hq hTb hj hbsize hbrough
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hqr:(0:ℝ) < q:=lt_of_lt_of_le (Real.exp_pos _) hq
  have hq0:0 < q:=by exact_mod_cast hqr
  have hb:b ≠ 0:=Nat.ne_of_gt (lt_of_lt_of_le (Nat.mul_pos hT hq0) hTb)
  have hlen:Real.exp (δ*B)≤(4*q:ℕ)-(q:ℝ):=by
    push_cast
    linarith
  have hsum:=hB j b q (4*q) hj hb hbsize hbrough (by omega) hlen
  have hden0:(0:ℝ) < (T:ℝ)*q:=mul_pos hTr hqr
  calc
    _≤(∑ c ∈ Ico q (4*q),xal B c*xal B (b+j*c))/((T:ℝ)*q):=by
      rw [sum_div]
      apply sum_le_sum
      intro c _
      have hden:(T:ℝ)*q≤(b+j*c:ℕ):=by
        exact_mod_cast hTb.trans (Nat.le_add_right b (j*c))
      exact div_le_div_of_nonneg_left
        (mul_nonneg (xbc _ _) (xbc _ _)) hden0 hden
    _≤(K*((4*q:ℕ)-(q:ℝ))*xae 24 j)/((T:ℝ)*q):=
      div_le_div_of_nonneg_right hsum hden0.le
    _ = _:=by
      push_cast
      field_simp
      ring
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
open Classical in
noncomputable def xdX (B b j q:ℕ):ℝ:=
  ∑ c ∈ Ico q (4*q),if (b+j*c:ℕ)≤Real.exp ((16/5:ℝ)*B) then
    xcs (xab B) (1/2) (b+j*c)*xal B c else 0
theorem xkG
    (hFord:PI.xaK)
    (hM:PI.xao) {δ:ℝ} (hδ:0 < δ) (κ:ℝ) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T q j b:ℕ,
      0 < T → Real.exp (δ*B)≤(q:ℝ) → T*q≤b → j ≠ 0 →
      (b:ℝ)≤Real.exp (κ*B) →
      Disjoint b.primeFactors (Nat.primesLE (xac B)) →
      xdX B b j q≤K/((B:ℝ)*T)*xae 24 j:=by
  obtain ⟨K,hK,harmonic⟩:=xqj hFord hM hδ κ
  obtain ⟨D,hD,hdom⟩:=xhi hM
  refine ⟨D*K,by positivity,?_⟩
  filter_upwards [harmonic,hdom,eventually_gt_atTop 0] with B hB hmass hB0
  intro T q j b hT hq hTb hj hbsize hbrough
  have hBr:(0:ℝ) < B:=by exact_mod_cast hB0
  have hqr:(0:ℝ) < q:=lt_of_lt_of_le (Real.exp_pos _) hq
  have hq0:0 < q:=by exact_mod_cast hqr
  have hb:0 < b:=lt_of_lt_of_le (Nat.mul_pos hT hq0) hTb
  have hs:=hB T q j b hT hq hTb hj hbsize hbrough
  have hpoint (c:ℕ):(if (b+j*c:ℕ)≤Real.exp ((16/5:ℝ)*B) then
      xcs (xab B) (1/2) (b+j*c)*xal B c else 0) ≤
      D/(B:ℝ)*(xal B c*xal B (b+j*c)/(b+j*c:ℕ)):=by
    split_ifs with ha
    · have hh:=mul_le_mul_of_nonneg_right (hmass (b+j*c)
        (lt_of_lt_of_le hb (Nat.le_add_right _ _)) ha) (xbc B c)
      exact hh.trans_eq (by ring)
    · exact mul_nonneg (div_nonneg hD.le hBr.le)
        (div_nonneg (mul_nonneg (xbc B c) (xbc B (b+j*c)))
          (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ c ∈ Ico q (4*q),D/(B:ℝ)*
        (xal B c*xal B (b+j*c)/(b+j*c:ℕ)):=
      sum_le_sum (fun c _ => hpoint c)
    _=D/(B:ℝ)*(∑ c ∈ Ico q (4*q),
        xal B c*xal B (b+j*c)/(b+j*c:ℕ)):=(mul_sum _ _ _).symm
    _≤D/(B:ℝ)*(K/(T:ℝ)*xae 24 j):=
      mul_le_mul_of_nonneg_left hs (div_nonneg hD.le hBr.le)
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
open Classical in
theorem xkO {B L:ℕ} {τ C:ℝ} (hB:1 < B)
    (S:Finset ℕ) (hS:S ⊆ xab B) (F:Finset ℕ → ℝ)
    (hF : ∀ A ⊆ xab B,0≤F A) :
    (∑ A ∈ xar B L τ C S,
      xaA B L τ C (∏ p ∈ A,p)*
        xaE B L τ C (S \ A)*F A) ≤
      (B:ℝ)*∑ A ∈ (xab B).powerset,xbN S A*F A:=by
  have hsub:xar B L τ C S ⊆ (xab B).powerset:=by
    intro A hA
    exact mem_powerset.mpr ((xdC.mp hA).1.trans hS)
  calc
    _=(B:ℝ)*∑ A ∈ xar B L τ C S,xbN S A*F A:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro A hA
      obtain ⟨hAS,hreg,hrem⟩:=xdC.mp hA
      rw [xhq hB hS hAS]
      simp only [hreg,hrem,and_self,ite_true,mul_one,mul_assoc]
    _ ≤ _:=by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg B)
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro A hA _
      apply mul_nonneg _ (hF A (mem_powerset.mp hA))
      unfold xbN
      split_ifs <;> positivity
open Classical in
theorem xgK {B L:ℕ} {τ C:ℝ} (hB:1 < B)
    (F:Finset ℕ → ℝ) (hF : ∀ A ⊆ xab B,0≤F A) :
    (∑ S ∈ (xab B).powerset,
      xaf (xab B) (fun p => 1/(p:ℝ)) S*
      ∑ A ∈ xar B L τ C S,
        xaA B L τ C (∏ p ∈ A,p)*
          xaE B L τ C (S \ A)*F A) ≤
      (B:ℝ)*∑ A ∈ (xab B).powerset,
        xaf (xab B) (fun p => (1/2:ℝ)/p) A*F A:=by
  have hprob (p:ℕ) (hp:p ∈ xab B) :
      0≤1/(p:ℝ) ∧ 1/(p:ℝ)≤1:=by
    have h1:(1:ℝ)≤p:=by exact_mod_cast (xbX B p hp).one_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr h1⟩
  calc
    _ ≤ ∑ S ∈ (xab B).powerset,
        xaf (xab B) (fun p => 1/(p:ℝ)) S*
        ((B:ℝ)*∑ A ∈ (xab B).powerset,xbN S A*F A):=by
      apply sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_left
        (xkO hB S (mem_powerset.mp hS) F hF)
        (xcT (mem_powerset.mp hS) hprob)
    _=(B:ℝ)*∑ S ∈ (xab B).powerset,
        xaf (xab B) (fun p => 1/(p:ℝ)) S*
        ∑ A ∈ (xab B).powerset,xbN S A*F A:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro S _
      ring
    _ = _:=by
      rw [xpU]
      have hq:(fun p:ℕ => (1/(p:ℝ))/2)=(fun p:ℕ => (1/2:ℝ)/p):=by
        funext p
        ring
      rw [hq]
end JD
end OAI

namespace OAI
namespace JD
open Finset
open Classical in
noncomputable def xdj (B b j q a:ℕ):ℝ:=
  ∑ c ∈ Ico q (4*q),if a=b+j*c ∧ (a:ℝ)≤Real.exp ((16/5:ℝ)*B)
    then xal B c else 0
theorem xgl (B b j q a:ℕ) :
    0≤xdj B b j q a:=by
  apply sum_nonneg
  intro c _
  split_ifs
  · exact xbc B c
  · rfl
theorem xkH {B b j q a c:ℕ}
    (hc:c ∈ Ico q (4*q)) (ha:a=b+j*c)
    (hsize:(a:ℝ)≤Real.exp ((16/5:ℝ)*B)) :
    xal B c≤xdj B b j q a:=by
  classical
  calc
    _=(if a=b+j*c ∧ (a:ℝ)≤Real.exp ((16/5:ℝ)*B)
        then xal B c else 0):=by rw [if_pos ⟨ha,hsize⟩]
    _ ≤ _:=single_le_sum (f:=fun d => if a=b+j*d ∧ (a:ℝ)≤Real.exp ((16/5:ℝ)*B) then xal B d else 0) (fun d _ => by split_ifs; exact xbc B d; rfl) hc
theorem xkI (B b j q:ℕ) :
    (∑ A ∈ (xab B).powerset,
      xaf (xab B) (fun p => (1/2:ℝ)/p) A*
        xdj B b j q (∏ p ∈ A,p)) =
      xdX B b j q:=by
  classical
  unfold xdj xdX
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  by_cases hs:(b+j*c:ℕ)≤Real.exp ((16/5:ℝ)*B)
  · simp only [hs,ite_true]
    unfold xcs
    rw [sum_mul]
    apply sum_congr rfl
    intro A _
    by_cases ha:(∏ p ∈ A,p)=b+j*c
    · rw [ha]
      simp only [eq_self,true_and,hs,ite_true]
    · simp only [ha,false_and,ite_false,mul_zero,zero_mul]
  · rw [if_neg hs]
    apply sum_eq_zero
    intro A _
    by_cases ha:(∏ p ∈ A,p)=b+j*c
    · rw [ha]
      simp only [eq_self,true_and,hs,ite_false,mul_zero]
    · simp only [ha,false_and,ite_false,mul_zero]
theorem xma {B L:ℕ} {τ C:ℝ}
    (hB:1 < B) (b j q:ℕ) :
    (∑ S ∈ (xab B).powerset,
      xaf (xab B) (fun p => 1/(p:ℝ)) S*
      ∑ A ∈ xar B L τ C S,
        xaA B L τ C (∏ p ∈ A,p)*
          xaE B L τ C (S \ A)*
            xdj B b j q (∏ p ∈ A,p)) ≤
      (B:ℝ)*xdX B b j q:=by
  simpa only [xkI] using
    xgK (L:=L) (τ:=τ) (C:=C) hB
      (fun A => xdj B b j q (∏ p ∈ A,p))
      (fun A _ => xgl B b j q _)
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xbS (T b:ℕ):ℕ:=⌈(b:ℝ)/(2*T)⌉₊
def xcQ (B T b:ℕ):Prop:=
  ∃ c:ℕ,0 < c ∧ (B:ℝ)≤Real.log c ∧ Real.log c≤2*B ∧
    T*c≤b ∧ b≤2*T*c
theorem xer {B T b c:ℕ} (hB:2≤B) (hT:0 < T)
    (hc:0 < c) (hlog:(B:ℝ)≤Real.log c)
    (hlo:T*c≤b) (hhi:b≤2*T*c) :
    Real.exp ((1/2:ℝ)*B)≤(xbS T b:ℝ) ∧
      c ∈ Ico (xbS T b) (4*xbS T b) ∧
      T*xbS T b≤b:=by
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hcr:(0:ℝ) < c:=by exact_mod_cast hc
  have hlo' : (T:ℝ)*c≤b:=by exact_mod_cast hlo
  have hhi' : (b:ℝ)≤2*T*c:=by exact_mod_cast hhi
  have hqc:xbS T b≤c:=by
    apply Nat.ceil_le.mpr
    exact (div_le_iff₀ (by positivity:(0:ℝ) < 2*T)).mpr (by nlinarith)
  have hbq:(b:ℝ)≤(xbS T b:ℝ)*(2*T):=by
    exact (div_le_iff₀ (by positivity:(0:ℝ) < 2*T)).mp (Nat.le_ceil _)
  have hcq:(c:ℝ)≤2*(xbS T b:ℝ):=by nlinarith
  have hq0:(0:ℝ) < xbS T b:=by nlinarith
  have hclt:c < 4*xbS T b:=by exact_mod_cast (by nlinarith:(c:ℝ) < 4*(xbS T b:ℝ))
  have hexp:Real.exp (B:ℝ)≤c:=(Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hcr)
  have hB' : (2:ℝ)≤B:=by exact_mod_cast hB
  have he2:(2:ℝ)≤Real.exp ((1/2:ℝ)*B):=by
    have hh:=Real.add_one_le_exp ((1/2:ℝ)*B)
    linarith
  have he:Real.exp (B:ℝ)=Real.exp ((1/2:ℝ)*B)^2:=by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  refine ⟨?_,mem_Ico.mpr ⟨hqc,hclt⟩,(Nat.mul_le_mul_left T hqc).trans hlo⟩
  rw [he] at hexp
  nlinarith
theorem xeq {B T b:ℕ} (hB:10≤B)
    (hT:(T:ℝ)≤Real.exp ((1/10:ℝ)*B))
    (hw:xcQ B T b) :
    (b:ℝ)≤Real.exp ((16/5:ℝ)*B):=by
  obtain ⟨c,hc,_,hcsize,_,hbc⟩:=hw
  have hcr:(0:ℝ) < c:=by exact_mod_cast hc
  have hce:(c:ℝ)≤Real.exp (2*B):=by
    rw [← Real.exp_log hcr]
    exact Real.exp_le_exp.mpr hcsize
  have hB' : (10:ℝ)≤B:=by exact_mod_cast hB
  have he2:(2:ℝ)≤Real.exp ((1/10:ℝ)*B):=by
    have hh:=Real.add_one_le_exp ((1/10:ℝ)*B)
    linarith
  calc
    (b:ℝ)≤2*(T:ℝ)*c:=by exact_mod_cast hbc
    _≤Real.exp ((1/10:ℝ)*B)*Real.exp ((1/10:ℝ)*B)*Real.exp (2*B):=by
      exact mul_le_mul (mul_le_mul he2 hT (Nat.cast_nonneg T) (Real.exp_pos _).le)
        hce (Nat.cast_nonneg c) (by positivity)
    _=Real.exp ((11/5:ℝ)*B):=by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    _ ≤ _:=Real.exp_le_exp.mpr (by nlinarith [show (0:ℝ)≤B from Nat.cast_nonneg B])
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
open Classical in
noncomputable def xcn (B T b j a:ℕ):ℝ:=
  if xcQ B T b then
    xdj B b j (xbS T b) a else 0
theorem xqe (B T b j a:ℕ) :
    0≤xcn B T b j a:=by
  unfold xcn
  split_ifs
  · exact xgl _ _ _ _ _
  · rfl
theorem xqc {B T b j a c:ℕ}
    (hB:10≤B) (hT:0 < T) (hTs:(T:ℝ)≤Real.exp ((1/10:ℝ)*B))
    (hc:0 < c) (hlog:(B:ℝ)≤Real.log c) (hlog' : Real.log c≤2*B)
    (hlo:T*c≤b) (hhi:b≤2*T*c) (ha:a=b+j*c)
    (hasize:a≤2*T*c) :
    xal B c≤xcn B T b j a:=by
  have hw:xcQ B T b:=⟨c,hc,hlog,hlog',hlo,hhi⟩
  have hwa:xcQ B T a:=
    ⟨c,hc,hlog,hlog',by omega,hasize⟩
  rw [xcn,if_pos hw]
  exact xkH (xer (by omega) hT hc hlog hlo hhi).2.1
    ha (xeq hB hTs hwa)
theorem xqd
    (hFord:PI.xaK)
    (hM:PI.xao) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (L T b j:ℕ) (τ C:ℝ),
      0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) → j ≠ 0 →
      Disjoint b.primeFactors (Nat.primesLE (xac B)) →
      (∑ S ∈ (xab B).powerset,
        xaf (xab B) (fun p => 1/(p:ℝ)) S*
        ∑ A ∈ xar B L τ C S,
          xaA B L τ C (∏ p ∈ A,p)*
            xaE B L τ C (S \ A)*
              xcn B T b j (∏ p ∈ A,p)) ≤
        K/(T:ℝ)*xae 24 j:=by
  classical
  obtain ⟨K,hK,hbound⟩:=xkG hFord hM
    (show (0:ℝ) < 1/2 by norm_num) (16/5)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 10] with B hmass hB
  intro L T b j τ C hT hTs hj hbrough
  by_cases hw:xcQ B T b
  · have hwcopy:=hw
    obtain ⟨c,hc,hlog,_,hlo,hhi⟩:=hwcopy
    have hscale:=xer (by omega) hT hc hlog hlo hhi
    have hbsize:=xeq hB hTs hw
    simp only [xcn,hw,ite_true]
    calc
      _≤(B:ℝ)*xdX B b j (xbS T b):=
        xma (by omega) b j _
      _≤(B:ℝ)*(K/((B:ℝ)*T)*xae 24 j):=
        mul_le_mul_of_nonneg_left
          (hmass T _ j b hT hscale.1 hscale.2.2 hj hbsize hbrough) (Nat.cast_nonneg B)
      _ = _:=by
        have hBr:(B:ℝ) ≠ 0:=by exact_mod_cast (show B ≠ 0 by omega)
        field_simp
  · simp only [xcn,hw,ite_false,mul_zero,sum_const_zero]
    exact mul_nonneg (div_nonneg hK.le (Nat.cast_nonneg T))
      ((xbC (by norm_num) j).trans' zero_le_one)
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
noncomputable def xaJ (B L:ℕ) (τ C:ℝ) (S A:Finset ℕ):ℝ:=
  xaA B L τ C (∏ p ∈ A,p)*xaE B L τ C (S \ A)
theorem xcz (B L:ℕ) (τ C:ℝ) (S A:Finset ℕ) :
    0≤xaJ B L τ C S A:=
  mul_nonneg (xdb _ _ _ _ _) (xdc _ _ _ _ _)
theorem xgm {B L:ℕ} {τ C:ℝ} (hB:1 < B)
    {S:Finset ℕ} (hS:S ⊆ xab B) :
    (∑ A ∈ xar B L τ C S,xaJ B L τ C S A)≤B:=by
  classical
  have he (A:Finset ℕ) (hA:A ∈ xar B L τ C S) :
      xaJ B L τ C S A=(B:ℝ)*(1/2:ℝ)^S.card:=by
    obtain ⟨hAS,hr,hrem⟩:=xdC.mp hA
    unfold xaJ
    rw [xhq hB hS hAS]
    simp only [hr,hrem,and_self,ite_true,mul_one,xbN,hAS]
  have hcard:((xar B L τ C S).card:ℝ)≤(2:ℝ)^S.card:=by
    exact_mod_cast (show (xar B L τ C S).card≤2^S.card from by
      simpa only [card_powerset] using
        card_le_card (show xar B L τ C S ⊆ S.powerset from filter_subset _ _))
  have hp:(2:ℝ)^S.card*(1/2:ℝ)^S.card=1:=by rw [← mul_pow]; norm_num
  calc
    _=((xar B L τ C S).card:ℝ)*((B:ℝ)*(1/2:ℝ)^S.card):=by
      rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
    _≤(2:ℝ)^S.card*((B:ℝ)*(1/2:ℝ)^S.card):=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _:=by nlinarith [hp]
noncomputable def xcX (B L T j:ℕ) (τ C:ℝ) (S R:Finset ℕ):ℝ:=
  xax B L τ C/(B:ℝ)*
    ∑ A ∈ xar B L τ C S,xaJ B L τ C S A*
      ∑ D ∈ xar B L τ C R,xaJ B L τ C R D*
        xcn B T (∏ p ∈ A,p) j (∏ p ∈ D,p)
theorem xkJ
    (hFord:PI.xaK)
    (hM:PI.xao) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (L T j:ℕ) (τ C:ℝ),
      0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) → j ≠ 0 →
      ∀ S ⊆ xab B,
      xaa (xau B)
        (fun R => xcX B L T j τ C S R.val) ≤
          K/(T:ℝ)*xae 24 j:=by
  classical
  obtain ⟨D,hD,hsecond⟩:=xqd hFord hM
  obtain ⟨K,hK,hroot⟩:=xew hM
  refine ⟨K*D,by positivity,?_⟩
  filter_upwards [hsecond,hroot,eventually_gt_atTop 1] with B hsecond hroot hB
  intro L T j τ C hT hTs hj S hS
  have hm:=xcB B L τ C
  have hBpos:(0:ℝ) < B:=by exact_mod_cast (show 0 < B by omega)
  have hD0:0≤D/(T:ℝ)*xae 24 j:=
    mul_nonneg (div_nonneg hD.le (Nat.cast_nonneg T))
      (zero_le_one.trans (xbC (by norm_num) j))
  have hfixed (A:Finset ℕ) (hA:A ∈ xar B L τ C S) :
      (∑ R ∈ (xab B).powerset,
        xaf (xab B) (fun p => 1/(p:ℝ)) R*
        ∑ E ∈ xar B L τ C R,xaJ B L τ C R E*
          xcn B T (∏ p ∈ A,p) j (∏ p ∈ E,p)) ≤
      D/(T:ℝ)*xae 24 j:=by
    have hAsub:=(xdC.mp hA).1.trans hS
    have hr:Disjoint (∏ p ∈ A,p).primeFactors (Nat.primesLE (xac B)):=by
      rw [Nat.primeFactors_prod (fun p hp => xbX B p (hAsub hp))]
      exact xeU hAsub
    exact hsecond L T _ j τ C hT hTs hj hr
  have he:xaa (xau B)
      (fun R => xcX B L T j τ C S R.val) =
      xax B L τ C/(B:ℝ)*
      ∑ A ∈ xar B L τ C S,xaJ B L τ C S A*
        ∑ R ∈ (xab B).powerset,
          xaf (xab B) (fun p => 1/(p:ℝ)) R*
          ∑ E ∈ xar B L τ C R,xaJ B L τ C R E*
            xcn B T (∏ p ∈ A,p) j (∏ p ∈ E,p):=by
    unfold xaa xau
    change (∑ R:(xab B).powerset,
      (fun R:Finset ℕ => xaf (xab B) (fun p => 1/(p:ℝ)) R*
        xcX B L T j τ C S R) R.val) = _
    calc
      _ = ∑ R ∈ (xab B).powerset,
          xaf (xab B) (fun p => 1/(p:ℝ)) R*
            xcX B L T j τ C S R:=sum_coe_sort _ _
      _ = _:=by
        unfold xcX
        simp_rw [mul_left_comm (xaf _ _ _) (xax _ _ _ _/(B:ℝ)),← mul_sum]
        congr 1
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro A _
        apply sum_congr rfl
        intro R _
        apply sum_congr rfl
        intro E _
        ring
  rw [he]
  calc
    _≤xax B L τ C/(B:ℝ)*
        ∑ A ∈ xar B L τ C S,xaJ B L τ C S A*
          (D/(T:ℝ)*xae 24 j):=by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hm hBpos.le)
      exact sum_le_sum (fun A hA => mul_le_mul_of_nonneg_left (hfixed A hA)
        (xcz _ _ _ _ _ _))
    _=xax B L τ C/(B:ℝ)*
        ((∑ A ∈ xar B L τ C S,xaJ B L τ C S A)*
          (D/(T:ℝ)*xae 24 j)):=by rw [sum_mul]
    _≤xax B L τ C/(B:ℝ)*
        ((B:ℝ)*(D/(T:ℝ)*xae 24 j)):=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (xgm hB hS) hD0) (div_nonneg hm hBpos.le)
    _=xax B L τ C*(D/(T:ℝ)*xae 24 j):=by field_simp
    _≤K*(D/(T:ℝ)*xae 24 j):=mul_le_mul_of_nonneg_right (hroot L τ C) hD0
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xjn {M B L T H:ℕ} {τ C:ℝ}
    (S:Fin M → Finset ℕ) (χ:xah M → ℝ)
    (hB:10≤B) (hT:0 < T) (hTs:(T:ℝ)≤Real.exp ((1/10:ℝ)*B))
    {e:xah M} (he:xcP B L T H τ C e)
    (hχ:χ e≤1) :
    xaD B L τ C S χ e ≤
      xax B L τ C/(B:ℝ)*
        (xaJ B L τ C (S e.1.1) e.2.1*
          (xaJ B L τ C (S e.1.2) e.2.2*
            xcn B T (xbn e) (xcU e) (xbs e))):=by
  obtain ⟨_,_,_,hc,hrel,_,_,_,_,_,hclo,hchi,hblo,hbhi,_,hahi⟩:=he
  have ht:=(xhp B L τ C (xaB e)).trans
    (xqc hB hT hTs hc hclo hchi hblo hbhi hrel hahi)
  let d:=xax B L τ C/(B:ℝ)*
    (xaJ B L τ C (S e.1.1) e.2.1*
      xaJ B L τ C (S e.1.2) e.2.2)
  have hd:0≤d:=mul_nonneg
    (div_nonneg (xcB _ _ _ _) (Nat.cast_nonneg B))
    (mul_nonneg (xcz _ _ _ _ _ _) (xcz _ _ _ _ _ _))
  have hreg:=xdb B L τ C (xaB e)
  calc
    _=(d*xaA B L τ C (xaB e))*χ e:=by
      rw [xdS]
      dsimp [d,xaJ,xbn,xbs]
      ring
    _≤d*xaA B L τ C (xaB e):=
      mul_le_of_le_one_right (mul_nonneg hd hreg) hχ
    _≤d*xcn B T (xbn e) (xcU e) (xbs e):=
      mul_le_mul_of_nonneg_left ht hd
    _ = _:=by dsimp [d]; ring
theorem xmz {M B L T H:ℕ} {τ C:ℝ}
    (S:Fin M → Finset ℕ) (χ:xah M → ℝ)
    (hB:10≤B) (hT:0 < T) (hTs:(T:ℝ)≤Real.exp ((1/10:ℝ)*B))
    (hχ : ∀ e,χ e≤1) (i k:Fin M) (hik:i < k) :
    xay B L T H M τ C S χ i k ≤
      xcX B L T (k.val-i.val) τ C (S i) (S k):=by
  classical
  rw [xea B L T H τ C S χ i k hik]
  unfold xcX
  simp_rw [mul_sum]
  apply sum_le_sum
  intro A _
  apply sum_le_sum
  intro D _
  split_ifs with he
  · exact xjn S χ hB hT hTs he (hχ _)
  · exact mul_nonneg
      (div_nonneg (xcB _ _ _ _) (Nat.cast_nonneg B))
      (mul_nonneg (xcz _ _ _ _ _ _)
        (mul_nonneg (xcz _ _ _ _ _ _)
          (xqe _ _ _ _ _)))
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter PI
open scoped Topology
theorem xmx
    (hFord:PI.xaK)
    (hM:PI.xao) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (L T H M:ℕ) (τ C:ℝ),
      0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) →
      ∀ (S:Fin M → Finset ℕ) (χ:xah M → ℝ),
      (∀ e,χ e≤1) → ∀ i k:Fin M,i < k → S i ⊆ xab B →
      xaa (xau B)
        (fun R => xay B L T H M τ C (Function.update S k R.val) χ i k) ≤
          K/(T:ℝ)*xae 24 (k.val-i.val):=by
  classical
  obtain ⟨K,hK,hbound⟩:=xkJ hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 10] with B hbound hB
  intro L T H M τ C hT hTs S χ hχ i k hik hSi
  have hik' : i ≠ k:=ne_of_lt hik
  have hi:i.val < k.val:=hik
  calc
    _≤xaa (xau B)
        (fun R => xcX B L T (k.val-i.val) τ C (S i) R.val):=by
      apply xbd _ (xcY B)
      intro R
      simpa only [Function.update_of_ne hik',Function.update_self] using
        xmz (L:=L) (H:=H) (τ:=τ) (C:=C) (Function.update S k R.val) χ hB hT hTs hχ i k hik
    _ ≤ _:=hbound L T _ τ C hT hTs (by omega) (S i) hSi
end JD
end OAI

namespace OAI
namespace JD
open Finset
open Classical in
theorem xlD {M:ℕ} (i:Fin M) (T:ℕ) :
    (∑ k:Fin M,if i < k ∧ k.val-i.val < T then xae 24 (k.val-i.val) else 0) ≤
      Real.exp 24*(T:ℝ):=by
  let I:Finset (Fin M):=univ.filter (fun k => i < k ∧ k.val-i.val < T)
  have hinj:Set.InjOn (fun k:Fin M => k.val-i.val) I:=by
    intro k hk l hl he
    have hk' : i.val < k.val:=(mem_filter.mp hk).2.1
    have hl' : i.val < l.val:=(mem_filter.mp hl).2.1
    apply Fin.ext
    dsimp only at he
    omega
  have hsub:I.image (fun k => k.val-i.val) ⊆ Ioc 0 T:=by
    intro j hj
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hj
    have hk:=(mem_filter.mp hk).2
    have hik:i.val < k.val:=hk.1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  calc
    _ = ∑ k ∈ I,xae 24 (k.val-i.val):=(sum_filter _ _).symm
    _ = ∑ j ∈ I.image (fun k => k.val-i.val),xae 24 j:=(sum_image hinj).symm
    _ ≤ ∑ j ∈ Ioc 0 T,xae 24 j:=sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => zero_le_one.trans (xbC (by norm_num) j))
    _ ≤ _:=by
      simpa only [pow_one,Nat.cast_one,Nat.sub_self,pow_zero,one_mul,mul_one] using
        xeN (by norm_num:(0:ℝ)≤24) 1 T
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter PI
open scoped Topology
theorem xgT {B L T H M:ℕ} {τ C:ℝ}
    (S:Fin M → Finset ℕ) (χ:xah M → ℝ) (i k:Fin M)
    (hik:i < k) (hlag:T≤k.val-i.val) :
    xay B L T H M τ C S χ i k=0:=by
  classical
  rw [xea B L T H τ C S χ i k hik]
  apply sum_eq_zero
  intro A _
  apply sum_eq_zero
  intro D _
  have hn : ¬ xcP B L T H τ C ((i,k),(A,D)):=by
    intro he
    have ht:=he.2.2.1
    change k.val-i.val < T at ht
    omega
  exact if_neg hn
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical
theorem xjK {B n m:ℕ}
    (h:n ≡ m [MOD xaQ B]) :
    xbj B n=xbj B m:=by
  simpa only [prod_empty,Nat.div_one] using
    xjM (A:=∅) h (empty_subset _) (one_dvd n) (one_dvd m)
theorem xiy {B M u v:ℕ}
    (h:u ≡ v [MOD xaQ B]) :
    (fun i:Fin M => xbj B (u+(i.val+1))) =
      (fun i:Fin M => xbj B (v+(i.val+1))):=by
  funext i
  exact xjK (h.add_right _)
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xcH (δ s x:ℝ):ℝ:=xbO s (s+δ) x
theorem xkn {δ:ℝ} (hδ:0 < δ) (s x:ℝ) :
    0≤xcH δ s x ∧ xcH δ s x≤1:=
  xih (by linarith) x
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xdF (B:ℕ) (z:ℝ):ℝ:=
  Real.log (xac B)*xaq B^(1 - z)
theorem xof {B:ℕ} (hB:1 < B) (z:ℝ) :
    xdF B z/(B:ℝ)=1/xaq B^z:=by
  have hR:=xcS hB
  have hmul:=xdu hB
  have hB0:(B:ℝ) ≠ 0:=by exact_mod_cast (Nat.ne_zero_of_lt hB)
  have hrpow:xaq B^(1 - z)*xaq B^z=xaq B:=by
    rw [← Real.rpow_add hR]
    simp
  unfold xdF
  apply (div_eq_div_iff hB0 (Real.rpow_pos_of_pos hR z).ne').mpr
  calc
    _=Real.log (xac B) *
        (xaq B^(1 - z)*xaq B^z):=by ring
    _=B:=by rw [hrpow,mul_comm,hmul]
    _ = _:=by ring
theorem xoe
    (hM:PI.xao) {z:ℝ}
    (hz:0≤z) (hz1:z≤1) :
    Tendsto (fun B => xdF B z /
      (xaz (xab B) z*B)) atTop (𝓝 ((4:ℝ)^z)):=by
  have hlim:=(xeh hM hz hz1).inv₀
    (Real.rpow_pos_of_pos (by norm_num:(0:ℝ) < 4) (-z)).ne'
  have heq:(fun B => (xaz (xab B) z*xaq B^z)⁻¹) =ᶠ[atTop]
      (fun B => xdF B z/(xaz (xab B) z*B)):=by
    filter_upwards [eventually_gt_atTop 1] with B hB
    conv_rhs => rw [mul_comm (xaz (xab B) z)]
    rw [div_mul_eq_div_div,xof hB]
    ring
  rw [Real.rpow_neg (by norm_num:(0:ℝ)≤4)] at hlim
  simpa only [inv_inv] using hlim.congr' heq
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xjN (B:ℕ) :
    xas B=xdF B (1/2):=by
  norm_num [xas,xdF]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xie (B:ℕ) :
    0 < xaz (xab B) (1/2):=by
  unfold xaz
  apply prod_pos
  intro p hp
  have hp2:(2:ℝ)≤p:=by exact_mod_cast (xbX B p hp).two_le
  exact sub_pos.mpr ((div_lt_one (by linarith:(0:ℝ) < p)).mpr (by norm_num; linarith))
theorem xfd (c:ℕ → ℝ) (H B:ℕ) {s:ℝ}
    (hB:0 < B) (hs:0 < s) :
    xbr c H B s =
      (xas B/(xaz (xab B) (1/2)*B))*
        xdq c (1/2) H B s:=by
  rw [xoF c (1/2) H B hB hs]
  unfold xbr
  have hQ:=(xie B).ne'
  have hB0:(B:ℝ) ≠ 0:=by exact_mod_cast hB.ne'
  field_simp
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
theorem xfc
    (hM:PI.xao)
    (hMP:PI.xaM)
    (c:ℕ → ℝ) (hc:c 0=xaL (1/2))
    {δ:ℝ} (hδ:0 < δ) (H:ℕ) :
    ∃ M L:ℝ,0≤M ∧ 0≤L ∧ ∀ᶠ B:ℕ in atTop,
      (∀ s:ℝ,δ≤ s → |xbr c H B s| ≤ M) ∧
      (∀ s t:ℝ,δ≤ s → δ≤t →
        |xbr c H B s-xbr c H B t| ≤ L*|s-t|):=by
  obtain ⟨M,hM0,L,hbound⟩:=xoE hM hMP c hc
    (by norm_num:(0:ℝ) < 1/2) (by norm_num:(1/2:ℝ)≤1/2) hδ H
  let J:ℝ:=(4:ℝ)^(1/2:ℝ)+1
  have hJ:0≤J:=by dsimp [J]; positivity
  have hquot : ∀ᶠ B:ℕ in atTop,
      |xas B/(xaz (xab B) (1/2)*B)| ≤ J:=by
    have hh:=(xoe hM
      (by norm_num:(0:ℝ)≤1/2) (by norm_num:(1/2:ℝ)≤1)).abs
    have hpos:=Real.rpow_pos_of_pos (by norm_num:(0:ℝ) < 4) (1/2:ℝ)
    have he:=hh.eventually (eventually_le_nhds (lt_add_one |(4:ℝ)^(1/2:ℝ)|))
    simpa only [← xjN,abs_of_pos hpos] using he
  refine ⟨J*M,J*(L:ℝ),mul_nonneg hJ hM0,mul_nonneg hJ L.coe_nonneg,?_⟩
  filter_upwards [hbound,hquot,eventually_gt_atTop 0] with B hboundB hquotB hB
  constructor
  · intro s hs
    rw [xfd c H B hB (hδ.trans_le hs),abs_mul]
    exact mul_le_mul hquotB (hboundB.1 s hs) (abs_nonneg _) hJ
  · intro s t hs ht
    rw [xfd c H B hB (hδ.trans_le hs),
      xfd c H B hB (hδ.trans_le ht),← mul_sub,abs_mul]
    have hh:=hboundB.2.dist_le_mul s hs t ht
    rw [Real.dist_eq,Real.dist_eq] at hh
    calc
      _≤J*((L:ℝ)*|s-t|):=mul_le_mul hquotB hh (abs_nonneg _) hJ
      _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open scoped BigOperators
noncomputable def xeB {A:Type*} [DecidableEq A]
    (Q:Finset ℕ) (cell:ℕ → Option A) (x:Q → Bool) (a:A):ℝ:=
  xeA (xcA x) (fun y => cell (xhs Q y)) a
theorem xmQ {A:Type*} [DecidableEq A]
    (Q:Finset ℕ) (cell:ℕ → Option A) (x:Q → Bool) (a:A) :
    0≤xeB Q cell x a:=
  xmO _ _ (xgp x) a
theorem xmR {A:Type*} [Fintype A] [DecidableEq A]
    (Q:Finset ℕ) (cell:ℕ → Option A) (x:Q → Bool) :
    (∑ a,xeB Q cell x a)≤1:=by
  have h:=xmP (xcA x) (fun y => cell (xhs Q y))
    (xgp x)
  simpa only [xeB,xle] using h
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xai (m₁ B:ℕ):ℕ:=
  m₁ * ⌈((5/2:ℝ)*(B:ℝ)^(11/10:ℝ))/m₁⌉₊
noncomputable def xan (n:ℕ):ℝ:=(5/2:ℝ)/n
noncomputable def xaI (n:ℕ) (i:Fin n):ℝ:=
  1/2+(i.val:ℝ)*xan n
noncomputable def xdh (n:ℕ) (i:Fin n):ℝ:=
  1/2+((i.val:ℝ)+1)*xan n
theorem xdz {m₁ B:ℕ} (hm:0 < m₁) (hB:0 < B) :
    0 < xai m₁ B:=by
  apply Nat.mul_pos hm
  apply Nat.ceil_pos.mpr
  exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by exact_mod_cast hB) _))
    (by exact_mod_cast hm)
theorem xck {n:ℕ} (hn:0 < n):0 < xan n:=
  div_pos (by norm_num) (by exact_mod_cast hn)
theorem xdT (n:ℕ) (i:Fin n):xdh n i - xaI n i=xan n:=by
  unfold xdh xaI
  ring
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xcr (m B:ℕ):ℕ:=
  ⌈((5/2:ℝ)*(B:ℝ)^(11/10:ℝ))/m⌉₊
theorem xfZ (m B:ℕ):xai m B = m*xcr m B:=rfl
noncomputable def xlT (m k:ℕ) (a:Fin m × Fin k):ℝ:=
  xaI (m*k) (finProdFinEquiv a)
noncomputable def xlU (m k:ℕ) (a:Fin m × Fin k):ℝ:=
  xdh (m*k) (finProdFinEquiv a)
theorem xjG {m B:ℕ} (hm:0 < m) :
    (5/2:ℝ)*(B:ℝ)^(11/10:ℝ)≤xai m B:=by
  have hm0:(0:ℝ) < m:=by exact_mod_cast hm
  have h:=mul_le_mul_of_nonneg_left
    (Nat.le_ceil (((5/2:ℝ)*(B:ℝ)^(11/10:ℝ))/m)) hm0.le
  simpa only [xai,Nat.cast_mul,mul_div_cancel₀ _ hm0.ne'] using h
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xhO (q:ℕ) :
    (q.totient:ℝ)=q*∏ p ∈ q.primeFactors,(1-1/(p:ℝ)):=by
  have h:=congrArg (fun x:ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors q)
  simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,
    Rat.cast_one,Rat.cast_inv,one_div] using h
theorem xqf (hMP:PI.xaM) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ q:ℕ,
      0 < q → q≤B^15 → (q:ℝ)≤K*Real.log B*q.totient:=by
  let κ:=Real.exp (-Real.eulerMascheroniConstant)/2
  have hκ:0 < κ:=half_pos (Real.exp_pos _)
  have hlim:=hMP.comp ((tendsto_pow_atTop (by decide:(15:ℕ) ≠ 0)).comp
    tendsto_natCast_atTop_atTop)
  have hsmall:=hlim.eventually (eventually_ge_nhds (show κ < Real.exp (-Real.eulerMascheroniConstant) by
    dsimp [κ]; linarith [Real.exp_pos (-Real.eulerMascheroniConstant)]))
  refine ⟨15/κ,by positivity,?_⟩
  filter_upwards [hsmall,eventually_ge_atTop 2] with B hproduct hB
  intro q hq hqB
  have hB1:(1:ℝ)≤B:=by exact_mod_cast (by omega:1≤B)
  have hlog:0≤Real.log ((B:ℝ)^15):=Real.log_nonneg (one_le_pow₀ hB1)
  have hset:q.primeFactors ⊆ Nat.primesLE (B^15):=by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hqB,Nat.prime_of_mem_primeFactors hp⟩
  have hprod:(∏ p ∈ Nat.primesLE (B^15),(1-1/(p:ℝ))) ≤
      ∏ p ∈ q.primeFactors,(1-1/(p:ℝ)):=by
    apply prod_le_prod_of_subset_of_le_one hset
    · intro p hp
      have hp1:(1:ℝ)≤p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp1)
    · intro p _ _
      exact sub_le_self _ (by positivity)
  have hprod' : κ≤Real.log ((B:ℝ)^15)*
      ∏ p ∈ Nat.primesLE (B^15),(1-1/(p:ℝ)):=by
    simpa only [Function.comp_def,← Nat.cast_pow,Nat.floor_natCast,← xdE] using hproduct
  have hh:=hprod'.trans (mul_le_mul_of_nonneg_left hprod hlog)
  have hh':=mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg q:(0:ℝ)≤q)
  have hh'' : (q:ℝ)*κ≤(15*Real.log B)*q.totient:=by
    refine hh'.trans_eq ?_
    rw [xhO,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    ring
  calc
    _≤((15*Real.log B)*q.totient)/κ:=(le_div_iff₀ hκ).mpr hh''
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xen {m B:ℕ} (hm:0 < m) (hB:0 < B) :
    (B:ℝ)*xan (xai m B)≤(B:ℝ)^(-(1/10:ℝ)):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hn:=xdz hm hB
  have hn0:(0:ℝ) < xai m B:=by exact_mod_cast hn
  have hp:=Real.rpow_pos_of_pos hB0 (11/10:ℝ)
  have hmesh:xan (xai m B)≤1/(B:ℝ)^(11/10:ℝ):=by
    unfold xan
    apply (div_le_div_iff₀ hn0 hp).mpr
    simpa only [one_mul] using xjG (B:=B) hm
  calc
    _≤(B:ℝ)*(1/(B:ℝ)^(11/10:ℝ)):=mul_le_mul_of_nonneg_left hmesh hB0.le
    _ = _:=by
      rw [mul_one_div]
      calc
        (B:ℝ)/(B:ℝ)^(11/10:ℝ)=(B:ℝ)^(1:ℝ)/(B:ℝ)^(11/10:ℝ):=by rw [Real.rpow_one]
        _ = _:=by rw [← Real.rpow_sub hB0]; norm_num
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
noncomputable def xdl (n:ℕ) (l u:ℝ):Finset (Fin n):=
  univ.filter (fun i => xaI n i≤u ∧ l≤xdh n i)
theorem xlW {n:ℕ} (hn:0 < n) {l u:ℝ} (hlu:l≤u) :
    ((xdl n l u).card:ℝ)*xan n≤u-l+2*xan n:=by
  classical
  let J:=xdl n l u
  have hδ:=xck hn
  by_cases hJ:J.Nonempty
  · let a:=J.min' hJ
    let b:=J.max' hJ
    have ha:a ∈ J:=min'_mem J hJ
    have hb:b ∈ J:=max'_mem J hJ
    have hab:a≤b:=min'_le J b hb
    have hcard:J.card≤b.val+1-a.val:=by
      have hsubset:J.image Fin.val ⊆ Icc a.val b.val:=by
        intro k hk
        obtain ⟨i,hi,rfl⟩:=mem_image.mp hk
        exact mem_Icc.mpr ⟨min'_le J i hi,le_max' J i hi⟩
      have hc:=card_le_card hsubset
      rwa [card_image_of_injective J Fin.val_injective,Nat.card_Icc] at hc
    have hcR:(J.card:ℝ)≤(b.val:ℝ)+1-a.val:=by
      calc
        (J.card:ℝ)≤((b.val+1-a.val:ℕ):ℝ):=by exact_mod_cast hcard
        _ = _:=by rw [Nat.cast_sub (show a.val≤b.val+1 by omega),Nat.cast_add,Nat.cast_one]
    have ha' : l≤xdh n a:=(mem_filter.mp ha).2.2
    have hb' : xaI n b≤u:=(mem_filter.mp hb).2.1
    have hlen:=mul_le_mul_of_nonneg_right hcR hδ.le
    dsimp [xaI,xdh] at ha' hb'
    dsimp [J] at hlen
    nlinarith
  · have he:J = ∅:=not_nonempty_iff_eq_empty.mp hJ
    change (J.card:ℝ)*xan n ≤ _
    rw [he,card_empty,Nat.cast_zero,zero_mul]
    linarith
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xme (S:Finset ℤ) {a b:ℝ} (hab:a≤b)
    (hS : ∀ m ∈ S,a≤(m:ℝ) ∧ (m:ℝ)≤b) :
    (S.card:ℝ)≤b-a+1:=by
  classical
  by_cases hne:S.Nonempty
  · let lo:=S.min' hne
    let hi:=S.max' hne
    have hlo:lo ∈ S:=min'_mem S hne
    have hhi:hi ∈ S:=max'_mem S hne
    have hord:lo≤hi:=min'_le S hi hhi
    have hc:S.card≤(hi-lo+1).toNat:=by
      have hs:S ⊆ Icc lo hi:=fun m hm => mem_Icc.mpr ⟨min'_le S m hm,le_max' S m hm⟩
      have he:hi+1-lo=hi-lo+1:=by ring
      simpa only [Int.card_Icc,he] using card_le_card hs
    have hz:0≤hi-lo+1:=by omega
    have hcast:(S.card:ℝ)≤(hi:ℝ)-(lo:ℝ)+1:=by
      have hh:(S.card:ℤ)≤hi-lo+1:=by
        have hh:=Int.ofNat_le.mpr hc
        simpa only [Int.toNat_of_nonneg hz] using hh
      exact_mod_cast hh
    exact hcast.trans (by linarith [(hS lo hlo).1,(hS hi hhi).2])
  · have he:=not_nonempty_iff_eq_empty.mp hne
    simp only [he,card_empty,Nat.cast_zero]
    linarith
theorem xlX {B t L U:ℝ} (hB:0 < B) (ht:0 < t)
    (hLU:L≤U) {n:ℕ} (hn:0 < n) (S:Finset ℤ) (i:Fin n) :
    ((S.filter (fun (m:ℤ) => i ∈ xdl n
      (((m:ℝ)*t+L)/B) (((m:ℝ)*t+U)/B))).card:ℝ) ≤
        (B*xan n+U-L)/t+1:=by
  classical
  let a:=(B*xaI n i-U)/t
  let b:=(B*xdh n i-L)/t
  have hab:a≤b:=by
    apply (div_le_div_iff_of_pos_right ht).mpr
    have hwidth:=xdT n i
    nlinarith [xck hn]
  have hbnd:=xme
    (S.filter (fun (m:ℤ) => i ∈ xdl n (((m:ℝ)*t+L)/B) (((m:ℝ)*t+U)/B))) hab
    (by
      intro m hm
      have hh:=(mem_filter.mp (mem_filter.mp hm).2).2
      have hu:=(le_div_iff₀ hB).mp hh.1
      have hl:=(div_le_iff₀ hB).mp hh.2
      constructor
      · apply (div_le_iff₀ ht).mpr
        nlinarith
      · apply (le_div_iff₀ ht).mpr
        nlinarith)
  refine hbnd.trans_eq ?_
  dsimp [a,b]
  have hw:=xdT n i
  field_simp
  nlinarith
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xbQ (S:Finset ℕ) (m:ℕ):ℝ:=
  ∑ D ∈ S.powerset.filter (fun D => D.card ≤ m),(-1:ℝ)^D.card
theorem xiY (S:Finset ℕ) (m:ℕ) :
    xbQ S m = ∑ k ∈ range (m+1),(-1:ℝ)^k*(S.card.choose k):=by
  classical
  have hf:=sum_fiberwise_of_maps_to (g:=Finset.card)
    (s:=S.powerset.filter (fun D => D.card ≤ m)) (t:=range (m+1))
    (fun D hD => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hD).2))
    (fun D => (-1:ℝ)^D.card)
  rw [xbQ,← hf]
  apply sum_congr rfl
  intro k hk
  have hkm:k ≤ m:=Nat.le_of_lt_succ (mem_range.mp hk)
  have he:(S.powerset.filter (fun D => D.card ≤ m)).filter (fun D => D.card=k) =
      S.powersetCard k:=by
    ext D
    simp only [mem_filter,mem_powerset,mem_powersetCard]
    constructor
    · rintro ⟨⟨hDS,_⟩,hDk⟩
      exact ⟨hDS,hDk⟩
    · rintro ⟨hDS,hDk⟩
      exact ⟨⟨hDS,hDk.trans_le hkm⟩,hDk⟩
  rw [he]
  trans ∑ _D ∈ S.powersetCard k,(-1:ℝ)^k
  · apply sum_congr rfl
    intro D hD
    rw [(mem_powersetCard.mp hD).2]
  · simp [mul_comm]
theorem xeY (S:Finset ℕ) (r:ℕ) :
    xbQ S (2*r)=if S = ∅ then 1 else ((S.card-1).choose (2*r):ℝ):=by
  classical
  rw [xiY]
  by_cases hS:S = ∅
  · subst S
    rw [if_pos rfl,sum_eq_single 0]
    · simp
    · intro k _ hk
      simp only [card_empty]
      rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
      simp
    · simp
  · rw [if_neg hS]
    have hs:S.card=(S.card-1)+1:=by have:=card_pos.mpr (nonempty_iff_ne_empty.mpr hS); omega
    have h:=Int.alternating_sum_range_choose_eq_choose (n:=S.card-1) (m:=2*r)
    have hr:(-1:ℤ)^(2*r)=1:=by simp [pow_mul]
    rw [← hs,hr,one_mul] at h
    exact_mod_cast h
theorem xfS (S:Finset ℕ) (r:ℕ):0≤xbQ S (2*r):=by
  rw [xeY]
  split_ifs <;> positivity
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xiZ (S:Finset ℕ) (r:ℕ) :
    xbQ S (2*r)≤(if S = ∅ then 1 else 0)+(4:ℝ)^S.card/(4:ℝ)^r:=by
  classical
  rw [xeY]
  by_cases hS:S = ∅
  · simp only [hS,ite_true,card_empty,pow_zero]
    have h:0≤(1:ℝ)/4^r:=by positivity
    linarith
  · simp only [hS,ite_false,zero_add]
    by_cases hcard:S.card≤2*r
    · have hlt:S.card-1 < 2*r:=by
        have hp:=card_pos.mpr (nonempty_iff_ne_empty.mpr hS)
        omega
      rw [Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero]
      positivity
    · have hcr:2*r≤S.card:=by omega
      have hchoose:((S.card-1).choose (2*r):ℝ)≤(2:ℝ)^(S.card-1):=by
        exact_mod_cast Nat.choose_le_two_pow (S.card-1) (2*r)
      apply hchoose.trans
      apply (le_div_iff₀ (by positivity:(0:ℝ) < 4^r)).mpr
      calc
        (2:ℝ)^(S.card-1)*4^r=2^(S.card-1+2*r):=by
          rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_add]
        _≤2^(2*S.card):=pow_le_pow_right₀ (by norm_num) (by omega)
        _=4^S.card:=by rw [show (4:ℝ)=2^2 by norm_num,pow_mul]
noncomputable def brunMean (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ):ℝ:=
  ∑ E ∈ P.powerset,xaf P g E*xbQ E (2*r)
theorem xiO (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0≤g p ∧ g p≤1) {B:ℝ} (hB : ∑ p ∈ P,g p≤B) :
    brunMean P g r≤(∏ p ∈ P,(1-g p))+Real.exp (3*B)/(4:ℝ)^r:=by
  classical
  have he:(∑ E ∈ P.powerset,xaf P g E*(if E = ∅ then 1 else 0)) =
      ∏ p ∈ P,(1-g p):=by
    rw [sum_eq_single ∅]
    · simp [xaf]
    · intro E _ hE
      simp [hE]
    · simp
  have hm:(∑ E ∈ P.powerset,xaf P g E*(4:ℝ)^E.card) =
      ∏ p ∈ P,(1+3*g p):=by
    simpa only [prod_const,show ∀ p,1-g p+g p*4=1+3*g p by intro p; ring] using
      xej P g (fun _ => 4)
  have hp:(∏ p ∈ P,(1+3*g p))≤Real.exp (3*B):=by
    calc
      _ ≤ ∏ p ∈ P,Real.exp (3*g p):=Finset.prod_le_prod
        (fun p hp => by linarith [(hg p hp).1])
        (fun p _ => by simpa only [add_comm] using Real.add_one_le_exp (3*g p))
      _=Real.exp (3*∑ p ∈ P,g p):=by rw [mul_sum,Real.exp_sum]
      _ ≤ _:=Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ ∑ E ∈ P.powerset,xaf P g E *
        ((if E = ∅ then 1 else 0)+(4:ℝ)^E.card/(4:ℝ)^r):=by
      apply sum_le_sum
      intro E hE
      exact mul_le_mul_of_nonneg_left (xiZ E r)
        (xcT (mem_powerset.mp hE) hg)
    _=(∏ p ∈ P,(1-g p))+(∏ p ∈ P,(1+3*g p))/(4:ℝ)^r:=by
      simp only [mul_add,← mul_div_assoc,sum_add_distrib,← sum_div,he,hm]
    _ ≤ _:=add_le_add le_rfl (div_le_div_of_nonneg_right hp (pow_nonneg (by norm_num:(0:ℝ)≤4) r))
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xfR (P E:Finset ℕ) (m:ℕ) :
    xbQ (P ∩ E) m = ∑ D ∈ P.powerset.filter (fun D => D.card ≤ m),
      if D ⊆ E then (-1:ℝ)^D.card else 0:=by
  classical
  rw [xbQ,← sum_filter]
  apply sum_congr
  · ext D
    simp only [mem_filter,mem_powerset,subset_inter_iff]
    tauto
  · intros; rfl
theorem xiN (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ) :
    brunMean P g r = ∑ D ∈ P.powerset.filter (fun D => D.card≤2*r),
      (-1:ℝ)^D.card * ∏ p ∈ D,g p:=by
  classical
  have he (E:Finset ℕ) (hE:E ∈ P.powerset):E=P ∩ E:=by
    symm
    exact inter_eq_right.mpr (mem_powerset.mp hE)
  have hexp (E:Finset ℕ) (hE:E ∈ P.powerset):xbQ E (2*r) =
      ∑ D ∈ P.powerset.filter (fun D => D.card≤2*r),
        if D ⊆ E then (-1:ℝ)^D.card else 0:=
    (congrArg (fun T => xbQ T (2*r)) (he E hE)).trans (xfR P E (2*r))
  unfold brunMean
  rw [sum_congr rfl (fun E hE => congrArg (fun t => xaf P g E*t) (hexp E hE))]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  calc
    _=(-1:ℝ)^D.card * ∑ E ∈ P.powerset,
        if D ⊆ E then xaf P g E else 0:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro E _
      split_ifs <;> ring
    _ = _:=by rw [xio P D g (mem_powerset.mp (mem_filter.mp hD).1)]
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xbY {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (r:ι → ℕ):Finset (ι → Finset ℕ):=by
  classical
  exact Fintype.piFinset (fun i => (P i).powerset.filter (fun D => D.card≤2*r i))
noncomputable def xaU {ι:Type*} [Fintype ι] (D:ι → Finset ℕ):Finset ℕ:=
  univ.biUnion D
noncomputable def xcF {ι:Type*} [Fintype ι] (D:ι → Finset ℕ):ℝ:=
  ∏ i,(-1:ℝ)^(D i).card
theorem xdQ {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (D:ι → Finset ℕ):D ∈ xbY P r ↔ ∀ i,D i ⊆ P i ∧ (D i).card≤2*r i:=by
  classical
  simp only [xbY,Fintype.mem_piFinset,mem_filter,mem_powerset]
theorem xiG {ι:Type*} [Fintype ι] (D:ι → Finset ℕ) : |xcF D| = 1:=by
  simp [xcF,abs_prod,abs_pow]
theorem xfQ {ι:Type*} [Fintype ι] (P D:ι → Finset ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (hD : ∀ i,D i ⊆ P i) (i:ι) :
    xaU D ∩ P i=D i:=by
  classical
  ext p
  simp only [mem_inter]
  constructor
  · rintro ⟨hp,hpi⟩
    obtain ⟨j,_,hpj⟩:=mem_biUnion.mp hp
    by_cases hji:j=i
    · simpa [hji] using hpj
    · exact False.elim (disjoint_left.mp (hP hji) (hD j hpj) hpi)
  · intro hp
    exact ⟨mem_biUnion.mpr ⟨i,mem_univ i,hp⟩,hD i hp⟩
theorem xiH {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) :
    Set.InjOn xaU (xbY P r:Set (ι → Finset ℕ)):=by
  intro D hD F hF he
  funext i
  rw [← xfQ P D hP (fun i => (xdQ P r D).mp hD i |>.1),
    ← xfQ P F hP (fun i => (xdQ P r F).mp hF i |>.1),he]
theorem xiM {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (E:Finset ℕ):xbi (xaU P) E ≤
      ∏ i,xbQ (P i ∩ E) (2*r i):=by
  classical
  by_cases hd:Disjoint (xaU P) E
  · have he (i:ι):P i ∩ E = ∅:=by
      apply disjoint_iff_inter_eq_empty.mp
      apply disjoint_left.mpr
      intro p hp hpe
      exact disjoint_left.mp hd (mem_biUnion.mpr ⟨i,mem_univ i,hp⟩) hpe
    simp [xbi,hd,he,xeY]
  · simp only [xbi,hd,ite_false]
    exact prod_nonneg (fun i _ => xfS _ _)
theorem xiI {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (E:Finset ℕ) :
    (∏ i,xbQ (P i ∩ E) (2*r i)) =
      ∑ D ∈ xbY P r,if xaU D ⊆ E then xcF D else 0:=by
  classical
  simp_rw [xfR]
  rw [prod_univ_sum]
  unfold xbY
  apply sum_congr rfl
  intro D _
  rw [Fintype.prod_ite_zero]
  have he:(∀ i,D i ⊆ E) ↔ xaU D ⊆ E:=by
    simp only [xaU,biUnion_subset,mem_univ,forall_true_left]
  simp only [he,xcF]
theorem xiJ {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (g:ℕ → ℝ) :
    (∑ D ∈ xbY P r,xcF D * ∏ p ∈ xaU D,g p) =
      ∏ i,brunMean (P i) g (r i):=by
  classical
  simp_rw [xiN]
  rw [prod_univ_sum]
  unfold xbY
  apply sum_congr rfl
  intro D hD
  have hDP (i:ι):D i ⊆ P i:=((xdQ P r D).mp hD i).1
  have hd:(↑(univ:Finset ι):Set ι).PairwiseDisjoint D:=by
    intro i _ j _ hij
    exact (hP hij).mono (hDP i) (hDP j)
  rw [xaU,prod_biUnion hd,xcF,← prod_mul_distrib]
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xij {P Q E:Finset ℕ} (hQP:Q ⊆ P) :
    xbi P E≤xbi Q E:=by
  classical
  by_cases h:Disjoint P E
  · simp [xbi,h,h.mono_left hQP]
  · simp only [xbi,h,ite_false]
    split_ifs <;> norm_num
theorem xiL {X ι:Type*} [Fintype X] [Fintype ι]
    (P:ι → Finset ℕ) (r:ι → ℕ) (E:X → Finset ℕ) (w:X → ℝ) :
    (∑ x,w x * ∏ i,xbQ (P i ∩ E x) (2*r i)) =
      ∑ D ∈ xbY P r,xcF D*xeL E w (xaU D):=by
  classical
  simp_rw [xiI,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [xeL,mul_sum]
  apply sum_congr rfl
  intro x _
  split_ifs <;> ring
theorem xiK {X ι:Type*} [Fintype X] [Fintype ι]
    (Q:Finset ℕ) (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (hPQ : ∀ i,P i ⊆ Q)
    (E:X → Finset ℕ) (w:X → ℝ) (hw : ∀ x,0≤w x)
    (M z:ℝ) (g:ℕ → ℝ)
    (hcut : ∀ D ∈ xbY P r,(∏ p ∈ xaU D,p:ℕ)≤z) :
    (∑ x,w x*xbi Q (E x)) ≤
      M*(∏ i,brunMean (P i) g (r i)) +
      ∑ D ∈ Q.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤z),|xch E w M g D|:=by
  classical
  have hUQ:xaU P ⊆ Q:=by
    intro p hp
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
    exact hPQ i hi
  calc
    _ ≤ ∑ x,w x * ∏ i,xbQ (P i ∩ E x) (2*r i):=by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      exact (xij hUQ).trans (xiM P r (E x))
    _=M*(∏ i,brunMean (P i) g (r i)) +
        ∑ D ∈ xbY P r,xcF D*xch E w M g (xaU D):=by
      rw [xiL,← xiJ P r hP,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro D _
      rw [xch]
      ring
    _≤M*(∏ i,brunMean (P i) g (r i)) +
        ∑ D ∈ xbY P r,|xch E w M g (xaU D)|:=by
      apply add_le_add le_rfl
      apply sum_le_sum
      intro D _
      calc
        _ ≤ |xcF D*xch E w M g (xaU D)|:=le_abs_self _
        _ = _:=by rw [abs_mul,xiG,one_mul]
    _ ≤ _:=by
      apply add_le_add le_rfl
      refine le_trans (b:=∑ D ∈ (xbY P r).image xaU,
        |xch E w M g D|) ?_ ?_
      · rw [Finset.sum_image (xiH P r hP)]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro F hF
        obtain ⟨D,hD,rfl⟩:=mem_image.mp hF
        apply mem_filter.mpr
        refine ⟨mem_powerset.mpr ?_,hcut D hD⟩
        intro p hp
        obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
        exact hPQ i (((xdQ P r D).mp hD i).1 hi)
      · intro D _ _
        exact abs_nonneg _
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xpX (P:Finset ℕ) (g:ℕ → ℝ)
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1) :
    (∑ p ∈ P,g p)≤Real.log (∏ p ∈ P,(1-g p)⁻¹):=by
  rw [Real.log_prod (fun p hp => inv_ne_zero (by linarith [(hg p hp).2]))]
  apply sum_le_sum
  intro p hp
  rw [Real.log_inv]
  have h:=Real.log_le_sub_one_of_pos (show 0 < 1-g p by linarith [(hg p hp).2])
  linarith
theorem xiP (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0≤g p ∧ g p≤1):0≤brunMean P g r:=by
  classical
  apply sum_nonneg
  intro E hE
  exact mul_nonneg (xcT (mem_powerset.mp hE) hg)
    (xfS E r)
theorem xiQ (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1) {B:ℝ}
    (hB:(∏ p ∈ P,(1-g p)⁻¹)≤Real.exp B) :
    brunMean P g r≤(∏ p ∈ P,(1-g p))*(1+Real.exp (4*B)/(4:ℝ)^r):=by
  have hpos:0 < ∏ p ∈ P,(1-g p):=prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hsum:(∑ p ∈ P,g p)≤B:=by
    apply (xpX P g hg).trans
    exact (Real.log_le_log (prod_pos (fun p hp => inv_pos.mpr (by linarith [(hg p hp).2]))) hB).trans_eq (Real.log_exp B)
  have hmul:1≤(∏ p ∈ P,(1-g p))*Real.exp B:=by
    rw [prod_inv_distrib] at hB
    have h:=mul_le_mul_of_nonneg_left hB hpos.le
    rwa [mul_inv_cancel₀ hpos.ne'] at h
  have he:Real.exp (3*B)≤(∏ p ∈ P,(1-g p))*Real.exp (4*B):=by
    have h:=mul_le_mul_of_nonneg_right hmul (Real.exp_pos (3*B)).le
    rw [show 4*B=B+3*B by ring,Real.exp_add]
    nlinarith
  calc
    _≤(∏ p ∈ P,(1-g p))+Real.exp (3*B)/(4:ℝ)^r:=
      xiO P g r (fun p hp => ⟨(hg p hp).1,(hg p hp).2.le⟩) hsum
    _≤(∏ p ∈ P,(1-g p))+((∏ p ∈ P,(1-g p))*Real.exp (4*B))/(4:ℝ)^r:=
      add_le_add le_rfl (div_le_div_of_nonneg_right he (by positivity))
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xjg (N:ℕ) :
    (∑ j ∈ range N,((j:ℝ)+1)/(2:ℝ)^j)=4-2*((N:ℝ)+2)/(2:ℝ)^N:=by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    push_cast
    field_simp
    ring
theorem xjh (N:ℕ) :
    (∑ j ∈ range N,((j:ℝ)+1)/(2:ℝ)^j)≤4:=by
  rw [xjg]
  have:0≤2*((N:ℝ)+2)/(2:ℝ)^N:=by positivity
  linarith
theorem xjd (N:ℕ) :
    (∑ j ∈ range N,1/(4:ℝ)^(j+1))=(1-1/(4:ℝ)^N)/3:=by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    field_simp
    ring
theorem xjf (N:ℕ):(∑ j ∈ range N,1/(4:ℝ)^(j+1))≤1:=by
  rw [xjd]
  have:0≤1/(4:ℝ)^N:=by positivity
  linarith
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xjc {ι:Type*} [Fintype ι] (e:ι → ℝ)
    (he : ∀ i,0≤e i):(∏ i,(1+e i))≤Real.exp (∑ i,e i):=by
  calc
    _ ≤ ∏ i,Real.exp (e i):=Finset.prod_le_prod (fun i _ => by linarith [he i])
      (fun i _ => by simpa only [add_comm] using Real.add_one_le_exp (e i))
    _ = _:=(Real.exp_sum _ _).symm
theorem xje (N:ℕ):(∑ i:Fin N,1/(4:ℝ)^(i.val+1))≤1:=by
  rw [Fin.sum_univ_eq_sum_range (fun j:ℕ => 1/(4:ℝ)^(j+1)) N]
  exact xjf N
theorem xjb (N:ℕ) (B:ℝ) :
    (∏ i:Fin N,(1+Real.exp (4*B)/(4:ℝ)^(i.val+1)))≤Real.exp (Real.exp (4*B)):=by
  have hs:(∑ i:Fin N,Real.exp (4*B)/(4:ℝ)^(i.val+1))≤Real.exp (4*B):=by
    calc
      _=Real.exp (4*B)*(∑ i:Fin N,1/(4:ℝ)^(i.val+1)):=by rw [mul_sum]; simp only [mul_one_div]
      _ ≤ _:=mul_le_of_le_one_right (Real.exp_pos _).le (xje N)
  exact (xjc (fun i:Fin N => Real.exp (4*B)/(4:ℝ)^(i.val+1))
    (fun i => by positivity)).trans (Real.exp_le_exp.mpr hs)
theorem xja {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (g:ℕ → ℝ) (hg : ∀ i p,p ∈ P i → g p≤1) :
    0 ≤ ∏ i,∏ p ∈ P i,(1-g p):=by
  apply prod_nonneg
  intro i _
  exact prod_nonneg (fun p hp => sub_nonneg.mpr (hg i p hp))
theorem xiF {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (g:ℕ → ℝ) (r:ι → ℕ) {B:ℝ}
    (hg : ∀ i p,p ∈ P i → 0≤g p ∧ g p < 1)
    (hB : ∀ i,(∏ p ∈ P i,(1-g p)⁻¹)≤Real.exp B) :
    (∏ i,brunMean (P i) g (r i)) ≤
      (∏ i,∏ p ∈ P i,(1-g p)) * ∏ i,(1+Real.exp (4*B)/(4:ℝ)^(r i)):=by
  rw [← prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _
    exact xiP (P i) g (r i) (fun p hp => ⟨(hg i p hp).1,(hg i p hp).2.le⟩)
  · intro i _
    exact xiQ (P i) g (r i) (hg i) (hB i)
theorem xiE (N:ℕ) (P:Fin N → Finset ℕ) (g:ℕ → ℝ) {B:ℝ}
    (hg : ∀ i p,p ∈ P i → 0≤g p ∧ g p < 1)
    (hB : ∀ i,(∏ p ∈ P i,(1-g p)⁻¹)≤Real.exp B) :
    (∏ i,brunMean (P i) g (i.val+1)) ≤
      (∏ i,∏ p ∈ P i,(1-g p))*Real.exp (Real.exp (4*B)):=by
  exact (xiF P g (fun i => i.val+1) hg hB).trans
    (mul_le_mul_of_nonneg_left (xjb N B)
      (xja P g (fun i p hp => (hg i p hp).2.le)))
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xhy {P Q:Finset ℕ} {g:ℕ → ℝ} {κ A z a b R:ℝ}
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1)
    (hp : ∀ p ∈ P,0 < (p:ℝ)) (hκ:0 ≤ κ) (hA:0≤A)
    (hd:xcq P g κ A z) (hQP:Q ⊆ P)
    (ha:Real.log 2≤a) (hab:a≤b) (hbz:b≤Real.log z) (hz:0 < z)
    (hQ : ∀ p ∈ Q,a≤Real.log p ∧ Real.log p≤b)
    (hR:0 < R) (hba:b≤R*a) :
    (∏ p ∈ Q,(1-g p)⁻¹)≤Real.exp (κ*Real.log R+A/Real.log 2):=by
  have h2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have ha0:0 < a:=h2.trans_le ha
  have hsub:Q ⊆ P.filter (fun p:ℕ => Real.exp a≤(p:ℝ) ∧ (p:ℝ)≤Real.exp b):=by
    intro p hq
    refine mem_filter.mpr ⟨hQP hq,?_,?_⟩
    · exact (Real.exp_le_exp.mpr (hQ p hq).1).trans_eq (Real.exp_log (hp p (hQP hq)))
    · exact (Real.exp_log (hp p (hQP hq))).symm.trans_le (Real.exp_le_exp.mpr (hQ p hq).2)
  calc
    _ ≤ ∏ p ∈ P.filter (fun p:ℕ => Real.exp a≤(p:ℝ) ∧ (p:ℝ)≤Real.exp b),(1-g p)⁻¹:=by
      apply prod_le_prod_of_subset_of_one_le hsub
      · intro p hq
        exact inv_nonneg.mpr (by linarith [(hg p (hQP hq)).2])
      · intro p hq _
        exact (one_le_inv₀ (by linarith [(hg p (mem_filter.mp hq).1).2])).mpr
          (by linarith [(hg p (mem_filter.mp hq).1).1])
    _≤(Real.log (Real.exp b)/Real.log (Real.exp a))^κ *
        Real.exp (A/Real.log (Real.exp a)):=by
      apply hd
      · calc (2:ℝ)=Real.exp (Real.log 2):=(Real.exp_log (by norm_num)).symm
             _ ≤ _:=Real.exp_le_exp.mpr ha
      · exact Real.exp_le_exp.mpr hab
      · exact (Real.exp_le_exp.mpr hbz).trans_eq (Real.exp_log hz)
    _≤R^κ*Real.exp (A/Real.log 2):=by
      simp only [Real.log_exp]
      apply mul_le_mul
      · exact Real.rpow_le_rpow (div_nonneg (ha0.le.trans hab) ha0.le)
          ((div_le_iff₀ ha0).mpr hba) hκ
      · exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hA h2 ha)
      · exact (Real.exp_pos _).le
      · exact Real.rpow_nonneg hR.le κ
    _ = _:=by rw [Real.rpow_def_of_pos hR,← Real.exp_add]; congr 1; ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xbP (P:Finset ℕ) (L:ℝ) (j:ℕ):Finset ℕ:=
  P.filter (fun p => L/(2:ℝ)^(j+1) < Real.log p ∧ Real.log p≤L/(2:ℝ)^j)
theorem xek (P:Finset ℕ) (L:ℝ) (j:ℕ):xbP P L j ⊆ P:=
  filter_subset _ _
theorem xdR {L:ℝ} (hL:0≤L) {i j:ℕ} (hij:i≤j) :
    L/(2:ℝ)^j≤L/(2:ℝ)^i:=by
  exact div_le_div_of_nonneg_left hL (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij)
theorem xiR (P:Finset ℕ) {L:ℝ} (hL:0≤L) :
    Pairwise (fun i j:ℕ => Disjoint (xbP P L i) (xbP P L j)):=by
  intro i j hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi:=(mem_filter.mp hpi).2
  have hj:=(mem_filter.mp hpj).2
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (not_lt_of_ge (hj.2.trans (xdR hL hlt))) hi.1
  · exact (not_lt_of_ge (hi.2.trans (xdR hL hgt))) hj.1
theorem xeX (P:Finset ℕ) {L:ℝ} (hL:0≤L) (N:ℕ) :
    Pairwise (fun i j:Fin N => Disjoint (xbP P L i.val) (xbP P L j.val)):=by
  intro i j hij
  exact xiR P hL (fun h => hij (Fin.ext h))
theorem xiW (P:Finset ℕ) {L:ℝ} (hL:0≤L) (N:ℕ)
    (hN : ∀ p ∈ P,L/(2:ℝ)^N < Real.log p) :
    xaU (fun j:Fin N => xbP P L j.val) =
      P.filter (fun p:ℕ => Real.log p≤L):=by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
    obtain ⟨hp,hlo,hhi⟩:=mem_filter.mp hi
    exact mem_filter.mpr ⟨hp,hhi.trans (by simpa using xdR hL (Nat.zero_le i.val))⟩
  · intro hp
    obtain ⟨hp,hpL⟩:=mem_filter.mp hp
    have hex : ∃ n:ℕ,L/(2:ℝ)^n < Real.log p:=⟨N,hN p hp⟩
    let n:=Nat.find hex
    have hn:L/(2:ℝ)^n < Real.log p:=Nat.find_spec hex
    have hnN:n≤N:=Nat.find_min' hex (hN p hp)
    have hn0:n ≠ 0:=by
      intro he
      simp only [he,pow_zero,div_one] at hn
      exact (not_lt_of_ge hpL) hn
    have hj:n-1 < N:=by omega
    have hjp:Real.log p≤L/(2:ℝ)^(n-1):=by
      exact le_of_not_gt (Nat.find_min hex (show n-1 < n by omega))
    apply mem_biUnion.mpr
    refine ⟨⟨n-1,hj⟩,mem_univ _,mem_filter.mpr ⟨hp,?_,hjp⟩⟩
    simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0)] using hn
theorem xkP (L:ℝ) : ∃ N:ℕ,L/(2:ℝ)^N < Real.log 2:=by
  have hlog:0 < Real.log 2:=Real.log_pos (by norm_num)
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt (L/Real.log 2) (by norm_num:(1:ℝ)<2)
  refine ⟨N,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  exact (div_lt_iff₀ hlog).mp hN |>.trans_eq (mul_comm _ _)
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xfr {p:ℕ} (hp:p.Prime):Real.log 2≤Real.log p:=
  Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
theorem xiS {P:Finset ℕ} {g:ℕ → ℝ} {κ A z L:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ)≤z)
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0≤A)
    (hd:xcq P g κ A z) (hz:2≤z) (hL:0≤L) (hLz:L≤Real.log z)
    (j:ℕ) :
    (∏ p ∈ xbP P L j,(1-g p)⁻¹)≤Real.exp (κ*Real.log 2+A/Real.log 2):=by
  let a:=max (Real.log 2) (L/(2:ℝ)^(j+1))
  let b:=max (Real.log 2) (L/(2:ℝ)^j)
  have ha0:0≤a:=(Real.log_pos (by norm_num:(1:ℝ)<2)).le.trans (le_max_left _ _)
  have hb:b≤Real.log z:=max_le
    (Real.log_le_log (by norm_num) hz)
    ((xdR hL (Nat.zero_le j)).trans (by simpa using hLz))
  have hba:b≤2*a:=by
    apply max_le
    · have:=le_max_left (Real.log 2) (L/(2:ℝ)^(j+1))
      dsimp [a] at ha0 ⊢
      linarith
    · have hh:L/(2:ℝ)^j=2*(L/(2:ℝ)^(j+1)):=by rw [pow_succ]; field_simp
      rw [hh]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  apply xhy hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd (xek P L j) (le_max_left _ _)
    (max_le_max le_rfl (xdR hL (Nat.le_succ j))) hb (by linarith) _ (by norm_num) hba
  intro p hp
  have hh:=mem_filter.mp hp
  exact ⟨max_le (xfr (hP p hh.1).1) hh.2.1.le,hh.2.2.trans (le_max_right _ _)⟩
theorem xiX {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ)≤z)
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0≤A)
    (hd:xcq P g κ A z) (hz:2≤z) :
    (∏ p ∈ P \ P.filter (fun p:ℕ => Real.log p≤Real.log z/8),(1-g p)⁻¹) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2):=by
  have hz0:0 < z:=by linarith
  have hlz:0≤Real.log z:=Real.log_nonneg (by linarith)
  apply xhy (a:=max (Real.log 2) (Real.log z/8)) (b:=Real.log z) (R:=8)
    hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd sdiff_subset (le_max_left _ _)
    (max_le (Real.log_le_log (by norm_num) hz) (by linarith)) le_rfl hz0 _ (by norm_num) _
  · intro p hp
    have hh:=Finset.mem_sdiff.mp hp
    have hlo:Real.log z/8≤Real.log p:=by
      have hn : ¬ Real.log p≤Real.log z/8:=fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩)
      linarith
    exact ⟨max_le (xfr (hP p hh.1).1) hlo,
      Real.log_le_log (by exact_mod_cast (hP p hh.1).1.pos) (hP p hh.1).2⟩
  · have hh:=le_max_right (Real.log 2) (Real.log z/8)
    linarith
theorem xoN {P Q:Finset ℕ} {g:ℕ → ℝ} {C:ℝ}
    (hQP:Q ⊆ P) (hg : ∀ p ∈ P,0≤g p ∧ g p < 1)
    (hC:(∏ p ∈ P \ Q,(1-g p)⁻¹)≤C) :
    (∏ p ∈ Q,(1-g p))≤C*(∏ p ∈ P,(1-g p)):=by
  have hpos:0 < ∏ p ∈ P,(1-g p):=prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hne:(∏ p ∈ P \ Q,(1-g p)) ≠ 0:=
    (prod_pos (fun p hp => by linarith [(hg p (Finset.mem_sdiff.mp hp).1).2])).ne'
  have heq:(∏ p ∈ P,(1-g p))*(∏ p ∈ P \ Q,(1-g p)⁻¹) = ∏ p ∈ Q,(1-g p):=by
    rw [prod_inv_distrib,← prod_sdiff hQP]
    field_simp
  calc
    _=(∏ p ∈ P,(1-g p))*(∏ p ∈ P \ Q,(1-g p)⁻¹):=heq.symm
    _≤(∏ p ∈ P,(1-g p))*C:=mul_le_mul_of_nonneg_left hC hpos.le
    _ = _:=mul_comm _ _
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xiT (P:Finset ℕ) {L z:ℝ} (hL:0≤L)
    (hscale:8*L≤Real.log z) (hz:0 < z) (hp : ∀ p ∈ P,0 < (p:ℝ)) (N:ℕ)
    (D:Fin N → Finset ℕ)
    (hD:D ∈ xbY (fun j:Fin N => xbP P L j.val) (fun j => j.val+1)) :
    (∏ p ∈ xaU D,p:ℕ)≤z:=by
  classical
  have hchoice:=(xdQ _ _ D).mp hD
  have hd:(↑(univ:Finset (Fin N)):Set (Fin N)).PairwiseDisjoint D:=by
    intro i _ j _ hij
    exact (xeX P hL N hij).mono (hchoice i).1 (hchoice j).1
  have hDP (p:ℕ) (hpu:p ∈ xaU D):p ∈ P:=by
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hpu
    exact xek P L i.val ((hchoice i).1 hi)
  have hpos:0 < (∏ p ∈ xaU D,(p:ℝ)):=prod_pos (fun p hpu => hp p (hDP p hpu))
  have heq:((∏ p ∈ xaU D,p:ℕ):ℝ) = ∏ p ∈ xaU D,(p:ℝ):=by simp only [Nat.cast_prod]
  rw [heq]
  apply (Real.log_le_log_iff hpos hz).mp
  calc
    _ = ∑ i:Fin N,∑ p ∈ D i,Real.log p:=by
      rw [Real.log_prod (fun p hpu => (hp p (hDP p hpu)).ne'),xaU,sum_biUnion hd]
    _ ≤ ∑ i:Fin N,(2*((i.val:ℝ)+1))*(L/(2:ℝ)^i.val):=by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ _p ∈ D i,L/(2:ℝ)^i.val:=by
          apply sum_le_sum
          intro p hpi
          exact (mem_filter.mp ((hchoice i).1 hpi)).2.2
        _=(D i).card*(L/(2:ℝ)^i.val):=by simp
        _ ≤ _:=mul_le_mul_of_nonneg_right (by exact_mod_cast (hchoice i).2) (by positivity)
    _=2*L*(∑ j ∈ range N,((j:ℝ)+1)/(2:ℝ)^j):=by
      rw [Fin.sum_univ_eq_sum_range (fun i:ℕ => (2*((i:ℝ)+1))*(L/(2:ℝ)^i)) N,mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _≤2*L*4:=mul_le_mul_of_nonneg_left (xjh N) (by positivity)
    _≤Real.log z:=by linarith
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xel (κ A:ℝ):ℝ:=
  Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))+(κ*Real.log 8+A/Real.log 2))
theorem xiV {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ)≤z)
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0≤A)
    (hd:xcq P g κ A z) (hz:2≤z) (N:ℕ)
    (hN : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i:Fin N,∏ p ∈ xbP P (Real.log z/8) i.val,(1-g p)) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p ∈ P,(1-g p)):=by
  have hL:0≤Real.log z/8:=div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have hdj:(↑(univ:Finset (Fin N)):Set (Fin N)).PairwiseDisjoint
      (fun i:Fin N => xbP P (Real.log z/8) i.val):=by
    intro i _ j _ hij
    exact xeX P hL N hij
  rw [← prod_biUnion hdj]
  change (∏ p ∈ xaU (fun i:Fin N => xbP P (Real.log z/8) i.val),(1-g p)) ≤ _
  rw [xiW P hL N hN]
  exact xoN (filter_subset _ _) hg (xiX hP hg hκ hA hd hz)
theorem xiU {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ)≤z)
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0≤A)
    (hd:xcq P g κ A z) (hz:2≤z) (N:ℕ)
    (hN : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i:Fin N,brunMean (xbP P (Real.log z/8) i.val) g (i.val+1)) ≤
      xel κ A*(∏ p ∈ P,(1-g p)):=by
  have hlog:0≤Real.log z:=Real.log_nonneg (by linarith)
  have hL:0≤Real.log z/8:=by positivity
  have hLz:Real.log z/8≤Real.log z:=by linarith
  calc
    _≤(∏ i:Fin N,∏ p ∈ xbP P (Real.log z/8) i.val,(1-g p))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))):=by
      apply xiE
      · intro i p hp
        exact hg p (xek _ _ _ hp)
      · intro i
        exact xiS hP hg hκ hA hd hz hL hLz i.val
    _≤(Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p ∈ P,(1-g p)))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))):=
      mul_le_mul_of_nonneg_right (xiV hP hg hκ hA hd hz N hN) (Real.exp_pos _).le
    _ = _:=by
      conv_rhs => rw [xel,Real.exp_add]
      ring
theorem xlB:PI.xaK:=by
  intro κ A hκ hA
  refine ⟨xel κ A,Real.exp_pos _,?_⟩
  intro X _ P E w M z g hz hM hw hP hg hd
  have hlog:0≤Real.log z:=Real.log_nonneg (by linarith)
  have hL:0≤Real.log z/8:=by positivity
  obtain ⟨N,hN⟩:=xkP (Real.log z/8)
  have hNP : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p:=
    fun p hp => hN.trans_le (xfr (hP p hp).1)
  have hpop:=xiK P (fun i:Fin N => xbP P (Real.log z/8) i.val)
    (fun i => i.val+1) (xeX P hL N)
    (fun i => xek _ _ _) E w hw M z g
    (fun D hD => xiT P hL (by linarith) (by linarith)
      (fun p hp => by exact_mod_cast (hP p hp).1.pos) N D hD)
  apply hpop.trans
  apply add_le_add _ le_rfl
  calc
    _≤M*(xel κ A*(∏ p ∈ P,(1-g p))):=
      mul_le_mul_of_nonneg_left (xiU hP hg hκ.le hA hd hz N hNP) hM
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open scoped BigOperators
def xqi (A:Type*):A × (ZMod 1)ˣ ≃ A where
  toFun:=Prod.fst
  invFun a:=(a,1)
  left_inv a:=by cases a with | mk a r => exact Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _:=rfl
noncomputable def xmH {A:Type*} [DecidableEq A]
    (B:ℕ) (lower upper:A → ℝ) (n:ℕ):Option A:=
  (xmE B 1 lower upper n).map (xqi A)
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
noncomputable def xaO (m B:ℕ) (t L U:ℝ) (k:ℤ) :
    Finset (Fin (xai m B)):=
  xdl (xai m B) (((k:ℝ)*t+L)/B) (((k:ℝ)*t+U)/B)
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
theorem xqh
    (hMP:PI.xaM) {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ q:ℕ in atTop,1/(q.totient:ℝ)≤(q:ℝ)^(-1+ε):=by
  obtain ⟨K,hK,hbound⟩:=xqf hMP
  have hlim:=((xgY 1 hε).const_mul K).comp
    tendsto_natCast_atTop_atTop
  simp only [mul_zero] at hlim
  filter_upwards [hbound,hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_ge_atTop 1] with q hboundq hsmall hq
  have hq0:(0:ℝ) < q:=by exact_mod_cast (show 0 < q by omega)
  have hφ0:(0:ℝ) < q.totient:=by
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < q by omega))
  have hlogpower:K*Real.log q≤(q:ℝ)^ε:=by
    apply (div_le_one (Real.rpow_pos_of_pos hq0 ε)).mp
    simpa only [Function.comp_def,Real.rpow_one,mul_div_assoc] using hsmall
  have hφ:1/(q.totient:ℝ)≤K*Real.log q/q:=by
    apply (div_le_div_iff₀ hφ0 hq0).mpr
    simpa only [one_mul] using hboundq q (by omega)
      (Nat.le_self_pow (by norm_num:15 ≠ 0) q)
  calc
    _≤K*Real.log q/q:=hφ
    _≤(q:ℝ)^ε/(q:ℝ):=div_le_div_of_nonneg_right hlogpower hq0.le
    _=(q:ℝ)^ε/(q:ℝ)^(1:ℝ):=by rw [Real.rpow_one]
    _ = _:=by rw [← Real.rpow_sub hq0]; congr 1; ring
theorem xqb
    (hMP:PI.xaM) :
    Summable (fun q:ℕ => 1/(q.totient:ℝ)^2):=by
  have hbound:=xqh hMP (by norm_num:(0:ℝ) < 1/4)
  have hmaj:Summable (fun q:ℕ => (q:ℝ)^(-3/2:ℝ)):=
    Real.summable_nat_rpow.mpr (by norm_num)
  apply Summable.of_norm_bounded_eventually_nat hmaj
  filter_upwards [hbound,eventually_ge_atTop 1] with q hq hq1
  have hq0:(0:ℝ) < q:=by exact_mod_cast (show 0 < q by omega)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤1/(q.totient:ℝ)^2)]
  calc
    _=(1/(q.totient:ℝ))^2:=by ring
    _≤((q:ℝ)^(-1+(1/4:ℝ)))^2:=pow_le_pow_left₀ (by positivity) hq 2
    _ = _:=by rw [← Real.rpow_mul_natCast hq0.le]; norm_num
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology ArithmeticFunction.Moebius
noncomputable def xba (j q:ℕ):ℝ:=
  if q.Coprime j then (μ q:ℝ)/(q.totient:ℝ)^2 else 0
noncomputable def singularSeries (j:ℕ):ℝ:=
  (j:ℝ)/j.totient * ∑' q,xba j q
theorem xhz (j:ℕ):xba j 1=1:=by
  simp [xba]
theorem xoP (j:ℕ) {a b:ℕ} (hab:a.Coprime b) :
    xba j (a*b) =
      xba j a*xba j b:=by
  have hm:=ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab
  simp only [xba,Nat.coprime_mul_iff_left,Nat.totient_mul hab,hm,
    Int.cast_mul,Nat.cast_mul]
  split_ifs <;> simp_all [div_mul_div_comm,mul_pow]
theorem xoQ (j q:ℕ) :
    ‖xba j q‖ ≤ 1/(q.totient:ℝ)^2:=by
  unfold xba
  split_ifs
  · rw [norm_div,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q))
  · simp only [norm_zero]
    positivity
theorem xoS
    (hMP:PI.xaM) (j:ℕ) :
    Summable (fun q => ‖xba j q‖):=by
  exact (xqb hMP).of_nonneg_of_le (fun _ => norm_nonneg _)
    (xoQ j)
theorem xoR (j:ℕ) {p e:ℕ}
    (hp:p.Prime) (he:2≤e):xba j (p^e)=0:=by
  have hm:μ (p^e)=0:=by
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (show e ≠ 0 by omega),
      if_neg (show e ≠ 1 by omega)]
  simp [xba,hm]
theorem xoV (j:ℕ) {p:ℕ} (hp:p.Prime) :
    (∑' e:ℕ,xba j (p^e)) =
      if p ∣ j then 1 else 1-1/((p:ℝ)-1)^2:=by
  classical
  have hs:(∑' e:ℕ,xba j (p^e)) =
      ∑ e ∈ ({0,1} : Finset ℕ),xba j (p^e):=by
    apply tsum_eq_sum
    intro e he
    apply xoR j hp
    simp only [mem_insert,mem_singleton,not_or] at he
    omega
  rw [hs]
  simp only [sum_insert,mem_singleton,zero_ne_one,not_false_eq_true,sum_singleton,pow_zero,
    xhz,pow_one]
  rw [xba,ArithmeticFunction.moebius_apply_prime hp,Nat.totient_prime hp]
  have hp1:1≤p:=hp.one_le
  rw [Nat.cast_sub hp1]
  simp only [Nat.cast_one,Int.cast_neg,Int.cast_one,hp.coprime_iff_not_dvd]
  by_cases hd:p ∣ j <;> simp [hd,sub_eq_add_neg,neg_div]
theorem xoT (hMP:PI.xaM) (j:ℕ) :
    HasProd (fun p:Nat.Primes =>
      if (p:ℕ) ∣ j then (1:ℝ) else 1-1/((p:ℝ)-1)^2)
      (∑' q,xba j q):=by
  have hz:xba j 0=0:=by simp [xba]
  have h:=EulerProduct.eulerProduct_hasProd (xhz j)
    (fun {_ _} hab => xoP j hab)
    (xoS hMP j) hz
  have he:(fun p:Nat.Primes => ∑' e,xba j ((p:ℕ)^e)) =
      (fun p:Nat.Primes => if (p:ℕ) ∣ j then (1:ℝ) else 1-1/((p:ℝ)-1)^2):=by
    funext p
    exact xoV j p.property
  rwa [he] at h
theorem xfy (j:ℕ) (p:Nat.Primes) :
    0≤(if (p:ℕ) ∣ j then (1:ℝ) else 1-1/((p:ℝ)-1)^2) ∧
    (if (p:ℕ) ∣ j then (1:ℝ) else 1-1/((p:ℝ)-1)^2)≤1:=by
  have hp:(2:ℝ)≤p:=by exact_mod_cast p.property.two_le
  split_ifs
  · exact ⟨zero_le_one,le_rfl⟩
  · have hs:1≤((p:ℝ)-1)^2:=by nlinarith
    have hd:1/((p:ℝ)-1)^2≤1:=(div_le_one (by positivity)).mpr hs
    constructor
    · linarith
    · exact sub_le_self _ (by positivity)
theorem xhA (hMP:PI.xaM) (j:ℕ) :
    0≤ singularSeries j ∧ singularSeries j≤(j:ℝ)/j.totient:=by
  have h:=xoT hMP j
  have hlo:0 ≤ ∑' q,xba j q:=
    h.nonneg (fun p => (xfy j p).1)
  have hhi:(∑' q,xba j q)≤1:=by
    apply le_of_tendsto' h
    intro s
    exact prod_le_one (fun p _ => (xfy j p).1)
      (fun p _ => (xfy j p).2)
  constructor
  · exact mul_nonneg (by positivity) hlo
  · simpa only [singularSeries,mul_one] using
      mul_le_mul_of_nonneg_left hhi (show 0≤(j:ℝ)/j.totient by positivity)
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xgq {n:ℕ} (hn:0 < n)
    (K:Fin n → Fin n → ℝ) {B C M:ℝ}
    (hB:0 < B) (hC:0≤C) (hM:0≤M)
    (hmesh:B*xan n≤1)
    (hK : ∀ i j,|K i j| ≤ M*B)
    (hsupp : ∀ i j,K i j ≠ 0 →
      |xaI n i-xaI n j| ≤ C/B) (i:Fin n) :
    (∑ j,xan n*|K i j|)≤2*M*(C+1):=by
  classical
  let J:=xdl n (xaI n i-C/B) (xaI n i+C/B)
  have hr:0≤C/B:=div_nonneg hC hB.le
  have hlen:=xlW hn (show xaI n i-C/B ≤
    xaI n i+C/B by linarith)
  have he:(∑ j,xan n*|K i j|) = ∑ j ∈ J,xan n*|K i j|:=by
    apply Eq.symm
    apply sum_subset (subset_univ J)
    intro j _ hj
    have hk:K i j=0:=by
      by_contra hk
      have hb:=abs_le.mp (hsupp i j hk)
      have hw:=xdT n j
      apply hj
      simp only [J,xdl,mem_filter,mem_univ,true_and]
      constructor <;> linarith [xck hn]
    simp [hk]
  rw [he]
  calc
    _ ≤ ∑ _j ∈ J,xan n*(M*B):=
      sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hK i j) (xck hn).le)
    _=((J.card:ℝ)*xan n)*(M*B):=by
      rw [sum_const,nsmul_eq_mul]
      ring
    _≤(2*(C/B)+2*xan n)*(M*B):=by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hM hB.le)
      exact hlen.trans_eq (by ring)
    _=2*M*(C+B*xan n):=by field_simp
    _≤2*M*(C+1):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
theorem xgr {n:ℕ} (hn:0 < n)
    (K:Fin n → Fin n → ℝ) {B C M:ℝ}
    (hB:0 < B) (hC:0≤C) (hM:0≤M)
    (hmesh:B*xan n≤1)
    (hK : ∀ i j,|K i j| ≤ M*B)
    (hsupp : ∀ i j,K i j ≠ 0 →
      |xaI n i-xaI n j| ≤ C/B) :
    (∀ i,(∑ j,xan n*|K i j|)≤2*M*(C+1)) ∧
    (∀ j,(∑ i,xan n*|K i j|)≤2*M*(C+1)):=by
  refine ⟨xgq hn K hB hC hM hmesh hK hsupp,?_⟩
  apply xgq hn (fun i j => K j i) hB hC hM hmesh (fun i j => hK j i)
  intro i j hij
  simpa only [abs_sub_comm] using hsupp j i hij
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
noncomputable def xcV (m B:ℕ) :
    Fin m × Fin (xcr m B) ≃ Fin (xai m B):=finProdFinEquiv
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
noncomputable def xaW (m B:ℕ) (t L U:ℝ) (S:Finset ℤ)
    (V:ℤ → Fin (xai m B) → Fin (xai m B) → ℝ)
    (i j:Fin (xai m B)):ℝ:=
  (B:ℝ)*∑ k ∈ S,if i ∈ xaO m B t L U k ∧
    j ∈ xaO m B t L U k then V k i j else 0
theorem xlJ {m B:ℕ} (hm:0 < m) (hB:1≤B)
    {t L U:ℝ} {k:ℤ} {i j:Fin (xai m B)}
    (hi:i ∈ xaO m B t L U k)
    (hj:j ∈ xaO m B t L U k) :
    |xaI (xai m B) i-xaI (xai m B) j| ≤
      (U-L+1)/B:=by
  have hBpos:0 < B:=by omega
  have hBr:(0:ℝ) < B:=by exact_mod_cast hBpos
  have hmesh:(B:ℝ)*xan (xai m B)≤1:=
    (xen hm hBpos).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le
        (show (1:ℝ)≤B by exact_mod_cast hB) (by norm_num:(-(1/10:ℝ))≤0))
  have hi':=(mem_filter.mp hi).2
  have hj':=(mem_filter.mp hj).2
  have hwi:=xdT (xai m B) i
  have hwj:=xdT (xai m B) j
  have hilo:=(div_le_iff₀ hBr).mp hi'.2
  have hihi:=(le_div_iff₀ hBr).mp hi'.1
  have hjlo:=(div_le_iff₀ hBr).mp hj'.2
  have hjhi:=(le_div_iff₀ hBr).mp hj'.1
  apply abs_le.mpr
  constructor
  · have hh:xaI (xai m B) j-
        xaI (xai m B) i≤(U-L+1)/B:=by
      apply (le_div_iff₀ hBr).mpr
      nlinarith
    linarith
  · apply (le_div_iff₀ hBr).mpr
    nlinarith
theorem xgD {m B:ℕ} (hm:0 < m) (hB:1≤B)
    {t L U M:ℝ} (ht:0 < t) (hLU:L≤U) (hM:0≤M)
    (S:Finset ℤ)
    (V:ℤ → Fin (xai m B) → Fin (xai m B) → ℝ)
    (hV : ∀ k ∈ S,∀ i j,|V k i j| ≤ M) :
    (∀ i j,|xaW m B t L U S V i j| ≤ (((1+U-L)/t+1)*M)*B) ∧
    (∀ i j,xaW m B t L U S V i j ≠ 0 →
      |xaI (xai m B) i-xaI (xai m B) j| ≤
        (U-L+1)/B):=by
  classical
  have hBpos:0 < B:=by omega
  have hBr:(0:ℝ) < B:=by exact_mod_cast hBpos
  have hmesh:(B:ℝ)*xan (xai m B)≤1:=
    (xen hm hBpos).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le
        (show (1:ℝ)≤B by exact_mod_cast hB) (by norm_num:(-(1/10:ℝ))≤0))
  constructor
  · intro i j
    let A:=S.filter (fun k => i ∈ xaO m B t L U k)
    have hcard:(A.card:ℝ)≤(1+U-L)/t+1:=
      (xlX hBr ht hLU (xdz hm hBpos) S i).trans
        (by gcongr)
    have hterm (k:ℤ) (hk:k ∈ S) :
        |(if i ∈ xaO m B t L U k ∧
          j ∈ xaO m B t L U k then V k i j else 0)| ≤
          if i ∈ xaO m B t L U k then M else 0:=by
      by_cases hi:i ∈ xaO m B t L U k
      · by_cases hj:j ∈ xaO m B t L U k
        · simpa only [hi,hj,and_self,ite_true] using hV k hk i j
        · simpa [hi,hj] using hM
      · simp [hi]
    unfold xaW
    rw [abs_mul,abs_of_pos hBr]
    calc
      _≤(B:ℝ)*∑ k ∈ S,|(if i ∈ xaO m B t L U k ∧
          j ∈ xaO m B t L U k then V k i j else 0)|:=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hBr.le
      _≤(B:ℝ)*∑ k ∈ S,if i ∈ xaO m B t L U k then M else 0:=
        mul_le_mul_of_nonneg_left (sum_le_sum hterm) hBr.le
      _=(B:ℝ)*((A.card:ℝ)*M):=by rw [← sum_filter,sum_const,nsmul_eq_mul]
      _≤(B:ℝ)*(((1+U-L)/t+1)*M):=by gcongr
      _ = _:=by ring
  · intro i j hne
    have hs:(∑ k ∈ S,if i ∈ xaO m B t L U k ∧
        j ∈ xaO m B t L U k then V k i j else 0) ≠ 0:=by
      intro hs
      exact hne (by simp [xaW,hs])
    obtain ⟨k,_hk,hkv⟩:=exists_ne_zero_of_sum_ne_zero hs
    have hij:i ∈ xaO m B t L U k ∧
        j ∈ xaO m B t L U k:=by
      by_contra h
      exact hkv (if_neg h)
    exact xlJ hm hB hij.1 hij.2
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology SchwartzMap
noncomputable def xbt (m B:ℕ) (t β:ℝ) (d:ℤ → ℝ)
    (w₁ w₂ w:ℝ → ℝ) (k:ℤ) (i j:Fin (xai m B)):ℝ:=
  let zi:=Real.exp ((B:ℝ)*xaI (xai m B) i)/Real.exp ((k:ℝ)*t)
  let zj:=Real.exp ((B:ℝ)*xaI (xai m B) j)/Real.exp ((k:ℝ)*t)
  d k*w₁ zi*w₂ zj*w (β*zi-β*zj)
theorem xkL (m B:ℕ) (t β:ℝ) (S:Finset ℤ)
    (d:ℤ → ℝ) (w₁ w₂ w:ℝ → ℝ) {D M₁ M₂ M:ℝ}
    (hD:0≤D) (hM₁:0≤M₁) (hM₂:0≤M₂)
    (hd : ∀ k ∈ S,|d k| ≤ D) (hw₁ : ∀ x,|w₁ x| ≤ M₁)
    (hw₂ : ∀ x,|w₂ x| ≤ M₂) (hw : ∀ x,|w x| ≤ M) :
    ∀ k ∈ S,∀ i j,|xbt m B t β d w₁ w₂ w k i j| ≤ D*M₁*M₂*M:=by
  intro k hk i j
  unfold xbt
  simp only [abs_mul]
  exact mul_le_mul (mul_le_mul (mul_le_mul (hd k hk) (hw₁ _) (abs_nonneg _) hD)
    (hw₂ _) (abs_nonneg _) (mul_nonneg hD hM₁)) (hw _) (abs_nonneg _)
      (mul_nonneg (mul_nonneg hD hM₁) hM₂)
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xeb (m B:ℕ) (x:xab B → Bool)
    (a:Fin m × Fin (xcr m B)):ℝ:=
  xeB (xab B)
    (xmH B (xlT m (xcr m B))
      (xlU m (xcr m B))) x a
noncomputable def xcc (m B:ℕ) (d:Fin m)
    (x:xab B → Bool):ℝ:=
  (∑ r:Fin (xcr m B),xeb m B x (d,r))/xan m
theorem xjF {m B:ℕ} (hm:0 < m) (hB:0 < B) :
    0 < xcr m B:=by
  have h:=xdz hm hB
  rw [xfZ] at h
  exact Nat.pos_of_ne_zero (by intro he; simp [he] at h)
theorem xjH {m B:ℕ} (hm:0 < m) (hB:0 < B) :
    xan (xai m B)*(xcr m B:ℝ)=xan m:=by
  have hm0:(m:ℝ) ≠ 0:=by exact_mod_cast hm.ne'
  have hk0:(xcr m B:ℝ) ≠ 0:=by
    exact_mod_cast (xjF hm hB).ne'
  unfold xan
  rw [xfZ,Nat.cast_mul]
  field_simp
theorem xda {m B:ℕ} (hm:0 < m)
    (d:Fin m) (x:xab B → Bool) :
    0≤xcc m B d x ∧ xcc m B d x≤1/xan m:=by
  have hp (a:Fin m × Fin (xcr m B)) :
      0≤xeb m B x a:=xmQ _ _ _ _
  have hsum:(∑ r,xeb m B x (d,r))≤1:=by
    have hh:=single_le_sum (s:=univ) (f:=fun e:Fin m =>
      ∑ r,xeb m B x (e,r))
      (fun e _ => sum_nonneg (fun r _ => hp (e,r))) (mem_univ d)
    have htotal:(∑ e:Fin m,∑ r,xeb m B x (e,r))≤1:=by
      rw [← Fintype.sum_prod_type]
      exact xmR _ _ _
    exact hh.trans htotal
  unfold xcc
  exact ⟨div_nonneg (sum_nonneg (fun r _ => hp (d,r))) (xck hm).le,
    div_le_div_of_nonneg_right hsum (xck hm).le⟩
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xev {D R:Type*} [Fintype R]
    (δ:ℝ) (K:D × R → D × R → ℝ) (d e:D):ℝ:=
  δ^2*∑ r,∑ s,K (d,r) (e,s)
noncomputable def xbv (m B:ℕ)
    (K:Fin (xai m B) → Fin (xai m B) → ℝ) :
    Fin m → Fin m → ℝ:=
  xev (xan (xai m B))
    (fun a b => K (xcV m B a) (xcV m B b))
noncomputable def xeC (m B:ℕ)
    (K:Fin (xai m B) → Fin (xai m B) → ℝ)
    (x y:xab B → Bool):ℝ:=
  ∑ d,∑ e,xbv m B K d e*
    xcc m B d x*xcc m B e y
end JD
end OAI

namespace OAI
namespace JD
open Finset
open scoped SchwartzMap
noncomputable def xhN:ContDiffBump (9/4:ℝ) where
  rIn:=7/4
  rOut:=2
  rIn_pos:=by norm_num
  rIn_lt_rOut:=by norm_num
noncomputable def xbg (n:ℕ):𝓢(ℝ,ℝ):=
  (xhN.hasCompactSupport.mul_left (f:=fun x:ℝ => x^n)).toSchwartzMap
    ((contDiff_id.pow n).mul xhN.contDiff)
theorem xcO (w:𝓢(ℝ,ℝ)) :
    ∃ M D:ℝ,0≤M ∧ 0≤D ∧ (∀ x,|w x| ≤ M) ∧
      (∀ x,|deriv w x| ≤ D) ∧ Continuous (deriv w):=by
  refine ⟨SchwartzMap.seminorm ℝ 0 0 w,
    SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.derivCLM ℝ ℝ w),
    apply_nonneg _ _,apply_nonneg _ _,?_,?_,?_⟩
  · intro x
    simpa only [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ w x
  · intro x
    simpa only [Real.norm_eq_abs,SchwartzMap.derivCLM_apply] using
      SchwartzMap.norm_le_seminorm ℝ (SchwartzMap.derivCLM ℝ ℝ w) x
  · exact (SchwartzMap.derivCLM ℝ ℝ w).continuous
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology SchwartzMap
noncomputable def xfF (P:MvPolynomial (Fin 4) ℝ)
    (d:Fin 4 →₀ ℕ) (m B j:ℕ) (c:ℕ → ℝ) (H:ℕ)
    (T t:ℝ) (S:Finset ℤ) (s r:ℤ → ℝ) :
    (xab B → Bool) → (xab B → Bool) → ℝ:=
  xeC m B
    (xaW m B t (Real.log (1/4)) (Real.log (17/4)) S
      (xbt m B t (T/j)
        (fun k => (r k*(P.coeff d*(s k)^(d 3)))*
          xbr c H B (Real.log (Real.exp ((k:ℝ)*t)/T)/B))
        (xbg (d 0)) (xbg (d 1)) (xbg (d 2))))
noncomputable def xfE (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B j:ℕ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (H:(Fin 4 →₀ ℕ) → ℕ) (T t:ℝ) (S:Finset ℤ) (s r:ℤ → ℝ)
    (x y:xab B → Bool):ℝ:=
  ∑ d ∈ P.support,xfF P d (m d) B j (c d) (H d) T t S s r x y
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xlS {D R:Type*} [Fintype D] [Fintype R]
    (δ:ℝ) (K:D × R → D × R → ℝ) {C:ℝ} (hδ:0 ≤ δ)
    (hrow : ∀ a,(∑ b,δ*|K a b|)≤C) (d e:D) :
    |xev δ K d e| ≤ δ*(Fintype.card R:ℝ)*C:=by
  have hpart (r:R):(∑ s,δ*|K (d,r) (e,s)|)≤C:=by
    have hh:=single_le_sum (s:=univ) (f:=fun b:D => ∑ s,δ*|K (d,r) (b,s)|)
      (fun b _ => sum_nonneg (fun s _ => mul_nonneg hδ (abs_nonneg _))) (mem_univ e)
    exact hh.trans (by simpa only [Fintype.sum_prod_type] using hrow (d,r))
  calc
    _ = δ^2*|∑ r,∑ s,K (d,r) (e,s)|:=by
      rw [xev,abs_mul,abs_of_nonneg (sq_nonneg δ)]
    _ ≤ δ^2*(∑ r,∑ s,|K (d,r) (e,s)|):=by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun r _ => abs_sum_le_sum_abs _ _))
    _ = δ*(∑ r,∑ s,δ*|K (d,r) (e,s)|):=by
      simp only [mul_sum]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro s _
      ring
    _ ≤ δ*(∑ _r:R,C):=mul_le_mul_of_nonneg_left (sum_le_sum (fun r _ => hpart r)) hδ
    _ = _:=by simp only [sum_const,card_univ,nsmul_eq_mul]; ring
theorem xhe {m B:ℕ} (hm:0 < m) (hB:0 < B)
    (K:Fin (xai m B) → Fin (xai m B) → ℝ)
    {C:ℝ} (hrow : ∀ i,(∑ j,xan (xai m B)*|K i j|)≤C)
    (d e:Fin m) : |xbv m B K d e| ≤ xan m*C:=by
  have hr (a:Fin m × Fin (xcr m B)) :
      (∑ b,xan (xai m B)*
        |K (xcV m B a) (xcV m B b)|)≤C:=by
    rw [(xcV m B).sum_comp
      (fun j => xan (xai m B)*|K (xcV m B a) j|)]
    exact hrow _
  have hh:=xlS (xan (xai m B))
    (fun a b => K (xcV m B a) (xcV m B b))
    (xck (xdz hm hB)).le hr d e
  simpa only [xbv,Fintype.card_fin,xjH hm hB] using hh
theorem xmY {m B:ℕ} (hm:0 < m) (hB:0 < B)
    (K:Fin (xai m B) → Fin (xai m B) → ℝ)
    {C:ℝ} (hC:0≤C)
    (hrow : ∀ i,(∑ j,xan (xai m B)*|K i j|)≤C)
    (x y:xab B → Bool) :
    |xeC m B K x y| ≤ (m:ℝ)^2*C/xan m:=by
  have hμ:=xck hm
  have hterm (d e:Fin m) :
      |xbv m B K d e*xcc m B d x*xcc m B e y| ≤
        C/xan m:=by
    rw [abs_mul,abs_mul,
      abs_of_nonneg (xda hm d x).1,
      abs_of_nonneg (xda hm e y).1]
    have hh:=mul_le_mul
      (mul_le_mul (xhe hm hB K hrow d e)
        (xda hm d x).2 (xda hm d x).1
        (mul_nonneg hμ.le hC))
      (xda hm e y).2 (xda hm e y).1
      (by positivity:0≤xan m*C*(1/xan m))
    exact hh.trans_eq (by field_simp)
  unfold xeC
  calc
    _ ≤ ∑ d:Fin m,∑ e:Fin m,
        |xbv m B K d e*xcc m B d x*xcc m B e y|:=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun d _ => abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _d:Fin m,∑ _e:Fin m,C/xan m:=
      sum_le_sum (fun d _ => sum_le_sum (fun e _ => hterm d e))
    _ = _:=by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xlN {m B:ℕ} (hm:0 < m) (hB:1≤B)
    {t β a b D M₁ M₂ M₀:ℝ} (ht:0 < t) (ha:0 < a) (hab:a≤b)
    (hD:0≤D) (hM₁:0≤M₁) (hM₂:0≤M₂) (hM₀:0≤M₀)
    (S:Finset ℤ) (d:ℤ → ℝ) (w₁ w₂ w:ℝ → ℝ)
    (hd : ∀ k ∈ S,|d k| ≤ D)
    (hw₁ : ∀ z,|w₁ z| ≤ M₁) (hw₂ : ∀ z,|w₂ z| ≤ M₂) (hw : ∀ z,|w z| ≤ M₀)
    (x y:xab B → Bool) :
    |xeC m B
      (xaW m B t (Real.log a) (Real.log b) S
        (xbt m B t β d w₁ w₂ w)) x y| ≤
      (m:ℝ)^2*(2*((((1+Real.log b-Real.log a)/t+1)*(D*M₁*M₂*M₀)))*
        (Real.log b-Real.log a+2))/xan m:=by
  have hBpos:0 < B:=by omega
  have hBr:(0:ℝ) < B:=by exact_mod_cast hBpos
  have hB1:(1:ℝ)≤B:=by exact_mod_cast hB
  have hlogs:=Real.log_le_log ha hab
  let M:=((1+Real.log b-Real.log a)/t+1)*(D*M₁*M₂*M₀)
  have hoverlap:0≤(1+Real.log b-Real.log a)/t+1:=
    add_nonneg (div_nonneg (by linarith) ht.le) zero_le_one
  have hM:0≤M:=mul_nonneg hoverlap (by positivity)
  have hwidth:0≤Real.log b-Real.log a+1:=by linarith
  have hwidth' : 0≤Real.log b-Real.log a+2:=by linarith
  have hmesh:(B:ℝ)*xan (xai m B)≤1:=
    (xen hm hBpos).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num : -(1/10:ℝ)≤0))
  obtain ⟨hheight,hsupp⟩:=xgD hm hB ht hlogs
    (by positivity:0≤D*M₁*M₂*M₀) S (xbt m B t β d w₁ w₂ w)
    (xkL m B t β S d w₁ w₂ w hD hM₁ hM₂ hd hw₁ hw₂ hw)
  have hr:=(xgr (xdz hm hBpos) _ hBr hwidth hM hmesh hheight hsupp).1
  have hh:=xmY hm hBpos
    (xaW m B t (Real.log a) (Real.log b) S
      (xbt m B t β d w₁ w₂ w)) (by positivity:0≤2*M*(Real.log b-Real.log a+2))
    (by intro i; convert! hr i using 1; ring) x y
  simpa only [M,sub_add_eq_add_sub,add_assoc] using hh
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
theorem xqw
    (hM:PI.xao)
    (hMP:PI.xaM)
    (P:MvPolynomial (Fin 4) ℝ) (d:Fin 4 →₀ ℕ)
    {m:ℕ} (hm:0 < m) (c:ℕ → ℝ) (hc:c 0=xaL (1/2))
    (H:ℕ) {t:ℝ} (ht:0 < t) :
    ∃ C:ℝ,0≤C ∧ ∀ᶠ B:ℕ in atTop,∀ (j:ℕ) (T:ℝ) (S:Finset ℤ),
      (∀ k ∈ S,(9/10:ℝ)*B≤Real.log (Real.exp ((k:ℝ)*t)/T)) →
      ∀ s:ℤ → ℝ,(∀ k ∈ S,|s k| ≤ 3) →
      ∀ r:ℤ → ℝ,(∀ k ∈ S,|r k| ≤ 1) → ∀ x y,
        |xfF P d m B j c H T t S s r x y| ≤ C:=by
  obtain ⟨D,L,hD,_,hden⟩:=xfc hM hMP c hc
    (by norm_num:(0:ℝ) < 1/2) H
  obtain ⟨M₀,_,hM₀,_,hw₀,_,_⟩:=xcO (xbg (d 0))
  obtain ⟨M₁,_,hM₁,_,hw₁,_,_⟩:=xcO (xbg (d 1))
  obtain ⟨M₂,_,hM₂,_,hw₂,_,_⟩:=xcO (xbg (d 2))
  let R:=|P.coeff d| *(3:ℝ)^(d 3)*D
  let C:=(m:ℝ)^2*(2*((((1+Real.log (17/4)-Real.log (1/4))/t+1)*(R*M₀*M₁*M₂)))*
    (Real.log (17/4)-Real.log (1/4)+2))/xan m
  have hR:0≤R:=by positivity
  have hlogs:Real.log (1/4)≤Real.log (17/4):=Real.log_le_log (by norm_num) (by norm_num)
  have hw:0≤1+Real.log (17/4)-Real.log (1/4):=by linarith
  have hw' : 0≤Real.log (17/4)-Real.log (1/4)+2:=by linarith
  have hmesh:=xck hm
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [hden,eventually_ge_atTop 1] with B hd hB
  intro j T S hlog s hs r hr x y
  have hcoeff : ∀ k ∈ S,|(r k*(P.coeff d*(s k)^(d 3)))*
      xbr c H B (Real.log (Real.exp ((k:ℝ)*t)/T)/B)| ≤ R:=by
    intro k hk
    have hden' : |xbr c H B (Real.log (Real.exp ((k:ℝ)*t)/T)/B)| ≤ D:=by
      apply hd.1
      apply (le_div_iff₀ (show (0:ℝ) < B by exact_mod_cast (Nat.zero_lt_of_lt hB))).mpr
      nlinarith [hlog k hk]
    rw [abs_mul,abs_mul,abs_mul,abs_pow]
    apply mul_le_mul _ hden' (abs_nonneg _) (by positivity)
    have hp:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hs k hk) (d 3)) (abs_nonneg (P.coeff d))
    exact (mul_le_mul (hr k hk) hp (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)) zero_le_one).trans_eq (one_mul _)
  exact xlN hm hB ht (by norm_num) (by norm_num)
    hR hM₀ hM₁ hM₂ S _ _ _ _ hcoeff hw₀ hw₁ hw₂ x y
theorem xqv
    (hM:PI.xao)
    (hMP:PI.xaM)
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d,0 < m d)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (hc : ∀ d,c d 0=xaL (1/2))
    (H:(Fin 4 →₀ ℕ) → ℕ) {t:ℝ} (ht:0 < t) :
    ∃ C:ℝ,0≤C ∧ ∀ᶠ B:ℕ in atTop,∀ (j:ℕ) (T:ℝ) (S:Finset ℤ),
      (∀ k ∈ S,(9/10:ℝ)*B≤Real.log (Real.exp ((k:ℝ)*t)/T)) →
      ∀ s:ℤ → ℝ,(∀ k ∈ S,|s k| ≤ 3) →
      ∀ r:ℤ → ℝ,(∀ k ∈ S,|r k| ≤ 1) → ∀ x y,
        |xfE P m B j c H T t S s r x y| ≤ C:=by
  choose C hC hbound using fun d => xqw hM hMP P d (hm d) (c d) (hc d) (H d) ht
  refine ⟨∑ d ∈ P.support,C d,sum_nonneg (fun d _ => hC d),?_⟩
  filter_upwards [(eventually_all_finset P.support).mpr (fun d _ => hbound d)] with B hb
  intro j T S hlog s hs r hr x y
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun d hd => hb d hd j T S hlog s hs r hr x y))
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xbA (L U:ℕ):Finset ℤ:=
  (Ico L U).image (fun k => ((k+1:ℕ):ℤ))
theorem xgn (k:ℕ):Real.exp ((k:ℝ)*Real.log 2)=(2:ℝ)^k:=by
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num:(0:ℝ) < 2)]
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xaZ (B:ℕ) (T:ℝ):ℕ:=
  ⌊((B:ℝ)+Real.log T)/Real.log 2⌋₊-1
noncomputable def xaS (B:ℕ) (T:ℝ):ℕ:=
  ⌈(2*(B:ℝ)+Real.log T)/Real.log 2⌉₊+1
theorem xgk {B:ℕ} (hB:30≤B) {T:ℝ} (hT:1≤T)
    (hlogT:Real.log T≤(B:ℝ)/10) :
    xaZ B T≤xaS B T ∧
    (∀ k ∈ xbA (xaZ B T) (xaS B T),
      (k:ℝ)*Real.log 2 ∈ Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B) ∧
      Real.log (Real.exp ((k:ℝ)*Real.log 2)/T) ∈
        Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B)) ∧
    (∀ c:ℝ,0 < c → (B:ℝ)≤Real.log c → Real.log c≤2*B →
      2≤(c*T)/(2:ℝ)^(xaZ B T) ∧
      (c*T)/(2:ℝ)^(xaS B T)≤1):=by
  have hBr:(30:ℝ)≤B:=by exact_mod_cast hB
  have hTpos:0 < T:=lt_of_lt_of_le zero_lt_one hT
  have hlT:0≤Real.log T:=Real.log_nonneg hT
  have hl2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1:=by
    simpa only [show (2:ℝ)-1=1 by norm_num] using Real.log_lt_sub_one_of_pos (by norm_num:(0:ℝ) < 2) (by norm_num:(2:ℝ) ≠ 1)
  let v:=((B:ℝ)+Real.log T)/Real.log 2
  let w:=(2*(B:ℝ)+Real.log T)/Real.log 2
  have hv:(1:ℝ)≤v:=by
    apply (le_div_iff₀ hl2).mpr
    nlinarith
  have hw:0≤w:=by dsimp [w]; positivity
  have hvw:v≤w:=by dsimp [v,w]; gcongr; linarith
  have hf1:1 ≤ ⌊v⌋₊:=(Nat.le_floor_iff (by linarith:0≤v)).mpr (by simpa only [Nat.cast_one] using hv)
  have hL:xaZ B T+1 = ⌊v⌋₊:=Nat.sub_add_cancel hf1
  have hU:xaS B T = ⌈w⌉₊+1:=rfl
  have hfloor:=Nat.floor_le (show 0≤v by linarith)
  have hfloor':=Nat.lt_floor_add_one v
  have hceil:=Nat.le_ceil w
  have hceil':=Nat.ceil_lt_add_one hw
  have hfv:(⌊v⌋₊ : ℝ)*Real.log 2≤(B:ℝ)+Real.log T:=by
    have hm:=mul_le_mul_of_nonneg_right hfloor hl2.le
    simpa only [v,div_mul_cancel₀ _ hl2.ne'] using hm
  have hfv' : (B:ℝ)+Real.log T-Real.log 2 < (⌊v⌋₊ : ℝ)*Real.log 2:=by
    have hm:=mul_lt_mul_of_pos_right hfloor' hl2
    dsimp only [v] at hm
    rw [div_mul_cancel₀ _ hl2.ne'] at hm
    nlinarith
  have hcw:2*(B:ℝ)+Real.log T≤(xaS B T:ℝ)*Real.log 2:=by
    have hm:=mul_le_mul_of_nonneg_right hceil hl2.le
    dsimp only [w] at hm
    rw [div_mul_cancel₀ _ hl2.ne'] at hm
    rw [hU,Nat.cast_add,Nat.cast_one]
    nlinarith
  have hcw' : (xaS B T:ℝ)*Real.log 2 < 2*(B:ℝ)+Real.log T+2*Real.log 2:=by
    have hm:=mul_lt_mul_of_pos_right hceil' hl2
    dsimp only [w] at hm
    rw [add_mul,div_mul_cancel₀ _ hl2.ne',one_mul] at hm
    rw [hU,Nat.cast_add,Nat.cast_one]
    nlinarith
  have hLU:xaZ B T≤xaS B T:=by
    have hh:=(Nat.floor_mono hvw).trans (Nat.floor_le_ceil w)
    dsimp only [xaZ,xaS]
    exact (Nat.sub_le _ _).trans (hh.trans (Nat.le_succ _))
  refine ⟨hLU,?_,?_⟩
  · intro k hk
    obtain ⟨n,hn,rfl⟩:=mem_image.mp hk
    obtain ⟨hnL,hnU⟩:=mem_Ico.mp hn
    have hlo : ⌊v⌋₊ ≤ n+1:=by rw [← hL]; omega
    have hhi:n+1≤xaS B T:=by omega
    have hlo' : (⌊v⌋₊ : ℝ)≤(n+1:ℕ):=by exact_mod_cast hlo
    have hhi' : ((n+1:ℕ):ℝ)≤xaS B T:=by exact_mod_cast hhi
    have hlo'':=mul_le_mul_of_nonneg_right hlo' hl2.le
    have hhi'':=mul_le_mul_of_nonneg_right hhi' hl2.le
    have hlog:Real.log (Real.exp (((n+1:ℕ):ℝ)*Real.log 2)/T) =
        ((n+1:ℕ):ℝ)*Real.log 2-Real.log T:=by
      rw [Real.log_div (Real.exp_pos _).ne' hTpos.ne',Real.log_exp]
    simp only [Int.cast_natCast]
    rw [hlog]
    constructor <;> constructor <;> nlinarith
  · intro c hc hclo hchi
    have hct:=mul_pos hc hTpos
    have hlogct:Real.log (c*T)=Real.log c+Real.log T:=Real.log_mul hc.ne' hTpos.ne'
    constructor
    · apply (le_div_iff₀ (pow_pos (by norm_num:(0:ℝ) < 2) _)).mpr
      have hh:(2:ℝ)^(xaZ B T+1)≤c*T:=by
        rw [← xgn,← Real.exp_log hct]
        apply Real.exp_le_exp.mpr
        rw [hlogct,hL]
        exact hfv.trans (by linarith)
      simpa only [pow_succ,mul_comm] using hh
    · apply (div_le_one (pow_pos (by norm_num:(0:ℝ) < 2) _)).mpr
      rw [← xgn,← Real.exp_log hct]
      apply Real.exp_le_exp.mpr
      rw [hlogct]
      exact (show Real.log c+Real.log T≤2*(B:ℝ)+Real.log T by linarith).trans hcw
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
noncomputable def xbk (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B j:ℕ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (H:(Fin 4 →₀ ℕ) → ℕ) (T σ:ℝ) :
    (xab B → Bool) → (xab B → Bool) → ℝ:=
  xfE P m B j c H T (Real.log 2)
    (xbA (xaZ B T) (xaS B T))
    (fun _ => σ)
    (fun k => xby (Real.log (Real.exp ((k:ℝ)*Real.log 2)/T)/B))
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xfH {p:ℕ} [Fact p.Prime] (b j x:ZMod p) (hj:j ≠ 0) :
    b-j*x=0 ↔ x=b/j:=by
  rw [eq_div_iff hj]
  constructor <;> intro h <;> linear_combination -h
theorem xql
    (hFord:PI.xaK)
    (hM:PI.xao) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ) (θ:ℕ → ℝ) (j b u v Z:ℕ),
      u≤v → 2≤Z →
      (∀ p ∈ P,p.Prime ∧ p≤Z ∧ 4≤p ∧ ¬ p ∣ j ∧ ¬ p ∣ b) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p≤1) →
      (∑ n ∈ Ico u v,∏ p ∈ P,
        xaj (θ p) 0 (n:ZMod p) *
          xaj (θ p) 0 ((b:ZMod p) - j*n)) ≤
        C*((v:ℝ) - u)*(∏ p ∈ P,(1 - (1 - θ p)/p))^2 +
          2*(Z+1:ℝ)*(Z:ℝ)^2:=by
  obtain ⟨C,hC,hbound⟩:=xgC hFord hM (by norm_num:0 < (2:ℕ))
  refine ⟨C,hC,?_⟩
  intro P θ j b u v Z huv hZ hP hθ
  classical
  let : ∀ p:P,Fact p.val.Prime:=fun p => ⟨(hP p.val p.property).1⟩
  let root:(p:P) → Fin 2 → ZMod p.val:=fun p => ![0,(b:ZMod p.val)/(j:ZMod p.val)]
  let t:P → Fin 2 → ℝ:=fun p _ => θ p.val
  have hroot (p:P):(0:ZMod p.val) ≠ (b:ZMod p.val)/(j:ZMod p.val):=by
    let:Fact p.val.Prime:=⟨(hP p.val p.property).1⟩
    have hb:(b:ZMod p.val) ≠ 0:=by simpa only [ne_eq,ZMod.natCast_eq_zero_iff] using (hP p.val p.property).2.2.2.2
    have hj:(j:ZMod p.val) ≠ 0:=by simpa only [ne_eq,ZMod.natCast_eq_zero_iff] using (hP p.val p.property).2.2.2.1
    exact (div_ne_zero hb hj).symm
  have heq (p:P) (x:ZMod p.val):xbu (root p) (t p) x =
      xaj (θ p.val) 0 x*xaj (θ p.val) 0 ((b:ZMod p.val) - j*x):=by
    let:Fact p.val.Prime:=⟨(hP p.val p.property).1⟩
    have hj:(j:ZMod p.val) ≠ 0:=by simpa only [ne_eq,ZMod.natCast_eq_zero_iff] using (hP p.val p.property).2.2.2.1
    change xbu ![0,(b:ZMod p.val)/(j:ZMod p.val)] (fun _ => θ p.val) x = _
    rw [xeu]
    congr 1
    by_cases hx:x=(b:ZMod p.val)/(j:ZMod p.val)
    · simp [xaj,xfH _ _ _ hj,hx]
    · simp [xaj,xfH _ _ _ hj,hx]
  have hmean (p:P):(∑ x ∈ range p.val,xbu (root p) (t p) (x:ZMod p.val))/p.val ≤
      (1 - (1 - θ p.val)/p.val)^2:=by
    let:Fact p.val.Prime:=⟨(hP p.val p.property).1⟩
    have h:=xhM (θ p.val) (0:ZMod p.val)
      ((b:ZMod p.val)/(j:ZMod p.val)) (hroot p)
    rw [xho] at h
    have hpoint (x:ZMod p.val):xbu (root p) (t p) x =
        xaj (θ p.val) 0 x*xaj (θ p.val) ((b:ZMod p.val)/(j:ZMod p.val)) x:=by
      exact xeu _ _ _ _
    simpa only [hpoint] using h
  have hh:=hbound P root t u v Z huv hZ
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1,(hP p hp).2.2.1⟩)
    (fun p _ => hθ p.val p.property)
  simp_rw [heq] at hh
  have hprod:(∏ p:P,(∑ x ∈ range p.val,xbu (root p) (t p) (x:ZMod p.val))/p.val) ≤
      (∏ p ∈ P,(1 - (1 - θ p)/p))^2:=by
    calc
      _ ≤ ∏ p:P,(1 - (1 - θ p.val)/p.val)^2:=Finset.prod_le_prod
        (fun p _ => div_nonneg (sum_nonneg (fun x _ => by
          rw [heq]
          exact mul_nonneg (xce _ _ (hθ p.val p.property).1)
            (xce _ _ (hθ p.val p.property).1))) (Nat.cast_nonneg _))
        (fun p _ => hmean p)
      _ = _:=by rw [prod_pow,P.prod_coe_sort (fun p:ℕ => (1 - (1 - θ p)/p))]
  have hweight (n:ℕ):(∏ p:P,xaj (θ p.val) 0 (n:ZMod p.val) *
      xaj (θ p.val) 0 ((b:ZMod p.val) - j*n)) =
      ∏ p ∈ P,xaj (θ p) 0 (n:ZMod p)*xaj (θ p) 0 ((b:ZMod p) - j*n):=
    P.prod_coe_sort (fun p:ℕ => xaj (θ p) 0 (n:ZMod p) *
      xaj (θ p) 0 ((b:ZMod p) - j*n))
  simp_rw [hweight] at hh
  simp_rw [heq] at hprod
  refine hh.trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_left hprod (mul_nonneg hC.le (sub_nonneg.mpr (by exact_mod_cast huv)))
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
theorem xjV (B Z b j n:ℕ) :
    xal B n*xal B (b - j*n)≤xas B^2 *
      ∏ p ∈ xcM Z j b,xaj (xbq (xac B) p) 0 (n:ZMod p) *
        xaj (xbq (xac B) p) 0 ((b:ZMod p) - j*n):=by
  classical
  by_cases hn:j*n≤b
  ·
      let f:=fun p => xaj (xbq (xac B) p) 0 (n:ZMod p) *
        xaj (xbq (xac B) p) 0 ((b:ZMod p) - j*n)
      have hf0 (p:ℕ):0≤f p:=mul_nonneg
        (xce _ _ (xbx (xac B) p).1)
        (xce _ _ (xbx (xac B) p).1)
      have hf1 (p:ℕ):f p≤1:=by
        have h:=mul_le_mul (xeF (0:ZMod p) n (xbx (xac B) p).2)
          (xeF (0:ZMod p) ((b:ZMod p) - j*n) (xbx (xac B) p).2)
          (xce _ _ (xbx (xac B) p).1) zero_le_one
        simpa only [mul_one] using h
      have hprod:(∏ p ∈ xbJ Z,f p) ≤ ∏ p ∈ xcM Z j b,f p:=
        prod_le_prod_of_subset_of_le_one (filter_subset _ _) (fun p _ => hf0 p) (fun p _ _ => hf1 p)
      calc
        _≤(xas B*xcu (xac B) Z n) *
            (xas B*xcu (xac B) Z (b - j*n)):=
          mul_le_mul (xeo B Z n) (xeo B Z (b - j*n))
            (xbc _ _) (mul_nonneg (xcx _) (xeM _ _ _))
        _=xas B^2 * ∏ p ∈ xbJ Z,f p:=by
          simp only [xcu,f,prod_mul_distrib,Nat.cast_sub hn,Nat.cast_mul]
          ring
        _ ≤ _:=mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
  · rw [Nat.sub_eq_zero_of_le (by omega:b≤j*n),xjT,mul_zero]
    apply mul_nonneg (sq_nonneg _)
    exact prod_nonneg (fun p _ => mul_nonneg
      (xce _ _ (xbx _ p).1)
      (xce _ _ (xbx _ p).1))
theorem xjX
    (hFord:PI.xaK)
    (hM:PI.xao)
    {δ:ℝ} (hδ:0 < δ) (κ:ℝ) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,∀ j b u v:ℕ,
      j ≠ 0 → b ≠ 0 → (b:ℝ)≤Real.exp (κ*B) →
      Disjoint b.primeFactors (Nat.primesLE (xac B)) →
      u≤v → Real.exp (δ*B)≤(v:ℝ) - u →
      (∑ n ∈ Ico u v,xal B n*xal B (b - j*n)) ≤
        C*((v:ℝ) - u)*xae 24 j:=by
  classical
  obtain ⟨C,hC,hsieve⟩:=xql hFord hM
  obtain ⟨M,hM0,hnorm⟩:=xgb hM
    (by linarith:0 < (δ/8)/2)
  refine ⟨C*M^2*Real.exp 1+1,by positivity,?_⟩
  filter_upwards [xfx (by linarith:0 < δ/8),
    xgG κ,xga hδ,
    eventually_gt_atTop 1] with B hcut hgood herror hB
  intro j b u v hj hb hbsize hbrough huv hL
  let Z:=xbT (δ/8) B
  let P:=xcM Z j b
  let θ:=xbq (xac B)
  have hP (p:ℕ) (hp:p ∈ P) :
      p.Prime ∧ p≤Z ∧ 4≤p ∧ ¬p ∣ j ∧ ¬p ∣ b:=by
    obtain ⟨hpS,hpj,hpb⟩:=mem_filter.mp hp
    obtain ⟨hpZ,hp6⟩:=mem_filter.mp hpS
    obtain ⟨hpZ,hpp⟩:=Nat.mem_primesLE.mp hpZ
    exact ⟨hpp,hpZ,by omega,hpj,hpb⟩
  have hs:=hsieve P θ j b u v Z huv hcut.1 hP (fun p _ => xbx _ p)
  have hg:=hgood Z j b hj hb hbsize hbrough
  have hn:=hnorm B Z hB hcut.2.1 hcut.2.2.1
  have hL0:0≤(v:ℝ) - u:=sub_nonneg.mpr (by exact_mod_cast huv)
  have hS0:0≤xae 24 j:=zero_le_one.trans (xbC (by norm_num) j)
  have hscaled:xas B^2*(∏ p ∈ P,(1 - (1 - θ p)/p))^2 ≤
      M^2*xae 24 j*Real.exp 1:=by
    calc
      _≤xas B^2 *
          (xcf (xac B) Z^2*xae 24 j*Real.exp 1):=
        mul_le_mul_of_nonneg_left hg (sq_nonneg _)
      _=(xas B*xcf (xac B) Z)^2 *
          xae 24 j*Real.exp 1:=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (xcx B) (xfu _ _)) hn 2) hS0)
        (Real.exp_pos _).le
  have herr:=herror ((v:ℝ) - u) hL
  calc
    _ ≤ ∑ n ∈ Ico u v,xas B^2 *
        ∏ p ∈ P,xaj (θ p) 0 (n:ZMod p) *
          xaj (θ p) 0 ((b:ZMod p) - j*n):=
      sum_le_sum (fun n _ => xjV B Z b j n)
    _=xas B^2*(∑ n ∈ Ico u v,
        ∏ p ∈ P,xaj (θ p) 0 (n:ZMod p) *
          xaj (θ p) 0 ((b:ZMod p) - j*n)):=by rw [mul_sum]
    _≤xas B^2 *
        (C*((v:ℝ) - u)*(∏ p ∈ P,(1 - (1 - θ p)/p))^2 +
          2*(Z+1:ℝ)*(Z:ℝ)^2):=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _≤C*((v:ℝ) - u)*(M^2*xae 24 j*Real.exp 1)+((v:ℝ) - u):=by
      rw [mul_add]
      apply add_le_add (b:=C*((v:ℝ) - u)*(M^2*xae 24 j*Real.exp 1)) ?_ herr
      calc
        _=C*((v:ℝ) - u)*(xas B^2*(∏ p ∈ P,(1 - (1 - θ p)/p))^2):=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_left hscaled (mul_nonneg hC.le hL0)
    _≤C*((v:ℝ) - u)*(M^2*xae 24 j*Real.exp 1) +
        ((v:ℝ) - u)*xae 24 j:=
      add_le_add le_rfl (le_mul_of_one_le_right hL0 (xbC (by norm_num) j))
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter Classical
open scoped Topology
theorem xqm
    (hFord:PI.xaK)
    (hM:PI.xao) {δ:ℝ} (hδ:0 < δ) (κ:ℝ) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T q j b:ℕ,
      0 < T → Real.exp (δ*B)≤(q:ℝ) → T*q≤b → j ≠ 0 →
      (b:ℝ)≤Real.exp (κ*B) →
      Disjoint b.primeFactors (Nat.primesLE (xac B)) →
      (∑ c ∈ Ico q (4*q),if T*q≤b-j*c then
        (xal B c*xal B (b-j*c))/(b-j*c:ℕ) else 0) ≤
          K/(T:ℝ)*xae 24 j:=by
  obtain ⟨K,hK,hbound⟩:=xjX hFord hM hδ κ
  refine ⟨3*K,by positivity,?_⟩
  filter_upwards [hbound] with B hB
  intro T q j b hT hq hTb hj hbsize hbrough
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hqr:(0:ℝ) < q:=lt_of_lt_of_le (Real.exp_pos _) hq
  have hq0:0 < q:=by exact_mod_cast hqr
  have hb:b ≠ 0:=Nat.ne_of_gt (lt_of_lt_of_le (Nat.mul_pos hT hq0) hTb)
  have hlen:Real.exp (δ*B)≤(4*q:ℕ)-(q:ℝ):=by push_cast; linarith
  have hsum:=hB j b q (4*q) hj hb hbsize hbrough (by omega) hlen
  have hden0:(0:ℝ) < (T:ℝ)*q:=mul_pos hTr hqr
  calc
    _≤(∑ c ∈ Ico q (4*q),xal B c*xal B (b-j*c))/((T:ℝ)*q):=by
      rw [sum_div]
      apply sum_le_sum
      intro c _
      split_ifs with hc
      · have hden:(T:ℝ)*q≤(b-j*c:ℕ):=by exact_mod_cast hc
        exact div_le_div_of_nonneg_left
          (mul_nonneg (xbc _ _) (xbc _ _)) hden0 hden
      · exact div_nonneg (mul_nonneg (xbc _ _)
          (xbc _ _)) hden0.le
    _≤(K*((4*q:ℕ)-(q:ℝ))*xae 24 j)/((T:ℝ)*q):=
      div_le_div_of_nonneg_right hsum hden0.le
    _ = _:=by push_cast; field_simp; ring
noncomputable def xed (B T b j q:ℕ):ℝ:=
  ∑ c ∈ Ico q (4*q),if T*q≤b-j*c ∧ (b-j*c:ℕ)≤Real.exp ((16/5:ℝ)*B) then
    xcs (xab B) (1/2) (b-j*c)*xal B c else 0
theorem xnM
    (hFord:PI.xaK)
    (hM:PI.xao) {δ:ℝ} (hδ:0 < δ) (κ:ℝ) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T q j b:ℕ,
      0 < T → Real.exp (δ*B)≤(q:ℝ) → T*q≤b → j ≠ 0 →
      (b:ℝ)≤Real.exp (κ*B) →
      Disjoint b.primeFactors (Nat.primesLE (xac B)) →
      xed B T b j q≤K/((B:ℝ)*T)*xae 24 j:=by
  obtain ⟨K,hK,harmonic⟩:=xqm hFord hM hδ κ
  obtain ⟨D,hD,hdom⟩:=xhi hM
  refine ⟨D*K,by positivity,?_⟩
  filter_upwards [harmonic,hdom,eventually_gt_atTop 0] with B hB hmass hB0
  intro T q j b hT hq hTb hj hbsize hbrough
  have hBr:(0:ℝ) < B:=by exact_mod_cast hB0
  have hq0:0 < q:=by exact_mod_cast lt_of_lt_of_le (Real.exp_pos _) hq
  have hs:=hB T q j b hT hq hTb hj hbsize hbrough
  have hpoint (c:ℕ):(if T*q≤b-j*c ∧ (b-j*c:ℕ)≤Real.exp ((16/5:ℝ)*B) then
      xcs (xab B) (1/2) (b-j*c)*xal B c else 0) ≤
      D/(B:ℝ)*(if T*q≤b-j*c then
        xal B c*xal B (b-j*c)/(b-j*c:ℕ) else 0):=by
    by_cases hc:T*q≤b-j*c
    · by_cases ha:(b-j*c:ℕ)≤Real.exp ((16/5:ℝ)*B)
      · simp only [hc,ha,and_self,ite_true]
        have hh:=mul_le_mul_of_nonneg_right (hmass (b-j*c)
          (lt_of_lt_of_le (Nat.mul_pos hT hq0) hc) ha) (xbc B c)
        exact hh.trans_eq (by ring)
      · simp only [hc,ha,and_false,ite_false,ite_true]
        exact mul_nonneg (div_nonneg hD.le hBr.le)
          (div_nonneg (mul_nonneg (xbc _ _) (xbc _ _))
            (Nat.cast_nonneg _))
    · simp only [hc,false_and,ite_false,mul_zero,le_refl]
  calc
    _ ≤ ∑ c ∈ Ico q (4*q),D/(B:ℝ)*(if T*q≤b-j*c then
        xal B c*xal B (b-j*c)/(b-j*c:ℕ) else 0):=
      sum_le_sum (fun c _ => hpoint c)
    _=D/(B:ℝ)*(∑ c ∈ Ico q (4*q),if T*q≤b-j*c then
        xal B c*xal B (b-j*c)/(b-j*c:ℕ) else 0):=(mul_sum _ _ _).symm
    _≤D/(B:ℝ)*(K/(T:ℝ)*xae 24 j):=
      mul_le_mul_of_nonneg_left hs (div_nonneg hD.le hBr.le)
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter Classical
open scoped Topology
noncomputable def xdd (B T b j q a:ℕ):ℝ:=
  ∑ c ∈ Ico q (4*q),if a=b-j*c ∧ T*q≤a ∧ (a:ℝ)≤Real.exp ((16/5:ℝ)*B)
    then xal B c else 0
theorem xht (B T b j q a:ℕ) :
    0≤xdd B T b j q a:=by
  apply sum_nonneg
  intro c _
  split_ifs
  · exact xbc _ _
  · rfl
theorem xnN {B T b j q a c:ℕ}
    (hc:c ∈ Ico q (4*q)) (ha:a=b-j*c) (hmin:T*q≤a)
    (hsize:(a:ℝ)≤Real.exp ((16/5:ℝ)*B)) :
    xal B c≤xdd B T b j q a:=by
  unfold xdd
  have h:=single_le_sum (s:=Ico q (4*q))
    (f:=fun d => if a=b-j*d ∧ T*q≤a ∧ (a:ℝ)≤Real.exp ((16/5:ℝ)*B)
      then xal B d else 0)
    (fun d _ => by split_ifs; exact xbc _ _; rfl) hc
  rw [if_pos ⟨ha,hmin,hsize⟩] at h
  exact h
theorem xnO (B T b j q:ℕ) :
    (∑ A ∈ (xab B).powerset,
      xaf (xab B) (fun p => (1/2:ℝ)/p) A*
        xdd B T b j q (∏ p ∈ A,p)) =
      xed B T b j q:=by
  unfold xdd xed
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  by_cases hs:T*q≤b-j*c ∧ (b-j*c:ℕ)≤Real.exp ((16/5:ℝ)*B)
  · rw [if_pos hs]
    unfold xcs
    rw [sum_mul]
    apply sum_congr rfl
    intro A _
    by_cases ha:(∏ p ∈ A,p)=b-j*c
    · rw [ha]
      simp only [eq_self,true_and,hs,ite_true]
    · simp only [ha,false_and,ite_false,mul_zero,zero_mul]
  · rw [if_neg hs]
    apply sum_eq_zero
    intro A _
    by_cases ha:(∏ p ∈ A,p)=b-j*c
    · rw [ha]
      simp only [eq_self,true_and,hs,ite_false,mul_zero]
    · simp only [ha,false_and,ite_false,mul_zero]
theorem xmb {B L:ℕ} {τ C:ℝ}
    (hB:1 < B) (T b j q:ℕ) :
    (∑ S ∈ (xab B).powerset,
      xaf (xab B) (fun p => 1/(p:ℝ)) S*
      ∑ A ∈ xar B L τ C S,
        xaA B L τ C (∏ p ∈ A,p)*
          xaE B L τ C (S \ A)*
            xdd B T b j q (∏ p ∈ A,p)) ≤
      (B:ℝ)*xed B T b j q:=by
  simpa only [xnO] using
    xgK (L:=L) (τ:=τ) (C:=C) hB
      (fun A => xdd B T b j q (∏ p ∈ A,p))
      (fun A _ => xht B T b j q _)
noncomputable def xcm (B T b j a:ℕ):ℝ:=
  if xcQ B T b then
    xdd B T b j (xbS T b) a else 0
theorem xnS (B T b j a:ℕ) :
    0≤xcm B T b j a:=by
  unfold xcm
  split_ifs
  · exact xht _ _ _ _ _ _
  · rfl
theorem xnQ {B T b j a c:ℕ}
    (hB:10≤B) (hT:0 < T) (hTs:(T:ℝ)≤Real.exp ((1/10:ℝ)*B))
    (hc:0 < c) (hlog:(B:ℝ)≤Real.log c) (hlog' : Real.log c≤2*B)
    (hlo:T*c≤b) (hhi:b≤2*T*c) (ha:b=a+j*c) (hsmall:T*c≤a) :
    xal B c≤xcm B T b j a:=by
  have hw:xcQ B T b:=⟨c,hc,hlog,hlog',hlo,hhi⟩
  have hscale:=xer (by omega) hT hc hlog hlo hhi
  unfold xcm
  rw [if_pos hw]
  apply xnN hscale.2.1
  · omega
  · exact (Nat.mul_le_mul_left T (mem_Ico.mp hscale.2.1).1).trans hsmall
  · have hab:(a:ℝ)≤b:=by exact_mod_cast (by omega:a≤b)
    exact hab.trans (xeq hB hTs hw)
theorem xnR
    (hFord:PI.xaK)
    (hM:PI.xao) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (L T b j:ℕ) (τ C:ℝ),
      0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) → j ≠ 0 →
      Disjoint b.primeFactors (Nat.primesLE (xac B)) →
      (∑ S ∈ (xab B).powerset,
        xaf (xab B) (fun p => 1/(p:ℝ)) S*
        ∑ A ∈ xar B L τ C S,
          xaA B L τ C (∏ p ∈ A,p)*
            xaE B L τ C (S \ A)*
              xcm B T b j (∏ p ∈ A,p)) ≤
        K/(T:ℝ)*xae 24 j:=by
  obtain ⟨K,hK,hbound⟩:=xnM hFord hM
    (show (0:ℝ) < 1/2 by norm_num) (16/5)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 10] with B hmass hB
  intro L T b j τ C hT hTs hj hbrough
  by_cases hw:xcQ B T b
  · have hwcopy:=hw
    obtain ⟨c,hc,hlog,_,hlo,hhi⟩:=hwcopy
    have hscale:=xer (by omega) hT hc hlog hlo hhi
    have hbsize:=xeq hB hTs hw
    simp only [xcm,hw,ite_true]
    calc
      _≤(B:ℝ)*xed B T b j (xbS T b):=
        xmb (by omega) T b j _
      _≤(B:ℝ)*(K/((B:ℝ)*T)*xae 24 j):=
        mul_le_mul_of_nonneg_left
          (hmass T _ j b hT hscale.1 hscale.2.2 hj hbsize hbrough) (Nat.cast_nonneg B)
      _ = _:=by
        have hBr:(B:ℝ) ≠ 0:=by exact_mod_cast (show B ≠ 0 by omega)
        field_simp
  · simp only [xcm,hw,ite_false,mul_zero,sum_const_zero]
    exact mul_nonneg (div_nonneg hK.le (Nat.cast_nonneg T))
      ((xbC (by norm_num) j).trans' zero_le_one)
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
noncomputable def xde (B L T j:ℕ) (τ C:ℝ) (S R:Finset ℕ):ℝ:=
  xax B L τ C/(B:ℝ)*
    ∑ A ∈ xar B L τ C S,xaJ B L τ C S A*
      ∑ D ∈ xar B L τ C R,xaJ B L τ C R D*
        xcm B T (∏ p ∈ A,p) j (∏ p ∈ D,p)
theorem xnP
    (hFord:PI.xaK)
    (hM:PI.xao) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (L T j:ℕ) (τ C:ℝ),
      0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) → j ≠ 0 →
      ∀ S ⊆ xab B,
      xaa (xau B)
        (fun R => xde B L T j τ C S R.val) ≤
          K/(T:ℝ)*xae 24 j:=by
  classical
  obtain ⟨D,hD,hsecond⟩:=xnR hFord hM
  obtain ⟨K,hK,hroot⟩:=xew hM
  refine ⟨K*D,by positivity,?_⟩
  filter_upwards [hsecond,hroot,eventually_gt_atTop 1] with B hsecond hroot hB
  intro L T j τ C hT hTs hj S hS
  have hm:=xcB B L τ C
  have hBpos:(0:ℝ) < B:=by exact_mod_cast (show 0 < B by omega)
  have hD0:0≤D/(T:ℝ)*xae 24 j:=
    mul_nonneg (div_nonneg hD.le (Nat.cast_nonneg T))
      (zero_le_one.trans (xbC (by norm_num) j))
  have hfixed (A:Finset ℕ) (hA:A ∈ xar B L τ C S) :
      (∑ R ∈ (xab B).powerset,
        xaf (xab B) (fun p => 1/(p:ℝ)) R*
        ∑ E ∈ xar B L τ C R,xaJ B L τ C R E*
          xcm B T (∏ p ∈ A,p) j (∏ p ∈ E,p)) ≤
      D/(T:ℝ)*xae 24 j:=by
    have hAsub:=(xdC.mp hA).1.trans hS
    have hr:Disjoint (∏ p ∈ A,p).primeFactors (Nat.primesLE (xac B)):=by
      rw [Nat.primeFactors_prod (fun p hp => xbX B p (hAsub hp))]
      exact xeU hAsub
    exact hsecond L T _ j τ C hT hTs hj hr
  have he:xaa (xau B)
      (fun R => xde B L T j τ C S R.val) =
      xax B L τ C/(B:ℝ)*
      ∑ A ∈ xar B L τ C S,xaJ B L τ C S A*
        ∑ R ∈ (xab B).powerset,
          xaf (xab B) (fun p => 1/(p:ℝ)) R*
          ∑ E ∈ xar B L τ C R,xaJ B L τ C R E*
            xcm B T (∏ p ∈ A,p) j (∏ p ∈ E,p):=by
    unfold xaa xau
    change (∑ R:(xab B).powerset,
      (fun R:Finset ℕ => xaf (xab B) (fun p => 1/(p:ℝ)) R*
        xde B L T j τ C S R) R.val) = _
    calc
      _ = ∑ R ∈ (xab B).powerset,
          xaf (xab B) (fun p => 1/(p:ℝ)) R*
            xde B L T j τ C S R:=sum_coe_sort _ _
      _ = _:=by
        unfold xde
        simp_rw [mul_left_comm (xaf _ _ _) (xax _ _ _ _/(B:ℝ)),← mul_sum]
        congr 1
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro A _
        apply sum_congr rfl
        intro R _
        apply sum_congr rfl
        intro E _
        ring
  rw [he]
  calc
    _≤xax B L τ C/(B:ℝ)*
        ∑ A ∈ xar B L τ C S,xaJ B L τ C S A*
          (D/(T:ℝ)*xae 24 j):=by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hm hBpos.le)
      exact sum_le_sum (fun A hA => mul_le_mul_of_nonneg_left (hfixed A hA)
        (xcz _ _ _ _ _ _))
    _=xax B L τ C/(B:ℝ)*
        ((∑ A ∈ xar B L τ C S,xaJ B L τ C S A)*
          (D/(T:ℝ)*xae 24 j)):=by rw [sum_mul]
    _≤xax B L τ C/(B:ℝ)*
        ((B:ℝ)*(D/(T:ℝ)*xae 24 j)):=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (xgm hB hS) hD0) (div_nonneg hm hBpos.le)
    _=xax B L τ C*(D/(T:ℝ)*xae 24 j):=by field_simp
    _≤K*(D/(T:ℝ)*xae 24 j):=mul_le_mul_of_nonneg_right (hroot L τ C) hD0
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xjo {M B L T H:ℕ} {τ C:ℝ}
    (S:Fin M → Finset ℕ) (χ:xah M → ℝ)
    (hB:10≤B) (hT:0 < T) (hTs:(T:ℝ)≤Real.exp ((1/10:ℝ)*B))
    {e:xah M} (he:xcP B L T H τ C e)
    (hχ:χ e≤1) :
    xaD B L τ C S χ e ≤
      xax B L τ C/(B:ℝ)*
        (xaJ B L τ C (S e.1.2) e.2.2*
          (xaJ B L τ C (S e.1.1) e.2.1*
            xcm B T (xbs e) (xcU e) (xbn e))):=by
  obtain ⟨_,_,_,hc,hrel,_,_,_,_,_,hclo,hchi,hblo,_,halo,hahi⟩:=he
  have ht:=(xhp B L τ C (xaB e)).trans
    (xnQ hB hT hTs hc hclo hchi halo hahi hrel hblo)
  let d:=xax B L τ C/(B:ℝ)*
    (xaJ B L τ C (S e.1.1) e.2.1*
      xaJ B L τ C (S e.1.2) e.2.2)
  have hd:0≤d:=mul_nonneg
    (div_nonneg (xcB _ _ _ _) (Nat.cast_nonneg B))
    (mul_nonneg (xcz _ _ _ _ _ _) (xcz _ _ _ _ _ _))
  have hreg:=xdb B L τ C (xaB e)
  calc
    _=(d*xaA B L τ C (xaB e))*χ e:=by
      rw [xdS]
      dsimp [d,xaJ,xbn,xbs]
      ring
    _≤d*xaA B L τ C (xaB e):=
      mul_le_of_le_one_right (mul_nonneg hd hreg) hχ
    _≤d*xcm B T (xbs e) (xcU e) (xbn e):=
      mul_le_mul_of_nonneg_left ht hd
    _ = _:=by dsimp [d]; ring
theorem xmy {M B L T H:ℕ} {τ C:ℝ}
    (S:Fin M → Finset ℕ) (χ:xah M → ℝ)
    (hB:10≤B) (hT:0 < T) (hTs:(T:ℝ)≤Real.exp ((1/10:ℝ)*B))
    (hχ : ∀ e,χ e≤1) (i k:Fin M) (hik:i < k) :
    xay B L T H M τ C S χ i k ≤
      xde B L T (k.val-i.val) τ C (S k) (S i):=by
  classical
  rw [xea B L T H τ C S χ i k hik]
  unfold xde
  rw [sum_comm]
  simp_rw [mul_sum]
  apply sum_le_sum
  intro A _
  apply sum_le_sum
  intro D _
  split_ifs with he
  · exact xjo S χ hB hT hTs he (hχ _)
  · exact mul_nonneg
      (div_nonneg (xcB _ _ _ _) (Nat.cast_nonneg B))
      (mul_nonneg (xcz _ _ _ _ _ _)
        (mul_nonneg (xcz _ _ _ _ _ _)
          (xnS _ _ _ _ _)))
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter PI
open scoped Topology
theorem xmA
    (hFord:PI.xaK)
    (hM:PI.xao) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (L T H M:ℕ) (τ C:ℝ),
      0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) →
      ∀ (S:Fin M → Finset ℕ) (χ:xah M → ℝ),
      (∀ e,χ e≤1) → ∀ i k:Fin M,i < k → S k ⊆ xab B →
      xaa (xau B)
        (fun R => xay B L T H M τ C (Function.update S i R.val) χ i k) ≤
          K/(T:ℝ)*xae 24 (k.val-i.val):=by
  classical
  obtain ⟨K,hK,hbound⟩:=xnP hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 10] with B hbound hB
  intro L T H M τ C hT hTs S χ hχ i k hik hSk
  have hik' : k ≠ i:=(ne_of_lt hik).symm
  have hi:i.val < k.val:=hik
  calc
    _≤xaa (xau B)
        (fun R => xde B L T (k.val-i.val) τ C (S k) R.val):=by
      apply xbd _ (xcY B)
      intro R
      simpa only [Function.update_of_ne hik',Function.update_self] using
        xmy (L:=L) (H:=H) (τ:=τ) (C:=C) (Function.update S i R.val) χ hB hT hTs hχ i k hik
    _ ≤ _:=hbound L T _ τ C hT hTs (by omega) (S k) hSk
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter Classical
open scoped Topology
theorem xey (B L T H M:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xah M → ℝ) (i k:Fin M) :
    xay B L T H M τ C S χ i k =
      xay B L T H M τ C S χ k i:=by
  unfold xay xbo
  apply sum_congr rfl
  intro e _
  dsimp only
  split_ifs <;> simp_all
theorem xfo (B L T H M:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xah M → ℝ) (i:Fin M) :
    xay B L T H M τ C S χ i i=0:=by
  unfold xay xbo
  apply sum_eq_zero
  intro e _
  have hord:=(xez.mp e.property).2.1
  dsimp only
  by_cases hi:i=e.val.1.1 <;> by_cases hk:i=e.val.1.2
  · have hh:e.val.1.1=e.val.1.2:=hi.symm.trans hk
    rw [hh] at hord
    exact False.elim (lt_irrefl _ hord)
  all_goals simp [hi,hk,ne_of_lt hord,Ne.symm (ne_of_lt hord)]
theorem xgV (B L T H M:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xah M → ℝ)
    (hχ : ∀ e,0 ≤ χ e) (i k:Fin M) :
    0≤xay B L T H M τ C S χ i k:=by
  unfold xay
  apply xfU
  intro e
  exact xem B L τ C S χ hχ e.val
theorem xgU {B L T H M:ℕ} {τ C:ℝ}
    (S R:Fin M → Finset ℕ) (χ:xah M → ℝ)
    (i k:Fin M) (hi:S i=R i) (hk:S k=R k) :
    xay B L T H M τ C S χ i k =
      xay B L T H M τ C R χ i k:=by
  have hf (i k:Fin M) (hik:i < k) (hi:S i=R i) (hk:S k=R k) :
      xay B L T H M τ C S χ i k =
        xay B L T H M τ C R χ i k:=by
    rw [xea B L T H τ C S χ i k hik,
      xea B L T H τ C R χ i k hik]
    simp_rw [xdS]
    rw [hi,hk]
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact hf i k hik hi hk
  · rw [xfo,xfo]
  · rw [xey B L T H M τ C S χ,
      xey B L T H M τ C R χ]
    exact hf k i hki hk hi
noncomputable def xca (B L T H M:ℕ) (τ C:ℝ)
    (χ:xah M → ℝ) (i k:Fin M) (a b:Finset ℕ):ℝ:=
  xay B L T H M τ C (Function.update (fun _ => a) k b) χ i k
theorem xjs (B L T H M:ℕ) (τ C:ℝ)
    (χ:xah M → ℝ) (S:Fin M → Finset ℕ) (i k:Fin M) :
    xca B L T H M τ C χ i k (S i) (S k) =
      xay B L T H M τ C S χ i k:=by
  apply xgU
  · by_cases h:i=k <;> simp [h]
  · simp
theorem xdx (B L T H M:ℕ) (τ C:ℝ)
    (χ:xah M → ℝ) (i:Fin M) (a b:Finset ℕ) :
    xca B L T H M τ C χ i i a b=0:=
  xfo _ _ _ _ _ _ _ _ _ _
theorem xfV (B L T H M:ℕ) (τ C:ℝ)
    (χ:xah M → ℝ) (hχ : ∀ e,0 ≤ χ e)
    (i k:Fin M) (a b:Finset ℕ) :
    0≤xca B L T H M τ C χ i k a b:=
  xgV _ _ _ _ _ _ _ _ _ hχ _ _
theorem xfW (B L T H M:ℕ) (τ C:ℝ)
    (χ:xah M → ℝ) (i k:Fin M) (a b:Finset ℕ) :
    xca B L T H M τ C χ i k a b =
      xca B L T H M τ C χ k i b a:=by
  by_cases h:i=k
  · subst k
    rw [xdx,xdx]
  · unfold xca
    rw [xey]
    apply xgU <;> simp [h,Ne.symm h]
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xbw {M:ℕ} (B T:ℕ) (δ σ:ℝ)
    (e:xah M):ℝ:=
  xdw (xdt B) (xds T) e*
    xcH δ σ ((xbn e:ℝ)/(T*xaB e))
open Classical in
theorem xhn {M:ℕ} {δ:ℝ} (hδ:0 < δ) (B T:ℕ)
    (σ:ℝ) (e:xah M) :
    0≤xbw B T δ σ e ∧ xbw B T δ σ e≤1:=by
  have hb:0≤xdw (xdt B) (xds T) e ∧
      xdw (xdt B) (xds T) e≤1:=by
    unfold xdw xdt xds
    have h1:=xcj (Real.log (xaB e)/(B:ℝ))
    have h2:=xcj ((xbs e:ℝ)/(T*xaB e))
    have h3:=xcj ((xbn e:ℝ)/(T*xaB e))
    constructor
    · exact mul_nonneg (mul_nonneg h1.1 h2.1) h3.1
    · exact (mul_le_mul (mul_le_mul h1.2 h2.2 h2.1 zero_le_one) h3.2 h3.1
        (by norm_num)).trans_eq (by norm_num)
  have hr:=xkn hδ σ ((xbn e:ℝ)/(T*xaB e))
  exact ⟨mul_nonneg hb.1 hr.1,
    (mul_le_mul hb.2 hr.2 hr.1 zero_le_one).trans_eq (one_mul _)⟩
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical
noncomputable def xeQ (B:ℕ)
    (K:(xab B → Bool) → (xab B → Bool) → ℝ)
    (S R:Finset ℕ):ℝ:=
  K (fun p => decide (p.val ∈ S)) (fun p => decide (p.val ∈ R))
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xdU (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B L j:ℕ) (τ C:ℝ)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (H:(Fin 4 →₀ ℕ) → ℕ) (T σ:ℝ)
    (S R:Finset ℕ):ℝ:=
  (xax B L τ C*(singularSeries j/(j:ℝ)))*
    xeQ B (fun x y => xbk P m B j c H T σ y x) S R
theorem xke (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B L j:ℕ) (τ C:ℝ)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (H:(Fin 4 →₀ ℕ) → ℕ) (T σ K:ℝ)
    (hseries:0≤ singularSeries j)
    (hK : ∀ x y,|xbk P m B j c H T σ x y| ≤ K)
    (S R:Finset ℕ) :
    |xdU P m B L j τ C c H T σ S R| ≤
      (xax B L τ C*(singularSeries j/(j:ℝ)))*K:=by
  unfold xdU xeQ
  rw [abs_mul,abs_of_nonneg (mul_nonneg (xcB ..)
    (div_nonneg hseries (Nat.cast_nonneg _)))]
  exact mul_le_mul_of_nonneg_left (hK _ _) (mul_nonneg (xcB ..)
    (div_nonneg hseries (Nat.cast_nonneg _)))
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter Classical
open scoped Topology
theorem xjq
    (hFord:PI.xaK)
    (hM:PI.xao) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (L T H M:ℕ) (τ C:ℝ),
      0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) →
      ∀ χ:xah M → ℝ,(∀ e,χ e≤1) →
      ∀ i k:Fin M,i ≠ k → ∀ a ⊆ xab B,
      xaa (xau B)
        (fun R => xca B L T H M τ C χ i k a R.val) ≤
          K/(T:ℝ)*xae 24 (Nat.dist i.val k.val):=by
  obtain ⟨K₁,hK₁,hf⟩:=xmx hFord hM
  obtain ⟨K₂,hK₂,hr⟩:=xmA hFord hM
  refine ⟨K₁+K₂,add_pos hK₁ hK₂,?_⟩
  filter_upwards [hf,hr] with B hf hr
  intro L T H M τ C hT hTs χ hχ i k hik a ha
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hs:0≤xae 24 (Nat.dist i.val k.val):=
    zero_le_one.trans (xbC (by norm_num) _)
  rcases lt_or_gt_of_ne hik with hik | hki
  · have hh:=hf L T H M τ C hT hTs (fun _ => a) χ hχ i k hik ha
    change xaa (xau B)
      (fun R => xca B L T H M τ C χ i k a R.val) ≤ _ at hh
    rw [Nat.dist_eq_sub_of_le hik.le]
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · apply div_le_div_of_nonneg_right _ hTr.le
      linarith
    · simpa only [Nat.dist_eq_sub_of_le hik.le] using hs
  · have hh:=hr L T H M τ C hT hTs (fun _ => a) χ hχ k i hki ha
    have he:(fun R:(xab B).powerset =>
        xca B L T H M τ C χ i k a R.val) =
        (fun R => xay B L T H M τ C
          (Function.update (fun _ => a) k R.val) χ k i):=by
      funext R
      exact xey _ _ _ _ _ _ _ _ _ _ _
    rw [he,Nat.dist_eq_sub_of_le_right hki.le]
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · apply div_le_div_of_nonneg_right _ hTr.le
      linarith
    · simpa only [Nat.dist_eq_sub_of_le_right hki.le] using hs
theorem xjt {B L T H M:ℕ} {τ C:ℝ}
    (χ:xah M → ℝ) (i k:Fin M) (a b:Finset ℕ)
    (hfar:T≤Nat.dist i.val k.val) :
    xca B L T H M τ C χ i k a b=0:=by
  rcases lt_trichotomy i k with hik | rfl | hki
  · rw [Nat.dist_eq_sub_of_le hik.le] at hfar
    exact xgT _ _ _ _ hik hfar
  · exact xdx _ _ _ _ _ _ _ _ _ _ _
  · rw [xfW]
    rw [Nat.dist_eq_sub_of_le_right hki.le] at hfar
    exact xgT _ _ _ _ hki hfar
theorem xil {M:ℕ} (i:Fin M) (T:ℕ) :
    (∑ k:Fin M,if k < i ∧ i.val-k.val < T then xae 24 (i.val-k.val) else 0) ≤
      Real.exp 24*(T:ℝ):=by
  let I:Finset (Fin M):=univ.filter (fun k => k < i ∧ i.val-k.val < T)
  have hinj:Set.InjOn (fun k:Fin M => i.val-k.val) I:=by
    intro k hk l hl he
    have hk' : k.val < i.val:=(mem_filter.mp hk).2.1
    have hl' : l.val < i.val:=(mem_filter.mp hl).2.1
    apply Fin.ext
    dsimp only at he
    omega
  have hsub:I.image (fun k => i.val-k.val) ⊆ Ioc 0 T:=by
    intro j hj
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hj
    have hk:=(mem_filter.mp hk).2
    have hik:k.val < i.val:=hk.1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  calc
    _ = ∑ k ∈ I,xae 24 (i.val-k.val):=(sum_filter _ _).symm
    _ = ∑ j ∈ I.image (fun k => i.val-k.val),xae 24 j:=(sum_image hinj).symm
    _ ≤ ∑ j ∈ Ioc 0 T,xae 24 j:=sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => zero_le_one.trans (xbC (by norm_num) j))
    _ ≤ _:=by
      simpa only [pow_one,Nat.cast_one,Nat.sub_self,pow_zero,one_mul,mul_one] using
        xeN (by norm_num:(0:ℝ)≤24) 1 T
theorem xgj {M:ℕ} (i:Fin M) (T:ℕ) :
    (∑ k:Fin M,if i ≠ k ∧ Nat.dist i.val k.val < T then
      xae 24 (Nat.dist i.val k.val) else 0)≤2*Real.exp 24*(T:ℝ):=by
  have he (k:Fin M) :
      (if i ≠ k ∧ Nat.dist i.val k.val < T then xae 24 (Nat.dist i.val k.val) else 0) =
      (if i < k ∧ k.val-i.val < T then xae 24 (k.val-i.val) else 0) +
      (if k < i ∧ i.val-k.val < T then xae 24 (i.val-k.val) else 0):=by
    rcases lt_trichotomy i k with h | rfl | h
    · simp [h,ne_of_lt h,not_lt_of_ge h.le,Nat.dist_eq_sub_of_le h.le]
    · simp
    · simp [h,Ne.symm (ne_of_lt h),not_lt_of_ge h.le,Nat.dist_eq_sub_of_le_right h.le]
  simp_rw [he]
  rw [sum_add_distrib]
  have hf:=xlD i T
  have hb:=xil i T
  linarith
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical
private theorem xlE {M:ℕ} (i:Fin M) (T:ℕ) :
    (∑ k:Fin M,if i < k ∧ k.val-i.val < T then (xae 24 (k.val-i.val))^2 else 0) ≤
      Real.exp 1200*(T:ℝ):=by
  let I:Finset (Fin M):=univ.filter (fun k => i < k ∧ k.val-i.val < T)
  have hinj:Set.InjOn (fun k:Fin M => k.val-i.val) I:=by
    intro k hk l hl he
    have hk' : i.val < k.val:=(mem_filter.mp hk).2.1
    have hl' : i.val < l.val:=(mem_filter.mp hl).2.1
    apply Fin.ext
    dsimp only at he
    omega
  have hsub:I.image (fun k => k.val-i.val) ⊆ Ioc 0 T:=by
    intro j hj
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hj
    have hk:=(mem_filter.mp hk).2
    have hik:i.val < k.val:=hk.1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  calc
    _ = ∑ k ∈ I,(xae 24 (k.val-i.val))^2:=(sum_filter _ _).symm
    _ = ∑ j ∈ I.image (fun k => k.val-i.val),(xae 24 j)^2:=(sum_image (f:=fun j:ℕ => (xae 24 j)^2) hinj).symm
    _ ≤ ∑ j ∈ Ioc 0 T,(xae 24 j)^2:=sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => sq_nonneg _)
    _ ≤ _:=by
      convert! xeN (by norm_num:(0:ℝ)≤24) 2 T using 1
      norm_num
private theorem xim {M:ℕ} (i:Fin M) (T:ℕ) :
    (∑ k:Fin M,if k < i ∧ i.val-k.val < T then (xae 24 (i.val-k.val))^2 else 0) ≤
      Real.exp 1200*(T:ℝ):=by
  let I:Finset (Fin M):=univ.filter (fun k => k < i ∧ i.val-k.val < T)
  have hinj:Set.InjOn (fun k:Fin M => i.val-k.val) I:=by
    intro k hk l hl he
    have hk' : k.val < i.val:=(mem_filter.mp hk).2.1
    have hl' : l.val < i.val:=(mem_filter.mp hl).2.1
    apply Fin.ext
    dsimp only at he
    omega
  have hsub:I.image (fun k => i.val-k.val) ⊆ Ioc 0 T:=by
    intro j hj
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hj
    have hk:=(mem_filter.mp hk).2
    have hik:k.val < i.val:=hk.1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  calc
    _ = ∑ k ∈ I,(xae 24 (i.val-k.val))^2:=(sum_filter _ _).symm
    _ = ∑ j ∈ I.image (fun k => i.val-k.val),(xae 24 j)^2:=(sum_image (f:=fun j:ℕ => (xae 24 j)^2) hinj).symm
    _ ≤ ∑ j ∈ Ioc 0 T,(xae 24 j)^2:=sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => sq_nonneg _)
    _ ≤ _:=by
      convert! xeN (by norm_num:(0:ℝ)≤24) 2 T using 1
      norm_num
theorem xkD {M:ℕ} (i:Fin M) (T:ℕ) :
    (∑ k:Fin M,if i ≠ k ∧ Nat.dist i.val k.val < T then
      (xae 24 (Nat.dist i.val k.val))^2 else 0)≤2*Real.exp 1200*(T:ℝ):=by
  have he (k:Fin M) :
      (if i ≠ k ∧ Nat.dist i.val k.val < T then (xae 24 (Nat.dist i.val k.val))^2 else 0) =
      (if i < k ∧ k.val-i.val < T then (xae 24 (k.val-i.val))^2 else 0) +
      (if k < i ∧ i.val-k.val < T then (xae 24 (i.val-k.val))^2 else 0):=by
    rcases lt_trichotomy i k with h | rfl | h
    · simp [h,ne_of_lt h,not_lt_of_ge h.le,Nat.dist_eq_sub_of_le h.le]
    · simp
    · simp [h,Ne.symm (ne_of_lt h),not_lt_of_ge h.le,Nat.dist_eq_sub_of_le_right h.le]
  simp_rw [he]
  rw [sum_add_distrib]
  have hf:=xlE i T
  have hb:=xim i T
  linarith
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xqg {j:ℕ} (hj:0 < j) :
    (j:ℝ)/j.totient≤xae 24 j:=by
  have hjr:(0:ℝ) < j:=by exact_mod_cast hj
  have hp (p:ℕ) (h:p ∈ j.primeFactors):(2:ℝ)≤p:=by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
  have hfactor (p:ℕ) (h:p ∈ j.primeFactors):0 < 1-1/(p:ℝ):=by
    have hpp:=hp p h
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hprod:(0:ℝ) < ∏ p ∈ j.primeFactors,(1-1/(p:ℝ)):=prod_pos hfactor
  have he:(j:ℝ)/j.totient = ∏ p ∈ j.primeFactors,(1-1/(p:ℝ))⁻¹:=by
    rw [xhO,prod_inv_distrib]
    field_simp
  rw [he]
  apply Finset.prod_le_prod
  · intro p h
    exact inv_nonneg.mpr (hfactor p h).le
  · intro p h
    have hpp:=hp p h
    have hp0:(p:ℝ) ≠ 0:=by linarith
    have hp1:(0:ℝ) < p-1:=by linarith
    have heq:(1-1/(p:ℝ))⁻¹=p/(p-1):=by field_simp
    rw [heq]
    apply (div_le_iff₀ hp1).mpr
    have hh:(1+24/(p:ℝ))*(p-1)-(p:ℝ)=(23*p-24)/p:=by field_simp; ring
    have hnonneg:0≤(23*(p:ℝ)-24)/p:=div_nonneg (by linarith) (by linarith)
    linarith
theorem xoU
    (hMP:PI.xaM) {j:ℕ} (hj:0 < j) :
    singularSeries j≤xae 24 j:=
  (xhA hMP j).2.trans (xqg hj)
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical
noncomputable def xbR (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B L T H M:ℕ) (τ C:ℝ)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (D:(Fin 4 →₀ ℕ) → ℕ) (σ:ℝ)
    (i k:Fin M) (a b:(xab B).powerset):ℝ:=
  if i < k then
    if H < k.val-i.val ∧ k.val-i.val < T then
      xdU P m B L (k.val-i.val) τ C c D T σ a.val b.val else 0
  else if k < i then
    if H < i.val-k.val ∧ i.val-k.val < T then
      xdU P m B L (i.val-k.val) τ C c D T σ b.val a.val else 0
  else 0
theorem xep (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B L T H M:ℕ) (τ C:ℝ)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (D:(Fin 4 →₀ ℕ) → ℕ) (σ:ℝ)
    (i:Fin M) (a b:(xab B).powerset) :
    xbR P m B L T H M τ C c D σ i i a b=0:=by
  simp only [xbR,lt_self_iff_false,ite_false]
theorem xgg (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B L T H M:ℕ) (τ C:ℝ)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (D:(Fin 4 →₀ ℕ) → ℕ) (σ:ℝ)
    (i k:Fin M) (a b:(xab B).powerset) :
    xbR P m B L T H M τ C c D σ i k a b =
      xbR P m B L T H M τ C c D σ k i b a:=by
  rcases lt_trichotomy i k with h | rfl | h
  · simp only [xbR,h,not_lt_of_ge h.le,ite_true,ite_false]
  · rw [xep,xep]
  · simp only [xbR,h,not_lt_of_ge h.le,ite_true,ite_false]
theorem xkf
    (hMP:PI.xaM)
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ)
    (B L j:ℕ) (τ C:ℝ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D:(Fin 4 →₀ ℕ) → ℕ) {T η C₀ σ:ℝ}
    (hT:0 < T) (hη:0 < η) (hC₀:0≤C₀) (hlag:η*T≤j)
    (hbound : ∀ x y,|xbk P m B j c D T σ x y| ≤ C₀)
    (a b:Finset ℕ) :
    |xdU P m B L j τ C c D T σ a b| ≤
      (xax B L τ C*C₀/(η*T))*xae 24 j:=by
  have hjr:(0:ℝ) < j:=(mul_pos hη hT).trans_le hlag
  have hj:0 < j:=by exact_mod_cast hjr
  have hsf:0≤xae 24 j:=zero_le_one.trans (xbC (by norm_num) j)
  have he:singularSeries j/(j:ℝ)≤xae 24 j/(η*T):=
    (div_le_div_of_nonneg_right (xoU hMP hj) hjr.le).trans
      (div_le_div_of_nonneg_left hsf (mul_pos hη hT) hlag)
  calc
    _≤(xax B L τ C*(singularSeries j/(j:ℝ)))*C₀:=
      xke P m B L j τ C c D T σ C₀ (xhA hMP j).1 hbound a b
    _≤(xax B L τ C*(xae 24 j/(η*T)))*C₀:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (xcB ..)) hC₀
    _ = _:=by ring
theorem xkp
    (hMP:PI.xaM)
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ)
    (B L T H M:ℕ) (τ C:ℝ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D:(Fin 4 →₀ ℕ) → ℕ) {η C₀ σ:ℝ}
    (hT:0 < T) (hη:0 < η) (hC₀:0≤C₀) (hH:η*T≤H)
    (hbound : ∀ j:ℕ,H < j → j < T →
      ∀ x y,|xbk P m B j c D T σ x y| ≤ C₀)
    (i k:Fin M) (a b:(xab B).powerset) :
    |xbR P m B L T H M τ C c D σ i k a b| ≤
      if i ≠ k ∧ Nat.dist i.val k.val < T then
        (xax B L τ C*C₀/(η*T))*xae 24 (Nat.dist i.val k.val) else 0:=by
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hf (i k:Fin M) (hik:i < k) (a b:(xab B).powerset) :
      |xbR P m B L T H M τ C c D σ i k a b| ≤
      if i ≠ k ∧ Nat.dist i.val k.val < T then
        (xax B L τ C*C₀/(η*T))*xae 24 (Nat.dist i.val k.val) else 0:=by
    rw [xbR,if_pos hik,Nat.dist_eq_sub_of_le hik.le]
    by_cases ha:H < k.val-i.val ∧ k.val-i.val < T
    · rw [if_pos ha,if_pos ⟨ne_of_lt hik,ha.2⟩]
      apply xkf hMP P m B L _ τ C c D hTr hη hC₀ _ (hbound _ ha.1 ha.2)
      exact hH.trans (by exact_mod_cast ha.1.le)
    · rw [if_neg ha,abs_zero]
      split_ifs
      · exact mul_nonneg (div_nonneg (mul_nonneg (xcB ..) hC₀)
          (mul_pos hη hTr).le) (zero_le_one.trans (xbC (by norm_num) _))
      · exact le_rfl
  rcases lt_trichotomy i k with h | rfl | h
  · exact hf i k h a b
  · simp only [xep,ne_eq,not_true_eq_false,false_and,ite_false,abs_zero,le_refl]
  · rw [xgg,Nat.dist_comm i.val k.val]
    have hh:=hf k i h b a
    simpa only [ne_comm] using hh
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical PI
noncomputable def xaC {M:ℕ} (T:ℕ) (D:ℝ) (i k:Fin M):ℝ:=
  if i ≠ k ∧ Nat.dist i.val k.val < T then D/(T:ℝ)*xae 24 (Nat.dist i.val k.val) else 0
theorem xgQ {M:ℕ} (T:ℕ) {D:ℝ} (hD:0≤D) (i k:Fin M) :
    0≤xaC T D i k:=by
  unfold xaC
  split_ifs
  · exact mul_nonneg (div_nonneg hD (Nat.cast_nonneg _))
      (zero_le_one.trans (xbC (by norm_num) _))
  · exact le_rfl
theorem xgS {M T:ℕ} (hT:0 < T) {D:ℝ} (hD:0≤D) (i:Fin M) :
    (∑ k,xaC T D i k)≤2*D*Real.exp 24:=by
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have he (k:Fin M):xaC T D i k=D/(T:ℝ)*
      (if i ≠ k ∧ Nat.dist i.val k.val < T then xae 24 (Nat.dist i.val k.val) else 0):=by
    unfold xaC
    split_ifs <;> simp only [mul_zero]
  simp_rw [he]
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (xgj i T) (div_nonneg hD hTr.le)).trans_eq
    (by field_simp)
theorem xms {M T:ℕ} (hT:0 < T) {D:ℝ} (i:Fin M) :
    (∑ k,(xaC T D i k)^2)≤2*D^2*Real.exp 1200/(T:ℝ):=by
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have he (k:Fin M):(xaC T D i k)^2=(D/(T:ℝ))^2*
      (if i ≠ k ∧ Nat.dist i.val k.val < T then (xae 24 (Nat.dist i.val k.val))^2 else 0):=by
    unfold xaC
    split_ifs <;> simp only [mul_pow,mul_zero,zero_pow (by norm_num:(2:ℕ) ≠ 0)]
  simp_rw [he]
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (xkD i T) (sq_nonneg _)).trans_eq
    (by field_simp)
theorem xmr {M T:ℕ} {A:Type*} [Fintype A]
    (hT:0 < T) {D:ℝ} (hD:0≤D) (p:Fin M → A → ℝ)
    (hp : ∀ i a,0≤p i a) (hpone : ∀ i,∑ a,p i a=1)
    (K:Fin M → Fin M → A → A → ℝ)
    (hK : ∀ i k a b,|K i k a b| ≤ xaC T D i k) (i:Fin M) (a:A) :
    |xat p K i a| ≤ 2*D*Real.exp 24:=by
  have he (k:Fin M) :
      |xaa (p k) (fun b => K i k a b)| ≤ xaC T D i k:=
    (xlg (p k) _ (hp k)).trans
      ((xbd (p k) (hp k) (hK i k a)).trans_eq
        (xcJ (p k) (hpone k) _))
  calc
    _ ≤ ∑ k : {k:Fin M // k ≠ i},|xaa (p k) (fun b => K i k a b)|:=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : {k:Fin M // k ≠ i},xaC T D i k:=sum_le_sum (fun k _ => he k)
    _ = ∑ k:Fin M,xaC T D i k:=by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
      simp only [xaC,ne_eq,not_true_eq_false,false_and,ite_false,zero_add]
    _ ≤ _:=xgS hT hD i
theorem xgR {M T:ℕ} {A:Type*} [Fintype A]
    (hT:0 < T) {D:ℝ} (hD:0≤D) (p:Fin M → A → ℝ)
    (hp : ∀ i a,0≤p i a) (hpone : ∀ i,∑ a,p i a=1)
    (K:Fin M → Fin M → A → A → ℝ)
    (hK : ∀ i k a b,|K i k a b| ≤ xaC T D i k) (i:Fin M) :
    xap p K i≤2*D^2*Real.exp 1200/(T:ℝ):=by
  have he (k:Fin M) (a:A) :
      xaa (p k) (fun b => (K i k a b)^2)≤(xaC T D i k)^2:=by
    apply (xbd (p k) (hp k) (fun b => ?_)).trans_eq
      (xcJ (p k) (hpone k) _)
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (xgQ T hD i k)).mpr (hK i k a b)
  have hr (a:A):(∑ k : {k:Fin M // k ≠ i},
      xaa (p k) (fun b => (K i k a b)^2))≤2*D^2*Real.exp 1200/(T:ℝ):=by
    calc
      _ ≤ ∑ k : {k:Fin M // k ≠ i},(xaC T D i k)^2:=sum_le_sum (fun k _ => he k a)
      _ = ∑ k:Fin M,(xaC T D i k)^2:=by
        rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
        simp only [xaC,ne_eq,not_true_eq_false,false_and,ite_false,zero_pow (by norm_num:(2:ℕ) ≠ 0),zero_add]
      _ ≤ _:=xms hT i
  exact (xbd (p i) (hp i) hr).trans_eq
    (xcJ (p i) (hpone i) _)
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
theorem xgh
    (hMP:PI.xaM)
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ)
    (B L T H M:ℕ) (τ C:ℝ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D:(Fin 4 →₀ ℕ) → ℕ) {η C₀ R σ:ℝ}
    (hT:0 < T) (hη:0 < η) (hC₀:0≤C₀)
    (hroot:xax B L τ C≤R) (hH:η*T≤H)
    (hbound : ∀ j:ℕ,H < j → j < T →
      ∀ x y,|xbk P m B j c D T σ x y| ≤ C₀)
    (i k:Fin M) (a b:(xab B).powerset) :
    |xbR P m B L T H M τ C c D σ i k a b| ≤
      xaC T (R*C₀/η) i k:=by
  apply (xkp hMP P m B L T H M τ C c D
    hT hη hC₀ hH hbound i k a b).trans
  unfold xaC
  split_ifs
  · have hden:0 ≤ η*(T:ℝ):=mul_nonneg hη.le (Nat.cast_nonneg _)
    have hs:0≤xae 24 (Nat.dist i.val k.val):=
      zero_le_one.trans (xbC (by norm_num) _)
    calc
      _≤(R*C₀/(η*T))*xae 24 (Nat.dist i.val k.val):=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hroot hC₀) hden) hs
      _ = _:=by ring
  · exact le_rfl
theorem xfJ : ∀ᶠ B:ℕ in atTop,
    0 < xag B ∧
    (xag B:ℝ)≤Real.exp ((1/10:ℝ)*B) ∧
    xag B≤xac B ∧
    (xag B:ℝ)≤(B:ℝ)^2 ∧
    Real.log (xag B)≤(B:ℝ)/10 ∧
    (B:ℝ)^(32/100:ℝ)/2≤xag B:=by
  filter_upwards [xhV,xcR,
    xfI 1,eventually_ge_atTop 1] with B hv hc hs hB
  have hs' : xag B≤B^2:=by simpa using hs
  have hcut:B^2≤xac B:=
    pow_le_pow_right₀ hB (by norm_num:2≤1000)
  refine ⟨hv.1,hv.2,hs'.trans hcut,by exact_mod_cast hs',?_,?_⟩
  · have hlog:=Real.log_le_log (by exact_mod_cast hv.1) hv.2
    rw [Real.log_exp] at hlog
    convert! hlog using 1
    ring
  · convert! hc.2.1 using 1
    norm_num
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter Classical
open scoped Topology
theorem xjr
    (hFord:PI.xaK)
    (hM:PI.xao) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (L T H M:ℕ) (τ C:ℝ),
      0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) →
      ∀ χ:xah M → ℝ,(∀ e,χ e≤1) →
      ∀ i:Fin M,∀ a ⊆ xab B,
      (∑ k:Fin M,xaa (xau B)
        (fun R => xca B L T H M τ C χ i k a R.val))≤K:=by
  obtain ⟨K,hK,hbound⟩:=xjq hFord hM
  refine ⟨2*K*Real.exp 24,by positivity,?_⟩
  filter_upwards [hbound] with B hbound
  intro L T H M τ C hT hTs χ hχ i a ha
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  calc
    _ ≤ ∑ k:Fin M,if i ≠ k ∧ Nat.dist i.val k.val < T then
        K/(T:ℝ)*xae 24 (Nat.dist i.val k.val) else 0:=by
      apply sum_le_sum
      intro k _
      by_cases hik:i=k
      · subst k
        simp only [xdx,xaa,mul_zero,sum_const_zero,
          ne_eq,not_true_eq_false,false_and,ite_false,le_refl]
      · by_cases hfar:T≤Nat.dist i.val k.val
        · simp only [xjt χ i k a _ hfar,xaa,
            mul_zero,sum_const_zero,not_lt.mpr hfar,and_false,ite_false,le_refl]
        · rw [if_pos ⟨hik,Nat.lt_of_not_ge hfar⟩]
          exact hbound L T H M τ C hT hTs χ hχ i k hik a ha
    _=K/(T:ℝ)*(∑ k:Fin M,if i ≠ k ∧ Nat.dist i.val k.val < T then
        xae 24 (Nat.dist i.val k.val) else 0):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      split_ifs <;> simp only [mul_zero]
    _≤K/(T:ℝ)*(2*Real.exp 24*T):=
      mul_le_mul_of_nonneg_left (xgj i T) (div_nonneg hK.le hTr.le)
    _ = _:=by field_simp
noncomputable def xbH (B L T H M:ℕ) (τ C:ℝ)
    (χ:xah M → ℝ) (i k:Fin M)
    (a b:(xab B).powerset):ℝ:=
  xca B L T H M τ C χ i k a.val b.val
theorem xgW (B L T H M:ℕ) (τ C:ℝ)
    (χ:xah M → ℝ)
    (S:Fin M → (xab B).powerset) (i k:Fin M) :
    xaw (xbH B L T H M τ C χ) S i k =
      xay B L T H M τ C (fun i => (S i).val) χ i k:=
  xjs B L T H M τ C χ (fun i => (S i).val) i k
theorem xmB
    (hFord:PI.xaK)
    (hM:PI.xao) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (L T H M:ℕ) (τ C:ℝ),
      0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) →
      ∀ χ:xah M → ℝ,(∀ e,0 ≤ χ e ∧ χ e≤1) →
      ∀ (i:Fin M) (a:(xab B).powerset),
      |xat (fun _:Fin M => xau B)
        (xbH B L T H M τ C χ) i a| ≤ K:=by
  obtain ⟨K,hK,hbound⟩:=xjr hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with B hbound
  intro L T H M τ C hT hTs χ hχ i a
  have hnn:0≤xat (fun _:Fin M => xau B)
      (xbH B L T H M τ C χ) i a:=by
    apply sum_nonneg
    intro j _
    apply xdY _ _ (xcY B)
    intro b
    exact xfV _ _ _ _ _ _ _ χ (fun e => (hχ e).1) _ _ _ _
  rw [abs_of_nonneg hnn]
  have he:xat (fun _:Fin M => xau B)
      (xbH B L T H M τ C χ) i a =
      ∑ k:Fin M,xaa (xau B)
        (fun R => xca B L T H M τ C χ i k a.val R.val):=by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    simp only [xdx,xaa,mul_zero,sum_const_zero,zero_add]
    rfl
  rw [he]
  exact hbound L T H M τ C hT hTs χ (fun e => (hχ e).2) i a.val (mem_powerset.mp a.property)
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical
open PI
theorem xgx {Ω:Type*} [Fintype Ω]
    (w f:Ω → ℝ) (hw : ∀ x,0≤w x) (hf : ∀ x,0≤f x)
    {t:ℝ} (ht:0 < t) :
    xam w (fun x => t < f x)≤xaa w f/t:=by
  unfold xam xaa
  rw [sum_div]
  apply sum_le_sum
  intro x _
  split_ifs with hx
  · have hh:1≤f x/t:=(le_div_iff₀ ht).mpr (by linarith)
    simpa only [mul_one,mul_div_assoc] using mul_le_mul_of_nonneg_left hh (hw x)
  · exact div_nonneg (mul_nonneg (hw x) (hf x)) ht.le
theorem xpq {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (p:ι → A → ℝ) (hp : ∀ i a,0≤p i a) (hpone : ∀ i,∑ a,p i a=1)
    (K:ι → ι → A → A → ℝ) (hdiag : ∀ i a,K i i a a=0)
    (i:ι) {C d:ℝ} (hgap:C < d)
    (hmean : ∀ a,|xat p K i a| ≤ C) :
    xam (xad p) (fun x => d < siteRowSum K i x) ≤
      xap p K i/(d-C)^2:=by
  have hden:0 < (d-C)^2:=sq_pos_of_pos (sub_pos.mpr hgap)
  let g:=fun x => siteRowSum K i x-xat p K i (x i)
  have hsub:xam (xad p) (fun x => d < siteRowSum K i x) ≤
      xam (xad p) (fun x => (d-C)^2 < (g x)^2):=by
    apply xes _ (xci p hp)
    intro x hx
    have hm:xat p K i (x i)≤C:=(le_abs_self _).trans (hmean _)
    have hg:d-C < g x:=by dsimp only [g]; linarith
    nlinarith [sub_pos.mpr hgap]
  refine hsub.trans ((xgx (xad p) (fun x => (g x)^2)
    (xci p hp) (fun _ => sq_nonneg _) hden).trans ?_)
  exact div_le_div_of_nonneg_right (xhE p hp hpone K hdiag i) hden.le
theorem xhB {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (p:ι → A → ℝ) (hp : ∀ i a,0≤p i a) (hpone : ∀ i,∑ a,p i a=1)
    (K:ι → ι → A → A → ℝ) (hdiag : ∀ i a,K i i a a=0)
    {C d q:ℝ} (hgap:C < d)
    (hmean : ∀ i a,|xat p K i a| ≤ C)
    (hsquare : ∀ i,xap p K i≤q) :
    xam (xad p) (fun x => ¬ ∀ i,siteRowSum K i x≤d) ≤
      (Fintype.card ι:ℝ)*q/(d-C)^2:=by
  have hden:0≤(d-C)^2:=sq_nonneg _
  have he:(fun x:ι → A => ¬ ∀ i,siteRowSum K i x≤d) =
      (fun x => ∃ i,d < siteRowSum K i x):=by funext x; simp only [not_forall,not_le]
  rw [he]
  calc
    _ ≤ ∑ i,xam (xad p) (fun x => d < siteRowSum K i x):=
      xgy _ (xci p hp) _
    _ ≤ ∑ _i:ι,q/(d-C)^2:=sum_le_sum (fun i _ =>
      (xpq p hp hpone K hdiag i hgap (hmean i)).trans
        (div_le_div_of_nonneg_right (hsquare i) hden))
    _ = _:=by simp only [sum_const,card_univ,nsmul_eq_mul]; ring
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical
open PI
theorem xlp {Ω:Type*} [Fintype Ω] (w:Ω → ℝ)
    (hw : ∀ x,0≤w x) (E F:Ω → Prop) :
    xam w (fun x => E x ∨ F x)≤xam w E+xam w F:=by
  unfold xam
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases he:E x <;> by_cases hf:F x <;> simp [he,hf,hw x]
noncomputable def xdK {ι A:Type*} [Fintype ι]
    (K:ι → ι → A → A → ℝ) (x:ι → A):ℝ:=
  ∑ i,∑ j,(K i j (x i) (x j))^2
theorem xpy {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (p:ι → A → ℝ) (hpone : ∀ i,∑ a,p i a=1)
    (K:ι → ι → A → A → ℝ) (hdiag : ∀ i a,K i i a a=0) :
    xaa (xad p) (xdK K) = ∑ i,xap p K i:=by
  unfold xdK
  rw [xcb]
  apply sum_congr rfl
  intro i _
  rw [xcb,xfB p hpone K hdiag i]
theorem xpx {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (p:ι → A → ℝ) (hp : ∀ i a,0≤p i a) (hpone : ∀ i,∑ a,p i a=1)
    (K:ι → ι → A → A → ℝ) (hdiag : ∀ i a,K i i a a=0)
    {q Q:ℝ} (hQ:0 < Q) (hsquare : ∀ i,xap p K i≤q) :
    xam (xad p) (fun x => Q < xdK K x) ≤
      (Fintype.card ι:ℝ)*q/Q:=by
  refine (xgx (xad p) (xdK K)
    (xci p hp) (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hQ).trans ?_
  rw [xpy p hpone K hdiag]
  exact div_le_div_of_nonneg_right
    ((sum_le_sum (fun i _ => hsquare i)).trans_eq (by simp)) hQ.le
def xef {ι A:Type*} [Fintype ι]
    (E H:ι → ι → A → A → ℝ) (d Q:ℝ) (x:ι → A):Prop:=
  (∀ i,siteRowSum H i x≤d) ∧ xdK E x≤Q
theorem xpa {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (p:ι → A → ℝ) (hp : ∀ i a,0≤p i a) (hpone : ∀ i,∑ a,p i a=1)
    (E H:ι → ι → A → A → ℝ)
    (hEdiag : ∀ i a,E i i a a=0) (hHdiag : ∀ i a,H i i a a=0)
    {C d q Q:ℝ} (hgap:C < d) (hQ:0 < Q)
    (hmean : ∀ i a,|xat p H i a| ≤ C)
    (hsquareH : ∀ i,xap p H i≤q)
    (hsquareE : ∀ i,xap p E i≤q) :
    xam (xad p) (fun x => ¬ xef E H d Q x) ≤
      (Fintype.card ι:ℝ)*q/(d-C)^2+(Fintype.card ι:ℝ)*q/Q:=by
  have he:(fun x => ¬ xef E H d Q x) =
      (fun x => (¬ ∀ i,siteRowSum H i x≤d) ∨ Q < xdK E x):=by
    funext x
    simp only [xef,not_and_or,not_le]
  rw [he]
  exact (xlp _ (xci p hp) _ _).trans
    (add_le_add (xhB p hp hpone H hHdiag hgap hmean hsquareH)
      (xpx p hp hpone E hEdiag hQ hsquareE))
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical PI
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
noncomputable def xaN (p:ι → A → ℝ) (J:Finset ι) (t:ι → A)
    (i:ι) (a:A):ℝ:=
  if i ∈ J then if a=t i then 1 else 0 else p i a
omit [Fintype ι] [Fintype A] in
theorem xfk (p:ι → A → ℝ) (hp : ∀ i a,0≤p i a)
    (J:Finset ι) (t:ι → A) : ∀ i a,0≤xaN p J t i a:=by
  intro i a
  unfold xaN
  split_ifs <;> first | positivity | exact hp i a
omit [Fintype ι] in
theorem xfl (p:ι → A → ℝ) (hpone : ∀ i,∑ a,p i a=1)
    (J:Finset ι) (t:ι → A) : ∀ i,∑ a,xaN p J t i a=1:=by
  intro i
  by_cases hi:i ∈ J <;> simp [xaN,hi,hpone]
theorem xlF (p:ι → A → ℝ) (hpone : ∀ i,∑ a,p i a=1)
    (J:Finset ι) (x:ι → A) :
    (∑ t,xad p t*xad (xaN p J t) x) =
      xad p x:=by
  simp only [xad,← prod_mul_distrib]
  unfold xaN
  rw [← Fintype.prod_sum (fun i a => p i a *
    (if i ∈ J then if x i=a then 1 else 0 else p i (x i)))]
  apply prod_congr rfl
  intro i _
  by_cases hi:i ∈ J
  · simp [hi]
  · simp [hi,← sum_mul,hpone]
omit [Fintype A] in
theorem xlH (p:ι → A → ℝ) (J:Finset ι) (t x:ι → A)
    (hx:xad (xaN p J t) x ≠ 0) :
    ∀ i ∈ J,x i=t i:=by
  intro i hi
  have hn:xaN p J t i (x i) ≠ 0:=
    (prod_ne_zero_iff.mp hx) i (mem_univ i)
  by_contra hne
  exact hn (by simp [xaN,hi,hne])
theorem xlG (p:ι → A → ℝ)
    (hpone : ∀ i,∑ a,p i a=1) (J:Finset ι)
    (F:(ι → A) → (ι → A) → ℝ)
    (hF : ∀ t x,(∀ i ∈ J,x i=t i) → F t x=F x x) :
    xaa (xad p) (fun x => F x x) =
      xaa (xad p) (fun t =>
        xaa (xad (xaN p J t)) (F t)):=by
  unfold xaa
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  symm
  calc
    _ = ∑ t,(xad p t*xad (xaN p J t) x)*F x x:=by
      apply sum_congr rfl
      intro t _
      by_cases hx:xad (xaN p J t) x=0
      · simp [hx]
      · rw [hF t x (xlH p J t x hx)]
        ring
    _ = _:=by rw [← sum_mul,xlF p hpone]
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical PI
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
noncomputable def xaH (J:Finset ι) (K:ι → ι → A → A → ℝ)
    (i j:ι) (a b:A):ℝ:=
  if i ∉ J ∧ j ∉ J then K i j a b else 0
omit [Fintype ι] [Fintype A] in
theorem xgZ (J:Finset ι) (K:ι → ι → A → A → ℝ)
    (hdiag : ∀ i a,K i i a a=0) : ∀ i a,xaH J K i i a a=0:=by
  intro i a
  simp [xaH,hdiag]
theorem xmI (p:ι → A → ℝ) (hp : ∀ i a,0≤p i a)
    (J:Finset ι) (t:ι → A) (H:ι → ι → A → A → ℝ)
    (hH : ∀ i j a b,0≤H i j a b) {C:ℝ} (hC:0≤C)
    (hmean : ∀ i a,|xat p H i a| ≤ C) :
    ∀ i a,|xat (xaN p J t) (xaH J H) i a| ≤ C:=by
  intro i a
  by_cases hi:i ∈ J
  · simpa [xat,xaH,hi,xaa] using hC
  · have hn:0≤xat (xaN p J t) (xaH J H) i a:=by
      apply sum_nonneg
      intro j _
      apply xdY _ _ (xfk p hp J t j)
      intro b
      unfold xaH
      split_ifs <;> first | exact hH i j a b | rfl
    rw [abs_of_nonneg hn]
    refine le_trans ?_ ((le_abs_self _).trans (hmean i a))
    apply sum_le_sum
    intro j _
    by_cases hj:(j:ι) ∈ J
    · simp only [xaH,hj,not_true_eq_false,and_false,ite_false]
      simp only [xaa,mul_zero,sum_const_zero]
      exact xdY _ _ (hp j) (fun b => hH i j a b)
    · simp only [xaa,xaN,xaH,hi,hj,
        not_false_eq_true,and_self,ite_true,ite_false]
      exact le_rfl
theorem xha (p:ι → A → ℝ) (hp : ∀ i a,0≤p i a)
    (J:Finset ι) (t:ι → A) (K:ι → ι → A → A → ℝ) (i:ι) :
    xap (xaN p J t) (xaH J K) i ≤
      xap p K i:=by
  by_cases hi:i ∈ J
  · simp only [xap,xaH,hi,not_true_eq_false,false_and,
      ite_false,zero_pow (by decide:2 ≠ 0),xaa,mul_zero,sum_const_zero]
    exact sum_nonneg fun a _ => mul_nonneg (hp i a) (sum_nonneg fun j _ =>
      sum_nonneg fun b _ => mul_nonneg (hp j b) (sq_nonneg _))
  · unfold xap
    have he:xaN p J t i=p i:=by
      funext a
      simp [xaN,hi]
    rw [he]
    apply xbd (p i) (hp i)
    intro a
    apply sum_le_sum
    intro j _
    by_cases hj:(j:ι) ∈ J
    · simp only [xaH,hj,not_true_eq_false,and_false,ite_false,
        zero_pow (by decide:2 ≠ 0),xaa,mul_zero,sum_const_zero]
      exact sum_nonneg fun b _ => mul_nonneg (hp j b) (sq_nonneg _)
    · simp only [xaa,xaN,xaH,hi,hj,
        not_false_eq_true,and_self,ite_true,ite_false]
      exact le_rfl
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical PI
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
noncomputable def xbL (p:ι → A → ℝ) (E:ι → ι → A → A → ℝ)
    (g h:ι → A → ℝ):ℝ:=
  xaa (xad p)
    (fun x => ∑ i,∑ j,E i j (x i) (x j)*g i (x i)*h j (x j))
noncomputable def xcZ (J:Finset ι) (g:ι → A → ℝ) (i:ι) (a:A):ℝ:=
  if i ∈ J then 0 else g i a
theorem xpj (p:ι → A → ℝ)
    (hpone : ∀ i,∑ a,p i a=1) (J:Finset ι) (t:ι → A)
    {i j:ι} (hi:i ∉ J) (hj:j ∉ J) (F:A → A → ℝ) :
    xaa (xad (xaN p J t)) (fun x => F (x i) (x j)) =
      xaa (xad p) (fun x => F (x i) (x j)):=by
  by_cases hij:i=j
  · subst j
    rw [xdJ _ (xfl p hpone J t) i (fun a => F a a),
      xdJ _ hpone i (fun a => F a a)]
    simp only [xaa,xaN,hi,ite_false]
  · rw [xfA _ (xfl p hpone J t) hij,
      xfA _ hpone hij]
    simp only [xaa,xaN,hi,hj,ite_false]
theorem xpv (p:ι → A → ℝ)
    (hpone : ∀ i,∑ a,p i a=1) (J:Finset ι) (t:ι → A)
    (E:ι → ι → A → A → ℝ) (g h:ι → A → ℝ) :
    xbL (xaN p J t) (xaH J E) g h =
      xbL p E (xcZ J g) (xcZ J h):=by
  unfold xbL
  rw [xcb,xcb]
  apply sum_congr rfl
  intro i _
  rw [xcb,xcb]
  apply sum_congr rfl
  intro j _
  by_cases hi:i ∈ J <;> by_cases hj:j ∈ J
  · simp [xaH,xcZ,hi,hj,xaa]
  · simp [xaH,xcZ,hi,hj,xaa]
  · simp [xaH,xcZ,hi,hj,xaa]
  · simp only [xaH,xcZ,hi,hj,not_false_eq_true,and_self,
      ite_true,ite_false]
    exact xpj p hpone J t hi hj (fun a b => E i j a b*g i a*h j b)
theorem xpw (p:ι → A → ℝ)
    (hpone : ∀ i,∑ a,p i a=1) (E:ι → ι → A → A → ℝ) (C:ℝ)
    (htest : ∀ g h:ι → A → ℝ,(∀ i a,|g i a| ≤ 1) → (∀ i a,|h i a| ≤ 1) →
      xbL p E g h≤C)
    (J:Finset ι) (t:ι → A) (g h:ι → A → ℝ)
    (hg : ∀ i a,|g i a| ≤ 1) (hh : ∀ i a,|h i a| ≤ 1) :
    xbL (xaN p J t) (xaH J E) g h≤C:=by
  rw [xpv p hpone J t E g h]
  apply htest
  · intro i a
    by_cases hi:i ∈ J <;> simp [xcZ,hi,hg]
  · intro i a
    by_cases hi:i ∈ J <;> simp [xcZ,hi,hh]
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical PI
noncomputable def xbG (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B L T H M:ℕ) (τ C w:ℝ)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (D:(Fin 4 →₀ ℕ) → ℕ) (σ:ℝ)
    (i k:Fin M) (a b:(xab B).powerset):ℝ:=
  xbH B L T H M τ C (xbw B T w σ) i k a b-
    xbR P m B L T H M τ C c D σ i k a b
end JD
end OAI

namespace OAI
namespace JD
open Finset PI
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
theorem xpk (p:ι → A → ℝ) (K J:ι → ι → A → A → ℝ)
    (i:ι) (a:A) :
    xat p (fun i j a b => K i j a b+J i j a b) i a =
      xat p K i a+xat p J i a:=by
  simp only [xat,xdk,sum_add_distrib]
theorem xpl (p:ι → A → ℝ) (hp : ∀ i a,0≤p i a)
    (K J:ι → ι → A → A → ℝ) (i:ι) :
    xap p (fun i j a b => K i j a b+J i j a b) i ≤
      2*xap p K i+2*xap p J i:=by
  unfold xap
  calc
    _≤xaa (p i) (fun a => ∑ j : {j:ι // j ≠ i},
        xaa (p j) (fun b => 2*(K i j a b)^2+2*(J i j a b)^2)):=by
      apply xbd (p i) (hp i)
      intro a
      apply sum_le_sum
      intro j _
      apply xbd (p j) (hp j)
      intro b
      nlinarith [sq_nonneg (K i j a b-J i j a b)]
    _ = _:=by
      simp only [xdk,xff,sum_add_distrib,← mul_sum]
theorem xpn (p:ι → A → ℝ) (hp : ∀ i a,0≤p i a)
    (K J:ι → ι → A → A → ℝ) (i:ι) :
    xap p (fun i j a b => K i j a b-J i j a b) i ≤
      2*xap p K i+2*xap p J i:=by
  unfold xap
  calc
    _≤xaa (p i) (fun a => ∑ j : {j:ι // j ≠ i},
        xaa (p j) (fun b => 2*(K i j a b)^2+2*(J i j a b)^2)):=by
      apply xbd (p i) (hp i)
      intro a
      apply sum_le_sum
      intro j _
      apply xbd (p j) (hp j)
      intro b
      nlinarith [sq_nonneg (K i j a b+J i j a b)]
    _ = _:=by
      simp only [xdk,xff,sum_add_distrib,← mul_sum]
end JD
end OAI

namespace OAI
namespace JD
open Finset PI
noncomputable def xdr {M:ℕ} {A:Type*}
    (K:Fin M → Fin M → A → A → ℝ) (T:ℕ) (D:ℝ)
    (i k:Fin M) (a b:A):ℝ:=K i k a b+xaC T D i k
theorem xhT {M T:ℕ} {A:Type*} {D:ℝ}
    (K J:Fin M → Fin M → A → A → ℝ)
    (hK : ∀ i k a b,0≤K i k a b)
    (hJ : ∀ i k a b,|J i k a b| ≤ xaC T D i k)
    (i k:Fin M) (a b:A) :
    |K i k a b-J i k a b| ≤ xdr K T D i k a b:=by
  exact (abs_sub _ _).trans (add_le_add
    (le_of_eq (abs_of_nonneg (hK i k a b))) (hJ i k a b))
theorem xhU {M T:ℕ} {A:Type*} [Fintype A]
    (hT:0 < T) {D C q:ℝ} (hD:0≤D)
    (p:Fin M → A → ℝ) (hp : ∀ i a,0≤p i a) (hpone : ∀ i,∑ a,p i a=1)
    (K J:Fin M → Fin M → A → A → ℝ)
    (hJ : ∀ i k a b,|J i k a b| ≤ xaC T D i k)
    (hrow : ∀ i a,|xat p K i a| ≤ C)
    (hquad : ∀ i,xap p K i≤q) :
    (∀ i a,|xat p (xdr K T D) i a| ≤ C+2*D*Real.exp 24) ∧
    (∀ i,xap p (xdr K T D) i≤q*2+4*D^2*Real.exp 1200/(T:ℝ)) ∧
    (∀ i,xap p (fun i k a b => K i k a b-J i k a b) i ≤
      q*2+4*D^2*Real.exp 1200/(T:ℝ)):=by
  let F:Fin M → Fin M → A → A → ℝ:=fun i k _ _ => xaC T D i k
  have hF (i k:Fin M) (a b:A) : |F i k a b| ≤ xaC T D i k:=by
    dsimp only [F]
    rw [abs_of_nonneg (xgQ T hD i k)]
  have hFsq (i:Fin M):=xgR hT hD p hp hpone F hF i
  have hJsq (i:Fin M):=xgR hT hD p hp hpone J hJ i
  refine ⟨?_,?_,?_⟩
  · intro i a
    change |xat p (fun i k a b => K i k a b+F i k a b) i a| ≤ _
    rw [xpk]
    exact (abs_add_le _ _).trans
      (add_le_add (hrow i a) (xmr hT hD p hp hpone F hF i a))
  · intro i
    change xap p (fun i k a b => K i k a b+F i k a b) i ≤ _
    have h:=(xpl p hp K F i).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hquad i) (by norm_num))
        (mul_le_mul_of_nonneg_left (hFsq i) (by norm_num)))
    convert! h using 1
    ring
  · intro i
    have h:=(xpn p hp K J i).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hquad i) (by norm_num))
        (mul_le_mul_of_nonneg_left (hJsq i) (by norm_num)))
    convert! h using 1
    ring
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
theorem xhW (C:ℝ) :
    ∀ᶠ B:ℕ in atTop,C/(xag B:ℝ)≤(B:ℝ)^(-(21/100:ℝ)):=by
  have ht:=(xmU (by norm_num:(21/100:ℝ) < 8/25)).const_mul C
  have ht' : Tendsto (fun B:ℕ => C*((B:ℝ)^(21/100:ℝ)/xag B))
      atTop (𝓝 0):=by simpa only [mul_zero] using ht
  filter_upwards [ht'.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 0] with B hb hB
  have hBp:(0:ℝ) < B:=by exact_mod_cast hB
  have hp:0 < (B:ℝ)^(21/100:ℝ):=Real.rpow_pos_of_pos hBp _
  rw [Real.rpow_neg hBp.le,← one_div]
  apply (le_div_iff₀ hp).mpr
  calc
    _=C*((B:ℝ)^(21/100:ℝ)/xag B):=by ring
    _≤1:=hb
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical PI
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
theorem xpm (p:ι → A → ℝ) (hp : ∀ i a,0≤p i a)
    (E F:ι → ι → A → A → ℝ)
    (hEF : ∀ i j a b,(E i j a b)^2≤(F i j a b)^2) (i:ι) :
    xap p E i≤xap p F i:=by
  apply xbd _ (hp i)
  intro a
  apply sum_le_sum
  intro j _
  exact xbd _ (hp j) (fun b => hEF i j a b)
theorem xoZ (p:ι → A → ℝ)
    (hp : ∀ i a,0≤p i a) (hpone : ∀ i,∑ a,p i a=1)
    (E:ι → ι → A → A → ℝ)
    (hsym : ∀ i j a b,E i j a b=E j i b a)
    (hdiag : ∀ i a,E i i a a=0)
    (g:ι → A → ℝ) (hg : ∀ i a,|g i a| ≤ 1) (C q:ℝ)
    (htest : ∀ h:ι → A → ℝ,(∀ i a,|h i a| ≤ 1) → xbL p E g h≤C)
    (hsquare : ∀ i,xap p E i≤q) :
    xaa (xad p) (xbK E g) ≤
      C+(Fintype.card ι:ℝ)*Real.sqrt q:=by
  let K:=fun i j a b => E j i b a*g j b
  have hKd : ∀ i a,K i i a a=0:=by intro i a; simp [K,hdiag]
  have hKsq : ∀ i,xap p K i≤q:=by
    intro i
    refine (xpm p hp K E ?_ i).trans (hsquare i)
    intro k j a b
    have hb : |K k j a b| ≤ |E k j a b|:=by
      simp only [K,abs_mul]
      calc
        _ ≤ |E j k b a| * 1:=mul_le_mul_of_nonneg_left (hg j b) (abs_nonneg _)
        _ = _:=by rw [mul_one,hsym j k b a]
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hb
  have hKt : ∀ h:ι → A → ℝ,(∀ i a,|h i a| ≤ 1) →
      xaa (xad p)
        (fun x => ∑ k,siteRowSum K k x*h k (x k))≤C:=by
    intro h hh
    convert! htest h hh using 1
    congr 1
    funext x
    simp only [siteRowSum,K,sum_mul]
    rw [sum_comm]
  have hb:=xpu p hp hpone K hKd C hKt
  change xaa (xad p) (xbK E g) ≤ _ at hb
  refine hb.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ _i:ι,Real.sqrt q:=sum_le_sum fun i _ => Real.sqrt_le_sqrt (hKsq i)
    _ = _:=by simp
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical PI
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype A] [DecidableEq A]
theorem xoW (hMC:xcp ι A)
    (p:ι → A → ℝ) (hp : ∀ i a,0≤p i a) (hpone : ∀ i,∑ a,p i a=1)
    (E H:ι → ι → A → A → ℝ)
    (hEsym : ∀ i j a b,E i j a b=E j i b a)
    (hHsym : ∀ i j a b,H i j a b=H j i b a)
    (hEdiag : ∀ i a,E i i a a=0) (hHdiag : ∀ i a,H i i a a=0)
    (hdom : ∀ i j a b,|E i j a b| ≤ H i j a b)
    (g:ι → A → ℝ) (hg : ∀ i a,|g i a| ≤ 1)
    {C q d Ctest L u a:ℝ} (hd:0 < d) (hgap:C < d)
    (hL:0≤L) (ha:0 < a)
    (hmean : ∀ i b,|xat p H i b| ≤ C)
    (hsquareH : ∀ i,xap p H i≤q)
    (hsquareE : ∀ i,xap p E i≤q)
    (htest : ∀ h:ι → A → ℝ,(∀ i b,|h i b| ≤ 1) → xbL p E g h≤Ctest)
    (hbad:(Fintype.card ι:ℝ)*q/(d-C)^2 < 1)
    (hbound:Ctest/Fintype.card ι+Real.sqrt q +
      L*((Fintype.card ι:ℝ)*q/(d-C)^2)≤u)
    (hcut:u+a < L) :
    xam (xad p)
      (fun x => (∀ i,siteRowSum H i x≤d) ∧
        u+a < xbK E g x/Fintype.card ι) ≤
      Real.exp (-(a^2*(Fintype.card ι:ℝ))/(8*d^2)):=by
  have hN:(0:ℝ) < Fintype.card ι:=by exact_mod_cast Fintype.card_pos
  let G:Finset (ι → A):=univ.filter (fun x => ∀ i,siteRowSum H i x≤d)
  have hGmem (x:ι → A):x ∈ G ↔ ∀ i,siteRowSum H i x≤d:=by simp [G]
  have hprob:=xhB p hp hpone H hHdiag hgap hmean hsquareH
  have hG:G.Nonempty:=by
    by_contra hne
    have hb (x:ι → A) : ¬ ∀ i,siteRowSum H i x≤d:=by
      intro hx
      exact hne ⟨x,(hGmem x).mpr hx⟩
    have he:xam (xad p)
        (fun x => ¬ ∀ i,siteRowSum H i x≤d)=1:=by
      simp only [xam,hb]
      exact xee p hpone
    rw [he] at hprob
    linarith
  have hresp:=xoZ p hp hpone E hEsym hEdiag g hg Ctest q htest hsquareE
  have hmeanZ:xaa (xad p)
      (fun x => xbK E g x/Fintype.card ι) +
      L*xam (xad p) (fun x => x ∉ G)≤u:=by
    rw [xgt]
    have hpg:xam (xad p) (fun x => x ∉ G) ≤
        (Fintype.card ι:ℝ)*q/(d-C)^2:=by
      simpa only [hGmem] using hprob
    have hr:=div_le_div_of_nonneg_right hresp hN.le
    rw [add_div,mul_div_cancel_left₀ _ hN.ne'] at hr
    exact (add_le_add hr (mul_le_mul_of_nonneg_left hpg hL)).trans hbound
  have hlip : ∀ x ∈ G,∀ y ∈ G,
      |xbK E g x/Fintype.card ι - xbK E g y/Fintype.card ι| ≤
        (4*d/Fintype.card ι)*hammingDist x y:=by
    intro x hx y hy
    rw [← sub_div,abs_div,abs_of_pos hN]
    have hh:=div_le_div_of_nonneg_right
      (xoX E H g hHsym hdom hg d x y
        ((hGmem x).mp hx) ((hGmem y).mp hy)) hN.le
    convert! hh using 1
    ring
  have hh:=xlR hMC p hp hpone G hG
    (fun x => xbK E g x/Fintype.card ι)
    (div_nonneg (by positivity) hN.le) hL ha
    (fun x => div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) hN.le) hlip hmeanZ hcut
  have hexp : -2*a^2/((Fintype.card ι:ℝ)*(4*d/Fintype.card ι)^2) =
      -(a^2*(Fintype.card ι:ℝ))/(8*d^2):=by
    field_simp
    ring
  simpa only [hGmem,hexp] using hh
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical PI
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
noncomputable def xdf (E:ι → ι → A → A → ℝ) {m:ℕ}
    (s:xbE (ι:=ι) m) (t:ι → A) (i:ι) (a:A):ℝ:=
  xbB (∑ r,E i (s.1 r) a (t (s.1 r))*cutSign (s.2 r))
omit [Fintype ι] [Fintype A] [DecidableEq ι] in
theorem xhu (E:ι → ι → A → A → ℝ) {m:ℕ}
    (s:xbE (ι:=ι) m) (t:ι → A) (i:ι) (a:A) :
    |xdf E s t i a| ≤ 1:=by simp [xdf]
omit [Fintype ι] [Fintype A] in
theorem xol (E:ι → ι → A → A → ℝ) {m:ℕ}
    (s:xbE (ι:=ι) m) (t x:ι → A)
    (ht : ∀ i ∈ univ.image s.1,x i=t i) :
    xdf E s t=xdf E s x:=by
  funext i a
  unfold xdf
  congr 1
  apply sum_congr rfl
  intro r _
  rw [ht (s.1 r) (mem_image.mpr ⟨r,mem_univ _,rfl⟩)]
omit [Fintype A] in
theorem xoY (E:ι → ι → A → A → ℝ)
    (g:ι → A → ℝ) (J:Finset ι) (x:ι → A) :
    xbK (xaH J E) g x =
      xdo (xaw E x) J (fun i => g i (x i)):=by
  have he:univ \ J=univ.filter (fun i => i ∉ J):=by ext i; simp
  simp only [xbK,xdo,he,sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases hj:j ∈ J
  · simp [xaH,hj]
  · simp only [xaH,hj,not_false_eq_true,and_true,ite_mul,zero_mul,xaw]
    simp only [ite_true]
omit [Fintype A] in
theorem xjY (E:ι → ι → A → A → ℝ) {m:ℕ}
    (s:xbE (ι:=ι) m) (x:ι → A) :
    xcG (xaw E x) s =
      xbK (xaH (univ.image s.1) E) (xdf E s x) x /
        Fintype.card ι:=by
  rw [xoY]
  rfl
omit [Fintype A] in
theorem xmJ (H:ι → ι → A → A → ℝ)
    (hH : ∀ i j a b,0≤H i j a b) (J:Finset ι) (x:ι → A) (i:ι) :
    siteRowSum (xaH J H) i x≤ siteRowSum H i x:=by
  apply sum_le_sum
  intro j _
  unfold xaH
  split_ifs <;> first | exact le_rfl | exact hH i j (x i) (x j)
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical PI
theorem xgw {Ω:Type*} [Fintype Ω]
    (w:Ω → ℝ) (P:Ω → Prop) :
    xam w P=xaa w (fun x => if P x then 1 else 0):=by
  unfold xam xaa
  apply sum_congr rfl
  intro x _
  by_cases hx:P x <;> simp [hx]
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype A] [DecidableEq A]
theorem xok (hMC:xcp ι A)
    (p:ι → A → ℝ) (hp : ∀ i a,0≤p i a) (hpone : ∀ i,∑ a,p i a=1)
    (E H:ι → ι → A → A → ℝ)
    (hEsym : ∀ i j a b,E i j a b=E j i b a)
    (hHsym : ∀ i j a b,H i j a b=H j i b a)
    (hEdiag : ∀ i a,E i i a a=0) (hHdiag : ∀ i a,H i i a a=0)
    (hdom : ∀ i j a b,|E i j a b| ≤ H i j a b)
    {C q d e L u a:ℝ} (hC:0≤C) (hd:0 < d) (hgap:C < d)
    (hL:0≤L) (ha:0 < a)
    (hmean : ∀ i b,|xat p H i b| ≤ C)
    (hsquareH : ∀ i,xap p H i≤q)
    (hsquareE : ∀ i,xap p E i≤q)
    (htest : ∀ g h:ι → A → ℝ,(∀ i b,|g i b| ≤ 1) → (∀ i b,|h i b| ≤ 1) →
      xbL p E g h≤(Fintype.card ι:ℝ)*e)
    (hbad:(Fintype.card ι:ℝ)*q/(d-C)^2 < 1)
    (hbound:e+Real.sqrt q+L*((Fintype.card ι:ℝ)*q/(d-C)^2)≤u)
    (hcut:u+a < L) {m:ℕ} (s:xbE (ι:=ι) m) :
    xam (xad p)
      (fun x => (∀ i,siteRowSum H i x≤d) ∧
        u+a < xcG (xaw E x) s) ≤
      Real.exp (-(a^2*(Fintype.card ι:ℝ))/(8*d^2)):=by
  let J:Finset ι:=univ.image s.1
  let R:=xaH J E
  let V:=xaH J H
  let Z:=fun t x => xbK R (xdf E s t) x/Fintype.card ι
  have hH : ∀ i j b c,0≤H i j b c:=fun i j b c => (abs_nonneg _).trans (hdom i j b c)
  have hR : ∀ i j b c,R i j b c=R j i c b:=by
    intro i j b c
    simp only [R,xaH]
    simp only [and_comm]
    rw [hEsym]
  have hV : ∀ i j b c,V i j b c=V j i c b:=by
    intro i j b c
    simp only [V,xaH]
    simp only [and_comm]
    rw [hHsym]
  have hRV : ∀ i j b c,|R i j b c| ≤ V i j b c:=by
    intro i j b c
    dsimp only [R,V,xaH]
    split_ifs <;> first | exact hdom i j b c | simp
  have htail (t:ι → A) :
      xam (xad (xaN p J t))
        (fun x => (∀ i,siteRowSum H i x≤d) ∧ u+a < Z t x) ≤
        Real.exp (-(a^2*(Fintype.card ι:ℝ))/(8*d^2)):=by
    have hn:(Fintype.card ι:ℝ) ≠ 0:=by exact_mod_cast Fintype.card_ne_zero
    have hh:=xoW hMC (xaN p J t)
      (xfk p hp J t) (xfl p hpone J t) R V hR hV
      (xgZ J E hEdiag) (xgZ J H hHdiag) hRV
      (xdf E s t) (xhu E s t) hd hgap hL ha
      (xmI p hp J t H hH hC hmean)
      (fun i => (xha p hp J t H i).trans (hsquareH i))
      (fun i => (xha p hp J t E i).trans (hsquareE i))
      (fun h hh => xpw p hpone E _ htest J t _ h
        (xhu E s t) hh) hbad
      (by simpa only [mul_div_cancel_left₀ _ hn] using hbound) hcut
    refine (xes _
      (xci _ (xfk p hp J t)) ?_).trans hh
    intro x hx
    exact ⟨fun i => (xmJ H hH J x i).trans (hx.1 i),hx.2⟩
  let F:(ι → A) → (ι → A) → ℝ:=fun t x =>
    if (∀ i,siteRowSum H i x≤d) ∧ u+a < Z t x then 1 else 0
  have hF : ∀ t x,(∀ i ∈ J,x i=t i) → F t x=F x x:=by
    intro t x hx
    have he:=xol E s t x hx
    simp only [F,Z,he]
  have hid:=xlG p hpone J F hF
  rw [xgw]
  have hz (x:ι → A):xcG (xaw E x) s=Z x x:=
    xjY E s x
  simp only [hz]
  change xaa (xad p) (fun x => F x x) ≤ _
  rw [hid]
  calc
    _≤xaa (xad p)
        (fun _ => Real.exp (-(a^2*(Fintype.card ι:ℝ))/(8*d^2))):=by
      apply xbd _ (xci p hp)
      intro t
      have hh:=htail t
      rw [xgw] at hh
      convert! hh using 1
      unfold xaa
      apply sum_congr rfl
      intro x _
      by_cases hx:(∀ i,siteRowSum H i x≤d) ∧ u+a < Z t x <;> simp [F,hx]
    _ = _:=xcJ _ (xee p hpone) _
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical PI
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype A] [DecidableEq A]
theorem xlv (hMC:xcp ι A)
    (p:ι → A → ℝ) (hp : ∀ i a,0≤p i a) (hpone : ∀ i,∑ a,p i a=1)
    (E H:ι → ι → A → A → ℝ)
    (hEsym : ∀ i j a b,E i j a b=E j i b a)
    (hHsym : ∀ i j a b,H i j a b=H j i b a)
    (hEdiag : ∀ i a,E i i a a=0) (hHdiag : ∀ i a,H i i a a=0)
    (hdom : ∀ i j a b,|E i j a b| ≤ H i j a b)
    {C q d Q e L u a:ℝ} (hC:0≤C) (hq:0≤q)
    (hd:0 < d) (hQ:0 < Q) (hgap:C < d) (hu:0≤u)
    (hL:0≤L) (ha:0 < a)
    (hmean : ∀ i b,|xat p H i b| ≤ C)
    (hsquareH : ∀ i,xap p H i≤q)
    (hsquareE : ∀ i,xap p E i≤q)
    (htest : ∀ g h:ι → A → ℝ,(∀ i b,|g i b| ≤ 1) → (∀ i b,|h i b| ≤ 1) →
      xbL p E g h≤(Fintype.card ι:ℝ)*e)
    (hbad:(Fintype.card ι:ℝ)*q/(d-C)^2 < 1)
    (hbound:e+Real.sqrt q+L*((Fintype.card ι:ℝ)*q/(d-C)^2)≤u)
    (hcut:u+a < L) (m:ℕ) (hm:0 < m) :
    xaa (xad p)
      (fun x => xav (xaw E x)) ≤
      u+a+xcg (ι:=ι) d Q m +
        Real.sqrt ((C^2+q)*((Fintype.card ι:ℝ)*q/(d-C)^2+
          (Fintype.card ι:ℝ)*q/Q +
          (((2*Fintype.card ι)^m:ℕ):ℝ)*
            Real.exp (-(a^2*(Fintype.card ι:ℝ))/(8*d^2)))):=by
  let G:=xef E H d Q
  have htail (s:xbE (ι:=ι) m) :
      xam (xad p)
        (fun x => G x ∧ u+a < xcG (xaw E x) s) ≤
        Real.exp (-(a^2*(Fintype.card ι:ℝ))/(8*d^2)):=by
    refine (xes _ (xci p hp) ?_).trans
      (xok hMC p hp hpone E H hEsym hHsym hEdiag hHdiag hdom
        hC hd hgap hL ha hmean hsquareH hsquareE htest hbad hbound hcut s)
    intro x hx
    exact ⟨hx.1.1,hx.2⟩
  have hsquare : ∀ i,(∑ j,xaa (xad p)
      (fun x => H i j (x i) (x j)^2))≤q:=by
    intro i
    rw [← xfB p hpone H hHdiag i]
    exact hsquareH i
  have hthreshold:0≤u+a+xcg (ι:=ι) d Q m:=by
    apply add_nonneg (add_nonneg hu ha.le)
    unfold xcg
    positivity
  have hb:=xpb p hp hpone E H G hdom hHdiag hEsym
    C q d Q (u+a) (Real.exp (-(a^2*(Fintype.card ι:ℝ))/(8*d^2))) m hm hq
    hmean hsquare hthreshold
    (fun x hx i => (sum_le_sum fun j _ => hdom i j (x i) (x j)).trans (hx.1 i))
    (fun _ hx => hx.2) htail
  refine hb.trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))
  apply mul_le_mul_of_nonneg_left _ (add_nonneg (sq_nonneg C) hq)
  exact add_le_add (xpa p hp hpone E H hEdiag hHdiag
    hgap hQ hmean hsquareH hsquareE) le_rfl
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
theorem xon {ι:Type*} [Fintype ι] [Nonempty ι]
    (d Q:ℝ) (m:ℕ) :
    xcg (ι:=ι) d Q m =
      2*Real.sqrt (Q/(m:ℝ))+2*m*d/Fintype.card ι:=by
  have hN:(0:ℝ) < Fintype.card ι:=by exact_mod_cast Fintype.card_pos
  have he:(Fintype.card ι:ℝ)*((Fintype.card ι:ℝ)/m*Q) =
      (Fintype.card ι:ℝ)^2*(Q/m):=by ring
  unfold xcg
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hN.le,add_div]
  field_simp
theorem xoo {ι:Type*} [Fintype ι] [Nonempty ι]
    {B c U K:ℝ} (hB:1≤B) (hc:0 < c) (hU:0≤U) (hK:0≤K)
    (hNlo:c*B^(0.32:ℝ)≤Fintype.card ι)
    (hNhi:(Fintype.card ι:ℝ)≤U*B^(0.32:ℝ))
    (m:ℕ) (hmlo:B^(0.14:ℝ) ≤ m) (hmhi:(m:ℝ)≤2*B^(0.14:ℝ)) :
    xcg (ι:=ι) (K*B^(0.07:ℝ))
      ((Fintype.card ι:ℝ)*B^(-0.20:ℝ)) m ≤
      2*Real.sqrt (U*(B^(0.12:ℝ)/B^(0.14:ℝ))) +
        (4*K/c)*(B^(0.21:ℝ)/B^(0.32:ℝ)):=by
  have hB0:0 < B:=lt_of_lt_of_le zero_lt_one hB
  have hm:(0:ℝ) < m:=(Real.rpow_pos_of_pos hB0 _).trans_le hmlo
  have hN:(0:ℝ) < Fintype.card ι:=by exact_mod_cast Fintype.card_pos
  rw [xon]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sqrt_le_sqrt
    calc
      _≤(U*B^(0.32:ℝ)*B^(-0.20:ℝ))/B^(0.14:ℝ):=by
        gcongr
      _ = _:=by
        rw [mul_assoc,← Real.rpow_add hB0]
        norm_num
        ring
  · calc
      _≤2*(2*B^(0.14:ℝ))*(K*B^(0.07:ℝ))/(c*B^(0.32:ℝ)):=by
        gcongr
      _ = _:=by
        have he:B^(0.14:ℝ)*B^(0.07:ℝ)=B^(0.21:ℝ):=by
          rw [← Real.rpow_add hB0]
          norm_num
        field_simp
        nlinarith [he]
theorem xou {N B C q K U:ℝ}
    (hB:0 < B) (hC:0≤C) (hq:0≤q) (hK:0 < K) (hN:0≤N)
    (hNhi:N≤U*B^(0.32:ℝ)) (hgap:2*C≤K*B^(0.07:ℝ)) :
    N*(q*B^(-0.21:ℝ))/(K*B^(0.07:ℝ)-C)^2 ≤
      (4*U*q/K^2)*(B^(0.11:ℝ)/B^(0.14:ℝ)):=by
  have hd:0 < K*B^(0.07:ℝ):=mul_pos hK (Real.rpow_pos_of_pos hB _)
  have hg:0 < K*B^(0.07:ℝ)-C:=by linarith
  have hUn:0≤U*B^(0.32:ℝ):=hN.trans hNhi
  have hs:(K*B^(0.07:ℝ))^2/4≤(K*B^(0.07:ℝ)-C)^2:=by nlinarith
  calc
    _≤(U*B^(0.32:ℝ))*(q*B^(-0.21:ℝ))/((K*B^(0.07:ℝ))^2/4):=by
      gcongr
    _ = _:=by
      have he:B^(0.32:ℝ)*B^(-0.21:ℝ)=B^(0.11:ℝ):=by
        rw [← Real.rpow_add hB]; norm_num
      have he2:(B^(0.07:ℝ))^2=B^(0.14:ℝ):=by
        rw [← Real.rpow_natCast,← Real.rpow_mul hB.le]; norm_num
      rw [mul_pow,he2]
      have hn:(U*B^(0.32:ℝ))*(q*B^(-0.21:ℝ))=U*q*B^(0.11:ℝ):=by
        calc
          _=U*q*(B^(0.32:ℝ)*B^(-0.21:ℝ)):=by ring
          _ = _:=by rw [he]
      rw [hn]
      field_simp
theorem xoA {N B q:ℝ} (hN:N ≠ 0) (hB:0 < B) :
    N*(q*B^(-0.21:ℝ))/(N*B^(-0.20:ℝ)) =
      q*(B^(0.20:ℝ)/B^(0.21:ℝ)):=by
  rw [Real.rpow_neg hB.le,Real.rpow_neg hB.le]
  field_simp
theorem xov (U K c:ℝ) :
    Tendsto (fun B:ℝ => 2*Real.sqrt (U*(B^(0.12:ℝ)/B^(0.14:ℝ)))+
      (4*K/c)*(B^(0.21:ℝ)/B^(0.32:ℝ))) atTop (𝓝 0):=by
  have h₁:=((xdn (a:=(0.12:ℝ)) (b:=(0.14:ℝ))
    (by norm_num)).const_mul U).sqrt.const_mul 2
  have h₂:=(xdn (a:=(0.21:ℝ)) (b:=(0.32:ℝ))
    (by norm_num)).const_mul (4*K/c)
  simpa using h₁.add h₂
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
theorem xoq {B c K a:ℝ} {N m:ℕ}
    (hB:1≤B) (hc:0 < c) (hK:0 < K) (hN:0 < N)
    (hNlo:c*B^(0.32:ℝ)≤N) (hNhi:(2:ℝ)*N≤B)
    (hm:(m:ℝ)≤2*B^(0.14:ℝ)) :
    (((2*N)^m:ℕ):ℝ)*Real.exp (-(a^2*(N:ℝ))/(8*(K*B^(0.07:ℝ))^2)) ≤
      Real.exp (2*(B^(0.14:ℝ)*Real.log B) -
        (a^2*c/(8*K^2))*B^(0.18:ℝ)):=by
  have hB0:0 < B:=zero_lt_one.trans_le hB
  have hn:(0:ℝ) < 2*N:=by exact_mod_cast (Nat.mul_pos (by omega) hN)
  have hlog:(m:ℝ)*Real.log (2*N)≤2*(B^(0.14:ℝ)*Real.log B):=by
    have hh:=mul_le_mul hm (Real.log_le_log hn hNhi)
      (Real.log_nonneg (by exact_mod_cast (show 1≤2*N by omega)))
      (by positivity:0≤2*B^(0.14:ℝ))
    convert! hh using 1
    ring
  have hquot:(a^2*c/(8*K^2))*B^(0.18:ℝ) ≤
      (a^2*(N:ℝ))/(8*(K*B^(0.07:ℝ))^2):=by
    calc
      _=(a^2*(c*B^(0.32:ℝ)))/(8*(K*B^(0.07:ℝ))^2):=by
        have he:(B^(0.07:ℝ))^2*B^(0.18:ℝ)=B^(0.32:ℝ):=by
          rw [← Real.rpow_natCast,← Real.rpow_mul hB0.le,← Real.rpow_add hB0]
          norm_num
        field_simp
        nlinarith [he]
      _ ≤ _:=div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hNlo (sq_nonneg a)) (by positivity)
  have he:(((2*N)^m:ℕ):ℝ)=Real.exp ((m:ℝ)*Real.log (2*N)):=by
    rw [Real.exp_nat_mul,Real.exp_log hn]
    push_cast
    rfl
  rw [he,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simpa only [sub_eq_add_neg,neg_div] using sub_le_sub hlog hquot
theorem xop {c K a:ℝ}
    (hc:0 < c) (hK:0 < K) (ha:0 < a) :
    Tendsto (fun B:ℝ => Real.exp (2*(B^(0.14:ℝ)*Real.log B) -
      (a^2*c/(8*K^2))*B^(0.18:ℝ))) atTop (𝓝 0):=by
  have hpos:0 < a^2*c/(8*K^2):=by positivity
  convert! xoB hpos 2 using 1
  norm_num
theorem xoz (U:ℝ) :
    ∀ᶠ B:ℝ in atTop,∀ N:ℕ,(N:ℝ)≤U*B^(0.32:ℝ) → (2:ℝ)*N≤B:=by
  have ht:Tendsto (fun B:ℝ => (2*U)*(B^(0.32:ℝ)/B^((1:ℝ)))) atTop (𝓝 0):=by
    simpa using (xdn (a:=(0.32:ℝ)) (b:=1)
      (by norm_num)).const_mul (2*U)
  have hh:=ht.eventually (eventually_lt_nhds (by norm_num:(0:ℝ) < 1))
  filter_upwards [hh,eventually_gt_atTop (0:ℝ)] with B hlim hB
  intro N hN
  rw [Real.rpow_one] at hlim
  have he:2*U*B^(0.32:ℝ) < B:=by
    rw [← mul_div_assoc] at hlim
    have h:=(div_lt_iff₀ hB).mp hlim
    simpa using h
  nlinarith
theorem xoy {B:ℝ} (hB:1≤B) :
    0 < ⌈B^(0.14:ℝ)⌉₊ ∧
      B^(0.14:ℝ)≤(⌈B^(0.14:ℝ)⌉₊ : ℝ) ∧
      (⌈B^(0.14:ℝ)⌉₊ : ℝ)≤2*B^(0.14:ℝ):=by
  have hp:0 < B^(0.14:ℝ):=Real.rpow_pos_of_pos (zero_lt_one.trans_le hB) _
  have hone:1≤B^(0.14:ℝ):=Real.one_le_rpow hB (by norm_num)
  exact ⟨Nat.ceil_pos.mpr hp,Nat.le_ceil _,by linarith [Nat.ceil_lt_add_one hp.le]⟩
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
noncomputable def xcN (U q K B:ℝ):ℝ:=
  (4*U*q/K^2)*(B^(0.11:ℝ)/B^(0.14:ℝ))
noncomputable def xeK (q B:ℝ):ℝ:=
  q*(B^(0.20:ℝ)/B^(0.21:ℝ))
noncomputable def xeI (c K a B:ℝ):ℝ:=
  Real.exp (2*(B^(0.14:ℝ)*Real.log B) - (a^2*c/(8*K^2))*B^(0.18:ℝ))
noncomputable def xeJ (C q c U K a B:ℝ):ℝ:=
  2*Real.sqrt (U*(B^(0.12:ℝ)/B^(0.14:ℝ))) +
    (4*K/c)*(B^(0.21:ℝ)/B^(0.32:ℝ)) +
    Real.sqrt ((C^2+q*B^(-0.21:ℝ))*(xcN U q K B +
      xeK q B+xeI c K a B))
theorem xfv (U q K:ℝ) :
    Tendsto (xcN U q K) atTop (𝓝 0):=by
  unfold xcN
  simpa only [mul_zero] using
    (xdn (a:=(0.11:ℝ)) (b:=(0.14:ℝ))
      (by norm_num)).const_mul (4*U*q/K^2)
theorem xos (q:ℝ) :
    Tendsto (xeK q) atTop (𝓝 0):=by
  unfold xeK
  simpa only [mul_zero] using
    (xdn (a:=(0.20:ℝ)) (b:=(0.21:ℝ))
      (by norm_num)).const_mul q
theorem xor (C q U:ℝ) {c K a:ℝ}
    (hc:0 < c) (hK:0 < K) (ha:0 < a) :
    Tendsto (xeJ C q c U K a) atTop (𝓝 0):=by
  unfold xeJ xeI
  have hq:Tendsto (fun B:ℝ => C^2+q*B^(-0.21:ℝ)) atTop (𝓝 (C^2)):=by
    simpa using tendsto_const_nhds.add
      ((tendsto_rpow_neg_atTop (by norm_num:(0:ℝ) < 0.21)).const_mul q)
  have hp:=((xfv U q K).add
    (xos q)).add (xop hc hK ha)
  have hs:=(hq.mul hp).sqrt
  simpa only [mul_zero,Real.sqrt_zero,add_zero,xeI] using
    (xov U K c).add hs
theorem xox (C q U L:ℝ) {K ε:ℝ}
    (hK:0 < K) (hε:0 < ε) :
    ∀ᶠ B:ℝ in atTop,1≤B ∧ 2*C≤K*B^(0.07:ℝ) ∧
      xcN U q K B < 1 ∧
      Real.sqrt (q*B^(-0.21:ℝ))+L*xcN U q K B ≤ ε:=by
  have hd:Tendsto (fun B:ℝ => K*B^(0.07:ℝ)) atTop atTop:=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop hK
  have hm:Tendsto (fun B:ℝ => Real.sqrt (q*B^(-0.21:ℝ))+
      L*xcN U q K B) atTop (𝓝 0):=by
    have hh:=((tendsto_rpow_neg_atTop (by norm_num:(0:ℝ) < 0.21)).const_mul q).sqrt
    simpa using hh.add ((xfv U q K).const_mul L)
  filter_upwards [eventually_ge_atTop (1:ℝ),hd.eventually_ge_atTop (2*C),
    (xfv U q K).eventually (eventually_lt_nhds (by norm_num:(0:ℝ) < 1)),
    hm.eventually (eventually_lt_nhds hε)] with B hB hd hb hm
  exact ⟨hB,hd,hb,hm.le⟩
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical PI
theorem xoH {ι A:Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype A] [DecidableEq A]
    (hMC:xcp ι A)
    (p:ι → A → ℝ) (hp : ∀ i b,0≤p i b) (hpone : ∀ i,∑ b,p i b=1)
    (E H:ι → ι → A → A → ℝ)
    (hEsym : ∀ i j b z,E i j b z=E j i z b)
    (hHsym : ∀ i j b z,H i j b z=H j i z b)
    (hEdiag : ∀ i b,E i i b b=0) (hHdiag : ∀ i b,H i i b b=0)
    (hdom : ∀ i j b z,|E i j b z| ≤ H i j b z)
    {B C q c U K e L u a:ℝ} (hB:1≤B) (hC:0≤C) (hq:0≤q)
    (hc:0 < c) (hU:0≤U) (hK:0 < K) (hu:0≤u) (hL:0≤L) (ha:0 < a)
    (hNlo:c*B^(0.32:ℝ)≤Fintype.card ι)
    (hNhi:(Fintype.card ι:ℝ)≤U*B^(0.32:ℝ))
    (hNsmall:(2:ℝ)*Fintype.card ι≤B)
    (hgap:2*C≤K*B^(0.07:ℝ))
    (hbad:xcN U q K B < 1)
    (hbound:e+Real.sqrt (q*B^(-0.21:ℝ))+L*xcN U q K B≤u)
    (hcut:u+a < L)
    (hmean : ∀ i b,|xat p H i b| ≤ C)
    (hsquareH : ∀ i,xap p H i≤q*B^(-0.21:ℝ))
    (hsquareE : ∀ i,xap p E i≤q*B^(-0.21:ℝ))
    (htest : ∀ g h:ι → A → ℝ,(∀ i b,|g i b| ≤ 1) → (∀ i b,|h i b| ≤ 1) →
      xbL p E g h≤(Fintype.card ι:ℝ)*e) :
    xaa (xad p) (fun x => xav (xaw E x)) ≤
      u+a+xeJ C q c U K a B:=by
  have hB0:0 < B:=zero_lt_one.trans_le hB
  have hN:(0:ℝ) < Fintype.card ι:=by exact_mod_cast Fintype.card_pos
  have hd:0 < K*B^(0.07:ℝ):=by positivity
  have hg:C < K*B^(0.07:ℝ):=by linarith
  have hb:=xou hB0 hC hq hK hN.le hNhi hgap
  change _≤xcN U q K B at hb
  have hq0:0≤q*B^(-0.21:ℝ):=by positivity
  have hm:=xoy hB
  have hs:=xlv hMC p hp hpone E H hEsym hHsym hEdiag hHdiag hdom
    hC hq0 hd (by positivity:0 < (Fintype.card ι:ℝ)*B^(-0.20:ℝ)) hg hu hL ha
    hmean hsquareH hsquareE htest (hb.trans_lt hbad)
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hL)).trans hbound) hcut
    ⌈B^(0.14:ℝ)⌉₊ hm.1
  have hsamp:=xoo hB hc hU hK.le hNlo hNhi
    ⌈B^(0.14:ℝ)⌉₊ hm.2.1 hm.2.2
  have hfamily:=xoq (a:=a) hB hc hK Fintype.card_pos
    hNlo hNsmall hm.2.2
  have hsquare:(Fintype.card ι:ℝ)*(q*B^(-0.21:ℝ))/
      ((Fintype.card ι:ℝ)*B^(-0.20:ℝ))=xeK q B:=
    xoA hN.ne' hB0
  have htail:=add_le_add (add_le_add hb hsquare.le) hfamily
  have hroot:=Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htail
    (add_nonneg (sq_nonneg C) hq0))
  unfold xeJ xeI
  linarith
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter Classical PI
open scoped Topology
theorem xom {C q c U e ε:ℝ}
    (hC:0≤C) (hq:0≤q) (hc:0 < c) (hU:0≤U)
    (he:0≤e) (hε:0 < ε) :
    ∀ᶠ B:ℝ in atTop,
    ∀ (ι A:Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype A] [DecidableEq A],
    xcp ι A →
    ∀ (p:ι → A → ℝ),(∀ i b,0≤p i b) → (∀ i,∑ b,p i b=1) →
    ∀ (E H:ι → ι → A → A → ℝ),
    (∀ i j b z,E i j b z=E j i z b) →
    (∀ i j b z,H i j b z=H j i z b) →
    (∀ i b,E i i b b=0) → (∀ i b,H i i b b=0) →
    (∀ i j b z,|E i j b z| ≤ H i j b z) →
    c*B^(0.32:ℝ)≤Fintype.card ι →
    (Fintype.card ι:ℝ)≤U*B^(0.32:ℝ) →
    (∀ i b,|xat p H i b| ≤ C) →
    (∀ i,xap p H i≤q*B^(-0.21:ℝ)) →
    (∀ i,xap p E i≤q*B^(-0.21:ℝ)) →
    (∀ g h:ι → A → ℝ,(∀ i b,|g i b| ≤ 1) → (∀ i b,|h i b| ≤ 1) →
      xbL p E g h≤(Fintype.card ι:ℝ)*e) →
    xaa (xad p) (fun x => xav (xaw E x))≤e+ε:=by
  let a:=ε/4
  let L:=e+ε+1
  have ha:0 < a:=by dsimp [a]; positivity
  have hL:0≤L:=by dsimp [L]; linarith
  have hp:=xox C q U L (K:=1) (by norm_num) ha
  have hr:=(xor C q U hc (K:=1) (by norm_num) ha).eventually
    (eventually_lt_nhds (half_pos hε))
  filter_upwards [hp,hr,xoz U] with B hparams herr hsmall
  intro ι A _ _ _ _ _ hMC p hp hpone E H hEsym hHsym hEd hHd hdom hNlo hNhi hm hsH hsE ht
  have hb:=xoH hMC p hp hpone E H hEsym hHsym hEd hHd hdom
    hparams.1 hC hq hc hU (K:=1) (by norm_num)
    (u:=e+a) (by linarith) hL ha hNlo hNhi (hsmall _ hNhi)
    hparams.2.1 hparams.2.2.1
    (by linarith [hparams.2.2.2])
    (by dsimp only [L,a]; linarith) hm hsH hsE ht
  dsimp only [a] at hb herr
  linarith
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter Classical PI
open scoped Topology
theorem xow {C q D c U e ε:ℝ}
    (hC:0≤C) (hq:0≤q) (hD:0≤D) (hc:0 < c) (hU:0≤U)
    (he:0≤e) (hε:0 < ε) :
    ∀ᶠ B:ℕ in atTop,∀ (M:ℕ) (A:Type*) [Fintype A] [DecidableEq A],
      0 < M → xcp (Fin M) A →
      ∀ (p:Fin M → A → ℝ),(∀ i a,0≤p i a) → (∀ i,∑ a,p i a=1) →
      ∀ (K J:Fin M → Fin M → A → A → ℝ),
      (∀ i j a b,K i j a b=K j i b a) → (∀ i j a b,J i j a b=J j i b a) →
      (∀ i a,K i i a a=0) → (∀ i a,J i i a a=0) →
      (∀ i j a b,0≤K i j a b) →
      (∀ i j a b,|J i j a b| ≤ xaC (xag B) D i j) →
      c*(B:ℝ)^(0.32:ℝ)≤M → (M:ℝ)≤U*(B:ℝ)^(0.32:ℝ) →
      (∀ i a,|xat p K i a| ≤ C) →
      (∀ i,xap p K i≤q*(B:ℝ)^(-0.21:ℝ)) →
      (∀ g h:Fin M → A → ℝ,(∀ i a,|g i a| ≤ 1) → (∀ i a,|h i a| ≤ 1) →
        xbL p (fun i j a b => K i j a b-J i j a b) g h≤(M:ℝ)*e) →
      xaa (xad p) (fun x =>
        xav (xaw (fun i j a b => K i j a b-J i j a b) x))≤e+ε:=by
  have hs:=(xom
    (show 0≤C+2*D*Real.exp 24 by positivity)
    (show 0≤2*q+1 by positivity) hc hU he hε)
  have hsNat:=tendsto_natCast_atTop_atTop.eventually hs
  filter_upwards [hsNat,xhW (4*D^2*Real.exp 1200),
    xcR] with B hs hsmall hT
  intro M A _ _ hM hMC p hp hpone K J hKsym hJsym hKd hJd hKpos hJbound hMlo hMhi hrow hquad htest
  have:NeZero M:=⟨hM.ne'⟩
  let E:=fun i j a b => K i j a b-J i j a b
  let H:=xdr K (xag B) D
  obtain ⟨hHrow,hHquad,hEquad⟩:=xhU hT.1 hD p hp hpone K J hJbound hrow hquad
  have hquadBound:q*(B:ℝ)^(-0.21:ℝ)*2+4*D^2*Real.exp 1200/(xag B:ℝ) ≤
      (2*q+1)*(B:ℝ)^(-0.21:ℝ):=by
    have hsmall' : 4*D^2*Real.exp 1200/(xag B:ℝ)≤(B:ℝ)^(-0.21:ℝ):=by
      convert! hsmall using 1
      norm_num
    nlinarith
  apply hs (Fin M) A hMC p hp hpone E H
  · intro i j a b
    dsimp only [E]
    rw [hKsym,hJsym]
  · intro i j a b
    simp only [H,xdr,hKsym i j a b,xaC,ne_comm,Nat.dist_comm]
  · intro i a
    simp only [E,hKd,hJd,sub_self]
  · intro i a
    simp only [H,xdr,hKd,xaC,ne_eq,not_true_eq_false,false_and,ite_false,add_zero]
  · exact xhT K J hKpos hJbound
  · simpa only [Fintype.card_fin] using hMlo
  · simpa only [Fintype.card_fin] using hMhi
  · exact hHrow
  · intro i
    exact (hHquad i).trans hquadBound
  · intro i
    exact (hEquad i).trans hquadBound
  · simpa only [Fintype.card_fin] using htest
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter Classical PI
open scoped Topology
theorem xkt
    (hFord:xaK) 
    (latentPrimeSiteKernel_row_square_mass : ∀ {L:ℕ} (hL:10000≤L) {η cap:ℝ} (hη:0 < η) (hcap:0 < cap),
    ∃ τ K:ℝ,0 < τ ∧ τ≤cap ∧ τ≤xbm ∧ 0 < K ∧
      ∀ᶠ B:ℕ in atTop,∀ (T H M:ℕ) (C:ℝ),
        0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) →
        T≤xac B → (T:ℝ)≤(B:ℝ)^2 →
        η*(B:ℝ)^(32/100:ℝ)≤H →
        ∀ (χ:xah M → ℝ),(∀ e,0 ≤ χ e ∧ χ e≤1) →
        ∀ i:Fin M,
          xap (fun _:Fin M => xau B)
            (xbH B L T H M τ C χ) i≤K*(B:ℝ)^(-(21/100:ℝ)))
    (counting_block_test : ∀ {L:ℕ} {τ η w δ:ℝ} (hL:0 < L) (hτ:0 < τ)
    (hη:0 < η) (hw:0 < w) (hδ:0 < δ),
    ∃ K:ℝ,0≤K ∧ ∃ P:MvPolynomial (Fin 4) ℝ,
      ∃ c:(Fin 4 →₀ ℕ) → ℕ → ℝ,
      (∀ d,c d 0=xaL (1/2) ∧ 0 < c d 0) ∧
      ∃ D m:(Fin 4 →₀ ℕ) → ℕ,(∀ d,0 < m d) ∧
      ∃ C₀:ℝ,0≤C₀ ∧ ∃ ε:ℕ → ℝ,(∀ B,0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M U V Q:ℕ),
        0≤C → 0 < T → T≤xag B → Real.log T≤(B:ℝ)/10 →
        (∏ p ∈ xab B,p)≤U → ⌊Real.exp (2*(B:ℝ))⌋₊ ≤ V →
        (∀ k ∈ xbA (xaZ B T) (xaS B T),
          ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊ ≤ U) →
        (∀ k ∈ xbA (xaZ B T) (xaS B T),
          ⌊(17/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/T)⌋₊ ≤ V) →
        0 < Q → (B:ℝ)^(2/5:ℝ)≤Q → T*Q≤B → η*T≤H → T≤M →
        ∀ σ:ℝ,|σ| ≤ 3 →
        (∀ j:ℕ,H < j → j < T →
          ∀ x y,|xbk P m B j c D T σ x y| ≤ C₀) ∧
        (∀ g h:Fin M → (xab B).powerset → ℝ,
          (∀ i a,|g i a| ≤ 1) → (∀ i a,|h i a| ≤ 1) →
          xbL (fun _:Fin M => xau B)
            (xbG P m B L T H M τ C w c D σ) g h ≤
            (M:ℝ)*(2*(ε B+K*Real.exp (-(1/10:ℝ)*C)+δ)*Real.exp 24)))
     (hM:xao)
    (hMP:xaM) {L:ℕ} {η cap:ℝ} (hL:10000≤L) (hη:0 < η) (hcap:0 < cap) :
    ∃ τ:ℝ,0 < τ ∧ τ≤cap ∧ τ≤xbm ∧
      ∀ w c₁ U₁ ε:ℝ,0 < w → 0 < c₁ → 0≤U₁ → 0 < ε →
      ∃ P:MvPolynomial (Fin 4) ℝ,∃ c:(Fin 4 →₀ ℕ) → ℕ → ℝ,
      (∀ d,c d 0=xaL (1/2) ∧ 0 < c d 0) ∧
      ∃ D m:(Fin 4 →₀ ℕ) → ℕ,(∀ d,0 < m d) ∧
      ∃ Cmin:ℝ,0≤Cmin ∧
      ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (H M U V Q:ℕ),
        Cmin≤C →
        (∏ p ∈ xab B,p)≤U → ⌊Real.exp (2*(B:ℝ))⌋₊ ≤ V →
        (∀ k ∈ xbA (xaZ B (xag B))
            (xaS B (xag B)),
          ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊ ≤ U) →
        (∀ k ∈ xbA (xaZ B (xag B))
            (xaS B (xag B)),
          ⌊(17/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/xag B)⌋₊ ≤ V) →
        0 < Q → (B:ℝ)^(2/5:ℝ)≤Q → xag B*Q≤B →
        η*xag B≤H → xag B≤M →
        c₁*(B:ℝ)^(0.32:ℝ)≤M → (M:ℝ)≤U₁*(B:ℝ)^(0.32:ℝ) →
        xcp (Fin M) (xab B).powerset →
        ∀ σ:ℝ,|σ| ≤ 3 →
        xaa (xad (fun _:Fin M => xau B))
          (fun x => xav (xaw
            (xbG P m B L (xag B) H M τ C w c D σ) x)) ≤ ε:=by
  obtain ⟨τ,q,hτ,hτcap,hτsmall,hq,hquad⟩:=
    latentPrimeSiteKernel_row_square_mass hL (show 0 < η/2 by positivity) hcap
  obtain ⟨R,hR,hroot⟩:=xew hM
  obtain ⟨J,hJ,hrow⟩:=xmB hFord hM
  refine ⟨τ,hτ,hτcap,hτsmall,?_⟩
  intro w c₁ U₁ ε hw hc₁ hU₁ hε
  let δ:=ε/(12*Real.exp 24)
  have hδ:0 < δ:=by dsimp [δ]; positivity
  obtain ⟨K,hK,P,c,hc,D,m,hm,C₀,hC₀,e,he0,he,hblock⟩:=
    counting_block_test (by omega:0 < L) hτ hη hw hδ
  let Cmin:=max 0 (10*Real.log ((K+1)/δ))
  have hCmin:0≤Cmin:=le_max_left _ _
  have htail : ∀ C:ℝ,Cmin≤C → K*Real.exp (-(1/10:ℝ)*C) ≤ δ:=by
    intro C hC
    have hh:10*Real.log ((K+1)/δ)≤C:=(le_max_right _ _).trans hC
    have hexp:=Real.exp_le_exp.mpr (show -(1/10:ℝ)*C ≤ -Real.log ((K+1)/δ) by linarith)
    calc
      _≤(K+1)*Real.exp (-(1/10:ℝ)*C):=by gcongr; linarith
      _≤(K+1)*Real.exp (-Real.log ((K+1)/δ)):=
        mul_le_mul_of_nonneg_left hexp (by linarith)
      _ = δ:=by
        rw [Real.exp_neg,Real.exp_log (by positivity:0 < (K+1)/δ)]
        field_simp
  have hsample:=xow hJ.le hq.le
    (show 0≤R*C₀/η by positivity) hc₁ hU₁ (show 0 ≤ ε/2 by positivity)
    (show 0 < ε/2 by positivity)
  refine ⟨P,c,hc,D,m,hm,Cmin,hCmin,?_⟩
  filter_upwards [hquad,hroot,hrow,hblock,hsample,xfJ,
    he.eventually (eventually_le_nhds hδ)] with B hquad hroot hrow hblock hsample hscale heB
  intro C H M U V Q hC hU hV hdyU hdyV hQ hcut hTQ hH hTM hMlo hMhi hMC σ hσ
  let T:=xag B
  have hT:0 < T:=hscale.1
  have hTs:(T:ℝ)≤Real.exp ((1/10:ℝ)*B):=hscale.2.1
  have hH' : (η/2)*(B:ℝ)^(32/100:ℝ)≤H:=by
    calc
      _ = η*((B:ℝ)^(32/100:ℝ)/2):=by ring
      _ ≤ η*(T:ℝ):=mul_le_mul_of_nonneg_left hscale.2.2.2.2.2 hη.le
      _ ≤ _:=hH
  have hMpos:0 < M:=hT.trans_le hTM
  have hχ:=xhn hw B T σ (M:=M)
  obtain ⟨hbound,htest⟩:=hblock C T H M U V Q (hCmin.trans hC) hT le_rfl
    hscale.2.2.2.2.1 hU hV hdyU hdyV hQ hcut hTQ hH hTM σ hσ
  have htestsmall:2*(e B+K*Real.exp (-(1/10:ℝ)*C)+δ)*Real.exp 24 ≤ ε/2:=by
    calc
      _≤2*(δ+δ+δ)*Real.exp 24:=by gcongr; exact htail C hC
      _ = _:=by dsimp [δ]; field_simp; ring
  have hs:=hsample M (xab B).powerset hMpos hMC
    (fun _:Fin M => xau B)
    (fun _ => xcY B) (fun _ => xgJ B)
    (xbH B L T H M τ C (xbw B T w σ))
    (xbR P m B L T H M τ C c D σ)
    (fun i j a b => xfW _ _ _ _ _ _ _ _ _ _ _ _)
    (xgg P m B L T H M τ C c D σ)
    (fun i a => xdx _ _ _ _ _ _ _ _ _ _ _)
    (fun i a => xep P m B L T H M τ C c D σ i a a)
    (fun i j a b => xfV _ _ _ _ _ _ _ _
      (fun e => (hχ e).1) _ _ _ _)
    (xgh hMP P m B L T H M τ C c D hT hη hC₀
      (hroot L τ C) hH hbound) hMlo hMhi
    (hrow L T H M τ C hT hTs _ hχ)
    (by simpa only [show -(21/100:ℝ)=(-0.21:ℝ) by norm_num] using
      hquad T H M C hT hTs hscale.2.2.1 hscale.2.2.2.1 hH' _ hχ)
    (fun g h hg hh => (htest g h hg hh).trans
      (mul_le_mul_of_nonneg_left htestsmall (Nat.cast_nonneg M)))
  change xaa _ (fun x => xav
    (xaw (xbG P m B L T H M τ C w c D σ) x)) ≤ ε/2+ε/2 at hs
  rw [add_halves] at hs
  exact hs
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical
theorem xmX (m B:ℕ)
    (K L:Fin (xai m B) → Fin (xai m B) → ℝ)
    (a b:Fin m) :
    xbv m B K a b-xbv m B L a b =
      xbv m B (fun i j => K i j-L i j) a b:=by
  simp only [xbv,xev,sum_sub_distrib,mul_sub]
theorem xlI (m B:ℕ) (t L U:ℝ) (S:Finset ℤ)
    (V W:ℤ → Fin (xai m B) → Fin (xai m B) → ℝ)
    (i j:Fin (xai m B)) :
    xaW m B t L U S V i j-xaW m B t L U S W i j =
      xaW m B t L U S (fun k i j => V k i j-W k i j) i j:=by
  unfold xaW
  rw [← mul_sub,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  split_ifs <;> ring
theorem xlL {m B:ℕ} (hm:0 < m) (hB:1≤B)
    {t L U D:ℝ} (ht:0 < t) (hLU:L≤U) (hD:0≤D)
    (S:Finset ℤ)
    (V:ℤ → Fin (xai m B) → Fin (xai m B) → ℝ)
    (hV : ∀ k ∈ S,∀ i j,|V k i j| ≤ D) (a b:Fin m) :
    |xbv m B (xaW m B t L U S V) a b| ≤
      xan m*(2*(((1+U-L)/t+1)*D)*(U-L+2)):=by
  have hBpos:0 < B:=by omega
  have hBr:(0:ℝ) < B:=by exact_mod_cast hBpos
  have hB1:(1:ℝ)≤B:=by exact_mod_cast hB
  have hwidth:0≤U-L+1:=by linarith
  have hoverlap:0≤(1+U-L)/t+1:=by
    apply add_nonneg _ zero_le_one
    exact div_nonneg (by linarith) ht.le
  have hM:0≤((1+U-L)/t+1)*D:=mul_nonneg hoverlap hD
  have hmesh:(B:ℝ)*xan (xai m B)≤1:=
    (xen hm hBpos).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num : -(1/10:ℝ)≤0))
  obtain ⟨hheight,hsupp⟩:=xgD hm hB ht hLU hD S V hV
  have hr:=(xgr (xdz hm hBpos) _ hBr hwidth hM hmesh hheight hsupp).1
  apply xhe hm hBpos _ _ a b
  intro i
  convert! hr i using 1
  ring
theorem xgE {m B:ℕ} (hm:0 < m) (hB:1≤B)
    {t L U D:ℝ} (ht:0 < t) (hLU:L≤U) (hD:0≤D)
    (S:Finset ℤ)
    (V W:ℤ → Fin (xai m B) → Fin (xai m B) → ℝ)
    (hV : ∀ k ∈ S,∀ i j,i ∈ xaO m B t L U k →
      j ∈ xaO m B t L U k → |V k i j-W k i j| ≤ D)
    (a b:Fin m) :
    |xbv m B (xaW m B t L U S V) a b-
      xbv m B (xaW m B t L U S W) a b| ≤
      xan m*(2*(((1+U-L)/t+1)*D)*(U-L+2)):=by
  let Z:=fun k i j => if i ∈ xaO m B t L U k ∧
    j ∈ xaO m B t L U k then V k i j-W k i j else 0
  have hZ : ∀ k ∈ S,∀ i j,|Z k i j| ≤ D:=by
    intro k hk i j
    by_cases hh:i ∈ xaO m B t L U k ∧ j ∈ xaO m B t L U k
    · simpa [Z,hh] using hV k hk i j hh.1 hh.2
    · simpa [Z,hh] using hD
  rw [xmX]
  have he:(fun i j => xaW m B t L U S V i j-
      xaW m B t L U S W i j)=xaW m B t L U S Z:=by
    funext i j
    rw [xlI]
    unfold xaW
    congr 1
    apply sum_congr rfl
    intro k _
    simp only [Z]
    split_ifs <;> rfl
  rw [he]
  exact xlL hm hB ht hLU hD S Z hZ a b
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical
theorem xgI {m B:ℕ} (hB:0 < B)
    {t L U:ℝ} {k:ℤ} {i:Fin (xai m B)}
    (hi:i ∈ xaO m B t L U k) :
    Real.exp ((B:ℝ)*xaI (xai m B) i)/Real.exp ((k:ℝ)*t)≤Real.exp U:=by
  have hBr:(0:ℝ) < B:=by exact_mod_cast hB
  have hh:=(le_div_iff₀ hBr).mp (mem_filter.mp hi).2.1
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  nlinarith
theorem xkM {m B:ℕ} (hB:0 < B)
    {t L U D M₁ M₂ β γ:ℝ} (hD:0≤D) (hM₁:0≤M₁) (hM₂:0≤M₂)
    (d:ℤ → ℝ) (w₁ w₂ w:ℝ → ℝ) {K:NNReal} (hw:LipschitzWith K w)
    (k:ℤ) (hd : |d k| ≤ D) (hw₁ : ∀ z,|w₁ z| ≤ M₁) (hw₂ : ∀ z,|w₂ z| ≤ M₂)
    (i j:Fin (xai m B))
    (hi:i ∈ xaO m B t L U k)
    (hj:j ∈ xaO m B t L U k) :
    |xbt m B t β d w₁ w₂ w k i j-
      xbt m B t γ d w₁ w₂ w k i j| ≤
      D*M₁*M₂*(K:ℝ)*Real.exp U*|β-γ|:=by
  let x:=Real.exp ((B:ℝ)*xaI (xai m B) i)/Real.exp ((k:ℝ)*t)
  let y:=Real.exp ((B:ℝ)*xaI (xai m B) j)/Real.exp ((k:ℝ)*t)
  have hx0:0 < x:=div_pos (Real.exp_pos _) (Real.exp_pos _)
  have hy0:0 < y:=div_pos (Real.exp_pos _) (Real.exp_pos _)
  have hx:x≤Real.exp U:=xgI hB hi
  have hy:y≤Real.exp U:=xgI hB hj
  have hxy : |x-y| ≤ Real.exp U:=abs_le.mpr ⟨by linarith,by linarith⟩
  have hl:=hw.dist_le_mul (β*x-β*y) (γ*x-γ*y)
  rw [Real.dist_eq,Real.dist_eq,show β*x-β*y-(γ*x-γ*y)=(β-γ)*(x-y) by ring,abs_mul] at hl
  have hl' : |w (β*x-β*y)-w (γ*x-γ*y)| ≤ (K:ℝ)*|β-γ| *Real.exp U:=
    by
      have hh:=hl.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy (abs_nonneg _)) K.coe_nonneg)
      simpa only [mul_assoc] using hh
  have hc : |d k*w₁ x*w₂ y| ≤ D*M₁*M₂:=by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hd (hw₁ x) (abs_nonneg _) hD) (hw₂ y) (abs_nonneg _) (mul_nonneg hD hM₁)
  change |d k*w₁ x*w₂ y*w (β*x-β*y)-d k*w₁ x*w₂ y*w (γ*x-γ*y)| ≤ _
  rw [← mul_sub,abs_mul]
  have hh:=mul_le_mul hc hl' (abs_nonneg _) (by positivity:0≤D*M₁*M₂)
  convert! hh using 1
  ring
theorem xlM {m B:ℕ}
    (hm:0 < m) (hB:1≤B)
    {t L U D M₁ M₂ β γ:ℝ} (ht:0 < t) (hLU:L≤U)
    (hD:0≤D) (hM₁:0≤M₁) (hM₂:0≤M₂)
    (S:Finset ℤ) (d:ℤ → ℝ) (w₁ w₂ w:ℝ → ℝ)
    {K:NNReal} (hw:LipschitzWith K w)
    (hd : ∀ k ∈ S,|d k| ≤ D) (hw₁ : ∀ z,|w₁ z| ≤ M₁) (hw₂ : ∀ z,|w₂ z| ≤ M₂)
    (a b:Fin m) :
    |xbv m B
        (xaW m B t L U S (xbt m B t β d w₁ w₂ w)) a b-
      xbv m B
        (xaW m B t L U S (xbt m B t γ d w₁ w₂ w)) a b| ≤
      (xan m*(2*(((1+U-L)/t+1)*(D*M₁*M₂*(K:ℝ)*Real.exp U))*(U-L+2)))*|β-γ|:=by
  have hh:=xgE hm hB ht hLU
    (show 0≤D*M₁*M₂*(K:ℝ)*Real.exp U*|β-γ| by positivity) S
    (xbt m B t β d w₁ w₂ w)
    (xbt m B t γ d w₁ w₂ w)
    (fun k hk i j hi hj => xkM (by omega)
      hD hM₁ hM₂ d w₁ w₂ w hw k (hd k hk) hw₁ hw₂ i j hi hj) a b
  convert! hh using 1
  ring
end JD
end OAI

namespace OAI
namespace JD
theorem xnA {T η x y:ℝ} (hT:0 < T) (hη:0 < η)
    (hx:η*T≤x) (hy:η*T≤y) :
    |T/x-T/y| ≤ |x-y|/(η^2*T):=by
  have hx0:0 < x:=(mul_pos hη hT).trans_le hx
  have hy0:0 < y:=(mul_pos hη hT).trans_le hy
  have hxy:η^2*T^2≤x*y:=by
    have hh:=mul_le_mul hx hy (mul_pos hη hT).le hx0.le
    nlinarith
  have he:T/x-T/y=T*(y-x)/(x*y):=by field_simp
  rw [he,abs_div,abs_mul,abs_of_pos hT,abs_of_pos (mul_pos hx0 hy0),abs_sub_comm y x]
  have hb:=div_le_div_of_nonneg_left (mul_nonneg hT.le (abs_nonneg (x-y)))
    (by positivity:0 < η^2*T^2) hxy
  refine hb.trans_eq ?_
  field_simp
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter Classical
open scoped Topology
noncomputable def xcC (P:MvPolynomial (Fin 4) ℝ)
    (d:Fin 4 →₀ ℕ) (m B j:ℕ) (c:ℕ → ℝ) (H:ℕ)
    (T t:ℝ) (S:Finset ℤ) (s r:ℤ → ℝ) (a b:Fin m):ℝ:=
  xbv m B
    (xaW m B t (Real.log (1/4)) (Real.log (17/4)) S
      (xbt m B t (T/j)
        (fun k => (r k*(P.coeff d*(s k)^(d 3)))*
          xbr c H B (Real.log (Real.exp ((k:ℝ)*t)/T)/B))
        (xbg (d 0)) (xbg (d 1)) (xbg (d 2)))) a b
theorem xqx (P:MvPolynomial (Fin 4) ℝ)
    (d:Fin 4 →₀ ℕ) (m B j:ℕ) (c:ℕ → ℝ) (H:ℕ)
    (T t:ℝ) (S:Finset ℤ) (s r:ℤ → ℝ) (x y:xab B → Bool) :
    xfF P d m B j c H T t S s r x y =
      ∑ a,∑ b,xcC P d m B j c H T t S s r a b*
        xcc m B a x*xcc m B b y:=rfl
theorem xqy
    (hM:PI.xao)
    (hMP:PI.xaM)
    (P:MvPolynomial (Fin 4) ℝ) (d:Fin 4 →₀ ℕ)
    {m:ℕ} (hm:0 < m) (c:ℕ → ℝ) (hc:c 0=xaL (1/2))
    (H:ℕ) {t η:ℝ} (ht:0 < t) (hη:0 < η) :
    ∃ C:ℝ,0≤C ∧ ∀ᶠ B:ℕ in atTop,∀ (j k:ℕ) (T:ℝ),
      0 < T → η*T≤j → η*T≤k → ∀ S:Finset ℤ,
      (∀ u ∈ S,(9/10:ℝ)*B≤Real.log (Real.exp ((u:ℝ)*t)/T)) →
      ∀ s:ℤ → ℝ,(∀ u ∈ S,|s u| ≤ 3) →
      ∀ r:ℤ → ℝ,(∀ u ∈ S,|r u| ≤ 1) → ∀ a b:Fin m,
      |xcC P d m B j c H T t S s r a b-
        xcC P d m B k c H T t S s r a b| ≤
        C*|(j:ℝ)-k|/T:=by
  obtain ⟨D,L,hD,_,hden⟩:=xfc hM hMP c hc
    (by norm_num:(0:ℝ) < 1/2) H
  obtain ⟨M₀,D₀,hM₀,_,hw₀,_,_⟩:=xcO (xbg (d 0))
  obtain ⟨M₁,D₁,hM₁,_,hw₁,_,_⟩:=xcO (xbg (d 1))
  obtain ⟨M₂,D₂,_,hD₂,_,hd₂,_⟩:=xcO (xbg (d 2))
  let K:NNReal:=⟨D₂,hD₂⟩
  have hLip:LipschitzWith K (xbg (d 2)):=by
    apply lipschitzWith_of_nnnorm_deriv_le (xbg (d 2)).differentiable
    intro x
    change ‖deriv (xbg (d 2)) x‖₊ ≤ K
    exact_mod_cast hd₂ x
  let R:=|P.coeff d| *(3:ℝ)^(d 3)*D
  let C₀:=xan m*(2*(((1+Real.log (17/4)-Real.log (1/4))/t+1)*
    (R*M₀*M₁*(K:ℝ)*Real.exp (Real.log (17/4))))*(Real.log (17/4)-Real.log (1/4)+2))
  have hlogs:Real.log (1/4)≤Real.log (17/4):=Real.log_le_log (by norm_num) (by norm_num)
  have hR:0≤R:=by positivity
  have hC₀:0≤C₀:=by
    have hh:0≤(1+Real.log (17/4)-Real.log (1/4))/t+1:=by
      apply add_nonneg _ zero_le_one
      exact div_nonneg (by linarith) ht.le
    have hw:0≤Real.log (17/4)-Real.log (1/4)+2:=by linarith
    dsimp only [C₀]
    exact mul_nonneg (xck hm).le
      (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hh (by positivity))) hw)
  refine ⟨C₀/η^2,by positivity,?_⟩
  filter_upwards [hden,eventually_ge_atTop 1] with B hd hB
  intro j k T hT hj hk S hlog s hs r hr a b
  have hcoeff : ∀ u ∈ S,|(r u*(P.coeff d*(s u)^(d 3)))*
      xbr c H B (Real.log (Real.exp ((u:ℝ)*t)/T)/B)| ≤ R:=by
    intro u hu
    have hden' : |xbr c H B (Real.log (Real.exp ((u:ℝ)*t)/T)/B)| ≤ D:=by
      apply hd.1
      apply (le_div_iff₀ (show (0:ℝ) < B by exact_mod_cast (Nat.zero_lt_of_lt hB))).mpr
      nlinarith [hlog u hu]
    rw [abs_mul,abs_mul,abs_mul,abs_pow]
    apply mul_le_mul _ hden' (abs_nonneg _) (by positivity)
    have hp:=mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (hs u hu) (d 3)) (abs_nonneg (P.coeff d))
    exact (mul_le_mul (hr u hu) hp (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))
      zero_le_one).trans_eq (one_mul _)
  have he:=xlM hm hB ht hlogs hR hM₀ hM₁
    S (fun u => (r u*(P.coeff d*(s u)^(d 3)))*
      xbr c H B (Real.log (Real.exp ((u:ℝ)*t)/T)/B))
    (xbg (d 0)) (xbg (d 1)) (xbg (d 2))
    (β:=T/j) (γ:=T/k) hLip hcoeff hw₀ hw₁ a b
  change |xcC P d m B j c H T t S s r a b-
    xcC P d m B k c H T t S s r a b| ≤ C₀*|T/j-T/k| at he
  have hb:=he.trans (mul_le_mul_of_nonneg_left (xnA hT hη hj hk) hC₀)
  convert! hb using 1
  field_simp
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical
theorem xkK (m B:ℕ) (t β:ℝ)
    (d e:ℤ → ℝ) (w₁ w₂ w:ℝ → ℝ) {D M₁ M₂ M₀:ℝ}
    (hD:0≤D) (hM₁:0≤M₁) (hM₂:0≤M₂)
    (k:ℤ) (hd : |d k-e k| ≤ D) (hw₁ : ∀ z,|w₁ z| ≤ M₁)
    (hw₂ : ∀ z,|w₂ z| ≤ M₂) (hw : ∀ z,|w z| ≤ M₀)
    (i j:Fin (xai m B)) :
    |xbt m B t β d w₁ w₂ w k i j-
      xbt m B t β e w₁ w₂ w k i j| ≤ D*M₁*M₂*M₀:=by
  let x:=Real.exp ((B:ℝ)*xaI (xai m B) i)/Real.exp ((k:ℝ)*t)
  let y:=Real.exp ((B:ℝ)*xaI (xai m B) j)/Real.exp ((k:ℝ)*t)
  change |d k*w₁ x*w₂ y*w (β*x-β*y)-e k*w₁ x*w₂ y*w (β*x-β*y)| ≤ _
  rw [show d k*w₁ x*w₂ y*w (β*x-β*y)-e k*w₁ x*w₂ y*w (β*x-β*y) =
    (d k-e k)*w₁ x*w₂ y*w (β*x-β*y) by ring]
  simp only [abs_mul]
  exact mul_le_mul (mul_le_mul (mul_le_mul hd (hw₁ x) (abs_nonneg _) hD)
    (hw₂ y) (abs_nonneg _) (mul_nonneg hD hM₁)) (hw _) (abs_nonneg _)
    (mul_nonneg (mul_nonneg hD hM₁) hM₂)
theorem xlK {m B:ℕ}
    (hm:0 < m) (hB:1≤B) {t L U β D M₁ M₂ M₀:ℝ}
    (ht:0 < t) (hLU:L≤U) (hD:0≤D) (hM₁:0≤M₁)
    (hM₂:0≤M₂) (hM₀:0≤M₀)
    (S:Finset ℤ) (d e:ℤ → ℝ) (w₁ w₂ w:ℝ → ℝ)
    (hd : ∀ k ∈ S,|d k-e k| ≤ D) (hw₁ : ∀ z,|w₁ z| ≤ M₁)
    (hw₂ : ∀ z,|w₂ z| ≤ M₂) (hw : ∀ z,|w z| ≤ M₀) (a b:Fin m) :
    |xbv m B
        (xaW m B t L U S (xbt m B t β d w₁ w₂ w)) a b-
      xbv m B
        (xaW m B t L U S (xbt m B t β e w₁ w₂ w)) a b| ≤
      xan m*(2*(((1+U-L)/t+1)*(D*M₁*M₂*M₀))*(U-L+2)):=by
  exact xgE hm hB ht hLU (by positivity) S _ _
    (fun k hk i j _ _ => xkK m B t β d e w₁ w₂ w
      hD hM₁ hM₂ k (hd k hk) hw₁ hw₂ hw i j) a b
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter Classical
open scoped Topology
theorem xqz
    (hM:PI.xao)
    (hMP:PI.xaM)
    (P:MvPolynomial (Fin 4) ℝ) (d:Fin 4 →₀ ℕ)
    {m:ℕ} (hm:0 < m) (c:ℕ → ℝ) (hc:c 0=xaL (1/2))
    (H:ℕ) {t:ℝ} (ht:0 < t) :
    ∃ C:ℝ,0≤C ∧ ∀ᶠ B:ℕ in atTop,∀ (j:ℕ) (T:ℝ) (S:Finset ℤ),
      (∀ u ∈ S,(9/10:ℝ)*B≤Real.log (Real.exp ((u:ℝ)*t)/T)) →
      ∀ s₁ s₂:ℤ → ℝ,(∀ u ∈ S,|s₁ u| ≤ 3) → (∀ u ∈ S,|s₂ u| ≤ 3) →
      ∀ r:ℤ → ℝ,(∀ u ∈ S,|r u| ≤ 1) → ∀ δ:ℝ,0 ≤ δ →
      (∀ u ∈ S,|s₁ u-s₂ u| ≤ δ) → ∀ a b:Fin m,
      |xcC P d m B j c H T t S s₁ r a b-
        xcC P d m B j c H T t S s₂ r a b| ≤ C*δ:=by
  obtain ⟨D,L,hD,_,hden⟩:=xfc hM hMP c hc
    (by norm_num:(0:ℝ) < 1/2) H
  obtain ⟨M₀,D₀,hM₀,_,hw₀,_,_⟩:=xcO (xbg (d 0))
  obtain ⟨M₁,D₁,hM₁,_,hw₁,_,_⟩:=xcO (xbg (d 1))
  obtain ⟨M₂,D₂,hM₂,_,hw₂,_,_⟩:=xcO (xbg (d 2))
  let R:=|P.coeff d| *(d 3:ℝ)*(3:ℝ)^(d 3-1)*D
  let C:=xan m*(2*(((1+Real.log (17/4)-Real.log (1/4))/t+1)*
    (R*M₀*M₁*M₂))*(Real.log (17/4)-Real.log (1/4)+2))
  have hR:0≤R:=by positivity
  have hlogs:Real.log (1/4)≤Real.log (17/4):=Real.log_le_log (by norm_num) (by norm_num)
  have hC:0≤C:=by
    have hh:0≤(1+Real.log (17/4)-Real.log (1/4))/t+1:=by
      apply add_nonneg _ zero_le_one
      exact div_nonneg (by linarith) ht.le
    have hw:0≤Real.log (17/4)-Real.log (1/4)+2:=by linarith
    dsimp only [C]
    exact mul_nonneg (xck hm).le
      (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hh (by positivity))) hw)
  refine ⟨C,hC,?_⟩
  filter_upwards [hden,eventually_ge_atTop 1] with B hd hB
  intro j T S hlog s₁ s₂ hs₁ hs₂ r hr δ hδ hdist a b
  have hcoeff : ∀ u ∈ S,
      |(r u*(P.coeff d*(s₁ u)^(d 3)))*xbr c H B (Real.log (Real.exp ((u:ℝ)*t)/T)/B)-
        (r u*(P.coeff d*(s₂ u)^(d 3)))*xbr c H B (Real.log (Real.exp ((u:ℝ)*t)/T)/B)| ≤ R*δ:=by
    intro u hu
    have hden' : |xbr c H B (Real.log (Real.exp ((u:ℝ)*t)/T)/B)| ≤ D:=by
      apply hd.1
      apply (le_div_iff₀ (show (0:ℝ) < B by exact_mod_cast (Nat.zero_lt_of_lt hB))).mpr
      nlinarith [hlog u hu]
    have hp : |(s₁ u)^(d 3)-(s₂ u)^(d 3)| ≤ δ*(d 3:ℝ)*(3:ℝ)^(d 3-1):=by
      refine (abs_pow_sub_pow_le (s₁ u) (s₂ u) (d 3)).trans ?_
      gcongr
      · exact hdist u hu
      · exact max_le (hs₁ u hu) (hs₂ u hu)
    rw [show (r u*(P.coeff d*(s₁ u)^(d 3)))*xbr c H B (Real.log (Real.exp ((u:ℝ)*t)/T)/B)-
        (r u*(P.coeff d*(s₂ u)^(d 3)))*xbr c H B (Real.log (Real.exp ((u:ℝ)*t)/T)/B) =
        r u*P.coeff d*((s₁ u)^(d 3)-(s₂ u)^(d 3))*
          xbr c H B (Real.log (Real.exp ((u:ℝ)*t)/T)/B) by ring]
    simp only [abs_mul]
    have hh:=mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_right (hr u hu) (abs_nonneg (P.coeff d))) hp
        (abs_nonneg _) (by positivity:0≤1*|P.coeff d|)) hden'
      (abs_nonneg _) (by positivity:0≤(1*|P.coeff d|)*(δ*(d 3:ℝ)*(3:ℝ)^(d 3-1)))
    convert! hh using 1
    dsimp [R]
    ring
  have hh:=xlK (β:=T/j) hm hB ht hlogs
    (mul_nonneg hR hδ) hM₀ hM₁ hM₂ S _ _ _ _ _ hcoeff hw₀ hw₁ hw₂ a b
  change |xcC P d m B j c H T t S s₁ r a b-
    xcC P d m B j c H T t S s₂ r a b| ≤ _ at hh
  convert! hh using 1
  dsimp [C]
  ring
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter Classical
open scoped Topology
noncomputable def xcy (P:MvPolynomial (Fin 4) ℝ)
    (d:Fin 4 →₀ ℕ) (m B j:ℕ) (c:ℕ → ℝ) (H:ℕ)
    (T σ:ℝ) (a b:Fin m):ℝ:=
  xcC P d m B j c H T (Real.log 2)
    (xbA (xaZ B T) (xaS B T))
    (fun _ => σ) (fun k => xby (Real.log (Real.exp ((k:ℝ)*Real.log 2)/T)/B)) a b
theorem xkl (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B j:ℕ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (H:(Fin 4 →₀ ℕ) → ℕ) (T σ:ℝ) (x y:xab B → Bool) :
    xbk P m B j c H T σ x y =
      ∑ d ∈ P.support,∑ a,∑ b,xcy P d (m d) B j (c d) (H d) T σ a b*
        xcc (m d) B a x*xcc (m d) B b y:=by
  unfold xbk xfE
  apply sum_congr rfl
  intro d _
  rw [xqx]
  rfl
theorem xkr
    (hM:PI.xao)
    (hMP:PI.xaM)
    (P:MvPolynomial (Fin 4) ℝ) (d:Fin 4 →₀ ℕ)
    {m:ℕ} (hm:0 < m) (c:ℕ → ℝ) (hc:c 0=xaL (1/2))
    (H:ℕ) {η:ℝ} (hη:0 < η) :
    ∃ C:ℝ,0≤C ∧ ∀ᶠ B:ℕ in atTop,∀ (j k:ℕ) (T σ σ' : ℝ),
      1≤T → Real.log T≤(B:ℝ)/10 → η*T≤j → η*T≤k →
      |σ| ≤ 3 → |σ'| ≤ 3 → ∀ a b:Fin m,
      |xcy P d m B j c H T σ a b-
        xcy P d m B k c H T σ' a b| ≤ C*(|(j:ℝ)-k|/T+|σ-σ'|):=by
  obtain ⟨C₁,hC₁,hLag⟩:=xqy hM hMP P d hm c hc H
    (Real.log_pos (by norm_num:(1:ℝ) < 2)) hη
  obtain ⟨C₂,hC₂,hAmp⟩:=xqz hM hMP P d hm c hc H
    (Real.log_pos (by norm_num:(1:ℝ) < 2))
  refine ⟨C₁+C₂,add_nonneg hC₁ hC₂,?_⟩
  filter_upwards [hLag,hAmp,eventually_ge_atTop 30] with B hLag hAmp hB
  intro j k T σ σ' hT hlog hj hk hσ hσ' a b
  let S:=xbA (xaZ B T) (xaS B T)
  let r:=fun u:ℤ => xby (Real.log (Real.exp ((u:ℝ)*Real.log 2)/T)/B)
  have hS : ∀ u ∈ S,(9/10:ℝ)*B≤Real.log (Real.exp ((u:ℝ)*Real.log 2)/T):=by
    intro u hu
    exact (((xgk hB hT hlog).2.1 u hu).2).1
  have hr : ∀ u ∈ S,|r u| ≤ 1:=by
    intro u _
    rw [abs_of_nonneg (xcj _).1]
    exact (xcj _).2
  have hl:=hLag j k T (lt_of_lt_of_le zero_lt_one hT) hj hk S hS (fun _ => σ)
    (fun _ _ => hσ) r hr a b
  have ha:=hAmp k T S hS (fun _ => σ) (fun _ => σ') (fun _ _ => hσ) (fun _ _ => hσ')
    r hr |σ-σ'| (abs_nonneg _) (fun _ _ => le_rfl) a b
  change |xcy P d m B j c H T σ a b-
    xcy P d m B k c H T σ a b| ≤ _ at hl
  change |xcy P d m B k c H T σ a b-
    xcy P d m B k c H T σ' a b| ≤ _ at ha
  have ht:=(abs_sub_le (xcy P d m B j c H T σ a b)
    (xcy P d m B k c H T σ a b)
    (xcy P d m B k c H T σ' a b)).trans (add_le_add hl ha)
  apply ht.trans
  rw [mul_div_assoc]
  have hnn:0 ≤ |(j:ℝ)-k|/T:=div_nonneg (abs_nonneg _) (by linarith)
  nlinarith [mul_nonneg hC₁ (abs_nonneg (σ-σ')),mul_nonneg hC₂ hnn]
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter Classical
open scoped Topology
theorem xkm
    (hM:PI.xao)
    (hMP:PI.xaM)
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d,0 < m d)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (hc : ∀ d,c d 0=xaL (1/2))
    (D:(Fin 4 →₀ ℕ) → ℕ) {η:ℝ} (hη:0 < η) :
    ∃ K:ℝ,0≤K ∧ ∀ᶠ B:ℕ in atTop,∀ (j:ℕ) (T σ σ' : ℝ),
      1≤T → Real.log T≤(B:ℝ)/10 → η*T≤j → |σ| ≤ 3 → |σ'| ≤ 3 →
      ∀ x y,|xbk P m B j c D T σ x y-
        xbk P m B j c D T σ' x y| ≤ K*|σ-σ'|:=by
  choose C hC hbound using fun d =>
    xkr hM hMP P d (hm d) (c d) (hc d) (D d) hη
  let K:=∑ d ∈ P.support,(m d:ℝ)^2*C d/(xan (m d))^2
  refine ⟨K,by dsimp [K]; exact sum_nonneg (fun d _ => div_nonneg (mul_nonneg (sq_nonneg _) (hC d)) (sq_nonneg _)),?_⟩
  filter_upwards [(eventually_all_finset P.support).mpr (fun d _ => hbound d)] with B hB
  intro j T σ σ' hT hlog hj hσ hσ' x y
  simp only [xkl,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ d ∈ P.support,(m d:ℝ)^2*C d/(xan (m d))^2*|σ-σ'|:=by
      apply sum_le_sum
      intro d hd
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ a:Fin (m d),∑ b:Fin (m d),C d*|σ-σ'|/(xan (m d))^2:=by
          apply sum_le_sum
          intro a _
          apply (abs_sum_le_sum_abs _ _).trans
          apply sum_le_sum
          intro b _
          have hmesh:=xck (hm d)
          have hCd:=hC d
          have hh:=hB d hd j j T σ σ' hT hlog hj hj hσ hσ' a b
          simp only [sub_self,abs_zero,zero_div,zero_add] at hh
          rw [← sub_mul,← sub_mul,abs_mul,abs_mul]
          have hx:=xda (hm d) a x
          have hy:=xda (hm d) b y
          rw [abs_of_nonneg hx.1,abs_of_nonneg hy.1]
          have hprod:=mul_le_mul
            (mul_le_mul hh hx.2 hx.1 (mul_nonneg (hC d) (abs_nonneg _)))
            hy.2 hy.1 (by positivity:0≤C d*|σ-σ'| *(1/xan (m d)))
          exact hprod.trans_eq (by ring)
        _ = _:=by simp; ring
    _=K*|σ-σ'|:=by rw [sum_mul]
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
theorem xkk
    (hM:PI.xao)
    (hMP:PI.xaM)
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d,0 < m d)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (hc : ∀ d,c d 0=xaL (1/2))
    (D:(Fin 4 →₀ ℕ) → ℕ) :
    ∃ K:ℝ,0≤K ∧ ∀ᶠ B:ℕ in atTop,∀ (j:ℕ) (T σ:ℝ),
      1≤T → Real.log T≤(B:ℝ)/10 → |σ| ≤ 3 →
      ∀ x y,|xbk P m B j c D T σ x y| ≤ K:=by
  obtain ⟨K,hK,hbound⟩:=xqv hM hMP P m hm c hc D
    (Real.log_pos (by norm_num:(1:ℝ) < 2))
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 30] with B hb hB
  intro j T σ hT hlog hσ x y
  let S:=xbA (xaZ B T) (xaS B T)
  have hS : ∀ k ∈ S,(9/10:ℝ)*B≤Real.log (Real.exp ((k:ℝ)*Real.log 2)/T):=by
    intro k hk
    exact (((xgk hB hT hlog).2.1 k hk).2).1
  let r:=fun k:ℤ => xby (Real.log (Real.exp ((k:ℝ)*Real.log 2)/T)/B)
  have hr : ∀ k ∈ S,|r k| ≤ 1:=by
    intro k _
    rw [abs_of_nonneg (xcj _).1]
    exact (xcj _).2
  exact hb j T S hS (fun _ => σ) (fun _ _ => hσ) r hr x y
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical
noncomputable def xdV (F:ℕ → ℝ)
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ)
    (B L j:ℕ) (τ C:ℝ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D:(Fin 4 →₀ ℕ) → ℕ) (T σ:ℝ) (S R:Finset ℕ):ℝ:=
  (xax B L τ C*(F j/(j:ℝ)))*
    xeQ B (fun x y => xbk P m B j c D T σ y x) S R
noncomputable def xfe (F:ℕ → ℝ)
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ)
    (B L T H M:ℕ) (τ C:ℝ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D:(Fin 4 →₀ ℕ) → ℕ) (σ:ℝ)
    (i k:Fin M) (a b:(xab B).powerset):ℝ:=
  if i < k then
    if H < k.val-i.val ∧ k.val-i.val < T then
      xdV F P m B L (k.val-i.val) τ C c D T σ a.val b.val else 0
  else if k < i then
    if H < i.val-k.val ∧ i.val-k.val < T then
      xdV F P m B L (i.val-k.val) τ C c D T σ b.val a.val else 0
  else 0
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical
theorem xgN {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K:ι → ι → ℝ) (s t:ι → Bool) :
    |xaT K (fun i => cutSign (s i)) (fun i => cutSign (t i))| ≤ xdm K:=
  le_sup' (fun st:(ι → Bool) × (ι → Bool) =>
    |xaT K (fun i => cutSign (st.1 i)) (fun i => cutSign (st.2 i))|) (mem_univ (s,t))
theorem xgO {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K L:ι → ι → ℝ) :
    xav (fun i k => K i k+L i k)≤xav K+xav L:=by
  unfold xav
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply xfn
  intro s t
  have he:xaT (fun i k => K i k+L i k) (fun i => cutSign (s i)) (fun i => cutSign (t i)) =
      xaT K (fun i => cutSign (s i)) (fun i => cutSign (t i))+
        xaT L (fun i => cutSign (s i)) (fun i => cutSign (t i)):=by
    simp [xaT,add_mul,sum_add_distrib]
  rw [he]
  exact (abs_add_le _ _).trans
    (add_le_add (xgN K s t) (xgN L s t))
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical
theorem xmn {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K J:ι → ι → ℝ) :
    |xav K-xav J| ≤ xaG (fun i k => K i k-J i k):=by
  have h₁:xav K≤xav (fun i k => K i k-J i k)+xav J:=by
    convert! xgO (fun i k => K i k-J i k) J using 1
    congr 1
    funext i k
    ring
  have h₂:xav J≤xav (fun i k => J i k-K i k)+xav K:=by
    convert! xgO (fun i k => J i k-K i k) K using 1
    congr 1
    funext i k
    ring
  have hb₁:=xex (fun i k => K i k-J i k)
  have hb₂:=xex (fun i k => J i k-K i k)
  have he:xaG (fun i k => J i k-K i k) =
      xaG (fun i k => K i k-J i k):=by
    simp only [xaG,abs_sub_comm]
  rw [he] at hb₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem xmh {M:ℕ} (hM:0 < M)
    (K:Fin M → Fin M → ℝ) {C:ℝ} (hentry : ∀ i k,|K i k| ≤ C) :
    xaG K≤(M:ℝ)*C:=by
  have hMr:(0:ℝ) < M:=by exact_mod_cast hM
  unfold xaG
  simp only [Fintype.card_fin]
  apply (div_le_iff₀ hMr).mpr
  exact (sum_le_sum (fun i _ => sum_le_sum (fun k _ => hentry i k))).trans_eq (by simp; ring)
theorem xmq {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K K' J J' : ι → ι → ℝ) {A B:ℝ}
    (hK:xaG (fun i k => K i k-K' i k)≤A)
    (hJ:xaG (fun i k => J i k-J' i k)≤B) :
    |xav (fun i k => K i k-J i k)-xav (fun i k => K' i k-J' i k)| ≤ A+B:=by
  apply (xmn _ _).trans
  apply le_trans _ (add_le_add hK hJ)
  unfold xaG
  rw [← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k _
  convert! abs_sub (K i k-K' i k) (J i k-J' i k) using 1
  congr 1
  ring
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter Classical
open scoped Topology
theorem xkq (F:ℕ → ℝ)
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ)
    (B L T H M:ℕ) (τ C:ℝ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D:(Fin 4 →₀ ℕ) → ℕ) {σ σ' K:ℝ} (hK:0≤K)
    (hkernel : ∀ j:ℕ,H < j → j < T → ∀ x y,
      |xbk P m B j c D T σ x y-xbk P m B j c D T σ' x y| ≤ K*|σ-σ'|)
    (i k:Fin M) (a b:(xab B).powerset) :
    |xfe F P m B L T H M τ C c D σ i k a b-
      xfe F P m B L T H M τ C c D σ' i k a b| ≤
      (∑ j ∈ range (T+1),|xax B L τ C*(F j/(j:ℝ))| *K)*|σ-σ'|:=by
  let V:=∑ j ∈ range (T+1),|xax B L τ C*(F j/(j:ℝ))| *K
  have hV:0≤V:=sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) hK)
  have hj (j:ℕ) (hH:H < j) (hT:j < T) (a b:Finset ℕ) :
      |xdV F P m B L j τ C c D T σ a b-
        xdV F P m B L j τ C c D T σ' a b| ≤ V*|σ-σ'|:=by
    unfold xdV xeQ
    rw [← mul_sub,abs_mul]
    apply (mul_le_mul_of_nonneg_left (hkernel j hH hT _ _) (abs_nonneg _)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact single_le_sum (s:=range (T+1))
      (f:=fun l => |xax B L τ C*(F l/(l:ℝ))| *K)
      (fun l _ => mul_nonneg (abs_nonneg _) hK) (mem_range.mpr (by omega))
  change _≤V*|σ-σ'|
  unfold xfe
  split_ifs with hik hh hki hh
  · exact hj _ hh.1 hh.2 _ _
  · simp only [sub_self,abs_zero]; positivity
  · exact hj _ hh.1 hh.2 _ _
  · simp only [sub_self,abs_zero]; positivity
  · simp only [sub_self,abs_zero]; positivity
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xbM {M:ℕ} (B T:ℕ) (e:xah M):ℝ:=
  xdw (xdt B) (xds T) e
theorem xeP {M:ℕ} (B T:ℕ) (e:xah M) :
    0≤xbM B T e:=by
  change 0≤xby _*xby _*xby _
  exact mul_nonneg (mul_nonneg xby.nonneg xby.nonneg) xby.nonneg
end JD
end OAI

namespace OAI
namespace JD
theorem xgf (δ s x:ℝ) :
    xcH δ s x=xbO 0 δ (x-s):=by
  have he:min (s+δ) (max s x)-s = min δ (max 0 (x-s)):=by
    rw [← min_sub_sub_right,← max_sub_sub_right]
    simp
  unfold xcH xbO
  rw [he]
  simp
theorem xko {δ:ℝ} (hδ:0 < δ) (s t x:ℝ) :
    |xcH δ s x-xcH δ t x| ≤ |s-t|/δ:=by
  rw [xgf,xgf]
  have he:=(xii (a:=0) hδ).dist_le_mul (x-s) (x-t)
  simp only [Real.dist_eq] at he
  change |xbO 0 δ (x-s)-xbO 0 δ (x-t)| ≤
    (1/(δ-0))*|(x-s)-(x-t)| at he
  simp only [sub_zero] at he
  have hs:(x-s)-(x-t) = -(s-t):=by ring
  simpa only [hs,abs_neg,one_div_mul_eq_div] using he
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xji {ι κ:Type*} [Fintype ι] [DecidableEq κ]
    (row col:ι → κ) (v:ι → ℝ) (i k:κ) :
    |xbo row col v i k| ≤ xbo row col (fun e => |v e|) i k:=by
  unfold xbo
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro e _
  split_ifs <;> simp_all
  exact abs_add_le _ _
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xfa {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xah M → ℝ) (e:xah M) :
    xaD B L τ C S χ e =
      xaD B L τ C S (fun _ => 1) e*χ e:=by
  rw [xdS,xdS]
  ring
theorem xjm {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ ψ:xah M → ℝ) (e:xah M) :
    |xaD B L τ C S χ e-xaD B L τ C S ψ e| =
      xaD B L τ C S (fun _ => 1) e*|χ e-ψ e|:=by
  rw [xfa B L τ C S χ e,
    xfa B L τ C S ψ e,← mul_sub,abs_mul,
    abs_of_nonneg (xem B L τ C S (fun _ => 1) (fun _ => zero_le_one) e)]
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter Classical
open scoped Topology
theorem xmw {B L T H M:ℕ} {τ C:ℝ}
    (S:Fin M → Finset ℕ) (χ:xah M → ℝ) (hχ : ∀ e,0 ≤ χ e) :
    xaG (xay B L T H M τ C S χ) =
      (2*∑ e:xaV B L T H M τ C S,
        xaD B L τ C S χ e.val)/(M:ℝ):=by
  unfold xaG
  simp only [abs_of_nonneg (xgV B L T H M τ C S χ hχ _ _),
    Fintype.card_fin]
  exact congrArg (fun x:ℝ => x/(M:ℝ)) (xeZ _ _ _)
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical
theorem xjj {ι κ:Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (row col:ι → κ) (v w:ι → ℝ) :
    xaG (fun i k => xbo row col v i k-xbo row col w i k) ≤
      (2*∑ e,|v e-w e|)/(Fintype.card κ:ℝ):=by
  unfold xaG
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp_rw [← xjl]
  exact (sum_le_sum (fun i _ => sum_le_sum (fun k _ =>
    xji row col _ i k))).trans_eq (xeZ row col _)
theorem xnt {B L T H M:ℕ} {τ C δ σ σ' : ℝ}
    (hδ:0 < δ) (S:Fin M → Finset ℕ) :
    xaG (fun i k =>
      xay B L T H M τ C S (xbw B T δ σ) i k-
      xay B L T H M τ C S (xbw B T δ σ') i k) ≤
    (|σ-σ'|/δ)*xaG
      (xay B L T H M τ C S (xbM B T)):=by
  let r:=|σ-σ'|/δ
  have hw (e:xah M) :
      |xaD B L τ C S (xbw B T δ σ) e-
        xaD B L τ C S (xbw B T δ σ') e| ≤
      r*xaD B L τ C S (xbM B T) e:=by
    rw [xjm]
    have hf : |xbw B T δ σ e-xbw B T δ σ' e| ≤
        xbM B T e*r:=by
      change |xbM B T e*xcH δ σ _-
        xbM B T e*xcH δ σ' _| ≤ _
      rw [← mul_sub,abs_mul,abs_of_nonneg (xeP B T e)]
      exact mul_le_mul_of_nonneg_left (xko hδ _ _ _)
        (xeP B T e)
    exact (mul_le_mul_of_nonneg_left hf
      (xem B L τ C S (fun _ => 1) (fun _ => zero_le_one) e)).trans_eq (by
        rw [xfa B L τ C S (xbM B T) e]
        ring)
  calc
    _≤(2*∑ e:xaV B L T H M τ C S,
        |xaD B L τ C S (xbw B T δ σ) e.val-
          xaD B L τ C S (xbw B T δ σ') e.val|)/(M:ℝ):=by
      unfold xay
      simpa only [Fintype.card_fin] using xjj
        (fun e:xaV B L T H M τ C S => e.val.1.1) (fun e => e.val.1.2)
        (fun e => xaD B L τ C S (xbw B T δ σ) e.val)
        (fun e => xaD B L τ C S (xbw B T δ σ') e.val)
    _≤(2*∑ e:xaV B L T H M τ C S,
        r*xaD B L τ C S (xbM B T) e.val)/(M:ℝ):=by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left (sum_le_sum (fun e _ => hw e.val)) (by norm_num)
    _ = _:=by
      rw [xmw S _ (xeP B T),← mul_sum]
      ring
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter Classical PI
open scoped Topology
noncomputable def xcD {B M:ℕ}
    (K:Fin M → Fin M → (xab B).powerset →
      (xab B).powerset → ℝ):ℝ:=
  xdM B (fun u => xav
    (xaw K (xbF B M (xbW B M u))))
theorem xhY {B M:ℕ} (hB:1 < B) (hM:M≤B^2)
    (K:Fin M → Fin M → (xab B).powerset →
      (xab B).powerset → ℝ) {C:ℝ} (hC:0≤C)
    (hcap : ∀ x,xav (xaw K x)≤C*(B:ℝ)^10) :
    |xcD K -
      xaa (xad (fun _:Fin M => xau B))
        (fun x => xav (xaw K x))| ≤ 2*C/(B:ℝ):=by
  have hh:=xia hB hM
    (fun p hp => (xiA (by omega) hM hp).1)
    (fun S => xav (xaw K (xbF B M S))) hC
    (fun S => by rw [abs_of_nonneg (xgP _)]; exact hcap _)
  simpa only [xcD,Equiv.apply_symm_apply] using hh
theorem xmD {B L T H M:ℕ} {τ C D:ℝ}
    (hB:1≤B) (hT:0 < T) (hM:0 < M) (hM2:M≤B^2) (hD:0≤D)
    (χ:xah M → ℝ)
    (hcap : ∀ S,(∑ i,∑ k,|xay B L T H M τ C S χ i k|) ≤
      2*(M:ℝ)^2*(B:ℝ)^2)
    (J:Fin M → Fin M → (xab B).powerset →
      (xab B).powerset → ℝ)
    (hJ : ∀ i k a b,|J i k a b| ≤ xaC T D i k)
    (x:Fin M → (xab B).powerset) :
    xav (xaw
      (fun i k a b => xbH B L T H M τ C χ i k a b-J i k a b) x) ≤
      (2+2*D*Real.exp 24)*(B:ℝ)^10:=by
  have hMr:(0:ℝ) < M:=by exact_mod_cast hM
  have hBr:(1:ℝ)≤B:=by exact_mod_cast hB
  have hM2r:(M:ℝ)≤(B:ℝ)^2:=by exact_mod_cast hM2
  have hlat:(∑ i,∑ k,
      |xaw (xbH B L T H M τ C χ) x i k|) ≤
      2*(M:ℝ)^2*(B:ℝ)^2:=by
    simpa only [xgW] using hcap (fun i => (x i).val)
  have hj:(∑ i,∑ k,|xaw J x i k|) ≤
      (M:ℝ)*(2*D*Real.exp 24):=by
    calc
      _ ≤ ∑ i:Fin M,∑ k:Fin M,xaC T D i k:=
        sum_le_sum (fun i _ => sum_le_sum (fun k _ => hJ i k (x i) (x k)))
      _ ≤ ∑ _i:Fin M,(2*D*Real.exp 24):=
        sum_le_sum (fun i _ => xgS hT hD i)
      _ = _:=by simp
  have hs:=(xmp
    (xaw (xbH B L T H M τ C χ) x)
    (xaw J x)).trans (add_le_add hlat hj)
  calc
    _≤(2*(M:ℝ)^2*(B:ℝ)^2+(M:ℝ)*(2*D*Real.exp 24))/(M:ℝ):=by
      apply (xex _).trans
      simpa only [xaG,Fintype.card_fin,xaw] using
        div_le_div_of_nonneg_right hs hMr.le
    _=2*(M:ℝ)*(B:ℝ)^2+2*D*Real.exp 24:=by field_simp
    _≤2*((B:ℝ)^2)*(B:ℝ)^2+2*D*Real.exp 24:=by gcongr
    _=2*(B:ℝ)^4+2*D*Real.exp 24:=by ring
    _≤2*(B:ℝ)^10+(2*D*Real.exp 24)*(B:ℝ)^10:=by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hBr (by norm_num:4≤10)) (by norm_num)
      · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hBr)
    _ = _:=by ring
theorem xmC {L:ℕ} (hL:1≤L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ≤xbm) {D:ℝ} (hD:0≤D) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ),0 < T → 0 < M → M≤B^2 →
      ∀ χ:xah M → ℝ,(∀ e,0 ≤ χ e ∧ χ e≤1) →
      ∀ J:Fin M → Fin M → (xab B).powerset →
        (xab B).powerset → ℝ,
      (∀ i k a b,|J i k a b| ≤ xaC T D i k) →
      |xcD
        (fun i k a b => xbH B L T H M τ C χ i k a b-J i k a b)-
        xaa (xad (fun _:Fin M => xau B))
          (fun x => xav (xaw
            (fun i k a b => xbH B L T H M τ C χ i k a b-J i k a b) x))| ≤
        2*(2+2*D*Real.exp 24)/(B:ℝ):=by
  filter_upwards [xfX hL hτ hτsmall,eventually_ge_atTop 2]
    with B hcap hB
  intro C T H M hT hM hM2 χ hχ J hJ
  apply xhY (by omega) hM2 _ (by positivity)
  exact xmD (by omega) hT hM hM2 hD χ
    (fun S => (hcap C T H M S χ hχ).1) J hJ
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical
theorem xkg (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B L T H M:ℕ) (τ C w:ℝ)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (D:(Fin 4 →₀ ℕ) → ℕ)
    {A K:ℝ} (_hA:0≤A) (hK:0≤K) (hw:0 < w) (hM:0 < M)
    (hcap : ∀ x:Fin M → (xab B).powerset,
      xaG (xay B L T H M τ C (fun i => (x i).val)
        (xbM B T))≤A)
    (hkernel : ∀ (j:ℕ) (s t:ℝ),H < j → j < T → |s| ≤ 3 → |t| ≤ 3 → ∀ x y,
      |xbk P m B j c D T s x y-xbk P m B j c D T t x y| ≤ K*|s-t|) :
    ∀ (s t:ℝ),|s| ≤ 3 → |t| ≤ 3 → ∀ x:Fin M → (xab B).powerset,
      |xav (xaw (xbG P m B L T H M τ C w c D s) x)-
        xav (xaw (xbG P m B L T H M τ C w c D t) x)| ≤
      (A/w+(M:ℝ)*(∑ j ∈ range (T+1),|xax B L τ C*(singularSeries j/(j:ℝ))| *K))*|s-t|:=by
  intro s t hs ht x
  let V:=∑ j ∈ range (T+1),|xax B L τ C*(singularSeries j/(j:ℝ))| *K
  let R:=fun a => xay B L T H M τ C (fun i => (x i).val)
    (xbw B T w a)
  let J:=fun a => xaw (xbR P m B L T H M τ C c D a) x
  have he (a:ℝ):xaw (xbG P m B L T H M τ C w c D a) x =
      fun i k => R a i k-J a i k:=by
    funext i k
    change xaw (xbH B L T H M τ C (xbw B T w a)) x i k-
      J a i k = _
    rw [xgW]
  rw [he,he]
  have hR:xaG (fun i k => R s i k-R t i k)≤(A/w)*|s-t|:=by
    apply (xnt hw (fun i => (x i).val)).trans
    exact (mul_le_mul_of_nonneg_left (hcap x) (by positivity)).trans_eq (by ring)
  have hJ:xaG (fun i k => J s i k-J t i k)≤(M:ℝ)*V*|s-t|:=by
    apply (xmh hM _ (fun i k => ?_)).trans_eq (mul_assoc _ _ _).symm
    exact xkq singularSeries P m B L T H M τ C c D hK
      (fun j hj hjT => hkernel j s t hj hjT hs ht) i k (x i) (x k)
  exact (xmq (R s) (R t) (J s) (J t) hR hJ).trans_eq (by ring)
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter Classical
open scoped Topology
theorem xpY (f:ℕ → ℝ) (q k:ℕ) :
    (∑ u ∈ range (k*q),f u) = ∑ b ∈ range k,∑ r ∈ range q,f (b*q+r):=by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
theorem xpB {q:ℕ} (hq:0 < q) (f:ℕ → ℝ → ℝ)
    {A L δ:ℝ} (hL:0≤L) (_hδ:0 ≤ δ)
    (hpos : ∀ u s,|s| ≤ 3 → 0≤f u s)
    (hper : ∀ b r s,f (b*q+r) s=f r s)
    (hmean : ∀ s,|s| ≤ 3 → (∑ r ∈ range q,f r s)≤(q:ℝ)*A)
    (hlip : ∀ u s t,|s| ≤ 3 → |t| ≤ 3 → |f u s-f u t| ≤ L*|s-t|)
    (K:ℕ) (σ:ℕ → ℝ) (hσ : ∀ u,|σ u| ≤ 3)
    (hstep : ∀ b r,r < q → |σ (b*q+r)-σ (b*q)| ≤ δ) :
    (∑ u ∈ range K,f u (σ u))≤((K/q+1)*q:ℕ)*(A+L*δ):=by
  have hsub:range K ⊆ range ((K/q+1)*q):=by
    apply range_mono
    have hm:=Nat.mod_lt K hq
    have he:K/q*q+K%q=K:=by simpa only [Nat.mul_comm] using Nat.div_add_mod K q
    simp only [Nat.add_mul,one_mul]
    omega
  calc
    _ ≤ ∑ u ∈ range ((K/q+1)*q),f u (σ u):=
      sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hpos u (σ u) (hσ u))
    _ = ∑ b ∈ range (K/q+1),∑ r ∈ range q,f (b*q+r) (σ (b*q+r)):=
      xpY _ _ _
    _ ≤ ∑ b ∈ range (K/q+1),(q:ℝ)*(A+L*δ):=by
      apply sum_le_sum
      intro b _
      calc
        _ ≤ ∑ r ∈ range q,(f r (σ (b*q))+L*δ):=by
          apply sum_le_sum
          intro r hr
          have hh:=(le_abs_self (f (b*q+r) (σ (b*q+r))-f (b*q+r) (σ (b*q)))).trans
            ((hlip _ _ _ (hσ _) (hσ _)).trans
              (mul_le_mul_of_nonneg_left (hstep b r (mem_range.mp hr)) hL))
          simp only [hper] at hh ⊢
          linarith
        _=(∑ r ∈ range q,f r (σ (b*q)))+(q:ℝ)*(L*δ):=by simp [sum_add_distrib]
        _≤(q:ℝ)*A+(q:ℝ)*(L*δ):=add_le_add (hmean _ (hσ _)) le_rfl
        _ = _:=by ring
    _ = _:=by simp; ring
theorem xpA {q T:ℕ} (hq:0 < q) (hT:0 < T)
    (f:ℕ → ℝ → ℝ) {A L:ℝ} (hA:0≤A) (hL:0≤L)
    (hpos : ∀ u s,|s| ≤ 3 → 0≤f u s)
    (hper : ∀ b r s,f (b*q+r) s=f r s)
    (hmean : ∀ s,|s| ≤ 3 → (∑ r ∈ range q,f r s)≤(q:ℝ)*A)
    (hlip : ∀ u s t,|s| ≤ 3 → |t| ≤ 3 → |f u s-f u t| ≤ L*|s-t|)
    (J:ℕ) {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ N:ℕ in atTop,∀ σ:ℕ → ℝ,(∀ u,|σ u| ≤ 3) →
      (∀ b r,r < q → |σ (b*q+r)-σ (b*q)| ≤ (q:ℝ)/((T:ℝ)*(N+1))) →
      (∑ u ∈ range (J*N),f u (σ u))/(N:ℝ) < (J:ℝ)*A+ε:=by
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hrec:=tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) (q:ℝ)
  have hrec' : Tendsto (fun N:ℕ => (q:ℝ)/((T:ℝ)*(N+1))) atTop (𝓝 0):=by
    have hh:=(tendsto_add_atTop_nat 1).comp tendsto_id
    have ht:=(tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) ((q:ℝ)/T)).comp hh
    simpa only [Function.comp_def,id_eq,Nat.cast_add,Nat.cast_one,div_div] using ht
  have hlim:Tendsto (fun N:ℕ => ((J:ℝ)+(q:ℝ)/N)*
      (A+L*((q:ℝ)/((T:ℝ)*(N+1))))) atTop (𝓝 ((J:ℝ)*A)):=by
    simpa only [add_zero,mul_zero] using
      (tendsto_const_nhds.add hrec).mul (tendsto_const_nhds.add (hrec'.const_mul L))
  filter_upwards [hlim.eventually (eventually_lt_nhds (lt_add_of_pos_right ((J:ℝ)*A) hε)),
    eventually_gt_atTop 0] with N hN hNpos
  intro σ hσ hstep
  have hNr:(0:ℝ) < N:=by exact_mod_cast hNpos
  apply (div_le_div_of_nonneg_right (xpB hq f hL (by positivity)
    hpos hper hmean hlip (J*N) σ hσ hstep) hNr.le).trans_lt
  have hcard:(((J*N/q+1)*q:ℕ):ℝ)≤(J:ℝ)*N+q:=by
    exact_mod_cast (show (J*N/q+1)*q≤J*N+q by
      nlinarith [Nat.div_mul_le_self (J*N) q])
  calc
    _≤(((J:ℝ)*N+q)*(A+L*((q:ℝ)/((T:ℝ)*(N+1)))))/(N:ℝ):=by
      gcongr
    _=((J:ℝ)+(q:ℝ)/N)*(A+L*((q:ℝ)/((T:ℝ)*(N+1)))):=by field_simp
    _ < _:=hN
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter Classical
open scoped Topology
noncomputable def xdB (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B L T H M:ℕ) (τ C w:ℝ)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (D:(Fin 4 →₀ ℕ) → ℕ) (σ:ℝ) (u:ℕ):ℝ:=
  xav (xaw (xbG P m B L T H M τ C w c D σ)
    (xbF B M (xbW B M u)))
theorem xhZ {B M:ℕ}
    (K:Fin M → Fin M → (xab B).powerset → (xab B).powerset → ℝ)
    {E:ℝ} (hE:xcD K≤E) :
    (∑ u ∈ range (xaQ B),xav
      (xaw K (xbF B M (xbW B M u)))) ≤
        (xaQ B:ℝ)*E:=by
  have hq:xaQ B = ∏ p ∈ xab B,p^2:=by
    simp only [xaQ,prod_pow]
  have hqr:(xaQ B:ℝ) = ∏ p ∈ xab B,(p:ℝ)^2:=by
    rw [hq]
    simp only [Nat.cast_prod,Nat.cast_pow]
  have hqp:(0:ℝ) < xaQ B:=by exact_mod_cast xeT B
  unfold xcD xdM at hE
  rw [← hq,← hqr] at hE
  exact (div_le_iff₀ hqp).mp hE |>.trans_eq (mul_comm _ _)
theorem xit {B M u v:ℕ}
    (h:u ≡ v [MOD xaQ B]) :
    xbF B M (xbW B M u) =
      xbF B M (xbW B M v):=by
  funext i
  apply Subtype.ext
  simpa only [xiw,xnh] using
    congrFun (xiy (M:=M) h) i
theorem xkw (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B L T H M:ℕ) (τ C w:ℝ)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (D:(Fin 4 →₀ ℕ) → ℕ)
    {A K E:ℝ} (hA:0≤A) (hK:0≤K) (hE:0≤E)
    (hw:0 < w) (hT:0 < T) (hM:0 < M)
    (hcap : ∀ x:Fin M → (xab B).powerset,
      xaG (xay B L T H M τ C (fun i => (x i).val)
        (xbM B T))≤A)
    (hkernel : ∀ (j:ℕ) (s t:ℝ),H < j → j < T → |s| ≤ 3 → |t| ≤ 3 → ∀ x y,
      |xbk P m B j c D T s x y-xbk P m B j c D T t x y| ≤ K*|s-t|)
    (hmean : ∀ σ:ℝ,|σ| ≤ 3 → xcD
      (xbG P m B L T H M τ C w c D σ)≤E)
    (J:ℕ) {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ N:ℕ in atTop,∀ σ:ℕ → ℝ,(∀ u,|σ u| ≤ 3) →
      (∀ b r,r < xaQ B →
        |σ (b*xaQ B+r)-σ (b*xaQ B)| ≤
          (xaQ B:ℝ)/((T:ℝ)*(N+1))) →
      (∑ u ∈ range (J*N),xdB P m B L T H M τ C w c D (σ u) u)/(N:ℝ) <
        (J:ℝ)*E+ε:=by
  let V:=A/w+(M:ℝ)*(∑ j ∈ range (T+1),
    |xax B L τ C*(singularSeries j/(j:ℝ))| *K)
  have hV:0≤V:=add_nonneg (div_nonneg hA hw.le) (mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) hK)))
  apply xpA (xeT B) hT
    (fun u s => xdB P m B L T H M τ C w c D s u) hE hV
    (fun _ _ _ => xgP _) _ _ _ J hε
  · intro b r s
    unfold xdB
    rw [xit (show b*xaQ B+r ≡ r [MOD xaQ B] by
      unfold Nat.ModEq
      simp)]
  · intro s hs
    exact xhZ _ (hmean s hs)
  · intro u s t hs ht
    exact xkg P m B L T H M τ C w c D hA hK hw hM hcap hkernel
      s t hs ht _
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter Classical PI
open scoped Topology
theorem xkv
    (hFord:xaK) 
    (latentPrimeSiteKernel_row_square_mass : ∀ {L:ℕ} (hL:10000≤L) {η cap:ℝ} (hη:0 < η) (hcap:0 < cap),
    ∃ τ K:ℝ,0 < τ ∧ τ≤cap ∧ τ≤xbm ∧ 0 < K ∧
      ∀ᶠ B:ℕ in atTop,∀ (T H M:ℕ) (C:ℝ),
        0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) →
        T≤xac B → (T:ℝ)≤(B:ℝ)^2 →
        η*(B:ℝ)^(32/100:ℝ)≤H →
        ∀ (χ:xah M → ℝ),(∀ e,0 ≤ χ e ∧ χ e≤1) →
        ∀ i:Fin M,
          xap (fun _:Fin M => xau B)
            (xbH B L T H M τ C χ) i≤K*(B:ℝ)^(-(21/100:ℝ)))
    (counting_block_test : ∀ {L:ℕ} {τ η w δ:ℝ} (hL:0 < L) (hτ:0 < τ)
    (hη:0 < η) (hw:0 < w) (hδ:0 < δ),
    ∃ K:ℝ,0≤K ∧ ∃ P:MvPolynomial (Fin 4) ℝ,
      ∃ c:(Fin 4 →₀ ℕ) → ℕ → ℝ,
      (∀ d,c d 0=xaL (1/2) ∧ 0 < c d 0) ∧
      ∃ D m:(Fin 4 →₀ ℕ) → ℕ,(∀ d,0 < m d) ∧
      ∃ C₀:ℝ,0≤C₀ ∧ ∃ ε:ℕ → ℝ,(∀ B,0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M U V Q:ℕ),
        0≤C → 0 < T → T≤xag B → Real.log T≤(B:ℝ)/10 →
        (∏ p ∈ xab B,p)≤U → ⌊Real.exp (2*(B:ℝ))⌋₊ ≤ V →
        (∀ k ∈ xbA (xaZ B T) (xaS B T),
          ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊ ≤ U) →
        (∀ k ∈ xbA (xaZ B T) (xaS B T),
          ⌊(17/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/T)⌋₊ ≤ V) →
        0 < Q → (B:ℝ)^(2/5:ℝ)≤Q → T*Q≤B → η*T≤H → T≤M →
        ∀ σ:ℝ,|σ| ≤ 3 →
        (∀ j:ℕ,H < j → j < T →
          ∀ x y,|xbk P m B j c D T σ x y| ≤ C₀) ∧
        (∀ g h:Fin M → (xab B).powerset → ℝ,
          (∀ i a,|g i a| ≤ 1) → (∀ i a,|h i a| ≤ 1) →
          xbL (fun _:Fin M => xau B)
            (xbG P m B L T H M τ C w c D σ) g h ≤
            (M:ℝ)*(2*(ε B+K*Real.exp (-(1/10:ℝ)*C)+δ)*Real.exp 24)))
     (hM:xao)
    (hMP:xaM) {L:ℕ} {η cap:ℝ} (hL:10000≤L) (hη:0 < η) (hcap:0 < cap) :
    ∃ τ:ℝ,0 < τ ∧ τ≤cap ∧ τ≤xbm ∧
      ∀ w c₁ U₁ ε:ℝ,0 < w → 0 < c₁ → 0≤U₁ → 0 < ε →
      ∃ P:MvPolynomial (Fin 4) ℝ,∃ c:(Fin 4 →₀ ℕ) → ℕ → ℝ,
      (∀ d,c d 0=xaL (1/2) ∧ 0 < c d 0) ∧
      ∃ D m:(Fin 4 →₀ ℕ) → ℕ,(∀ d,0 < m d) ∧
      ∃ Cmin Kerror:ℝ,0≤Cmin ∧ 0≤Kerror ∧
      ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (H M U V Q:ℕ),
        Cmin≤C →
        (∏ p ∈ xab B,p)≤U → ⌊Real.exp (2*(B:ℝ))⌋₊ ≤ V →
        (∀ k ∈ xbA (xaZ B (xag B))
            (xaS B (xag B)),
          ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊ ≤ U) →
        (∀ k ∈ xbA (xaZ B (xag B))
            (xaS B (xag B)),
          ⌊(17/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/xag B)⌋₊ ≤ V) →
        0 < Q → (B:ℝ)^(2/5:ℝ)≤Q → xag B*Q≤B →
        η*xag B≤H → xag B≤M →
        c₁*(B:ℝ)^(0.32:ℝ)≤M → (M:ℝ)≤U₁*(B:ℝ)^(0.32:ℝ) →
        M≤B^2 →
        xcp (Fin M) (xab B).powerset →
        ∀ (J:ℕ) (δ:ℝ),0 < δ → ∀ᶠ N:ℕ in atTop,
        ∀ σ:ℕ → ℝ,(∀ u,|σ u| ≤ 3) →
        (∀ b r,r < xaQ B →
          |σ (b*xaQ B+r)-σ (b*xaQ B)| ≤
            (xaQ B:ℝ)/((xag B:ℝ)*(N+1))) →
        (∑ u ∈ range (J*N),xdB P m B L (xag B)
          H M τ C w c D (σ u) u)/(N:ℝ) < (J:ℝ)*(ε+Kerror/(B:ℝ))+δ:=by
  obtain ⟨τ,hτ,hτcap,hτsmall,hsample⟩:=xkt hFord latentPrimeSiteKernel_row_square_mass counting_block_test hM hMP hL hη hcap
  refine ⟨τ,hτ,hτcap,hτsmall,?_⟩
  intro w c₁ U₁ ε hw hc₁ hU₁ hε
  obtain ⟨P,c,hc,D,m,hm,Cmin,hCmin,hmodel⟩:=hsample w c₁ U₁ ε hw hc₁ hU₁ hε
  obtain ⟨V,hV,hbound⟩:=xkk hM hMP P m hm c (fun d => (hc d).1) D
  obtain ⟨K,hK,hvariation⟩:=xkm hM hMP P m hm c
    (fun d => (hc d).1) D hη
  obtain ⟨R,hR,hroot⟩:=xew hM
  let E:=R*V/η
  have hE:0≤E:=by dsimp [E]; positivity
  let Kerror:=2*(2+2*E*Real.exp 24)
  refine ⟨P,c,hc,D,m,hm,Cmin,Kerror,hCmin,by dsimp [Kerror]; positivity,?_⟩
  filter_upwards [hmodel,hbound,hvariation,hroot,xfJ,
    xmC (by omega:1≤L) hτ.le hτsmall hE,
    xfX (by omega:1≤L) hτ.le hτsmall]
    with B hmodel hbound hvariation hroot hscale hcompare hmass
  intro C H M U V₀ Q hC hU hV₀ hdyU hdyV hQ hcut hTQ hH hTM hMlo hMhi hM2 hMC J δ hδ
  let T:=xag B
  have hT:0 < T:=hscale.1
  have hT1:(1:ℝ)≤T:=by exact_mod_cast hT
  have hlog:Real.log (T:ℝ)≤(B:ℝ)/10:=hscale.2.2.2.2.1
  have hMp:0 < M:=hT.trans_le hTM
  have hmean (σ:ℝ) (hσ : |σ| ≤ 3):xcD
      (xbG P m B L T H M τ C w c D σ) ≤ ε+Kerror/(B:ℝ):=by
    have he:=hmodel C H M U V₀ Q hC hU hV₀ hdyU hdyV hQ hcut hTQ hH hTM hMlo hMhi hMC σ hσ
    have hc':=hcompare C T H M hT hMp hM2 (xbw B T w σ)
      (xhn hw B T σ) (xbR P m B L T H M τ C c D σ)
      (xgh hMP P m B L T H M τ C c D hT hη hV
        (hroot L τ C) hH (fun j _ _ => hbound j T σ hT1 hlog hσ))
    have hdiff:=le_abs_self (xcD
      (xbG P m B L T H M τ C w c D σ)-
      xaa (xad (fun _:Fin M => xau B))
        (fun x => xav (xaw
          (xbG P m B L T H M τ C w c D σ) x)))
    change |xcD (xbG P m B L T H M τ C w c D σ)-
      xaa (xad (fun _:Fin M => xau B))
        (fun x => xav (xaw
          (xbG P m B L T H M τ C w c D σ) x))| ≤ Kerror/(B:ℝ) at hc'
    linarith
  have hmass' (x:Fin M → (xab B).powerset) :
      xaG (xay B L T H M τ C (fun i => (x i).val)
        (xbM B T))≤2*(M:ℝ)*(B:ℝ)^2:=by
    have hχ : ∀ e:xah M,0≤xbM B T e ∧ xbM B T e≤1:=by
      intro e
      refine ⟨xeP B T e,?_⟩
      unfold xbM xdw xdt xds
      exact (mul_le_mul (mul_le_mul (xcj _).2 (xcj _).2
        (xcj _).1 (by norm_num)) (xcj _).2
        (xcj _).1 (by norm_num)).trans_eq (by norm_num)
    have hh:=(hmass C T H M (fun i => (x i).val) (xbM B T) hχ).1
    unfold xaG
    simp only [Fintype.card_fin]
    apply (div_le_div_of_nonneg_right hh (Nat.cast_nonneg M)).trans_eq
    have hMr:(M:ℝ) ≠ 0:=by exact_mod_cast hMp.ne'
    field_simp
  exact xkw P m B L T H M τ C w c D (by positivity) hK
    (by positivity:0 ≤ ε+Kerror/(B:ℝ)) hw hT hMp hmass'
    (fun j s t hj hjT hs ht => hvariation j T s t hT1 hlog
      (hH.trans (by exact_mod_cast hj.le)) hs ht) hmean J hδ
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
noncomputable def xcW (B:ℕ):ℕ:=⌈(B:ℝ)^(2/5:ℝ)⌉₊
theorem xkh : ∀ᶠ B:ℕ in atTop,
    0 < xcW B ∧ (B:ℝ)^(2/5:ℝ)≤xcW B ∧
      xag B*xcW B≤B:=by
  have hp₀:=((tendsto_rpow_atTop (by norm_num:(0:ℝ) < 7/25)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have hp : ∀ᶠ B:ℕ in atTop,(2:ℝ)≤(B:ℝ)^(7/25:ℝ):=hp₀
  filter_upwards [xcR,hp,eventually_ge_atTop 1] with B hT hp hB
  have hBr:(1:ℝ)≤B:=by exact_mod_cast hB
  have hBp:(0:ℝ) < B:=by linarith
  have hq:=Nat.le_ceil ((B:ℝ)^(2/5:ℝ))
  have hqpos:0 < xcW B:=by
    apply Nat.ceil_pos.mpr
    exact Real.rpow_pos_of_pos hBp _
  refine ⟨hqpos,hq,?_⟩
  have hqhi:(xcW B:ℝ)≤2*(B:ℝ)^(2/5:ℝ):=by
    have hf:=Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg B) (2/5:ℝ))
    have hone:=Real.one_le_rpow hBr (by norm_num:(0:ℝ)≤2/5)
    dsimp [xcW]
    linarith
  have hmul:(B:ℝ)^(8/25:ℝ)*(B:ℝ)^(2/5:ℝ)=(B:ℝ)^(18/25:ℝ):=by
    rw [← Real.rpow_add hBp]
    norm_num
  have hpow:(B:ℝ)^(18/25:ℝ)*(B:ℝ)^(7/25:ℝ)=B:=by
    rw [← Real.rpow_add hBp]
    norm_num
  have hh:(xag B:ℝ)*xcW B≤B:=calc
    _≤(B:ℝ)^(8/25:ℝ)*(2*(B:ℝ)^(2/5:ℝ)):=
      mul_le_mul hT.2.2 hqhi (Nat.cast_nonneg _) (by positivity)
    _=2*(B:ℝ)^(18/25:ℝ):=by rw [← hmul]; ring
    _≤(B:ℝ)^(18/25:ℝ)*(B:ℝ)^(7/25:ℝ):=by
      calc
        _=(B:ℝ)^(18/25:ℝ)*2:=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg (Nat.cast_nonneg B) (18/25:ℝ))
    _=B:=hpow
  exact_mod_cast hh
theorem xks {A:ℕ} (hA:0 < A) : ∀ᶠ B:ℕ in atTop,
    (1/(2*(A:ℝ)))*xag B≤((xag B/A:ℕ):ℝ) ∧
      xag B≤A*xag B ∧
      ((A:ℝ)/2)*(B:ℝ)^(0.32:ℝ)≤A*xag B ∧
      (A*xag B:ℕ)≤(A:ℝ)*(B:ℝ)^(0.32:ℝ) ∧
      A*xag B≤B^2:=by
  have ht:Tendsto xag atTop atTop:=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num:(0:ℝ) < 8/25)).comp
      tendsto_natCast_atTop_atTop)
  filter_upwards [xcR,ht.eventually_ge_atTop (2*A),
    xfI A] with B hT hlarge hsquare
  have hAr:(0:ℝ) < A:=by exact_mod_cast hA
  have hlarge' : 2*(A:ℝ)≤xag B:=by exact_mod_cast hlarge
  have hdiv:(xag B:ℝ)/(2*(A:ℝ))≤(xag B/A:ℕ):=by
    have hfloor:(xag B:ℝ) < ((xag B/A:ℕ):ℝ)*A+A:=by
      have hh:=Nat.lt_mul_div_succ (xag B) hA
      have hh' : (xag B:ℝ) < (A:ℝ)*((xag B/A:ℕ)+1):=by exact_mod_cast hh
      nlinarith
    apply (div_le_iff₀ (by positivity:0 < 2*(A:ℝ))).mpr
    nlinarith
  refine ⟨?_,?_,?_,?_,hsquare⟩
  · simpa only [one_div_mul_eq_div] using hdiv
  · nlinarith
  · have hh:=mul_le_mul_of_nonneg_left hT.2.1 hAr.le
    convert! hh using 1
    · norm_num; ring
  · have hh:=mul_le_mul_of_nonneg_left hT.2.2 hAr.le
    convert! hh using 1 <;> norm_num
end JD
end OAI

namespace OAI
namespace JD
open Finset Classical
noncomputable def xdW (T N u:ℕ):ℝ:=
  min 3 ((u:ℝ)/((T:ℝ)*(N+1)))
theorem xki (T N u:ℕ) :
    |xdW T N u| ≤ 3:=by
  rw [abs_of_nonneg (le_min (by norm_num) (by positivity))]
  exact min_le_left _ _
theorem xkj {T:ℕ} (hT:0 < T) (N q b r:ℕ) (hr:r < q) :
    |xdW T N (b*q+r)-xdW T N (b*q)| ≤
      (q:ℝ)/((T:ℝ)*(N+1)):=by
  have hd:(0:ℝ) < (T:ℝ)*(N+1):=by positivity
  have hh:=abs_min_sub_min_le_max (3:ℝ) (((b*q+r:ℕ):ℝ)/((T:ℝ)*(N+1)))
    3 (((b*q:ℕ):ℝ)/((T:ℝ)*(N+1)))
  have habs:(0:ℝ) ≤ |((b*q+r:ℕ):ℝ)/((T:ℝ)*(N+1))-((b*q:ℕ):ℝ)/((T:ℝ)*(N+1))|:=abs_nonneg _
  simp only [sub_self,abs_zero,max_eq_right habs] at hh
  apply hh.trans
  have he:((b*q+r:ℕ):ℝ)/((T:ℝ)*(N+1))-((b*q:ℕ):ℝ)/((T:ℝ)*(N+1)) =
      (r:ℝ)/((T:ℝ)*(N+1)):=by push_cast; ring
  rw [he,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hr.le) hd.le
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter Classical PI
open scoped Topology
theorem xku
    (hFord:xaK) 
    (latentPrimeSiteKernel_row_square_mass : ∀ {L:ℕ} (hL:10000≤L) {η cap:ℝ} (hη:0 < η) (hcap:0 < cap),
    ∃ τ K:ℝ,0 < τ ∧ τ≤cap ∧ τ≤xbm ∧ 0 < K ∧
      ∀ᶠ B:ℕ in atTop,∀ (T H M:ℕ) (C:ℝ),
        0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) →
        T≤xac B → (T:ℝ)≤(B:ℝ)^2 →
        η*(B:ℝ)^(32/100:ℝ)≤H →
        ∀ (χ:xah M → ℝ),(∀ e,0 ≤ χ e ∧ χ e≤1) →
        ∀ i:Fin M,
          xap (fun _:Fin M => xau B)
            (xbH B L T H M τ C χ) i≤K*(B:ℝ)^(-(21/100:ℝ)))
    (counting_block_test : ∀ {L:ℕ} {τ η w δ:ℝ} (hL:0 < L) (hτ:0 < τ)
    (hη:0 < η) (hw:0 < w) (hδ:0 < δ),
    ∃ K:ℝ,0≤K ∧ ∃ P:MvPolynomial (Fin 4) ℝ,
      ∃ c:(Fin 4 →₀ ℕ) → ℕ → ℝ,
      (∀ d,c d 0=xaL (1/2) ∧ 0 < c d 0) ∧
      ∃ D m:(Fin 4 →₀ ℕ) → ℕ,(∀ d,0 < m d) ∧
      ∃ C₀:ℝ,0≤C₀ ∧ ∃ ε:ℕ → ℝ,(∀ B,0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M U V Q:ℕ),
        0≤C → 0 < T → T≤xag B → Real.log T≤(B:ℝ)/10 →
        (∏ p ∈ xab B,p)≤U → ⌊Real.exp (2*(B:ℝ))⌋₊ ≤ V →
        (∀ k ∈ xbA (xaZ B T) (xaS B T),
          ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊ ≤ U) →
        (∀ k ∈ xbA (xaZ B T) (xaS B T),
          ⌊(17/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/T)⌋₊ ≤ V) →
        0 < Q → (B:ℝ)^(2/5:ℝ)≤Q → T*Q≤B → η*T≤H → T≤M →
        ∀ σ:ℝ,|σ| ≤ 3 →
        (∀ j:ℕ,H < j → j < T →
          ∀ x y,|xbk P m B j c D T σ x y| ≤ C₀) ∧
        (∀ g h:Fin M → (xab B).powerset → ℝ,
          (∀ i a,|g i a| ≤ 1) → (∀ i a,|h i a| ≤ 1) →
          xbL (fun _:Fin M => xau B)
            (xbG P m B L T H M τ C w c D σ) g h ≤
            (M:ℝ)*(2*(ε B+K*Real.exp (-(1/10:ℝ)*C)+δ)*Real.exp 24)))
     (hM:xao)
    (hMP:xaM) (hMC : ∀ B M:ℕ,xcp (Fin M) (xab B).powerset)
    {L A:ℕ} {cap:ℝ} (hL:10000≤L) (hA:0 < A) (hcap:0 < cap) :
    ∃ τ:ℝ,0 < τ ∧ τ≤cap ∧ τ≤xbm ∧
      ∀ w ε:ℝ,0 < w → 0 < ε →
      ∃ P:MvPolynomial (Fin 4) ℝ,∃ c:(Fin 4 →₀ ℕ) → ℕ → ℝ,
      (∀ d,c d 0=xaL (1/2) ∧ 0 < c d 0) ∧
      ∃ D m:(Fin 4 →₀ ℕ) → ℕ,(∀ d,0 < m d) ∧
      ∃ Cmin Kerror:ℝ,0≤Cmin ∧ 0≤Kerror ∧
      ∀ᶠ B:ℕ in atTop,∀ C:ℝ,Cmin≤C →
      ∀ J:ℕ,∀ δ:ℝ,0 < δ → ∀ᶠ N:ℕ in atTop,
        (∑ u ∈ range (J*N),xdB P m B L (xag B)
          (xag B/A) (A*xag B) τ C w c D
          (xdW (xag B) N u) u)/(N:ℝ) <
          (J:ℝ)*(ε+Kerror/(B:ℝ))+δ:=by
  have hAr:(0:ℝ) < A:=by exact_mod_cast hA
  obtain ⟨τ,hτ,hτcap,hτsmall,hsample⟩:=xkv hFord latentPrimeSiteKernel_row_square_mass counting_block_test hM hMP
    hL (by positivity:0 < 1/(2*(A:ℝ))) hcap
  refine ⟨τ,hτ,hτcap,hτsmall,?_⟩
  intro w ε hw hε
  obtain ⟨P,c,hc,D,m,hm,Cmin,Kerror,hCmin,hKerror,hs⟩:=
    hsample w ((A:ℝ)/2) A ε hw (by positivity) (Nat.cast_nonneg _) hε
  refine ⟨P,c,hc,D,m,hm,Cmin,Kerror,hCmin,hKerror,?_⟩
  filter_upwards [hs,xkh,xks hA,
    xcR] with B hb hQ hscale hT
  intro C hC J δ hδ
  let S:=xbA (xaZ B (xag B))
    (xaS B (xag B))
  let f:=fun k:ℤ => ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊
  let g:=fun k:ℤ => ⌊(17/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/xag B)⌋₊
  let U:=max (∏ p ∈ xab B,p) (S.sup f)
  let V:=max ⌊Real.exp (2*(B:ℝ))⌋₊ (S.sup g)
  have hh:=hb C (xag B/A) (A*xag B) U V
    (xcW B) hC (le_max_left _ _) (le_max_left _ _)
    (fun k hk => (le_sup (f:=f) hk).trans (le_max_right _ _))
    (fun k hk => (le_sup (f:=g) hk).trans (le_max_right _ _))
    hQ.1 hQ.2.1 hQ.2.2 hscale.1 hscale.2.1 (by simpa only [Nat.cast_mul] using hscale.2.2.1) hscale.2.2.2.1 hscale.2.2.2.2
    (hMC B _) J δ hδ
  filter_upwards [hh] with N hN
  exact hN (xdW (xag B) N)
    (xki _ _)
    (xkj hT.1 N _)
end JD
end OAI

namespace OAI
namespace JD
open Finset MeasureTheory ProbabilityTheory
noncomputable def xfh {A:Type*} [Fintype A]
    (p:A → ℝ) (hp : ∀ a,0≤p a) (hone : ∑ a,p a=1):PMF A:=
  PMF.ofFintype (fun a => ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp a),hone]
    simp)
theorem xgv {A:Type*} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (p:A → ℝ) (hp : ∀ a,0≤p a) (hone : ∑ a,p a=1) (f:A → ℝ) :
    ∫ a,f a ∂(xfh p hp hone).toMeasure=xaa p f:=by
  rw [PMF.integral_eq_sum]
  simp only [xfh,PMF.ofFintype_apply,ENNReal.toReal_ofReal (hp _),
    smul_eq_mul,xaa]
theorem xlx {A:Type*} [Fintype A]
    (p:A → ℝ) (hp : ∀ a,0≤p a) (hone : ∑ a,p a=1)
    (f:A → ℝ) {a b:ℝ} (hf : ∀ x,f x ∈ Set.Icc a b) (t:ℝ) :
    xaa p (fun x => Real.exp (t*(f x - xaa p f))) ≤
      Real.exp ((b-a)^2*t^2/8):=by
  let:MeasurableSpace A:=⊤
  let μ:Measure A:=(xfh p hp hone).toMeasure
  have hsub:=hasSubgaussianMGF_of_mem_Icc (μ:=μ)
    (measurable_of_countable f).aemeasurable (ae_of_all μ hf)
  have hm:=hsub.mgf_le t
  rw [mgf,xgv] at hm
  rw [xgv] at hm
  convert! hm using 1
  congr 1
  simp only [NNReal.coe_pow,NNReal.coe_div,coe_nnnorm,NNReal.coe_ofNat,Real.norm_eq_abs,
    div_pow,sq_abs]
  ring
theorem xly {A:Type*} [Fintype A]
    (p:A → ℝ) (hp : ∀ a,0≤p a) (hone : ∑ a,p a=1)
    (f:A → ℝ) {c:ℝ} (hf : ∀ x y,|f x - f y| ≤ c) (t:ℝ) :
    xaa p (fun x => Real.exp (t*(f x - xaa p f))) ≤
      Real.exp (c^2*t^2/8):=by
  classical
  have hA:Nonempty A:=by
    by_contra h
    have:IsEmpty A:=not_nonempty_iff.mp h
    simp at hone
  obtain ⟨a,_,ha⟩:=(univ:Finset A).exists_min_image f univ_nonempty
  have hbound (x:A):f x ∈ Set.Icc (f a) (f a+c):=
    ⟨ha x (mem_univ _),by have:=(abs_le.mp (hf x a)).2; linarith⟩
  simpa only [add_sub_cancel_left] using xlx p hp hone f hbound t
end JD
end OAI

namespace OAI
namespace JD
open Finset PI
theorem xgH {A:Type*} [DecidableEq A] {n:ℕ}
    (a b:A) (x y:Fin n → A) :
    hammingDist (Fin.cons a x:Fin (n+1) → A) (Fin.cons b y:Fin (n+1) → A) =
      (if a=b then 0 else 1)+hammingDist x y:=by
  classical
  simp only [hammingDist,card_eq_sum_ones,sum_filter,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ]
  by_cases hab:a=b <;> simp [hab]
theorem xpc {A:Type*} {n:ℕ} (p:Fin (n+1) → A → ℝ)
    (a:A) (x:Fin n → A) :
    xad p (Fin.cons a x) =
      p 0 a*xad (fun i => p i.succ) x:=by
  simp [xad,Fin.prod_univ_succ]
theorem xfj {A:Type*} [Fintype A] {n:ℕ}
    (p:Fin (n+1) → A → ℝ) (f:(Fin (n+1) → A) → ℝ) :
    xaa (xad p) f =
      xaa (xad (fun i => p i.succ))
        (fun x => xaa (p 0) (fun a => f (Fin.cons a x))):=by
  classical
  unfold xaa
  rw [← (Fin.consEquiv (fun _:Fin (n+1) => A)).sum_comp]
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  change xad p (Fin.cons a x)*f (Fin.cons a x) = _
  rw [xpc]
  ring
theorem xlj {A:Type*} [Fintype A]
    (p:A → ℝ) (hp : ∀ a,0≤p a) (hone : ∑ a,p a=1)
    (f g:A → ℝ) {c:ℝ} (hfg : ∀ a,|f a-g a| ≤ c) :
    |xaa p f - xaa p g| ≤ c:=by
  calc
    _ = |∑ a,p a*(f a-g a)|:=by
      simp only [xaa,mul_sub,sum_sub_distrib]
    _ ≤ ∑ a,p a * |f a-g a|:=by
      simpa only [abs_mul,abs_of_nonneg (hp _)] using
        (abs_sum_le_sum_abs (fun a => p a*(f a-g a)) univ)
    _ ≤ ∑ a,p a*c:=sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hfg a) (hp a))
    _=c:=by rw [← sum_mul,hone,one_mul]
theorem xpe {A:Type*} [Fintype A] (n:ℕ)
    (p:Fin n → A → ℝ) (hone : ∀ i,∑ a,p i a=1) :
    ∑ x,xad p x=1:=by
  induction n with
  | zero => simp [xad]
  | succ n ih =>
    have h:=xfj p (fun _ => 1)
    simp only [xaa,mul_one,hone] at h
    rw [h]
    exact ih (fun i => p i.succ) (fun i => hone i.succ)
theorem xlA {A:Type*} [Fintype A] [DecidableEq A]
    (n:ℕ) (p:Fin n → A → ℝ) (hp : ∀ i a,0≤p i a)
    (hone : ∀ i,∑ a,p i a=1) (f:(Fin n → A) → ℝ)
    {c:ℝ} (hc:0≤c)
    (hlip : ∀ x y,|f x-f y| ≤ c*hammingDist x y) (t:ℝ) :
    xaa (xad p)
      (fun x => Real.exp (t*(f x-xaa (xad p) f))) ≤
        Real.exp ((n:ℝ)*c^2*t^2/8):=by
  classical
  induction n with
  | zero => simp [xaa,xad]
  | succ n ih =>
    let q:Fin n → A → ℝ:=fun i => p i.succ
    let g:(Fin n → A) → ℝ:=fun x => xaa (p 0) (fun a => f (Fin.cons a x))
    have hmean:xaa (xad p) f =
        xaa (xad q) g:=xfj p f
    have hg : ∀ x y,|g x-g y| ≤ c*hammingDist x y:=by
      intro x y
      apply xlj (p 0) (hp 0) (hone 0)
      intro a
      simpa [xgH] using
        hlip (Fin.cons a x) (Fin.cons a y)
    have hcond (x:Fin n → A) :
        xaa (p 0) (fun a => Real.exp (t*(f (Fin.cons a x)-g x))) ≤
          Real.exp (c^2*t^2/8):=by
      apply xly (p 0) (hp 0) (hone 0)
      intro a b
      have hh:=hlip (Fin.cons a x) (Fin.cons b x)
      rw [xgH,hammingDist_self,add_zero] at hh
      split_ifs at hh with hab
      · simp only [Nat.cast_zero,mul_zero] at hh
        exact hh.trans hc
      · simpa only [Nat.cast_one,mul_one] using hh
    have hstep (x:Fin n → A) :
        xaa (p 0)
          (fun a => Real.exp (t*(f (Fin.cons a x)-xaa (xad q) g))) ≤
        Real.exp (t*(g x-xaa (xad q) g)) *
          Real.exp (c^2*t^2/8):=by
      calc
        _=Real.exp (t*(g x-xaa (xad q) g)) *
            xaa (p 0) (fun a => Real.exp (t*(f (Fin.cons a x)-g x))):=by
          change (∑ a,p 0 a*Real.exp (t*(f (Fin.cons a x)-xaa (xad q) g))) =
            Real.exp (t*(g x-xaa (xad q) g)) *
              ∑ a,p 0 a*Real.exp (t*(f (Fin.cons a x)-g x))
          rw [mul_sum]
          apply sum_congr rfl
          intro a _
          rw [show t*(f (Fin.cons a x)-xaa (xad q) g) =
            t*(g x-xaa (xad q) g)+t*(f (Fin.cons a x)-g x) by ring]
          rw [Real.exp_add]
          ring
        _ ≤ _:=mul_le_mul_of_nonneg_left (hcond x) (Real.exp_pos _).le
    rw [hmean,xfj]
    calc
      _≤xaa (xad q)
          (fun x => Real.exp (t*(g x-xaa (xad q) g)) *
            Real.exp (c^2*t^2/8)):=
        sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hstep x)
          (prod_nonneg (fun i _ => hp i.succ (x i))))
      _=xaa (xad q)
          (fun x => Real.exp (t*(g x-xaa (xad q) g))) *
            Real.exp (c^2*t^2/8):=by simp only [xaa,← mul_assoc,sum_mul]
      _≤Real.exp ((n:ℝ)*c^2*t^2/8)*Real.exp (c^2*t^2/8):=
        mul_le_mul_of_nonneg_right
          (ih q (fun i => hp i.succ) (fun i => hone i.succ) g hg)
          (Real.exp_pos _).le
      _ = _:=by rw [← Real.exp_add]; congr 1; push_cast; ring
end JD
end OAI

namespace OAI
namespace JD
open Finset PI
theorem xln {A:Type*} [Fintype A]
    (w:A → ℝ) (hw : ∀ a,0≤w a) (hone : ∑ a,w a=1) (E:A → Prop) :
    xam w E≤1:=by
  classical
  rw [← hone]
  apply sum_le_sum
  intro a _
  by_cases ha:E a <;> simp [ha,hw a]
theorem xlw {A:Type*} [Fintype A]
    (w:A → ℝ) (hw : ∀ a,0≤w a) (f:A → ℝ) (a:ℝ)
    {t:ℝ} (ht:0≤t) :
    xam w (fun x => a < f x) ≤
      Real.exp (-t*a)*xaa w (fun x => Real.exp (t*f x)):=by
  classical
  calc
    _ ≤ ∑ x,w x*(Real.exp (-t*a)*Real.exp (t*f x)):=by
      apply sum_le_sum
      intro x _
      by_cases hx:a < f x
      · simp only [hx,ite_true]
        have he:1≤Real.exp (-t*a)*Real.exp (t*f x):=by
          rw [← Real.exp_add,Real.one_le_exp_iff]
          have:=mul_nonneg ht (sub_nonneg.mpr hx.le)
          nlinarith
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he (hw x)
      · simp only [hx,ite_false]
        exact mul_nonneg (hw x) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = _:=by simp only [xaa,mul_sum]; apply sum_congr rfl; intro x _; ring
theorem xll {A:Type*} [Fintype A] [DecidableEq A] (n:ℕ) :
    xcp (Fin n) A:=by
  intro p hp hone f c hc hlip a ha
  have hw (x:Fin n → A):0≤xad p x:=
    prod_nonneg (fun i _ => hp i (x i))
  by_cases hden:(n:ℝ)*c^2=0
  · rw [show -2*a^2/((Fintype.card (Fin n):ℝ)*c^2)=0 by simp [hden]]
    rw [Real.exp_zero]
    exact xln _ hw (xpe n p hone) _
  · have hdpos:0 < (n:ℝ)*c^2:=lt_of_le_of_ne (by positivity) (Ne.symm hden)
    let t:ℝ:=4*a/((n:ℝ)*c^2)
    have ht:0≤t:=(div_pos (by positivity) hdpos).le
    have hmgf:=xlA n p hp hone f hc hlip t
    calc
      _≤Real.exp (-t*a)*xaa (xad p)
          (fun x => Real.exp (t*(f x-xaa (xad p) f))):=
        xlw _ hw _ a ht
      _≤Real.exp (-t*a)*Real.exp ((n:ℝ)*c^2*t^2/8):=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ = _:=by
        rw [← Real.exp_add]
        congr 1
        simp only [Fintype.card_fin]
        dsimp [t]
        field_simp
        ring
end JD
end OAI
open OAI.JD OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1 OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem sample_ident:cutModel.choose=xdB:=cutModel.choose_spec
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem OMA.solution:OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1.H3:=by
  intro hmr hmp hrow hb
  rw [row.choose_spec] at hrow
  rw [kr.choose_spec,boxes.choose_spec,testSum.choose_spec,leading.choose_spec] at hb
  rw [sample_ident,leading.choose_spec]
  intro D L A b
  exact xku xlB
    (fun {l} hl {u v} => hrow l hl u v) (fun {l} {t a w d} => hb l t a w d)
    hmr hmp (fun _ m => xll m) (L:=L) (A:=A) (cap:=b)
