import OMAReductions.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
/-!
改编自 OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15 的 JointDickman。
比较几何窗口上的周期积分、主弧和与分组后的素数质量。
-/
namespace OAI
namespace JD
open ArithmeticFunction Finset
noncomputable def xat (z:ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if Squarefree n then z^cardFactors n else 0,by simp⟩
@[simp] theorem xeI (z:ℝ):xat z 1=1:=by
  simp [xat]
theorem xeG (z:ℝ) :
    (xat z).IsMultiplicative:=by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨xeI z,fun {m n} hm hn hmn => ?_⟩
  simp only [xat,coe_mk,Nat.squarefree_mul hmn,
    ite_zero_mul_ite_zero,cardFactors_mul hm hn,pow_add]
noncomputable def xad (E:Finset ℕ) (z:ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if n=0 then 0 else
    if n.primeFactors ⊆ E then (-z)^cardFactors n else 0,by simp⟩
@[simp] theorem xlx (E:Finset ℕ) (z:ℝ) :
    xad E z 1=1:=by simp [xad]
theorem xez (E:Finset ℕ) (z:ℝ) :
    (xad E z).IsMultiplicative:=by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨xlx E z,fun {m n} hm hn _ => ?_⟩
  simp only [xad,coe_mk,hm,hn,mul_ne_zero hm hn,
    ↓reduceIte,Nat.primeFactors_mul hm hn,union_subset_iff,
    cardFactors_mul hm hn,pow_add,ite_zero_mul_ite_zero]
noncomputable def xam (E:Finset ℕ) (z:ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if Disjoint n.primeFactors E then xat z n else 0,by simp⟩
@[simp] theorem xkx (E:Finset ℕ) (z:ℝ) :
    xam E z 1=1:=by simp [xam]
theorem xen (E:Finset ℕ) (z:ℝ) :
    (xam E z).IsMultiplicative:=by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨xkx E z,fun {m n} hm hn hmn => ?_⟩
  simp only [xam,coe_mk,Nat.primeFactors_mul hm hn,
    disjoint_union_left,(xeG z).2 hmn,
    ite_zero_mul_ite_zero]
theorem xeJ (z:ℝ) {p k:ℕ} (hp:p.Prime) (hk:k ≠ 0) :
    xat z (p^k)=if k=1 then z else 0:=by
  by_cases hk1:k=1
  · simp [hk1,xat,hp.squarefree,cardFactors_apply_prime hp]
  · have hsq : ¬Squarefree (p^k):=by
      rw [Nat.squarefree_pow_iff hp.ne_one hk]
      simp [hk1]
    simp [xat,hsq,hk1]
theorem xcz (E:Finset ℕ) (z:ℝ) {p k:ℕ}
    (hp:p.Prime) (hk:k ≠ 0) :
    xad E z (p^k)=if p ∈ E then (-z)^k else 0:=by
  rw [xad,coe_mk,if_neg (pow_ne_zero k hp.ne_zero),
    Nat.primeFactors_pow p hk,hp.primeFactors]
  simp [cardFactors_apply_prime_pow hp]
theorem xky (E:Finset ℕ) (z:ℝ) {p k:ℕ}
    (hp:p.Prime) (hk:k ≠ 0) :
    xam E z (p^k) =
      if p ∈ E then 0 else if k=1 then z else 0:=by
  simp [xam,Nat.primeFactors_pow p hk,hp.primeFactors,
    xeJ z hp hk]
theorem xlN (z:ℝ) (h:ArithmeticFunction ℝ)
    {p k:ℕ} (hp:p.Prime) (hk:k ≠ 0) :
    (xat z*h) (p^k)=h (p^k)+z*h (p^(k - 1)):=by
  rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => xat z a*h b),
    Nat.sum_divisors_prime_pow hp,
    Finset.sum_range_succ']
  simp only [pow_zero,xeI,one_mul,Nat.div_one]
  have hpdiv:p^k/p=p^(k - 1):=by
    have hh:=Nat.pow_div (m:=k) (n:=1) (by omega:1≤ k) hp.pos
    simpa only [pow_one] using hh
  simp_rw [xeJ z hp (Nat.succ_ne_zero _)]
  simp [hk,hpdiv,add_comm]
theorem xeH (E:Finset ℕ) (z:ℝ) :
    xat z*xad E z=xam E z:=by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((xeG z).mul (xez E z))
    _ (xen E z)).mpr
  intro p k hp
  by_cases hk:k=0
  · simp [hk]
  rw [xlN z _ hp hk,
    xcz E z hp hk,xky E z hp hk]
  by_cases hpE:p ∈ E
  · simp only [hpE,if_pos]
    by_cases hk1:k=1
    · simp [hk1]
    · rw [xcz E z hp (by omega)]
      simp only [hpE,if_pos]
      have hpow:k=(k - 1)+1:=by omega
      nth_rw 1 [hpow]
      rw [pow_succ]
      ring
  · simp only [hpE,↓reduceIte,zero_add]
    by_cases hk1:k=1
    · simp [hk1]
    · rw [xcz E z hp (by omega)]
      simp [hpE,hk1]
theorem xkA (E:Finset ℕ) (z:ℝ) (N:ℕ) :
    (∑ n ∈ Ioc 0 N,xam E z n) =
      ∑ v ∈ Ioc 0 N,xad E z v *
        ∑ m ∈ Ioc 0 (N/v),xat z m:=by
  rw [← xeH,mul_comm]
  exact sum_Ioc_mul_eq_sum_sum _ _ _
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xbG (z Y:ℝ):ℝ:=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊,xat z n
noncomputable def xao (z:ℝ):ℝ:=
  (∏' p : {p:ℕ // p.Prime},
    (1+z/(p.val:ℝ))*(1 - 1/(p.val:ℝ))^z)/Real.Gamma z
namespace PI
def xar:Prop:=
  ∀ z:ℝ,z=1/4 ∨ z=1/2 →
    ∃ c:ℕ → ℝ,c 0=xao z ∧ 0 < c 0 ∧
      ∀ H:ℕ,∃ C:ℝ,0≤ C ∧ ∀ Y:ℝ,3≤ Y →
        |xbG z Y -
          Y * ∑ j ∈ range (H+1),c j*(Real.log Y)^(z - 1 - j)| ≤
            C*Y*(Real.log Y)^(z - 2 - H)
def xac:Prop:=
  ∃ M C:ℝ,0≤ C ∧ ∀ x:ℝ,2≤ x →
    |(∑ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ)) -
      Real.log (Real.log x) - M| ≤ C/Real.log x
def xau:Prop:=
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
theorem xiM {a b:ℝ} (hab:a < b) :
    Tendsto (fun B:ℝ => B^a/B^b) atTop (𝓝 0):=by
  have h:=tendsto_rpow_neg_atTop (sub_pos.mpr hab)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
  rw [← Real.rpow_sub hB]
  congr 1
  ring
theorem xiI {k:ℕ} (hk:k < 1000) :
    Tendsto (fun B:ℝ => B^k/B^(1000:ℕ)) atTop (𝓝 0):=by
  have h:(k:ℝ) < (1000:ℝ):=by exact_mod_cast hk
  have hlim:=xiM h
  change Tendsto (fun B:ℝ => B^(k:ℝ)/B^((1000:ℕ):ℝ))
    atTop (𝓝 0) at hlim
  simpa only [Real.rpow_natCast] using hlim
theorem xbB (r:ℝ) {s:ℝ} (hs:0 < s) :
    Tendsto (fun B:ℝ => (Real.log B)^r/B^s) atTop (𝓝 0):=
  (isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology BigOperators
noncomputable def xal (N y:ℝ):Finset ℕ:=
  (Nat.primesLE ⌊N⌋₊).filter (fun p => y < (p:ℝ))
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xaQ (x:ℝ):ℝ:=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊,1/(p:ℝ)
theorem xcf (N:ℕ) :
    Nat.primesLE N=(Icc 2 N).filter Nat.Prime:=by
  apply Finset.ext
  intro p
  simp only [Nat.mem_primesLE,mem_filter,mem_Icc]
  constructor
  · rintro ⟨hle,hp⟩
    exact ⟨⟨hp.two_le,hle⟩,hp⟩
  · rintro ⟨⟨_,hle⟩,hp⟩
    exact ⟨hle,hp⟩
theorem xhT {N y:ℝ} (hy:0≤ y) :
    xal N y=Nat.primesLE ⌊N⌋₊ \ Nat.primesLE ⌊y⌋₊:=by
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff]
  simp only [xal,Finset.mem_filter,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpN,hp⟩,hpy⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    rintro ⟨hpy',_⟩
    exact (not_le_of_gt hpy) ((Nat.le_floor_iff hy).mp hpy')
  · rintro ⟨⟨hpN,hp⟩,hnot⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    by_contra h
    exact hnot ⟨Nat.le_floor (le_of_not_gt h),hp⟩
theorem xhU {N y:ℝ} (hy:0≤ y) (hyN:y≤ N) :
    (∑ p ∈ xal N y,1/(p:ℝ))=xaQ N - xaQ y:=by
  have hsub:Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊N⌋₊:=by
    intro p hp
    obtain ⟨hpy,hp⟩:=Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpy.trans (Nat.floor_mono hyN),hp⟩
  rw [xhT hy]
  exact eq_sub_of_add_eq (sum_sdiff hsub)
namespace PI
def xeU:Prop:=
  ∃ C:ℝ,0≤ C ∧ ∀ t:ℝ,2≤ t →
    (Nat.primeCounting ⌊t⌋₊ : ℝ)≤ C*t/Real.log t
end PI
end JD
end OAI

namespace OAI
namespace JD
open scoped BigOperators
noncomputable def xak {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (S:Finset α):ℝ:=
  (∏ p ∈ S,q p) * ∏ p ∈ P \ S,(1 - q p)
theorem xck {α:Type*} [DecidableEq α]
    {P S:Finset α} {q:α → ℝ} (hS:S ⊆ P)
    (hq : ∀ p ∈ P,0≤ q p ∧ q p≤1) :
    0≤ xak P q S:=by
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun p hp => (hq p (hS hp)).1)
  · exact Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hq p
      (Finset.mem_sdiff.mp hp).1).2)
theorem xdv {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) :
    ∑ S ∈ P.powerset,xak P q S=1:=by
  simp only [xak]
  rw [← Finset.prod_add]
  simp
theorem xcH {α:Type*} [DecidableEq α]
    (P:Finset α) (q v:α → ℝ) :
    ∑ S ∈ P.powerset,xak P q S*(∏ p ∈ S,v p) =
      ∏ p ∈ P,(1 - q p+q p*v p):=by
  calc
    _ = ∑ S ∈ P.powerset,
        (∏ p ∈ S,q p*v p) * ∏ p ∈ P \ S,(1 - q p):=by
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.prod_mul_distrib]
      unfold xak
      ring
    _ = _:=by rw [← Finset.prod_add]; congr 1; ext p; ring
theorem xcT {P:Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    {S T:Finset ℕ} (hS:S ⊆ P) (hT:T ⊆ P)
    (heq:(∏ p ∈ S,p) = ∏ p ∈ T,p):S=T:=by
  have hSF:=Nat.primeFactors_prod (fun p hp => hP p (hS hp))
  have hTF:=Nat.primeFactors_prod (fun p hp => hP p (hT hp))
  rw [← hSF,← hTF,heq]
noncomputable def xbD (P:Finset ℕ) (z:ℝ) (n:ℕ):ℝ:=
  ∑ S ∈ P.powerset,if (∏ p ∈ S,p)=n then
    xak P (fun p => z/p) S else 0
theorem xjd {P S:Finset ℕ} (z:ℝ)
    (hP : ∀ p ∈ P,p.Prime) (hS:S ⊆ P) :
    xbD P z (∏ p ∈ S,p) =
      xak P (fun p => z/p) S:=by
  classical
  unfold xbD
  rw [Finset.sum_eq_single S]
  · simp
  · intro T hT hTS
    have hne:(∏ p ∈ T,p) ≠ ∏ p ∈ S,p:=
      fun heq => hTS (xcT hP (Finset.mem_powerset.mp hT) hS heq)
    simp [hne]
  · intro hn
    exact False.elim (hn (Finset.mem_powerset.mpr hS))
theorem xjf {P:Finset ℕ} (z:ℝ) (n:ℕ)
    (hn:n ∉ P.powerset.image (fun S => ∏ p ∈ S,p)) :
    xbD P z n=0:=by
  classical
  apply Finset.sum_eq_zero
  intro S hS
  have hne:(∏ p ∈ S,p) ≠ n:=fun heq =>
    hn (Finset.mem_image.mpr ⟨S,hS,heq⟩)
  simp [hne]
end JD
end OAI

namespace OAI
namespace JD
open scoped BigOperators
noncomputable def xbr {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    (a : ∀ i,Ω i → ℝ) (x : ∀ i,Ω i):ℝ:=∏ i,a i (x i)
noncomputable def xbb (q:ℝ) (b:Bool):ℝ:=if b then q else 1 - q
noncomputable def xaV {α:Type*} [DecidableEq α] (P:Finset α) :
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
theorem xdu {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (S:P.powerset) :
    xbr (fun (i:P) => xbb (q i.val)) (xaV P S) =
      xak P q S.val:=by
  classical
  have hp:xbr (fun (i:P) => xbb (q i.val))
      (xaV P S) = ∏ i:P,if i.val ∈ S.val then q i.val else 1 - q i.val:=by
    unfold xbr
    apply Finset.prod_congr rfl
    intro i _
    simp [xbb,xaV]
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
open Finset
theorem xeQ (Q:Finset ℕ) {N:ℕ} (hN:N ≠ 0)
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
theorem xcR {x:ℝ} (hx:0≤ x) (hxhalf:x≤1/2) :
    |Real.log (1 - x)+x| ≤ 2*x^2:=by
  have habs : |x| < 1:=by rw [abs_of_nonneg hx]; linarith
  have h:=Real.abs_log_sub_add_sum_range_le habs 1
  have hbase : |Real.log (1 - x)+x| ≤ x^2/(1 - x):=by
    simpa [abs_of_nonneg hx,add_comm] using h
  have hden:0 < 1 - x:=by linarith
  apply hbase.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith [sq_nonneg x,mul_nonneg (sq_nonneg x) (show 0≤1 - 2*x by linarith)]
theorem xht {ι:Type*} (P:Finset ι) (x:ι → ℝ)
    (hx : ∀ i ∈ P,0≤ x i ∧ x i≤1/2) :
    |Real.log (∏ i ∈ P,(1 - x i)) + ∑ i ∈ P,x i| ≤ 2 * ∑ i ∈ P,(x i)^2:=by
  rw [Real.log_prod (fun i hi => by linarith [(hx i hi).2]),← sum_add_distrib]
  calc
    _ ≤ ∑ i ∈ P,|Real.log (1 - x i)+x i|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ P,2*(x i)^2:=sum_le_sum fun i hi =>
      xcR (hx i hi).1 (hx i hi).2
    _ = _:=(mul_sum _ _ _).symm
theorem xef (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    {z:ℝ} (hz:0≤ z) (hz1:z≤1) {N:ℕ} (hN:N ≠ 0)
    (hcut : ∀ p ∈ P,N < p) :
    |Real.log (∏ p ∈ P,(1 - z/(p:ℝ)))+z * ∑ p ∈ P,1/(p:ℝ)| ≤
      2*z^2/(N:ℝ):=by
  have hx (p:ℕ) (hp:p ∈ P):0≤ z/(p:ℝ) ∧ z/(p:ℝ)≤1/2:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).pos
    have hp2:(2:ℝ)≤ p:=by exact_mod_cast (hP p hp).two_le
    exact ⟨div_nonneg hz hp0.le,(div_le_iff₀ hp0).mpr (by linarith)⟩
  have h:=xht P (fun p => z/(p:ℝ)) hx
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
        (mul_le_mul_of_nonneg_left (xeQ P hN hcut) (sq_nonneg z))
        (by norm_num)
    _ = _:=by ring
theorem xcq {ι:Type*} (P:Finset ι) (x:ι → ℝ)
    (hx : ∀ i ∈ P,0≤ x i ∧ x i≤1/2) :
    (∏ i ∈ P,(1 - x i)⁻¹)≤ Real.exp (2 * ∑ i ∈ P,x i):=by
  have hpoint (i:ι) (hi:i ∈ P):(1 - x i)⁻¹≤ Real.exp (2*x i):=by
    have hpos:0 < 1 - x i:=by linarith [(hx i hi).2]
    have herr:=xcR (hx i hi).1 (hx i hi).2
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
noncomputable def xai (P:Finset ℕ) (z:ℝ):ℝ:=
  ∏ p ∈ P,(1 - z/(p:ℝ))
theorem xcU
    (hM:PI.xac) :
    ∃ C:ℝ,0≤ C ∧ ∀ X Y:ℝ,2≤ X → X≤ Y →
      |(∑ p ∈ xal Y X,1/(p:ℝ)) -
        (Real.log (Real.log Y) - Real.log (Real.log X))| ≤
        C/Real.log Y+C/Real.log X:=by
  obtain ⟨M,C,hC,hbound⟩:=hM
  refine ⟨C,hC,fun X Y hX hXY => ?_⟩
  have hY:2≤ Y:=hX.trans hXY
  have h₁ : |xaQ X - Real.log (Real.log X) - M| ≤ C/Real.log X:=by
    simpa [xaQ,xcf] using hbound X hX
  have h₂ : |xaQ Y - Real.log (Real.log Y) - M| ≤ C/Real.log Y:=by
    simpa [xaQ,xcf] using hbound Y hY
  rw [xhU (by linarith) hXY]
  calc
    _ = |(xaQ Y - Real.log (Real.log Y) - M) -
        (xaQ X - Real.log (Real.log X) - M)|:=by congr 1; ring
    _ ≤ |xaQ Y - Real.log (Real.log Y) - M| +
        |xaQ X - Real.log (Real.log X) - M|:=abs_sub _ _
    _ ≤ _:=add_le_add h₂ h₁
theorem xiR
    (hM:PI.xac) :
    ∃ C:ℝ,0≤ C ∧ ∀ (N:ℕ) (Y z:ℝ),2≤ N → (N:ℝ)≤ Y →
      0≤ z → z≤1 →
      |Real.log (xai (xal Y N) z) +
        z*Real.log (Real.log Y/Real.log N)| ≤
        2*z^2/(N:ℝ)+z*(C/Real.log Y+C/Real.log N):=by
  obtain ⟨C,hC,hinterval⟩:=xcU hM
  refine ⟨C,hC,fun N Y z hN hNY hz hz1 => ?_⟩
  have hNreal:(2:ℝ)≤ N:=by exact_mod_cast hN
  have hlogN:0 < Real.log N:=Real.log_pos (by linarith)
  have hlogY:0 < Real.log Y:=Real.log_pos (by linarith)
  have hP : ∀ p ∈ xal Y (N:ℝ),p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hcut : ∀ p ∈ xal Y (N:ℝ),N < p:=by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2
  have h₁:=xef (xal Y N) hP hz hz1
    (show N ≠ 0 by omega) hcut
  have h₂:=hinterval (N:ℝ) Y hNreal hNY
  have hlog:Real.log (Real.log Y/Real.log N) =
      Real.log (Real.log Y) - Real.log (Real.log N):=
    Real.log_div hlogY.ne' hlogN.ne'
  let S:=∑ p ∈ xal Y (N:ℝ),1/(p:ℝ)
  change |Real.log (xai (xal Y N) z)+z*Real.log (Real.log Y/Real.log N)| ≤ _
  calc
    _ = |(Real.log (xai (xal Y N) z)+z*S) +
        z*(Real.log (Real.log Y/Real.log N) - S)|:=by congr 1; ring
    _ ≤ |Real.log (xai (xal Y N) z)+z*S| +
        |z*(Real.log (Real.log Y/Real.log N) - S)|:=abs_add_le _ _
    _≤2*z^2/(N:ℝ)+z*(C/Real.log Y+C/Real.log N):=by
      apply add_le_add h₁
      rw [abs_mul,abs_of_nonneg hz,abs_sub_comm,hlog]
      exact mul_le_mul_of_nonneg_left h₂ hz
theorem xiS
    (hM:PI.xac)
    (N:ℕ → ℕ) (Y:ℕ → ℝ) (hN:Tendsto N atTop atTop)
    (hY:Tendsto Y atTop atTop) (hNY : ∀ᶠ B in atTop,(N B:ℝ)≤ Y B)
    {z:ℝ} (hz:0≤ z) (hz1:z≤1) :
    Tendsto (fun B => xai (xal (Y B) (N B)) z *
      (Real.log (Y B)/Real.log (N B))^z) atTop (𝓝 1):=by
  obtain ⟨C,_,hbound⟩:=xiR hM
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
  let E:=fun B => Real.log (xai (xal (Y B) (N B)) z) +
    z*Real.log (Real.log (Y B)/Real.log (N B))
  have hE:Tendsto E atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
    filter_upwards [hN.eventually (eventually_ge_atTop 2),hNY] with B hNB hNYB
    simpa [E,Real.norm_eq_abs] using hbound (N B) (Y B) z hNB hNYB hz hz1
  have hexp:=Real.continuous_exp.continuousAt.tendsto.comp hE
  have heq:(fun B => Real.exp (E B)) =ᶠ[atTop]
      (fun B => xai (xal (Y B) (N B)) z *
        (Real.log (Y B)/Real.log (N B))^z):=by
    filter_upwards [hN.eventually (eventually_ge_atTop 2),hNY] with B hNB hNYB
    have hN2:(2:ℝ)≤ N B:=by exact_mod_cast hNB
    have hlogN:0 < Real.log (N B):=Real.log_pos (by linarith)
    have hlogY:0 < Real.log (Y B):=Real.log_pos (by linarith)
    have hprod:0 < xai (xal (Y B) (N B)) z:=by
      apply prod_pos
      intro p hp
      have hprime:=(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
      have hp0:(0:ℝ) < p:=by exact_mod_cast hprime.pos
      have hp2:(2:ℝ)≤ p:=by exact_mod_cast hprime.two_le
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
noncomputable def xbe (P:Finset ℕ) (q:ℕ → ℝ) (S:Finset ℕ):ℝ:=
  (∏ p ∈ P,(1 - q p)) * ∏ p ∈ S,q p
theorem xmD {P S:Finset ℕ} (q:ℕ → ℝ) (hS:S ⊆ P) :
    xbe P q S=xak P q S * ∏ p ∈ S,(1 - q p):=by
  unfold xbe xak
  rw [← prod_sdiff hS (f:=fun p => 1 - q p)]
  ring
end JD
end OAI

namespace OAI
namespace JD
open Finset ArithmeticFunction
theorem xjh (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
    Squarefree (∏ p ∈ S,p):=by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
  · exact fun p hp => (hS p hp).squarefree
theorem xjg (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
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
theorem xmC {P S E:Finset ℕ} (z:ℝ)
    (hP : ∀ p ∈ P,p.Prime) (hS:S ⊆ P) (hE:Disjoint S E) :
    xbe P (fun p => z/p) S =
      xai P z*xam E z (∏ p ∈ S,p)/(∏ p ∈ S,p:ℕ):=by
  have hSP : ∀ p ∈ S,p.Prime:=fun p hp => hP p (hS hp)
  have hrough:xam E z (∏ p ∈ S,p)=z^S.card:=by
    simp only [xam,ArithmeticFunction.coe_mk,Nat.primeFactors_prod hSP,
      hE,if_pos,xat,xjh S hSP,
      xjg S hSP]
  rw [hrough]
  simp only [xbe,xai,prod_div_distrib,prod_const,Nat.cast_prod]
  ring
noncomputable def xcD (P:Finset ℕ) (z:ℝ) (n:ℕ):ℝ:=
  ∑ S ∈ P.powerset,if (∏ p ∈ S,p)=n then
    xbe P (fun p => z/p) S else 0
theorem xeT {P S:Finset ℕ} (z:ℝ)
    (hP : ∀ p ∈ P,p.Prime) (hS:S ⊆ P) :
    xcD P z (∏ p ∈ S,p)=xbe P (fun p => z/p) S:=by
  classical
  unfold xcD
  rw [sum_eq_single S]
  · simp
  · intro T hT hTS
    have hne:(∏ p ∈ T,p) ≠ ∏ p ∈ S,p:=
      fun heq => hTS (xcT hP (mem_powerset.mp hT) hS heq)
    simp [hne]
  · intro hn
    exact False.elim (hn (mem_powerset.mpr hS))
theorem xmA {P:Finset ℕ} (z:ℝ) (n:ℕ)
    (hn:n ∉ P.powerset.image (fun S => ∏ p ∈ S,p)) :
    xcD P z n=0:=by
  classical
  apply sum_eq_zero
  intro S hS
  have hne:(∏ p ∈ S,p) ≠ n:=fun heq => hn (mem_image.mpr ⟨S,hS,heq⟩)
  simp [hne]
theorem xmB {U:ℝ} {N n:ℕ}
    (hnU:(n:ℝ)≤ U) (z:ℝ) :
    xcD (xal U N) z n =
      xai (xal U N) z*xam (Nat.primesLE N) z n/n:=by
  classical
  let P:=xal U N
  have hP : ∀ p ∈ P,p.Prime:=fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  by_cases hn:n ∈ P.powerset.image (fun S => ∏ p ∈ S,p)
  · obtain ⟨S,hSP,hSn⟩:=mem_image.mp hn
    have hS:S ⊆ P:=mem_powerset.mp hSP
    have hd:Disjoint S (Nat.primesLE N):=by
      apply disjoint_left.mpr
      intro p hp hsmall
      have hgt:(N:ℝ) < p:=(mem_filter.mp (hS hp)).2
      have hle:p≤ N:=(Nat.mem_primesLE.mp hsmall).1
      exact (not_lt_of_ge (by exact_mod_cast hle)) hgt
    rw [← hSn,xeT z hP hS]
    exact xmC z hP hS hd
  · rw [xmA z n hn]
    by_cases hd:Disjoint n.primeFactors (Nat.primesLE N)
    · by_cases hsq:Squarefree n
      · have hsub:n.primeFactors ⊆ P:=by
          intro p hp
          have hpprime:=Nat.prime_of_mem_primeFactors hp
          have hpn:p≤ n:=Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)
          have hpU:(p:ℝ)≤ U:=(by exact_mod_cast hpn:(p:ℝ)≤ n).trans hnU
          have hpN:N < p:=by
            by_contra hnot
            exact disjoint_left.mp hd hp (Nat.mem_primesLE.mpr ⟨by omega,hpprime⟩)
          exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpU,hpprime⟩,by exact_mod_cast hpN⟩
        exact False.elim (hn (mem_image.mpr ⟨n.primeFactors,mem_powerset.mpr hsub,
          Nat.prod_primeFactors_of_squarefree hsq⟩))
      · simp [xam,hd,xat,hsq]
    · simp [xam,hd]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xaN (z:ℝ) (p:ℕ):ℝ:=
  (1+z/(p:ℝ))*(1 - 1/(p:ℝ))^z
noncomputable def xbd (z:ℝ) (n:ℕ):ℝ:=
  if n.Prime then xaN z n else 1
theorem xhY {x:ℝ} (hx:0≤ x) (hxhalf:x≤1/2) :
    |Real.log (1+x) - x| ≤ 2*x^2:=by
  have h:=Real.abs_log_sub_add_sum_range_le
    (show |-x| < 1 by rw [abs_neg,abs_of_nonneg hx]; linarith) 1
  have hbase : |Real.log (1+x) - x| ≤ x^2/(1 - x):=by
    simpa [abs_neg,abs_of_nonneg hx,sub_neg_eq_add,sub_eq_add_neg,add_comm] using h
  apply hbase.trans
  apply (div_le_iff₀ (show 0 < 1 - x by linarith)).mpr
  nlinarith [mul_nonneg (sq_nonneg x) (show 0≤1 - 2*x by linarith)]
theorem xlJ {z:ℝ} (hz:0≤ z) {p:ℕ} (hp:p.Prime) :
    0 < xaN z p:=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
  have hp1:(1:ℝ) < p:=by exact_mod_cast hp.one_lt
  apply mul_pos
  · have h:=div_nonneg hz hp0.le
    linarith
  · apply Real.rpow_pos_of_pos
    have h:=(div_lt_one hp0).mpr hp1
    linarith
theorem xlI {z:ℝ} (hz:0≤ z) (hz1:z≤1)
    {p:ℕ} (hp:p.Prime) :
    |Real.log (xaN z p)| ≤ 4/(p:ℝ)^2:=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
  have hp1:(1:ℝ) < p:=by exact_mod_cast hp.one_lt
  have hp2:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
  have hsub:0 < 1 - 1/(p:ℝ):=by
    have h:=(div_lt_one hp0).mpr hp1
    linarith
  have hadd:0 < 1+z/(p:ℝ):=by positivity
  have hfrac:z/(p:ℝ)≤1/2:=(div_le_iff₀ hp0).mpr (by linarith)
  have hrec:1/(p:ℝ)≤1/2:=(div_le_iff₀ hp0).mpr (by linarith)
  have h₁:=xhY (div_nonneg hz hp0.le) hfrac
  have h₂:=xcR (by positivity:(0:ℝ)≤1/p) hrec
  have heq:Real.log (xaN z p) =
      (Real.log (1+z/(p:ℝ)) - z/p)+z *
        (Real.log (1 - 1/(p:ℝ))+1/p):=by
    rw [xaN,Real.log_mul hadd.ne' (Real.rpow_pos_of_pos hsub z).ne',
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
theorem xec {z:ℝ} (hz:0≤ z) (n:ℕ) :
    0 < xbd z n:=by
  by_cases hn:n.Prime
  · simpa only [xbd,if_pos hn] using xlJ hz hn
  · simp [xbd,hn]
theorem xeb {z:ℝ} (hz:0≤ z) (hz1:z≤1) :
    Summable (fun n => Real.log (xbd z n)):=by
  have hsum:=(Real.summable_one_div_nat_pow.mpr (by norm_num:1 < (2:ℕ))).mul_left 4
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hsum
  intro n
  rw [Real.norm_eq_abs]
  by_cases hn:n.Prime
  · simpa only [xbd,if_pos hn,mul_one_div] using xlI hz hz1 hn
  · simp [xbd,hn]
theorem xiO {z:ℝ} (hz:0≤ z) (hz1:z≤1) :
    Multipliable (xbd z):=
  Real.multipliable_of_summable_log (xec hz) (xeb hz hz1)
theorem xlM {z:ℝ} (hz:0≤ z) (hz1:z≤1) :
    0 < ∏' n:ℕ,xbd z n:=by
  rw [← Real.rexp_tsum_eq_tprod (xec hz) (xeb hz hz1)]
  exact Real.exp_pos _
theorem xeF (z:ℝ) :
    (∏' n:ℕ,xbd z n) =
      ∏' p : {p:ℕ // p.Prime},xaN z p:=by
  calc
    _ = ∏' n:ℕ,({p:ℕ | p.Prime}.mulIndicator (xaN z)) n:=by
      apply tprod_congr
      intro n
      by_cases hn:n.Prime <;> simp [xbd,Set.mulIndicator,hn]
    _ = _:=(tprod_subtype {p:ℕ | p.Prime} (xaN z)).symm
theorem xlK (z:ℝ) (N:ℕ) :
    (∏ n ∈ range (N+1),xbd z n) =
      ∏ p ∈ Nat.primesLE N,xaN z p:=by
  have hset:(range (N+1)).filter Nat.Prime=Nat.primesLE N:=by
    ext p
    simp only [mem_filter,mem_range,Nat.mem_primesLE]
    constructor
    · rintro ⟨hpN,hp⟩
      exact ⟨by omega,hp⟩
    · rintro ⟨hpN,hp⟩
      exact ⟨by omega,hp⟩
  simp only [xbd]
  rw [← prod_filter,hset]
theorem xlL {z:ℝ} (hz:0≤ z) (hz1:z≤1) :
    Tendsto (fun N => ∏ p ∈ Nat.primesLE N,xaN z p)
      atTop (𝓝 (∏' p : {p:ℕ // p.Prime},xaN z p)):=by
  have h:=(xiO hz hz1).tendsto_prod_tprod_nat.comp
    (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,xlK,xeF] using h
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem squarefreeWeight_abs_le_one {z:ℝ} (hz:0≤ z) (hz1:z≤1) (n:ℕ) :
    |xat z n| ≤ 1:=by
  unfold xat
  simp only [ArithmeticFunction.coe_mk]
  split_ifs
  · rw [abs_of_nonneg (pow_nonneg hz _)]
    exact pow_le_one₀ hz hz1
  · norm_num
theorem xlO {z:ℝ} (hz:0≤ z) (hz1:z≤1) (N:ℕ) :
    |∑ n ∈ Ioc 0 N,xat z n| ≤ N:=by
  calc
    _ ≤ ∑ n ∈ Ioc 0 N,|xat z n|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Ioc 0 N,(1:ℝ):=sum_le_sum fun n _ => squarefreeWeight_abs_le_one hz hz1 n
    _ = _:=by simp
noncomputable def xbw (E:Finset ℕ) (z:ℝ) (N V:ℕ):ℝ:=
  ∑ v ∈ Ioc V N,xad E z v *
    ∑ m ∈ Ioc 0 (N/v),xat z m
theorem xkj (E:Finset ℕ) {z:ℝ}
    (hz:0≤ z) (hz1:z≤1) (N V:ℕ) :
    |xbw E z N V| ≤
      (N:ℝ) * ∑ v ∈ Ioc V N,|xad E z v| / (v:ℝ):=by
  unfold xbw
  calc
    _ ≤ ∑ v ∈ Ioc V N,|xad E z v *
        ∑ m ∈ Ioc 0 (N/v),xat z m|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ Ioc V N,(N:ℝ)*(|xad E z v| / v):=by
      apply sum_le_sum
      intro v hv
      have hvpos:0 < v:=(mem_Ioc.mp hv).1.trans_le' (Nat.zero_le V)
      have hvpos' : (0:ℝ) < v:=by exact_mod_cast hvpos
      have hfloor:((N/v:ℕ):ℝ)≤(N:ℝ)/v:=by
        apply (le_div_iff₀ hvpos').mpr
        exact_mod_cast Nat.div_mul_le_self N v
      rw [abs_mul]
      calc
        _ ≤ |xad E z v| * ((N/v:ℕ):ℝ):=
          mul_le_mul_of_nonneg_left (xlO hz hz1 _) (abs_nonneg _)
        _ ≤ |xad E z v| * ((N:ℝ)/v):=
          mul_le_mul_of_nonneg_left hfloor (abs_nonneg _)
        _ = _:=by ring
    _ = _:=(mul_sum _ _ _).symm
theorem xdM {ι:Type*} (s:Finset ι) (v a:ι → ℝ)
    {V ε:ℝ} (hV:0 < V) (hε:0 ≤ ε)
    (hv : ∀ i ∈ s,V≤ v i) (ha : ∀ i ∈ s,0≤ a i) :
    (∑ i ∈ s,a i/v i) ≤
      (∑ i ∈ s,a i/(v i)^(1 - ε))/V^ε:=by
  have hVpow:0 < V^ε:=Real.rpow_pos_of_pos hV _
  apply (le_div_iff₀ hVpow).mpr
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have hvi:0 < v i:=hV.trans_le (hv i hi)
  have hpow:V^ε≤(v i)^ε:=Real.rpow_le_rpow hV.le (hv i hi) hε
  calc
    a i/v i*V^ε≤ a i/v i*(v i)^ε:=
      mul_le_mul_of_nonneg_left hpow (div_nonneg (ha i hi) hvi.le)
    _=a i/(v i)^(1 - ε):=by
      rw [Real.rpow_sub hvi,Real.rpow_one]
      field_simp
theorem xkk (E:Finset ℕ) {z ε:ℝ}
    (hz:0≤ z) (hz1:z≤1) (hε:0 ≤ ε) (N V:ℕ) (hV:0 < V) :
    |xbw E z N V| ≤
      ((N:ℝ)/(V:ℝ)^ε) *
        ∑ v ∈ Ioc V N,|xad E z v| / (v:ℝ)^(1 - ε):=by
  have hV' : (0:ℝ) < V:=by exact_mod_cast hV
  have h:=xdM (Ioc V N) (fun v:ℕ => (v:ℝ))
    (fun v => |xad E z v|) hV' hε
    (fun v hv => by exact_mod_cast (mem_Ioc.mp hv).1.le)
    (fun _ _ => abs_nonneg _)
  calc
    _≤(N:ℝ) * ∑ v ∈ Ioc V N,|xad E z v| / (v:ℝ):=
      xkj E hz hz1 N V
    _≤(N:ℝ)*((∑ v ∈ Ioc V N,|xad E z v| /
        (v:ℝ)^(1 - ε))/(V:ℝ)^ε):=
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xaE (E:Finset ℕ) (z s:ℝ) (n:ℕ):ℝ:=
  xad E z n/(n:ℝ)^s
@[simp] theorem xlB (E:Finset ℕ) (z s:ℝ) :
    xaE E z s 1=1:=by
  simp [xaE]
theorem xlA (E:Finset ℕ) (z s:ℝ) {m n:ℕ}
    (hmn:m.Coprime n) :
    xaE E z s (m*n) =
      xaE E z s m*xaE E z s n:=by
  simp only [xaE,(xez E z).map_mul_of_coprime hmn,
    Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring
theorem xeB (E:Finset ℕ) (z s:ℝ) {p:ℕ}
    (hp:p.Prime) (k:ℕ) :
    xaE E z s (p^k) =
      (if p ∈ E then -z/(p:ℝ)^s else 0)^k:=by
  by_cases hk:k=0
  · simp [hk]
  simp only [xaE,xcz E z hp hk,Nat.cast_pow,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg p),mul_comm (k:ℝ) s,
    Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  split_ifs <;> simp [div_pow,hk]
theorem xeC (E:Finset ℕ) {z s:ℝ}
    (hz : |z| < 1) (hs:0≤ s) {p:ℕ} (hp:p.Prime) :
    ‖(if p ∈ E then -z/(p:ℝ)^s else 0)‖ < 1:=by
  by_cases hpE:p ∈ E
  · have hp1:(1:ℝ)≤ p:=by exact_mod_cast hp.one_lt.le
    have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
    have hpow:(1:ℝ)≤(p:ℝ)^s:=Real.one_le_rpow hp1 hs
    simp only [hpE,if_pos,Real.norm_eq_abs,abs_div,abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos hp0 s)]
    exact (div_lt_one (Real.rpow_pos_of_pos hp0 s)).mpr (hz.trans_le hpow)
  · simp [hpE]
theorem xlC (E:Finset ℕ) (z s:ℝ) :
    Function.support (xaE E z s) ⊆ Nat.factoredNumbers E:=by
  intro n hn
  rw [Function.mem_support] at hn
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
  have hn0:n ≠ 0:=by
    intro h
    subst n
    simp [xaE] at hn
  refine ⟨hn0,?_⟩
  by_contra h
  simp [xaE,xad,hn0,h] at hn
theorem xey (E:Finset ℕ) {z s:ℝ}
    (hz : |z| < 1) (hs:0≤ s) :
    Summable (fun n => ‖xaE E z s n‖) ∧
      HasSum (xaE E z s)
        (∏ p ∈ E with p.Prime,(1+z/(p:ℝ)^s)⁻¹):=by
  have hlocal : ∀ {p:ℕ},p.Prime →
      Summable (fun k => ‖xaE E z s (p^k)‖):=by
    intro p hp
    simp_rw [xeB E z s hp]
    exact summable_norm_geometric_of_norm_lt_one
      (xeC E hz hs hp)
  obtain ⟨hnorm,hsum⟩:=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      (xlB E z s) (xlA E z s) hlocal E
  have hsupport:=xlC E z s
  have habs_support:Function.support (fun n => ‖xaE E z s n‖) ⊆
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
  simp_rw [xeB E z s hprime]
  rw [(hasSum_geometric_of_norm_lt_one
    (xeC E hz hs hprime)).tsum_eq]
  simp [mem_of_mem_filter p hp,sub_eq_add_neg,neg_div]
theorem xly (E:Finset ℕ) {z:ℝ} (hz : |z| < 1) :
    HasSum (fun n => xad E z n/(n:ℝ))
      (∏ p ∈ E with p.Prime,(1+z/(p:ℝ))⁻¹):=by
  have h:=(xey E hz (by norm_num:(0:ℝ)≤1)).2
  have hf:xaE E z 1=fun n => xad E z n/(n:ℝ):=by
    funext n
    simp [xaE]
  rw [hf] at h
  simpa using h
theorem xlz (E:Finset ℕ) {z:ℝ} (hz:0≤ z)
    (s:ℝ) (n:ℕ) :
    |xaE E z s n| = xaE E (-z) s n:=by
  simp only [xaE,abs_div,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s),
    xad,ArithmeticFunction.coe_mk]
  split_ifs <;> simp [abs_pow,abs_neg,abs_of_nonneg hz]
theorem xdg (E:Finset ℕ) {z s:ℝ}
    (hz:0≤ z) (hz1:z < 1) (hs:0≤ s) :
    HasSum (fun n => |xad E z n| / (n:ℝ)^s)
      (∏ p ∈ E with p.Prime,(1 - z/(p:ℝ)^s)⁻¹):=by
  have hz' : |-z| < 1:=by simpa [abs_of_nonneg hz] using hz1
  have h:=(xey E hz' hs).2
  have hf:xaE E (-z) s =
      fun n => |xad E z n| / (n:ℝ)^s:=by
    funext n
    rw [← xlz E hz]
    simp [xaE,abs_div,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s)]
  rw [hf] at h
  simpa [neg_div,sub_eq_add_neg] using h
theorem xlw (E S:Finset ℕ) {z s:ℝ}
    (hz:0≤ z) (hzhalf:z≤1/2) (hs:0≤ s) :
    (∑ n ∈ S,|xad E z n| / (n:ℝ)^s) ≤
      Real.exp (2*z * ∑ p ∈ E with p.Prime,1/(p:ℝ)^s):=by
  have hsum:=xdg E hz (by linarith) hs
  calc
    _ ≤ ∏ p ∈ E with p.Prime,(1 - z/(p:ℝ)^s)⁻¹:=by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum S (fun n _ =>
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) s))
    _≤ Real.exp (2 * ∑ p ∈ E with p.Prime,z/(p:ℝ)^s):=by
      apply xcq
      intro p hp
      have hp1:(1:ℝ)≤ p:=by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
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
def xab (B:ℕ):ℕ:=B^1000
noncomputable def xbm (B:ℕ):ℝ:=Real.exp (4*(B:ℝ))
noncomputable def xaj (B:ℕ):ℝ:=
  (B:ℝ)/(1000*Real.log B)
noncomputable def xae (B:ℕ):Finset ℕ:=
  xal (xbm B) (xab B)
theorem xbz:Tendsto xab atTop atTop:=
  tendsto_pow_atTop (by norm_num:(1000:ℕ) ≠ 0)
theorem xfc:Tendsto xbm atTop atTop:=
  Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:(0:ℝ) < 4))
theorem xfb :
    ∀ᶠ B in atTop,(xab B:ℝ)≤ xbm B:=by
  have h:=(isLittleO_pow_exp_pos_mul_atTop 1000 (by norm_num:(0:ℝ) < 4)).def
    (by norm_num:(0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with B hB
  have hpow:(0:ℝ)≤(B:ℝ)^1000:=pow_nonneg (Nat.cast_nonneg B) _
  simpa only [Real.norm_eq_abs,abs_of_nonneg hpow,
    abs_of_pos (Real.exp_pos _),one_mul,xab,xbm,
    Nat.cast_pow] using hB
theorem xbN {B:ℕ} (hB:1 < B):0 < xaj B:=by
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  exact div_pos (by linarith) (mul_pos (by norm_num) (Real.log_pos hBreal))
theorem xdt:Tendsto xaj atTop atTop:=by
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
  simp only [xaj,Pi.inv_apply,mul_inv_rev,inv_div]
  ring
theorem xfe (B:ℕ) :
    Real.log (xbm B)/Real.log (xab B) =
      4*xaj B:=by
  simp only [xbm,Real.log_exp,xab,Nat.cast_pow,
    Real.log_pow,xaj]
  ring
theorem xcF
    (hM:PI.xac)
    {z:ℝ} (hz:0≤ z) (hz1:z≤1) :
    Tendsto (fun B => xai (xae B) z *
      xaj B^z) atTop (𝓝 ((4:ℝ)^(-z))):=by
  have h:=xiS hM xab xbm
    xbz xfc xfb hz hz1
  simp_rw [xfe] at h
  have hdiv:=h.div_const ((4:ℝ)^z)
  have heq:(fun B => xai (xal (xbm B)
      (xab B)) z*(4*xaj B)^z/(4:ℝ)^z)
      =ᶠ[atTop] (fun B => xai (xae B) z*xaj B^z):=by
    filter_upwards [eventually_gt_atTop 1] with B hB
    rw [Real.mul_rpow (by norm_num:(0:ℝ)≤4) (xbN hB).le]
    change _=xai (xal (xbm B) (xab B)) z*_
    have hfour:(4:ℝ)^z ≠ 0:=(Real.rpow_pos_of_pos (by norm_num) z).ne'
    field_simp
  simpa [Real.rpow_neg (by norm_num:(0:ℝ)≤4)] using hdiv.congr' heq
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xlb {p P:ℝ} (hp:0 < p) (hpP:p≤ P)
    (hlog:0 < Real.log P) :
    1/p^(1 - 1/Real.log P)≤ Real.exp 1/p:=by
  have hpow:p^(1/Real.log P)≤ Real.exp 1:=by
    rw [Real.rpow_def_of_pos hp]
    apply Real.exp_le_exp.mpr
    have hle:Real.log p≤ Real.log P:=Real.log_le_log hp hpP
    simpa only [mul_one_div] using (div_le_one hlog).mpr hle
  rw [Real.rpow_sub hp,Real.rpow_one]
  simpa only [one_div_div] using div_le_div_of_nonneg_right hpow hp.le
theorem xla (P:ℕ) (hlog:0 < Real.log P) :
    (∑ p ∈ Nat.primesLE P,1/(p:ℝ)^(1 - 1/Real.log P)) ≤
      Real.exp 1*xaQ P:=by
  simp only [xaQ,Nat.floor_natCast,mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpP,hprime⟩:=Nat.mem_primesLE.mp hp
  simpa only [mul_one_div] using xlb
    (by exact_mod_cast hprime.pos) (by exact_mod_cast hpP) hlog
theorem xcA
    (hM:PI.xac) :
    ∃ A:ℝ,0 < A ∧ ∀ (P:ℕ) (S:Finset ℕ) (z:ℝ),
      2≤ P → 1≤ Real.log P → 0≤ z → z≤1/2 →
      (∑ n ∈ S,|xad (Nat.primesLE P) z n| /
        (n:ℝ)^(1 - 1/Real.log P)) ≤
        A*(Real.log P)^(Real.exp 1):=by
  obtain ⟨M,C,hC,hbound⟩:=hM
  refine ⟨Real.exp (Real.exp 1*(|M| + C)),Real.exp_pos _,?_⟩
  intro P S z hP hlog hz hzhalf
  have hlogpos:0 < Real.log P:=by linarith
  have hshift:0≤1 - 1/Real.log P:=by
    have h:=(div_le_one hlogpos).mpr hlog
    linarith
  have hMertens:xaQ P≤ Real.log (Real.log P) + |M| + C:=by
    have h:=(abs_le.mp (hbound P (by exact_mod_cast hP))).2
    have hCdiv:C/Real.log P≤ C:=(div_le_iff₀ hlogpos).mpr (by nlinarith)
    have hMabs:=le_abs_self M
    simp only [← xcf] at h
    change xaQ P - Real.log (Real.log P) - M≤ C/Real.log P at h
    linarith
  have hprime:(Nat.primesLE P).filter Nat.Prime=Nat.primesLE P:=
    filter_true_of_mem (fun p hp => (Nat.mem_primesLE.mp hp).2)
  calc
    _≤ Real.exp (2*z * ∑ p ∈ Nat.primesLE P,
        1/(p:ℝ)^(1 - 1/Real.log P)):=by
      simpa only [hprime] using xlw
        (Nat.primesLE P) S hz hzhalf hshift
    _≤ Real.exp (∑ p ∈ Nat.primesLE P,1/(p:ℝ)^(1 - 1/Real.log P)):=by
      apply Real.exp_le_exp.mpr
      have hsum:0 ≤ ∑ p ∈ Nat.primesLE P,1/(p:ℝ)^(1 - 1/Real.log P):=
        sum_nonneg (fun p _ => by positivity)
      nlinarith
    _≤ Real.exp (Real.exp 1*xaQ P):=
      Real.exp_le_exp.mpr (xla P hlogpos)
    _≤ Real.exp (Real.exp 1*(Real.log (Real.log P) + |M| + C)):=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hMertens (Real.exp_pos _).le)
    _ = _:=by
      rw [show Real.exp 1*(Real.log (Real.log P) + |M| + C) =
        Real.exp 1*(|M| + C)+Real.log (Real.log P)*Real.exp 1 by ring,
        Real.exp_add,← Real.rpow_def_of_pos hlogpos]
theorem xkl
    (hM:PI.xac) :
    ∃ A:ℝ,0 < A ∧ ∀ (P N V:ℕ) (z:ℝ),
      2≤ P → 1≤ Real.log P → 0 < V → 0≤ z → z≤1/2 →
      |xbw (Nat.primesLE P) z N V| ≤
        (N:ℝ)/(V:ℝ)^(1/Real.log P) *
          (A*(Real.log P)^(Real.exp 1)):=by
  obtain ⟨A,hA,hmoment⟩:=xcA hM
  refine ⟨A,hA,fun P N V z hP hlog hV hz hzhalf => ?_⟩
  have hlogpos:0 < Real.log P:=by linarith
  exact (xkk (Nat.primesLE P) hz (by linarith)
    (by positivity) N V hV).trans
      (mul_le_mul_of_nonneg_left (hmoment P (Ioc V N) z hP hlog hz hzhalf)
        (by positivity))
theorem xdR (k:ℕ) {v ε:ℝ} (hv:1≤ v) (hε:0 < ε) :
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
theorem xeA (E S:Finset ℕ) (k:ℕ)
    (z:ℝ) {ε:ℝ} (hε:0 < ε) :
    (∑ n ∈ S,|xad E z n| / (n:ℝ)*(Real.log n)^k) ≤
      ((k.factorial:ℝ)/ε^k) *
        ∑ n ∈ S,|xad E z n| / (n:ℝ)^(1 - ε):=by
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  by_cases hn0:n=0
  · simp [hn0]
  have hnpos:(0:ℝ) < n:=by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hn1:(1:ℝ)≤ n:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  calc
    _≤(|xad E z n| / (n:ℝ)) *
        (((k.factorial:ℝ)/ε^k)*(n:ℝ)^ε):=
      mul_le_mul_of_nonneg_left (xdR k hn1 hε) (by positivity)
    _ = _:=by
      rw [Real.rpow_sub hnpos,Real.rpow_one]
      field_simp
theorem xcy
    (hM:PI.xac) :
    ∃ A:ℝ,0 < A ∧ ∀ (P:ℕ) (S:Finset ℕ) (z:ℝ) (k:ℕ),
      2≤ P → 1≤ Real.log P → 0≤ z → z≤1/2 →
      (∑ n ∈ S,|xad (Nat.primesLE P) z n| / (n:ℝ) *
        (Real.log n)^k) ≤
        A*(k.factorial:ℝ)*(Real.log P)^(Real.exp 1+k):=by
  obtain ⟨A,hA,hbound⟩:=xcA hM
  refine ⟨A,hA,fun P S z k hP hlog hz hzhalf => ?_⟩
  have hlogpos:0 < Real.log P:=by linarith
  calc
    _≤((k.factorial:ℝ)/(1/Real.log P)^k) *
        ∑ n ∈ S,|xad (Nat.primesLE P) z n| /
          (n:ℝ)^(1 - 1/Real.log P):=
      xeA _ _ k z (by positivity)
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
noncomputable def xaU (E:Finset ℕ) (z:ℝ) (k n:ℕ):ℝ:=
  xad E z n/(n:ℝ)*(Real.log n)^k
noncomputable def xaO (E:Finset ℕ) (z:ℝ) (k:ℕ):ℝ:=
  ∑' n,xaU E z k n
theorem xcN (E:Finset ℕ) (z:ℝ) (k n:ℕ) :
    ‖xaU E z k n‖ =
      |xad E z n| / (n:ℝ)*(Real.log n)^k:=by
  rw [xaU,Real.norm_eq_abs,abs_mul,abs_div,
    abs_of_nonneg (Nat.cast_nonneg n:(0:ℝ)≤ n),
    abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) k)]
theorem xdC (E:Finset ℕ) {z:ℝ}
    (hz:0≤ z) (hz1:z < 1) (k:ℕ) :
    Summable (fun n => ‖xaU E z k n‖):=by
  have hbase:=(xdg E hz hz1 (by norm_num:(0:ℝ)≤1/2)).summable
  have hdom:Summable (fun n => ((k.factorial:ℝ)/(1/2:ℝ)^k) *
      (|xad E z n| / (n:ℝ)^(1 - (1/2:ℝ)))):=by
    simpa only [show (1:ℝ) - 1/2=1/2 by norm_num] using
      hbase.mul_left ((k.factorial:ℝ)/(1/2:ℝ)^k)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hdom
  intro n
  rw [xcN]
  simpa using xeA E {n} k z (by norm_num:(0:ℝ) < 1/2)
theorem xgI (E:Finset ℕ) {z:ℝ} (hz : |z| < 1) :
    xaO E z 0 =
      ∏ p ∈ E with p.Prime,(1+z/(p:ℝ))⁻¹:=by
  simpa [xaO,xaU] using
    (xly E hz).tsum_eq
theorem xgG
    (hM:PI.xac) :
    ∃ A:ℝ,0 < A ∧ ∀ (P:ℕ) (z:ℝ) (k:ℕ),
      2≤ P → 1≤ Real.log P → 0≤ z → z≤1/2 →
      |xaO (Nat.primesLE P) z k| ≤
        A*(k.factorial:ℝ)*(Real.log P)^(Real.exp 1+k):=by
  obtain ⟨A,hA,hbound⟩:=xcy hM
  refine ⟨A,hA,fun P z k hP hlog hz hzhalf => ?_⟩
  have hsum:=xdC (Nat.primesLE P) hz (by linarith) k
  have hnorm:=hsum.tsum_le_of_sum_le (fun S => by
    simpa only [xcN] using hbound P S z k hP hlog hz hzhalf)
  calc
    _ = ‖∑' n,xaU (Nat.primesLE P) z k n‖:=by
      rw [Real.norm_eq_abs,xaO]
    _ ≤ ∑' n,‖xaU (Nat.primesLE P) z k n‖:=norm_tsum_le_tsum_norm hsum
    _ ≤ _:=hnorm
end JD
end OAI

namespace OAI
namespace JD
open Finset Set
noncomputable def xan (a:ℝ) (k:ℕ):ℝ:=
  (k.factorial:ℝ)⁻¹ *
    iteratedDerivWithin k (fun t:ℝ => (1 - t)^a) (Icc 0 (1/2)) 0
@[simp] theorem xmT (a:ℝ):xan a 0=1:=by
  simp [xan]
theorem xkK (a:ℝ) (n:ℕ) :
    ContDiffOn ℝ n (fun t:ℝ => (1 - t)^a) (Icc 0 (1/2)):=by
  apply ContDiffOn.rpow_const_of_ne
  · exact contDiffOn_const.sub contDiffOn_id
  · intro t ht
    linarith [ht.2]
theorem xkN (a t:ℝ) (H:ℕ) :
    taylorWithinEval (fun u:ℝ => (1 - u)^a) H (Icc 0 (1/2)) 0 t =
      ∑ k ∈ range (H+1),xan a k*t^k:=by
  rw [taylor_within_apply]
  apply sum_congr rfl
  intro k _
  simp only [sub_zero,smul_eq_mul,xan]
  ring
theorem xkL (a:ℝ) (H:ℕ) :
    ∃ C:ℝ,0≤ C ∧ ∀ t:ℝ,0≤ t → t≤1/2 →
      |(1 - t)^a - ∑ k ∈ range (H+1),xan a k*t^k| ≤
        C*t^(H+1):=by
  obtain ⟨C,hC⟩:=exists_taylor_mean_remainder_bound
    (by norm_num:(0:ℝ)≤1/2) (xkK a (H+1))
  refine ⟨max C 0,le_max_right _ _,fun t ht ht1 => ?_⟩
  have h:=hC t ⟨ht,ht1⟩
  rw [Real.norm_eq_abs,xkN,sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht _))
theorem xkM (a L v:ℝ) (k:ℕ) (hL:0 < L) :
    L^a*(xan a k*(v/L)^k) =
      xan a k*v^k*L^(a - k):=by
  rw [Real.rpow_sub hL,Real.rpow_natCast,div_pow]
  ring
theorem xkO (a:ℝ) (H:ℕ) :
    ∃ C:ℝ,0≤ C ∧ ∀ L v:ℝ,0 < L → 0≤ v → v≤ L/2 →
      |(L - v)^a - ∑ k ∈ range (H+1),
        xan a k*v^k*L^(a - k)| ≤
          C*L^(a - (H+1))*v^(H+1):=by
  obtain ⟨C,hC,hbound⟩:=xkL a H
  refine ⟨C,hC,fun L v hL hv hvL => ?_⟩
  have ht:0≤ v/L:=div_nonneg hv hL.le
  have ht1:v/L≤1/2:=(div_le_iff₀ hL).mpr (by linarith)
  have hfactor:(L - v)^a=L^a*(1 - v/L)^a:=by
    rw [← Real.mul_rpow hL.le (by linarith:0≤1 - v/L)]
    congr 1
    field_simp
  have hsum:(∑ k ∈ range (H+1),xan a k*v^k*L^(a - k)) =
      L^a * ∑ k ∈ range (H+1),xan a k*(v/L)^k:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    exact (xkM a L v k hL).symm
  rw [hfactor,hsum,← mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg hL.le a)]
  calc
    _≤ L^a*(C*(v/L)^(H+1)):=
      mul_le_mul_of_nonneg_left (hbound _ ht ht1) (Real.rpow_nonneg hL.le a)
    _ = _:=by
      rw [Real.rpow_sub hL,
        show (H:ℝ)+1=((H+1:ℕ):ℝ) by norm_cast,
        Real.rpow_natCast,div_pow]
      ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xay (c:ℕ → ℝ) (E:Finset ℕ) (z:ℝ) (ν:ℕ):ℝ:=
  ∑ j ∈ range (ν+1),c j*xan (z - 1 - j) (ν - j) *
    xaO E z (ν - j)
theorem xkh (c:ℕ → ℝ) (E:Finset ℕ) {z:ℝ} (hz : |z| < 1) :
    xay c E z 0=c 0 *
      ∏ p ∈ E with p.Prime,(1+z/(p:ℝ))⁻¹:=by
  simp [xay,xgI E hz]
theorem xkg (c:ℕ → ℝ) (E:Finset ℕ)
    (z L:ℝ) (H:ℕ) :
    (∑ ν ∈ range (H+1),xay c E z ν*L^(z - 1 - ν)) =
      ∑ j ∈ range (H+1),c j *
        ∑ k ∈ range (H - j+1),xan (z - 1 - j) k *
          xaO E z k*L^(z - 1 - j - k):=by
  let f:=fun j k:ℕ => c j*xan (z - 1 - j) k *
    xaO E z k*L^(z - 1 - j - k)
  calc
    _ = ∑ ν ∈ range (H+1),∑ j ∈ range (ν+1),f j (ν - j):=by
      apply sum_congr rfl
      intro ν _
      rw [xay,sum_mul]
      apply sum_congr rfl
      intro j hj
      have hjν:j ≤ ν:=by simpa only [mem_range,Nat.lt_succ_iff] using hj
      dsimp [f]
      rw [Nat.cast_sub hjν]
      congr 1
      congr 1
      ring
    _ = ∑ j ∈ range (H+1),∑ k ∈ range (H+1 - j),f j k:=
      sum_range_diag_flip (H+1) f
    _ = _:=by
      apply sum_congr rfl
      intro j hj
      have hjH:j≤ H:=by simpa only [mem_range,Nat.lt_succ_iff] using hj
      rw [show H+1 - j=H - j+1 by omega,mul_sum]
      apply sum_congr rfl
      intro k _
      dsimp [f]
      ring
theorem xkf
    (hM:PI.xac) (c:ℕ → ℝ)
    {z:ℝ} (hz:0≤ z) (hzhalf:z≤1/2) (ν:ℕ) :
    ∃ C:ℝ,0≤ C ∧ ∀ P:ℕ,2≤ P → 1≤ Real.log P →
      |xay c (Nat.primesLE P) z ν| ≤
        C*(Real.log P)^(Real.exp 1+ν):=by
  obtain ⟨A,hA,hmom⟩:=xgG hM
  let C:=∑ j ∈ range (ν+1),
    |c j*xan (z - 1 - j) (ν - j)| * A*((ν - j).factorial:ℝ)
  have hC:0≤ C:=sum_nonneg (fun _ _ => by positivity)
  refine ⟨C,hC,fun P hP hlog => ?_⟩
  unfold xay
  calc
    _ ≤ ∑ j ∈ range (ν+1),
        |c j*xan (z - 1 - j) (ν - j) *
          xaO (Nat.primesLE P) z (ν - j)|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (ν+1),
        (|c j*xan (z - 1 - j) (ν - j)| * A*((ν - j).factorial:ℝ)) *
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
        _ ≤ |c j*xan (z - 1 - j) (ν - j)| *
            (A*((ν - j).factorial:ℝ)*(Real.log P)^(Real.exp 1+(ν - j:ℕ))):=
          mul_le_mul_of_nonneg_left (hmom P z (ν - j) hP hlog hz hzhalf) (abs_nonneg _)
        _ ≤ |c j*xan (z - 1 - j) (ν - j)| *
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
noncomputable def xcv (z:ℝ) (P:ℕ):ℝ:=
  xao z * ∏ p ∈ Nat.primesLE P,(1+z/(p:ℝ))⁻¹
theorem xkm {z:ℝ} (hz:0≤ z) (P:ℕ) :
    xcv z P*(Real.log P)^z =
      (xao z / ∏ p ∈ Nat.primesLE P,xaN z p) *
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
  have hF:(∏ p ∈ S,xaN z p) =
      (∏ p ∈ S,(1+z/(p:ℝ)))*(∏ p ∈ S,(1 - 1/(p:ℝ)))^z:=by
    simp only [xaN,prod_mul_distrib]
    rw [Real.finsetProd_rpow S _ (fun p hp => (hlocal p hp).le)]
  change (xao z * ∏ p ∈ S,(1+z/(p:ℝ))⁻¹) *
    (Real.log P)^z=(xao z / ∏ p ∈ S,xaN z p) *
      (Real.log P * ∏ p ∈ S,(1 - 1/(p:ℝ)))^z
  rw [hF,Real.mul_rpow (Real.log_natCast_nonneg P) hU.le,prod_inv_distrib]
  have hUz:=(Real.rpow_pos_of_pos hU z).ne'
  field_simp [hA.ne',hUz]
theorem xkn
    (hM:PI.xau) {z:ℝ}
    (hz:0 < z) (hz1:z≤1) :
    Tendsto (fun P => xcv z P*(Real.log P)^z) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)):=by
  let G:=∏' p : {p:ℕ // p.Prime},xaN z p
  have hG:0 < G:=by
    dsimp only [G]
    rw [← xeF]
    exact xlM hz.le hz1
  have hprod:Tendsto (fun P:ℕ => Real.log P *
      ∏ p ∈ Nat.primesLE P,(1 - 1/(p:ℝ))) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))):=by
    simpa only [← xcf,Function.comp_def,Nat.floor_natCast] using
      hM.comp tendsto_natCast_atTop_atTop
  have h:=((tendsto_const_nhds:Tendsto (fun _:ℕ => xao z) atTop
      (𝓝 (xao z))).div
        (xlL hz.le hz1) hG.ne').mul
          (hprod.rpow_const (Or.inr hz.le))
  have hconstant:xao z/G *
      Real.exp (-Real.eulerMascheroniConstant)^z =
        Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z:=by
    change (G/Real.Gamma z)/G*_ = _
    rw [← Real.exp_mul]
    field_simp [hG.ne',(Real.Gamma_pos_of_pos hz).ne']
  rw [hconstant] at h
  exact h.congr' (Eventually.of_forall (fun P => (xkm hz.le P).symm))
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xaw (c:ℕ → ℝ) (z:ℝ) (j B:ℕ):ℝ:=
  xai (xae B) z *
    xay c (Nat.primesLE (xab B)) z j*(B:ℝ)^(z - j)
theorem xiP (E:Finset ℕ) (hE : ∀ p ∈ E,p.Prime)
    {z:ℝ} (hz:0≤ z) (hz1:z≤1) :
    0≤ xai E z ∧ xai E z≤1:=by
  have hlocal (p:ℕ) (hp:p ∈ E):0≤1 - z/(p:ℝ) ∧ 1 - z/(p:ℝ)≤1:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hE p hp).pos
    have hp1:(1:ℝ)≤ p:=by exact_mod_cast (hE p hp).one_le
    have hdiv:z/(p:ℝ)≤1:=(div_le_one hp0).mpr (hz1.trans hp1)
    constructor
    · linarith
    · linarith [div_nonneg hz hp0.le]
  exact ⟨prod_nonneg (fun p hp => (hlocal p hp).1),
    prod_le_one (fun p hp => (hlocal p hp).1) (fun p hp => (hlocal p hp).2)⟩
theorem xbV (B:ℕ) : ∀ p ∈ xae B,p.Prime:=by
  intro p hp
  exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
theorem xki (c:ℕ → ℝ) {z:ℝ}
    (hc:c 0=xao z) (hz : |z| < 1) (P:ℕ) :
    xay c (Nat.primesLE P) z 0=xcv z P:=by
  rw [xkh c _ hz,hc]
  have hp:(Nat.primesLE P).filter Nat.Prime=Nat.primesLE P:=
    filter_true_of_mem (fun p hp => (Nat.mem_primesLE.mp hp).2)
  simp only [xcv,hp]
theorem xbW {B:ℕ} (hB:1 < B) :
    xaj B*Real.log (xab B)=B:=by
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  have hlog:Real.log B ≠ 0:=(Real.log_pos hBreal).ne'
  simp only [xaj,xab,Nat.cast_pow,Real.log_pow]
  norm_num
  field_simp
theorem xdc
    (hM:PI.xac)
    (hMP:PI.xau)
    (c:ℕ → ℝ) {z:ℝ} (hc:c 0=xao z)
    (hz:0 < z) (hz1:z < 1) :
    Tendsto (fun B => xaw c z 0 B) atTop
      (𝓝 ((4:ℝ)^(-z) *
        (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z))):=by
  have hlead:=(xkn hMP hz hz1.le).comp xbz
  have h:=(xcF hM hz.le hz1.le).mul hlead
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with B hB
  have hR:0≤ xaj B:=(xbN hB).le
  have hlog:0≤ Real.log (xab B):=Real.log_natCast_nonneg _
  have hpow:(xaj B)^z*(Real.log (xab B))^z=(B:ℝ)^z:=by
    rw [← Real.mul_rpow hR hlog,xbW hB]
  unfold xaw
  rw [Nat.cast_zero,sub_zero,
    xki c hc (by rwa [abs_of_pos hz])]
  dsimp only [Function.comp_def]
  rw [mul_mul_mul_comm,hpow]
theorem xdb
    (hM:PI.xac)
    (c:ℕ → ℝ) {z:ℝ} (hz:0≤ z) (hzhalf:z≤1/2) (j:ℕ) :
    Tendsto (fun B => xaw c z (j+1) B) atTop (𝓝 0):=by
  obtain ⟨C,hC,hbound⟩:=xkf hM c hz hzhalf (j+1)
  let a:ℝ:=(j+1:ℕ) - z
  let r:ℝ:=Real.exp 1+(j+1:ℕ)
  have ha:0 < a:=by dsimp [a]; push_cast; linarith [Nat.cast_nonneg j (α:=ℝ)]
  have hlimit:=((xbB r ha).const_mul
    (C*(1000:ℝ)^r)).comp tendsto_natCast_atTop_atTop
  simp only [mul_zero] at hlimit
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlimit
  have hP : ∀ᶠ B:ℕ in atTop,2≤ xab B:=
    xbz.eventually (eventually_ge_atTop 2)
  have hlogP : ∀ᶠ B:ℕ in atTop,1≤ Real.log (xab B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xbz)).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hP,hlogP,eventually_gt_atTop 1] with B hp hlog hB
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  have hB0:(0:ℝ) < B:=by linarith
  have hQ:=xiP _ (xbV B) hz (by linarith:z≤1)
  have hb:=hbound (xab B) hp hlog
  rw [Real.norm_eq_abs,xaw,abs_mul,abs_mul,
    abs_of_nonneg hQ.1,abs_of_pos (Real.rpow_pos_of_pos hB0 _)]
  calc
    _≤1*(C*(Real.log (xab B))^(Real.exp 1+(j+1:ℕ))) *
        (B:ℝ)^(z - (j+1:ℕ)):=by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hQ.2 hb (abs_nonneg _) (by norm_num)) (Real.rpow_nonneg hB0.le _)
    _=C*(1000:ℝ)^r*((Real.log B)^r/(B:ℝ)^a):=by
      have hcut:Real.log (xab B)=1000*Real.log B:=by
        simp only [xab,Nat.cast_pow,Real.log_pow]; norm_num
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
noncomputable def xbE (c:ℕ → ℝ) (E:Finset ℕ)
    (z:ℝ) (H:ℕ) (L:ℝ):ℝ:=
  ∑ j ∈ range (H+1),xay c E z j *
    (L^(z - 1 - j)+(z - 1 - j)*L^(z - 2 - j))
noncomputable def xbK (c:ℕ → ℝ) (z:ℝ) (H B:ℕ) (s:ℝ):ℝ:=
  (∑ j ∈ range (H+1),xaw c z j B*s^(z - 1 - j)) +
    ∑ j ∈ range (H+1),
      (xaw c z j B/B*(z - 1 - j))*s^(z - 2 - j)
theorem xkS (c:ℕ → ℝ) (z:ℝ) (H B:ℕ) {s:ℝ}
    (hB:0 < B) (hs:0 < s) :
    xbK c z H B s =
      B*xai (xae B) z *
        xbE c (Nat.primesLE (xab B)) z H (B*s):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  unfold xbK xbE
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold xaw
  have hfirst:(B:ℝ)^(z - j)=B*(B:ℝ)^(z - 1 - j):=by
    rw [show z - (j:ℝ)=1+(z - 1 - j) by ring,Real.rpow_add hB0,Real.rpow_one]
  have hsecond:(B:ℝ)^(z - 1 - j)=B*(B:ℝ)^(z - 2 - j):=by
    rw [show z - 1 - (j:ℝ)=1+(z - 2 - j) by ring,Real.rpow_add hB0,Real.rpow_one]
  rw [Real.mul_rpow hB0.le hs.le,Real.mul_rpow hB0.le hs.le,hfirst]
  have hBn:(B:ℝ) ≠ 0:=hB0.ne'
  field_simp
  rw [hsecond]
  ring
theorem xkP {a δ c:ℝ} {u:ℕ → ℝ}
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
theorem xcc (S:Finset ℕ) (a c:ℕ → ℝ) (u:ℕ → ℕ → ℝ)
    {δ:ℝ} (hδ:0 < δ) (ha : ∀ j ∈ S,a j≤0)
    (hu : ∀ j ∈ S,Tendsto (fun B => u B j) atTop (𝓝 (c j))) :
    TendstoUniformlyOn (fun B s => ∑ j ∈ S,u B j*s^a j)
      (fun s => ∑ j ∈ S,c j*s^a j) atTop (Set.Ici δ):=by
  induction S using Finset.induction_on with
  | empty =>
      simpa using (tendsto_const_nhds:Tendsto (fun _:ℕ => (0:ℝ)) atTop (𝓝 0)).tendstoUniformlyOn_const (Set.Ici δ)
  | @insert i S hi ih =>
      have hfirst:=xkP (ha i (mem_insert_self i S)) hδ (hu i (mem_insert_self i S))
      have hrest:=ih (fun j hj => ha j (mem_insert_of_mem hj))
        (fun j hj => hu j (mem_insert_of_mem hj))
      convert! hfirst.add hrest using 1 <;> ext <;> simp [sum_insert hi]
theorem xkT
    (hM:PI.xac)
    (hMP:PI.xau)
    (c:ℕ → ℝ) {z δ:ℝ} (hc:c 0=xao z)
    (hz:0 < z) (hzhalf:z≤1/2) (hδ:0 < δ) (H:ℕ) :
    TendstoUniformlyOn (fun B s => xbK c z H B s)
      (fun s => ((4:ℝ)^(-z) *
        (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z))*s^(z - 1))
      atTop (Set.Ici δ):=by
  let k:=(4:ℝ)^(-z)*(Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)
  let b:ℕ → ℝ:=fun j => if j=0 then k else 0
  have hcoef (j:ℕ):Tendsto (fun B => xaw c z j B) atTop (𝓝 (b j)):=by
    cases j with
    | zero => exact xdc hM hMP c hc hz (by linarith)
    | succ j => simpa [b] using xdb hM c hz.le hzhalf j
  have hfirst:=xcc (range (H+1)) (fun j => z - 1 - j) b
    (fun B j => xaw c z j B) hδ
    (fun j _ => by linarith [Nat.cast_nonneg j (α:=ℝ)]) (fun j _ => hcoef j)
  have hsecond:=xcc (range (H+1)) (fun j => z - 2 - j) (fun _ => 0)
    (fun B j => xaw c z j B/B*(z - 1 - j)) hδ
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
noncomputable def xdd (c:ℕ → ℝ) (z:ℝ) (H B:ℕ) (s:ℝ):ℝ:=
  (∑ j ∈ range (H+1),(xaw c z j B*(z - 1 - j))*s^(z - 2 - j)) +
    ∑ j ∈ range (H+1),
      (xaw c z j B/B*(z - 1 - j)*(z - 2 - j))*s^(z - 3 - j)
theorem xhG (c:ℕ → ℝ) (z:ℝ) (H B:ℕ)
    {s:ℝ} (hs:0 < s) :
    HasDerivAt (xbK c z H B) (xdd c z H B s) s:=by
  have hfirst : ∀ j ∈ range (H+1),
      HasDerivAt (fun t => xaw c z j B*t^(z - 1 - j))
        ((xaw c z j B*(z - 1 - j))*s^(z - 2 - j)) s:=by
    intro j _
    convert! (Real.hasDerivAt_rpow_const (p:=z - 1 - j) (Or.inl hs.ne')).const_mul
      (xaw c z j B) using 1
    rw [show z - 1 - (j:ℝ) - 1=z - 2 - j by ring]
    ring
  have hsecond : ∀ j ∈ range (H+1),
      HasDerivAt (fun t => (xaw c z j B/B*(z - 1 - j))*t^(z - 2 - j))
        ((xaw c z j B/B*(z - 1 - j)*(z - 2 - j))*s^(z - 3 - j)) s:=by
    intro j _
    convert! (Real.hasDerivAt_rpow_const (p:=z - 2 - j) (Or.inl hs.ne')).const_mul
      (xaw c z j B/B*(z - 1 - j)) using 1
    rw [show z - 2 - (j:ℝ) - 1=z - 3 - j by ring]
    ring
  exact (HasDerivAt.fun_sum hfirst).add (HasDerivAt.fun_sum hsecond)
theorem xhE (c:ℕ → ℝ) (E:Finset ℕ) (z:ℝ) (H:ℕ)
    {Y:ℝ} (hY:1 < Y) :
    HasDerivAt (fun X => X * ∑ j ∈ range (H+1),
      xay c E z j*(Real.log X)^(z - 1 - j))
      (xbE c E z H (Real.log Y)) Y:=by
  have hY0:0 < Y:=by linarith
  have hlog:0 < Real.log Y:=Real.log_pos hY
  have hterm : ∀ j ∈ range (H+1),
      HasDerivAt (fun X => X*(xay c E z j*(Real.log X)^(z - 1 - j)))
        (xay c E z j*((Real.log Y)^(z - 1 - j) +
          (z - 1 - j)*(Real.log Y)^(z - 2 - j))) Y:=by
    intro j _
    have hp:=(Real.hasDerivAt_rpow_const (p:=z - 1 - j) (Or.inl hlog.ne')).comp Y
      (Real.hasDerivAt_log hY0.ne')
    convert! (hasDerivAt_id Y).mul (hp.const_mul (xay c E z j)) using 1
    · dsimp only [Function.comp_def,id_eq]
      rw [show z - 1 - (j:ℝ) - 1=z - 2 - j by ring]
      field_simp
  convert! HasDerivAt.fun_sum hterm using 1
  · ext X
    rw [mul_sum]
theorem xkR
    (hM:PI.xac)
    (hMP:PI.xau)
    (c:ℕ → ℝ) {z δ:ℝ} (hc:c 0=xao z)
    (hz:0 < z) (hzhalf:z≤1/2) (hδ:0 < δ) (H:ℕ) :
    TendstoUniformlyOn (fun B s => xdd c z H B s)
      (fun s => ((4:ℝ)^(-z) *
        (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)) *
          (z - 1)*s^(z - 2)) atTop (Set.Ici δ):=by
  let k:=(4:ℝ)^(-z)*(Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)
  let b:ℕ → ℝ:=fun j => if j=0 then k else 0
  have hcoef (j:ℕ):Tendsto (fun B => xaw c z j B) atTop (𝓝 (b j)):=by
    cases j with
    | zero => exact xdc hM hMP c hc hz (by linarith)
    | succ j => simpa [b] using xdb hM c hz.le hzhalf j
  have hfirst:=xcc (range (H+1)) (fun j => z - 2 - j)
    (fun j => b j*(z - 1 - j)) (fun B j => xaw c z j B*(z - 1 - j))
    hδ (fun j _ => by linarith [Nat.cast_nonneg j (α:=ℝ)])
    (fun j _ => (hcoef j).mul_const _)
  have hsecond:=xcc (range (H+1)) (fun j => z - 3 - j) (fun _ => 0)
    (fun B j => xaw c z j B/B*(z - 1 - j)*(z - 2 - j)) hδ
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
open Finset MeasureTheory
open scoped Interval
noncomputable def xaG (w:ℕ → ℝ) (t:ℝ):ℝ:=
  ∑ n ∈ Icc 0 ⌊t⌋₊,w n
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xbx (c:ℕ → ℝ) (z:ℝ) (H:ℕ) (L:ℝ):ℝ:=
  ∑ j ∈ range (H+1),c j*L^(z - 1 - j)
noncomputable def xaz (E:Finset ℕ) (z Y:ℝ):ℝ:=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊,xam E z n
theorem xeE {Y:ℝ} {V:ℕ}
    (hY:9≤ Y) (hV:(V:ℝ)^2≤ Y) :
    V ≤ ⌊Y⌋₊ ∧ ∀ v ∈ Ioc 0 V,
      3≤ Y/(v:ℝ) ∧ Real.log Y/2≤ Real.log (Y/(v:ℝ)):=by
  have hY0:0 < Y:=by linarith
  have hV0:(0:ℝ)≤ V:=Nat.cast_nonneg V
  refine ⟨Nat.le_floor (by nlinarith),fun v hv => ?_⟩
  have hv0:(0:ℝ) < v:=by exact_mod_cast (mem_Ioc.mp hv).1
  have hvV:(v:ℝ)≤ V:=by exact_mod_cast (mem_Ioc.mp hv).2
  have hv2:(v:ℝ)^2≤ Y:=by nlinarith
  constructor
  · apply (le_div_iff₀ hv0).mpr
    nlinarith
  · have hlog:=Real.log_le_log (sq_pos_of_pos hv0) hv2
    rw [Real.log_pow] at hlog
    rw [Real.log_div hY0.ne' hv0.ne']
    norm_num at hlog
    linarith
theorem xkv (E:Finset ℕ) (z Y:ℝ)
    (V:ℕ) (hV:V ≤ ⌊Y⌋₊) :
    xaz E z Y =
      (∑ v ∈ Ioc 0 V,xad E z v*xbG z (Y/v)) +
        xbw E z ⌊Y⌋₊ V:=by
  unfold xaz
  rw [xkA,
    ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le V) hV,sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  congr 1
  apply sum_congr rfl
  intro v _
  simp only [xbG,Nat.floor_div_natCast]
theorem xln (E:Finset ℕ) (c:ℕ → ℝ)
    (z Y:ℝ) (H V:ℕ) {C:ℝ} (hC:0≤ C) (hY:1 < Y)
    (hz:z≤1)
    (hSD : ∀ X:ℝ,3≤ X →
      |xbG z X - X*xbx c z H (Real.log X)| ≤
        C*X*(Real.log X)^(z - 2 - H))
    (hsize : ∀ v ∈ Ioc 0 V,3≤ Y/(v:ℝ))
    (hlog : ∀ v ∈ Ioc 0 V,Real.log Y/2≤ Real.log (Y/(v:ℝ))) :
    |(∑ v ∈ Ioc 0 V,xad E z v*xbG z (Y/v)) -
      Y * ∑ v ∈ Ioc 0 V,xad E z v/(v:ℝ) *
        xbx c z H (Real.log (Y/v))| ≤
      C*Y*(Real.log Y/2)^(z - 2 - H) *
        ∑ v ∈ Ioc 0 V,|xad E z v| / (v:ℝ):=by
  have hlogpos:0 < Real.log Y/2:=div_pos (Real.log_pos hY) (by norm_num)
  have hexp:z - 2 - (H:ℝ)≤0:=by linarith [Nat.cast_nonneg H (α:=ℝ)]
  have heq:(∑ v ∈ Ioc 0 V,xad E z v*xbG z (Y/v)) -
      Y * ∑ v ∈ Ioc 0 V,xad E z v/(v:ℝ) *
        xbx c z H (Real.log (Y/v)) =
      ∑ v ∈ Ioc 0 V,xad E z v *
        (xbG z (Y/v) -
          (Y/v)*xbx c z H (Real.log (Y/v))):=by
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    ring
  rw [heq,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro v hv
  have hv0:(0:ℝ) < v:=by exact_mod_cast (mem_Ioc.mp hv).1
  have hpow:=Real.rpow_le_rpow_of_nonpos hlogpos (hlog v hv) hexp
  rw [abs_mul]
  calc
    _ ≤ |xad E z v| *
        (C*(Y/v)*(Real.log (Y/v))^(z - 2 - H)):=
      mul_le_mul_of_nonneg_left (hSD _ (hsize v hv)) (abs_nonneg _)
    _ ≤ |xad E z v| *
        (C*(Y/v)*(Real.log Y/2)^(z - 2 - H)):=by
      gcongr
    _ = _:=by ring
theorem xku
    (hSD:PI.xar) {z:ℝ}
    (hz:z=1/4 ∨ z=1/2) :
    ∃ c:ℕ → ℝ,c 0=xao z ∧ 0 < c 0 ∧
      ∀ H:ℕ,∃ C:ℝ,0≤ C ∧ ∀ (E:Finset ℕ) (Y:ℝ) (V:ℕ),
        1 < Y → V ≤ ⌊Y⌋₊ →
        (∀ v ∈ Ioc 0 V,3≤ Y/(v:ℝ)) →
        (∀ v ∈ Ioc 0 V,Real.log Y/2≤ Real.log (Y/(v:ℝ))) →
        |xaz E z Y -
          Y * ∑ v ∈ Ioc 0 V,xad E z v/(v:ℝ) *
            xbx c z H (Real.log (Y/v))| ≤
          C*Y*(Real.log Y/2)^(z - 2 - H) *
            (∑ v ∈ Ioc 0 V,|xad E z v| / (v:ℝ)) +
              |xbw E z ⌊Y⌋₊ V|:=by
  obtain ⟨c,hc0,hcpos,horders⟩:=hSD z hz
  refine ⟨c,hc0,hcpos,fun H => ?_⟩
  obtain ⟨C,hC,hbound⟩:=horders H
  refine ⟨C,hC,fun E Y V hY hV hsize hlog => ?_⟩
  have hz1:z≤1:=by rcases hz with rfl | rfl <;> norm_num
  have hsmall:=xln E c z Y H V hC hY hz1 hbound hsize hlog
  rw [xkv E z Y V hV]
  calc
    _ = |((∑ v ∈ Ioc 0 V,xad E z v*xbG z (Y/v)) -
        Y * ∑ v ∈ Ioc 0 V,xad E z v/(v:ℝ) *
          xbx c z H (Real.log (Y/v))) +
            xbw E z ⌊Y⌋₊ V|:=by congr 1; ring
    _ ≤ _:=(abs_add_le _ _).trans (add_le_add hsmall (le_refl _))
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xhZ (k:ℕ) {v V ε:ℝ}
    (hv:1≤ v) (hV:0 < V) (hVv:V≤ v) (hε:0 < ε) :
    (Real.log v)^k ≤
      ((k.factorial:ℝ)/(ε/2)^k/V^(ε/2))*v^ε:=by
  have hhalf:0 < ε/2:=by positivity
  have hv0:0 < v:=lt_of_lt_of_le zero_lt_one hv
  have hcut:=Real.rpow_le_rpow hV.le hVv hhalf.le
  have hlog:=xdR k hv hhalf
  have hfact:0≤(k.factorial:ℝ)/(ε/2)^k:=by positivity
  have hmul:=mul_le_mul hlog hcut (Real.rpow_nonneg hV.le _) (mul_nonneg hfact
    (Real.rpow_nonneg hv0.le _))
  have hsquare:v^(ε/2)*v^(ε/2)=v^ε:=by
    rw [← Real.rpow_add hv0]
    congr 1
    ring
  have hquot:=(le_div_iff₀ (Real.rpow_pos_of_pos hV _)).mpr hmul
  calc
    _≤(((k.factorial:ℝ)/(ε/2)^k*v^(ε/2))*v^(ε/2)) /
        V^(ε/2):=hquot
    _ = _:=by rw [mul_assoc,hsquare]; ring
theorem xgJ (E:Finset ℕ) (z:ℝ) (k:ℕ)
    {n:ℕ} {V ε:ℝ} (hV:0 < V) (hn:V≤ n) (hε:0 < ε) :
    ‖xaU E z k n‖ ≤
      ((k.factorial:ℝ)/(ε/2)^k/V^(ε/2)) *
        (|xad E z n| / (n:ℝ)^(1 - ε)):=by
  have hn0:(0:ℝ) < n:=hV.trans_le hn
  have hnNat:0 < n:=by exact_mod_cast hn0
  have hn1:(1:ℝ)≤ n:=by exact_mod_cast hnNat
  rw [xcN]
  calc
    _≤(|xad E z n| / (n:ℝ)) *
        (((k.factorial:ℝ)/(ε/2)^k/V^(ε/2))*(n:ℝ)^ε):=
      mul_le_mul_of_nonneg_left (xhZ k hn1 hV hn hε) (by positivity)
    _ = _:=by
      rw [Real.rpow_sub hn0,Real.rpow_one]
      field_simp
theorem xgH
    (hM:PI.xac) :
    ∃ A:ℝ,0 < A ∧ ∀ (P V:ℕ) (z:ℝ) (k:ℕ),
      2≤ P → 1≤ Real.log P → 0 < V → 0≤ z → z≤1/2 →
      |xaO (Nat.primesLE P) z k -
        ∑ n ∈ range (V+1),xaU (Nat.primesLE P) z k n| ≤
          ((k.factorial:ℝ)/((1/Real.log P)/2)^k /
            (V:ℝ)^((1/Real.log P)/2)) *
              (A*(Real.log P)^(Real.exp 1)):=by
  obtain ⟨A,hA,hbound⟩:=xcA hM
  refine ⟨A,hA,fun P V z k hP hlog hV hz hzhalf => ?_⟩
  let E:=Nat.primesLE P
  let ε:=1/Real.log (P:ℝ)
  let D:=(k.factorial:ℝ)/(ε/2)^k/(V:ℝ)^(ε/2)
  let f:=xaU E z k
  let g:=fun n:ℕ => |xad E z n| / (n:ℝ)^(1 - ε)
  have hε:0 < ε:=by dsimp [ε]; positivity
  have hε1:ε≤1:=by
    dsimp [ε]
    exact (div_le_one (by linarith)).mpr hlog
  have hVreal:(0:ℝ) < V:=by exact_mod_cast hV
  have hD:0≤ D:=by dsimp [D]; positivity
  have hg:Summable g:=
    (xdg E hz (by linarith) (by linarith:0≤1 - ε)).summable
  have hf:=xdC E hz (by linarith) k
  have hnorm:Summable (fun n : {n // n ∉ range (V+1)} => ‖f n‖):=hf.subtype _
  have hgD:Summable (fun n => D*g n):=hg.mul_left D
  have hcomparison:(∑' n : {n // n ∉ range (V+1)},‖f n‖) ≤
      ∑' n:ℕ,D*g n:=by
    apply Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun n _ => mul_nonneg hD (by dsimp [g]; positivity)) _ hnorm hgD
    intro n
    have hnV:V < n.val:=by
      have hnrange:=n.property
      simp only [mem_range] at hnrange
      omega
    exact xgJ E z k hVreal (by exact_mod_cast hnV.le) hε
  have htotal:(∑' n,g n)≤ A*(Real.log P)^(Real.exp 1):=by
    apply hg.tsum_le_of_sum_le
    intro S
    exact hbound P S z hP hlog hz hzhalf
  have hsplit:=hf.of_norm.sum_add_tsum_subtype_compl (range (V+1))
  have heq:xaO E z k - ∑ n ∈ range (V+1),f n =
      ∑' n : {n // n ∉ range (V+1)},f n:=by
    change (∑' n,f n) - _ = _
    linarith [hsplit]
  change |xaO E z k - ∑ n ∈ range (V+1),f n| ≤ D*_
  rw [heq,← Real.norm_eq_abs]
  calc
    _ ≤ ∑' n : {n // n ∉ range (V+1)},‖f n‖:=norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n:ℕ,D*g n:=hcomparison
    _=D * ∑' n,g n:=hg.tsum_mul_left D
    _ ≤ _:=mul_le_mul_of_nonneg_left htotal hD
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xbL (E:Finset ℕ) (z:ℝ) (V k:ℕ):ℝ:=
  ∑ v ∈ Ioc 0 V,xaU E z k v
theorem xmx (E:Finset ℕ) (z:ℝ) (V k:ℕ) :
    xbL E z V k = ∑ v ∈ range (V+1),xaU E z k v:=by
  have hset:insert 0 (Ioc 0 V)=range (V+1):=by
    ext n
    simp only [mem_insert,mem_Ioc,mem_range]
    omega
  rw [← hset,sum_insert (by simp)]
  simp [xbL,xaU]
theorem xgK (E:Finset ℕ) (z a L:ℝ) (V H:ℕ) :
    (∑ k ∈ range (H+1),xan a k*xbL E z V k*L^(a - k)) =
      ∑ v ∈ Ioc 0 V,xad E z v/(v:ℝ) *
        ∑ k ∈ range (H+1),xan a k*(Real.log v)^k*L^(a - k):=by
  unfold xbL xaU
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro k _
  ring
theorem xgL
    (hM:PI.xac) :
    ∃ A:ℝ,0 < A ∧ ∀ (z a:ℝ) (H:ℕ),0≤ z → z≤1/2 →
      ∃ C:ℝ,0≤ C ∧ ∀ (P V:ℕ) (L:ℝ),
        2≤ P → 1≤ Real.log P → 0 < V → 0 < L →
        (∀ v ∈ Ioc 0 V,Real.log v≤ L/2) →
        |(∑ v ∈ Ioc 0 V,xad (Nat.primesLE P) z v/(v:ℝ) *
            (L - Real.log v)^a) -
          ∑ k ∈ range (H+1),xan a k *
            xaO (Nat.primesLE P) z k*L^(a - k)| ≤
          C*L^(a - (H+1))*(Real.log P)^(Real.exp 1+(H+1:ℕ)) +
            A*(Real.log P)^(Real.exp 1) *
              ∑ k ∈ range (H+1),|xan a k| * L^(a - k) *
                ((k.factorial:ℝ)/((1/Real.log P)/2)^k /
                  (V:ℝ)^((1/Real.log P)/2)):=by
  obtain ⟨A,hA,htail⟩:=xgH hM
  obtain ⟨B,hB,hmom⟩:=xcy hM
  refine ⟨A,hA,fun z a H hz hzhalf => ?_⟩
  obtain ⟨C₀,hC₀,hunit⟩:=xkO a H
  refine ⟨C₀*B*((H+1).factorial:ℝ),by positivity,
    fun P V L hP hlog hV hL hsmall => ?_⟩
  let E:=Nat.primesLE P
  let T:=∑ k ∈ range (H+1),xan a k*xbL E z V k*L^(a - k)
  let F:=∑ k ∈ range (H+1),xan a k*xaO E z k*L^(a - k)
  have hfirst : |(∑ v ∈ Ioc 0 V,xad E z v/(v:ℝ) *
      (L - Real.log v)^a) - T| ≤
      C₀*L^(a - (H+1)) *
        ∑ v ∈ Ioc 0 V,|xad E z v| / (v:ℝ)*(Real.log v)^(H+1):=by
    dsimp only [T]
    rw [xgK,← sum_sub_distrib,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro v hv
    have hv0:(0:ℝ) < v:=by exact_mod_cast (mem_Ioc.mp hv).1
    rw [← mul_sub,abs_mul,abs_div,abs_of_pos hv0]
    exact (mul_le_mul_of_nonneg_left
      (hunit L (Real.log v) hL (Real.log_natCast_nonneg v) (hsmall v hv))
        (by positivity)).trans_eq (by ring)
  have hfirst' : |(∑ v ∈ Ioc 0 V,xad E z v/(v:ℝ) *
      (L - Real.log v)^a) - T| ≤
      (C₀*B*((H+1).factorial:ℝ))*L^(a - (H+1)) *
        (Real.log P)^(Real.exp 1+(H+1:ℕ)):=by
    apply hfirst.trans
    have h:=mul_le_mul_of_nonneg_left
      (hmom P (Ioc 0 V) z (H+1) hP hlog hz hzhalf)
      (mul_nonneg hC₀ (Real.rpow_nonneg hL.le (a - ((H:ℝ)+1))))
    convert! h using 1
    ring
  have hsecond : |T - F| ≤ A*(Real.log P)^(Real.exp 1) *
      ∑ k ∈ range (H+1),|xan a k| * L^(a - k) *
        ((k.factorial:ℝ)/((1/Real.log P)/2)^k /
          (V:ℝ)^((1/Real.log P)/2)):=by
    dsimp [T,F]
    rw [← sum_sub_distrib,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k _
    have hk:=htail P V z k hP hlog hV hz hzhalf
    rw [← xmx,abs_sub_comm] at hk
    have heq:xan a k*xbL E z V k*L^(a - k) -
        xan a k*xaO E z k*L^(a - k) =
        (xan a k*L^(a - k)) *
          (xbL E z V k - xaO E z k):=by ring
    rw [heq,abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hL _)]
    exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans_eq (by ring)
  have heq:(∑ v ∈ Ioc 0 V,xad E z v/(v:ℝ) *
      (L - Real.log v)^a) - F =
      ((∑ v ∈ Ioc 0 V,xad E z v/(v:ℝ)*(L - Real.log v)^a) - T) +
        (T - F):=by ring
  change |(∑ v ∈ Ioc 0 V,xad E z v/(v:ℝ)*(L - Real.log v)^a) - F| ≤ _
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add hfirst' hsecond)
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xbS (A C a:ℝ) (H P V:ℕ) (L:ℝ):ℝ:=
  C*L^(a - (H+1))*(Real.log P)^(Real.exp 1+(H+1:ℕ)) +
    A*(Real.log P)^(Real.exp 1) *
      ∑ k ∈ range (H+1),|xan a k| * L^(a - k) *
        ((k.factorial:ℝ)/((1/Real.log P)/2)^k /
          (V:ℝ)^((1/Real.log P)/2))
theorem xiK {A C a L:ℝ} {H P V:ℕ}
    (hA:0≤ A) (ha:a≤0) (hL:1≤ L)
    (hlog:1≤ Real.log P) (hV:0 < V) :
    xbS A C a H P V L ≤
      C*L^(a - (H+1))*(Real.log P)^(Real.exp 1+(H+1:ℕ)) +
        A*(∑ k ∈ range (H+1),|xan a k| * (k.factorial:ℝ)*2^k) *
          (Real.log P)^(Real.exp 1+H)/(V:ℝ)^((1/Real.log P)/2):=by
  have hL0:0 < L:=by linarith
  have hlog0:0 < Real.log P:=by linarith
  have hV0:(0:ℝ) < V:=by exact_mod_cast hV
  have hVpow:0 < (V:ℝ)^((1/Real.log P)/2):=Real.rpow_pos_of_pos hV0 _
  have hsum:(∑ k ∈ range (H+1),|xan a k| * L^(a - k) *
      ((k.factorial:ℝ)/((1/Real.log P)/2)^k /
        (V:ℝ)^((1/Real.log P)/2))) ≤
      (∑ k ∈ range (H+1),|xan a k| * (k.factorial:ℝ)*2^k) *
        (Real.log P)^H/(V:ℝ)^((1/Real.log P)/2):=by
    rw [sum_mul,sum_div]
    apply sum_le_sum
    intro k hk
    have hkH:k≤ H:=by simpa only [mem_range,Nat.lt_succ_iff] using hk
    have hpow:(Real.log P)^k≤(Real.log P)^H:=pow_le_pow_right₀ hlog hkH
    have hunit:L^(a - k)≤1:=
      Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith [Nat.cast_nonneg k (α:=ℝ)])
    have hc:0 ≤ |xan a k| * (k.factorial:ℝ)*2^k:=by positivity
    calc
      _=(|xan a k| * (k.factorial:ℝ)*2^k) *
          ((Real.log P)^k*L^(a - k))/(V:ℝ)^((1/Real.log P)/2):=by
        simp only [div_pow,one_pow]
        field_simp
      _ ≤ _:=by
        apply div_le_div_of_nonneg_right _ hVpow.le
        apply mul_le_mul_of_nonneg_left _ hc
        simpa using mul_le_mul hpow hunit (Real.rpow_nonneg hL0.le _) (by positivity:(0:ℝ)≤(Real.log P)^H)
  unfold xbS
  refine add_le_add (le_refl _) ?_
  calc
    _≤ A*(Real.log P)^(Real.exp 1) *
        ((∑ k ∈ range (H+1),|xan a k| * (k.factorial:ℝ)*2^k) *
          (Real.log P)^H/(V:ℝ)^((1/Real.log P)/2)):=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hA (Real.rpow_nonneg hlog0.le _))
    _ = _:=by
      rw [Real.rpow_add hlog0,Real.rpow_natCast]
      ring
theorem xgM (c:ℕ → ℝ) (E:Finset ℕ)
    (z Y:ℝ) (H V:ℕ) (hY:0 < Y) :
    (∑ v ∈ Ioc 0 V,xad E z v/(v:ℝ) *
      xbx c z H (Real.log (Y/v))) =
      ∑ j ∈ range (H+1),c j * ∑ v ∈ Ioc 0 V,
        xad E z v/(v:ℝ)*(Real.log Y - Real.log v)^(z - 1 - j):=by
  unfold xbx
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro v hv
  have hv0:(0:ℝ) < v:=by exact_mod_cast (mem_Ioc.mp hv).1
  rw [Real.log_div hY.ne' hv0.ne']
  ring
theorem xip
    (hSD:PI.xar)
    (hM:PI.xac) {z:ℝ}
    (hz:z=1/4 ∨ z=1/2) :
    ∃ c:ℕ → ℝ,c 0=xao z ∧ 0 < c 0 ∧
      ∃ A:ℝ,0 < A ∧ ∀ H:ℕ,∃ Csd:ℝ,∃ C:ℕ → ℝ,
        0≤ Csd ∧ (∀ j,0≤ C j) ∧ ∀ (P V:ℕ) (Y:ℝ),
          2≤ P → 1≤ Real.log P → 0 < V → 9≤ Y → (V:ℝ)^2≤ Y →
          |xaz (Nat.primesLE P) z Y -
            Y * ∑ ν ∈ range (H+1),xay c (Nat.primesLE P) z ν *
              (Real.log Y)^(z - 1 - ν)| ≤
            Csd*Y*(Real.log Y/2)^(z - 2 - H) *
              (∑ v ∈ Ioc 0 V,|xad (Nat.primesLE P) z v| / (v:ℝ)) +
              |xbw (Nat.primesLE P) z ⌊Y⌋₊ V| +
              Y * ∑ j ∈ range (H+1),|c j| *
                xbS A (C j) (z - 1 - j) (H - j) P V (Real.log Y):=by
  obtain ⟨c,hc0,hcpos,hclassical⟩:=xku hSD hz
  obtain ⟨A,hA,hexp⟩:=xgL hM
  have hz0:0≤ z:=by rcases hz with rfl | rfl <;> norm_num
  have hzhalf:z≤1/2:=by rcases hz with rfl | rfl <;> norm_num
  refine ⟨c,hc0,hcpos,A,hA,fun H => ?_⟩
  obtain ⟨Csd,hCsd,hraw⟩:=hclassical H
  have hexists:=fun j:ℕ => hexp z (z - 1 - j) (H - j) hz0 hzhalf
  choose C hC hpower using hexists
  refine ⟨Csd,C,hCsd,hC,fun P V Y hP hlogP hV hY hV2 => ?_⟩
  have hY0:0 < Y:=by linarith
  have hY1:1 < Y:=by linarith
  have hL:0 < Real.log Y:=Real.log_pos hY1
  obtain ⟨hVfloor,hcut⟩:=xeE hY hV2
  have hsmall : ∀ v ∈ Ioc 0 V,Real.log v≤ Real.log Y/2:=by
    intro v hv
    have hv0:(0:ℝ) < v:=by exact_mod_cast (mem_Ioc.mp hv).1
    have hh:=(hcut v hv).2
    rw [Real.log_div hY0.ne' hv0.ne'] at hh
    linarith
  let W:=∑ v ∈ Ioc 0 V,xad (Nat.primesLE P) z v/(v:ℝ) *
    xbx c z H (Real.log (Y/v))
  let Q:=∑ ν ∈ range (H+1),xay c (Nat.primesLE P) z ν *
    (Real.log Y)^(z - 1 - ν)
  have hfirst:=hraw (Nat.primesLE P) Y V hY1 hVfloor
    (fun v hv => (hcut v hv).1) (fun v hv => (hcut v hv).2)
  have hsecond : |W - Q| ≤ ∑ j ∈ range (H+1),|c j| *
      xbS A (C j) (z - 1 - j) (H - j) P V (Real.log Y):=by
    dsimp [W,Q]
    rw [xgM c _ z Y H V hY0,
      xkg,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j hj
    rw [← mul_sub,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact hpower j P V (Real.log Y) hP hlogP hV hL hsmall
  have heq:xaz (Nat.primesLE P) z Y - Y*Q =
      (xaz (Nat.primesLE P) z Y - Y*W)+Y*(W - Q):=by ring
  change |xaz (Nat.primesLE P) z Y - Y*Q| ≤ _
  rw [heq]
  calc
    _ ≤ |xaz (Nat.primesLE P) z Y - Y*W| + |Y*(W - Q)|:=
      abs_add_le _ _
    _ = |xaz (Nat.primesLE P) z Y - Y*W| + Y * |W - Q|:=by
      rw [abs_mul,abs_of_pos hY0]
    _ ≤ _:=add_le_add hfirst (mul_le_mul_of_nonneg_left hsecond hY0.le)
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xcs (a:ℝ) (H:ℕ):ℝ:=
  ∑ k ∈ range (H+1),|xan a k| * (k.factorial:ℝ)*2^k
theorem xea (a:ℝ) (H:ℕ) :
    0≤ xcs a H:=sum_nonneg (fun _ _ => by positivity)
theorem xiL {A C z L:ℝ} {H j P V:ℕ}
    (hA:0≤ A) (hC:0≤ C) (hz:z≤1) (hj:j≤ H)
    (hL:1≤ L) (hlog:1≤ Real.log P) (hV:0 < V) :
    xbS A C (z - 1 - j) (H - j) P V L ≤
      C*L^(z - 2 - H)*(Real.log P)^(Real.exp 1+(H+1:ℕ)) +
        A*xcs (z - 1 - j) (H - j) *
          (Real.log P)^(Real.exp 1+H)/(V:ℝ)^((1/Real.log P)/2):=by
  have hj0:(0:ℝ)≤ j:=Nat.cast_nonneg j
  have hsub:((H - j:ℕ):ℝ)=H - j:=Nat.cast_sub hj
  have hexp:z - 1 - j - ((H - j:ℕ)+1)=z - 2 - H:=by
    rw [hsub]
    ring
  have hpow1:(Real.log P)^(Real.exp 1+(H - j+1:ℕ)) ≤
      (Real.log P)^(Real.exp 1+(H+1:ℕ)):=by
    apply Real.rpow_le_rpow_of_exponent_le hlog
    have hcast:((H - j+1:ℕ):ℝ)≤(H+1:ℕ):=by
      exact_mod_cast Nat.add_le_add_right (Nat.sub_le H j) 1
    linarith
  have hpow2:(Real.log P)^(Real.exp 1+(H - j:ℕ)) ≤
      (Real.log P)^(Real.exp 1+H):=by
    apply Real.rpow_le_rpow_of_exponent_le hlog
    have hcast:((H - j:ℕ):ℝ)≤ H:=by exact_mod_cast Nat.sub_le H j
    linarith
  have h:=xiK (C:=C) (H:=H - j) hA (by linarith:z - 1 - j≤0) hL hlog hV
  rw [hexp] at h
  refine h.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left hpow1 (by positivity)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hpow2
      (mul_nonneg hA (xea _ _))
theorem xir
    (hSD:PI.xar)
    (hM:PI.xac) {z:ℝ}
    (hz:z=1/4 ∨ z=1/2) :
    ∃ c:ℕ → ℝ,c 0=xao z ∧ 0 < c 0 ∧
      ∀ H:ℕ,∃ K:ℝ,0≤ K ∧ ∀ (P V:ℕ) (Y:ℝ),
        2≤ P → 1≤ Real.log P → 0 < V → 9≤ Y → 1≤ Real.log Y →
        (V:ℝ)^2≤ Y →
        |xaz (Nat.primesLE P) z Y -
          Y * ∑ ν ∈ range (H+1),xay c (Nat.primesLE P) z ν *
            (Real.log Y)^(z - 1 - ν)| ≤
          Y*K*((Real.log Y)^(z - 2 - H) *
            (Real.log P)^(Real.exp 1+(H+1:ℕ)) +
            (Real.log P)^(Real.exp 1+H)/(V:ℝ)^((1/Real.log P)/2)):=by
  obtain ⟨c,hc0,hcpos,A,hA,hraw⟩:=xip hSD hM hz
  obtain ⟨M,hMpos,hmom⟩:=xcy hM
  obtain ⟨T,hTpos,htail⟩:=xkl hM
  have hz0:0≤ z:=by rcases hz with rfl | rfl <;> norm_num
  have hzhalf:z≤1/2:=by rcases hz with rfl | rfl <;> norm_num
  refine ⟨c,hc0,hcpos,fun H => ?_⟩
  obtain ⟨Csd,C,hCsd,hC,hbound⟩:=hraw H
  let E:=Csd*M*(2:ℝ)^(-(z - 2 - H))
  let F:=∑ j ∈ range (H+1),|c j| * C j
  let G:=∑ j ∈ range (H+1),|c j| * A*xcs (z - 1 - j) (H - j)
  have hE:0≤ E:=by dsimp [E]; positivity
  have hF:0≤ F:=sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (hC j))
  have hG:0≤ G:=sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) hA.le) (xea _ _))
  refine ⟨E+F+T+G,by positivity,fun P V Y hP hlog hV hY hLY hV2 => ?_⟩
  let L:=Real.log Y
  let U:=L^(z - 2 - H)*(Real.log P)^(Real.exp 1+(H+1:ℕ))
  let W:=(Real.log P)^(Real.exp 1+H)/(V:ℝ)^((1/Real.log P)/2)
  have hL:0 < L:=by dsimp [L]; linarith
  have hlog0:0 < Real.log P:=by linarith
  have hY0:0≤ Y:=by linarith
  have hU:0≤ U:=by dsimp [U]; positivity
  have hW:0≤ W:=by dsimp [W]; positivity
  have hm:=hmom P (Ioc 0 V) z 0 hP hlog hz0 hzhalf
  simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,Nat.cast_zero,add_zero] at hm
  have hlogpow:(Real.log P)^(Real.exp 1) ≤
      (Real.log P)^(Real.exp 1+(H+1:ℕ)):=by
    apply Real.rpow_le_rpow_of_exponent_le hlog
    have hn:(0:ℝ)≤(H+1:ℕ):=Nat.cast_nonneg _
    linarith
  have hclassical:Csd*Y*(L/2)^(z - 2 - H) *
      (∑ v ∈ Ioc 0 V,|xad (Nat.primesLE P) z v| / (v:ℝ)) ≤
      Y*E*U:=by
    calc
      _≤ Csd*Y*(L/2)^(z - 2 - H) *
          (M*(Real.log P)^(Real.exp 1)):=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _≤ Csd*Y*(L/2)^(z - 2 - H) *
          (M*(Real.log P)^(Real.exp 1+(H+1:ℕ))):=by gcongr
      _ = _:=by
        dsimp [E,U]
        rw [Real.div_rpow hL.le (by norm_num:(0:ℝ)≤2),
          Real.rpow_neg (by norm_num:(0:ℝ)≤2)]
        ring
  have htail' : |xbw (Nat.primesLE P) z ⌊Y⌋₊ V| ≤ Y*T*W:=by
    have h:=htail P ⌊Y⌋₊ V z hP hlog hV hz0 hzhalf
    have hV1:(1:ℝ)≤ V:=by exact_mod_cast hV
    have hp:(V:ℝ)^((1/Real.log P)/2)≤(V:ℝ)^(1/Real.log P):=by
      apply Real.rpow_le_rpow_of_exponent_le hV1
      have hpos:0 < 1/Real.log P:=by positivity
      linarith
    have hlogpow' : (Real.log P)^(Real.exp 1) ≤
        (Real.log P)^(Real.exp 1+H):=by
      apply Real.rpow_le_rpow_of_exponent_le hlog
      linarith [Nat.cast_nonneg H (α:=ℝ)]
    calc
      _≤(⌊Y⌋₊ : ℝ)/(V:ℝ)^(1/Real.log P) *
          (T*(Real.log P)^(Real.exp 1)):=h
      _≤ Y/(V:ℝ)^((1/Real.log P)/2) *
          (T*(Real.log P)^(Real.exp 1+H)):=by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · exact div_le_div₀ (by positivity) (Nat.floor_le hY0) (by positivity) hp
        · exact mul_le_mul_of_nonneg_left hlogpow' hTpos.le
      _ = _:=by dsimp [W]; ring
  have hpowers:(∑ j ∈ range (H+1),|c j| *
      xbS A (C j) (z - 1 - j) (H - j) P V L)≤ F*U+G*W:=by
    calc
      _ ≤ ∑ j ∈ range (H+1),|c j| * (C j*U +
          A*xcs (z - 1 - j) (H - j)*W):=by
        apply sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hjH:j≤ H:=by simpa only [mem_range,Nat.lt_succ_iff] using hj
        simpa only [U,W,mul_div_assoc,mul_assoc] using
          xiL hA.le (hC j) (by linarith:z≤1) hjH hLY hlog hV
      _ = _:=by
        dsimp [F,G]
        simp only [mul_add,sum_add_distrib,sum_mul]
        apply congrArg₂ (· + ·) <;> apply sum_congr rfl <;> intro j _ <;> ring
  have h:=hbound P V Y hP hlog hV hY hV2
  change _≤ Y*(E+F+T+G)*(U+W)
  refine h.trans ?_
  change _+_+Y*_ ≤ _
  have hsum:=add_le_add (add_le_add hclassical htail')
    (mul_le_mul_of_nonneg_left hpowers hY0)
  refine hsum.trans ?_
  nlinarith [mul_nonneg hY0 (mul_nonneg (add_nonneg hE hF) hW),
    mul_nonneg hY0 (mul_nonneg (add_nonneg hTpos.le hG) hU)]
end JD
end OAI

namespace OAI
namespace JD
open Filter Asymptotics
open scoped Topology
theorem xkD {a K C:ℝ}
    (ha:0 < a) (hK:0 < K) (hC:0≤ C) (D:ℝ) :
    Tendsto (fun B:ℝ => B^D*(Real.log B)^C *
      Real.exp (-(B^a/(K*Real.log B)))) atTop (𝓝 0):=by
  have ha2:0 < a/2:=by positivity
  have hbase:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((D+C)/(a/2)) (1/K) (by positivity)).comp (tendsto_rpow_atTop ha2)
  have hlim:Tendsto (fun B:ℝ => B^(D+C) *
      Real.exp (-(1/K)*B^(a/2))) atTop (𝓝 0):=by
    apply hbase.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
    dsimp
    rw [← Real.rpow_mul hB.le]
    congr 2
    field_simp
  have hsmall:=(isLittleO_log_rpow_atTop ha2).def (by norm_num:(0:ℝ) < 1)
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with B hB
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Real.log_pos hB).le _))
      (Real.exp_pos _).le
  · filter_upwards [eventually_gt_atTop (1:ℝ),hsmall] with B hB hs
    have hB0:0 < B:=by linarith
    have hlog:0 < Real.log B:=Real.log_pos hB
    have hlogpow:Real.log B≤ B^(a/2):=by
      simpa only [Real.norm_eq_abs,abs_of_pos hlog,
        abs_of_pos (Real.rpow_pos_of_pos hB0 _),one_mul] using hs
    have hlogB:Real.log B≤ B:=by linarith [Real.log_le_sub_one_of_pos hB0]
    have hlogC:(Real.log B)^C≤ B^C:=
      Real.rpow_le_rpow hlog.le hlogB hC
    have hden:K*Real.log B≤ K*B^(a/2):=
      mul_le_mul_of_nonneg_left hlogpow hK.le
    have hquot:(1/K)*B^(a/2)≤ B^a/(K*Real.log B):=by
      calc
        _=B^a/(K*B^(a/2)):=by
          have hsquare:B^a=B^(a/2)*B^(a/2):=by
            rw [← Real.rpow_add hB0]
            congr 1
            ring
          rw [hsquare]
          field_simp
        _ ≤ _:=div_le_div_of_nonneg_left (Real.rpow_nonneg hB0.le _)
          (mul_pos hK hlog) hden
    have hexp:Real.exp (-(B^a/(K*Real.log B))) ≤
        Real.exp (-(1/K)*B^(a/2)):=by
      apply Real.exp_le_exp.mpr
      linarith
    calc
      _≤(B^D*B^C)*Real.exp (-(1/K)*B^(a/2)):=
        mul_le_mul (mul_le_mul_of_nonneg_left hlogC (Real.rpow_nonneg hB0.le _))
          hexp (Real.exp_pos _).le (by positivity)
      _ = _:=by rw [← Real.rpow_add hB0]
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
noncomputable def xaD (Y:ℝ):ℕ:=⌊Real.exp (Real.log Y/2)⌋₊
theorem xcw {Y:ℝ} (hY:0 < Y) (hL:16≤ Real.log Y) :
    0 < xaD Y ∧ (xaD Y:ℝ)^2≤ Y ∧
      Real.log Y/4≤ Real.log (xaD Y):=by
  let t:=Real.exp (Real.log Y/2)
  have ht0:0 < t:=Real.exp_pos _
  have ht2:2≤ t:=by
    have h:=Real.add_one_le_exp (Real.log Y/2)
    dsimp [t]
    linarith
  have ht1:1≤ t:=by linarith
  have hV:0 < xaD Y:=Nat.floor_pos.mpr ht1
  have hVle:(xaD Y:ℝ)≤ t:=Nat.floor_le ht0.le
  have hVhalf:t/2≤(xaD Y:ℝ):=by
    have h:=Nat.lt_floor_add_one t
    change t < (xaD Y:ℝ)+1 at h
    linarith
  refine ⟨hV,?_,?_⟩
  · have heq:t^2=Y:=by
      dsimp [t]
      rw [sq,← Real.exp_add,add_halves,Real.exp_log hY]
    have hV0:(0:ℝ)≤ xaD Y:=Nat.cast_nonneg _
    nlinarith
  · have h:=Real.log_le_log (div_pos ht0 (by norm_num)) hVhalf
    rw [Real.log_div ht0.ne' (by norm_num:(2:ℝ) ≠ 0),Real.log_exp] at h
    have hlog2:=Real.log_two_lt_d9
    linarith
theorem xkB {Y:ℝ} {P:ℕ}
    (hY:0 < Y) (hL:16≤ Real.log Y) (hP:0 < Real.log P) :
    1/(xaD Y:ℝ)^((1/Real.log P)/2) ≤
      Real.exp (-(Real.log Y/(8*Real.log P))):=by
  obtain ⟨hV,_,hlogV⟩:=xcw hY hL
  have hV0:(0:ℝ) < xaD Y:=by exact_mod_cast hV
  rw [Real.rpow_def_of_pos hV0,one_div,← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have h:=mul_le_mul_of_nonneg_right hlogV
    (show 0≤(1/Real.log P)/2 by positivity)
  have heq:(Real.log Y/4)*((1/Real.log P)/2) =
      Real.log Y/(8*Real.log P):=by ring
  rw [heq] at h
  linarith
theorem xiq
    (hSD:PI.xar)
    (hM:PI.xac) {z:ℝ}
    (hz:z=1/4 ∨ z=1/2) :
    ∃ c:ℕ → ℝ,c 0=xao z ∧ 0 < c 0 ∧
      ∀ H:ℕ,∃ K:ℝ,0≤ K ∧ ∀ (P:ℕ) (Y:ℝ),
        2≤ P → 1≤ Real.log P → 9≤ Y → 16≤ Real.log Y →
        |xaz (Nat.primesLE P) z Y -
          Y * ∑ ν ∈ range (H+1),xay c (Nat.primesLE P) z ν *
            (Real.log Y)^(z - 1 - ν)| ≤
          Y*K*((Real.log Y)^(z - 2 - H) *
            (Real.log P)^(Real.exp 1+(H+1:ℕ)) +
            (Real.log P)^(Real.exp 1+H) *
              Real.exp (-(Real.log Y/(8*Real.log P)))):=by
  obtain ⟨c,hc0,hcpos,horders⟩:=xir hSD hM hz
  refine ⟨c,hc0,hcpos,fun H => ?_⟩
  obtain ⟨K,hK,hbound⟩:=horders H
  refine ⟨K,hK,fun P Y hP hlog hY hL => ?_⟩
  have hY0:0 < Y:=by linarith
  obtain ⟨hV,hV2,_⟩:=xcw hY0 hL
  refine (hbound P (xaD Y) Y hP hlog hV hY (by linarith) hV2).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hY0.le hK)
  apply add_le_add (le_refl _)
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (xkB hY0 hL (by linarith))
    (Real.rpow_nonneg (by linarith) _)
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xbk (z:ℝ) (H:ℕ) (B:ℝ):ℝ:=
  (B^(89/100:ℝ))^(z - 2 - H) *
      (1000*Real.log B)^(Real.exp 1+(H+1:ℕ)) +
    (1000*Real.log B)^(Real.exp 1+H) *
      Real.exp (-(B^(89/100:ℝ)/(8000*Real.log B)))
theorem xek {z D:ℝ} {H:ℕ}
    (hH:D+(89/100:ℝ)*(z - 2 - H) < 0) :
    Tendsto (fun B:ℝ => B^D*xbk z H B) atTop (𝓝 0):=by
  let a:ℝ:=D+(89/100:ℝ)*(z - 2 - H)
  let C:ℝ:=Real.exp 1+(H+1:ℕ)
  have ha:0 < -a:=by dsimp [a]; linarith
  have hfirst:=(xbB C ha).const_mul ((1000:ℝ)^C)
  have hsecond:=(xkD (by norm_num:(0:ℝ) < 89/100)
    (by norm_num:(0:ℝ) < 8000)
    (by positivity:0≤ Real.exp 1+H) D).const_mul
      ((1000:ℝ)^(Real.exp 1+H))
  have hsum:=hfirst.add hsecond
  simp only [mul_zero,add_zero] at hsum
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with B hB
  have hB0:0 < B:=by linarith
  have hlog:0≤ Real.log B:=(Real.log_pos hB).le
  dsimp [xbk,a,C]
  rw [Real.mul_rpow (by norm_num:(0:ℝ)≤1000) hlog,
    Real.mul_rpow (by norm_num:(0:ℝ)≤1000) hlog,
    Real.rpow_neg hB0.le,div_inv_eq_mul,← Real.rpow_mul hB0.le]
  rw [mul_add,← mul_assoc (B^D),← Real.rpow_add hB0]
  congr 1 <;> ring
theorem xeo {z Y:ℝ} {B H:ℕ}
    (hB:1 < B) (hz:z≤1) (hY:(B:ℝ)^(89/100:ℝ)≤ Real.log Y) :
    (Real.log Y)^(z - 2 - H) *
        (Real.log (xab B))^(Real.exp 1+(H+1:ℕ)) +
      (Real.log (xab B))^(Real.exp 1+H) *
        Real.exp (-(Real.log Y/(8*Real.log (xab B)))) ≤
      xbk z H B:=by
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  have hB0:(0:ℝ) < B:=by linarith
  have hlog:0 < Real.log B:=Real.log_pos hBreal
  have hcut:Real.log (xab B)=1000*Real.log B:=by
    simp only [xab,Nat.cast_pow,Real.log_pow]
    norm_num
  have hexp:z - 2 - (H:ℝ)≤0:=by linarith [Nat.cast_nonneg H (α:=ℝ)]
  have hpow:=Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hB0 _) hY hexp
  rw [hcut]
  unfold xbk
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by positivity) _)
  · apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
    apply Real.exp_le_exp.mpr
    have hdiv:=div_le_div_of_nonneg_right hY (by positivity:0≤8000*Real.log B)
    convert! neg_le_neg hdiv using 1
    congr 1
    ring
theorem xdV
    (hSD:PI.xar)
    (hM:PI.xac) {z:ℝ}
    (hz:z=1/4 ∨ z=1/2) (D:ℝ) :
    ∃ c:ℕ → ℝ,c 0=xao z ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K:ℝ,0≤ K ∧ ∀ᶠ B:ℕ in atTop,∀ Y:ℝ,
        (B:ℝ)^(89/100:ℝ)≤ Real.log Y → 9≤ Y →
        |xaz (Nat.primesLE (xab B)) z Y -
          Y * ∑ ν ∈ range (H+1),
            xay c (Nat.primesLE (xab B)) z ν *
              (Real.log Y)^(z - 1 - ν)| ≤ K*Y*(B:ℝ)^(-D):=by
  obtain ⟨c,hc0,hcpos,horders⟩:=xiq hSD hM hz
  obtain ⟨H,hH⟩:=exists_nat_gt (D/(89/100:ℝ))
  have hz1:z≤1:=by rcases hz with rfl | rfl <;> norm_num
  have hgap:D+(89/100:ℝ)*(z - 2 - H) < 0:=by
    have hHD:D < (H:ℝ)*(89/100:ℝ):=
      (div_lt_iff₀ (by norm_num:(0:ℝ) < 89/100)).mp hH
    linarith
  obtain ⟨K,hK,hbound⟩:=horders H
  refine ⟨c,hc0,hcpos,H,K,hK,?_⟩
  have hlim:=(xek hgap).comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ B:ℕ in atTop,
      (B:ℝ)^D*xbk z H B≤1:=
    hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1))
  have hlarge : ∀ᶠ B:ℕ in atTop,(16:ℝ)≤(B:ℝ)^(89/100:ℝ):=
    ((tendsto_rpow_atTop (by norm_num:(0:ℝ) < 89/100)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 16)
  have hP : ∀ᶠ B:ℕ in atTop,2≤ xab B:=
    xbz.eventually (eventually_ge_atTop 2)
  have hlog : ∀ᶠ B:ℕ in atTop,1≤ Real.log (xab B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xbz)).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hsmall,hlarge,hP,hlog,eventually_gt_atTop 1] with B hs hl hp hlogP hB
  intro Y hY hY9
  have hB0:(0:ℝ) < B:=by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have henv:xbk z H B≤(B:ℝ)^(-D):=by
    rw [Real.rpow_neg hB0.le,← one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hB0 D)).mpr (by simpa [mul_comm] using hs)
  calc
    _≤ Y*K*((Real.log Y)^(z - 2 - H) *
          (Real.log (xab B))^(Real.exp 1+(H+1:ℕ)) +
        (Real.log (xab B))^(Real.exp 1+H) *
          Real.exp (-(Real.log Y/(8*Real.log (xab B))))):=
      hbound (xab B) Y hp hlogP hY9 (hl.trans hY)
    _≤ Y*K*xbk z H B:=
      mul_le_mul_of_nonneg_left (xeo hB hz1 hY)
        (mul_nonneg (by linarith) hK)
    _≤ Y*K*(B:ℝ)^(-D):=mul_le_mul_of_nonneg_left henv (by positivity)
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xcZ (c:ℕ → ℝ) (E:Finset ℕ)
    (z:ℝ) (H:ℕ) {L:ℝ} (hL:0 < L) :
    ContinuousAt (xbE c E z H) L:=by
  apply tendsto_finsetSum
  intro j _
  apply continuousAt_const.mul
  apply ContinuousAt.add
  · exact continuousAt_id.rpow_const (Or.inl hL.ne')
  · exact continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hL.ne'))
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xiT
    (hM:PI.xac) :
    ∃ A:ℝ,0 < A ∧ ∀ (X Y z:ℝ),2≤ X → X≤ Y → 0≤ z → z≤1 →
      xai (xal Y X) z≤ A*(Real.log X/Real.log Y)^z:=by
  obtain ⟨C,hC,hinterval⟩:=xcU hM
  refine ⟨Real.exp (2+2*C/Real.log 2),Real.exp_pos _,?_⟩
  intro X Y z hX hXY hz hz1
  have hlog2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hlogX:0 < Real.log X:=Real.log_pos (by linarith)
  have hlogY:0 < Real.log Y:=Real.log_pos (by linarith)
  have hQ : ∀ p ∈ xal Y X,p.Prime:=
    fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hcut : ∀ p ∈ xal Y X,1 < p:=
    fun p hp => (hQ p hp).one_lt
  have hlocal:=xef (xal Y X) hQ hz hz1 (by decide:(1:ℕ) ≠ 0) hcut
  have hsum:=hinterval X Y hX hXY
  have hlogratio:Real.log (Real.log Y/Real.log X)=Real.log (Real.log Y) - Real.log (Real.log X):=
    Real.log_div hlogY.ne' hlogX.ne'
  have hdivX:C/Real.log X≤ C/Real.log 2:=
    div_le_div_of_nonneg_left hC hlog2 (Real.log_le_log (by norm_num) hX)
  have hdivY:C/Real.log Y≤ C/Real.log 2:=
    div_le_div_of_nonneg_left hC hlog2 (Real.log_le_log (by norm_num) (hX.trans hXY))
  have hsumlow:=(abs_le.mp hsum).1
  have hlocalup:=(abs_le.mp hlocal).2
  have hzsq:z^2≤1:=by nlinarith
  have hscaled:=mul_le_mul_of_nonneg_left hsumlow hz
  have hsumerr:z*(C/Real.log Y+C/Real.log X)≤2*C/Real.log 2:=by
    calc
      _≤1*(C/Real.log Y+C/Real.log X):=
        mul_le_mul_of_nonneg_right hz1 (by positivity)
      _=C/Real.log Y+C/Real.log X:=one_mul _
      _≤ C/Real.log 2+C/Real.log 2:=add_le_add hdivY hdivX
      _ = _:=by ring
  have hlogbound:Real.log (xai (xal Y X) z) ≤
      2+2*C/Real.log 2 - z*Real.log (Real.log Y/Real.log X):=by
    change Real.log (xai (xal Y X) z) +
      z*(∑ p ∈ xal Y X,1/(p:ℝ))≤2*z^2/(1:ℕ) at hlocalup
    rw [hlogratio]
    norm_num only [Nat.cast_one,div_one] at hlocalup
    nlinarith
  have hpositive:0 < xai (xal Y X) z:=by
    apply prod_pos
    intro p hp
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hQ p hp).pos
    have hp1:(1:ℝ) < p:=by exact_mod_cast (hQ p hp).one_lt
    have hfrac:z/(p:ℝ) < 1:=(div_lt_one hp0).mpr (hz1.trans_lt hp1)
    linarith
  calc
    _=Real.exp (Real.log (xai (xal Y X) z)):=(Real.exp_log hpositive).symm
    _≤ Real.exp (2+2*C/Real.log 2 - z*Real.log (Real.log Y/Real.log X)):=
      Real.exp_le_exp.mpr hlogbound
    _ = _:=by
      rw [sub_eq_add_neg,Real.exp_add,Real.rpow_def_of_pos (div_pos hlogX hlogY),
        Real.log_div hlogX.ne' hlogY.ne',Real.log_div hlogY.ne' hlogX.ne']
      congr 2
      ring
end JD
end OAI

namespace OAI
namespace JD
open scoped BigOperators
noncomputable def xcb (hit retained:Bool):ℝ:=
  if hit then xbb (1/2) retained else if retained then 0 else 1
theorem xhk (q:ℝ) (b:Bool) :
    (∑ hit,xbb q hit*xcb hit b)=xbb (q/2) b:=by
  cases b <;> simp [xcb,xbb] <;> ring
noncomputable def xcG {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι → ℝ) (x:ι → Bool):ℝ:=xbr (fun i => xbb (q i)) x
noncomputable def xbR {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x y:ι → Bool):ℝ:=xbr (fun i => xcb (x i)) y
theorem xhl {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι → ℝ) (y:ι → Bool) :
    (∑ x,xcG q x*xbR x y) =
      xcG (fun i => q i/2) y:=by
  classical
  simp only [xcG,xbR,xbr,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i hit => xbb (q i) hit *
    xcb hit (y i))]
  simp_rw [xhk]
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xby {q:ℕ}
    (χ:DirichletCharacter ℂ q) (z Y:ℝ):ℂ:=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊,(xat z n:ℂ)*χ (n:ZMod q)
namespace PI
def xaA:Prop:=
  ∀ z:ℝ,z=1/4 ∨ z=1/2 →
    ∀ C D:ℝ,0 < C → 0≤ D → ∃ K:ℝ,0≤ K ∧
      ∀ Y:ℝ,3≤ Y → ∀ q:ℕ,∀ [NeZero q],
        (q:ℝ)≤(Real.log Y)^C →
        ∀ χ:DirichletCharacter ℂ q,χ ≠ 1 →
          ‖xby χ z Y‖ ≤ K*Y*(Real.log Y)^(-D)
end PI
end JD
end OAI

namespace OAI
namespace JD
open Finset ArithmeticFunction
noncomputable def characterTwist {q:ℕ} (χ:DirichletCharacter ℂ q)
    (f:ArithmeticFunction ℝ):ArithmeticFunction ℂ:=
  ⟨fun n => (f n:ℂ)*χ (n:ZMod q),by simp⟩
@[simp] theorem xcK {q:ℕ} (χ:DirichletCharacter ℂ q)
    (f:ArithmeticFunction ℝ) (n:ℕ) :
    characterTwist χ f n=(f n:ℂ)*χ (n:ZMod q):=rfl
theorem xfU {q:ℕ} (χ:DirichletCharacter ℂ q)
    (f g:ArithmeticFunction ℝ) :
    characterTwist χ (f*g)=characterTwist χ f*characterTwist χ g:=by
  ext n
  simp only [xcK,mul_apply,Complex.ofReal_sum]
  rw [sum_mul]
  apply sum_congr rfl
  intro ab hab
  have hmul:ab.1*ab.2=n:=(Nat.mem_divisorsAntidiagonal.mp hab).1
  rw [← hmul,Nat.cast_mul,map_mul,Complex.ofReal_mul]
  ring
noncomputable def xcu {q:ℕ} (χ:DirichletCharacter ℂ q)
    (E:Finset ℕ) (z Y:ℝ):ℂ:=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊,(xam E z n:ℂ)*χ (n:ZMod q)
noncomputable def xbO {q:ℕ} (χ:DirichletCharacter ℂ q)
    (E:Finset ℕ) (z:ℝ) (N V:ℕ):ℂ:=
  ∑ v ∈ Ioc V N,(xad E z v:ℂ)*χ (v:ZMod q) *
    xby χ z ((N/v:ℕ):ℝ)
theorem xkd {q:ℕ} (χ:DirichletCharacter ℂ q)
    (E:Finset ℕ) (z Y:ℝ) (V:ℕ) (hV:V ≤ ⌊Y⌋₊) :
    xcu χ E z Y =
      (∑ v ∈ Ioc 0 V,(xad E z v:ℂ)*χ (v:ZMod q) *
        xby χ z (Y/v)) +
      xbO χ E z ⌊Y⌋₊ V:=by
  have hconv:=congrArg (characterTwist χ) (xeH E z)
  rw [xfU,mul_comm] at hconv
  change (∑ n ∈ Ioc 0 ⌊Y⌋₊,characterTwist χ (xam E z) n) = _
  rw [← hconv,sum_Ioc_mul_eq_sum_sum,
    ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le V) hV,sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  congr 1
  · apply sum_congr rfl
    intro v _
    simp only [xcK,xby,Nat.floor_div_natCast]
  · simp only [xbO,xby,Nat.floor_natCast,
      xcK]
theorem xlH {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) {z:ℝ} (hz:0≤ z) (hz1:z≤1) (N:ℕ) :
    ‖xby χ z N‖ ≤ N:=by
  unfold xby
  rw [Nat.floor_natCast]
  calc
    _ ≤ ∑ n ∈ Ioc 0 N,‖(xat z n:ℂ)*χ (n:ZMod q)‖:=norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc 0 N,(1:ℝ):=by
      apply sum_le_sum
      intro n _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc
        _≤(1:ℝ)*1:=mul_le_mul (squarefreeWeight_abs_le_one hz hz1 n)
          (χ.norm_le_one _) (norm_nonneg _) zero_le_one
        _ = _:=by ring
    _ = _:=by simp
theorem xfT {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (E:Finset ℕ) {z ε:ℝ}
    (hz:0≤ z) (hz1:z≤1) (hε:0 ≤ ε) (N V:ℕ) (hV:0 < V) :
    ‖xbO χ E z N V‖ ≤
      ((N:ℝ)/(V:ℝ)^ε) *
        ∑ v ∈ Ioc V N,|xad E z v| / (v:ℝ)^(1 - ε):=by
  have hV' : (0:ℝ) < V:=by exact_mod_cast hV
  have htail:=xdM (Ioc V N) (fun v:ℕ => (v:ℝ))
    (fun v => |xad E z v|) hV' hε
    (fun v hv => by exact_mod_cast (mem_Ioc.mp hv).1.le)
    (fun _ _ => abs_nonneg _)
  calc
    _≤(N:ℝ) * ∑ v ∈ Ioc V N,|xad E z v| / (v:ℝ):=by
      unfold xbO
      rw [mul_sum]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro v hv
      have hvpos:(0:ℝ) < v:=by exact_mod_cast
        ((mem_Ioc.mp hv).1.trans_le' (Nat.zero_le V))
      have hfloor:((N/v:ℕ):ℝ)≤(N:ℝ)/v:=by
        apply (le_div_iff₀ hvpos).mpr
        exact_mod_cast Nat.div_mul_le_self N v
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc
        _ ≤ |xad E z v| * ((N/v:ℕ):ℝ):=
          mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _))
            (xlH χ hz hz1 _) (norm_nonneg _) (abs_nonneg _)
        _ ≤ |xad E z v| * ((N:ℝ)/v):=
          mul_le_mul_of_nonneg_left hfloor (abs_nonneg _)
        _ = _:=by ring
    _≤(N:ℝ)*((∑ v ∈ Ioc V N,|xad E z v| /
        (v:ℝ)^(1 - ε))/(V:ℝ)^ε):=
      mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xlm {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (E:Finset ℕ) (z Y D:ℝ) (V:ℕ)
    {K:ℝ} (hK:0≤ K) (hY:1 < Y) (hD:0≤ D)
    (hbound : ∀ v ∈ Ioc 0 V,
      ‖xby χ z (Y/v)‖ ≤
        K*(Y/v)*(Real.log (Y/v))^(-D))
    (hlog : ∀ v ∈ Ioc 0 V,Real.log Y/2≤ Real.log (Y/v)) :
    ‖∑ v ∈ Ioc 0 V,(xad E z v:ℂ)*χ (v:ZMod q) *
      xby χ z (Y/v)‖ ≤
        K*Y*(Real.log Y/2)^(-D) *
          ∑ v ∈ Ioc 0 V,|xad E z v| / (v:ℝ):=by
  have hlogpos:0 < Real.log Y/2:=div_pos (Real.log_pos hY) (by norm_num)
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro v hv
  have hpow:=Real.rpow_le_rpow_of_nonpos hlogpos (hlog v hv) (neg_nonpos.mpr hD)
  have hv0:(0:ℝ) < v:=by exact_mod_cast (mem_Ioc.mp hv).1
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |xad E z v| * (K*(Y/v)*(Real.log (Y/v))^(-D)):=
      mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _))
        (hbound v hv) (norm_nonneg _) (abs_nonneg _)
    _ ≤ |xad E z v| * (K*(Y/v)*(Real.log Y/2)^(-D)):=by
      gcongr
    _ = _:=by ring
theorem xke
    (hSW:PI.xaA) {z:ℝ}
    (hz:z=1/4 ∨ z=1/2) {C D:ℝ} (hC:0 < C) (hD:0≤ D) :
    ∃ K:ℝ,0≤ K ∧ ∀ (E:Finset ℕ) (Y:ℝ) (V:ℕ),
      9≤ Y → (V:ℝ)^2≤ Y → ∀ (q:ℕ) [NeZero q],
      (q:ℝ)≤(Real.log Y/2)^C → ∀ χ:DirichletCharacter ℂ q,χ ≠ 1 →
      ‖xcu χ E z Y‖ ≤
        K*Y*(Real.log Y/2)^(-D) *
          (∑ v ∈ Ioc 0 V,|xad E z v| / (v:ℝ)) +
        ‖xbO χ E z ⌊Y⌋₊ V‖:=by
  obtain ⟨K,hK,hbound⟩:=hSW z hz C D hC hD
  refine ⟨K,hK,fun E Y V hY hV q _ hq χ hχ => ?_⟩
  obtain ⟨hVN,hsize⟩:=xeE hY hV
  have hY1:1 < Y:=by linarith
  have hsmall:=xlm χ E z Y D V hK hY1 hD
    (fun v hv => hbound (Y/v) (hsize v hv).1 q
      (hq.trans (Real.rpow_le_rpow (by positivity [Real.log_pos hY1])
        (hsize v hv).2 hC.le)) χ hχ)
    (fun v hv => (hsize v hv).2)
  rw [xkd χ E z Y V hVN]
  exact (norm_add_le _ _).trans (add_le_add hsmall (le_refl _))
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
theorem xkC {Y:ℝ} {P:ℕ}
    (hY:0 < Y) (hL:16≤ Real.log Y) (hP:0 < Real.log P) :
    1/(xaD Y:ℝ)^(1/Real.log P) ≤
      Real.exp (-(Real.log Y/(8*Real.log P))):=by
  obtain ⟨hV,_,hlogV⟩:=xcw hY hL
  have hV0:(0:ℝ) < xaD Y:=by exact_mod_cast hV
  rw [Real.rpow_def_of_pos hV0,one_div,← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have h:=mul_le_mul_of_nonneg_right hlogV
    (show 0≤1/Real.log P by positivity)
  have hpos:0≤ Real.log Y/(8*Real.log P):=by positivity
  have heq:(Real.log Y/4)*(1/Real.log P) =
      2*(Real.log Y/(8*Real.log P)):=by ring
  rw [heq] at h
  linarith
theorem xkc
    (hSW:PI.xaA)
    (hM:PI.xac) {z:ℝ}
    (hz:z=1/4 ∨ z=1/2) {D:ℝ} (hD:0≤ D) :
    ∃ K:ℝ,0≤ K ∧ ∀ (P:ℕ) (Y:ℝ),
      2≤ P → 1≤ Real.log P → 9≤ Y → 16≤ Real.log Y →
      ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(Real.log Y/2)^(200:ℝ) →
      ∀ χ:DirichletCharacter ℂ q,χ ≠ 1 →
      ‖xcu χ (Nat.primesLE P) z Y‖ ≤
        Y*K*((Real.log Y)^(-D)*(Real.log P)^(Real.exp 1+1) +
          (Real.log P)^(Real.exp 1)*Real.exp (-(Real.log Y/(8*Real.log P)))):=by
  obtain ⟨C,hC,hbound⟩:=xke hSW hz (by norm_num:(0:ℝ) < 200) hD
  obtain ⟨A,hA,hmom⟩:=xcy hM
  obtain ⟨A',hA',hshift⟩:=xcA hM
  let K:=C*A*(2:ℝ)^D+A'
  have hz0:0≤ z:=by rcases hz with rfl | rfl <;> norm_num
  have hzh:z≤1/2:=by rcases hz with rfl | rfl <;> norm_num
  have hK:0≤ K:=by dsimp [K]; positivity
  refine ⟨K,hK,fun P Y hP hlogP hY hL q _ hq χ hχ => ?_⟩
  have hY0:0 < Y:=by linarith
  have hLP:0 < Real.log P:=by linarith
  have hLY:0 < Real.log Y:=by linarith
  obtain ⟨hV,hV2,_⟩:=xcw hY0 hL
  have hmain:=hbound (Nat.primesLE P) Y (xaD Y) hY hV2 q hq χ hχ
  have habs:(∑ v ∈ Ioc 0 (xaD Y),
      |xad (Nat.primesLE P) z v| / (v:ℝ))≤ A*(Real.log P)^(Real.exp 1):=by
    simpa using hmom P (Ioc 0 (xaD Y)) z 0 hP hlogP hz0 hzh
  have htail : ‖xbO χ (Nat.primesLE P) z ⌊Y⌋₊ (xaD Y)‖ ≤
      Y*A' * (Real.log P)^(Real.exp 1)*Real.exp (-(Real.log Y/(8*Real.log P))):=by
    have ht:=xfT χ (Nat.primesLE P) hz0 (by linarith)
      (by positivity:0≤1/Real.log P) ⌊Y⌋₊ (xaD Y) hV
    calc
      _≤((⌊Y⌋₊ : ℝ)/(xaD Y:ℝ)^(1/Real.log P)) *
          (A' * (Real.log P)^(Real.exp 1)):=
        ht.trans (mul_le_mul_of_nonneg_left
          (hshift P (Ioc (xaD Y) ⌊Y⌋₊) z hP hlogP hz0 hzh) (by positivity))
      _≤(Y/(xaD Y:ℝ)^(1/Real.log P)) *
          (A' * (Real.log P)^(Real.exp 1)):=by
        gcongr
        exact Nat.floor_le hY0.le
      _=Y*(A' * (Real.log P)^(Real.exp 1)) *
          (1/(xaD Y:ℝ)^(1/Real.log P)):=by ring
      _≤ Y*(A' * (Real.log P)^(Real.exp 1)) *
          Real.exp (-(Real.log Y/(8*Real.log P))):=
        mul_le_mul_of_nonneg_left (xkC hY0 hL hLP) (by positivity)
      _ = _:=by ring
  have hfactor:(Real.log Y/2)^(-D)=(2:ℝ)^D*(Real.log Y)^(-D):=by
    rw [Real.div_rpow hLY.le (by norm_num:(0:ℝ)≤2),Real.rpow_neg (by norm_num:(0:ℝ)≤2),div_inv_eq_mul]
    ring
  have hlogpow:(Real.log P)^(Real.exp 1)≤(Real.log P)^(Real.exp 1+1):=
    Real.rpow_le_rpow_of_exponent_le hlogP (by linarith)
  have hK1:C*A*(2:ℝ)^D≤ K:=by dsimp [K]; linarith
  have hK2:A' ≤ K:=by
    dsimp [K]
    have hpos:0≤ C*A*(2:ℝ)^D:=by positivity
    linarith
  calc
    _≤ C*Y*(Real.log Y/2)^(-D)*(A*(Real.log P)^(Real.exp 1)) +
        Y*A' * (Real.log P)^(Real.exp 1)*Real.exp (-(Real.log Y/(8*Real.log P))):=
      hmain.trans (add_le_add (mul_le_mul_of_nonneg_left habs (by positivity)) htail)
    _=Y*(C*A*(2:ℝ)^D)*(Real.log Y)^(-D)*(Real.log P)^(Real.exp 1) +
        Y*A' * (Real.log P)^(Real.exp 1)*Real.exp (-(Real.log Y/(8*Real.log P))):=by
      rw [hfactor]
      ring
    _≤ Y*K*(Real.log Y)^(-D)*(Real.log P)^(Real.exp 1+1) +
        Y*K*(Real.log P)^(Real.exp 1)*Real.exp (-(Real.log Y/(8*Real.log P))):=by
      apply add_le_add
      · exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hK1 hY0.le) (by positivity)) hlogpow (by positivity) (by positivity)
      · gcongr
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
theorem xff : ∀ᶠ B:ℕ in atTop,
    ∀ L:ℝ,(B:ℝ)^(89/100:ℝ)≤ L →
      (B:ℝ)^(100:ℝ)≤(L/2)^(200:ℝ):=by
  have hlarge : ∀ᶠ B:ℕ in atTop,(2:ℝ)≤(B:ℝ)^(39/100:ℝ):=
    ((tendsto_rpow_atTop (by norm_num:(0:ℝ) < 39/100)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  filter_upwards [hlarge,eventually_gt_atTop 0] with B hlargeB hB
  intro L hL
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hpow:(B:ℝ)^(1/2:ℝ)≤ L/2:=by
    have heq:(B:ℝ)^(89/100:ℝ) =
        (B:ℝ)^(1/2:ℝ)*(B:ℝ)^(39/100:ℝ):=by
      rw [← Real.rpow_add hB0]
      norm_num
    rw [heq] at hL
    nlinarith [Real.rpow_pos_of_pos hB0 (1/2:ℝ)]
  calc
    _=((B:ℝ)^(1/2:ℝ))^(200:ℝ):=by
      rw [← Real.rpow_mul hB0.le]
      norm_num
    _ ≤ _:=Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hpow (by norm_num)
theorem xio
    (hSW:PI.xaA)
    (hM:PI.xac) {z D:ℝ}
    (hz:z=1/4 ∨ z=1/2) (hD:0≤ D) :
    ∃ K:ℝ,0≤ K ∧ ∀ᶠ B:ℕ in atTop,∀ Y:ℝ,
      (B:ℝ)^(89/100:ℝ)≤ Real.log Y → 9≤ Y →
      ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ) →
      ∀ χ:DirichletCharacter ℂ q,χ ≠ 1 →
      ‖xcu χ (Nat.primesLE (xab B)) z Y‖ ≤
        K*Y*(B:ℝ)^(-D):=by
  let E:ℝ:=2*(D+1)
  have hE:0≤ E:=by dsimp [E]; linarith
  obtain ⟨K,hK,hbound⟩:=xkc hSW hM hz hE
  refine ⟨K,hK,?_⟩
  have hgap:D+(89/100:ℝ)*((2 - E) - 2 - (0:ℕ)) < 0:=by
    dsimp [E]
    norm_num
    linarith
  have hlim:=(xek hgap).comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ B:ℕ in atTop,
      (B:ℝ)^D*xbk (2 - E) 0 B≤1:=
    hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1))
  have hlarge : ∀ᶠ B:ℕ in atTop,(16:ℝ)≤(B:ℝ)^(89/100:ℝ):=
    ((tendsto_rpow_atTop (by norm_num:(0:ℝ) < 89/100)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 16)
  have hP : ∀ᶠ B:ℕ in atTop,2≤ xab B:=
    xbz.eventually (eventually_ge_atTop 2)
  have hlog : ∀ᶠ B:ℕ in atTop,1≤ Real.log (xab B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xbz)).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hsmall,hlarge,hP,hlog,xff,
    eventually_gt_atTop 1] with B hs hl hp hlogP hmod hB
  intro Y hY hY9 q _ hq χ hχ
  have hB0:(0:ℝ) < B:=by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have henv:xbk (2 - E) 0 B≤(B:ℝ)^(-D):=by
    rw [Real.rpow_neg hB0.le,← one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hB0 D)).mpr (by simpa [mul_comm] using hs)
  have hpoint:(Real.log Y)^(-E) *
      (Real.log (xab B))^(Real.exp 1+1) +
      (Real.log (xab B))^(Real.exp 1) *
        Real.exp (-(Real.log Y/(8*Real.log (xab B)))) ≤
      xbk (2 - E) 0 B:=by
    have h:=xeo (H:=0) (z:=2 - E) hB
      (by dsimp [E]; linarith) hY
    simp only [Nat.cast_zero,sub_zero,Nat.reduceAdd,Nat.cast_one,add_zero] at h
    rw [show 2 - E - 2 = -E by ring] at h
    exact h
  calc
    _≤ Y*K*((Real.log Y)^(-E) *
        (Real.log (xab B))^(Real.exp 1+1) +
        (Real.log (xab B))^(Real.exp 1) *
          Real.exp (-(Real.log Y/(8*Real.log (xab B))))):=
      hbound (xab B) Y hp hlogP hY9 (hl.trans hY) q
        (hq.trans (hmod (Real.log Y) hY)) χ hχ
    _≤ Y*K*xbk (2 - E) 0 B:=
      mul_le_mul_of_nonneg_left hpoint (by positivity)
    _≤ Y*K*(B:ℝ)^(-D):=mul_le_mul_of_nonneg_left henv (by positivity)
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def progressionSum {q:ℕ} (S:Finset ℕ) (w:ℕ → ℝ)
    (r:ZMod q):ℝ:=∑ n ∈ S,if (n:ZMod q)=r then w n else 0
open Classical in
theorem xjD {q:ℕ} [NeZero q]
    (S:Finset ℕ) (w:ℕ → ℝ) (r:(ZMod q)ˣ) :
    (q.totient:ℂ)*(progressionSum S w (r:ZMod q):ℂ) =
      ∑ χ:DirichletCharacter ℂ q,χ (r⁻¹:(ZMod q)ˣ) *
        ∑ n ∈ S,(w n:ℂ)*χ (n:ZMod q):=by
  rw [progressionSum,Complex.ofReal_sum,mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  calc
    _=(w n:ℂ)*(if (r:ZMod q)=(n:ZMod q) then (q.totient:ℂ) else 0):=by
      split_ifs <;> simp_all
      ring
    _=(w n:ℂ) * ∑ χ:DirichletCharacter ℂ q,
        χ (r⁻¹:(ZMod q)ˣ)*χ (n:ZMod q):=by
      rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ r.isUnit,ZMod.inv_coe_unit]
    _ = _:=by rw [mul_sum]; apply sum_congr rfl; intro χ _; ring
open Classical in
theorem xjE {q:ℕ} [NeZero q]
    (S:Finset ℕ) (w:ℕ → ℝ) (r:(ZMod q)ˣ) {E:ℝ} (hE:0≤ E)
    (hunit : ∀ n ∈ S,w n ≠ 0 → IsUnit (n:ZMod q))
    (hbound : ∀ χ:DirichletCharacter ℂ q,χ ≠ 1 →
      ‖∑ n ∈ S,(w n:ℂ)*χ (n:ZMod q)‖ ≤ E) :
    |progressionSum S w (r:ZMod q) - (∑ n ∈ S,w n)/(q.totient:ℝ)| ≤ E:=by
  have hφ:(0:ℝ) < q.totient:=by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q))
  have hprincipal:(∑ n ∈ S,(w n:ℂ)*(1:DirichletCharacter ℂ q) (n:ZMod q)) =
      (∑ n ∈ S,w n:ℝ):=by
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro n hn
    by_cases hw:w n=0
    · simp [hw]
    · rw [MulChar.one_apply (hunit n hn hw),mul_one]
  have hid:(q.totient:ℂ) *
      ((progressionSum S w (r:ZMod q):ℂ) - (∑ n ∈ S,w n:ℝ)/(q.totient:ℂ)) =
      ∑ χ ∈ (univ:Finset (DirichletCharacter ℂ q)).erase 1,
        χ (r⁻¹:(ZMod q)ˣ) * ∑ n ∈ S,(w n:ℂ)*χ (n:ZMod q):=by
    have hφ0:(q.totient:ℂ) ≠ 0:=by exact_mod_cast hφ.ne'
    rw [mul_sub,mul_div_cancel₀ _ hφ0,xjD]
    rw [← sum_erase_add _ _ (mem_univ (1:DirichletCharacter ℂ q)),hprincipal,
      MulChar.one_apply_coe,one_mul,add_sub_cancel_right]
  have hsum : ‖∑ χ ∈ (univ:Finset (DirichletCharacter ℂ q)).erase 1,
      χ (r⁻¹:(ZMod q)ˣ) * ∑ n ∈ S,(w n:ℂ)*χ (n:ZMod q)‖ ≤
      (q.totient:ℝ)*E:=by
    calc
      _ ≤ ∑ χ ∈ (univ:Finset (DirichletCharacter ℂ q)).erase 1,
          ‖χ (r⁻¹:(ZMod q)ˣ) * ∑ n ∈ S,(w n:ℂ)*χ (n:ZMod q)‖:=norm_sum_le _ _
      _ ≤ ∑ _χ ∈ (univ:Finset (DirichletCharacter ℂ q)).erase 1,E:=by
        apply sum_le_sum
        intro χ hχ
        rw [norm_mul,χ.unit_norm_eq_one,one_mul]
        exact hbound χ (ne_of_mem_erase hχ)
      _ ≤ ∑ _χ:DirichletCharacter ℂ q,E:=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => hE)
      _ = _:=by
        simp only [sum_const,card_univ,nsmul_eq_mul]
        rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  rw [← hid,norm_mul,Complex.norm_natCast] at hsum
  have heq : ‖(progressionSum S w (r:ZMod q):ℂ) - (∑ n ∈ S,w n:ℝ)/(q.totient:ℂ)‖ =
      |progressionSum S w (r:ZMod q) - (∑ n ∈ S,w n)/(q.totient:ℝ)|:=by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_div,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
  rw [heq] at hsum
  exact (mul_le_mul_iff_right₀ hφ).mp hsum
theorem xem {P q n:ℕ} (hq:q ≠ 0) (hqP:q≤ P)
    (z:ℝ) (hn:xam (Nat.primesLE P) z n ≠ 0):n.Coprime q:=by
  have hn0:n ≠ 0:=by intro h; subst n; simp at hn
  have hd:Disjoint n.primeFactors (Nat.primesLE P):=by
    by_contra h
    simp [xam,h] at hn
  by_contra h
  obtain ⟨p,hp,hpn,hpq⟩:=Nat.Prime.not_coprime_iff_dvd.mp h
  exact disjoint_left.mp hd (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn0⟩)
    (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hpq).trans hqP,hp⟩)
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
noncomputable def xch {q:ℕ} (r:ZMod q)
    (E:Finset ℕ) (z Y:ℝ):ℝ:=
  progressionSum (Ioc 0 ⌊Y⌋₊) (xam E z) r
theorem xfg {B q:ℕ} (hB:1≤ B)
    (hq:(q:ℝ)≤(B:ℝ)^(100:ℝ)):q≤ xab B:=by
  have hB1:(1:ℝ)≤ B:=by exact_mod_cast hB
  have hcut:(xab B:ℝ)=(B:ℝ)^(1000:ℝ):=by
    norm_num [xab]
  have hle:=hq.trans (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num:(100:ℝ)≤1000))
  rw [← hcut] at hle
  exact_mod_cast hle
theorem xks
    (hSW:PI.xaA)
    (hM:PI.xac) {z D:ℝ}
    (hz:z=1/4 ∨ z=1/2) (hD:0≤ D) :
    ∃ K:ℝ,0≤ K ∧ ∀ᶠ B:ℕ in atTop,∀ Y:ℝ,
      (B:ℝ)^(89/100:ℝ)≤ Real.log Y → 9≤ Y →
      ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ) →
      ∀ r:(ZMod q)ˣ,
      |xch (r:ZMod q) (Nat.primesLE (xab B)) z Y -
        xaz (Nat.primesLE (xab B)) z Y/q.totient| ≤
        K*Y*(B:ℝ)^(-D):=by
  obtain ⟨K,hK,hbound⟩:=xio hSW hM hz hD
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 1] with B hboundB hB
  intro Y hY hY9 q _ hq r
  have hqP:=xfg hB hq
  exact xjE (Ioc 0 ⌊Y⌋₊)
    (xam (Nat.primesLE (xab B)) z) r (by positivity)
    (fun n _ hn => (ZMod.isUnit_iff_coprime n q).mpr
      (xem (NeZero.ne q) hqP z hn))
    (fun χ hχ => hboundB Y hY hY9 q hq χ hχ)
theorem xkt
    (hSD:PI.xar)
    (hSW:PI.xaA)
    (hM:PI.xac) {z D:ℝ}
    (hz:z=1/4 ∨ z=1/2) (hD:0≤ D) :
    ∃ c:ℕ → ℝ,c 0=xao z ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K:ℝ,0≤ K ∧ ∀ᶠ B:ℕ in atTop,∀ Y:ℝ,
        (B:ℝ)^(89/100:ℝ)≤ Real.log Y → 9≤ Y →
        ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ) →
        ∀ r:(ZMod q)ˣ,
        |xch (r:ZMod q) (Nat.primesLE (xab B)) z Y -
          (Y * ∑ ν ∈ range (H+1),
            xay c (Nat.primesLE (xab B)) z ν *
              (Real.log Y)^(z - 1 - ν))/q.totient| ≤
          K*Y*(B:ℝ)^(-D):=by
  obtain ⟨c,hc0,hcpos,H,K,hK,hbound⟩:=xdV hSD hM hz D
  obtain ⟨K',hK',hres⟩:=xks hSW hM hz hD
  refine ⟨c,hc0,hcpos,H,K+K',add_nonneg hK hK',?_⟩
  filter_upwards [hbound,hres] with B hboundB hresB
  intro Y hY hY9 q _ hq r
  have hφ:(1:ℝ)≤ q.totient:=by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q))
  have hφ0:(0:ℝ) < q.totient:=by linarith
  have hu:=hboundB Y hY hY9
  have hr:=hresB Y hY hY9 q hq r
  let T:=Y * ∑ ν ∈ range (H+1),
    xay c (Nat.primesLE (xab B)) z ν*(Real.log Y)^(z - 1 - ν)
  have hdiv : |xaz (Nat.primesLE (xab B)) z Y/q.totient -
      T/q.totient| ≤ K*Y*(B:ℝ)^(-D):=by
    rw [← sub_div,abs_div,abs_of_pos hφ0]
    exact (div_le_self (abs_nonneg _) hφ).trans hu
  calc
    _ ≤ |xch (r:ZMod q) (Nat.primesLE (xab B)) z Y -
        xaz (Nat.primesLE (xab B)) z Y/q.totient| +
        |xaz (Nat.primesLE (xab B)) z Y/q.totient -
          T/q.totient|:=abs_sub_le _ _ _
    _≤ K' * Y*(B:ℝ)^(-D)+K*Y*(B:ℝ)^(-D):=add_le_add hr hdiv
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xap (B:ℕ):ℝ:=
  Real.log (xab B)*xaj B^(1/2:ℝ)
noncomputable def xag (B n:ℕ):ℝ:=
  xap B*xam (Nat.primesLE (xab B)) (1/2) n
noncomputable def xcL (c:ℕ → ℝ) (H B:ℕ) (Y:ℝ):ℝ:=
  xap B*(Y * ∑ j ∈ range (H+1),
    xay c (Nat.primesLE (xab B)) (1/2) j *
      (Real.log Y)^((1/2:ℝ) - 1 - j))
noncomputable def xaf (c:ℕ → ℝ) (H B:ℕ) (s:ℝ):ℝ:=
  xap B*xbE c (Nat.primesLE (xab B)) (1/2) H (B*s)
theorem xbP (B:ℕ):0≤ xap B:=by
  unfold xap
  exact mul_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg
    (div_nonneg (Nat.cast_nonneg B) (mul_nonneg (by norm_num) (Real.log_natCast_nonneg B))) _)
theorem xca (B n:ℕ):0≤ xag B n:=by
  have hs:=xbP B
  unfold xag xam xat
  simp only [ArithmeticFunction.coe_mk]
  split_ifs <;> positivity
theorem xgi : ∀ᶠ B:ℕ in atTop,xap B≤ B:=by
  filter_upwards [xdt.eventually_ge_atTop 1,eventually_gt_atTop 1] with B hR hB
  have hp:xaj B^(1/2:ℝ)≤ xaj B:=by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hR (by norm_num:(1/2:ℝ)≤1))
  calc
    xap B≤ Real.log (xab B)*xaj B:=
      mul_le_mul_of_nonneg_left hp (Real.log_natCast_nonneg _)
    _=B:=by rw [mul_comm,xbW hB]
open Classical in
theorem xgf {q:ℕ} (r:ZMod q) (B:ℕ) (Y:ℝ) :
    progressionSum (Ioc 0 ⌊Y⌋₊) (xag B) r =
      xap B*xch r (Nat.primesLE (xab B)) (1/2) Y:=by
  unfold xch progressionSum xag
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  split_ifs <;> ring
theorem xhD (c:ℕ → ℝ) (H B:ℕ) {Y:ℝ}
    (hB:0 < B) (hY:1 < Y) :
    HasDerivAt (xcL c H B) (xaf c H B (Real.log Y/B)) Y:=by
  have h:=(xhE c (Nat.primesLE (xab B)) (1/2) H hY).const_mul
    (xap B)
  have hB0:(B:ℝ) ≠ 0:=by exact_mod_cast (Nat.ne_of_gt hB)
  change HasDerivAt (fun y => xap B*(y * ∑ j ∈ range (H+1),
    xay c (Nat.primesLE (xab B)) (1/2) j *
      (Real.log y)^((1/2:ℝ) - 1 - j))) _ Y
  simpa only [xaf,mul_div_cancel₀ _ hB0] using h
open Classical in
theorem xgg
    (hSD:PI.xar)
    (hSW:PI.xaA)
    (hM:PI.xac)
    {D:ℝ} (hD:0≤ D) :
    ∃ c:ℕ → ℝ,c 0=xao (1/2) ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K:ℝ,0≤ K ∧ ∀ᶠ B:ℕ in atTop,∀ Y:ℝ,
        (B:ℝ)^(89/100:ℝ)≤ Real.log Y → 9≤ Y →
        ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ) → ∀ r:(ZMod q)ˣ,
        |progressionSum (Ioc 0 ⌊Y⌋₊) (xag B) (r:ZMod q) -
          xcL c H B Y/q.totient| ≤ K*Y*(B:ℝ)^(-D):=by
  obtain ⟨c,hc,hcpos,H,K,hK,hbound⟩:=xkt hSD hSW hM
    (Or.inr rfl:(1/2:ℝ)=1/4 ∨ (1/2:ℝ)=1/2) (by linarith:0≤ D+1)
  refine ⟨c,hc,hcpos,H,K,hK,?_⟩
  filter_upwards [hbound,xgi,eventually_gt_atTop 0] with B hboundB hscale hB
  intro Y hY hY9 q _ hq r
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hh:=hboundB Y hY hY9 q hq r
  rw [xgf]
  change |xap B*_ - xap B*_/_| ≤ _
  rw [mul_div_assoc,← mul_sub,abs_mul,abs_of_nonneg (xbP B)]
  calc
    _≤ xap B*(K*Y*(B:ℝ)^(-(D+1))):=
      mul_le_mul_of_nonneg_left hh (xbP B)
    _≤(B:ℝ)*(K*Y*(B:ℝ)^(-(D+1))):=
      mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = _:=by
      have he:(B:ℝ)*(B:ℝ)^(-(D+1))=(B:ℝ)^(-D):=by
        calc
          _=(B:ℝ)^(1 + -(D+1)):=by rw [Real.rpow_add hB0,Real.rpow_one]
          _ = _:=by congr 1; ring
      calc
        _=K*Y*((B:ℝ)*(B:ℝ)^(-(D+1))):=by ring
        _ = _:=by rw [he]
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology BigOperators
private def xjZ (q:ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun i:=(i.val:ZMod q)
  invFun a:=⟨a.val,ZMod.val_lt a⟩
  left_inv i:=by ext; exact ZMod.val_natCast_of_lt i.isLt
  right_inv a:=ZMod.natCast_zmod_val a
theorem xcY {q:ℕ} [NeZero q] (f:ZMod q → ℂ) :
    (∑ a:ZMod q,f a) = ∑ n ∈ Finset.range q,f (n:ZMod q):=by
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  exact Fintype.sum_equiv (xjZ q) _ _ (fun _ => rfl)
theorem xiE {q:ℕ} (f:ZMod q → ℂ) (k r:ℕ) :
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
theorem xcS {q:ℕ} (f:ZMod q → ℂ) (N:ℕ) :
    (∑ n ∈ Finset.range N,f (n:ZMod q)) =
      (N/q:ℕ)*(∑ n ∈ Finset.range q,f (n:ZMod q)) +
        ∑ n ∈ Finset.range (N % q),f (n:ZMod q):=by
  have hsplit:N/q*q+N % q=N:=by
    simpa only [Nat.mul_comm] using Nat.div_add_mod N q
  simpa only [hsplit] using xiE f (N/q) (N % q)
end JD
end OAI

namespace OAI
namespace JD
open Finset
private theorem xjT {q:ℕ} (f:ZMod q → ℝ) (N:ℕ) :
    (∑ n ∈ range N,f n) =
      (N/q:ℕ)*(∑ n ∈ range q,f n) + ∑ n ∈ range (N % q),f n:=by
  have h:=xcS (fun a => (f a:ℂ)) N
  exact_mod_cast h
theorem xdW {q:ℕ} (hq:0 < q)
    (f:ZMod q → ℝ) (hf : ∀ a,0≤ f a) (N:ℕ) :
    |(∑ n ∈ range N,f n) - (N:ℝ)/q * ∑ n ∈ range q,f n| ≤
      ∑ n ∈ range q,f n:=by
  have hqR:(0:ℝ) < q:=by exact_mod_cast hq
  have hr:N % q < q:=Nat.mod_lt N hq
  have hrR:((N % q:ℕ):ℝ)≤ q:=by exact_mod_cast hr.le
  have hfull:0 ≤ ∑ n ∈ range q,f n:=sum_nonneg (fun n _ => hf n)
  have hpart:0 ≤ ∑ n ∈ range (N % q),f n:=sum_nonneg (fun n _ => hf n)
  have hle:(∑ n ∈ range (N % q),f n) ≤ ∑ n ∈ range q,f n:=
    sum_le_sum_of_subset_of_nonneg (range_mono hr.le) (fun n _ _ => hf n)
  have hcoef:0≤((N % q:ℕ):ℝ)/q:=by positivity
  have hcoef1:((N % q:ℕ):ℝ)/q≤1:=(div_le_one hqR).mpr hrR
  have hdecomp:(N:ℝ)=(N/q:ℕ)*(q:ℝ)+(N % q:ℕ):=by
    exact_mod_cast (by simpa only [Nat.mul_comm] using (Nat.div_add_mod N q).symm:N=N/q*q+N % q)
  rw [xjT]
  have hid:(N/q:ℕ)*(∑ n ∈ range q,f n) + ∑ n ∈ range (N % q),f n -
      (N:ℝ)/q * ∑ n ∈ range q,f n =
      (∑ n ∈ range (N % q),f n) -
        ((N % q:ℕ):ℝ)/q * ∑ n ∈ range q,f n:=by
    rw [hdecomp]
    field_simp
    ring
  rw [hid,abs_le]
  constructor <;> nlinarith
theorem xiv {q:ℕ} (hq:0 < q)
    (f:ZMod q → ℝ) (hf : ∀ a,0≤ f a) {a b:ℕ} (hab:a≤ b) :
    |(∑ n ∈ Ico a b,f n) - ((b:ℝ) - a)/q * ∑ n ∈ range q,f n| ≤
      2 * ∑ n ∈ range q,f n:=by
  have ha:=xdW hq f hf a
  have hb:=xdW hq f hf b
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
theorem xgN {ι:Type*} [Fintype ι] [DecidableEq ι]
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
    have h:=xcY (fun a:ZMod (∏ i,m i) =>
      ((∏ i,f i (e a i):ℝ):ℂ))
    have heval (n:ℕ):e (n:ZMod (∏ i,m i))=(n : ∀ i,ZMod (m i)):=
      map_natCast e n
    simp only [heval,Pi.natCast_apply] at h
    exact_mod_cast h
  exact hperiod.symm.trans hsum
theorem xgP {ι:Type*} [Fintype ι] [DecidableEq ι]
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
  rw [xgN m hm hcop (fun i a => if a ∈ A i then (1:ℝ) else 0)]
  apply prod_congr rfl
  intro i _
  let:NeZero (m i):=⟨(hm i).ne'⟩
  simp
theorem xgO {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι → ℕ) (hm : ∀ i,0 < m i)
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (A : ∀ i,Finset (ZMod (m i))) {a b:ℕ} (hab:a≤ b) :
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
    exact xgP m hm hcop A
  have h:=xiv hM F
    (fun n => by dsimp [F]; split_ifs <;> norm_num) hab
  rw [hmass] at h
  simp_rw [hF] at h
  convert! h using 1
  congr 2
  rw [prod_div_distrib,Nat.cast_prod]
  ring
theorem xjz (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (A : ∀ p:ℕ,Finset (ZMod p)) {a b:ℕ} (hab:a≤ b) :
    |(∑ n ∈ Ico a b,if ∀ p ∈ P,(n:ZMod p) ∈ A p then (1:ℝ) else 0) -
      ((b:ℝ) - a) * ∏ p ∈ P,((A p).card:ℝ)/p| ≤
        2 * ∏ p ∈ P,((A p).card:ℝ):=by
  have hcop:Pairwise (fun p q:P => (p:ℕ).Coprime (q:ℕ)):=by
    intro p q hpq
    exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  have h:=xgO (fun p:P => (p:ℕ))
    (fun p => (hP p p.property).pos) hcop (fun p => A p) hab
  simpa only [P.prod_coe_sort (fun p:ℕ => ((A p).card:ℝ)/p),
    P.prod_coe_sort (fun p:ℕ => ((A p).card:ℝ)),Subtype.forall] using h
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xaH {ι:Type*} [DecidableEq ι]
    (S E:Finset ι):ℝ:=if Disjoint S E then 1 else 0
private theorem xfj {ι:Type*} [DecidableEq ι]
    (S E:Finset ι):xaH S E = ∏ i ∈ S,if i ∈ E then (0:ℝ) else 1:=by
  classical
  by_cases h:Disjoint S E
  · rw [xaH,if_pos h]
    symm
    apply prod_eq_one
    intro i hi
    have hn:i ∉ E:=fun he => Finset.disjoint_left.mp h hi he
    simp [hn]
  · rw [xaH,if_neg h]
    symm
    obtain ⟨i,hi,he⟩:=Finset.not_disjoint_iff.mp h
    exact prod_eq_zero hi (by simp [he])
theorem xfk {ι:Type*} [DecidableEq ι]
    (P E:Finset ι) (hE:E ⊆ P) (θ:ι → ℝ) :
    (∑ S ∈ P.powerset,xak P (fun i => 1 - θ i) S*xaH S E) =
      ∏ i ∈ E,θ i:=by
  simp_rw [xfj]
  rw [xcH]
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
theorem xjI {ι X:Type*} [DecidableEq ι] [Fintype X]
    (P:Finset ι) (E:X → Finset ι) (hE : ∀ x,E x ⊆ P)
    (w:X → ℝ) (θ:ι → ℝ) :
    (∑ S ∈ P.powerset,xak P (fun i => 1 - θ i) S *
      ∑ x,w x*xaH S (E x)) = ∑ x,w x * ∏ i ∈ E x,θ i:=by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  calc
    (∑ S ∈ P.powerset,xak P (fun i => 1 - θ i) S *
        (w x*xaH S (E x))) =
      w x * ∑ S ∈ P.powerset,xak P (fun i => 1 - θ i) S *
        xaH S (E x):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro S _
      ring
    _ = _:=by rw [xfk P (E x) (hE x)]
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xcx {X:Type*} [Fintype X]
    (E:X → Finset ℕ) (w:X → ℝ) (D:Finset ℕ):ℝ:=
  ∑ x,if D ⊆ E x then w x else 0
noncomputable def xaZ {X:Type*} [Fintype X]
    (E:X → Finset ℕ) (w:X → ℝ) (M:ℝ) (g:ℕ → ℝ)
    (D:Finset ℕ):ℝ:=xcx E w D - M * ∏ p ∈ D,g p
def xbg (P:Finset ℕ) (g:ℕ → ℝ) (κ A z:ℝ):Prop:=
  ∀ y v:ℝ,2≤ y → y≤ v → v≤ z →
    (∏ p ∈ P.filter (fun p:ℕ => y≤(p:ℝ) ∧ (p:ℝ)≤ v),(1 - g p)⁻¹) ≤
      (Real.log v/Real.log y)^κ*Real.exp (A/Real.log y)
namespace PI
def xbU:Prop:=
  ∀ κ A:ℝ,0 < κ → 0≤ A → ∃ C:ℝ,0 < C ∧
    ∀ (X:Type) [Fintype X] (P:Finset ℕ) (E:X → Finset ℕ)
      (w:X → ℝ) (M z:ℝ) (g:ℕ → ℝ),
      2≤ z → 0≤ M → (∀ x,0≤ w x) →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ)≤ z) →
      (∀ p ∈ P,0≤ g p ∧ g p < 1) →
      xbg P g κ A z →
      (∑ x,w x*xaH P (E x)) ≤
        C*M*(∏ p ∈ P,(1 - g p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤ z),
            |xaZ E w M g D|
end PI
theorem xbg.subset {P S:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hd:xbg P g κ A z) (hS:S ⊆ P)
    (hg : ∀ p ∈ P,0≤ g p ∧ g p < 1) :
    xbg S g κ A z:=by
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
theorem xfW
    (hM:PI.xac) :
    ∃ K:ℝ,0≤ K ∧ ∀ (P:Finset ℕ) (y v:ℝ),
      (∀ p ∈ P,p.Prime) → 2≤ y → y≤ v →
      (∑ p ∈ P.filter (fun p:ℕ => y≤(p:ℝ) ∧ (p:ℝ)≤ v),
        1/(p:ℝ))≤ Real.log (Real.log v/Real.log y)+K/Real.log y:=by
  obtain ⟨C,hC,hbound⟩:=xcU hM
  refine ⟨2*C+1,by positivity,?_⟩
  intro P y v hP hy hyv
  have hy0:0≤ y:=by linarith
  have hly:0 < Real.log y:=Real.log_pos (by linarith)
  have hlv:0 < Real.log v:=Real.log_pos (by linarith)
  have hlogle:Real.log y≤ Real.log v:=Real.log_le_log (by linarith) hyv
  have hnle:(⌊y⌋₊ : ℝ)≤ y:=Nat.floor_le hy0
  have hln:Real.log y≤(⌊y⌋₊ : ℝ):=by
    linarith [Real.log_le_sub_one_of_pos (show 0 < y by linarith),Nat.lt_floor_add_one y]
  have hnpos:(0:ℝ) < ⌊y⌋₊:=hly.trans_le hln
  have hnot : ⌊y⌋₊ ∉ xal v y:=by
    intro hn
    exact (not_lt_of_ge hnle) (mem_filter.mp hn).2
  have hsub:P.filter (fun p:ℕ => y≤(p:ℝ) ∧ (p:ℝ)≤ v) ⊆
      insert ⌊y⌋₊ (xal v y):=by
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
    _ ≤ ∑ p ∈ insert ⌊y⌋₊ (xal v y),1/(p:ℝ):=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _=1/(⌊y⌋₊ : ℝ) + ∑ p ∈ xal v y,1/(p:ℝ):=sum_insert hnot
    _≤1/Real.log y +
        ((Real.log (Real.log v) - Real.log (Real.log y)) +
          (C/Real.log v+C/Real.log y)):=by
      apply add_le_add
      · exact one_div_le_one_div_of_le hly hln
      · linarith [(abs_le.mp (hbound y v hy hyv)).2]
    _≤ Real.log (Real.log v/Real.log y)+(2*C+1)/Real.log y:=by
      rw [Real.log_div hlv.ne' hly.ne']
      have hd:=div_le_div_of_nonneg_left hC hly hlogle
      simp only [add_div,mul_div_assoc]
      linarith
theorem xlc
    (hM:PI.xac) {k:ℝ} (hk:0 < k) :
    ∃ A:ℝ,0≤ A ∧ ∀ (P:Finset ℕ) (g:ℕ → ℝ) (z:ℝ),
      (∀ p ∈ P,p.Prime) →
      (∀ p ∈ P,0≤ g p ∧ g p≤1/2 ∧ g p≤ k/(p:ℝ)) →
      xbg P g (2*k) A z:=by
  obtain ⟨K,hK,hbound⟩:=xfW hM
  refine ⟨2*k*K,by positivity,?_⟩
  intro P g z hP hg y v hy hyv _
  let S:=P.filter (fun p:ℕ => y≤(p:ℝ) ∧ (p:ℝ)≤ v)
  have hsub:S ⊆ P:=filter_subset _ _
  have hsum:(∑ p ∈ S,g p)≤ k * ∑ p ∈ S,1/(p:ℝ):=by
    rw [mul_sum]
    exact sum_le_sum (fun p hp => by simpa only [mul_one_div] using (hg p (hsub hp)).2.2)
  calc
    _≤ Real.exp (2 * ∑ p ∈ S,g p):=
      xcq S g (fun p hp => ⟨(hg p (hsub hp)).1,(hg p (hsub hp)).2.1⟩)
    _≤ Real.exp (2*k *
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
theorem xhv (hFord:PI.xbU)
    {κ A:ℝ} (hκ:0 < κ) (hA:0≤ A) :
    ∃ C:ℝ,0 < C ∧ ∀ (X:Type) [Fintype X]
      (P:Finset ℕ) (E:X → Finset ℕ) (w:X → ℝ) (M z:ℝ)
      (g θ:ℕ → ℝ),2≤ z → 0≤ M → (∀ x,0≤ w x) →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ)≤ z) → (∀ x,E x ⊆ P) →
      (∀ p ∈ P,0≤ g p ∧ g p < 1) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p≤1) → xbg P g κ A z →
      (∑ x,w x * ∏ p ∈ E x,θ p) ≤
        C*M*(∏ p ∈ P,(1 - g p+g p*θ p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤ z),
            |xaZ E w M g D|:=by
  classical
  obtain ⟨C,hC,hbound⟩:=hFord κ A hκ hA
  refine ⟨C,hC,?_⟩
  intro X _ P E w M z g θ hz hM hw hP hE hg hθ hd
  let R:=∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤ z),
    |xaZ E w M g D|
  have hq : ∀ p ∈ P,0≤1 - θ p ∧ 1 - θ p≤1:=by
    intro p hp
    constructor <;> linarith [(hθ p hp).1,(hθ p hp).2]
  have hupper (S:Finset ℕ) (hS:S ⊆ P) :
      (∑ x,w x*xaH S (E x)) ≤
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
    _ = ∑ S ∈ P.powerset,xak P (fun p => 1 - θ p) S *
        ∑ x,w x*xaH S (E x):=
      (xjI P E hE w θ).symm
    _ ≤ ∑ S ∈ P.powerset,xak P (fun p => 1 - θ p) S *
        (C*M*(∏ p ∈ S,(1 - g p))+R):=by
      apply sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_left (hupper S (mem_powerset.mp hS))
        (xck (mem_powerset.mp hS) hq)
    _=C*M*(∑ S ∈ P.powerset,
          xak P (fun p => 1 - θ p) S * ∏ p ∈ S,(1 - g p)) +
        R*(∑ S ∈ P.powerset,xak P (fun p => 1 - θ p) S):=by
      simp_rw [mul_add,sum_add_distrib,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro S _ <;> ring
    _=C*M*(∏ p ∈ P,(1 - g p+g p*θ p))+R:=by
      rw [xcH,xdv,mul_one]
      congr 2
      apply prod_congr rfl
      intro p _
      ring
theorem xmS
    (hFord:PI.xbU)
    (hM:PI.xac)
    {k:ℝ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (X:Type) [Fintype X]
      (P:Finset ℕ) (E:X → Finset ℕ) (w:X → ℝ) (M z:ℝ)
      (g θ:ℕ → ℝ),2≤ z → 0≤ M → (∀ x,0≤ w x) →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ)≤ z) → (∀ x,E x ⊆ P) →
      (∀ p ∈ P,0≤ g p ∧ g p≤1/2 ∧ g p≤ k/(p:ℝ)) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p≤1) →
      (∑ x,w x * ∏ p ∈ E x,θ p) ≤
        C*M*(∏ p ∈ P,(1 - g p+g p*θ p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤ z),
            |xaZ E w M g D|:=by
  obtain ⟨A,hA,hdim⟩:=xlc hM hk
  obtain ⟨C,hC,hbound⟩:=xhv hFord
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
theorem xjm (D:Finset ℕ)
    (hD : ∀ p ∈ D,p.Prime) (k:ℕ) :
    k^D.card≤(∏ p ∈ D,p)^k:=by
  calc
    _ = ∏ _p ∈ D,k:=by simp
    _ ≤ ∏ p ∈ D,p^k:=Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
      k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (hD p hp).two_le k))
    _ = _:=prod_pow D k id
theorem xld (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (k N:ℕ) :
    (∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p)≤ N),k^D.card) ≤
      (N+1)*N^k:=by
  classical
  let S:=P.powerset.filter (fun D => (∏ p ∈ D,p)≤ N)
  have hinj:Set.InjOn (fun D:Finset ℕ => ∏ p ∈ D,p) (↑S:Set (Finset ℕ)):=by
    intro D hD E hE heq
    exact xcT hP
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
      exact xjm D
        (fun p hp => hP p (mem_powerset.mp (mem_filter.mp hD).1 hp)) k
    _ = ∑ d ∈ S.image (fun D => ∏ p ∈ D,p),d^k:=(sum_image (f:=fun d:ℕ => d^k) hinj).symm
    _ ≤ ∑ d ∈ range (N+1),d^k:=sum_le_sum_of_subset hsub
    _ ≤ ∑ _d ∈ range (N+1),N^k:=by
      apply sum_le_sum
      intro d hd
      exact Nat.pow_le_pow_left (Nat.le_of_lt_succ (mem_range.mp hd)) k
    _ = _:=by simp
theorem xle (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (r:ℕ → ℕ) (k N:ℕ) (hr : ∀ p ∈ P,r p≤ k) :
    (∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p)≤ N),∏ p ∈ D,r p) ≤
      (N+1)*N^k:=by
  apply le_trans _ (xld P hP k N)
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
theorem xkb (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (A : ∀ p:ℕ,Finset (ZMod p)) {a b:ℕ} (hab:a≤ b)
    {D:Finset ℕ} (hD:D ⊆ P) :
    |xaZ (fun n:Ico a b => rootEvents P A n) (fun _ => 1)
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
  have hid:xaZ (fun n:Ico a b => rootEvents P A n) (fun _ => 1)
      ((b:ℝ) - a) (fun p => ((A p).card:ℝ)/p) D =
      (∑ n ∈ Ico a b,if ∀ p ∈ D,(n:ZMod p) ∈ A p then (1:ℝ) else 0) -
        ((b:ℝ) - a) * ∏ p ∈ D,((A p).card:ℝ)/p:=by
    unfold xaZ xcx
    simp_rw [hcond]
    rw [(Ico a b).sum_coe_sort (fun n:ℕ =>
      if ∀ p ∈ D,(n:ZMod p) ∈ A p then (1:ℝ) else 0)]
  rw [hid]
  exact xjz D (fun p hp => hP p (hD hp)) A hab
theorem xmQ (hFord:PI.xbU)
    (hM:PI.xac) {k:ℝ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ) (A : ∀ p:ℕ,Finset (ZMod p))
      (θ:ℕ → ℝ) (a b:ℕ) (z:ℝ),a≤ b → 2≤ z →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ)≤ z ∧ 2*k≤ p) →
      (∀ p ∈ P,((A p).card:ℝ)≤ k) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p≤1) →
      (∑ n ∈ Ico a b,∏ p ∈ rootEvents P A n,θ p) ≤
        C*((b:ℝ) - a) *
          (∏ p ∈ P,(1 - ((A p).card:ℝ)/p+((A p).card:ℝ)/p*θ p)) +
        2 * ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤ z),
          ∏ p ∈ D,((A p).card:ℝ):=by
  classical
  obtain ⟨C,hC,hbound⟩:=xmS hFord hM hk
  refine ⟨C,hC,?_⟩
  intro P A θ a b z hab hz hP hA hθ
  let E:=fun n:Ico a b => rootEvents P A n
  let g:=fun p => ((A p).card:ℝ)/p
  have hg : ∀ p ∈ P,0≤ g p ∧ g p≤1/2 ∧ g p≤ k/(p:ℝ):=by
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
  exact xkb P (fun p hp => (hP p hp).1) A hab
    (mem_powerset.mp (mem_filter.mp hD).1)
theorem xmR
    (hFord:PI.xbU)
    (hM:PI.xac) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ) (A : ∀ p:ℕ,Finset (ZMod p))
      (θ:ℕ → ℝ) (a b Z:ℕ),a≤ b → 2≤ Z →
      (∀ p ∈ P,p.Prime ∧ p≤ Z ∧ 2*k≤ p) →
      (∀ p ∈ P,(A p).card≤ k) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p≤1) →
      (∑ n ∈ Ico a b,∏ p ∈ rootEvents P A n,θ p) ≤
        C*((b:ℝ) - a) *
          (∏ p ∈ P,(1 - ((A p).card:ℝ)/p+((A p).card:ℝ)/p*θ p)) +
        2*(Z+1:ℝ)*(Z:ℝ)^k:=by
  obtain ⟨C,hC,hbound⟩:=xmQ hFord hM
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
      P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤ Z):=by
    ext D
    simp only [mem_filter,Nat.cast_le]
  rw [heq]
  exact_mod_cast xle P (fun p hp => (hP p hp).1)
    (fun p => (A p).card) k Z hA
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xkZ (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
    (S.card:ℝ)*Real.log 2≤ Real.log (∏ p ∈ S,p:ℕ):=by
  rw [Nat.cast_prod,Real.log_prod (fun p hp => by exact_mod_cast (hS p hp).ne_zero)]
  calc
    _ = ∑ _p ∈ S,Real.log 2:=by simp
    _ ≤ _:=sum_le_sum (fun p hp => Real.log_le_log (by norm_num)
      (by exact_mod_cast (hS p hp).two_le))
theorem xhP {P z:ℝ} (hP:0 < P)
    (hz:0≤ z) (hz1:z≤1) (S:Finset ℕ)
    (hS : ∀ p ∈ S,p.Prime) (hcut : ∀ p ∈ S,P≤ p) :
    (∏ p ∈ S,(1 - z/(p:ℝ))⁻¹)≤ Real.exp (2*(S.card:ℝ)/P):=by
  have hx (p:ℕ) (hp:p ∈ S):0≤ z/(p:ℝ) ∧ z/(p:ℝ)≤1/2:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hS p hp).pos
    have hp2:(2:ℝ)≤ p:=by exact_mod_cast (hS p hp).two_le
    exact ⟨div_nonneg hz hp0.le,(div_le_iff₀ hp0).mpr (by linarith)⟩
  have hsum:(∑ p ∈ S,z/(p:ℝ))≤(S.card:ℝ)/P:=by
    calc
      _ ≤ ∑ _p ∈ S,1/P:=sum_le_sum (fun p hp => by
        have hp0:(0:ℝ) < p:=hP.trans_le (hcut p hp)
        exact (div_le_div_of_nonneg_right hz1 hp0.le).trans
          (one_div_le_one_div_of_le hP (hcut p hp)))
      _ = _:=by simp [div_eq_mul_inv]
  exact (xcq S (fun p => z/(p:ℝ)) hx).trans
    (Real.exp_le_exp.mpr (by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hsum (by norm_num:(0:ℝ)≤2)))
theorem xfl {P S:Finset ℕ} (q:ℕ → ℝ)
    (hS:S ⊆ P) (hq : ∀ p ∈ S,1 - q p ≠ 0) :
    xak P q S =
      xbe P q S * ∏ p ∈ S,(1 - q p)⁻¹:=by
  rw [xmD q hS,prod_inv_distrib,mul_assoc,
    mul_inv_cancel₀ (prod_ne_zero_iff.mpr hq),mul_one]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xgj {B:ℕ} (hB:1 < B) :
    xap B*xaj B^(1/2:ℝ)=B:=by
  unfold xap
  rw [mul_assoc,← Real.rpow_add (xbN hB)]
  norm_num only [show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]
  rw [mul_comm,xbW hB]
theorem xiQ
    (hM:PI.xac) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,
      xai (xae B) (1/2)≤ C*xap B/B:=by
  let C:ℝ:=(4:ℝ)^(-(1/2:ℝ))+1
  have hC:0 < C:=by unfold C; positivity
  refine ⟨C,hC,?_⟩
  have ht:=xcF hM (z:=1/2) (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (Iio_mem_nhds (show (4:ℝ)^(-(1/2:ℝ)) < C by
      dsimp [C]; linarith)),eventually_gt_atTop 1] with B hQ hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (Nat.zero_lt_of_lt hB)
  apply (le_div_iff₀ hB0).mpr
  calc
    _=(xai (xae B) (1/2)*xaj B^(1/2:ℝ)) *
        xap B:=by rw [mul_right_comm,mul_assoc,xgj hB]
    _≤ C*xap B:=
      mul_le_mul_of_nonneg_right hQ.le (xbP B)
theorem xfh :
    ∀ᶠ B:ℕ in atTop,∀ S:Finset ℕ,S ⊆ xae B →
      (∏ p ∈ S,p:ℕ)≤ Real.exp ((16/5:ℝ)*B) →
      (∏ p ∈ S,(1 - (1/2:ℝ)/p)⁻¹)≤ Real.exp 1:=by
  have ht:Tendsto (fun B:ℕ => (32/(5*Real.log 2)) *
      ((B:ℝ)/(xab B:ℝ))) atTop (𝓝 0):=by
    have hp:=((xiI (k:=1) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (32/(5*Real.log 2))
    simpa only [Function.comp_def,xab,Nat.cast_pow,pow_one,mul_zero] using hp
  filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 1] with B hsmall hB
  intro S hS hn
  have hP:(0:ℝ) < xab B:=by
    exact_mod_cast (pow_pos (Nat.zero_lt_of_lt hB) 1000)
  have hprime : ∀ p ∈ S,p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp (hS hp)).1).2
  have hcut : ∀ p ∈ S,(xab B:ℝ)≤ p:=by
    intro p hp
    exact (mem_filter.mp (hS hp)).2.le
  have hlog2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hcard:(S.card:ℝ)≤(16/5:ℝ)*B/Real.log 2:=by
    apply (le_div_iff₀ hlog2).mpr
    refine (xkZ S hprime).trans ?_
    have hn0:(0:ℝ) < (∏ p ∈ S,p:ℕ):=by
      exact_mod_cast prod_pos (fun p hp => (hprime p hp).pos)
    simpa only [Real.log_exp] using Real.log_le_log hn0 hn
  apply (xhP hP (by norm_num) (by norm_num) S hprime hcut).trans
  apply Real.exp_le_exp.mpr
  calc
    2*(S.card:ℝ)/xab B ≤
        2*((16/5:ℝ)*B/Real.log 2)/xab B:=by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) hP.le
    _=(32/(5*Real.log 2))*((B:ℝ)/(xab B:ℝ)):=by ring
    _≤1:=hsmall.le
end JD
end OAI

namespace OAI
namespace JD
open Finset
open Classical in
noncomputable def xbH {α:Type*} [DecidableEq α]
    (S T:Finset α):ℝ:=if T ⊆ S then (1/2:ℝ)^S.card else 0
theorem xhm {α:Type*} [DecidableEq α]
    (P:Finset α) (S T:P.powerset) :
    xbR (xaV P S) (xaV P T) =
      xbH S.val T.val:=by
  classical
  have heq:xbR (xaV P S) (xaV P T) =
      ∏ p ∈ P,if p ∈ S.val then (1/2:ℝ) else if p ∈ T.val then 0 else 1:=by
    unfold xbR xbr
    calc
      _ = ∏ p:P,if p.val ∈ S.val then (1/2:ℝ) else if p.val ∈ T.val then 0 else 1:=by
        apply prod_congr rfl
        intro p _
        by_cases hs:p.val ∈ S.val <;> by_cases ht:p.val ∈ T.val <;>
          norm_num [xaV,xcb,xbb,hs,ht]
      _ = _:=prod_coe_sort P (fun p => if p ∈ S.val then (1/2:ℝ) else if p ∈ T.val then 0 else 1)
  rw [heq]
  by_cases ht:T.val ⊆ S.val
  · rw [xbH,if_pos ht]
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
  · rw [xbH,if_neg ht]
    obtain ⟨p,hpT,hpS⟩:=not_subset.mp ht
    apply prod_eq_zero (mem_powerset.mp T.property hpT)
    simp only [hpT,hpS,ite_false,ite_true]
theorem xma {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) {T:Finset α} (hT:T ⊆ P) :
    (∑ S ∈ P.powerset,xak P q S*xbH S T) =
      xak P (fun p => q p/2) T:=by
  classical
  let t:P.powerset:=⟨T,mem_powerset.mpr hT⟩
  have h:=xhl (fun p:P => q p.val) (xaV P t)
  rw [← (xaV P).sum_comp] at h
  change (∑ s:P.powerset,
    xbr (fun p:P => xbb (q p.val)) (xaV P s) *
      xbR (xaV P s) (xaV P t)) =
    xbr (fun p:P => xbb (q p.val/2)) (xaV P t) at h
  simp_rw [xdu,xhm] at h
  rw [xdu P (fun p => q p/2) t] at h
  exact (sum_coe_sort P.powerset (fun S => xak P q S*xbH S T)).symm.trans h
theorem xlZ {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (F:Finset α → ℝ) :
    (∑ S ∈ P.powerset,xak P q S *
      ∑ T ∈ P.powerset,xbH S T*F T) =
      ∑ T ∈ P.powerset,xak P (fun p => q p/2) T*F T:=by
  classical
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  rw [← sum_mul,xma P q (mem_powerset.mp hT)]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
open Classical in
theorem xje
    (hM:PI.xac) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,∀ n:ℕ,0 < n →
      (n:ℝ)≤ Real.exp ((16/5:ℝ)*B) →
      xbD (xae B) (1/2) n ≤
        C*xag B n/((B:ℝ)*n):=by
  obtain ⟨C,hC,hQ⟩:=xiQ hM
  refine ⟨Real.exp 1*C,mul_pos (Real.exp_pos _) hC,?_⟩
  filter_upwards [hQ,xfh,eventually_gt_atTop 1] with B hQB hodds hB
  intro n hn hsize
  have hB0:(0:ℝ) < B:=by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn
  have hr:0≤ xam (Nat.primesLE (xab B)) (1/2) n:=by
    unfold xam xat
    simp only [ArithmeticFunction.coe_mk]
    split_ifs <;> positivity
  by_cases hs:n ∈ (xae B).powerset.image (fun S => ∏ p ∈ S,p)
  · obtain ⟨S,hSP,hSn⟩:=mem_image.mp hs
    have hS:S ⊆ xae B:=mem_powerset.mp hSP
    have hprime : ∀ p ∈ xae B,p.Prime:=by
      intro p hp
      exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    have hnonzero : ∀ p ∈ S,1 - (1/2:ℝ)/p ≠ 0:=by
      intro p hp
      have hp2:(2:ℝ)≤ p:=by exact_mod_cast (hprime p (hS hp)).two_le
      have hp0:(0:ℝ) < p:=by linarith
      have hf:(1/2:ℝ)/p < 1:=(div_lt_one hp0).mpr (by linarith)
      linarith
    have hmass:xbD (xae B) (1/2) n =
        xbe (xae B) (fun p => (1/2:ℝ)/p) S *
          ∏ p ∈ S,(1 - (1/2:ℝ)/p)⁻¹:=by
      rw [← hSn,xjd (1/2) hprime hS,
        xfl _ hS hnonzero]
    have hnU:(n:ℝ)≤ xbm B:=by
      refine hsize.trans (Real.exp_le_exp.mpr ?_)
      nlinarith
    have hunc:xbe (xae B) (fun p => (1/2:ℝ)/p) S =
        xai (xae B) (1/2) *
          xam (Nat.primesLE (xab B)) (1/2) n/n:=by
      rw [← xeT (1/2) hprime hS,hSn]
      exact xmB hnU (1/2)
    have hunc0:0≤ xbe (xae B) (fun p => (1/2:ℝ)/p) S:=by
      unfold xbe
      apply mul_nonneg
      · apply prod_nonneg
        intro p hp
        have hp2:(2:ℝ)≤ p:=by exact_mod_cast (hprime p hp).two_le
        have hf:(1/2:ℝ)/p≤1:=(div_le_one (by linarith:(0:ℝ) < p)).mpr (by linarith)
        linarith
      · exact prod_nonneg (fun p _ => div_nonneg (by norm_num) (Nat.cast_nonneg p))
    rw [hmass]
    calc
      _≤ xbe (xae B) (fun p => (1/2:ℝ)/p) S*Real.exp 1:=
        mul_le_mul_of_nonneg_left (hodds S hS (by simpa only [hSn] using hsize)) hunc0
      _=Real.exp 1*xai (xae B) (1/2) *
          xam (Nat.primesLE (xab B)) (1/2) n/n:=by rw [hunc]; ring
      _≤ Real.exp 1*(C*xap B/B) *
          xam (Nat.primesLE (xab B)) (1/2) n/n:=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQB (Real.exp_pos _).le) hr) hn0.le
      _ = _:=by unfold xag; ring
  · rw [xjf (1/2) n hs]
    exact div_nonneg (mul_nonneg (mul_pos (Real.exp_pos _) hC).le (xca B n))
      (mul_nonneg hB0.le hn0.le)
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology NNReal
theorem xdk {u:ℕ → ℝ → ℝ} {k a δ:ℝ}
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
theorem xet
    (hM:PI.xac)
    (hMP:PI.xau)
    (c:ℕ → ℝ) {z δ:ℝ} (hc:c 0=xao z)
    (hz:0 < z) (hzhalf:z≤1/2) (hδ:0 < δ) (H:ℕ) :
    ∃ M:ℝ,0≤ M ∧ ∃ L:ℝ≥0,∀ᶠ B:ℕ in atTop,
      (∀ s ∈ Set.Ici δ,|xbK c z H B s| ≤ M) ∧
      LipschitzOnWith L (xbK c z H B) (Set.Ici δ):=by
  let k:=(4:ℝ)^(-z)*(Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)
  let M:=|k| * δ^(z - 1)+1
  let L:ℝ≥0:=⟨|k*(z - 1)| * δ^(z - 2)+1,by positivity⟩
  have hfun:=xdk hδ (by linarith:z - 1≤0)
    (xkT hM hMP c hc hz hzhalf hδ H)
  have hder:=xdk hδ (by linarith:z - 2≤0)
    (xkR hM hMP c hc hz hzhalf hδ H)
  refine ⟨M,by dsimp [M]; positivity,L,?_⟩
  filter_upwards [hfun,hder] with B hf hd
  refine ⟨hf,?_⟩
  apply (convex_Ici δ).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun s hs => (xhG c z H B (hδ.trans_le hs)).hasDerivWithinAt)
  intro s hs
  change ‖xdd c z H B s‖₊ ≤ L
  exact_mod_cast hd s hs
end JD
end OAI

namespace OAI
namespace JD
open Finset
open Classical in
theorem xfm {α:Type*} [DecidableEq α]
    (P A:Finset α) (q:α → ℝ) (hA:A ⊆ P) :
    (∑ S ∈ P.powerset,if A ⊆ S then xak P q S else 0) =
      ∏ p ∈ A,q p:=by
  have hm {S:Finset α} (hS:S ⊆ P) (hAS:A ⊆ S) :
      xak P q S =
        (∏ p ∈ A,q p)*xak (P \ A) q (S \ A):=by
    have he:(P \ A) \ (S \ A)=P \ S:=by
      ext p
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hp,ha⟩,hs⟩
        exact ⟨hp,fun h => hs ⟨h,ha⟩⟩
      · rintro ⟨hp,hs⟩
        exact ⟨⟨hp,fun h => hs (hAS h)⟩,fun h => hs h.1⟩
    unfold xak
    rw [he,← prod_sdiff hAS]
    ring
  calc
    _ = ∑ S ∈ P.powerset.filter (fun S => A ⊆ S),xak P q S:=by
      rw [sum_filter]
    _ = ∑ T ∈ (P \ A).powerset,(∏ p ∈ A,q p)*xak (P \ A) q T:=by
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
namespace JD
open MeasureTheory Finset
theorem xmK (w:ℕ → ℝ) (F φ φ' : ℝ → ℝ)
    {a b ε M N:ℝ} (ha:0≤ a) (hab:a≤ b)
    (hε:0 ≤ ε) (hM:0≤ M) (hN:0≤ N)
    (hφ : ∀ t ∈ Set.Icc a b,HasDerivAt φ (φ' t) t)
    (hφ' : ContinuousOn φ' (Set.Icc a b)) (hF:ContinuousOn F (Set.Icc a b))
    (hvalue : ∀ t ∈ Set.Icc a b,|φ t| ≤ M)
    (hderiv : ∀ t ∈ Set.Icc a b,|φ' t| ≤ N)
    (herr : ∀ t ∈ Set.Icc a b,|xaG w t - F t| ≤ ε*t) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,φ n*w n) -
      (φ b*F b - φ a*F a - ∫ t in a..b,φ' t*F t)| ≤
      ε*b*(2*M+N*(b - a)):=by
  have hd:ContinuousOn (deriv φ) (Set.Icc a b):=hφ'.congr (fun t ht => (hφ t ht).deriv)
  have hAbel:=sum_mul_eq_sub_sub_integral_mul (c:=w) ha hab
    (fun t ht => (hφ t ht).differentiableAt) hd.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab] at hAbel
  have hiw:IntervalIntegrable (fun t => φ' t*xaG w t) volume a b:=by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact integrableOn_mul_sum_Icc w ha hφ'.integrableOn_Icc
  have hiF:IntervalIntegrable (fun t => φ' t*F t) volume a b:=
    (hφ'.mul hF).intervalIntegrable_of_Icc hab
  have hid:(∫ t in a..b,deriv φ t * ∑ n ∈ Icc 0 ⌊t⌋₊,w n) =
      ∫ t in a..b,φ' t*xaG w t:=by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    dsimp only
    rw [(hφ t ht).deriv]
    rfl
  rw [hid] at hAbel
  have hdiff:(∫ t in a..b,φ' t*xaG w t) -
      (∫ t in a..b,φ' t*F t) =
      ∫ t in a..b,φ' t*(xaG w t - F t):=by
    rw [← intervalIntegral.integral_sub hiw hiF]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have hE (t:ℝ) (ht:t ∈ Set.Icc a b) : |xaG w t - F t| ≤ ε*b:=
    (herr t ht).trans (mul_le_mul_of_nonneg_left ht.2 hε)
  have hboundary (t:ℝ) (ht:t ∈ Set.Icc a b) :
      |φ t*(xaG w t - F t)| ≤ M*(ε*b):=by
    rw [abs_mul]
    exact mul_le_mul (hvalue t ht) (hE t ht) (abs_nonneg _) hM
  have hint : |∫ t in a..b,φ' t*(xaG w t - F t)| ≤ N*(ε*b)*(b - a):=by
    have hh:=intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=a) (b:=b) (f:=fun t => φ' t*(xaG w t - F t))
      (C:=N*(ε*b)) (fun t ht => by
        have ht' : t ∈ Set.Icc a b:=Set.uIcc_of_le hab ▸ Set.uIoc_subset_uIcc ht
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (hderiv t ht') (hE t ht') (abs_nonneg _) hN)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] using hh
  have heq:(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,φ n*w n) -
      (φ b*F b - φ a*F a - ∫ t in a..b,φ' t*F t) =
      φ b*(xaG w b - F b) - φ a*(xaG w a - F a) -
        ∫ t in a..b,φ' t*(xaG w t - F t):=by
    rw [← hdiff,hAbel]
    unfold xaG
    ring
  rw [heq]
  calc
    _ ≤ |φ b*(xaG w b - F b)| +
        |φ a*(xaG w a - F a)| +
        |∫ t in a..b,φ' t*(xaG w t - F t)|:=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _≤ M*(ε*b)+M*(ε*b)+N*(ε*b)*(b - a):=
      add_le_add (add_le_add (hboundary b ⟨hab,le_rfl⟩) (hboundary a ⟨le_rfl,hab⟩)) hint
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset MeasureTheory
open scoped Topology
open Classical in
theorem xhs {q:ℕ}
    (B:ℕ) (r:ZMod q) (Y:ℝ) :
    xaG (fun n => if (n:ZMod q)=r then xag B n else 0) Y =
      progressionSum (Ioc 0 ⌊Y⌋₊) (xag B) r:=by
  unfold xaG progressionSum
  rw [← Ioc_insert_left (Nat.zero_le ⌊Y⌋₊),sum_insert left_notMem_Ioc]
  simp [xag]
open Classical in
theorem xgh
    (hSD:PI.xar)
    (hSW:PI.xaA)
    (hM:PI.xac)
    {D:ℝ} (hD:0≤ D) :
    ∃ c:ℕ → ℝ,c 0=xao (1/2) ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K:ℝ,0≤ K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ a b:ℝ,9≤ a → a≤ b → (B:ℝ)^(89/100:ℝ)≤ Real.log a →
      ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ) → ∀ r:(ZMod q)ˣ,
      ∀ φ φ' : ℝ → ℝ,∀ M N:ℝ,0≤ M → 0≤ N →
      (∀ t ∈ Set.Icc a b,HasDerivAt φ (φ' t) t) → ContinuousOn φ' (Set.Icc a b) →
      (∀ t ∈ Set.Icc a b,|φ t| ≤ M) → (∀ t ∈ Set.Icc a b,|φ' t| ≤ N) →
      |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,if (n:ZMod q)=r then φ n*xag B n else 0) -
        (∫ t in a..b,φ t*xaf c H B (Real.log t/B))/q.totient| ≤
        K*(B:ℝ)^(-D)*b*(2*M+N*(b - a)):=by
  obtain ⟨c,hc,hcpos,H,K,hK,hbound⟩:=xgg hSD hSW hM hD
  refine ⟨c,hc,hcpos,H,K,hK,?_⟩
  filter_upwards [hbound,eventually_gt_atTop 0] with B hboundB hB
  intro a b ha hab hloga q _ hq r φ φ' M N hM0 hN hφ hφ' hvalue hderiv
  let w:ℕ → ℝ:=fun n => if (n:ZMod q)=r then xag B n else 0
  let F:ℝ → ℝ:=fun t => xcL c H B t/q.totient
  let F' : ℝ → ℝ:=fun t => xaf c H B (Real.log t/B)/q.totient
  have hd (t:ℝ) (ht:t ∈ Set.Icc a b):HasDerivAt F (F' t) t:=
    (xhD c H B hB (by linarith [ht.1])).div_const _
  have hFc:ContinuousOn F (Set.Icc a b):=fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hB0:(B:ℝ) ≠ 0:=by exact_mod_cast (Nat.ne_of_gt hB)
  have hF'c:ContinuousOn F' (Set.Icc a b):=by
    have heq:F' = fun t => xap B *
        xbE c (Nat.primesLE (xab B)) (1/2) H (Real.log t)/q.totient:=by
      funext t
      simp only [F',xaf,mul_div_cancel₀ _ hB0]
    rw [heq]
    intro t ht
    have hlogt:0 < Real.log t:=Real.log_pos (by linarith [ht.1])
    exact ((continuousAt_const.mul ((xcZ c _ _ H hlogt).comp
      (Real.continuousAt_log (by linarith [ht.1] : t ≠ 0)))).div_const _).continuousWithinAt
  have he : ∀ t ∈ Set.Icc a b,|xaG w t - F t| ≤
      (K*(B:ℝ)^(-D))*t:=by
    intro t ht
    have hlogt:=hloga.trans (Real.log_le_log (by linarith:0 < a) ht.1)
    simpa only [w,F,xhs,mul_right_comm] using
      hboundB t hlogt (ha.trans ht.1) q hq r
  have htest:=xmK w F φ φ' (by linarith) hab
    (mul_nonneg hK (Real.rpow_nonneg (Nat.cast_nonneg B) _)) hM0 hN hφ hφ' hFc hvalue hderiv he
  have hparts:=intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => hφ t (Set.uIcc_of_le hab ▸ ht))
    (fun t ht => hd t (Set.uIcc_of_le hab ▸ ht))
    (hφ'.intervalIntegrable_of_Icc hab) (hF'c.intervalIntegrable_of_Icc hab)
  rw [← hparts] at htest
  have hsum:(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,φ n*w n) =
      ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,if (n:ZMod q)=r then φ n*xag B n else 0:=by
    apply sum_congr rfl
    intro n _
    simp only [w,mul_ite,mul_zero]
  rw [hsum] at htest
  have hint:(∫ t in a..b,φ t*F' t) =
      (∫ t in a..b,φ t*xaf c H B (Real.log t/B))/q.totient:=by
    simp only [F',← mul_div_assoc,intervalIntegral.integral_div]
  rw [hint] at htest
  exact htest
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset MeasureTheory
open scoped Topology
private theorem xgX (c:ℕ → ℝ) (H B:ℕ)
    (hB:0 < B) {a b:ℝ} (ha:1 < a) :
    ContinuousOn (fun t => xaf c H B (Real.log t/B)) (Set.Icc a b):=by
  have hB0:(B:ℝ) ≠ 0:=by exact_mod_cast (Nat.ne_of_gt hB)
  have heq:(fun t => xaf c H B (Real.log t/B)) =
      fun t => xap B*xbE c
        (Nat.primesLE (xab B)) (1/2) H (Real.log t):=by
    funext t
    simp only [xaf,mul_div_cancel₀ _ hB0]
  rw [heq]
  intro t ht
  exact (continuousAt_const.mul ((xcZ c _ _ H
    (Real.log_pos (ha.trans_le ht.1))).comp
      (Real.continuousAt_log (by linarith [ht.1] : t ≠ 0)))).continuousWithinAt
open Classical in
theorem xge
    (hSD:PI.xar)
    (hSW:PI.xaA)
    (hM:PI.xac)
    {D:ℝ} (hD:0≤ D) :
    ∃ c:ℕ → ℝ,c 0=xao (1/2) ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K:ℝ,0≤ K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ a b:ℝ,9≤ a → a≤ b → (B:ℝ)^(89/100:ℝ)≤ Real.log a →
      ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ) → ∀ r:(ZMod q)ˣ,
      ∀ φ φ' : ℝ → ℂ,∀ M N:ℝ,0≤ M → 0≤ N →
      (∀ t ∈ Set.Icc a b,HasDerivAt φ (φ' t) t) → ContinuousOn φ' (Set.Icc a b) →
      (∀ t ∈ Set.Icc a b,‖φ t‖ ≤ M) → (∀ t ∈ Set.Icc a b,‖φ' t‖ ≤ N) →
      ‖(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,if (n:ZMod q)=r then
          φ n*(xag B n:ℂ) else 0) -
        (∫ t in a..b,φ t*(xaf c H B (Real.log t/B):ℂ)) /
          (q.totient:ℂ)‖ ≤
        K*(B:ℝ)^(-D)*b*(2*M+N*(b - a)):=by
  obtain ⟨c,hc,hcpos,H,K,hK,hbound⟩:=xgh hSD hSW hM hD
  refine ⟨c,hc,hcpos,H,2*K,by positivity,?_⟩
  filter_upwards [hbound,eventually_gt_atTop 0] with B hboundB hB
  intro a b ha hab hloga q _ hq r φ φ' M N hM0 hN hφ hφ' hvalue hderiv
  have hre:=hboundB a b ha hab hloga q hq r (fun t => (φ t).re)
    (fun t => (φ' t).re) M N hM0 hN
    (fun t ht => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hφ t ht))
    (Complex.continuous_re.comp_continuousOn hφ')
    (fun t ht => (Complex.abs_re_le_norm _).trans (hvalue t ht))
    (fun t ht => (Complex.abs_re_le_norm _).trans (hderiv t ht))
  have him:=hboundB a b ha hab hloga q hq r (fun t => (φ t).im)
    (fun t => (φ' t).im) M N hM0 hN
    (fun t ht => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hφ t ht))
    (Complex.continuous_im.comp_continuousOn hφ')
    (fun t ht => (Complex.abs_im_le_norm _).trans (hvalue t ht))
    (fun t ht => (Complex.abs_im_le_norm _).trans (hderiv t ht))
  have hcont:ContinuousOn φ (Set.Icc a b):=
    fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have hint:IntervalIntegrable
      (fun t => φ t*(xaf c H B (Real.log t/B):ℂ)) volume a b:=
    (hcont.mul (Complex.continuous_ofReal.comp_continuousOn
      (xgX c H B hB (by linarith)))).intervalIntegrable_of_Icc hab
  have hrint:=intervalIntegral.intervalIntegral_re hint
  have hiint:=intervalIntegral.intervalIntegral_im hint
  change (∫ t in a..b,(φ t*(xaf c H B (Real.log t/B):ℂ)).re) =
    (∫ t in a..b,φ t*(xaf c H B (Real.log t/B):ℂ)).re at hrint
  change (∫ t in a..b,(φ t*(xaf c H B (Real.log t/B):ℂ)).im) =
    (∫ t in a..b,φ t*(xaf c H B (Real.log t/B):ℂ)).im at hiint
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,zero_add] at hrint hiint
  have hreq:((∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,if (n:ZMod q)=r then
          φ n*(xag B n:ℂ) else 0) -
        (∫ t in a..b,φ t*(xaf c H B (Real.log t/B):ℂ)) /
          (q.totient:ℂ)).re =
      (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,if (n:ZMod q)=r then
          (φ n).re*xag B n else 0) -
        (∫ t in a..b,(φ t).re*xaf c H B (Real.log t/B))/q.totient:=by
    simp only [Complex.sub_re,← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_sum,apply_ite Complex.re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.zero_re,
      mul_zero,sub_zero,← hrint]
  have hieq:((∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,if (n:ZMod q)=r then
          φ n*(xag B n:ℂ) else 0) -
        (∫ t in a..b,φ t*(xaf c H B (Real.log t/B):ℂ)) /
          (q.totient:ℂ)).im =
      (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,if (n:ZMod q)=r then
          (φ n).im*xag B n else 0) -
        (∫ t in a..b,(φ t).im*xaf c H B (Real.log t/B))/q.totient:=by
    simp only [Complex.sub_im,← Complex.ofReal_natCast,Complex.div_ofReal_im,Complex.im_sum,apply_ite Complex.im,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.zero_im,
      mul_zero,zero_add,← hiint]
  calc
    _ ≤ |((∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,if (n:ZMod q)=r then
          φ n*(xag B n:ℂ) else 0) -
        (∫ t in a..b,φ t*(xaf c H B (Real.log t/B):ℂ)) /
          (q.totient:ℂ)).re| +
        |((∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,if (n:ZMod q)=r then
          φ n*(xag B n:ℂ) else 0) -
        (∫ t in a..b,φ t*(xaf c H B (Real.log t/B):ℂ)) /
          (q.totient:ℂ)).im|:=Complex.norm_le_abs_re_add_abs_im _
    _ ≤ _:=by rw [hreq,hieq]; nlinarith [hre,him]
end JD
end OAI

namespace OAI
namespace JD
open Finset
open Classical in
theorem xmn {q:ℕ} [NeZero q] (S:Finset ℕ)
    (f:ℕ → ℂ) (ψ:ZMod q → ℂ)
    (hunit : ∀ n ∈ S,f n ≠ 0 → IsUnit (n:ZMod q)) :
    ∑ n ∈ S,ψ (n:ZMod q)*f n =
      ∑ r:(ZMod q)ˣ,ψ r * ∑ n ∈ S,if (n:ZMod q)=r then f n else 0:=by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  by_cases hf:f n=0
  · simp [hf]
  obtain ⟨r,hr⟩:=hunit n hn hf
  rw [← hr]
  symm
  rw [sum_eq_single r]
  · simp
  · intro s _ hsr
    have hne:(r:ZMod q) ≠ s:=fun h => hsr (Units.val_injective h.symm)
    simp [hne]
  · simp
open Classical in
theorem xmm {q:ℕ} [NeZero q] (S:Finset ℕ)
    (f:ℕ → ℂ) (ψ:ZMod q → ℂ) (I:ℂ) {E:ℝ}
    (hunit : ∀ n ∈ S,f n ≠ 0 → IsUnit (n:ZMod q))
    (hψ : ∀ r:(ZMod q)ˣ,‖ψ r‖ ≤ 1)
    (hE : ∀ r:(ZMod q)ˣ,
      ‖(∑ n ∈ S,if (n:ZMod q)=r then f n else 0) - I‖ ≤ E) :
    ‖(∑ n ∈ S,ψ (n:ZMod q)*f n) - (∑ r:(ZMod q)ˣ,ψ r)*I‖ ≤
      q.totient*E:=by
  rw [xmn S f ψ hunit,sum_mul,← sum_sub_distrib]
  calc
    _ ≤ ∑ r:(ZMod q)ˣ,
        ‖ψ r*(∑ n ∈ S,if (n:ZMod q)=r then f n else 0) - ψ r*I‖:=
      norm_sum_le _ _
    _ ≤ ∑ _r:(ZMod q)ˣ,E:=by
      apply sum_le_sum
      intro r _
      rw [← mul_sub,norm_mul]
      exact (mul_le_mul_of_nonneg_right (hψ r) (norm_nonneg _)).trans
        (by simpa using hE r)
    _ = _:=by simp [ZMod.card_units_eq_totient]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset MeasureTheory
open scoped Topology
theorem xgm {B q n:ℕ} [NeZero q]
    (hq:q≤ xab B) (hn:xag B n ≠ 0) :
    IsUnit (n:ZMod q):=by
  apply (ZMod.isUnit_iff_coprime n q).mpr
  apply xem (NeZero.ne q) hq (1/2)
  exact (mul_ne_zero_iff.mp hn).2
open Classical in
theorem xgy
    (hSD:PI.xar)
    (hSW:PI.xaA)
    (hM:PI.xac)
    {D:ℝ} (hD:0≤ D) :
    ∃ c:ℕ → ℝ,c 0=xao (1/2) ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K:ℝ,0≤ K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ a b:ℝ,9≤ a → a≤ b → (B:ℝ)^(89/100:ℝ)≤ Real.log a →
      ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ) →
      ∀ ψ:ZMod q → ℂ,(∀ r:(ZMod q)ˣ,‖ψ r‖ ≤ 1) →
      ∀ φ φ' : ℝ → ℂ,∀ M N:ℝ,0≤ M → 0≤ N →
      (∀ t ∈ Set.Icc a b,HasDerivAt φ (φ' t) t) → ContinuousOn φ' (Set.Icc a b) →
      (∀ t ∈ Set.Icc a b,‖φ t‖ ≤ M) → (∀ t ∈ Set.Icc a b,‖φ' t‖ ≤ N) →
      ‖(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,ψ (n:ZMod q) *
          (φ n*(xag B n:ℂ))) -
        (∑ r:(ZMod q)ˣ,ψ r) *
          ((∫ t in a..b,φ t*(xaf c H B (Real.log t/B):ℂ)) /
            (q.totient:ℂ))‖ ≤
        (q:ℝ)*(K*(B:ℝ)^(-D)*b*(2*M+N*(b - a))):=by
  obtain ⟨c,hc,hcpos,H,K,hK,hbound⟩:=xge hSD hSW hM hD
  refine ⟨c,hc,hcpos,H,K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 1] with B hboundB hB
  intro a b ha hab hloga q _ hq ψ hψ φ φ' M N hM0 hN hφ hφ' hvalue hderiv
  have hBP:(B:ℝ)^(100:ℝ)≤ xab B:=by
    calc
      (B:ℝ)^(100:ℝ)=(B:ℝ)^(100:ℕ):=by norm_num
      _≤(B:ℝ)^(1000:ℕ):=
        pow_le_pow_right₀ (by exact_mod_cast hB) (by omega)
      _=xab B:=by simp only [xab,Nat.cast_pow]
  have hqP:q≤ xab B:=by exact_mod_cast hq.trans hBP
  have hunit : ∀ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,
      φ n*(xag B n:ℂ) ≠ 0 → IsUnit (n:ZMod q):=by
    intro n _ hn
    apply xgm hqP
    intro hz
    simp only [hz,Complex.ofReal_zero,mul_zero,ne_eq,not_true_eq_false] at hn
  have hest:=xmm (Ioc ⌊a⌋₊ ⌊b⌋₊)
    (fun n => φ n*(xag B n:ℂ)) ψ
    ((∫ t in a..b,φ t*(xaf c H B (Real.log t/B):ℂ)) /
      (q.totient:ℂ)) hunit hψ
    (fun r => hboundB a b ha hab hloga q hq r φ φ' M N hM0 hN hφ hφ' hvalue hderiv)
  refine hest.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le q) ?_)
  exact mul_nonneg (mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (Nat.cast_nonneg B) _))
    (by linarith)) (add_nonneg (by positivity) (mul_nonneg hN (sub_nonneg.mpr hab)))
end JD
end OAI

namespace OAI
namespace JD
noncomputable def xaa (x:ℝ):ℂ:=
  Complex.exp ((2*Real.pi*x:ℝ)*Complex.I)
theorem xbo (x:ℝ) : ‖xaa x‖ = 1:=
  Complex.norm_exp_ofReal_mul_I _
theorem xdN (x:ℝ) :
    HasDerivAt xaa (xaa x*((2*Real.pi:ℝ)*Complex.I)) x:=by
  have h:=(((hasDerivAt_id x).const_mul (2*Real.pi)).ofReal_comp.mul_const Complex.I).cexp
  simpa only [mul_one,id_eq] using! h
theorem xbQ:Continuous xaa:=
  continuous_iff_continuousAt.mpr (fun x => (xdN x).continuousAt)
noncomputable def xaF (w:ℝ → ℝ) (ξ:ℝ) (t:ℝ):ℂ:=
  (w t:ℂ)*xaa (ξ*t)
noncomputable def xbC (w w' : ℝ → ℝ) (ξ:ℝ) (t:ℝ):ℂ:=
  (w' t:ℂ)*xaa (ξ*t) +
    (w t:ℂ)*(xaa (ξ*t)*((2*Real.pi:ℝ)*Complex.I)*ξ)
theorem xhF {w:ℝ → ℝ} {w' ξ t:ℝ}
    (hw:HasDerivAt w w' t) :
    HasDerivAt (xaF w ξ) (xbC w (fun _ => w') ξ t) t:=by
  have hp:=(xdN (ξ*t)).scomp t (hasDerivAt_const_mul ξ)
  simpa only [xaF,xbC,Function.comp_def,Complex.real_smul,
    mul_comm (ξ:ℂ)] using! hw.ofReal_comp.mul hp
theorem xdY (w:ℝ → ℝ) (ξ t:ℝ) :
    ‖xaF w ξ t‖ = |w t|:=by
  simp only [xaF,norm_mul,xbo,mul_one,Complex.norm_real,
    Real.norm_eq_abs]
theorem xiz (w w' : ℝ → ℝ) (ξ t:ℝ) :
    ‖xbC w w' ξ t‖ ≤ |w' t| + 2*Real.pi * |ξ| * |w t|:=by
  unfold xbC
  calc
    _ ≤ ‖(w' t:ℂ)*xaa (ξ*t)‖ +
        ‖(w t:ℂ)*(xaa (ξ*t)*((2*Real.pi:ℝ)*Complex.I)*ξ)‖:=
      norm_add_le _ _
    _ = _:=by
      simp only [norm_mul,xbo,Complex.norm_real,Real.norm_eq_abs,
        Complex.norm_I,mul_one,one_mul,abs_of_pos Real.pi_pos,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
      ring
theorem xiy {w w' : ℝ → ℝ} {s:Set ℝ}
    (hw:ContinuousOn w s) (hw' : ContinuousOn w' s) (ξ:ℝ) :
    ContinuousOn (xbC w w' ξ) s:=by
  unfold xbC
  have hp:ContinuousOn (fun t => xaa (ξ*t)) s:=
    (xbQ.comp (continuous_const.mul continuous_id)).continuousOn
  exact ((Complex.continuous_ofReal.comp_continuousOn hw').mul hp).add
    ((Complex.continuous_ofReal.comp_continuousOn hw).mul ((hp.mul_const _).mul_const _))
end JD
end OAI

namespace OAI
namespace JD
open MeasureTheory
noncomputable def xaR (w:ℝ → ℝ) (ξ X:ℝ) (t:ℝ):ℂ:=
  xaF w ξ (t/X)
noncomputable def xbJ (w w' : ℝ → ℝ) (ξ X:ℝ) (t:ℝ):ℂ:=
  xbC w w' ξ (t/X)/(X:ℂ)
theorem xdO {w w' : ℝ → ℝ} {ξ X t:ℝ}
    (hw:HasDerivAt w (w' (t/X)) (t/X)) :
    HasDerivAt (xaR w ξ X)
      (xbJ w w' ξ X t) t:=by
  have h:=(xhF (ξ:=ξ) hw).scomp t ((hasDerivAt_id t).div_const X)
  change HasDerivAt (fun s => xaF w ξ (s/X)) _ t
  simpa only [xbJ,
    xbC,Function.comp_def,id_eq,one_div,one_mul,Complex.real_smul,
    Complex.ofReal_inv,div_eq_mul_inv,mul_comm (X:ℂ)⁻¹] using! h
theorem xes {w:ℝ → ℝ} {M ξ X t:ℝ}
    (hw : |w (t/X)| ≤ M) : ‖xaR w ξ X t‖ ≤ M:=by
  simpa only [xaR,xdY] using hw
theorem xer {w w' : ℝ → ℝ} {M N ξ X t:ℝ}
    (hX:0 < X) (hw : |w (t/X)| ≤ M) (hw' : |w' (t/X)| ≤ N) :
    ‖xbJ w w' ξ X t‖ ≤ (N+2*Real.pi * |ξ| * M)/X:=by
  simp only [xbJ,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hX]
  apply div_le_div_of_nonneg_right _ hX.le
  exact (xiz w w' ξ (t/X)).trans
    (add_le_add hw' (mul_le_mul_of_nonneg_left hw (by positivity)))
theorem xeq {w w' : ℝ → ℝ}
    (hw:Continuous w) (hw' : Continuous w') (ξ X:ℝ) :
    Continuous (xbJ w w' ξ X):=by
  have hc:=xiy hw.continuousOn hw'.continuousOn ξ
    (s:=Set.univ)
  have hglobal:=continuousOn_univ.mp hc
  exact (hglobal.comp (continuous_id.div_const X)).div_const _
theorem xkQ (w:ℝ → ℝ) (ρ:ℝ → ℂ)
    (ξ a b X:ℝ) (hX:X ≠ 0) :
    (∫ t in a*X..b*X,xaR w ξ X t*ρ t) =
      (X:ℂ) * ∫ s in a..b,xaF w ξ s*ρ (s*X):=by
  have h:=intervalIntegral.smul_integral_comp_mul_right
    (fun t => xaR w ξ X t*ρ t) (a:=a) (b:=b) X
  simpa only [xaR,mul_div_cancel_right₀ _ hX,Complex.real_smul] using h.symm
end JD
end OAI

namespace OAI
namespace JD
theorem xiA {B q K X a b M N ξ:ℝ}
    (hB:1≤ B) (hq:q≤ B^(15:ℝ))
    (hK:0≤ K) (hX:0 < X) (hb:0≤ b) (hab:a≤ b)
    (hM:0≤ M) (hN:0≤ N) (hξ : |ξ| ≤ B^(14:ℝ)) :
    q*(K*B^(-79:ℝ)*(b*X) *
        (2*M+(N+2*Real.pi * |ξ| * M)/X*(b*X - a*X))) ≤
      (K*b*(2*M+(N+2*Real.pi*M)*(b - a)))*X*B^(-50:ℝ):=by
  have hB0:0 < B:=by linarith
  have h14:1≤ B^(14:ℝ):=Real.one_le_rpow hB (by norm_num)
  have hC:0≤2*M+(N+2*Real.pi*M)*(b - a):=by positivity
  have hfreq:N+2*Real.pi * |ξ| * M≤ B^(14:ℝ)*(N+2*Real.pi*M):=by
    have h1:=mul_le_mul_of_nonneg_left hξ (show 0≤2*Real.pi*M by positivity)
    have h2:=mul_le_mul_of_nonneg_right h14 hN
    nlinarith
  have hbracket:2*M+(N+2*Real.pi * |ξ| * M)*(b - a) ≤
      B^(14:ℝ)*(2*M+(N+2*Real.pi*M)*(b - a)):=by
    have h1:=mul_le_mul_of_nonneg_right hfreq (sub_nonneg.mpr hab)
    have h2:=mul_le_mul_of_nonneg_right h14 (show 0≤2*M by positivity)
    nlinarith
  have hcancel:(N+2*Real.pi * |ξ| * M)/X*(b*X - a*X) =
      (N+2*Real.pi * |ξ| * M)*(b - a):=by
    field_simp
  rw [hcancel]
  calc
    _≤ B^(15:ℝ)*(K*B^(-79:ℝ)*(b*X) *
        (B^(14:ℝ)*(2*M+(N+2*Real.pi*M)*(b - a)))):=by
      apply mul_le_mul hq
      · exact mul_le_mul_of_nonneg_left hbracket (by positivity)
      · positivity
      · positivity
    _ = _:=by
      have hp:B^(15:ℝ)*B^(-79:ℝ)*B^(14:ℝ)=B^(-50:ℝ):=by
        rw [← Real.rpow_add hB0,← Real.rpow_add hB0]
        norm_num
      calc
        _=(K*b*(2*M+(N+2*Real.pi*M)*(b - a)))*X *
            (B^(15:ℝ)*B^(-79:ℝ)*B^(14:ℝ)):=by ring
        _ = _:=by rw [hp]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset MeasureTheory
open scoped Topology
open Classical in
theorem xgA
    (hSD:PI.xar)
    (hSW:PI.xaA)
    (hM:PI.xac) :
    ∃ c:ℕ → ℝ,c 0=xao (1/2) ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K:ℝ,0≤ K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ a b X:ℝ,0 < a → a≤ b → 0 < X → 9≤ a*X →
      (B:ℝ)^(89/100:ℝ)≤ Real.log (a*X) →
      ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(15:ℝ) →
      ∀ ψ:ZMod q → ℂ,(∀ r:(ZMod q)ˣ,‖ψ r‖ ≤ 1) →
      ∀ (w w' : ℝ → ℝ) (M N ξ:ℝ),0≤ M → 0≤ N →
      (∀ t,HasDerivAt w (w' t) t) → Continuous w' →
      (∀ t,|w t| ≤ M) → (∀ t,|w' t| ≤ N) → |ξ| ≤ (B:ℝ)^(14:ℝ) →
      ‖(∑ n ∈ Ioc ⌊a*X⌋₊ ⌊b*X⌋₊,ψ (n:ZMod q) *
          (xaR w ξ X n*(xag B n:ℂ))) -
        (X:ℂ)*((∑ r:(ZMod q)ˣ,ψ r)/(q.totient:ℂ)) *
          ∫ s in a..b,xaF w ξ s *
            (xaf c H B (Real.log (s*X)/B):ℂ)‖ ≤
        (K*b*(2*M+(N+2*Real.pi*M)*(b - a)))*X*(B:ℝ)^(-50:ℝ):=by
  obtain ⟨c,hc,hcpos,H,K,hK,hbound⟩:=
    xgy hSD hSW hM (D:=79) (by norm_num)
  refine ⟨c,hc,hcpos,H,K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 1] with B hboundB hB
  intro a b X ha hab hX haX hloga q _ hq ψ hψ w w' M N ξ hM0 hN hw hw' hwbound hw'bound hξ
  have hB1:(1:ℝ)≤ B:=by exact_mod_cast hB
  have hq100:(q:ℝ)≤(B:ℝ)^(100:ℝ):=
    hq.trans (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num))
  have hcw:Continuous w:=continuous_iff_continuousAt.mpr (fun t => (hw t).continuousAt)
  have htest:=hboundB (a*X) (b*X) haX
    (mul_le_mul_of_nonneg_right hab hX.le) hloga q hq100 ψ hψ
    (xaR w ξ X) (xbJ w w' ξ X)
    M ((N+2*Real.pi * |ξ| * M)/X) hM0 (by positivity)
    (fun t _ => xdO (hw (t/X)))
    (xeq hcw hw' ξ X).continuousOn
    (fun t _ => xes (hwbound (t/X)))
    (fun t _ => xer hX (hwbound (t/X)) (hw'bound (t/X)))
  have hint:=xkQ w
    (fun t => (xaf c H B (Real.log t/B):ℂ)) ξ a b X hX.ne'
  rw [hint] at htest
  have hmain:(∑ r:(ZMod q)ˣ,ψ r) *
        ((X:ℂ)*(∫ s in a..b,xaF w ξ s *
            (xaf c H B (Real.log (s*X)/B):ℂ))/(q.totient:ℂ)) =
      (X:ℂ)*((∑ r:(ZMod q)ˣ,ψ r)/(q.totient:ℂ)) *
        ∫ s in a..b,xaF w ξ s *
          (xaf c H B (Real.log (s*X)/B):ℂ):=by ring
  rw [hmain] at htest
  exact htest.trans (xiA hB1 hq hK hX
    (ha.le.trans hab) hab hM0 hN hξ)
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
theorem xco {a:ℝ} (ha:0 < a) :
    ∀ᶠ B:ℕ in atTop,∀ X:ℝ,0 < X →
      (9/10:ℝ)*B≤ Real.log X →
      9≤ a*X ∧ (B:ℝ)^(89/100:ℝ)≤ Real.log (a*X):=by
  have hloglim:Tendsto (fun B:ℕ => Real.log a/B) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hpowlim:Tendsto (fun B:ℕ => (B:ℝ)^(-(11/100:ℝ))) atTop (𝓝 0):=
    (tendsto_rpow_neg_atTop (by norm_num:(0:ℝ) < 11/100)).comp tendsto_natCast_atTop_atTop
  have hpowlarge:Tendsto (fun B:ℕ => (B:ℝ)^(89/100:ℝ)) atTop atTop:=
    (tendsto_rpow_atTop (by norm_num:(0:ℝ) < 89/100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hloglim.eventually (Ioi_mem_nhds (by norm_num : -(9/20:ℝ) < 0)),
    hpowlim.eventually (Iio_mem_nhds (by norm_num:(0:ℝ) < 9/20)),
    hpowlarge.eventually_ge_atTop (Real.log 9),eventually_gt_atTop 0] with B hloga hsmall hlarge hB
  intro X hX hlogX
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hlower : -(9/20:ℝ)*B≤ Real.log a:=(lt_div_iff₀ hB0).mp hloga |>.le
  have hpower:(B:ℝ)^(89/100:ℝ)=(B:ℝ)^(-(11/100:ℝ))*B:=by
    calc
      _=(B:ℝ)^(-(11/100:ℝ)+1):=by norm_num
      _ = _:=by rw [Real.rpow_add hB0,Real.rpow_one]
  have hs:(B:ℝ)^(89/100:ℝ)≤(9/20:ℝ)*B:=by
    rw [hpower]
    exact mul_le_mul_of_nonneg_right hsmall.le hB0.le
  have hbound:(B:ℝ)^(89/100:ℝ)≤ Real.log (a*X):=by
    rw [Real.log_mul ha.ne' hX.ne']
    linarith
  exact ⟨(Real.log_le_log_iff (by norm_num) (mul_pos ha hX)).mp (hlarge.trans hbound),hbound⟩
end JD
end OAI

namespace OAI
namespace JD
open Finset Polynomial
open scoped ArithmeticFunction.Moebius
theorem xcC {q:ℕ} [NeZero q] (n:ℕ) :
    ZMod.stdAddChar (n:ZMod q)=Complex.exp (2*Real.pi*Complex.I*n/q):=by
  simpa only [Int.cast_natCast] using
    ZMod.stdAddChar_coe (N:=q) (n:ℤ)
theorem xeM {q:ℕ} [NeZero q] (n:ℕ) :
    ZMod.stdAddChar (n:ZMod q)=Complex.exp (2*Real.pi*Complex.I/q)^n:=by
  rw [xcC,← Complex.exp_nat_mul]
  congr 1
  ring
open Classical in
theorem xix (q:ℕ) [NeZero q] :
    nthRootsFinset q (1:ℂ)=univ.image (ZMod.stdAddChar (N:=q)):=by
  ext z
  rw [mem_nthRootsFinset (NeZero.pos q),mem_image]
  constructor
  · intro hz
    obtain ⟨i,_,hi⟩:=(Complex.isPrimitiveRoot_exp q (NeZero.ne q)).eq_pow_of_pow_eq_one hz
    exact ⟨(i:ZMod q),mem_univ _,(xeM i).trans hi⟩
  · rintro ⟨r,_,rfl⟩
    rw [← ZMod.natCast_zmod_val r,xeM,← pow_mul,
      mul_comm r.val q,pow_mul,(Complex.isPrimitiveRoot_exp q (NeZero.ne q)).pow_eq_one,
      one_pow]
open Classical in
theorem xmi (q:ℕ) (hq:0 < q) :
    ∑ z ∈ nthRootsFinset q (1:ℂ),z=if q=1 then 1 else 0:=by
  let:NeZero q:=⟨hq.ne'⟩
  rw [xix,sum_image]
  · by_cases hq1:q=1
    · subst q
      simp only [Fintype.sum_unique,ite_true]
      convert! (ZMod.stdAddChar (N:=1)).map_zero_eq_one using 1
    · rw [if_neg hq1]
      apply AddChar.sum_eq_zero_of_ne_one
      intro h
      have hh:ZMod.stdAddChar (1:ZMod q)=ZMod.stdAddChar (0:ZMod q):=by rw [h]; rfl
      have h10:=ZMod.injective_stdAddChar hh
      have hq2:1 < q:=by omega
      let:Fact (1 < q):=⟨hq2⟩
      exact one_ne_zero h10
  · exact fun _ _ _ _ h => ZMod.injective_stdAddChar h
open Classical in
theorem xmk (q:ℕ) (hq:0 < q) :
    ∑ z ∈ primitiveRoots q ℂ,z=(μ q:ℂ):=by
  have hdiv : ∀ n > 0,
      ∑ d ∈ n.divisors,(∑ z ∈ primitiveRoots d ℂ,z) =
        (if n=1 then (1:ℂ) else 0):=by
    intro n hn
    rw [← xmi n hn,IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,
      sum_biUnion]
    intro i _ j _ hij
    exact IsPrimitiveRoot.disjoint hij
  have h:=(ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hdiv) q hq
  rw [sum_eq_single (q,1)] at h
  · simpa using h.symm
  · rintro ⟨a,b⟩ hab hne
    by_cases hb:b=1
    · have habq:=(Nat.mem_divisorsAntidiagonal.mp hab).1
      have ha:a=q:=by simpa only [hb,mul_one] using habq
      exact False.elim (hne (Prod.ext ha hb))
    · simp [hb]
  · simp [Nat.mem_divisorsAntidiagonal,hq.ne']
end JD
end OAI

namespace OAI
namespace JD
open Finset
open scoped ArithmeticFunction.Moebius
open Classical in
theorem xjC (q:ℕ) [NeZero q] :
    primitiveRoots q ℂ=univ.image (fun r:(ZMod q)ˣ => ZMod.stdAddChar (r:ZMod q)):=by
  ext z
  rw [mem_primitiveRoots (NeZero.pos q),mem_image]
  constructor
  · intro hz
    obtain ⟨i,_,hic,hi⟩:=(Complex.isPrimitiveRoot_iff z q (NeZero.ne q)).mp hz
    refine ⟨ZMod.unitOfCoprime i hic,mem_univ _,?_⟩
    rw [ZMod.coe_unitOfCoprime,xcC]
    calc
      _=Complex.exp (2*(Real.pi:ℂ)*Complex.I*((i:ℂ)/q)):=by congr 1; ring
      _=z:=hi
  · rintro ⟨r,_,rfl⟩
    have hc:(r:ZMod q).val.Coprime q:=by
      apply (ZMod.isUnit_iff_coprime _ _).mp
      simpa only [ZMod.natCast_zmod_val] using r.isUnit
    rw [← ZMod.natCast_zmod_val (r:ZMod q),xcC]
    have he:2*(Real.pi:ℂ)*Complex.I*((r:ZMod q).val:ℂ)/q =
        2*(Real.pi:ℂ)*Complex.I*(((r:ZMod q).val:ℂ)/q):=by ring
    rw [he]
    exact Complex.isPrimitiveRoot_exp_of_coprime _ _ (NeZero.ne q) hc
open Classical in
theorem xml (q:ℕ) [NeZero q] :
    ∑ r:(ZMod q)ˣ,ZMod.stdAddChar (r:ZMod q)=(μ q:ℂ):=by
  rw [← xmk q (NeZero.pos q),xjC,
    sum_image]
  exact fun _ _ _ _ h => Units.val_injective (ZMod.injective_stdAddChar h)
open Classical in
theorem xjH {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
    ∑ r:(ZMod q)ˣ,ZMod.stdAddChar ((u:ZMod q)*(r:ZMod q))=(μ q:ℂ):=by
  rw [← xml q]
  simpa only [Units.val_mul] using
    Fintype.sum_bijective (fun r:(ZMod q)ˣ => u*r) (Equiv.mulLeft u).bijective
      (fun r:(ZMod q)ˣ => ZMod.stdAddChar ((u:ZMod q)*(r:ZMod q)))
      (fun r:(ZMod q)ˣ => ZMod.stdAddChar (r:ZMod q)) (fun _ => rfl)
theorem xdX {q:ℕ} [NeZero q] (r:ZMod q) :
    ‖ZMod.stdAddChar r‖ = 1:=by
  rw [ZMod.stdAddChar_apply]
  exact (ZMod.toCircle r).norm_coe
end JD
end OAI

namespace OAI
namespace JD
theorem xbl (s t:ℝ) :
    xaa (s+t)=xaa s*xaa t:=by
  unfold xaa
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem xeK {q:ℕ} [NeZero q] (n:ℕ) :
    ZMod.stdAddChar (n:ZMod q)=xaa ((n:ℝ)/q):=by
  rw [xcC]
  unfold xaa
  congr 1
  push_cast
  ring
theorem xdl {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) (n:ℕ) :
    ZMod.stdAddChar ((u:ZMod q)*(n:ZMod q)) =
      xaa (((u:ZMod q).val:ℝ)*n/q):=by
  conv_lhs => rw [← ZMod.natCast_zmod_val (u:ZMod q),← Nat.cast_mul,xeK]
  push_cast
  rfl
end JD
end OAI

namespace OAI
namespace JD
open Finset MeasureTheory
open Classical in
theorem xdj {w:ℝ → ℝ} {a b X:ℝ}
    (ha:0≤ a) (hab:a≤ b) (hX:0 < X)
    (hws : ∀ t,t≤ a ∨ b < t → w t=0)
    (f:ℕ → ℂ) (hf : ∀ n:ℕ,w (n/X)=0 → f n=0) :
    ∑' n,f n = ∑ n ∈ Ioc ⌊a*X⌋₊ ⌊b*X⌋₊,f n:=by
  apply tsum_eq_sum
  intro n hn
  apply hf n
  apply hws
  by_cases hna:n ≤ ⌊a*X⌋₊
  · left
    exact (div_le_iff₀ hX).mpr ((Nat.le_floor_iff (mul_nonneg ha hX.le)).mp hna)
  · right
    have hnb : ⌊b*X⌋₊ < n:=by
      have hn' : ¬(⌊a*X⌋₊ < n ∧ n ≤ ⌊b*X⌋₊):=by simpa only [mem_Ioc] using hn
      omega
    exact (lt_div_iff₀ hX).mpr ((Nat.floor_lt (mul_nonneg (ha.trans hab) hX.le)).mp hnb)
theorem xdZ {w:ℝ → ℝ} {a b:ℝ}
    (hab:a≤ b) (hws : ∀ t,t≤ a ∨ b < t → w t=0)
    (ξ:ℝ) (ρ:ℝ → ℂ) :
    (∫ t in a..b,xaF w ξ t*ρ t) =
      ∫ t,xaF w ξ t*ρ t:=by
  rw [intervalIntegral.integral_of_le hab]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have h:t≤ a ∨ b < t:=by
    by_cases hta:t≤ a
    · exact Or.inl hta
    · exact Or.inr (lt_of_not_ge (fun htb => ht ⟨lt_of_not_ge hta,htb⟩))
  simp only [xaF,hws t h,Complex.ofReal_zero,zero_mul]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset MeasureTheory
open scoped Topology ArithmeticFunction.Moebius
noncomputable def xaX (B q:ℕ) [NeZero q]
    (u:(ZMod q)ˣ) (ξ X:ℝ) (w:ℝ → ℝ):ℂ:=
  ∑' n:ℕ,(xag B n:ℂ)*(w (n/X):ℂ) *
    xaa (((u:ZMod q).val:ℝ)*n/q+ξ*n/X)
open Classical in
theorem xdA
    (hSD:PI.xar)
    (hSW:PI.xaA)
    (hM:PI.xac) :
    ∃ c:ℕ → ℝ,c 0=xao (1/2) ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K:ℝ,0≤ K ∧ ∀ a b:ℝ,0 < a → a≤ b →
      ∀ᶠ B:ℕ in atTop,∀ X:ℝ,0 < X →
      Real.log X ∈ Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B) →
      ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(15:ℝ) → ∀ u:(ZMod q)ˣ,
      ∀ (w w' : ℝ → ℝ) (M N ξ:ℝ),0≤ M → 0≤ N →
      (∀ t,HasDerivAt w (w' t) t) → Continuous w' →
      (∀ t,|w t| ≤ M) → (∀ t,|w' t| ≤ N) →
      (∀ t,t≤ a ∨ b < t → w t=0) → |ξ| ≤ (B:ℝ)^(14:ℝ) →
      ‖xaX B q u ξ X w -
        (X:ℂ)*((μ q:ℂ)/(q.totient:ℂ)) *
          ∫ s:ℝ,(w s:ℂ)*(xaf c H B (Real.log (s*X)/B):ℂ) *
            xaa (ξ*s)‖ ≤
        (K*b*(2*M+(N+2*Real.pi*M)*(b - a)))*X*(B:ℝ)^(-50:ℝ):=by
  obtain ⟨c,hc,hcpos,H,K,hK,hbound⟩:=xgA hSD hSW hM
  refine ⟨c,hc,hcpos,H,K,hK,?_⟩
  intro a b ha hab
  filter_upwards [hbound,xco ha] with B hboundB hwindow
  intro X hX hlogX q _ hq u w w' M N ξ hM0 hN hw hw' hwbound hw'bound hsupport hξ
  obtain ⟨haX,hloga⟩:=hwindow X hX hlogX.1
  have htest:=hboundB a b X ha hab hX haX hloga q hq
    (fun r => ZMod.stdAddChar ((u:ZMod q)*r))
    (fun r => (xdX _).le) w w' M N ξ hM0 hN hw hw' hwbound hw'bound hξ
  rw [xjH u] at htest
  have hsum:=xdj ha.le hab hX hsupport
    (fun n => ZMod.stdAddChar ((u:ZMod q)*(n:ZMod q)) *
      (xaR w ξ X n*(xag B n:ℂ)))
    (fun n hn => by simp only [xaR,xaF,hn,
      Complex.ofReal_zero,zero_mul,mul_zero])
  rw [← hsum,xdZ hab hsupport] at htest
  have heq:(∑' n:ℕ,ZMod.stdAddChar ((u:ZMod q)*(n:ZMod q)) *
      (xaR w ξ X n*(xag B n:ℂ))) =
      xaX B q u ξ X w:=by
    unfold xaX
    apply tsum_congr
    intro n
    rw [xaR,xaF,xdl,xbl]
    have ht:ξ*((n:ℝ)/X) = ξ*n/X:=by ring
    rw [ht]
    ring
  rw [heq] at htest
  have hint:(∫ s:ℝ,xaF w ξ s *
      (xaf c H B (Real.log (s*X)/B):ℂ)) =
      ∫ s:ℝ,(w s:ℂ)*(xaf c H B (Real.log (s*X)/B):ℂ) *
        xaa (ξ*s):=by
    apply integral_congr_ae
    exact Eventually.of_forall (fun s => by unfold xaF; ring)
  rw [hint] at htest
  exact htest
end JD
end OAI

namespace OAI
namespace JD
open Finset ArithmeticFunction
namespace PI
end PI
theorem xkw (E:Finset ℕ) (n:ℕ) :
    |xam E (1/2) n| ≤ 1:=by
  simp only [xam,xat,coe_mk]
  split_ifs <;> first
    | exact (abs_of_nonneg (by positivity)).trans_le
        (pow_le_one₀ (by norm_num) (by norm_num))
    | norm_num
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xbZ (B Y:ℕ) (θ:ℝ):ℂ:=
  ∑ n ∈ Icc 1 Y,(xag B n:ℂ)*xaa ((n:ℝ)*θ)
theorem xfY (B Y:ℕ) (θ:ℝ) :
    xbZ B Y θ=(xap B:ℂ)*
      ∑ n ∈ Icc 1 Y,
        (xam (Nat.primesLE (xab B)) (1/2) n:ℂ)*
          xaa ((n:ℝ)*θ):=by
  simp only [xbZ,xag,Complex.ofReal_mul,mul_sum]
  apply sum_congr rfl
  intro n _
  ring
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
theorem xgk {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ B:ℕ in atTop,xap B≤(B:ℝ)^(1/2+ε):=by
  have hsmall : ∀ᶠ B:ℕ in atTop,
      (1000:ℝ)^(1/2:ℝ)*(Real.log B)^(1/2:ℝ)/(B:ℝ)^ε≤1:=by
    have hh:=((xbB (1/2) hε).const_mul
      ((1000:ℝ)^(1/2:ℝ))).comp tendsto_natCast_atTop_atTop
    have hz:(1000:ℝ)^(1/2:ℝ)*0=0:=mul_zero _
    rw [hz] at hh
    filter_upwards [hh.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1))] with B hB
    simpa only [Function.comp_def,mul_div_assoc] using hB
  filter_upwards [hsmall,eventually_gt_atTop 1] with B hsmallB hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hl:0 < Real.log (xab B):=by
    simp only [xab,Nat.cast_pow,Real.log_pow]
    exact mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hB))
  have hr:xaj B=(B:ℝ)/Real.log (xab B):=by
    simp [xaj,xab,Nat.cast_pow,Real.log_pow]
  have hlog:Real.log (xab B)^(1/2:ℝ)≤(B:ℝ)^ε:=by
    simp only [xab,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    rw [Real.mul_rpow (by norm_num:(0:ℝ)≤1000) (Real.log_natCast_nonneg B)]
    exact (div_le_one (Real.rpow_pos_of_pos hB0 ε)).mp hsmallB
  have hid:xap B =
      (B:ℝ)^(1/2:ℝ)*Real.log (xab B)^(1/2:ℝ):=by
    unfold xap
    rw [hr,Real.div_rpow hB0.le hl.le]
    have he:Real.log (xab B)/Real.log (xab B)^(1/2:ℝ) =
        Real.log (xab B)^(1/2:ℝ):=by
      calc
        _=Real.log (xab B)^(1:ℝ)/Real.log (xab B)^(1/2:ℝ):=by
          rw [Real.rpow_one]
        _ = _:=by rw [← Real.rpow_sub hl]; norm_num
    calc
      _=(B:ℝ)^(1/2:ℝ)*
          (Real.log (xab B)/Real.log (xab B)^(1/2:ℝ)):=by ring
      _ = _:=by rw [he]
  rw [hid,Real.rpow_add hB0]
  exact mul_le_mul_of_nonneg_left hlog (by positivity)
end JD
end OAI

namespace OAI
namespace JD
def xbf (θ Q δ:ℝ):Prop:=
  ∃ r:ℚ,(r.den:ℝ)≤ Q ∧ |θ-(r:ℝ)| ≤ δ
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
theorem xjR {r s:ℚ} (hrs:r ≠ s) :
    1/((r.den:ℝ)*s.den) ≤ |(r:ℝ)-s|:=by
  have hr:(0:ℝ) < r.den:=by exact_mod_cast r.pos
  have hs:(0:ℝ) < s.den:=by exact_mod_cast s.pos
  have hd:(0:ℝ) < (r.den:ℝ)*s.den:=mul_pos hr hs
  have hrs' : (r:ℝ) ≠ s:=by exact_mod_cast hrs
  let z:ℤ:=r.num*s.den-s.num*r.den
  have he:(z:ℝ)=((r:ℝ)-s)*((r.den:ℝ)*s.den):=by
    dsimp [z]
    push_cast
    rw [Rat.cast_def,Rat.cast_def]
    field_simp
  have hz:z ≠ 0:=by
    intro h
    have:((r:ℝ)-s)*((r.den:ℝ)*s.den)=0:=by rw [← he,h]; simp
    exact (mul_ne_zero (sub_ne_zero.mpr hrs') hd.ne') this
  have h1:(1:ℝ) ≤ |(z:ℝ)|:=by exact_mod_cast (Int.one_le_abs hz)
  apply (div_le_iff₀ hd).mpr
  calc
    1 ≤ |(z:ℝ)|:=h1
    _ = |(r:ℝ)-s| *((r.den:ℝ)*s.den):=by rw [he,abs_mul,abs_of_pos hd]
theorem xjM {θ Q δ:ℝ} (_hQ:0 < Q) (hδ:2*δ < 1/Q^2)
    {r s:ℚ} (hr:(r.den:ℝ)≤ Q) (hs:(s.den:ℝ)≤ Q)
    (hθr : |θ-(r:ℝ)| ≤ δ) (hθs : |θ-(s:ℝ)| ≤ δ):r=s:=by
  by_contra hne
  have hr0:(0:ℝ) < r.den:=by exact_mod_cast r.pos
  have hs0:(0:ℝ) < s.den:=by exact_mod_cast s.pos
  have hprod:(r.den:ℝ)*s.den≤ Q^2:=by nlinarith
  have hlow:1/Q^2 ≤ |(r:ℝ)-s|:=
    (one_div_le_one_div_of_le (mul_pos hr0 hs0) hprod).trans (xjR hne)
  have hupp : |(r:ℝ)-s| ≤ 2*δ:=by
    calc
      _ ≤ |(r:ℝ)-θ|+|θ-(s:ℝ)|:=abs_sub_le _ _ _
      _ ≤ δ+δ:=add_le_add (by simpa only [abs_sub_comm] using hθr) hθs
      _ = _:=by ring
  linarith
theorem xig :
    ∀ᶠ B:ℕ in atTop,∀ X:ℝ,0 < X → (9/10:ℝ)*B≤ Real.log X →
      2*((B:ℝ)^13/X) < 1/((B:ℝ)^12)^2:=by
  have hl:=(isLittleO_pow_exp_pos_mul_atTop 37
    (by norm_num:(0:ℝ) < 9/10)).def (by norm_num:(0:ℝ) < 1/3)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hl,eventually_ge_atTop 1]
    with B hsmall hB
  intro X hX hlog
  have hB0:(0:ℝ) < B:=by exact_mod_cast (show 0 < B by omega)
  have hexp:Real.exp ((9/10:ℝ)*B)≤ X:=by
    simpa only [Real.exp_log hX] using Real.exp_le_exp.mpr hlog
  have hsmall' : (B:ℝ)^37≤(1/3:ℝ)*Real.exp ((9/10:ℝ)*B):=by
    simpa only [Real.norm_eq_abs,abs_of_pos (pow_pos hB0 _),
      abs_of_pos (Real.exp_pos _)] using hsmall
  have hlarge:2*(B:ℝ)^37 < X:=by
    have he:=Real.exp_pos ((9/10:ℝ)*B)
    linarith
  rw [← mul_div_assoc]
  apply (div_lt_div_iff₀ hX (sq_pos_of_pos (pow_pos hB0 12))).mpr
  convert! hlarge using 1 <;> ring
theorem xid :
    ∀ᶠ B:ℕ in atTop,∀ X:ℝ,0 < X → (9/10:ℝ)*B≤ Real.log X →
      ∀ (θ:ℝ) (r s:ℚ),(r.den:ℝ)≤(B:ℝ)^12 →
      (s.den:ℝ)≤(B:ℝ)^12 → |θ-(r:ℝ)| ≤ (B:ℝ)^13/X →
      |θ-(s:ℝ)| ≤ (B:ℝ)^13/X → r=s:=by
  filter_upwards [xig,eventually_ge_atTop 1] with B hsep hB
  intro X hX hlog θ r s hr hs hθr hθs
  have hB0:(0:ℝ) < B:=by exact_mod_cast (show 0 < B by omega)
  exact xjM (pow_pos hB0 12) (hsep X hX hlog) hr hs hθr hθs
end JD
end OAI

namespace OAI
namespace JD
open Finset MeasureTheory
theorem xgE (c:ℕ → ℂ) (φ φ' : ℝ → ℂ)
    {a b D M N:ℝ} (ha:0≤ a) (hab:a≤ b)
    (_hD:0≤ D) (hM:0≤ M) (hN:0≤ N)
    (hφ : ∀ t ∈ Set.Icc a b,HasDerivAt φ (φ' t) t)
    (hφ' : ContinuousOn φ' (Set.Icc a b))
    (hvalue : ∀ t ∈ Set.Icc a b,‖φ t‖ ≤ M)
    (hderiv : ∀ t ∈ Set.Icc a b,‖φ' t‖ ≤ N)
    (hpartial : ∀ t ∈ Set.Icc a b,‖∑ n ∈ Icc 0 ⌊t⌋₊,c n‖ ≤ D) :
    ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,φ n*c n‖ ≤ D*(2*M+N*(b-a)):=by
  have hd:ContinuousOn (deriv φ) (Set.Icc a b):=
    hφ'.congr (fun t ht => (hφ t ht).deriv)
  have he:=sum_mul_eq_sub_sub_integral_mul (c:=c) ha hab
    (fun t ht => (hφ t ht).differentiableAt) hd.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab] at he
  have hint : ‖∫ t in a..b,deriv φ t*(∑ n ∈ Icc 0 ⌊t⌋₊,c n)‖ ≤ N*D*(b-a):=by
    have hh:=intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=a) (b:=b) (f:=fun t => deriv φ t*(∑ n ∈ Icc 0 ⌊t⌋₊,c n))
      (C:=N*D) (fun t ht => by
        have ht' : t ∈ Set.Icc a b:=Set.uIcc_of_le hab ▸ Set.uIoc_subset_uIcc ht
        rw [(hφ t ht').deriv,norm_mul]
        exact mul_le_mul (hderiv t ht') (hpartial t ht') (norm_nonneg _) hN)
    simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hh
  have hend (t:ℝ) (ht:t ∈ Set.Icc a b) :
      ‖φ t*(∑ n ∈ Icc 0 ⌊t⌋₊,c n)‖ ≤ M*D:=by
    rw [norm_mul]
    exact mul_le_mul (hvalue t ht) (hpartial t ht) (norm_nonneg _) hM
  rw [he]
  calc
    _ ≤ ‖φ b*(∑ n ∈ Icc 0 ⌊b⌋₊,c n)‖ +
        ‖φ a*(∑ n ∈ Icc 0 ⌊a⌋₊,c n)‖ +
        ‖∫ t in a..b,deriv φ t*(∑ n ∈ Icc 0 ⌊t⌋₊,c n)‖:=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _≤ M*D+M*D+N*D*(b-a):=
      add_le_add (add_le_add (hend b ⟨hab,le_rfl⟩) (hend a ⟨le_rfl,hab⟩)) hint
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
theorem xin {a b:ℝ} (ha:0 < a) :
    ∀ᶠ B:ℕ in atTop,∀ X:ℝ,0 < X →
      (9/10:ℝ)*B≤ Real.log X →
      (B:ℝ)^12≤ X ∧ ∀ t ∈ Set.Icc (a*X) (b*X),
        2 ≤ ⌊t⌋₊ ∧ (B:ℝ)/2≤ Real.log (⌊t⌋₊ : ℝ) ∧
          X≤(⌊t⌋₊ : ℝ)*(B:ℝ)^2 ∧ (⌊t⌋₊ : ℝ)≤ b*X:=by
  have hpoly : ∀ᶠ B:ℕ in atTop,(B:ℝ)^12≤ Real.exp ((9/10:ℝ)*B):=by
    have hh:=(isLittleO_pow_exp_pos_mul_atTop 12
      (by norm_num:(0:ℝ) < 9/10)).def (by norm_num:(0:ℝ) < 1)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hh] with B hB
    simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg B:(0:ℝ)≤ B) 12),
      abs_of_pos (Real.exp_pos _),one_mul] using hB
  have hlog : ∀ᶠ B:ℕ in atTop,-Real.log (a/2)≤(2/5:ℝ)*B:=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:(0:ℝ) < 2/5)).eventually_ge_atTop _
  have hpow : ∀ᶠ B:ℕ in atTop,2/a≤(B:ℝ)^2:=
    ((tendsto_pow_atTop (by decide:(2:ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hpoly,hlog,hpow,xco ha] with B hp hl hB hw
  intro X hX hlogX
  have hexp:Real.exp ((9/10:ℝ)*B)≤ X:=by
    simpa only [Real.exp_log hX] using Real.exp_le_exp.mpr hlogX
  refine ⟨hp.trans hexp,?_⟩
  intro t ht
  have hlarge:9≤ a*X:=(hw X hX hlogX).1
  have ht0:0≤ t:=by linarith [ht.1]
  have hfloor:t/2≤(⌊t⌋₊ : ℝ):=by
    have hh:=Nat.lt_floor_add_one t
    linarith [ht.1]
  have hlow:a/2*X≤(⌊t⌋₊ : ℝ):=by linarith [ht.1]
  have hfloor0:0 < (⌊t⌋₊ : ℝ):=(mul_pos (half_pos ha) hX).trans_le hlow
  refine ⟨(Nat.le_floor_iff ht0).mpr (by norm_num; linarith [ht.1]),?_,?_,
    (Nat.floor_le ht0).trans ht.2⟩
  · have hh:=Real.log_le_log (mul_pos (half_pos ha) hX) hlow
    rw [Real.log_mul (half_pos ha).ne' hX.ne'] at hh
    linarith
  · have hscale:1≤ a/2*(B:ℝ)^2:=by
      have hh:=mul_le_mul_of_nonneg_left hB (half_pos ha).le
      have he:a/2*(2/a)=1:=by field_simp
      rwa [he] at hh
    calc
      X=X*1:=(mul_one _).symm
      _≤ X*(a/2*(B:ℝ)^2):=mul_le_mul_of_nonneg_left hscale hX.le
      _=(a/2*X)*(B:ℝ)^2:=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right hlow (sq_nonneg _)
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xaq (B:ℕ) (X θ:ℝ) (w:ℝ → ℝ):ℂ:=
  ∑' n:ℕ,(xag B n:ℂ)*(w (n/X):ℂ)*xaa ((n:ℝ)*θ)
theorem xgx (B Y:ℕ) (θ:ℝ) :
    (∑ n ∈ Icc 0 Y,(xag B n:ℂ)*xaa ((n:ℝ)*θ)) =
      xbZ B Y θ:=by
  unfold xbZ
  symm
  apply sum_subset (by intro n hn; simp only [mem_Icc] at *; omega)
  intro n hn hnot
  have hn0:n=0:=by simp only [mem_Icc] at *; omega
  subst n
  simp [xag]
end JD
end OAI

namespace OAI
namespace JD
noncomputable def xbi (B j:ℕ) (X:ℝ):Set ℝ:=
  {θ | θ ∈ Set.Ioc 0 1 ∧ ¬ xbf (-(j:ℝ)*θ) ((B:ℝ)^12) ((B:ℝ)^13/X)}
theorem xik (Q δ:ℝ):MeasurableSet {θ | xbf θ Q δ}:=by
  have he : {θ | xbf θ Q δ} =
      ⋃ r:ℚ,{θ:ℝ | (r.den:ℝ)≤ Q ∧ |θ-(r:ℝ)| ≤ δ}:=by
    ext θ
    simp [xbf]
  rw [he]
  apply MeasurableSet.iUnion
  intro r
  by_cases hr:(r.den:ℝ)≤ Q
  · simp only [hr,true_and]
    exact isClosed_le (continuous_id.sub continuous_const).abs continuous_const |>.measurableSet
  · simp only [hr,false_and,Set.ofPred_false]
    exact MeasurableSet.empty
theorem xdS (B j:ℕ) (X:ℝ):MeasurableSet (xbi B j X):=by
  exact measurableSet_Ioc.inter
    (((xik ((B:ℝ)^12) ((B:ℝ)^13/X)).preimage
      (continuous_const.mul continuous_id).measurable).compl)
theorem xdT (B j:ℕ) (X:ℝ):xbi B j X ⊆ Set.Ioc 0 1:=
  fun _ h => h.1
end JD
end OAI

namespace OAI
namespace JD
open Filter MeasureTheory Set Function
open scoped Topology
noncomputable def xbc (B j:ℕ) (X:ℝ):Set ℝ:=
  {θ | θ ∈ Ioc 0 1 ∧ xbf (-(j:ℝ)*θ) ((B:ℝ)^12) ((B:ℝ)^13/X)}
noncomputable def xaM (B j:ℕ) (X:ℝ) (r:ℚ):Set ℝ:=
  {θ | θ ∈ Ioc 0 1 ∧ (r.den:ℝ)≤(B:ℝ)^12 ∧
    |-(j:ℝ)*θ-(r:ℝ)| ≤ (B:ℝ)^13/X}
theorem xib (B j:ℕ) (X:ℝ) :
    xbc B j X = ⋃ r:ℚ,xaM B j X r:=by
  ext θ
  simp only [xbc,xaM,mem_ofPred_eq,mem_iUnion,xbf]
  aesop
theorem xcW (B j:ℕ) (X:ℝ) (r:ℚ) :
    MeasurableSet (xaM B j X r):=by
  by_cases hr:(r.den:ℝ)≤(B:ℝ)^12
  · have hs:MeasurableSet {θ:ℝ | |-(j:ℝ)*θ-(r:ℝ)| ≤ (B:ℝ)^13/X}:=
      (isClosed_le ((continuous_const.mul continuous_id).sub continuous_const).abs
        continuous_const).measurableSet
    convert! (measurableSet_Ioc (a:=(0:ℝ)) (b:=1)).inter hs using 1
    ext θ
    simp [xaM,hr]
  · simp [xaM,hr]
theorem xic (B j:ℕ) (X:ℝ) :
    MeasurableSet (xbc B j X):=by
  rw [xib]
  exact MeasurableSet.iUnion (xcW B j X)
theorem xij (B j:ℕ) (X:ℝ) :
    xbc B j X ∪ xbi B j X=Ioc 0 1:=by
  ext θ
  simp only [xbc,xbi,mem_union,mem_ofPred_eq]
  tauto
theorem xih (B j:ℕ) (X:ℝ) :
    Disjoint (xbc B j X) (xbi B j X):=by
  rw [disjoint_left]
  intro θ hmaj hmin
  exact hmin.2 hmaj.2
theorem xii (B j:ℕ) (X:ℝ) {F:ℝ → ℂ} (hF:Continuous F) :
    (∫ θ in (0:ℝ)..1,F θ) =
      (∫ θ in xbc B j X,F θ)+(∫ θ in xbi B j X,F θ):=by
  have hI:IntegrableOn F (Ioc 0 1):=(hF.intervalIntegrable 0 1).1
  rw [intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1)]
  rw [← xij B j X]
  exact setIntegral_union (xih B j X) (xdS B j X)
    (hI.mono_set (fun _ h => h.1)) (hI.mono_set (xdT B j X))
theorem xjK :
    ∀ᶠ B:ℕ in atTop,∀ X:ℝ,0 < X → (9/10:ℝ)*B≤ Real.log X → ∀ j:ℕ,
      Pairwise (Disjoint on (xaM B j X)):=by
  filter_upwards [xid] with B hB
  intro X hX hlog j r s hrs
  change Disjoint (xaM B j X r) (xaM B j X s)
  rw [disjoint_left]
  intro θ hr hs
  exact hrs (hB X hX hlog (-(j:ℝ)*θ) r s hr.2.1 hs.2.1 hr.2.2 hs.2.2)
end JD
end OAI

namespace OAI
namespace JD
open Filter MeasureTheory Set Function
open scoped Topology
noncomputable def xaK (B j:ℕ) (X:ℝ) (Q:ℕ):Set ℝ:=
  ⋃ r:ℚ,if r.den≤ Q then xaM B j X r else ∅
noncomputable def xbs (B j:ℕ) (X:ℝ) (Q:ℕ):Set ℝ:=
  xbc B j X \ xaK B j X Q
theorem xlo (B j:ℕ) (X:ℝ) (Q:ℕ) :
    MeasurableSet (xaK B j X Q):=by
  apply MeasurableSet.iUnion
  intro r
  split_ifs
  · exact xcW B j X r
  · exact MeasurableSet.empty
theorem xdP (B j:ℕ) (X:ℝ) (Q:ℕ) :
    MeasurableSet (xbs B j X Q):=
  (xic B j X).diff (xlo B j X Q)
theorem xev (B j:ℕ) (X:ℝ) (Q:ℕ) :
    xaK B j X Q ⊆ xbc B j X:=by
  intro x hx
  obtain ⟨r,hr⟩:=mem_iUnion.mp hx
  split_ifs at hr with hq
  · exact ⟨hr.1,r,hr.2.1,hr.2.2⟩
  · exact hr.elim
theorem xhR {B j Q:ℕ} {X x:ℝ}
    (hx:x ∈ xbs B j X Q) :
    ∃ r:ℚ,Q < r.den ∧ (r.den:ℝ)≤(B:ℝ)^12 ∧
      |-(j:ℝ)*x-(r:ℝ)| ≤ (B:ℝ)^13/X:=by
  obtain ⟨r,hr,hnear⟩:=hx.1.2
  refine ⟨r,?_,hr,hnear⟩
  by_contra h
  have hq:r.den≤ Q:=le_of_not_gt h
  apply hx.2
  apply mem_iUnion.mpr
  exact ⟨r,by rw [if_pos hq]; exact ⟨hx.1.1,hr,hnear⟩⟩
theorem xif (B j Q:ℕ) (X:ℝ)
    {F:ℝ → ℂ} (hF:Continuous F) :
    (∫ x in xbc B j X,F x) =
      (∫ x in xaK B j X Q,F x)+
        (∫ x in xbs B j X Q,F x):=by
  have hI:IntegrableOn F (xbc B j X):=
    (hF.intervalIntegrable 0 1).1.mono_set (fun _ hx => hx.1)
  have hsmall:=xev B j X Q
  have heq:xbc B j X =
      xaK B j X Q ∪ xbs B j X Q:=by
    exact (union_sdiff_cancel hsmall).symm
  rw [heq]
  apply setIntegral_union
  · exact disjoint_sdiff_right
  · exact xdP B j X Q
  · exact hI.mono_set hsmall
  · exact hI.mono_set sdiff_subset
end JD
end OAI

namespace OAI
namespace JD
open Finset
open scoped ComplexConjugate
theorem xeL {q:ℕ} [NeZero q] (r:ZMod q) :
    conj (ZMod.stdAddChar r)=ZMod.stdAddChar (-r):=by
  rw [← Complex.inv_eq_conj (xdX r),AddChar.map_neg_eq_inv]
end JD
end OAI

namespace OAI
namespace JD
open Finset
open scoped ArithmeticFunction.Moebius
theorem coprime_residue_count (q:ℕ) [NeZero q] :
    (∑ h:ZMod q,if h.val.Coprime q then (1:ℝ) else 0)=q.totient:=by
  classical
  have hc:=Fintype.card_congr (ZMod.unitsEquivCoprime (n:=q))
  rw [ZMod.card_units_eq_totient] at hc
  simp only [Fintype.card_subtype] at hc
  calc
    _=((univ.filter (fun h:ZMod q => h.val.Coprime q)).card:ℝ):=by
      rw [← sum_filter]
      simp
    _=q.totient:=by exact_mod_cast hc.symm
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xdm (q:ℕ) [NeZero q] (r:Fin q) :
    (ZMod.finEquiv q r).val=r.val:=by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q => rfl
noncomputable def xba (j q:ℕ) [NeZero (j*q)] :
    Fin j × Fin q ≃ ZMod (j*q):=
  finProdFinEquiv.trans (ZMod.finEquiv (j*q)).toEquiv
theorem xds {j q:ℕ} [NeZero (j*q)] (t:Fin j) (r:Fin q) :
    (xba j q (t,r)).val=r.val+q*t.val:=by
  exact xdm (j*q) (finProdFinEquiv (t,r))
theorem xcE {j q:ℕ} [NeZero (j*q)] (t:Fin j) (r:Fin q) :
    (xba j q (t,r)).val.Coprime q ↔ r.val.Coprime q:=by
  rw [xds,← ZMod.coprime_mod_iff_coprime]
  simp [Nat.add_mod,Nat.mod_eq_of_lt r.isLt]
theorem xjV (j q:ℕ) [NeZero j] [NeZero q] [NeZero (j*q)] :
    (∑ h:ZMod (j*q),if h.val.Coprime q then (1:ℝ) else 0)=(j:ℝ)*q.totient:=by
  classical
  have hqcount:(∑ r:Fin q,if r.val.Coprime q then (1:ℝ) else 0)=q.totient:=by
    rw [← coprime_residue_count q]
    apply Fintype.sum_equiv (ZMod.finEquiv q).toEquiv
    intro r
    change (if r.val.Coprime q then (1:ℝ) else 0) =
      if (ZMod.finEquiv q r).val.Coprime q then 1 else 0
    rw [xdm]
  calc
    _ = ∑ x:Fin j × Fin q,if x.2.val.Coprime q then (1:ℝ) else 0:=by
      symm
      apply Fintype.sum_equiv (xba j q)
      rintro ⟨t,r⟩
      simp only [xcE t r]
    _ = _:=by simp only [Fintype.sum_prod_type,hqcount,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
theorem xdr {j q:ℕ} [NeZero j] [NeZero q] [NeZero (j*q)]
    (t:Fin j) (r:Fin q) :
    ((xba j q (t,r)).val:ℝ)/(j*q:ℕ) =
      ((r.val:ℝ)/q+t.val)/j:=by
  have hj:(j:ℝ) ≠ 0:=by exact_mod_cast NeZero.ne j
  have hq:(q:ℝ) ≠ 0:=by exact_mod_cast NeZero.ne q
  rw [xds]
  push_cast
  field_simp
end JD
end OAI

namespace OAI
namespace JD
theorem xhQ {q:ℕ} (n:ℤ) (hn:n.natAbs.Coprime q) :
    IsUnit (n:ZMod q):=by
  have hunit:=(ZMod.unitOfCoprime n.natAbs hn).isUnit
  rw [ZMod.coe_unitOfCoprime] at hunit
  by_cases hsign:0≤ n
  · have he:(n.natAbs:ZMod q)=(n:ZMod q):=by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg hsign]
    rwa [he] at hunit
  · have he:(n.natAbs:ZMod q) = -(n:ZMod q):=by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hsign),Int.cast_neg]
    rw [he] at hunit
    simpa only [neg_neg] using hunit.neg
theorem xeh (r:ℚ) :
    let:NeZero r.den:=⟨r.pos.ne'⟩
    ∃ (u:(ZMod r.den)ˣ) (k:ℤ),
      (r:ℝ)=((u:ZMod r.den).val:ℝ)/r.den+k:=by
  let:NeZero r.den:=⟨r.pos.ne'⟩
  obtain ⟨u,hu⟩:=xhQ r.num r.reduced
  have he:(((u:ZMod r.den).val:ℕ):ZMod r.den)=(r.num:ZMod r.den):=by
    rw [ZMod.natCast_zmod_val,hu]
  have hd:(r.den:ℤ) ∣ r.num-((u:ZMod r.den).val:ℤ):=by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
    simpa only [Int.cast_natCast] using he
  obtain ⟨k,hk⟩:=hd
  refine ⟨u,k,?_⟩
  have hr:(r.den:ℝ) ≠ 0:=by exact_mod_cast r.pos.ne'
  have hk' : (r.num:ℝ)-((u:ZMod r.den).val:ℝ)=(r.den:ℝ)*k:=by
    exact_mod_cast hk
  rw [Rat.cast_def]
  apply (div_eq_iff hr).mpr
  field_simp
  nlinarith
theorem xmH {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
    (((u:ZMod q).val:ℚ)/q).den=q:=by
  have hq:(0:ℤ) < q:=by exact_mod_cast NeZero.pos q
  have hc:(((u:ZMod q).val:ℤ).natAbs).Coprime ((q:ℤ).natAbs):=by
    simpa only [Int.natAbs_natCast] using ZMod.val_coe_unit_coprime u
  have h:=Rat.den_div_eq_of_coprime hq hc
  apply Int.ofNat_inj.mp
  simpa only [Int.cast_natCast] using h
theorem xmF {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) (k:ℤ) :
    ((((u:ZMod q).val:ℚ)/q)+(k:ℚ)).den=q:=by
  rw [Rat.add_intCast_den,xmH]
theorem xmG {q:ℕ} [NeZero q]
    (u v:(ZMod q)ˣ) (k l:ℤ)
    (he:((u:ZMod q).val:ℝ)/q+k=((v:ZMod q).val:ℝ)/q+l) :
    u=v ∧ k=l:=by
  have hq:(0:ℝ) < q:=by exact_mod_cast NeZero.pos q
  have hu:0≤((u:ZMod q).val:ℝ)/q:=by positivity
  have hv:0≤((v:ZMod q).val:ℝ)/q:=by positivity
  have hu1:((u:ZMod q).val:ℝ)/q < 1:=
    (div_lt_one hq).mpr (by exact_mod_cast ZMod.val_lt (u:ZMod q))
  have hv1:((v:ZMod q).val:ℝ)/q < 1:=
    (div_lt_one hq).mpr (by exact_mod_cast ZMod.val_lt (v:ZMod q))
  have hkl:k < l+1:=by
    exact_mod_cast (show (k:ℝ) < (l:ℝ)+1 by linarith)
  have hlk:l < k+1:=by
    exact_mod_cast (show (l:ℝ) < (k:ℝ)+1 by linarith)
  have hkeq:k=l:=by omega
  refine ⟨?_,hkeq⟩
  apply Units.val_injective
  apply ZMod.val_injective
  have he' : ((u:ZMod q).val:ℝ)/q=((v:ZMod q).val:ℝ)/q:=by
    rw [hkeq] at he
    linarith
  have hv':=(div_left_inj' hq.ne').mp he'
  exact_mod_cast hv'
end JD
end OAI

namespace OAI
namespace JD
abbrev xcj:=Σ q:ℕ+,(ZMod (q:ℕ))ˣ × ℤ
noncomputable def xbv (d:xcj):ℚ:=
  (((d.2.1:ZMod (d.1:ℕ)).val:ℚ)/(d.1:ℕ))+(d.2.2:ℚ)
theorem xcX (d:xcj) :
    (xbv d).den=(d.1:ℕ):=
  xmF d.2.1 d.2.2
theorem xjX:Function.Injective xbv:=by
  rintro ⟨q,⟨u,k⟩⟩ ⟨q',⟨v,l⟩⟩ he
  have hq:q=q':=by
    apply Subtype.ext
    have h:=congrArg Rat.den he
    rw [xcX,xcX] at h
    exact h
  subst q'
  have he' : ((u:ZMod (q:ℕ)).val:ℝ)/(q:ℕ)+k =
      ((v:ZMod (q:ℕ)).val:ℝ)/(q:ℕ)+l:=by
    have h:=congrArg (fun r:ℚ => (r:ℝ)) he
    simpa only [xbv,Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast] using h
  obtain ⟨hu,hk⟩:=xmG u v k l he'
  subst v
  subst l
  rfl
theorem xjY:Function.Surjective xbv:=by
  intro r
  obtain ⟨u,k,he⟩:=xeh r
  refine ⟨⟨⟨r.den,r.pos⟩,⟨u,k⟩⟩,?_⟩
  change (((u:ZMod r.den).val:ℚ)/r.den)+(k:ℚ)=r
  apply (Rat.cast_injective (α:=ℝ))
  simpa only [xbv,Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast]
    using he.symm
noncomputable def xej:xcj ≃ ℚ:=
  Equiv.ofBijective xbv
    ⟨xjX,xjY⟩
end JD
end OAI

namespace OAI
namespace JD
abbrev xdo (j:ℕ):=
  Σ q:ℕ+,(ZMod (q:ℕ))ˣ × (Fin j × ℤ)
noncomputable def xbh (j:ℕ) [NeZero j] :
    xdo j ≃ ℚ:=
  (Equiv.sigmaCongrRight (fun q:ℕ+ =>
    Equiv.prodCongr (Equiv.refl (ZMod (q:ℕ))ˣ)
      ((Equiv.prodComm (Fin j) ℤ).trans
        ((Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl (Fin j))).trans
          (Int.divModEquiv j).symm)))).trans
    (xej.trans (Equiv.neg ℚ))
theorem xdQ (j:ℕ) [NeZero j] (d:xdo j) :
    (xbh j d).den=(d.1:ℕ):=by
  change (-xbv _).den = _
  rw [Rat.neg_den,xcX]
  rfl
theorem xhV (j:ℕ) [NeZero j] (q:ℕ+)
    (u:(ZMod (q:ℕ))ˣ) (t:Fin j) (k:ℤ) :
    (xbh j ⟨q,u,t,k⟩ : ℝ) =
      -(j:ℝ)*((((u:ZMod (q:ℕ)).val:ℝ)/(q:ℕ)+t.val)/j-k):=by
  simp only [xbh,Equiv.trans_apply,Equiv.sigmaCongrRight_apply,
    Equiv.prodCongr_apply,Prod.map_apply,Equiv.prodComm_apply,Prod.swap_prod_mk,
    Equiv.refl_apply,Int.divModEquiv_symm_apply,Equiv.neg_apply]
  have hv (d:xcj):xej d=xbv d:=rfl
  simp only [hv,xbv]
  push_cast
  have hj:(j:ℝ) ≠ 0:=by exact_mod_cast NeZero.ne j
  field_simp
  ring
end JD
end OAI

namespace OAI
namespace JD
open Finset MeasureTheory
open scoped ComplexConjugate
theorem xbM (t:ℝ):conj (xaa t)=xaa (-t):=by
  unfold xaa
  rw [← Complex.exp_conj]
  congr 1
  push_cast
  simp only [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
  ring
theorem xhJ (k:ℤ) :
    (∫ θ in (0:ℝ)..1,xaa ((k:ℝ)*θ))=if k=0 then 1 else 0:=by
  by_cases hk:k=0
  · simp [hk,xaa]
  · have hc:(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I) ≠ 0:=by
      exact mul_ne_zero (by exact_mod_cast hk)
        (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    have he:(fun θ:ℝ => xaa ((k:ℝ)*θ)) =
        (fun θ:ℝ => Complex.exp ((k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*θ)):=by
      funext θ
      unfold xaa
      congr 1
      push_cast
      ring
    rw [he,integral_exp_mul_complex hc]
    simp [hk,Complex.exp_int_mul_two_pi_mul_I]
noncomputable def xaJ (s:Finset ℕ) (c:ℕ → ℂ) (θ:ℝ):ℂ:=
  ∑ n ∈ s,c n*xaa ((n:ℝ)*θ)
theorem xhn (s:Finset ℕ) (c:ℕ → ℂ) :
    Continuous (xaJ s c):=by
  apply continuous_finsetSum
  intro n _
  exact continuous_const.mul (xbQ.comp (continuous_const.mul continuous_id))
theorem xhK (n m:ℕ) (c d:ℂ) :
    (∫ θ in (0:ℝ)..1,
      (c*xaa ((n:ℝ)*θ))*conj (d*xaa ((m:ℝ)*θ))) =
      if n = m then c*conj d else 0:=by
  have he:(fun θ:ℝ => (c*xaa ((n:ℝ)*θ))*
      conj (d*xaa ((m:ℝ)*θ))) =
      (fun θ:ℝ => (c*conj d)*xaa (((n:ℤ)-m:ℤ)*θ)):=by
    funext θ
    rw [map_mul,xbM]
    have hp:xaa (((n:ℤ)-m:ℤ)*θ) =
        xaa ((n:ℝ)*θ)*xaa (-((m:ℝ)*θ)):=by
      rw [← xbl]
      congr 1
      push_cast
      ring
    rw [hp]
    ring
  rw [he,intervalIntegral.integral_const_mul,xhJ]
  by_cases h:n = m
  · simp [h]
  · have h' : (n:ℤ)-(m:ℤ) ≠ 0:=sub_ne_zero.mpr (by exact_mod_cast h)
    simp [h,h']
theorem xhp (s t:Finset ℕ) (c d:ℕ → ℂ) :
    (∫ θ in (0:ℝ)..1,xaJ s c θ*conj (xaJ t d θ)) =
      ∑ n ∈ s,∑ m ∈ t,if n = m then c n*conj (d m) else 0:=by
  have hcont (n m:ℕ):Continuous (fun θ:ℝ =>
      (c n*xaa ((n:ℝ)*θ))*conj (d m*xaa ((m:ℝ)*θ))):=
    (continuous_const.mul (xbQ.comp (continuous_const.mul continuous_id))).mul
      (continuous_star.comp (continuous_const.mul
        (xbQ.comp (continuous_const.mul continuous_id))))
  have hint (n m:ℕ):=(hcont n m).intervalIntegrable (μ:=volume) 0 1
  simp only [xaJ,map_sum,mul_sum,sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro m hm
      exact xhK m n (c m) (d n)
    · intro m _
      exact hint m n
  · intro n _
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro m _
    exact hcont m n
theorem xhq (s:Finset ℕ) (c:ℕ → ℂ) :
    (∫ θ in (0:ℝ)..1,‖xaJ s c θ‖^2) = ∑ n ∈ s,‖c n‖^2:=by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have he:(fun θ:ℝ => ((‖xaJ s c θ‖^2:ℝ):ℂ)) =
      (fun θ:ℝ => xaJ s c θ*conj (xaJ s c θ)):=by
    funext θ
    simp only [Complex.ofReal_pow,Complex.mul_conj']
  rw [he,xhp]
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro n hn
  rw [sum_eq_single n]
  · simp [Complex.mul_conj']
  · intro m _ hmn
    simp [Ne.symm hmn]
  · exact fun h => (h hn).elim
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xeW (k:ℤ):xaa (k:ℝ)=1:=by
  unfold xaa
  have he:((2*Real.pi*(k:ℝ):ℝ):ℂ)*Complex.I =
      (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I):=by push_cast; ring
  rw [he,Complex.exp_int_mul_two_pi_mul_I]
theorem xdq (x:ℝ) (k:ℤ):xaa (x+k)=xaa x:=by
  rw [xbl,xeW,mul_one]
theorem xdH (s:Finset ℕ) (c:ℕ → ℂ) (θ:ℝ) (k:ℤ) :
    xaJ s c (θ+k)=xaJ s c θ:=by
  unfold xaJ
  apply sum_congr rfl
  intro n _
  have he:(n:ℝ)*(θ+k)=n*θ+((n:ℤ)*k:ℤ):=by push_cast; ring
  rw [he,xdq]
theorem xhr (s:Finset ℕ) (c:ℕ → ℂ) :
    Function.Periodic (xaJ s c) 1:=by
  intro θ
  simpa only [Int.cast_one] using xdH s c θ 1
theorem coefficientExponentialSum_eq_smooth_first (B q:ℕ) [NeZero q]
    (u:(ZMod q)ˣ) (ξ X:ℝ) (w:ℝ → ℝ) :
    xaX B q u ξ X w =
      xaq B X (((u:ZMod q).val:ℝ)/q+ξ/X) w:=by
  unfold xaX xaq
  apply tsum_congr
  intro n
  congr 2
  ring
theorem xgb (B q:ℕ) [NeZero q]
    (u:(ZMod q)ˣ) (ξ X:ℝ) (w:ℝ → ℝ) :
    xaX B q (-u) ξ X w =
      xaq B X (-((u:ZMod q).val:ℝ)/q+ξ/X) w:=by
  unfold xaX xaq
  apply tsum_congr
  intro n
  rw [xbl,← xdl (-u) n,Units.val_neg,neg_mul,
    ← xeL,xdl,xbM]
  have he:(n:ℝ)*(-((u:ZMod q).val:ℝ)/q+ξ/X) =
      -(((u:ZMod q).val:ℝ)*n/q)+ξ*n/X:=by ring
  rw [he,xbl]
theorem xdf (B:ℕ) (X θ:ℝ) (w:ℝ → ℝ) (k:ℤ) :
    xaq B X (θ+k) w=xaq B X θ w:=by
  unfold xaq
  apply tsum_congr
  intro n
  have he:(n:ℝ)*(θ+k)=n*θ+((n:ℤ)*k:ℤ):=by push_cast; ring
  rw [he,xdq]
theorem xhW {j q:ℕ} [NeZero j] [NeZero q] [NeZero (j*q)]
    (B:ℕ) (t:Fin j) (r:Fin q) (hr:r.val.Coprime q)
    {X:ℝ} (hX:X ≠ 0) (ξ:ℝ) (w:ℝ → ℝ) :
    xaq B X (-(j:ℝ)*
      (((xba j q (t,r)).val:ℝ)/(j*q:ℕ)+ξ/((j:ℝ)*X))) w =
      xaX B q (-(ZMod.unitOfCoprime r.val hr)) (-ξ) X w:=by
  have hj:(j:ℝ) ≠ 0:=by exact_mod_cast NeZero.ne j
  have hq:(q:ℝ) ≠ 0:=by exact_mod_cast NeZero.ne q
  rw [xdr,xgb,ZMod.coe_unitOfCoprime,
    ZMod.val_natCast,Nat.mod_eq_of_lt r.isLt]
  have he : -(j:ℝ)*(((r.val:ℝ)/q+t.val)/j+ξ/((j:ℝ)*X)) =
      (-(r.val:ℝ)/q+(-ξ)/X)+(-(t.val:ℤ):ℤ):=by
    push_cast
    field_simp
    ring
  rw [he,xdf]
end JD
end OAI

namespace OAI
namespace JD
open MeasureTheory Set
noncomputable def xhH:ℤ ≃ AddSubgroup.zmultiples (1:ℝ):=
  Equiv.ofBijective (fun k => ⟨(k:ℝ),by
    rw [AddSubgroup.mem_zmultiples_iff]
    exact ⟨k,by simp⟩⟩) (by
      constructor
      · intro k l h
        have he:=congrArg Subtype.val h
        change (k:ℝ)=(l:ℝ) at he
        exact_mod_cast he
      · intro x
        obtain ⟨k,hk⟩:=AddSubgroup.mem_zmultiples_iff.mp x.property
        refine ⟨k,Subtype.ext ?_⟩
        simpa only [zsmul_eq_mul,mul_one] using hk)
theorem xhL (f:ℝ → ℂ) (hf:Integrable f) :
    (∫ x:ℝ,f x) = ∑' k:ℤ,∫ x in Ioc (0:ℝ) 1,f (k+x):=by
  have h:=(isAddFundamentalDomain_Ioc (by norm_num:(0:ℝ) < 1) 0).integral_eq_tsum'' f hf
  rw [← xhH.tsum_eq] at h
  simp only [zero_add] at h
  refine h.trans ?_
  apply tsum_congr
  intro k
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  rfl
theorem xiF {F:ℝ → ℂ} (hF:Continuous F)
    (hp:Function.Periodic F 1) {L U:ℝ} (hLU:L≤ U) :
    (∫ x in L..U,F x) =
      ∑' k:ℤ,∫ x in Ioc (0:ℝ) 1,
        if L < (k:ℝ)+x ∧ (k:ℝ)+x≤ U then F x else 0:=by
  classical
  have hi:Integrable ((Ioc L U).indicator F):=
    ((hF.intervalIntegrable L U).1).integrable_indicator measurableSet_Ioc
  have h:=xhL ((Ioc L U).indicator F) hi
  rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hLU] at h
  rw [h]
  apply tsum_congr
  intro k
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have hk:F ((k:ℝ)+x)=F x:=by
    have hh:=hp.int_mul k x
    simpa only [mul_one,add_comm] using hh
  simp only [indicator_apply,mem_Ioc,hk]
end JD
end OAI

namespace OAI
namespace JD
open MeasureTheory Set
theorem xfX (L U:ℝ) (k:ℤ) (F:ℝ → ℂ) :
    (∫ x in {x:ℝ | x ∈ Ioc 0 1 ∧ L≤(k:ℝ)+x ∧ (k:ℝ)+x≤ U},F x) =
      ∫ x in Ioc (0:ℝ) 1,
        if L < (k:ℝ)+x ∧ (k:ℝ)+x≤ U then F x else 0:=by
  classical
  have hset : {x:ℝ | x ∈ Ioc 0 1 ∧ L≤(k:ℝ)+x ∧ (k:ℝ)+x≤ U} =
      Ioc 0 1 ∩ Icc (L-k) (U-k):=by
    ext x
    simp only [mem_ofPred_eq,mem_inter_iff,mem_Icc]
    constructor <;> rintro ⟨hx,hL,hU⟩ <;> exact ⟨hx,by linarith,by linarith⟩
  rw [hset]
  have he : (Ioc (0:ℝ) 1 ∩ Icc (L-k) (U-k) : Set ℝ) =ᵐ[volume]
      (Ioc (0:ℝ) 1 ∩ Ioc (L-k) (U-k) : Set ℝ) := by
    filter_upwards [show Icc (L-k) (U-k) =ᵐ[volume] Ioc (L-k) (U-k) from Ioc_ae_eq_Icc.symm] with x hx
    exact congrArg (fun b : Prop => x ∈ Ioc (0:ℝ) 1 ∧ b) hx
  rw [setIntegral_congr_set he]
  rw [← setIntegral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [indicator_apply,mem_Ioc]
  congr 1
  apply propext
  constructor <;> rintro ⟨hL,hU⟩ <;> constructor <;> linarith
theorem xiB {F:ℝ → ℂ} (hF:Continuous F)
    (hp:Function.Periodic F 1) {L U:ℝ} (hLU:L≤ U) :
    (∑' k:ℤ,∫ x in
      {x:ℝ | x ∈ Ioc 0 1 ∧ L≤(k:ℝ)+x ∧ (k:ℝ)+x≤ U},F x) =
      ∫ x in L..U,F x:=by
  simp_rw [xfX]
  exact (xiF hF hp hLU).symm
end JD
end OAI

namespace OAI
namespace JD
open Filter MeasureTheory Set Function
open scoped Topology
theorem xkU {j:ℝ} (hj:0 < j) (c D x k:ℝ) :
    |-j*x-(-j*(c-k))| ≤ D ↔ c-D/j≤ k+x ∧ k+x≤ c+D/j:=by
  rw [show -j*x-(-j*(c-k))=j*(c-(k+x)) by ring,
    abs_mul,abs_of_pos hj,mul_comm,← le_div_iff₀ hj,abs_le]
  constructor <;> rintro ⟨hL,hU⟩ <;> constructor <;> linarith
theorem xjJ (B j:ℕ) [NeZero j] (X:ℝ)
    (q:ℕ+) (u:(ZMod (q:ℕ))ˣ) (t:Fin j) (k:ℤ) :
    xaM B j X (xbh j ⟨q,u,t,k⟩) =
      if (q:ℝ)≤(B:ℝ)^12 then
        {x:ℝ | x ∈ Ioc 0 1 ∧
          (((u:ZMod (q:ℕ)).val:ℝ)/(q:ℕ)+t.val)/j-((B:ℝ)^13/X)/j≤ k+x ∧
          k+x≤(((u:ZMod (q:ℕ)).val:ℝ)/(q:ℕ)+t.val)/j+((B:ℝ)^13/X)/j}
      else ∅:=by
  have hj:(0:ℝ) < j:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne j)
  ext x
  simp only [xaM,mem_ofPred_eq,xdQ,
    xhV,xkU hj]
  split_ifs with hq <;> simp [hq]
theorem xjL (B j:ℕ) [NeZero j] {X:ℝ} (hX:0 < X)
    (q:ℕ+) (u:(ZMod (q:ℕ))ˣ) (t:Fin j)
    {F:ℝ → ℂ} (hF:Continuous F) (hp:Periodic F 1) :
    (∑' k:ℤ,∫ x in xaM B j X (xbh j ⟨q,u,t,k⟩),F x) =
      if (q:ℝ)≤(B:ℝ)^12 then
        ∫ x in
          ((((u:ZMod (q:ℕ)).val:ℝ)/(q:ℕ)+t.val)/j-((B:ℝ)^13/X)/j)..
          ((((u:ZMod (q:ℕ)).val:ℝ)/(q:ℕ)+t.val)/j+((B:ℝ)^13/X)/j),F x
      else 0:=by
  simp_rw [xjJ]
  split_ifs with hq
  · apply xiB hF hp
    have hj:(0:ℝ) < j:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne j)
    have hd:0≤((B:ℝ)^13/X)/j:=div_nonneg
      (div_nonneg (pow_nonneg (Nat.cast_nonneg B) _) hX.le) hj.le
    linarith
  · simp
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xmo {q:ℕ} [NeZero q] (f:ZMod q → ℂ) :
    (∑ u:(ZMod q)ˣ,f u) = ∑ r:ZMod q,if r.val.Coprime q then f r else 0:=by
  classical
  calc
    _ = ∑ r : {r:ZMod q // r.val.Coprime q},f r.val:=by
      apply Fintype.sum_equiv ZMod.unitsEquivCoprime
      intro u
      rfl
    _ = ∑ r ∈ univ.filter (fun r:ZMod q => r.val.Coprime q),f r:=
      (sum_subtype _ (by simp) f).symm
    _ = _:=by rw [sum_filter]
theorem xme (j q:ℕ) [NeZero j] [NeZero q] [NeZero (j*q)]
    (G:ℝ → ℂ) :
    (∑ u:(ZMod q)ˣ,∑ t:Fin j,
      G ((((u:ZMod q).val:ℝ)/q+t.val)/j)) =
      ∑ h:ZMod (j*q),if h.val.Coprime q then G ((h.val:ℝ)/(j*q:ℕ)) else 0:=by
  classical
  calc
    _ = ∑ t:Fin j,∑ r:ZMod q,
        if r.val.Coprime q then G (((r.val:ℝ)/q+t.val)/j) else 0:=by
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      exact xmo (q:=q) (fun r => G (((r.val:ℝ)/q+t.val)/j))
    _ = ∑ p:Fin j × Fin q,
        if p.2.val.Coprime q then G (((p.2.val:ℝ)/q+p.1.val)/j) else 0:=by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro t _
      symm
      apply Fintype.sum_equiv (ZMod.finEquiv q).toEquiv
      intro r
      change (if r.val.Coprime q then G (((r.val:ℝ)/q+t.val)/j) else 0) =
        if (ZMod.finEquiv q r).val.Coprime q then
          G ((((ZMod.finEquiv q r).val:ℝ)/q+t.val)/j) else 0
      rw [xdm]
    _ = _:=by
      apply Fintype.sum_equiv (xba j q)
      rintro ⟨t,r⟩
      simp only [xcE,xdr]
end JD
end OAI

namespace OAI
namespace JD
open Filter MeasureTheory Set Function Finset
open scoped Topology
def xav (N:ℕ):Finset ℕ+:=
  (range (N+1)).subtype (fun n => 0 < n)
theorem xcr (N:ℕ) (q:ℕ+) :
    q ∈ xav N ↔ (q:ℕ)≤ N:=by
  exact (Finset.mem_subtype (p:=fun n:ℕ => 0 < n) (s:=range (N+1)) (a:=q)).trans
    (by simp only [Finset.mem_range,Nat.lt_succ_iff]; rfl)
theorem xmz (N:ℕ) (G:ℕ+ → ℂ) :
    (∑' q:ℕ+,if (q:ℝ)≤(N:ℝ) then G q else 0) =
      ∑ q ∈ xav N,G q:=by
  classical
  calc
    _ = ∑ q ∈ xav N,if (q:ℝ)≤(N:ℝ) then G q else 0:=by
      apply tsum_eq_sum
      intro q hq
      have hn : ¬ (q:ℕ)≤ N:=by simpa [xcr] using hq
      have hr : ¬ (q:ℝ)≤(N:ℝ):=by exact_mod_cast hn
      simp [hr]
    _ = _:=by
      apply sum_congr rfl
      intro q hq
      have hr:(q:ℝ)≤(N:ℝ):=by
        exact_mod_cast (xcr N q).mp hq
      rw [if_pos hr]
end JD
end OAI

namespace OAI
namespace JD
open Filter MeasureTheory Set Function Finset
open scoped Topology
theorem xlr :
    ∀ᶠ B:ℕ in atTop,∀ X:ℝ,0 < X → (9/10:ℝ)*B≤ Real.log X →
      ∀ j Q:ℕ,∀ F:ℝ → ℂ,Continuous F →
      HasSum (fun r:ℚ => if r.den≤ Q then ∫ x in xaM B j X r,F x else 0)
        (∫ x in xaK B j X Q,F x):=by
  filter_upwards [xjK] with B hB
  intro X hX hlog j Q F hF
  let S:ℚ → Set ℝ:=fun r => if r.den≤ Q then xaM B j X r else ∅
  have hm (r:ℚ):MeasurableSet (S r):=by
    dsimp [S]
    split_ifs
    · exact xcW B j X r
    · exact MeasurableSet.empty
  have hd:Pairwise (Disjoint on S):=by
    intro r s hrs
    change Disjoint (S r) (S s)
    dsimp [S]
    split_ifs
    · exact hB X hX hlog j hrs
    all_goals simp
  have hi:IntegrableOn F (⋃ r,S r):=by
    apply ((hF.intervalIntegrable (μ:=volume) 0 1).1).mono_set
    intro x hx
    obtain ⟨r,hr⟩:=mem_iUnion.mp hx
    dsimp [S] at hr
    split_ifs at hr
    · exact hr.1
    · exact hr.elim
  have h:=hasSum_integral_iUnion hm hd hi
  have he:(fun r:ℚ => ∫ x in S r,F x) =
      fun r => if r.den≤ Q then ∫ x in xaM B j X r,F x else 0:=by
    funext r
    dsimp [S]
    split_ifs <;> simp
  rw [he] at h
  exact h
theorem xew :
    ∀ᶠ B:ℕ in atTop,∀ X:ℝ,0 < X → (9/10:ℝ)*B≤ Real.log X →
      ∀ j:ℕ,∀ (_:NeZero j),∀ Q:ℕ,
      ∀ F:ℝ → ℂ,Continuous F → Periodic F 1 →
      (∫ x in xaK B j X Q,F x) =
        ∑ q ∈ xav (B^12),if (q:ℕ)≤ Q then
          ∑ h:ZMod (j*(q:ℕ)),if h.val.Coprime (q:ℕ) then
            ∫ x in (h.val:ℝ)/(j*(q:ℕ):ℕ)-(B:ℝ)^13/(j*X)..
              (h.val:ℝ)/(j*(q:ℕ):ℕ)+(B:ℝ)^13/(j*X),F x
          else 0 else 0:=by
  filter_upwards [xlr] with B hB
  intro X hX hlog j hj Q F hF hp
  let:NeZero j:=hj
  have hh:=hB X hX hlog j Q F hF
  rw [← hh.tsum_eq,← (xbh j).tsum_eq]
  have hs:=hh.summable.comp_injective (xbh j).injective
  dsimp only [Function.comp_def] at hs
  rw [hs.tsum_sigma]
  have heq:(fun q:ℕ+ => ∑' p:(ZMod (q:ℕ))ˣ × (Fin j × ℤ),
      if (xbh j ⟨q,p⟩).den≤ Q then
        ∫ x in xaM B j X (xbh j ⟨q,p⟩),F x else 0) =
      (fun q:ℕ+ => if (q:ℝ)≤((B^12:ℕ):ℝ) then
        if (q:ℕ)≤ Q then
          ∑ h:ZMod (j*(q:ℕ)),if h.val.Coprime (q:ℕ) then
            ∫ x in (h.val:ℝ)/(j*(q:ℕ):ℕ)-(B:ℝ)^13/(j*X)..
              (h.val:ℝ)/(j*(q:ℕ):ℕ)+(B:ℝ)^13/(j*X),F x
          else 0 else 0 else 0):=by
    funext q
    rw [(hs.sigma_factor q).tsum_prod,tsum_fintype]
    have hinner (u:(ZMod (q:ℕ))ˣ) :
        (∑' p:Fin j × ℤ,if (xbh j ⟨q,u,p⟩).den≤ Q then
          ∫ x in xaM B j X (xbh j ⟨q,u,p⟩),F x else 0) =
        ∑ t:Fin j,if (q:ℕ)≤ Q then
          if (q:ℝ)≤(B:ℝ)^12 then
            ∫ x in
              ((((u:ZMod (q:ℕ)).val:ℝ)/(q:ℕ)+t.val)/j-((B:ℝ)^13/X)/j)..
              ((((u:ZMod (q:ℕ)).val:ℝ)/(q:ℕ)+t.val)/j+((B:ℝ)^13/X)/j),F x
          else 0 else 0:=by
      rw [((hs.sigma_factor q).prod_factor u).tsum_prod,tsum_fintype]
      apply sum_congr rfl
      intro t _
      simp only [xdQ]
      by_cases hq:(q:ℕ)≤ Q
      · simpa only [if_pos hq] using xjL B j hX q u t hF hp
      · simp [hq]
    simp_rw [hinner]
    simp only [Nat.cast_pow]
    have hwidth:((B:ℝ)^13/X)/j=(B:ℝ)^13/(j*X):=by rw [div_div,mul_comm X]
    by_cases hqQ:(q:ℕ)≤ Q
    · simp only [if_pos hqQ]
      by_cases hqB:(q:ℝ)≤(B:ℝ)^12
      · simp only [if_pos hqB,hwidth]
        exact xme j (q:ℕ) (fun c =>
          ∫ x in c-(B:ℝ)^13/(j*X)..c+(B:ℝ)^13/(j*X),F x)
      · simp [hqB]
    · simp [hqQ]
  rw [heq,xmz]
end JD
end OAI

namespace OAI
namespace JD
open Filter MeasureTheory
open scoped Topology ArithmeticFunction.Moebius
noncomputable def xbI (c:ℕ → ℝ) (H B:ℕ)
    (X:ℝ) (w:ℝ → ℝ) (ξ:ℝ):ℂ:=
  ∫ s:ℝ,(w s:ℂ)*(xaf c H B (Real.log (s*X)/B):ℂ)*
    xaa (-ξ*s)
theorem xgt
    (hSD:PI.xar)
    (hSW:PI.xaA)
    (hM:PI.xac) :
    ∃ c:ℕ → ℝ,c 0=xao (1/2) ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K:ℝ,0≤ K ∧ ∀ a b:ℝ,0 < a → a≤ b →
      ∀ᶠ B:ℕ in atTop,∀ X:ℝ,0 < X →
      Real.log X ∈ Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B) →
      ∀ (j q:ℕ) [NeZero j] [NeZero q] [NeZero (j*q)],
      (q:ℝ)≤(B:ℝ)^(15:ℝ) → ∀ (t:Fin j) (r:Fin q),r.val.Coprime q →
      ∀ (w w' : ℝ → ℝ) (M N ξ:ℝ),0≤ M → 0≤ N →
      (∀ x,HasDerivAt w (w' x) x) → Continuous w' →
      (∀ x,|w x| ≤ M) → (∀ x,|w' x| ≤ N) →
      (∀ x,x≤ a ∨ b < x → w x=0) → |ξ| ≤ (B:ℝ)^(14:ℝ) →
      ‖xaq B X (-(j:ℝ)*
          (((xba j q (t,r)).val:ℝ)/(j*q:ℕ)+ξ/((j:ℝ)*X))) w -
        (X:ℂ)*((μ q:ℂ)/(q.totient:ℂ))*xbI c H B X w ξ‖ ≤
        (K*b*(2*M+(N+2*Real.pi*M)*(b-a)))*X*(B:ℝ)^(-50:ℝ):=by
  obtain ⟨c,hc,hcpos,H,K,hK,hbound⟩:=xdA hSD hSW hM
  refine ⟨c,hc,hcpos,H,K,hK,?_⟩
  intro a b ha hab
  filter_upwards [hbound a b ha hab] with B hB
  intro X hX hlog j q _ _ _ hq t r hr w w' M N ξ hM0 hN0 hw hw' hwb hw'b hsupp hξ
  rw [xhW B t r hr hX.ne']
  exact hB X hX hlog q hq (-(ZMod.unitOfCoprime r.val hr)) w w' M N (-ξ)
    hM0 hN0 hw hw' hwb hw'b hsupp (by simpa only [abs_neg] using hξ)
end JD
end OAI

namespace OAI
namespace JD
open MeasureTheory
theorem xhX {j X:ℝ} (hj:j ≠ 0) (hX:X ≠ 0)
    (c R:ℝ) (F:ℝ → ℂ) :
    (∫ ξ in -R..R,F (c+ξ/(j*X))) =
      ((j*X:ℝ):ℂ)*(∫ θ in c-R/(j*X)..c+R/(j*X),F θ):=by
  have h:=intervalIntegral.integral_comp_add_div (f:=F) (a:=-R) (b:=R)
    (mul_ne_zero hj hX) c
  simpa only [neg_div,← sub_eq_add_neg,Complex.real_smul] using h
end JD
end OAI

namespace OAI
namespace JD
open Filter MeasureTheory Function Finset
open scoped Topology
theorem xlq :
    ∀ᶠ B:ℕ in atTop,∀ X:ℝ,0 < X → (9/10:ℝ)*B≤ Real.log X →
      ∀ j:ℕ,∀ (_:NeZero j),∀ Q:ℕ,
      ∀ U:ℝ → ℝ,Continuous U → Periodic U 1 →
      (∫ x in xaK B j X Q,U x) =
        ∑ q ∈ xav (B^12),if (q:ℕ)≤ Q then
          ∑ h:ZMod (j*(q:ℕ)),if h.val.Coprime (q:ℕ) then
            ∫ x in (h.val:ℝ)/(j*(q:ℕ):ℕ)-(B:ℝ)^13/(j*X)..
              (h.val:ℝ)/(j*(q:ℕ):ℕ)+(B:ℝ)^13/(j*X),U x
          else 0 else 0:=by
  filter_upwards [xew] with B hB
  intro X hX hlog j hj Q U hU hp
  let:NeZero j:=hj
  have hh:=hB X hX hlog j hj Q (fun x => (U x:ℂ))
    (Complex.continuous_ofReal.comp hU) (fun x => by simp only [hp x])
  apply Complex.ofReal_injective
  simpa only [integral_complex_ofReal,intervalIntegral.integral_ofReal,
    Complex.ofReal_sum,apply_ite,Complex.ofReal_zero] using hh
end JD
end OAI

namespace OAI
namespace JD
open Finset
open Classical in
noncomputable def xcB (P S:Finset ℕ) (n:ℕ):ℝ:=
  ∑ A ∈ P.powerset,xbH S A*(if (∏ p ∈ A,p)=n then 1 else 0)
noncomputable def xbp (P:Finset ℕ) (g:Finset ℕ → ℝ) (n:ℕ):ℝ:=
  ∑ S ∈ P.powerset,xak P (fun p => 1/(p:ℝ)) S*g S *
    xcB P S n
theorem xeD (P S:Finset ℕ) (n:ℕ) :
    0≤ xcB P S n:=by
  classical
  apply sum_nonneg
  intro A _
  unfold xbH
  split_ifs <;> positivity
theorem xli (P:Finset ℕ) (n:ℕ) :
    xbp P (fun _ => 1) n=xbD P (1/2) n:=by
  classical
  unfold xbp xcB
  simp only [mul_one]
  rw [xlZ]
  unfold xbD
  apply sum_congr rfl
  intro A _
  have hq:(fun p:ℕ => (1/(p:ℝ))/2)=(fun p:ℕ => (1/2:ℝ)/(p:ℝ)):=by
    funext p
    ring
  rw [hq]
  split_ifs <;> simp
theorem xlg {P:Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    {g:Finset ℕ → ℝ} (hg : ∀ S ⊆ P,|g S| ≤ 1) (n:ℕ) :
    |xbp P g n| ≤ xbD P (1/2) n:=by
  classical
  rw [← xli]
  unfold xbp
  calc
    _ ≤ ∑ S ∈ P.powerset,
        |xak P (fun p => 1/(p:ℝ)) S*g S*xcB P S n|:=
      abs_sum_le_sum_abs _ _
    _ ≤ _:=by
      apply sum_le_sum
      intro S hS
      have hmass:0≤ xak P (fun p => 1/(p:ℝ)) S:=by
        apply xck (mem_powerset.mp hS)
        intro p hp
        have hp1:(1:ℝ)≤ p:=by exact_mod_cast (hP p hp).one_le
        exact ⟨by positivity,(div_le_one (by linarith)).mpr hp1⟩
      rw [abs_mul,abs_mul,abs_of_nonneg hmass,abs_of_nonneg (xeD _ _ _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hg S (mem_powerset.mp hS)) hmass)
        (xeD _ _ _)
theorem xlh
    (hM:PI.xac) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in Filter.atTop,
      ∀ (g:Finset ℕ → ℝ),(∀ S ⊆ xae B,|g S| ≤ 1) →
      ∀ n:ℕ,0 < n → (n:ℝ)≤ Real.exp ((16/5:ℝ)*B) →
      |xbp (xae B) g n| ≤
        C*xag B n/((B:ℝ)*n):=by
  obtain ⟨C,hC,hbound⟩:=xje hM
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with B hboundB
  intro g hg n hn hsize
  exact (xlg (xbV B) hg n).trans
    (hboundB n hn hsize)
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
noncomputable def xaC (B:ℕ) (z:ℝ):ℝ:=
  Real.log (xab B)*xaj B^(1 - z)
noncomputable def xcg (c:ℕ → ℝ) (z:ℝ) (H B:ℕ) (s:ℝ):ℝ:=
  ∑ j ∈ range (H+1),xaw c z j B*s^(z - 1 - j)
theorem xel (B:ℕ) (z:ℝ) :
    0≤ xaC B z:=by
  exact mul_nonneg (Real.log_natCast_nonneg _)
    (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg B)
      (mul_nonneg (by norm_num) (Real.log_natCast_nonneg B))) _)
theorem xkp {B:ℕ} (hB:1 < B) (z:ℝ) :
    xaC B z/(B:ℝ)=1/xaj B^z:=by
  have hR:=xbN hB
  have hmul:=xbW hB
  have hB0:(B:ℝ) ≠ 0:=by exact_mod_cast (Nat.ne_zero_of_lt hB)
  have hrpow:xaj B^(1 - z)*xaj B^z=xaj B:=by
    rw [← Real.rpow_add hR]
    simp
  unfold xaC
  apply (div_eq_div_iff hB0 (Real.rpow_pos_of_pos hR z).ne').mpr
  calc
    _=Real.log (xab B) *
        (xaj B^(1 - z)*xaj B^z):=by ring
    _=B:=by rw [hrpow,mul_comm,hmul]
    _ = _:=by ring
theorem xko {z:ℝ} (hz:0≤ z) :
    ∀ᶠ B:ℕ in atTop,xaC B z≤ B:=by
  filter_upwards [xdt.eventually_ge_atTop 1,eventually_gt_atTop 1]
    with B hR hB
  have hp:xaj B^(1 - z)≤ xaj B:=by
    simpa using Real.rpow_le_rpow_of_exponent_le hR (show 1 - z≤1 by linarith)
  calc
    _≤ Real.log (xab B)*xaj B:=
      mul_le_mul_of_nonneg_left hp (Real.log_natCast_nonneg _)
    _=B:=by rw [mul_comm,xbW hB]
theorem xda
    (hM:PI.xac) {z:ℝ}
    (hz:0≤ z) (hz1:z≤1) :
    Tendsto (fun B => xaC B z /
      (xai (xae B) z*B)) atTop (𝓝 ((4:ℝ)^z)):=by
  have hlim:=(xcF hM hz hz1).inv₀
    (Real.rpow_pos_of_pos (by norm_num:(0:ℝ) < 4) (-z)).ne'
  have heq:(fun B => (xai (xae B) z*xaj B^z)⁻¹) =ᶠ[atTop]
      (fun B => xaC B z/(xai (xae B) z*B)):=by
    filter_upwards [eventually_gt_atTop 1] with B hB
    conv_rhs => rw [mul_comm (xai (xae B) z)]
    rw [div_mul_eq_div_div,xkp hB]
    ring
  rw [Real.rpow_neg (by norm_num:(0:ℝ)≤4)] at hlim
  simpa only [inv_inv] using hlim.congr' heq
theorem xkq (c:ℕ → ℝ) (z:ℝ) (H B:ℕ) {s:ℝ}
    (hB:0 < B) (hs:0 < s) :
    xcg c z H B s=(B:ℝ)*xai (xae B) z *
      ∑ j ∈ range (H+1),xay c (Nat.primesLE (xab B)) z j *
        ((B:ℝ)*s)^(z - 1 - j):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  unfold xcg xaw
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Real.mul_rpow hB0.le hs.le]
  have he:(B:ℝ)^(z - j)=B*(B:ℝ)^(z - 1 - j):=by
    rw [show z - (j:ℝ)=1+(z - 1 - j) by ring,Real.rpow_add hB0,Real.rpow_one]
  rw [he]
  ring
theorem xkr
    (hM:PI.xac)
    (hMP:PI.xau)
    (c:ℕ → ℝ) {z δ:ℝ} (hc:c 0=xao z)
    (hz:0 < z) (hzhalf:z≤1/2) (hδ:0 < δ) (H:ℕ) :
    ∃ M:ℝ,0≤ M ∧ ∀ᶠ B:ℕ in atTop,∀ s:ℝ,δ≤ s →
      |xcg c z H B s| ≤ M:=by
  let k:=(4:ℝ)^(-z)*(Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)
  let b:=fun j:ℕ => if j=0 then k else 0
  have hcoef (j:ℕ):Tendsto (fun B => xaw c z j B) atTop (𝓝 (b j)):=by
    cases j with
    | zero => exact xdc hM hMP c hc hz (by linarith)
    | succ j => simpa [b] using xdb hM c hz.le hzhalf j
  have hunif:=xcc (range (H+1)) (fun j => z - 1 - j) b
    (fun B j => xaw c z j B) hδ
    (fun j _ => by linarith [Nat.cast_nonneg (α:=ℝ) j]) (fun j _ => hcoef j)
  have hlimit:TendstoUniformlyOn (xcg c z H) (fun s => k*s^(z - 1))
      atTop (Set.Ici δ):=by
    change TendstoUniformlyOn (fun B s => ∑ j ∈ range (H+1),
      xaw c z j B*s^(z - 1 - j)) _ _ _
    simpa [b] using hunif
  refine ⟨|k| * δ^(z - 1)+1,by positivity,?_⟩
  exact xdk hδ (by linarith) hlimit
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xep
    (hSD:PI.xar)
    (hM:PI.xac)
    (hMP:PI.xau) {z δ:ℝ}
    (hz:z=1/4 ∨ z=1/2) (hδ:0 < δ) :
    ∃ C:ℝ,0≤ C ∧ ∀ᶠ B:ℕ in atTop,∀ Y:ℝ,
      9≤ Y → δ*B≤ Real.log Y →
      xaC B z *
        xaz (Nat.primesLE (xab B)) z Y≤ C*Y:=by
  have hzpos:0 < z:=by rcases hz with rfl | rfl <;> norm_num
  have hzhalf:z≤1/2:=by rcases hz with rfl | rfl <;> norm_num
  obtain ⟨c,hc,_,H,K,hK,hexp⟩:=xdV hSD hM hz 1
  obtain ⟨M,hM0,hprof⟩:=xkr hM hMP c hc hzpos hzhalf hδ H
  let J:ℝ:=(4:ℝ)^z+1
  have hJ:0≤ J:=by dsimp [J]; positivity
  have hquot : ∀ᶠ B:ℕ in atTop,
      |xaC B z/(xai (xae B) z*B)| ≤ J:=by
    have h:=(xda hM hzpos.le (by linarith:z≤1)).abs
    simpa only [abs_of_pos (Real.rpow_pos_of_pos (by norm_num:(0:ℝ) < 4) z)] using
      h.eventually (eventually_le_nhds (lt_add_one |(4:ℝ)^z|))
  have hlow : ∀ᶠ B:ℕ in atTop,(B:ℝ)^(-(11/100:ℝ)) ≤ δ:=
    ((tendsto_rpow_neg_atTop (by norm_num:(0:ℝ) < 11/100)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_le_nhds hδ)
  refine ⟨K+J*M,by positivity,?_⟩
  filter_upwards [hexp,hprof,hquot,hlow,xko hzpos.le,
    eventually_gt_atTop 1] with B hexpB hprofB hquotB hlowB hnorm hB
  intro Y hY hlog
  have hB0:(0:ℝ) < B:=by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have hBnat:0 < B:=lt_trans Nat.zero_lt_one hB
  have hY0:0≤ Y:=by linarith
  have hs:δ≤ Real.log Y/B:=(le_div_iff₀ hB0).mpr hlog
  have hs0:0 < Real.log Y/B:=hδ.trans_le hs
  have hpower:(B:ℝ)^(89/100:ℝ)≤ Real.log Y:=by
    have hmul:=mul_le_mul_of_nonneg_left hlowB hB0.le
    have heq:(B:ℝ)*(B:ℝ)^(-(11/100:ℝ))=(B:ℝ)^(89/100:ℝ):=by
      calc
        _=(B:ℝ)^(1:ℝ)*(B:ℝ)^(-(11/100:ℝ)):=by rw [Real.rpow_one]
        _=(B:ℝ)^((1:ℝ) + -(11/100:ℝ)):=(Real.rpow_add hB0 _ _).symm
        _ = _:=by norm_num
    rw [heq] at hmul
    exact hmul.trans (by simpa [mul_comm] using hlog)
  have herror:=hexpB Y hpower hY
  have hQ:xai (xae B) z ≠ 0:=by
    apply ne_of_gt
    unfold xai
    apply prod_pos
    intro p hp
    have hp0:(0:ℝ) < p:=by exact_mod_cast (xbV B p hp).pos
    have hp2:(2:ℝ)≤ p:=by exact_mod_cast (xbV B p hp).two_le
    exact sub_pos.mpr ((div_lt_one hp0).mpr (by linarith))
  let T:=Y * ∑ j ∈ range (H+1),
    xay c (Nat.primesLE (xab B)) z j*(Real.log Y)^(z - 1 - j)
  have hmodel:xaC B z*T=Y *
      (xaC B z/(xai (xae B) z*B)) *
        xcg c z H B (Real.log Y/B):=by
    rw [xkq c z H B hBnat hs0,mul_div_cancel₀ _ hB0.ne']
    dsimp [T]
    field_simp
  have hmodelBound : |xaC B z*T| ≤ Y*(J*M):=by
    rw [hmodel,abs_mul,abs_mul,abs_of_nonneg hY0]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hquotB (hprofB _ hs) (abs_nonneg _) hJ) hY0
  have herrorBound : |xaC B z *
      (xaz (Nat.primesLE (xab B)) z Y - T)| ≤ K*Y:=by
    rw [abs_mul,abs_of_nonneg (xel B z)]
    calc
      _≤ xaC B z*(K*Y*(B:ℝ)^(-(1:ℝ))):=
        mul_le_mul_of_nonneg_left herror (xel B z)
      _≤(B:ℝ)*(K*Y*(B:ℝ)^(-(1:ℝ))):=
        mul_le_mul_of_nonneg_right hnorm (by positivity)
      _ = _:=by rw [Real.rpow_neg_one]; field_simp
  calc
    _=xaC B z *
        (xaz (Nat.primesLE (xab B)) z Y - T) +
        xaC B z*T:=by ring
    _ ≤ |xaC B z *
        (xaz (Nat.primesLE (xab B)) z Y - T)| +
        |xaC B z*T|:=add_le_add (le_abs_self _) (le_abs_self _)
    _≤ K*Y+Y*(J*M):=add_le_add herrorBound hmodelBound
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xkz (E:Finset ℕ) (z:ℝ) (n:ℕ) :
    xam E z n^2=xam E (z^2) n:=by
  simp only [xam,xat,ArithmeticFunction.coe_mk]
  split_ifs <;> simp [← pow_mul,Nat.mul_comm]
theorem xcM (B:ℕ) :
    xap B=xaC B (1/2):=by
  norm_num [xap,xaC]
theorem xgl (B:ℕ) (hB:1 < B) :
    xap B^2 =
      (Real.log (xab B)*xaj B^(1/4:ℝ)) *
        xaC B (1/4):=by
  have hR:=xbN hB
  have hhalf:(xaj B^(1/2:ℝ))^2=xaj B:=by
    rw [← Real.rpow_natCast,← Real.rpow_mul hR.le]
    norm_num
  have hquarter:xaj B^(1/4:ℝ) *
      xaj B^(1 - 1/4:ℝ)=xaj B:=by
    rw [← Real.rpow_add hR]
    norm_num
  simp only [xap,xaC,mul_pow,hhalf]
  rw [mul_mul_mul_comm,hquarter]
  ring
theorem xgC {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ B:ℕ in atTop,
      Real.log (xab B)*xaj B^(1/4:ℝ) ≤
        (B:ℝ)^(1/4+ε):=by
  have hsmall : ∀ᶠ B:ℕ in atTop,
      (1000:ℝ)^(3/4:ℝ)*(Real.log B)^(3/4:ℝ) /
        (B:ℝ)^ε≤1:=by
    have h:=((xbB (3/4) hε).const_mul
      ((1000:ℝ)^(3/4:ℝ))).comp tendsto_natCast_atTop_atTop
    simp only [mul_zero] at h
    filter_upwards [h.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1))] with B hB
    simpa [mul_div_assoc] using hB
  filter_upwards [hsmall,eventually_gt_atTop 1] with B hsmallB hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have hl:0 < Real.log (xab B):=by
    simpa [xab,Nat.cast_pow,Real.log_pow] using
      mul_pos (by norm_num:(0:ℝ) < 1000)
        (Real.log_pos (show (1:ℝ) < B by exact_mod_cast hB))
  have hr:xaj B=(B:ℝ)/Real.log (xab B):=by
    simp [xaj,xab,Nat.cast_pow,Real.log_pow]
  have hpow:Real.log (xab B)^(3/4:ℝ)≤(B:ℝ)^ε:=by
    simp only [xab,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    rw [Real.mul_rpow (by norm_num:(0:ℝ)≤1000) (Real.log_natCast_nonneg B)]
    exact (div_le_one (Real.rpow_pos_of_pos hB0 ε)).mp hsmallB
  calc
    _=(B:ℝ)^(1/4:ℝ)*Real.log (xab B)^(3/4:ℝ):=by
      rw [hr,Real.div_rpow hB0.le hl.le]
      have he:Real.log (xab B) /
          Real.log (xab B)^(1/4:ℝ) =
          Real.log (xab B)^(3/4:ℝ):=by
        calc
          _=Real.log (xab B)^(1:ℝ) /
              Real.log (xab B)^(1/4:ℝ):=by rw [Real.rpow_one]
          _ = _:=by rw [← Real.rpow_sub hl]; norm_num
      calc
        _=(B:ℝ)^(1/4:ℝ) *
            (Real.log (xab B)/Real.log (xab B)^(1/4:ℝ)):=by ring
        _ = _:=by rw [he]
    _≤(B:ℝ)^(1/4:ℝ)*(B:ℝ)^ε:=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _:=(Real.rpow_add hB0 _ _).symm
theorem xgo
    (hSD:PI.xar)
    (hM:PI.xac)
    (hMP:PI.xau) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0≤ C ∧ ∀ᶠ B:ℕ in atTop,∀ Y:ℝ,
      9≤ Y → δ*B≤ Real.log Y →
      ∑ n ∈ Ioc 0 ⌊Y⌋₊,xag B n≤ C*Y:=by
  obtain ⟨C,hC,hbound⟩:=xep hSD hM hMP (Or.inr rfl) hδ
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with B hboundB
  intro Y hY hlog
  simpa only [xag,← mul_sum,xcM,
    xaz] using hboundB Y hY hlog
theorem xgB
    (hSD:PI.xar)
    (hM:PI.xac)
    (hMP:PI.xau) {δ ε:ℝ}
    (hδ:0 < δ) (hε:0 < ε) :
    ∃ C:ℝ,0≤ C ∧ ∀ᶠ B:ℕ in atTop,∀ Y:ℝ,
      9≤ Y → δ*B≤ Real.log Y →
      ∑ n ∈ Ioc 0 ⌊Y⌋₊,xag B n^2 ≤
        C*Y*(B:ℝ)^(1/4+ε):=by
  obtain ⟨C,hC,hbound⟩:=xep hSD hM hMP (Or.inl rfl) hδ
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,xgC hε,eventually_gt_atTop 1]
    with B hboundB hfactor hB
  intro Y hY hlog
  have hY0:0≤ Y:=by linarith
  calc
    _=xap B^2 *
        xaz (Nat.primesLE (xab B)) (1/4) Y:=by
      simp only [xag,mul_pow,xkz]
      norm_num [xaz,mul_sum]
    _=(Real.log (xab B)*xaj B^(1/4:ℝ)) *
        (xaC B (1/4) *
          xaz (Nat.primesLE (xab B)) (1/4) Y):=by
      rw [xgl B hB,mul_assoc]
    _≤(Real.log (xab B)*xaj B^(1/4:ℝ))*(C*Y):=
      mul_le_mul_of_nonneg_left (hboundB Y hY hlog)
        (mul_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg
          (xbN hB).le _))
    _≤(B:ℝ)^(1/4+ε)*(C*Y):=
      mul_le_mul_of_nonneg_right hfactor (mul_nonneg hC hY0)
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Finset MeasureTheory
noncomputable def xas (B:ℕ) (a b X:ℝ)
    (g:Finset ℕ → ℝ) (w:ℝ → ℝ) (θ:ℝ):ℂ:=
  xaJ (Ioc ⌊a*X⌋₊ ⌊b*X⌋₊)
    (fun n => (xbp (xae B) g n*w (n/X):ℝ)) θ
theorem xhe {B n:ℕ} {a X D M:ℝ}
    {γ:ℕ → ℝ} {w:ℝ → ℝ} (hB:0 < B) (ha:0 < a) (hX:0 < X)
    (hD:0≤ D) (_hM:0≤ M) (hn:a*X < n)
    (hγ : |γ n| ≤ D*xag B n/((B:ℝ)*n))
    (hw : |w (n/X)| ≤ M) :
    |γ n*w (n/X)| ≤ (D*M/((B:ℝ)*(a*X)))*xag B n:=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hn0:(0:ℝ) < n:=(mul_pos ha hX).trans hn
  have hγ' : |γ n| ≤ D*xag B n/((B:ℝ)*(a*X)):=
    hγ.trans (div_le_div_of_nonneg_left (mul_nonneg hD (xca B n))
      (mul_pos hB0 (mul_pos ha hX))
      (mul_le_mul_of_nonneg_left hn.le hB0.le))
  rw [abs_mul]
  exact (mul_le_mul hγ' hw (abs_nonneg _)
    (div_nonneg (mul_nonneg hD (xca B n))
      (mul_pos hB0 (mul_pos ha hX)).le)).trans_eq (by ring)
theorem xhc {B:ℕ} {a b X D M:ℝ}
    (hB:0 < B) (ha:0 < a) (hX:0 < X) (hD:0≤ D) (hM:0≤ M)
    (g:Finset ℕ → ℝ) (w:ℝ → ℝ)
    (hγ : ∀ n ∈ Ioc ⌊a*X⌋₊ ⌊b*X⌋₊,
      |xbp (xae B) g n| ≤
        D*xag B n/((B:ℝ)*n))
    (hw : ∀ t,|w t| ≤ M) :
    (∀ θ,‖xas B a b X g w θ‖ ≤
      (D*M/((B:ℝ)*(a*X)))*∑ n ∈ Ioc 0 ⌊b*X⌋₊,xag B n) ∧
    (∫ θ in (0:ℝ)..1,‖xas B a b X g w θ‖^2) ≤
      (D*M/((B:ℝ)*(a*X)))^2*∑ n ∈ Ioc 0 ⌊b*X⌋₊,xag B n^2:=by
  classical
  let F:=D*M/((B:ℝ)*(a*X))
  have hF:0≤ F:=by dsimp [F]; positivity
  have hdom (n:ℕ) (hn:n ∈ Ioc ⌊a*X⌋₊ ⌊b*X⌋₊) :
      |xbp (xae B) g n*w (n/X)| ≤ F*xag B n:=by
    exact xhe hB ha hX hD hM
      ((Nat.floor_lt (mul_pos ha hX).le).mp (mem_Ioc.mp hn).1) (hγ n hn) (hw _)
  have hsub:Ioc ⌊a*X⌋₊ ⌊b*X⌋₊ ⊆ Ioc 0 ⌊b*X⌋₊:=by
    intro n hn
    simp only [mem_Ioc] at *
    omega
  constructor
  · intro θ
    calc
      _ ≤ ∑ n ∈ Ioc ⌊a*X⌋₊ ⌊b*X⌋₊,
          ‖(xbp (xae B) g n*w (n/X):ℝ) *
            xaa ((n:ℝ)*θ)‖:=norm_sum_le _ _
      _ ≤ ∑ n ∈ Ioc ⌊a*X⌋₊ ⌊b*X⌋₊,F*xag B n:=by
        apply sum_le_sum
        intro n hn
        simpa only [norm_mul,xbo,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul] using hdom n hn
      _ ≤ ∑ n ∈ Ioc 0 ⌊b*X⌋₊,F*xag B n:=
        sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => mul_nonneg hF (xca B n))
      _ = _:=(mul_sum _ _ _).symm
  · unfold xas
    rw [xhq]
    calc
      _ ≤ ∑ n ∈ Ioc ⌊a*X⌋₊ ⌊b*X⌋₊,F^2*xag B n^2:=by
        apply sum_le_sum
        intro n hn
        rw [Complex.norm_real,Real.norm_eq_abs]
        have hh:=(sq_le_sq₀ (abs_nonneg _) (mul_nonneg hF (xca B n))).mpr (hdom n hn)
        simpa only [mul_pow] using hh
      _ ≤ ∑ n ∈ Ioc 0 ⌊b*X⌋₊,F^2*xag B n^2:=
        sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _:=(mul_sum _ _ _).symm
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
theorem xdF {b:ℝ} (hb:0 < b) :
    ∀ᶠ B:ℕ in atTop,∀ X:ℝ,0 < X →
      (9/10:ℝ)*B≤ Real.log X → Real.log X≤(5/2:ℝ)*B →
      9≤ b*X ∧ (1/2:ℝ)*B≤ Real.log (b*X) ∧
        b*X≤ Real.exp ((16/5:ℝ)*B):=by
  have hlo : ∀ᶠ B:ℕ in atTop,-Real.log b≤(2/5:ℝ)*B:=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:(0:ℝ) < 2/5)).eventually_ge_atTop _
  have hhi : ∀ᶠ B:ℕ in atTop,Real.log b≤(7/10:ℝ)*B:=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:(0:ℝ) < 7/10)).eventually_ge_atTop _
  filter_upwards [hlo,hhi,xco hb] with B hloB hhiB hw
  intro X hX hloglo hloghi
  have he:Real.log (b*X)=Real.log b+Real.log X:=Real.log_mul hb.ne' hX.ne'
  refine ⟨(hw X hX hloglo).1,?_,?_⟩
  · rw [he]
    linarith
  · apply (Real.log_le_iff_le_exp (mul_pos hb hX)).mp
    rw [he]
    linarith
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset MeasureTheory
open scoped Topology
theorem xcP
    (hSD:PI.xar)
    (hM:PI.xac)
    (hMP:PI.xau)
    {a b ε:ℝ} (ha:0 < a) (hab:a≤ b) (hε:0 < ε) :
    ∃ C₁ C₂:ℝ,0≤ C₁ ∧ 0≤ C₂ ∧ ∀ᶠ B:ℕ in atTop,
      ∀ X:ℝ,0 < X → (9/10:ℝ)*B≤ Real.log X →
      Real.log X≤(5/2:ℝ)*B →
      ∀ (g:Finset ℕ → ℝ),(∀ S ⊆ xae B,|g S| ≤ 1) →
      ∀ (w:ℝ → ℝ) (M:ℝ),0≤ M → (∀ t,|w t| ≤ M) →
      (∀ θ,‖xas B a b X g w θ‖ ≤ C₁*M/B) ∧
      (∫ θ in (0:ℝ)..1,‖xas B a b X g w θ‖^2) ≤
        C₂*M^2*(B:ℝ)^(-7/4+ε)/X:=by
  obtain ⟨D,hD,hdom⟩:=xlh hM
  obtain ⟨K₁,hK₁,hfirst⟩:=xgo hSD hM hMP (by norm_num:(0:ℝ) < 1/2)
  obtain ⟨K₂,hK₂,hsecond⟩:=xgB hSD hM hMP
    (by norm_num:(0:ℝ) < 1/2) hε
  have hb:0 < b:=ha.trans_le hab
  refine ⟨D*K₁*b/a,D^2*K₂*b/a^2,by positivity,by positivity,?_⟩
  filter_upwards [hdom,hfirst,hsecond,xdF hb,eventually_gt_atTop 0]
    with B hdomB hfirstB hsecondB hwindow hB
  intro X hX hloglo hloghi g hg w M hM0 hw
  obtain ⟨hY,hlogY,hsize⟩:=hwindow X hX hloglo hloghi
  have hdom' : ∀ n ∈ Ioc ⌊a*X⌋₊ ⌊b*X⌋₊,
      |xbp (xae B) g n| ≤
        D*xag B n/((B:ℝ)*n):=by
    intro n hn
    have hlow:a*X < (n:ℝ):=(Nat.floor_lt (mul_pos ha hX).le).mp (mem_Ioc.mp hn).1
    have hn0:0 < n:=by exact_mod_cast ((mul_pos ha hX).trans hlow)
    have hnY:(n:ℝ)≤ b*X:=(Nat.le_floor_iff (mul_pos hb hX).le).mp (mem_Ioc.mp hn).2
    exact hdomB g hg n hn0 (hnY.trans hsize)
  obtain ⟨hmax,hL2⟩:=xhc hB ha hX hD.le hM0 g w hdom' hw
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hBne:=hB0.ne'
  have hXne:=hX.ne'
  have hane:=ha.ne'
  constructor
  · intro θ
    refine (hmax θ).trans ?_
    calc
      _≤(D*M/((B:ℝ)*(a*X)))*(K₁*(b*X)):=
        mul_le_mul_of_nonneg_left (hfirstB _ hY hlogY) (by positivity)
      _ = _:=by field_simp
  · refine hL2.trans ?_
    calc
      _≤(D*M/((B:ℝ)*(a*X)))^2*(K₂*(b*X)*(B:ℝ)^(1/4+ε)):=
        mul_le_mul_of_nonneg_left (hsecondB _ hY hlogY) (sq_nonneg _)
      _ = _:=by
        have hp:(B:ℝ)^(1/4+ε)=(B:ℝ)^(-7/4+ε)*(B:ℝ)^2:=by
          rw [← Real.rpow_natCast,← Real.rpow_add hB0]
          congr 1
          norm_num
          ring
        rw [hp]
        field_simp
end JD
end OAI

namespace OAI
namespace JD
open MeasureTheory
theorem xdE {F G H:ℝ → ℂ} {E:Set ℝ} {D:ℝ}
    (hE:MeasurableSet E) (hsub:E ⊆ Set.Ioc 0 1) (hD:0≤ D)
    (hF:Continuous F) (hG:Continuous G)
    (hH : ∀ θ ∈ E,‖H θ‖ ≤ D) :
    ‖∫ θ in E,F θ*G θ*H θ‖ ≤
      D/2*((∫ θ in (0:ℝ)..1,‖F θ‖^2)+(∫ θ in (0:ℝ)..1,‖G θ‖^2)):=by
  let U:ℝ → ℝ:=fun θ => D/2*(‖F θ‖^2+‖G θ‖^2)
  have hU:Continuous U:=continuous_const.mul ((hF.norm.pow 2).add (hG.norm.pow 2))
  have hU0 (θ:ℝ):0≤ U θ:=by dsimp [U]; positivity
  have hUi:IntegrableOn U (Set.Ioc 0 1):=(hU.intervalIntegrable 0 1).1
  have hUE:IntegrableOn U E:=hUi.mono_set hsub
  have hbound (θ:ℝ) (hθ:θ ∈ E) : ‖F θ*G θ*H θ‖ ≤ U θ:=by
    rw [norm_mul,norm_mul]
    calc
      _≤(‖F θ‖*‖G θ‖)*D:=mul_le_mul_of_nonneg_left (hH θ hθ) (by positivity)
      _≤ U θ:=by
        have h:=sq_nonneg (‖F θ‖-‖G θ‖)
        have hh : ‖F θ‖*‖G θ‖ ≤ (‖F θ‖^2+‖G θ‖^2)/2:=by nlinarith
        have hh':=mul_le_mul_of_nonneg_right hh hD
        dsimp [U]
        nlinarith
  calc
    _ ≤ ∫ θ in E,‖F θ*G θ*H θ‖:=norm_integral_le_integral_norm _
    _ ≤ ∫ θ in E,U θ:=integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun θ => norm_nonneg _)) hUE
      (by filter_upwards [ae_restrict_mem hE] with θ hθ; exact hbound θ hθ)
    _ ≤ ∫ θ in Set.Ioc 0 1,U θ:=setIntegral_mono_set hUi
      (Filter.Eventually.of_forall hU0) (Filter.Eventually.of_forall hsub)
    _ = _:=by
      rw [← intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1)]
      dsimp [U]
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add]
      · exact (hF.norm.pow 2).intervalIntegrable 0 1
      · exact (hG.norm.pow 2).intervalIntegrable 0 1
end JD
end OAI

namespace OAI
namespace JD
open MeasureTheory
theorem xmP {a b E:ℝ} {F G H K:ℝ → ℂ}
    (hab:a≤ b) (hE:0≤ E) (hF:Continuous F) (hG:Continuous G)
    (hH:Continuous H) (hK:Continuous K)
    (he : ∀ x ∈ Set.Icc a b,‖H x-K x‖ ≤ E) :
    ‖(∫ x in a..b,F x*G x*H x)-(∫ x in a..b,F x*G x*K x)‖ ≤
      E/2*((∫ x in a..b,‖F x‖^2)+(∫ x in a..b,‖G x‖^2)):=by
  rw [← intervalIntegral.integral_sub (f:=fun x => F x*G x*H x)
    (g:=fun x => F x*G x*K x)
    (((hF.mul hG).mul hH).intervalIntegrable a b)
    (((hF.mul hG).mul hK).intervalIntegrable a b)]
  have hbound (x:ℝ) (hx:x ∈ Set.Icc a b) :
      ‖F x*G x*H x-F x*G x*K x‖ ≤ E/2*(‖F x‖^2+‖G x‖^2):=by
    rw [← mul_sub,norm_mul,norm_mul]
    have hy : ‖F x‖*‖G x‖ ≤ (‖F x‖^2+‖G x‖^2)/2:=by
      nlinarith [sq_nonneg (‖F x‖-‖G x‖)]
    calc
      _≤(‖F x‖*‖G x‖)*E:=mul_le_mul_of_nonneg_left (he x hx) (by positivity)
      _ ≤ _:=by nlinarith [mul_le_mul_of_nonneg_right hy hE]
  have hi:IntervalIntegrable (fun x => E/2*(‖F x‖^2+‖G x‖^2)) volume a b:=
    (continuous_const.mul ((hF.norm.pow 2).add (hG.norm.pow 2))).intervalIntegrable a b
  calc
    _ ≤ ∫ x in a..b,E/2*(‖F x‖^2+‖G x‖^2):=
      intervalIntegral.norm_integral_le_of_norm_le hab
        (Filter.Eventually.of_forall (fun x hx => hbound x ⟨hx.1.le,hx.2⟩)) hi
    _ = _:=by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (f:=fun x => ‖F x‖^2) (g:=fun x => ‖G x‖^2)
        ((hF.norm.pow 2).intervalIntegrable a b) ((hG.norm.pow 2).intervalIntegrable a b)]
end JD
end OAI

namespace OAI
namespace JD
open Filter MeasureTheory Function Finset
open scoped Topology
noncomputable def xbF {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B j:ℕ) [NeZero j] (X:ℝ) (Q:ℕ) (K:(q:ℕ+) → ZMod (j*(q:ℕ)) → ℝ → E):E:=
  ∑ q ∈ xav (B^12),if (q:ℕ)≤ Q then
    ∑ h:ZMod (j*(q:ℕ)),if h.val.Coprime (q:ℕ) then
      ∫ x in (h.val:ℝ)/(j*(q:ℕ):ℕ)-(B:ℝ)^13/(j*X)..
        (h.val:ℝ)/(j*(q:ℕ):ℕ)+(B:ℝ)^13/(j*X),K q h x
    else 0 else 0
theorem xlk :
    ∀ᶠ B:ℕ in atTop,∀ X:ℝ,0 < X → (9/10:ℝ)*B≤ Real.log X →
      ∀ j:ℕ,∀ (_:NeZero j),∀ Q:ℕ,
      ∀ F G H:ℝ → ℂ,Continuous F → Continuous G → Continuous H →
      Periodic F 1 → Periodic G 1 → Periodic (fun x => F x*G x*H x) 1 →
      ∀ K:(q:ℕ+) → ZMod (j*(q:ℕ)) → ℝ → ℂ,
      (∀ q h,Continuous (K q h)) → ∀ E:ℝ,0≤ E →
      (∀ q ∈ xav (B^12),(q:ℕ)≤ Q →
        ∀ h:ZMod (j*(q:ℕ)),h.val.Coprime (q:ℕ) →
        ∀ x ∈ Set.Icc ((h.val:ℝ)/(j*(q:ℕ):ℕ)-(B:ℝ)^13/(j*X))
          ((h.val:ℝ)/(j*(q:ℕ):ℕ)+(B:ℝ)^13/(j*X)),‖H x-K q h x‖ ≤ E) →
      ‖(∫ x in xaK B j X Q,F x*G x*H x)-
        xbF B j X Q (fun q h x => F x*G x*K q h x)‖ ≤
        E/2*((∫ x in (0:ℝ)..1,‖F x‖^2)+(∫ x in (0:ℝ)..1,‖G x‖^2)):=by
  filter_upwards [xew,xlq] with B hsum hreal
  intro X hX hlog j hj Q F G H hF hG hH hpF hpG hp K hK E hE he
  let:NeZero j:=hj
  let U:ℝ → ℝ:=fun x => E/2*(‖F x‖^2+‖G x‖^2)
  have hU:Continuous U:=continuous_const.mul ((hF.norm.pow 2).add (hG.norm.pow 2))
  have hpU:Periodic U 1:=fun x => by dsimp [U]; rw [hpF x,hpG x]
  have hU0 : ∀ x,0≤ U x:=fun x => by dsimp [U]; positivity
  have hw:0≤(B:ℝ)^13/(j*X):=by positivity
  have hlocal (q:ℕ+) (hq:q ∈ xav (B^12)) (hqQ:(q:ℕ)≤ Q)
      (h:ZMod (j*(q:ℕ))) (hh:h.val.Coprime (q:ℕ)) :
      ‖(∫ x in (h.val:ℝ)/(j*(q:ℕ):ℕ)-(B:ℝ)^13/(j*X)..
          (h.val:ℝ)/(j*(q:ℕ):ℕ)+(B:ℝ)^13/(j*X),F x*G x*H x)-
        (∫ x in (h.val:ℝ)/(j*(q:ℕ):ℕ)-(B:ℝ)^13/(j*X)..
          (h.val:ℝ)/(j*(q:ℕ):ℕ)+(B:ℝ)^13/(j*X),F x*G x*K q h x)‖ ≤
        ∫ x in (h.val:ℝ)/(j*(q:ℕ):ℕ)-(B:ℝ)^13/(j*X)..
          (h.val:ℝ)/(j*(q:ℕ):ℕ)+(B:ℝ)^13/(j*X),U x:=by
    have hab:(h.val:ℝ)/(j*(q:ℕ):ℕ)-(B:ℝ)^13/(j*X) ≤
        (h.val:ℝ)/(j*(q:ℕ):ℕ)+(B:ℝ)^13/(j*X):=by linarith
    have hh':=xmP hab hE hF hG hH (hK q h) (he q hq hqQ h hh)
    simpa only [U,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (f:=fun x => ‖F x‖^2) (g:=fun x => ‖G x‖^2) ((hF.norm.pow 2).intervalIntegrable _ _)
        ((hG.norm.pow 2).intervalIntegrable _ _)] using hh'
  have hs : ‖xbF B j X Q (fun _ _ x => F x*G x*H x)-
      xbF B j X Q (fun q h x => F x*G x*K q h x)‖ ≤
      xbF B j X Q (fun _ _ x => U x):=by
    unfold xbF
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum (fun q hq => ?_))
    by_cases hqQ:(q:ℕ)≤ Q
    · simp only [if_pos hqQ,← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum (fun h _ => ?_))
      by_cases hh:h.val.Coprime (q:ℕ)
      · simpa only [if_pos hh] using hlocal q hq hqQ h hh
      · simp [hh]
    · simp [hqQ]
  have hset:xaK B j X Q ⊆ Set.Ioc 0 1:=
    (xev B j X Q).trans (by intro x hx; exact hx.1)
  have hi:IntegrableOn U (Set.Ioc 0 1):=(hU.intervalIntegrable 0 1).1
  calc
    _≤ xbF B j X Q (fun _ _ x => U x):=by
      rw [hsum X hX hlog j hj Q (fun x => F x*G x*H x) ((hF.mul hG).mul hH) hp]
      exact hs
    _ = ∫ x in xaK B j X Q,U x:=
      (hreal X hX hlog j hj Q U hU hpU).symm
    _ ≤ ∫ x in Set.Ioc 0 1,U x:=setIntegral_mono_set hi
      (Filter.Eventually.of_forall hU0) (Filter.Eventually.of_forall hset)
    _ = _:=by
      rw [← intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1)]
      dsimp [U]
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (f:=fun x => ‖F x‖^2) (g:=fun x => ‖G x‖^2)
        ((hF.norm.pow 2).intervalIntegrable 0 1) ((hG.norm.pow 2).intervalIntegrable 0 1)]
end JD
end OAI

namespace OAI
namespace JD
open Filter MeasureTheory Function Finset
open scoped Topology
theorem xex (B:ℕ) {a b X:ℝ}
    (ha:0≤ a) (hab:a≤ b) (hX:0 < X) {w:ℝ → ℝ}
    (hsupp : ∀ s,s≤ a ∨ b < s → w s=0) :
    Continuous (fun θ => xaq B X θ w):=by
  have heq:(fun θ => xaq B X θ w) =
      fun θ => ∑ n ∈ Ioc ⌊a*X⌋₊ ⌊b*X⌋₊,
        (xag B n:ℂ)*(w (n/X):ℂ)*xaa ((n:ℝ)*θ):=by
    funext θ
    exact xdj ha hab hX hsupp _ (by intro n hn; simp [hn])
  rw [heq]
  apply continuous_finsetSum
  intro n _
  exact continuous_const.mul (xbQ.comp (continuous_const.mul continuous_id))
theorem xlv (B j:ℕ) (X:ℝ) (w:ℝ → ℝ) :
    Periodic (fun θ => xaq B X (-(j:ℝ)*θ) w) 1:=by
  intro θ
  dsimp only
  have he : -(j:ℝ)*(θ+1) = -(j:ℝ)*θ+(-(j:ℤ):ℤ):=by push_cast; ring
  rw [he,xdf]
end JD
end OAI

namespace OAI
namespace JD
open Finset MeasureTheory
theorem xiJ (N:ℕ):(xav N).card≤ N+1:=by
  exact (Finset.card_subtype (fun n:ℕ => 0 < n) (range (N+1))).trans_le
    ((card_filter_le _ _).trans_eq (card_range _))
theorem xmr (N j:ℕ) [NeZero j] :
    (∑ q ∈ xav N,
      ∑ h:ZMod (j*(q:ℕ)),if h.val.Coprime (q:ℕ) then (1:ℝ) else 0) ≤
        (j:ℝ)*N*(N+1):=by
  simp_rw [xjV]
  calc
    _ ≤ ∑ _q ∈ xav N,(j:ℝ)*N:=by
      apply sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg j)
      exact_mod_cast (Nat.totient_le (n:=(q:ℕ))).trans
        ((xcr N q).mp hq)
    _=((xav N).card:ℝ)*((j:ℝ)*N):=by simp
    _≤(N+1)*((j:ℝ)*N):=by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast xiJ N
    _ = _:=by ring
theorem xjW (N j:ℕ) [NeZero j]
    (A C:(q:ℕ+) → ZMod (j*(q:ℕ)) → ℂ) {E:ℝ} (hE:0≤ E)
    (herror : ∀ q ∈ xav N,∀ h:ZMod (j*(q:ℕ)),
      h.val.Coprime (q:ℕ) → ‖A q h-C q h‖ ≤ E) :
    ‖(∑ q ∈ xav N,∑ h:ZMod (j*(q:ℕ)),
        if h.val.Coprime (q:ℕ) then A q h else 0)-
      (∑ q ∈ xav N,∑ h:ZMod (j*(q:ℕ)),
        if h.val.Coprime (q:ℕ) then C q h else 0)‖ ≤ (j:ℝ)*N*(N+1)*E:=by
  classical
  have heq:(∑ q ∈ xav N,∑ h:ZMod (j*(q:ℕ)),
        if h.val.Coprime (q:ℕ) then A q h else 0)-
      (∑ q ∈ xav N,∑ h:ZMod (j*(q:ℕ)),
        if h.val.Coprime (q:ℕ) then C q h else 0) =
      ∑ q ∈ xav N,∑ h:ZMod (j*(q:ℕ)),
        if h.val.Coprime (q:ℕ) then A q h-C q h else 0:=by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro h _
    split_ifs <;> simp
  rw [heq]
  calc
    _ ≤ ∑ q ∈ xav N,
        ∑ h:ZMod (j*(q:ℕ)),if h.val.Coprime (q:ℕ) then E else 0:=by
      refine (norm_sum_le _ _).trans (sum_le_sum (fun q hq => ?_))
      refine (norm_sum_le _ _).trans (sum_le_sum (fun h _ => ?_))
      split_ifs with hh
      · exact herror q hq h hh
      · simp
    _=(∑ q ∈ xav N,
        ∑ h:ZMod (j*(q:ℕ)),if h.val.Coprime (q:ℕ) then (1:ℝ) else 0)*E:=by
      simp only [sum_mul]
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro h _
      split_ifs <;> simp
    _ ≤ _:=mul_le_mul_of_nonneg_right (xmr N j) hE
end JD
end OAI

namespace OAI
namespace JD
open Filter MeasureTheory Function Finset
open scoped Topology
noncomputable def xbT (B j:ℕ) [NeZero j] (X:ℝ) (Q:ℕ)
    (F W:ℝ → ℂ) (a:ℕ+ → ℂ):ℂ:=
  (1/(j:ℂ))*∑ q ∈ xav (B^12),if (q:ℕ)≤ Q then
    ∑ h:ZMod (j*(q:ℕ)),if h.val.Coprime (q:ℕ) then a q*
      ∫ ξ in -(B:ℝ)^13..(B:ℝ)^13,
        F ((h.val:ℝ)/(j*(q:ℕ):ℕ)+ξ/((j:ℝ)*X))*W ξ
    else 0 else 0
theorem xll (B j:ℕ) [NeZero j] {X:ℝ} (hX:0 < X)
    (Q:ℕ) (F W:ℝ → ℂ) (a:ℕ+ → ℂ) :
    xbF B j X Q (fun q h x => F x*((X:ℂ)*a q*
      W ((j:ℝ)*X*(x-(h.val:ℝ)/(j*(q:ℕ):ℕ))))) =
      xbT B j X Q F W a:=by
  have hjR:(j:ℝ) ≠ 0:=by exact_mod_cast NeZero.ne j
  have hjC:(j:ℂ) ≠ 0:=by exact_mod_cast NeZero.ne j
  have hXC:(X:ℂ) ≠ 0:=by exact_mod_cast hX.ne'
  unfold xbF xbT
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  split_ifs with hq
  · rw [mul_sum]
    apply sum_congr rfl
    intro h _
    split_ifs
    · dsimp only
      have hc:=xhX hjR hX.ne'
        ((h.val:ℝ)/(j*(q:ℕ):ℕ)) ((B:ℝ)^13)
        (fun x => F x*((X:ℂ)*a q*W ((j:ℝ)*X*(x-(h.val:ℝ)/(j*(q:ℕ):ℕ)))))
      have he (ξ:ℝ):(j:ℝ)*X*
          ((h.val:ℝ)/(j*(q:ℕ):ℕ)+ξ/((j:ℝ)*X)-
            (h.val:ℝ)/(j*(q:ℕ):ℕ)) = ξ:=by field_simp; ring
      simp_rw [he] at hc
      have hm:(fun ξ:ℝ => F ((h.val:ℝ)/(j*(q:ℕ):ℕ)+ξ/((j:ℝ)*X))*
          ((X:ℂ)*a q*W ξ))=fun ξ => ((X:ℂ)*a q)*
            (F ((h.val:ℝ)/(j*(q:ℕ):ℕ)+ξ/((j:ℝ)*X))*W ξ):=by
        funext ξ
        ring
      rw [hm,intervalIntegral.integral_const_mul] at hc
      push_cast at hc ⊢
      have hs:=congrArg (fun z:ℂ => (X:ℂ)⁻¹*z) hc
      simp only [← mul_assoc,inv_mul_cancel₀ hXC,one_mul] at hs
      have hz:(X:ℂ)⁻¹*(j:ℂ)*X=j:=by field_simp
      rw [hz] at hs
      simp only [mul_assoc] at hs ⊢
      rw [one_div,hs,inv_mul_cancel_left₀ hjC]
    · simp
  · simp
theorem xlp :
    ∀ᶠ B:ℕ in atTop,∀ X:ℝ,0 < X → (9/10:ℝ)*B≤ Real.log X →
      ∀ j:ℕ,∀ (_:NeZero j),∀ Q:ℕ,
      ∀ F G H W:ℝ → ℂ,Continuous F → Continuous G → Continuous H → Continuous W →
      Periodic F 1 → Periodic G 1 → Periodic (fun x => F x*G x*H x) 1 →
      ∀ a:ℕ+ → ℂ,∀ E:ℝ,0≤ E →
      (∀ q ∈ xav (B^12),(q:ℕ)≤ Q →
        ∀ h:ZMod (j*(q:ℕ)),h.val.Coprime (q:ℕ) →
        ∀ ξ:ℝ,|ξ| ≤ (B:ℝ)^13 →
        ‖H ((h.val:ℝ)/(j*(q:ℕ):ℕ)+ξ/((j:ℝ)*X))-(X:ℂ)*a q*W ξ‖ ≤ E) →
      ‖(∫ x in xaK B j X Q,F x*G x*H x)-
        xbT B j X Q (fun x => F x*G x) W a‖ ≤
        E/2*((∫ x in (0:ℝ)..1,‖F x‖^2)+(∫ x in (0:ℝ)..1,‖G x‖^2)):=by
  filter_upwards [xlk] with B hB
  intro X hX hlog j hj Q F G H W hF hG hH hW hpF hpG hp a E hE he
  let:NeZero j:=hj
  have hjX:0 < (j:ℝ)*X:=mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne j)) hX
  have hh:=hB X hX hlog j hj Q F G H hF hG hH hpF hpG hp
    (fun q h x => (X:ℂ)*a q*W ((j:ℝ)*X*(x-(h.val:ℝ)/(j*(q:ℕ):ℕ))))
    (fun q h => continuous_const.mul (hW.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))) E hE (by
      intro q hq hqQ h hcop x hx
      let ξ:=(j:ℝ)*X*(x-(h.val:ℝ)/(j*(q:ℕ):ℕ))
      have hξ : |ξ| ≤ (B:ℝ)^13:=by
        apply abs_le.mpr
        constructor
        · dsimp [ξ]
          have ht:=mul_le_mul_of_nonneg_left hx.1 hjX.le
          have hc:(j:ℝ)*X*((B:ℝ)^13/(j*X))=(B:ℝ)^13:=
            mul_div_cancel₀ _ hjX.ne'
          nlinarith
        · dsimp [ξ]
          have ht:=mul_le_mul_of_nonneg_left hx.2 hjX.le
          have hc:(j:ℝ)*X*((B:ℝ)^13/(j*X))=(B:ℝ)^13:=
            mul_div_cancel₀ _ hjX.ne'
          nlinarith
      have hxξ:(h.val:ℝ)/(j*(q:ℕ):ℕ)+ξ/((j:ℝ)*X)=x:=by
        dsimp [ξ]
        rw [mul_div_cancel_left₀ _ hjX.ne']
        ring
      simpa only [hxξ] using he q hq hqQ h hcop ξ hξ)
  rw [xll B j hX Q (fun x => F x*G x) W a] at hh
  exact hh
end JD
end OAI

namespace OAI
namespace JD
open MeasureTheory Filter Set
theorem xgz (c:ℕ → ℝ) (H B:ℕ)
    (hB:0 < B) {a b X:ℝ} (hX:0 < X) (haX:1 < a*X) :
    ContinuousOn (fun s => xaf c H B (Real.log (s*X)/B)) (Icc a b):=by
  have hB0:(B:ℝ) ≠ 0:=by exact_mod_cast hB.ne'
  have heq:(fun s => xaf c H B (Real.log (s*X)/B)) =
      fun s => xap B*xbE c
        (Nat.primesLE (xab B)) (1/2) H (Real.log (s*X)):=by
    funext s
    simp only [xaf,mul_div_cancel₀ _ hB0]
  rw [heq]
  intro s hs
  have hsX:1 < s*X:=haX.trans_le (mul_le_mul_of_nonneg_right hs.1 hX.le)
  have hm:ContinuousAt (fun t:ℝ => t*X) s:=continuousAt_id.mul_const X
  have hl:ContinuousAt (fun t:ℝ => Real.log (t*X)) s:=
    ContinuousAt.comp (f:=fun t:ℝ => t*X) (x:=s)
      (Real.continuousAt_log (by linarith:s*X ≠ 0)) hm
  have hp:=ContinuousAt.comp (f:=fun t:ℝ => Real.log (t*X)) (x:=s)
    (xcZ c (Nat.primesLE (xab B)) (1/2) H
      (Real.log_pos hsX)) hl
  exact (continuousAt_const.mul hp).continuousWithinAt
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xfd (B:ℕ) :
    0 < xai (xae B) (1/2):=by
  unfold xai
  apply prod_pos
  intro p hp
  have hp2:(2:ℝ)≤ p:=by exact_mod_cast (xbV B p hp).two_le
  exact sub_pos.mpr ((div_lt_one (by linarith:(0:ℝ) < p)).mpr (by norm_num; linarith))
theorem xcn (c:ℕ → ℝ) (H B:ℕ) {s:ℝ}
    (hB:0 < B) (hs:0 < s) :
    xaf c H B s =
      (xap B/(xai (xae B) (1/2)*B))*
        xbK c (1/2) H B s:=by
  rw [xkS c (1/2) H B hB hs]
  unfold xaf
  have hQ:=(xfd B).ne'
  have hB0:(B:ℝ) ≠ 0:=by exact_mod_cast hB.ne'
  field_simp
theorem xfZ
    (hM:PI.xac)
    (hMP:PI.xau)
    (c:ℕ → ℝ) (hc:c 0=xao (1/2))
    {δ:ℝ} (hδ:0 < δ) (H:ℕ) :
    ∃ K:ℝ,0≤ K ∧ ∀ᶠ B:ℕ in atTop,∀ s:ℝ,δ≤ s →
      |xaf c H B s| ≤ K:=by
  obtain ⟨M,hM0,L,hbound⟩:=xet hM hMP c hc
    (by norm_num:(0:ℝ) < 1/2) (by norm_num:(1/2:ℝ)≤1/2) hδ H
  let J:ℝ:=(4:ℝ)^(1/2:ℝ)+1
  have hJ:0≤ J:=by dsimp [J]; positivity
  have hquot : ∀ᶠ B:ℕ in atTop,
      |xap B/(xai (xae B) (1/2)*B)| ≤ J:=by
    have hh:=(xda hM
      (by norm_num:(0:ℝ)≤1/2) (by norm_num:(1/2:ℝ)≤1)).abs
    have hpos:=Real.rpow_pos_of_pos (by norm_num:(0:ℝ) < 4) (1/2:ℝ)
    have he:=hh.eventually (eventually_le_nhds (lt_add_one |(4:ℝ)^(1/2:ℝ)|))
    simpa only [← xcM,abs_of_pos hpos] using he
  refine ⟨J*M,mul_nonneg hJ hM0,?_⟩
  filter_upwards [hbound,hquot,eventually_gt_atTop 0] with B hboundB hquotB hB
  intro s hs
  rw [xcn c H B hB (hδ.trans_le hs),abs_mul]
  exact mul_le_mul hquotB (hboundB.1 s hs) (abs_nonneg _) hJ
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
theorem xdz
    (hM:PI.xac)
    (hMP:PI.xau)
    (c:ℕ → ℝ) (hc:c 0=xao (1/2))
    {δ:ℝ} (hδ:0 < δ) (H:ℕ) :
    ∃ M L:ℝ,0≤ M ∧ 0≤ L ∧ ∀ᶠ B:ℕ in atTop,
      (∀ s:ℝ,δ≤ s → |xaf c H B s| ≤ M) ∧
      (∀ s t:ℝ,δ≤ s → δ≤ t →
        |xaf c H B s-xaf c H B t| ≤ L*|s-t|):=by
  obtain ⟨M,hM0,L,hbound⟩:=xet hM hMP c hc
    (by norm_num:(0:ℝ) < 1/2) (by norm_num:(1/2:ℝ)≤1/2) hδ H
  let J:ℝ:=(4:ℝ)^(1/2:ℝ)+1
  have hJ:0≤ J:=by dsimp [J]; positivity
  have hquot : ∀ᶠ B:ℕ in atTop,
      |xap B/(xai (xae B) (1/2)*B)| ≤ J:=by
    have hh:=(xda hM
      (by norm_num:(0:ℝ)≤1/2) (by norm_num:(1/2:ℝ)≤1)).abs
    have hpos:=Real.rpow_pos_of_pos (by norm_num:(0:ℝ) < 4) (1/2:ℝ)
    have he:=hh.eventually (eventually_le_nhds (lt_add_one |(4:ℝ)^(1/2:ℝ)|))
    simpa only [← xcM,abs_of_pos hpos] using he
  refine ⟨J*M,J*(L:ℝ),mul_nonneg hJ hM0,mul_nonneg hJ L.coe_nonneg,?_⟩
  filter_upwards [hbound,hquot,eventually_gt_atTop 0] with B hboundB hquotB hB
  constructor
  · intro s hs
    rw [xcn c H B hB (hδ.trans_le hs),abs_mul]
    exact mul_le_mul hquotB (hboundB.1 s hs) (abs_nonneg _) hJ
  · intro s t hs ht
    rw [xcn c H B hB (hδ.trans_le hs),
      xcn c H B hB (hδ.trans_le ht),← mul_sub,abs_mul]
    have hh:=hboundB.2.dist_le_mul s hs t ht
    rw [Real.dist_eq,Real.dist_eq] at hh
    calc
      _≤ J*((L:ℝ)*|s-t|):=mul_le_mul hquotB hh (abs_nonneg _) hJ
      _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open MeasureTheory Filter
noncomputable def xah (w:ℝ → ℝ) (ξ:ℝ):ℂ:=
  ∫ s:ℝ,(w s:ℂ)*xaa (-ξ*s)
theorem xdB {a b:ℝ} (hab:a≤ b)
    {w:ℝ → ℝ} (hsupp : ∀ s,s≤ a ∨ b < s → w s=0)
    (ρ:ℝ → ℂ) (ξ:ℝ) :
    (∫ s:ℝ,(w s:ℂ)*ρ s*xaa (-ξ*s)) =
      ∫ s in a..b,(w s:ℂ)*ρ s*xaa (-ξ*s):=by
  rw [intervalIntegral.integral_of_le hab]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  have h:s≤ a ∨ b < s:=by
    by_cases hsa:s≤ a
    · exact Or.inl hsa
    · exact Or.inr (lt_of_not_ge (fun hsb => hs ⟨lt_of_not_ge hsa,hsb⟩))
  simp only [hsupp s h,Complex.ofReal_zero,zero_mul]
theorem xga (c:ℕ → ℝ) (H B:ℕ)
    {X s δ L:ℝ} (hB:0 < B) (hX:0 < X) (hs:0 < s)
    (hx:δ≤ Real.log X/B) (hsx:δ≤ Real.log (s*X)/B)
    (hLip : ∀ u v:ℝ,δ≤ u → δ≤ v →
      |xaf c H B u-xaf c H B v| ≤ L*|u-v|) :
    |xaf c H B (Real.log (s*X)/B)-xaf c H B (Real.log X/B)| ≤
      L*|Real.log s|/B:=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hh:=hLip _ _ hsx hx
  have he:Real.log (s*X)/(B:ℝ)-Real.log X/B=Real.log s/B:=by
    rw [Real.log_mul hs.ne' hX.ne']
    ring
  simpa only [he,abs_div,abs_of_pos hB0,mul_div_assoc] using hh
theorem xgc (c:ℕ → ℝ) (H B:ℕ)
    {X a b δ M L R:ℝ} (hB:0 < B) (hX:0 < X) (ha:0 < a) (hab:a≤ b)
    (haX:1 < a*X) (hM:0≤ M) (hL:0≤ L)
    (hx:δ≤ Real.log X/B) (hsx : ∀ s ∈ Set.Icc a b,δ≤ Real.log (s*X)/B)
    (hLip : ∀ u v:ℝ,δ≤ u → δ≤ v →
      |xaf c H B u-xaf c H B v| ≤ L*|u-v|)
    {w:ℝ → ℝ} (hw:Continuous w) (hwb : ∀ s,|w s| ≤ M)
    (hsupp : ∀ s,s≤ a ∨ b < s → w s=0)
    (hlog : ∀ s ∈ Set.Icc a b,|Real.log s| ≤ R) (ξ:ℝ) :
    ‖xbI c H B X w ξ-
      (xaf c H B (Real.log X/B):ℂ)*xah w ξ‖ ≤
      (b-a)*M*(L*R/B):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  let f:ℝ → ℂ:=fun s => (w s:ℂ)*xaa (-ξ*s)
  let g:ℝ → ℂ:=fun s => (xaf c H B (Real.log (s*X)/B):ℂ)
  let d:ℂ:=(xaf c H B (Real.log X/B):ℂ)
  have hf:Continuous f:=(Complex.continuous_ofReal.comp hw).mul
    (xbQ.comp (continuous_const.mul continuous_id))
  have hg:ContinuousOn g (Set.Icc a b):=Complex.continuous_ofReal.comp_continuousOn
    (xgz c H B hB hX haX)
  have hi:IntervalIntegrable (fun s => f s*g s) volume a b:=
    (hf.continuousOn.mul hg).intervalIntegrable_of_Icc hab
  have hid:IntervalIntegrable (fun s => d*f s) volume a b:=
    (continuous_const.mul hf).intervalIntegrable a b
  have hc:xbI c H B X w ξ = ∫ s in a..b,f s*g s:=by
    rw [xbI,xdB hab hsupp]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp [f,g]
    ring
  have ht:xah w ξ = ∫ s in a..b,f s:=by
    simpa only [xah,mul_one,f] using
      xdB hab hsupp (fun _ => (1:ℂ)) ξ
  rw [hc,ht,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hi hid]
  have hbound : ∀ s ∈ Set.uIoc a b,‖f s*g s-d*f s‖ ≤ M*(L*R/B):=by
    intro s hs
    have hs' : s ∈ Set.Icc a b:=Set.uIcc_of_le hab ▸ Set.uIoc_subset_uIcc hs
    have he:=xga c H B hB hX (ha.trans_le hs'.1) hx
      (hsx s hs') hLip
    have he' : ‖g s-d‖ ≤ L*R/B:=by
      dsimp [g,d]
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact he.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hlog s hs') hL) hB0.le)
    have hfb : ‖f s‖ ≤ M:=by
      simpa only [f,norm_mul,xbo,mul_one,Complex.norm_real,Real.norm_eq_abs]
        using hwb s
    calc
      _ = ‖f s*(g s-d)‖:=by congr 1; ring
      _ = ‖f s‖*‖g s-d‖:=norm_mul _ _
      _ ≤ _:=mul_le_mul hfb he' (norm_nonneg _) hM
  have hh:=intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab),mul_comm (M*(L*R/B)),mul_assoc] using hh
end JD
end OAI

namespace OAI
namespace JD
open Filter MeasureTheory
open scoped Topology
theorem xdp {a b s:ℝ} (ha:0 < a) (hs:s ∈ Set.Icc a b) :
    |Real.log s| ≤ max |Real.log a| |Real.log b|:=by
  apply abs_le.mpr
  constructor
  · have hl:=Real.log_le_log ha hs.1
    have hm:=le_max_left |Real.log a| |Real.log b|
    linarith [neg_abs_le (Real.log a)]
  · exact (Real.log_le_log (ha.trans_le hs.1) hs.2).trans
      ((le_abs_self _).trans (le_max_right _ _))
theorem xgd
    (hM:PI.xac)
    (hMP:PI.xau)
    (c:ℕ → ℝ) (hc:c 0=xao (1/2)) (H:ℕ)
    {a b:ℝ} (ha:0 < a) (hab:a≤ b) :
    ∃ C:ℝ,0≤ C ∧ ∀ᶠ B:ℕ in atTop,∀ X:ℝ,0 < X →
      (9/10:ℝ)*B≤ Real.log X → ∀ (w:ℝ → ℝ) (M:ℝ),0≤ M →
      Continuous w → (∀ s,|w s| ≤ M) →
      (∀ s,s≤ a ∨ b < s → w s=0) → ∀ ξ:ℝ,
      ‖xbI c H B X w ξ-
        (xaf c H B (Real.log X/B):ℂ)*xah w ξ‖ ≤ C*M/B:=by
  obtain ⟨_,L,_,hL,hreg⟩:=xdz hM hMP c hc
    (by norm_num:(0:ℝ) < 1/2) H
  let R:=max |Real.log a| |Real.log b|
  have hR:0≤ R:=(abs_nonneg _).trans (le_max_left _ _)
  refine ⟨(b-a)*L*R,by positivity,?_⟩
  filter_upwards [hreg,xco ha,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (5*R/2)] with B hregB hwindow hB hBR
  intro X hX hlog w M hM0 hw hwb hsupp ξ
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hx:(1/2:ℝ)≤ Real.log X/B:=(le_div_iff₀ hB0).mpr (by linarith)
  have hsx : ∀ s ∈ Set.Icc a b,(1/2:ℝ)≤ Real.log (s*X)/B:=by
    intro s hs
    rw [le_div_iff₀ hB0,Real.log_mul (ha.trans_le hs.1).ne' hX.ne']
    have hl:=xdp ha hs
    change |Real.log s| ≤ R at hl
    linarith [neg_abs_le (Real.log s)]
  have hh:=xgc c H B hB hX ha hab
    (lt_of_lt_of_le (by norm_num) (hwindow X hX hlog).1) hM0 hL
    hx hsx hregB.2 hw hwb hsupp (fun s hs => xdp ha hs) ξ
  exact hh.trans_eq (by ring)
end JD
end OAI

namespace OAI
namespace JD
open Filter MeasureTheory
open scoped Topology ArithmeticFunction.Moebius
theorem xdU (q:ℕ) [NeZero q] :
    ‖(μ q:ℂ)/(q.totient:ℂ)‖ ≤ 1:=by
  have hφ:(1:ℝ)≤ q.totient:=by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hm : ‖(μ q:ℂ)‖ ≤ 1:=by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=q)
  rw [norm_div,Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right hm (by positivity)).trans
    ((div_le_one (by linarith:(0:ℝ) < q.totient)).mpr hφ)
theorem xgq
    (hSD:PI.xar)
    (hSW:PI.xaA)
    (hM:PI.xac)
    (hMP:PI.xau) :
    ∃ c:ℕ → ℝ,c 0=xao (1/2) ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K:ℝ,0≤ K ∧ ∀ a b:ℝ,0 < a → a≤ b →
      ∃ C:ℝ,0≤ C ∧ ∀ᶠ B:ℕ in atTop,∀ X:ℝ,0 < X →
      Real.log X ∈ Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B) →
      ∀ (j q:ℕ) [NeZero j] [NeZero q] [NeZero (j*q)],
      (q:ℝ)≤(B:ℝ)^(15:ℝ) → ∀ (t:Fin j) (r:Fin q),r.val.Coprime q →
      ∀ (w w' : ℝ → ℝ) (M N ξ:ℝ),0≤ M → 0≤ N →
      (∀ x,HasDerivAt w (w' x) x) → Continuous w' →
      (∀ x,|w x| ≤ M) → (∀ x,|w' x| ≤ N) →
      (∀ x,x≤ a ∨ b < x → w x=0) → |ξ| ≤ (B:ℝ)^(14:ℝ) →
      ‖xaq B X (-(j:ℝ)*
          (((xba j q (t,r)).val:ℝ)/(j*q:ℕ)+ξ/((j:ℝ)*X))) w -
        (X:ℂ)*((μ q:ℂ)/(q.totient:ℂ))*
          ((xaf c H B (Real.log X/B):ℂ)*xah w ξ)‖ ≤
        X*((K*b*(2*M+(N+2*Real.pi*M)*(b-a)))*(B:ℝ)^(-50:ℝ)+C*M/B):=by
  obtain ⟨c,hc,hcpos,H,K,hK,hcoeff⟩:=xgt hSD hSW hM
  refine ⟨c,hc,hcpos,H,K,hK,?_⟩
  intro a b ha hab
  obtain ⟨C,hC,hfreeze⟩:=xgd hM hMP c hc H ha hab
  refine ⟨C,hC,?_⟩
  filter_upwards [hcoeff a b ha hab,hfreeze] with B hcoeffB hfreezeB
  intro X hX hlog j q _ _ _ hq t r hr w w' M N ξ hM0 hN0 hw hw' hwb hw'b hsupp hξ
  have hfirst:=hcoeffB X hX hlog j q hq t r hr w w' M N ξ hM0 hN0
    hw hw' hwb hw'b hsupp hξ
  have hsecond:=hfreezeB X hX hlog.1 w M hM0
    (continuous_iff_continuousAt.mpr (fun x => (hw x).continuousAt)) hwb hsupp ξ
  have hnorm : ‖(X:ℂ)*((μ q:ℂ)/(q.totient:ℂ))‖ ≤ X:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hX]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (xdU q) hX.le
  calc
    _ ≤ ‖xaq B X (-(j:ℝ)*
          (((xba j q (t,r)).val:ℝ)/(j*q:ℕ)+ξ/((j:ℝ)*X))) w -
        (X:ℂ)*((μ q:ℂ)/(q.totient:ℂ))*xbI c H B X w ξ‖+
        ‖(X:ℂ)*((μ q:ℂ)/(q.totient:ℂ))*xbI c H B X w ξ-
          (X:ℂ)*((μ q:ℂ)/(q.totient:ℂ))*
            ((xaf c H B (Real.log X/B):ℂ)*xah w ξ)‖:=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _≤(K*b*(2*M+(N+2*Real.pi*M)*(b-a)))*X*(B:ℝ)^(-50:ℝ)+X*(C*M/B):=by
      apply add_le_add hfirst
      rw [← mul_sub,norm_mul]
      exact mul_le_mul hnorm hsecond (norm_nonneg _) hX.le
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open MeasureTheory
open scoped FourierTransform SchwartzMap
theorem xdi (w:ℝ → ℝ) :
    xah w = 𝓕 (fun s => (w s:ℂ)):=by
  funext ξ
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun s => by
    dsimp [xaa]
    have he:((2*Real.pi*(-ξ*s):ℝ):ℂ)*Complex.I =
        ((-2*Real.pi*s*ξ:ℝ):ℂ)*Complex.I:=by push_cast; ring
    rw [he]
    ring)
theorem xkW (w:𝓢(ℝ,ℝ)) (k:ℕ) :
    Integrable (fun ξ:ℝ => |ξ|^k*‖xah w ξ‖):=by
  let f:𝓢(ℝ,ℂ):=w.postcompCLM Complex.ofRealCLM
  have he:xah w=(⇑(𝓕 f:𝓢(ℝ,ℂ))):=by
    rw [xdi,SchwartzMap.fourier_coe]
    rfl
  rw [he]
  simpa only [Real.norm_eq_abs] using (𝓕 f:𝓢(ℝ,ℂ)).integrable_pow_mul volume k
theorem xde (w:𝓢(ℝ,ℝ)) :
    Integrable (xah w):=by
  let f:𝓢(ℝ,ℂ):=w.postcompCLM Complex.ofRealCLM
  have he:xah w=(⇑(𝓕 f:𝓢(ℝ,ℂ))):=by
    rw [xdi,SchwartzMap.fourier_coe]
    rfl
  rw [he]
  exact (𝓕 f:𝓢(ℝ,ℂ)).integrable
end JD
end OAI

namespace OAI
namespace JD
open Filter MeasureTheory Function
open scoped Topology ArithmeticFunction.Moebius SchwartzMap FourierTransform
theorem xkV (w:𝓢(ℝ,ℝ)):Continuous (xah w):=by
  let f:𝓢(ℝ,ℂ):=w.postcompCLM Complex.ofRealCLM
  have he:xah w=(⇑(𝓕 f:𝓢(ℝ,ℂ))):=by
    rw [xdi,SchwartzMap.fourier_coe]
    rfl
  rw [he]
  exact (𝓕 f:𝓢(ℝ,ℂ)).continuous
theorem xgr
    (hSD:PI.xar)
    (hSW:PI.xaA)
    (hM:PI.xac)
    (hMP:PI.xau) :
    ∃ c:ℕ → ℝ,c 0=xao (1/2) ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K:ℝ,0≤ K ∧ ∀ a b:ℝ,0 < a → a≤ b →
      ∃ C:ℝ,0≤ C ∧ ∀ᶠ B:ℕ in atTop,∀ X:ℝ,0 < X →
      Real.log X ∈ Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B) →
      ∀ j:ℕ,∀ (_:NeZero j),∀ Q:ℕ,
      ∀ (w:𝓢(ℝ,ℝ)) (w' : ℝ → ℝ) (M N:ℝ),0≤ M → 0≤ N →
      (∀ x,HasDerivAt w (w' x) x) → Continuous w' →
      (∀ x,|w x| ≤ M) → (∀ x,|w' x| ≤ N) →
      (∀ x,x≤ a ∨ b < x → w x=0) →
      ∀ F G:ℝ → ℂ,Continuous F → Continuous G → Periodic F 1 → Periodic G 1 →
      ‖(∫ x in xaK B j X Q,
          F x*G x*xaq B X (-(j:ℝ)*x) w)-
        xbT B j X Q (fun x => F x*G x) ((fun ξ => (xaf c H B (Real.log X/B):ℂ)*xah w ξ))
          (fun q => (μ (q:ℕ):ℂ)/((q:ℕ).totient:ℂ))‖ ≤
        (X*((K*b*(2*M+(N+2*Real.pi*M)*(b-a)))*(B:ℝ)^(-50:ℝ)+C*M/B))/2*
          ((∫ x in (0:ℝ)..1,‖F x‖^2)+(∫ x in (0:ℝ)..1,‖G x‖^2)):=by
  obtain ⟨c,hc,hcpos,H,K,hK,hcoeff⟩:=xgq hSD hSW hM hMP
  refine ⟨c,hc,hcpos,H,K,hK,?_⟩
  intro a b ha hab
  obtain ⟨C,hC,hcoeff⟩:=hcoeff a b ha hab
  refine ⟨C,hC,?_⟩
  filter_upwards [hcoeff,xlp,eventually_ge_atTop 1]
    with B hcoeffB happrox hB
  intro X hX hlog j hj Q w w' M N hM0 hN0 hw hw' hwb hw'b hsupp F G hF hG hpF hpG
  let:NeZero j:=hj
  have hB1:(1:ℝ)≤ B:=by exact_mod_cast hB
  have hCoeff:Continuous (fun x => xaq B X (-(j:ℝ)*x) w):=
    (xex B ha.le hab hX hsupp).comp
      (continuous_const.mul continuous_id)
  have hW:Continuous (fun ξ => (xaf c H B (Real.log X/B):ℂ)*xah w ξ):=
    continuous_const.mul (xkV w)
  let D:ℝ:=K*b*(2*M+(N+2*Real.pi*M)*(b-a))
  have hD:0≤ D:=by dsimp [D]; have hb:=ha.trans_le hab; positivity
  have hbound:=happrox X hX hlog.1 j hj Q F G
    (fun x => xaq B X (-(j:ℝ)*x) w)
    ((fun ξ => (xaf c H B (Real.log X/B):ℂ)*xah w ξ)) hF hG hCoeff hW hpF hpG
    ((hpF.mul hpG).mul (xlv B j X w))
    (fun q => (μ (q:ℕ):ℂ)/((q:ℕ).totient:ℂ))
    (X*(D*(B:ℝ)^(-50:ℝ)+C*M/B)) (by positivity) (by
      intro q hq _hqQ h hh ξ hξ
      have hq12:(q:ℝ)≤(B:ℝ)^12:=by
        exact_mod_cast (xcr (B^12) q).mp hq
      have hq15:(q:ℝ)≤(B:ℝ)^(15:ℝ):=by
        rw [Real.rpow_ofNat]
        exact hq12.trans (pow_le_pow_right₀ hB1 (by norm_num:12≤15))
      have hξ14 : |ξ| ≤ (B:ℝ)^(14:ℝ):=by
        rw [Real.rpow_ofNat]
        exact hξ.trans (pow_le_pow_right₀ hB1 (by norm_num:13≤14))
      let p:=(xba j (q:ℕ)).symm h
      have he:xba j (q:ℕ) p=h:=(xba j (q:ℕ)).apply_symm_apply h
      have hr:p.2.val.Coprime (q:ℕ):=
        (xcE p.1 p.2).mp (by rw [he]; exact hh)
      have ht:=hcoeffB X hX hlog j (q:ℕ) hq15 p.1 p.2 hr
        w w' M N ξ hM0 hN0 hw hw' hwb hw'b hsupp hξ14
      rw [he] at ht
      exact ht)
  exact hbound
end JD
end OAI

namespace OAI
namespace JD
open MeasureTheory
open scoped SchwartzMap
theorem xiw {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f:ℝ → E} (hf:Integrable f) (k:ℕ)
    (hk:Integrable (fun x:ℝ => |x|^k*‖f x‖)) {R:ℝ} (hR:0 < R) :
    (∫ x in {x:ℝ | R < |x|},‖f x‖)≤(R^k)⁻¹*(∫ x:ℝ,|x|^k*‖f x‖):=by
  let S:Set ℝ:={x | R < |x|}
  have hS:MeasurableSet S:=(isOpen_lt continuous_const continuous_abs).measurableSet
  have hpoint (x:ℝ) (hx:x ∈ S) : ‖f x‖ ≤ (R^k)⁻¹*(|x|^k*‖f x‖):=by
    have hp:R^k ≤ |x|^k:=pow_le_pow_left₀ hR.le hx.le k
    calc
      _=(R^k)⁻¹*(R^k*‖f x‖):=by rw [inv_mul_cancel_left₀ (pow_pos hR k).ne']
      _ ≤ _:=mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (inv_nonneg.mpr (pow_nonneg hR.le k))
  calc
    _ ≤ ∫ x in S,(R^k)⁻¹*(|x|^k*‖f x‖):=
      setIntegral_mono_on hf.norm.integrableOn (hk.const_mul _).integrableOn hS hpoint
    _=(R^k)⁻¹*(∫ x in S,|x|^k*‖f x‖):=integral_const_mul _ _
    _≤(R^k)⁻¹*(∫ x:ℝ,|x|^k*‖f x‖):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact setIntegral_le_integral hk (Filter.Eventually.of_forall (fun x => by positivity))
theorem xkX (w:𝓢(ℝ,ℝ)) (k:ℕ) {R:ℝ} (hR:0 < R) :
    (∫ ξ in {ξ:ℝ | R < |ξ|},‖xah w ξ‖) ≤
      (R^k)⁻¹*(∫ ξ:ℝ,|ξ|^k*‖xah w ξ‖):=
  xiw (xde w) k
    (xkW w k) hR
end JD
end OAI

namespace OAI
namespace JD
open MeasureTheory Set
open scoped SchwartzMap
theorem xkY (w:𝓢(ℝ,ℝ)) (F:ℝ → ℂ)
    (hF:Continuous F) {M R:ℝ} (hM:0≤ M) (hR:0 < R)
    (hbound : ∀ ξ,‖F ξ‖ ≤ M) (k:ℕ) :
    ‖(∫ ξ:ℝ,xah w ξ*F ξ)-
      (∫ ξ in -R..R,xah w ξ*F ξ)‖ ≤
      M*(R^k)⁻¹*(∫ ξ:ℝ,|ξ|^k*‖xah w ξ‖):=by
  let f:=fun ξ:ℝ => xah w ξ*F ξ
  have hf:Integrable f:=(xde w).mul_bdd
    hF.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hsplit:=integral_add_compl (s:=Icc (-R) R) measurableSet_Icc hf
  have hi:(∫ ξ in -R..R,f ξ) = ∫ ξ in Icc (-R) R,f ξ:=by
    rw [intervalIntegral.integral_of_le (by linarith),integral_Icc_eq_integral_Ioc]
  have hs:(Icc (-R) R)ᶜ = {ξ:ℝ | R < |ξ|}:=by
    ext ξ
    simp only [mem_compl_iff,mem_Icc,mem_ofPred_eq,not_and_or,not_le,lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
  change ‖(∫ ξ:ℝ,f ξ)-(∫ ξ in -R..R,f ξ)‖ ≤ _
  rw [hi,← hsplit,add_sub_cancel_left,hs]
  calc
    _ ≤ ∫ ξ in {ξ:ℝ | R < |ξ|},M*‖xah w ξ‖:=by
      apply norm_integral_le_of_norm_le ((xde w).norm.const_mul M).integrableOn
      filter_upwards [] with ξ
      dsimp [f]
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hbound ξ) (norm_nonneg _)).trans_eq (mul_comm _ _)
    _=M*(∫ ξ in {ξ:ℝ | R < |ξ|},‖xah w ξ‖):=integral_const_mul _ _
    _≤ M*((R^k)⁻¹*(∫ ξ:ℝ,|ξ|^k*‖xah w ξ‖)):=
      mul_le_mul_of_nonneg_left (xkX w k hR) hM
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Finset MeasureTheory
open scoped SchwartzMap
noncomputable def xbn (B j:ℕ) [NeZero j] (X:ℝ) (Q:ℕ)
    (F W:ℝ → ℂ) (a:ℕ+ → ℂ):ℂ:=
  (1/(j:ℂ))*∑ q ∈ xav (B^12),if (q:ℕ)≤ Q then
    ∑ h:ZMod (j*(q:ℕ)),if h.val.Coprime (q:ℕ) then a q*
      ∫ ξ:ℝ,F ((h.val:ℝ)/(j*(q:ℕ):ℕ)+ξ/((j:ℝ)*X))*W ξ
    else 0 else 0
theorem xlj {B j:ℕ} [NeZero j] (hB:0 < B)
    (X:ℝ) (Q:ℕ) (F:ℝ → ℂ) (hF:Continuous F)
    (w:𝓢(ℝ,ℝ)) (a:ℕ+ → ℂ) (ha : ∀ q,‖a q‖ ≤ 1)
    {M:ℝ} (hM:0≤ M) (hbound : ∀ x,‖F x‖ ≤ M) (k:ℕ) :
    ‖xbn B j X Q F (xah w) a-
      xbT B j X Q F (xah w) a‖ ≤
      ((B^12:ℕ):ℝ)*((B^12:ℕ)+1)*
        (M*(((B:ℝ)^13)^k)⁻¹*(∫ ξ:ℝ,|ξ|^k*‖xah w ξ‖)):=by
  classical
  let E:=M*(((B:ℝ)^13)^k)⁻¹*(∫ ξ:ℝ,|ξ|^k*‖xah w ξ‖)
  have hE:0≤ E:=by dsimp [E]; positivity
  let I:=fun q:ℕ+ => fun h:ZMod (j*(q:ℕ)) =>
    ∫ ξ:ℝ,F ((h.val:ℝ)/(j*(q:ℕ):ℕ)+ξ/((j:ℝ)*X))*xah w ξ
  let J:=fun q:ℕ+ => fun h:ZMod (j*(q:ℕ)) =>
    ∫ ξ in -(B:ℝ)^13..(B:ℝ)^13,
      F ((h.val:ℝ)/(j*(q:ℕ):ℕ)+ξ/((j:ℝ)*X))*xah w ξ
  have hlocal (q:ℕ+) (h:ZMod (j*(q:ℕ))) : ‖I q h-J q h‖ ≤ E:=by
    have hh:=xkY w
      (fun ξ:ℝ => F ((h.val:ℝ)/(j*(q:ℕ):ℕ)+ξ/((j:ℝ)*X)))
      (hF.comp (continuous_const.add (continuous_id.div_const _))) hM
      (pow_pos (show (0:ℝ) < B by exact_mod_cast hB) 13) (fun ξ => hbound _) k
    simpa only [I,J,E,mul_comm] using hh
  have hsum:=xjW (B^12) j
    (fun q h => if (q:ℕ)≤ Q then a q*I q h else 0)
    (fun q h => if (q:ℕ)≤ Q then a q*J q h else 0) hE (by
      intro q _ h _
      by_cases hq:(q:ℕ)≤ Q
      · simp only [hq,ite_true,← mul_sub,norm_mul]
        exact (mul_le_mul (ha q) (hlocal q h) (norm_nonneg _) (by norm_num)).trans_eq (one_mul E)
      · simp only [hq,ite_false,sub_self,norm_zero]
        exact hE)
  have hnormalize (V:(q:ℕ+) → ZMod (j*(q:ℕ)) → ℂ) :
      (∑ q ∈ xav (B^12),if (q:ℕ)≤ Q then
        ∑ h:ZMod (j*(q:ℕ)),if h.val.Coprime (q:ℕ) then a q*V q h else 0 else 0) =
      ∑ q ∈ xav (B^12),
        ∑ h:ZMod (j*(q:ℕ)),if h.val.Coprime (q:ℕ) then
          (if (q:ℕ)≤ Q then a q*V q h else 0) else 0:=by
    apply sum_congr rfl
    intro q _
    by_cases hq:(q:ℕ)≤ Q <;> simp [hq]
  change ‖(1/(j:ℂ))*(∑ q ∈ xav (B^12),if (q:ℕ)≤ Q then
      ∑ h:ZMod (j*(q:ℕ)),if h.val.Coprime (q:ℕ) then a q*I q h else 0 else 0)-
    (1/(j:ℂ))*(∑ q ∈ xav (B^12),if (q:ℕ)≤ Q then
      ∑ h:ZMod (j*(q:ℕ)),if h.val.Coprime (q:ℕ) then a q*J q h else 0 else 0)‖ ≤ _
  rw [hnormalize I,hnormalize J,← mul_sub,norm_mul,norm_div,norm_one,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  have hj:(j:ℝ) ≠ 0:=by exact_mod_cast NeZero.ne j
  dsimp [E]
  field_simp
end JD
end OAI

namespace OAI
namespace JD
open Finset MeasureTheory
open scoped SchwartzMap
theorem xmq (c:ℝ) (w:𝓢(ℝ,ℝ)) (ξ:ℝ) :
    xah (⇑(c • w:𝓢(ℝ,ℝ))) ξ=(c:ℂ)*xah w ξ:=by
  unfold xah
  change (∫ s:ℝ,((c*w s:ℝ):ℂ)*xaa (-ξ*s)) =
    (c:ℂ)*(∫ s:ℝ,(w s:ℂ)*xaa (-ξ*s))
  simp only [Complex.ofReal_mul,mul_assoc]
  exact integral_const_mul _ _
theorem xhw {B j:ℕ} [NeZero j] (hB:0 < B)
    (X:ℝ) (Q:ℕ) (F:ℝ → ℂ) (hF:Continuous F)
    (w:𝓢(ℝ,ℝ)) (d:ℝ) (a:ℕ+ → ℂ) (ha : ∀ q,‖a q‖ ≤ 1)
    {M:ℝ} (hM:0≤ M) (hbound : ∀ x,‖F x‖ ≤ M) (k:ℕ) :
    ‖xbn B j X Q F (fun ξ => (d:ℂ)*xah w ξ) a-
      xbT B j X Q F (fun ξ => (d:ℂ)*xah w ξ) a‖ ≤
      ((B^12:ℕ):ℝ)*((B^12:ℕ)+1)*
        (M*(((B:ℝ)^13)^k)⁻¹*|d| *(∫ ξ:ℝ,|ξ|^k*‖xah w ξ‖)):=by
  have he:=xlj (j:=j) hB X Q F hF (d • w) a ha hM hbound k
  have hscale:xah (⇑(d • w:𝓢(ℝ,ℝ)))=fun ξ => (d:ℂ)*xah w ξ:=
    funext (xmq d w)
  rw [hscale] at he
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at he
  have hi:(∫ ξ:ℝ,|ξ|^k*(|d| *‖xah w ξ‖)) =
      |d| *(∫ ξ:ℝ,|ξ|^k*‖xah w ξ‖):=by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun ξ => by ring)
  rw [hi] at he
  exact he.trans_eq (by ring)
end JD
end OAI

namespace OAI
namespace JD
open Filter MeasureTheory Function
open scoped Topology ArithmeticFunction.Moebius SchwartzMap
theorem xgp
    (hSD:PI.xar)
    (hSW:PI.xaA)
    (hM:PI.xac)
    (hMP:PI.xau) :
    ∃ c:ℕ → ℝ,c 0=xao (1/2) ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K:ℝ,0≤ K ∧ ∀ a b:ℝ,0 < a → a≤ b →
      ∃ C:ℝ,0≤ C ∧ ∀ᶠ B:ℕ in atTop,∀ X:ℝ,0 < X →
      Real.log X ∈ Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B) →
      ∀ j:ℕ,∀ (_:NeZero j),∀ Q:ℕ,
      ∀ (w:𝓢(ℝ,ℝ)) (w' : ℝ → ℝ) (M N:ℝ),0≤ M → 0≤ N →
      (∀ x,HasDerivAt w (w' x) x) → Continuous w' →
      (∀ x,|w x| ≤ M) → (∀ x,|w' x| ≤ N) →
      (∀ x,x≤ a ∨ b < x → w x=0) →
      ∀ F G:ℝ → ℂ,Continuous F → Continuous G → Periodic F 1 → Periodic G 1 →
      ∀ MF MG:ℝ,0≤ MF → 0≤ MG → (∀ x,‖F x‖ ≤ MF) → (∀ x,‖G x‖ ≤ MG) →
      ‖(∫ x in xaK B j X Q,
          F x*G x*xaq B X (-(j:ℝ)*x) w)-
        xbn B j X Q (fun x => F x*G x) ((fun ξ => (xaf c H B (Real.log X/B):ℂ)*xah w ξ))
          (fun q => (μ (q:ℕ):ℂ)/((q:ℕ).totient:ℂ))‖ ≤
        (X*((K*b*(2*M+(N+2*Real.pi*M)*(b-a)))*(B:ℝ)^(-50:ℝ)+C*M/B))/2*
          ((∫ x in (0:ℝ)..1,‖F x‖^2)+(∫ x in (0:ℝ)..1,‖G x‖^2))+
        ((B^12:ℕ):ℝ)*((B^12:ℕ)+1)*
          ((MF*MG)*(((B:ℝ)^13)^10)⁻¹*|xaf c H B (Real.log X/B)| *
            (∫ ξ:ℝ,|ξ|^10*‖xah w ξ‖)):=by
  obtain ⟨c,hc,hcpos,H,K,hK,hsmall⟩:=xgr hSD hSW hM hMP
  refine ⟨c,hc,hcpos,H,K,hK,?_⟩
  intro a b ha hab
  obtain ⟨C,hC,hsmall⟩:=hsmall a b ha hab
  refine ⟨C,hC,?_⟩
  filter_upwards [hsmall,eventually_ge_atTop 1] with B hs hB
  intro X hX hlog j hj Q w w' M N hM0 hN0 hw hw' hwb hw'b hsupp F G hF hG hpF hpG
    MF MG hMF hMG hFb hGb
  let:NeZero j:=hj
  have hBpos:0 < B:=by omega
  have he:=hs X hX hlog j hj Q w w' M N hM0 hN0 hw hw' hwb hw'b hsupp F G hF hG hpF hpG
  have ht:=xhw (j:=j) hBpos X Q (fun x => F x*G x) (hF.mul hG) w
    (xaf c H B (Real.log X/B))
    (fun q => (μ (q:ℕ):ℂ)/((q:ℕ).totient:ℂ))
    (fun q => xdU (q:ℕ))
    (mul_nonneg hMF hMG) (fun x => by
      rw [norm_mul]
      exact mul_le_mul (hFb x) (hGb x) (norm_nonneg _) hMF) 10
  rw [norm_sub_rev] at ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he ht)
end JD
end OAI

namespace OAI
namespace JD
open Finset
open scoped ComplexConjugate
theorem xho (s:Finset ℕ) (c:ℕ → ℝ) (θ:ℝ) :
    xaJ s (fun n => (c n:ℂ)) (-θ) =
      conj (xaJ s (fun n => (c n:ℂ)) θ):=by
  unfold xaJ
  rw [map_sum]
  apply sum_congr rfl
  intro n _
  rw [map_mul,Complex.conj_ofReal,xbM]
  congr 2
  ring
theorem xcO (B:ℕ) (a b X:ℝ)
    (g:Finset ℕ → ℝ) (w:ℝ → ℝ) (θ:ℝ) :
    ‖xas B a b X g w (-θ)‖ = ‖xas B a b X g w θ‖:=by
  unfold xas
  rw [xho]
  exact Complex.norm_conj _
theorem xbA (B:ℕ) (a b X:ℝ)
    (g:Finset ℕ → ℝ) (w:ℝ → ℝ) :
    Continuous (xas B a b X g w):=
  xhn _ _
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xaL (P:Finset ℕ) (g:(P → Bool) → ℝ)
    (S:Finset ℕ):ℝ:=g (fun p => decide (p.val ∈ S))
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter MeasureTheory Function
open scoped Topology SchwartzMap ArithmeticFunction.Moebius
theorem xhb (B:ℕ) (a b N:ℝ)
    (g:Finset ℕ → ℝ) (w:ℝ → ℝ) :
    Periodic (xas B a b N g w) 1:=xhr _ _
theorem xha (B:ℕ) (a b N:ℝ)
    (g:Finset ℕ → ℝ) (w:ℝ → ℝ) :
    Periodic (fun θ => xas B a b N g w (-θ)) 1:=by
  intro θ
  change xaJ _ _ (-(θ+1))=xaJ _ _ (-θ)
  have he : -(θ+1) = -θ+((-1:ℤ):ℝ):=by push_cast; ring
  rw [he,xdH]
theorem xhd
    (hSD:PI.xar)
    (hSW:PI.xaA)
    (hM:PI.xac)
    (hMP:PI.xau)
    {a b l u:ℝ} (ha:0 < a) (hab:a≤ b) (hl:0 < l) (hlu:l≤ u) :
    ∃ c:ℕ → ℝ,c 0=xao (1/2) ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K C C₁ C₂:ℝ,0≤ K ∧ 0≤ C ∧ 0≤ C₁ ∧ 0≤ C₂ ∧
      ∀ᶠ B:ℕ in atTop,∀ T X:ℝ,0 < T → 0 < X →
      Real.log X ∈ Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B) →
      Real.log (T*X) ∈ Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B) →
      ∀ j:ℕ,[NeZero j] → ∀ Q:ℕ,
      ∀ g h:(xae B → Bool) → ℝ,
      (∀ x,|g x| ≤ 1) → (∀ x,|h x| ≤ 1) →
      ∀ (w₁ w₂:ℝ → ℝ) (w:𝓢(ℝ,ℝ)) (w' : ℝ → ℝ) (M M₀ D₀:ℝ),
      0≤ M → 0≤ M₀ → 0≤ D₀ →
      (∀ x,|w₁ x| ≤ M) → (∀ x,|w₂ x| ≤ M) →
      (∀ x,HasDerivAt w (w' x) x) → Continuous w' →
      (∀ x,|w x| ≤ M₀) → (∀ x,|w' x| ≤ D₀) →
      (∀ x,x≤ l ∨ u < x → w x=0) →
      let F:=xas B a b (T*X) (xaL (xae B) g) w₁
      let G:=fun θ => xas B a b (T*X) (xaL (xae B) h) w₂ (-θ)
      ‖(∫ θ in xaK B j X Q,
          F θ*G θ*xaq B X (-(j:ℝ)*θ) w)-
        xbn B j X Q (fun θ => F θ*G θ)
          (fun ξ => (xaf c H B (Real.log X/B):ℂ)*xah w ξ)
          (fun q => (μ (q:ℕ):ℂ)/((q:ℕ).totient:ℂ))‖ ≤
        (X*((K*u*(2*M₀+(D₀+2*Real.pi*M₀)*(u-l)))*(B:ℝ)^(-50:ℝ)+C*M₀/B))*
          (C₂*M^2*(B:ℝ)^(-(3/2:ℝ))/(T*X))+
        ((B^12:ℕ):ℝ)*((B^12:ℕ)+1)*
          (((C₁*M/B)^2)*(((B:ℝ)^13)^10)⁻¹*|xaf c H B (Real.log X/B)| *
            (∫ ξ:ℝ,|ξ|^10*‖xah w ξ‖)):=by
  obtain ⟨c,hc,hcpos,H,K,hK,he⟩:=xgp hSD hSW hM hMP
  obtain ⟨C,hC,hcoef⟩:=he l u hl hlu
  obtain ⟨C₁,C₂,hC₁,hC₂,hmom⟩:=xcP hSD hM hMP ha hab
    (by norm_num:(0:ℝ) < 1/4)
  refine ⟨c,hc,hcpos,H,K,C,C₁,C₂,hK,hC,hC₁,hC₂,?_⟩
  filter_upwards [hcoef,hmom,eventually_ge_atTop 1] with B hcB hmB hB
  intro T X hT hX hlogX hlogN j _ Q g h hg hh w₁ w₂ w w' M M₀ D₀ hM0 hM₀ hD₀
    hw₁ hw₂ hw hw' hwb hwd hsupp
  dsimp only
  let F:=xas B a b (T*X) (xaL (xae B) g) w₁
  let G:=fun θ => xas B a b (T*X) (xaL (xae B) h) w₂ (-θ)
  have hf:=hmB (T*X) (mul_pos hT hX) hlogN.1 hlogN.2 (xaL (xae B) g) (fun _ _ => hg _) w₁ M hM0 hw₁
  have hh':=hmB (T*X) (mul_pos hT hX) hlogN.1 hlogN.2 (xaL (xae B) h) (fun _ _ => hh _) w₂ M hM0 hw₂
  norm_num only [show (-7/4+(1/4:ℝ)) = -3/2 by norm_num] at hf hh'
  have hGint:(∫ θ in (0:ℝ)..1,‖G θ‖^2)≤ C₂*M^2*(B:ℝ)^(-(3/2:ℝ))/(T*X):=by
    simpa only [G,xcO] using hh'.2
  have hFb : ∀ θ,‖F θ‖ ≤ C₁*M/B:=hf.1
  have hGb : ∀ θ,‖G θ‖ ≤ C₁*M/B:=fun θ => hh'.1 (-θ)
  have hF:Continuous F:=xbA _ _ _ _ _ _
  have hG:Continuous G:=(xbA _ _ _ _ _ _).comp continuous_neg
  have hP:0≤ X*((K*u*(2*M₀+(D₀+2*Real.pi*M₀)*(u-l)))*(B:ℝ)^(-50:ℝ)+C*M₀/B):=by
    have hu:=hl.trans_le hlu
    positivity
  have he':=hcB X hX hlogX j inferInstance Q w w' M₀ D₀ hM₀ hD₀ hw hw' hwb hwd hsupp
    F G hF hG (xhb _ _ _ _ _ _) (xha _ _ _ _ _ _)
    (C₁*M/B) (C₁*M/B) (by positivity) (by positivity) hFb hGb
  refine he'.trans ?_
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (add_le_add hf.2 hGint) (div_nonneg hP (by norm_num))).trans_eq (by ring)
  · exact le_of_eq (by ring)
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xeR (q:ℕ) :
    (q.totient:ℝ)=q*∏ p ∈ q.primeFactors,(1-1/(p:ℝ)):=by
  have h:=congrArg (fun x:ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors q)
  simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,
    Rat.cast_one,Rat.cast_inv,one_div] using h
theorem xms (hMP:PI.xau) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ q:ℕ,
      0 < q → q≤ B^15 → (q:ℝ)≤ K*Real.log B*q.totient:=by
  let κ:=Real.exp (-Real.eulerMascheroniConstant)/2
  have hκ:0 < κ:=half_pos (Real.exp_pos _)
  have hlim:=hMP.comp ((tendsto_pow_atTop (by decide:(15:ℕ) ≠ 0)).comp
    tendsto_natCast_atTop_atTop)
  have hsmall:=hlim.eventually (eventually_ge_nhds (show κ < Real.exp (-Real.eulerMascheroniConstant) by
    dsimp [κ]; linarith [Real.exp_pos (-Real.eulerMascheroniConstant)]))
  refine ⟨15/κ,by positivity,?_⟩
  filter_upwards [hsmall,eventually_ge_atTop 2] with B hproduct hB
  intro q hq hqB
  have hB1:(1:ℝ)≤ B:=by exact_mod_cast (by omega:1≤ B)
  have hlog:0≤ Real.log ((B:ℝ)^15):=Real.log_nonneg (one_le_pow₀ hB1)
  have hset:q.primeFactors ⊆ Nat.primesLE (B^15):=by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hqB,Nat.prime_of_mem_primeFactors hp⟩
  have hprod:(∏ p ∈ Nat.primesLE (B^15),(1-1/(p:ℝ))) ≤
      ∏ p ∈ q.primeFactors,(1-1/(p:ℝ)):=by
    apply prod_le_prod_of_subset_of_le_one hset
    · intro p hp
      have hp1:(1:ℝ)≤ p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp1)
    · intro p _ _
      exact sub_le_self _ (by positivity)
  have hprod' : κ≤ Real.log ((B:ℝ)^15)*
      ∏ p ∈ Nat.primesLE (B^15),(1-1/(p:ℝ)):=by
    simpa only [Function.comp_def,← Nat.cast_pow,Nat.floor_natCast,← xcf] using hproduct
  have hh:=hprod'.trans (mul_le_mul_of_nonneg_left hprod hlog)
  have hh':=mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg q:(0:ℝ)≤ q)
  have hh'' : (q:ℝ)*κ≤(15*Real.log B)*q.totient:=by
    refine hh'.trans_eq ?_
    rw [xeR,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    ring
  calc
    _≤((15*Real.log B)*q.totient)/κ:=(le_div_iff₀ hκ).mpr hh''
    _ = _:=by ring
theorem xie (hMP:PI.xau)
    {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ B:ℕ in atTop,∀ q:ℕ,0 < q → q≤ B^15 →
      (B:ℝ)^(2/5:ℝ)≤ q →
      1/(q.totient:ℝ)≤(B:ℝ)^(-2/5+ε):=by
  obtain ⟨K,hK,hbound⟩:=xms hMP
  have hlim:=((xbB 1 hε).const_mul K).comp
    tendsto_natCast_atTop_atTop
  simp only [mul_zero] at hlim
  filter_upwards [hbound,hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 1] with B hboundB hsmall hB
  intro q hq hqB hqlo
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hq0:(0:ℝ) < q:=by exact_mod_cast hq
  have hφ0:(0:ℝ) < q.totient:=by exact_mod_cast (Nat.totient_pos.mpr hq)
  have hlogpower:K*Real.log B≤(B:ℝ)^ε:=by
    apply (div_le_one (Real.rpow_pos_of_pos hB0 ε)).mp
    simpa only [Function.comp_def,Real.rpow_one,mul_div_assoc] using hsmall
  have hφ:1/(q.totient:ℝ)≤ K*Real.log B/q:=by
    apply (div_le_div_iff₀ hφ0 hq0).mpr
    simpa only [one_mul] using hboundB q hq hqB
  calc
    _≤ K*Real.log B/q:=hφ
    _≤(B:ℝ)^ε/(B:ℝ)^(2/5:ℝ):=
      div_le_div₀ (by positivity) hlogpower (Real.rpow_pos_of_pos hB0 _) hqlo
    _ = _:=by rw [← Real.rpow_sub hB0]; congr 1; ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xhI (S:Finset ℤ) {a b:ℝ} (hab:a≤ b)
    (hS : ∀ m ∈ S,a≤(m:ℝ) ∧ (m:ℝ)≤ b) :
    (S.card:ℝ)≤ b-a+1:=by
  classical
  by_cases hne:S.Nonempty
  · let lo:=S.min' hne
    let hi:=S.max' hne
    have hlo:lo ∈ S:=min'_mem S hne
    have hhi:hi ∈ S:=max'_mem S hne
    have hord:lo≤ hi:=min'_le S hi hhi
    have hc:S.card≤(hi-lo+1).toNat:=by
      have hs:S ⊆ Icc lo hi:=fun m hm => mem_Icc.mpr ⟨min'_le S m hm,le_max' S m hm⟩
      have he:hi+1-lo=hi-lo+1:=by ring
      simpa only [Int.card_Icc,he] using card_le_card hs
    have hz:0≤ hi-lo+1:=by omega
    have hcast:(S.card:ℝ)≤(hi:ℝ)-(lo:ℝ)+1:=by
      have hh:(S.card:ℤ)≤ hi-lo+1:=by
        have hh:=Int.ofNat_le.mpr hc
        simpa only [Int.toNat_of_nonneg hz] using hh
      exact_mod_cast hh
    exact hcast.trans (by linarith [(hS lo hlo).1,(hS hi hhi).2])
  · have he:=not_nonempty_iff_eq_empty.mp hne
    simp only [he,card_empty,Nat.cast_zero]
    linarith
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
theorem xhC {B:ℕ} (hB:1≤ B) {t:ℝ} (ht:0 < t)
    (S:Finset ℤ)
    (hS : ∀ k ∈ S,(k:ℝ)*t ∈ Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B)) :
    (S.card:ℝ)≤(8/(5*t)+1)*(B:ℝ):=by
  have hcount:=xhI S
    (div_le_div_of_nonneg_right (by nlinarith [show (0:ℝ)≤ B from Nat.cast_nonneg B] : (9/10:ℝ)*B≤(5/2:ℝ)*B) ht.le)
    (by
      intro k hk
      exact ⟨(div_le_iff₀ ht).mpr (hS k hk).1,(le_div_iff₀ ht).mpr (hS k hk).2⟩)
  have hBr:(1:ℝ)≤ B:=by exact_mod_cast hB
  refine hcount.trans ?_
  have he:((5/2:ℝ)*B)/t-((9/10:ℝ)*B)/t=(8/(5*t))*(B:ℝ):=by ring
  rw [he]
  nlinarith
theorem xdK {B:ℕ} (hB:1≤ B) {t:ℝ} (ht:0 < t)
    (S:Finset ℤ)
    (hS : ∀ k ∈ S,(k:ℝ)*t ∈ Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B))
    (E:ℤ → ℂ) {T C r:ℝ} (hT:0≤ T) (hC:0≤ C)
    (hE : ∀ k ∈ S,T*‖E k‖ ≤ C*(B:ℝ)^r) :
    T*‖∑ k ∈ S,E k‖ ≤ ((8/(5*t)+1)*C)*(B:ℝ)^(r+1):=by
  have hBr:(0:ℝ) < B:=by exact_mod_cast (show 0 < B by omega)
  calc
    _≤ T*∑ k ∈ S,‖E k‖:=mul_le_mul_of_nonneg_left (norm_sum_le _ _) hT
    _ = ∑ k ∈ S,T*‖E k‖:=mul_sum _ _ _
    _ ≤ ∑ _k ∈ S,C*(B:ℝ)^r:=sum_le_sum hE
    _=(S.card:ℝ)*(C*(B:ℝ)^r):=by rw [sum_const,nsmul_eq_mul]
    _≤((8/(5*t)+1)*(B:ℝ))*(C*(B:ℝ)^r):=
      mul_le_mul_of_nonneg_right (xhC hB ht S hS) (by positivity)
    _ = _:=by rw [Real.rpow_add hBr,Real.rpow_one]; ring
theorem xcQ {t r C:ℝ} (_ht:0 < t) (hr:r < -1) :
    Tendsto (fun B:ℕ => ((8/(5*t)+1)*C)*(B:ℝ)^(r+1)) atTop (𝓝 0):=by
  have h:=((tendsto_rpow_neg_atTop (by linarith:0 < -(r+1))).comp
    tendsto_natCast_atTop_atTop).const_mul ((8/(5*t)+1)*C)
  simpa only [neg_neg,mul_zero,Function.comp_def] using h
end JD
end OAI

namespace OAI
namespace JD
theorem xgn {B T X η A C D F G E:ℝ}
    (hB:1≤ B) (hT:0 < T) (hX:0 < X) (hη:0 < η) (hscale:η*T≤ B)
    (hA:0≤ A) (_hC:0≤ C) (hD:0≤ D) (hF:0≤ F) (hG:0≤ G)
    (hE:E≤ X*(A*B^(-50:ℝ)+C/B)*(D*B^(-(3/2:ℝ))/(T*X))+
      B^12*(B^12+1)*((F/B)^2*((B^13)^10)⁻¹*G)) :
    T*B*E≤(D*(A+C)+2*F^2*G/η)*B^(-(3/2:ℝ)):=by
  have hBpos:0 < B:=lt_of_lt_of_le zero_lt_one hB
  have hBne:=hBpos.ne'
  have hTB:T≤ B/η:=(le_div_iff₀ hη).mpr (by nlinarith [hscale])
  have hp50:B*B^(-50:ℝ)≤1:=by
    have he:B*B^(-50:ℝ)=B^(-49:ℝ):=by
      calc
        _=B^(1:ℝ)*B^(-50:ℝ):=by rw [Real.rpow_one]
        _ = _:=by rw [← Real.rpow_add hBpos]; norm_num
    rw [he]
    exact Real.rpow_le_one_of_one_le_of_nonpos hB (by norm_num)
  have hmain:T*B*(X*(A*B^(-50:ℝ)+C/B)*(D*B^(-(3/2:ℝ))/(T*X))) ≤
      D*(A+C)*B^(-(3/2:ℝ)):=by
    calc
      _=D*(A*(B*B^(-50:ℝ))+C)*B^(-(3/2:ℝ)):=by field_simp
      _ ≤ _:=by
        gcongr
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hp50 hA
  have hnum:B^12*(B^12+1)≤2*B^24:=by
    have hone:1≤ B^12:=one_le_pow₀ hB
    have hp:B^12*B^12=B^24:=by ring
    nlinarith
  have hden:((B^13)^10)⁻¹≤(B^28)⁻¹:=by
    apply inv_anti₀ (by positivity)
    rw [← pow_mul]
    exact pow_le_pow_right₀ hB (by norm_num:28≤13*10)
  have hfrac:(F/B)^2≤ F^2:=pow_le_pow_left₀ (by positivity) (div_le_self hF hB) 2
  have htail:B^12*(B^12+1)*((F/B)^2*((B^13)^10)⁻¹*G)≤2*F^2*G/B^4:=by
    calc
      _≤(2*B^24)*(F^2*(B^28)⁻¹*G):=by gcongr
      _ = _:=by field_simp
  have hp2:B^(-2:ℝ)≤ B^(-(3/2:ℝ)):=
    Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
  have htail' : T*B*(B^12*(B^12+1)*((F/B)^2*((B^13)^10)⁻¹*G)) ≤
      (2*F^2*G/η)*B^(-(3/2:ℝ)):=by
    calc
      _≤(B/η)*B*(2*F^2*G/B^4):=by gcongr
      _=(2*F^2*G/η)*B^(-2:ℝ):=by
        rw [Real.rpow_neg hBpos.le,Real.rpow_ofNat]
        field_simp
      _ ≤ _:=mul_le_mul_of_nonneg_left hp2 (by positivity)
  calc
    _≤ T*B*(X*(A*B^(-50:ℝ)+C/B)*(D*B^(-(3/2:ℝ))/(T*X))+
        B^12*(B^12+1)*((F/B)^2*((B^13)^10)⁻¹*G)):=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _=T*B*(X*(A*B^(-50:ℝ)+C/B)*(D*B^(-(3/2:ℝ))/(T*X)))+
        T*B*(B^12*(B^12+1)*((F/B)^2*((B^13)^10)⁻¹*G)):=mul_add _ _ _
    _≤ D*(A+C)*B^(-(3/2:ℝ))+(2*F^2*G/η)*B^(-(3/2:ℝ)):=add_le_add hmain htail'
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xfa (f w:ℕ → ℝ) (N:ℕ)
    (hw : ∀ i,0≤ w i) (hanti:Antitone w)
    (hf : ∀ k≤ N,(∑ i ∈ range k,f i)≤0) :
    (∑ i ∈ range N,w i*f i)≤0:=by
  cases N with
  | zero => simp
  | succ N =>
    rw [show (∑ i ∈ range (N+1),w i*f i) = ∑ i ∈ range (N+1),w i • f i by simp]
    rw [sum_range_by_parts]
    simp only [Nat.add_sub_cancel,smul_eq_mul]
    have hfirst:w N*(∑ i ∈ range (N+1),f i)≤0:=mul_nonpos_of_nonneg_of_nonpos (hw N) (hf _ le_rfl)
    have hsecond:0 ≤ ∑ i ∈ range N,(w (i+1)-w i)*(∑ j ∈ range (i+1),f j):=by
      apply sum_nonneg
      intro i hi
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hanti (by omega))) (hf _ (by have:=mem_range.mp hi; omega))
    linarith
lemma xeZ (f g w:ℕ → ℝ) (N:ℕ)
    (hw : ∀ i,0≤ w i) (hanti:Antitone w)
    (hfg : ∀ k≤ N,(∑ i ∈ range k,f i) ≤ ∑ i ∈ range k,g i) :
    (∑ i ∈ range N,w i*f i) ≤ ∑ i ∈ range N,w i*g i:=by
  have h:=xfa (fun i => f i-g i) w N hw hanti (by
    intro k hk
    simpa only [sum_sub_distrib,sub_nonpos] using hfg k hk)
  simpa only [mul_sub,sum_sub_distrib,sub_nonpos] using h
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xdh {R:Type*} [AddCommMonoid R]
    (G:ℕ → ℕ → R) (X:ℕ) :
    (∑ n ∈ Ioc 0 X,∑ d ∈ n.divisors,G d (n/d)) =
      ∑ d ∈ Ioc 0 X,∑ k ∈ Ioc 0 (X/d),G d k:=by
  have hprod:(∑ n ∈ Ioc 0 X,∑ d ∈ n.divisors,G d (n/d)) =
      ∑ x ∈ (Ioc 0 X ×ˢ Ioc 0 X).filter (fun x => x.1*x.2≤ X),G x.1 x.2:=by
    calc
      _ = ∑ n ∈ Ioc 0 X,∑ x ∈ (Ioc 0 X ×ˢ Ioc 0 X).filter
          (fun x => x.1*x.2=n),G x.1 x.2:=by
        apply sum_congr rfl
        intro n hn
        rw [←Nat.sum_divisorsAntidiagonal G,
          Nat.divisorsAntidiagonal_eq_prod_filter_of_le (mem_Ioc.mp hn).1.ne' (mem_Ioc.mp hn).2]
      _ = _:=by
        simp_rw [sum_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro x hx
        obtain ⟨hx1,hx2⟩:=mem_product.mp hx
        have hpos:0 < x.1*x.2:=Nat.mul_pos (mem_Ioc.mp hx1).1 (mem_Ioc.mp hx2).1
        simp [hpos,eq_comm]
  rw [hprod,sum_filter,sum_product]
  apply sum_congr rfl
  intro d hd
  simp only [sum_ite,not_le,sum_const_zero,add_zero]
  congr 1
  ext k
  simp only [mem_filter,mem_Ioc]
  have hd0:=(mem_Ioc.mp hd).1
  constructor
  · rintro ⟨⟨hk0,hkX⟩,hmul⟩
    exact ⟨hk0,(Nat.le_div_iff_mul_le hd0).mpr (by simpa [mul_comm] using hmul)⟩
  · rintro ⟨hk0,hkdiv⟩
    have hmul:=(Nat.le_div_iff_mul_le hd0).mp hkdiv
    exact ⟨⟨hk0,hkdiv.trans (Nat.div_le_self _ _)⟩,by simpa [mul_comm] using hmul⟩
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xei (X:ℕ) :
    (∑ k ∈ Ioc 0 X,1/(k:ℝ)^2)≤2:=by
  have he:Ioc 0 X=Ioo 0 (X+1):=by
    ext k
    simp only [mem_Ioc,mem_Ioo]
    omega
  rw [he]
  simpa using (sum_Ioo_inv_sq_le (α:=ℝ) 0 (X+1))
lemma xct (q:ℕ) :
    (∑ r ∈ Ioc 0 q,1/(r:ℝ))≤1+Real.log q:=by
  have he:Ioc 0 q=Icc 1 q:=by
    ext r
    simp only [mem_Ioc,mem_Icc]
    omega
  rw [he]
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using
    harmonic_le_one_add_log q
theorem xhz (q X:ℕ) (hq:0 < q) :
    (∑ d ∈ Ioc 0 X,(Nat.gcd d q:ℝ)/(d:ℝ)^2)≤2*(1+Real.log q):=by
  have hpoint (d:ℕ) (hd:d ∈ Ioc 0 X) :
      (Nat.gcd d q:ℝ)/(d:ℝ)^2 ≤
        ∑ r ∈ d.divisors,if r≤ q then (r:ℝ)/(r*(d/r):ℕ)^2 else 0:=by
    have hd0:=(mem_Ioc.mp hd).1
    have hg:Nat.gcd d q ∈ d.divisors:=Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hd0.ne'⟩
    have hgq:Nat.gcd d q≤ q:=Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _)
    have hsum:(Nat.gcd d q:ℝ) ≤ ∑ r ∈ d.divisors,if r≤ q then (r:ℝ) else 0:=by
      have hs:=single_le_sum (s:=d.divisors) (f:=fun r => if r≤ q then (r:ℝ) else 0)
        (fun r hr => by split_ifs <;> positivity) hg
      simpa only [if_pos hgq] using hs
    calc
      _≤(∑ r ∈ d.divisors,if r≤ q then (r:ℝ) else 0)/(d:ℝ)^2:=
        div_le_div_of_nonneg_right hsum (sq_nonneg _)
      _ = _:=by
        rw [sum_div]
        apply sum_congr rfl
        intro r hr
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr)]
        split_ifs <;> simp
  have hmain:=sum_le_sum hpoint
  rw [xdh (fun r k => if r≤ q then (r:ℝ)/(r*k:ℕ)^2 else 0)] at hmain
  have hinner (r:ℕ) (hr:r ∈ Ioc 0 X) :
      (∑ k ∈ Ioc 0 (X/r),if r≤ q then (r:ℝ)/(r*k:ℕ)^2 else 0) ≤
        if r≤ q then 2/(r:ℝ) else 0:=by
    by_cases hrq:r≤ q
    · simp only [if_pos hrq]
      have hr0:(r:ℝ) ≠ 0:=by exact_mod_cast (mem_Ioc.mp hr).1.ne'
      have he (k:ℕ):(r:ℝ)/(r*k:ℕ)^2=(1/(r:ℝ))*(1/(k:ℝ)^2):=by
        push_cast
        field_simp
      simp_rw [he]
      rw [←mul_sum]
      have hh:=mul_le_mul_of_nonneg_left (xei (X/r))
        (show 0≤1/(r:ℝ) by positivity)
      convert! hh using 1
      ring
    · simp [hrq]
  have hsum:(∑ r ∈ Ioc 0 X,if r≤ q then 2/(r:ℝ) else 0) ≤
      2*(1+Real.log q):=by
    rw [←sum_filter]
    have hsub:(Ioc 0 X).filter (fun r => r≤ q) ⊆ Ioc 0 q:=by
      intro r hr
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hr).1).1,(mem_filter.mp hr).2⟩
    calc
      _ ≤ ∑ r ∈ Ioc 0 q,2/(r:ℝ):=sum_le_sum_of_subset_of_nonneg hsub
        (fun r _ _ => by positivity)
      _=2*(∑ r ∈ Ioc 0 q,1/(r:ℝ)):=by simp only [mul_sum,mul_one_div]
      _ ≤ _:=mul_le_mul_of_nonneg_left (xct q) (by norm_num)
  exact hmain.trans ((sum_le_sum hinner).trans hsum)
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xeP {R:Type*} [AddCommMonoid R] (F:ℕ → R) (N:ℕ) :
    (∑ p ∈ Nat.primesLE N,F p) = ∑ i ∈ range N,if (i+1).Prime then F (i+1) else 0:=by
  have hs:Nat.primesLE N=(Icc 1 N).filter Nat.Prime:=by
    ext p
    simp only [Nat.mem_primesLE,mem_filter,mem_Icc]
    constructor
    · rintro ⟨hpN,hp⟩
      exact ⟨⟨hp.one_le,hpN⟩,hp⟩
    · rintro ⟨⟨hp1,hpN⟩,hp⟩
      exact ⟨hpN,hp⟩
  rw [hs,sum_filter]
  have hi:Icc 1 N=Ico 1 (N+1):=by
    ext i
    simp only [mem_Icc,mem_Ico]
    omega
  rw [hi]
  symm
  simpa only [Nat.zero_add,Nat.Ico_zero_eq_range] using
    sum_Ico_add' (fun n => if n.Prime then F n else 0) 0 N 1
theorem xjv (N:ℕ) :
    (∑ p ∈ Nat.primesLE N,Real.log p/(p:ℝ))≤ Real.log 4*(1+Real.log N):=by
  let f:=fun i:ℕ => if (i+1).Prime then Real.log ((i+1:ℕ):ℝ) else 0
  let w:=fun i:ℕ => 1/((i+1:ℕ):ℝ)
  have hprefix (k:ℕ) (hk:k≤ N) :
      (∑ i ∈ range k,f i) ≤ ∑ _i ∈ range k,Real.log 4:=by
    have he:(∑ i ∈ range k,f i)=Chebyshev.theta k:=by
      rw [Chebyshev.theta_eq_sum_primesLE_log]
      exact (xeP (fun n => Real.log n) k).symm
    rw [he]
    simpa [mul_comm] using Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg k)
  have hw (i:ℕ):0≤ w i:=by dsimp [w]; positivity
  have hanti:Antitone w:=by
    intro i j hij
    dsimp [w]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hij 1
  have hcompare:=xeZ f (fun _ => Real.log 4) w N hw hanti hprefix
  have hleft:(∑ p ∈ Nat.primesLE N,Real.log p/(p:ℝ)) = ∑ i ∈ range N,w i*f i:=by
    rw [xeP]
    apply sum_congr rfl
    intro i hi
    dsimp [w,f]
    split_ifs <;> ring
  have hrecip:(∑ i ∈ range N,w i)≤1+Real.log N:=by
    have he:(∑ i ∈ range N,w i) = ∑ r ∈ Ioc 0 N,1/(r:ℝ):=by
      have hi:Ioc 0 N=Ico 1 (N+1):=by
        ext r
        simp only [mem_Ioc,mem_Ico]
        omega
      rw [hi]
      simpa only [w,Nat.zero_add,Nat.Ico_zero_eq_range] using
        sum_Ico_add' (fun n:ℕ => 1/(n:ℝ)) 0 N 1
    rw [he]
    exact xct N
  rw [hleft]
  apply hcompare.trans
  have hr:(∑ i ∈ range N,w i*Real.log 4)=Real.log 4*∑ i ∈ range N,w i:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  rw [hr]
  exact mul_le_mul_of_nonneg_left hrecip (Real.log_nonneg (by norm_num))
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xmj {R:Type*} [AddCommMonoid R]
    (G:ℕ → ℕ → R) (N:ℕ) :
    (∑ n ∈ Ioc 0 N,∑ p ∈ n.primeFactors,G p (n/p)) =
      ∑ p ∈ Nat.primesLE N,∑ m ∈ Ioc 0 (N/p),G p m:=by
  have hprime:(Ioc 0 N).filter Nat.Prime=Nat.primesLE N:=by
    ext p
    simp only [mem_filter,mem_Ioc,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hp0,hpN⟩,hp⟩
      exact ⟨hpN,hp⟩
    · rintro ⟨hpN,hp⟩
      exact ⟨⟨hp.pos,hpN⟩,hp⟩
  calc
    _ = ∑ n ∈ Ioc 0 N,∑ p ∈ n.divisors,if p.Prime then G p (n/p) else 0:=by
      apply sum_congr rfl
      intro n hn
      rw [Nat.primeFactors_eq_to_filter_divisors_prime,sum_filter]
    _ = ∑ p ∈ Ioc 0 N,∑ m ∈ Ioc 0 (N/p),if p.Prime then G p m else 0:=
      xdh (fun p m => if p.Prime then G p m else 0) N
    _ = ∑ p ∈ (Ioc 0 N).filter Nat.Prime,∑ m ∈ Ioc 0 (N/p),G p m:=by
      rw [sum_filter]
      apply sum_congr rfl
      intro p hp
      by_cases hpp:p.Prime <;> simp [hpp]
    _ = _:=by rw [hprime]
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xlQ {n:ℕ} (hn:Squarefree n) :
    Real.log n = ∑ p ∈ n.primeFactors,Real.log p:=by
  have he:(∏ p ∈ n.primeFactors,(p:ℝ))=(n:ℝ):=by
    rw [←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hn]
  rw [←he,Real.log_prod]
  intro p hp
  exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
lemma xis (f:ArithmeticFunction ℝ)
    (hf:f.IsMultiplicative) {n:ℕ} (hn:Squarefree n) :
    f n*Real.log n = ∑ p ∈ n.primeFactors,(f p*f (n/p))*Real.log p:=by
  rw [xlQ hn,mul_sum]
  apply sum_congr rfl
  intro p hp
  have hd:=(Nat.mem_primeFactors.mp hp).2.1
  have hc:p.Coprime (n/p):=Nat.coprime_of_squarefree_mul
    (by simpa only [Nat.mul_div_cancel' hd] using hn)
  rw [←hf.map_mul_of_coprime hc,Nat.mul_div_cancel' hd]
lemma xlY (f:ArithmeticFunction ℝ)
    (hf:f.IsMultiplicative) (hb : ∀ n,|f n| ≤ 1)
    (hsupport : ∀ n,¬Squarefree n → f n=0) (n:ℕ) :
    |f n*Real.log n - ∑ p ∈ n.primeFactors,(f p*f (n/p))*Real.log p| ≤
      ∑ p ∈ n.primeFactors,if p^2 ∣ n then Real.log p else 0:=by
  by_cases hn:Squarefree n
  · rw [xis f hf hn,sub_self,abs_zero]
    exact sum_nonneg (fun p hp => by
      split_ifs
      · exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt.le)
      · exact le_rfl)
  · rw [hsupport n hn,zero_mul,zero_sub,abs_neg]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro p hp
    obtain ⟨hpprime,hpn,_⟩:=Nat.mem_primeFactors.mp hp
    have hlog:0≤ Real.log p:=Real.log_nonneg (by exact_mod_cast hpprime.one_lt.le)
    by_cases hpp:p^2 ∣ n
    · rw [if_pos hpp,abs_mul,abs_of_nonneg hlog,abs_mul]
      have hb' : |f p| * |f (n/p)| ≤ 1:=by
        simpa only [one_mul] using mul_le_mul (hb p) (hb (n/p)) (abs_nonneg _) zero_le_one
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hb' hlog
    · have hcof : ¬Squarefree (n/p):=by
        intro hh
        have hnot : ¬p ∣ n/p:=by
          intro hd
          apply hpp
          simpa only [pow_two] using (Nat.dvd_div_iff_mul_dvd hpn).mp hd
        have hc:p.Coprime (n/p):=hpprime.coprime_iff_not_dvd.mpr hnot
        have hsf:=(Nat.squarefree_mul hc).mpr ⟨hpprime.squarefree,hh⟩
        exact hn (by simpa only [Nat.mul_div_cancel' hpn] using hsf)
      simp [hpp,hsupport (n/p) hcof]
end JD
end OAI

namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337.VaughanBilinear
theorem xdG {α β:Type*} (s:Finset α) (t:Finset β)
    (b:β → ℂ) (z:α → β → ℂ) :
    ((∑ m ∈ s,‖∑ n ∈ t,b n*z m n‖ ^ 2:ℝ):ℂ) =
      ∑ n ∈ t,∑ k ∈ t,b n*(starRingEnd ℂ) (b k) *
        ∑ m ∈ s,z m n*(starRingEnd ℂ) (z m k):=by
  classical
  have hpoint (m:α) :
      (‖∑ n ∈ t,b n*z m n‖ ^ 2:ℂ) =
        ∑ n ∈ t,∑ k ∈ t,
          b n*(starRingEnd ℂ) (b k) *
            (z m n*(starRingEnd ℂ) (z m k)):=by
    rw [← Complex.mul_conj']
    simp only [map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro k hk
    ring
  push_cast
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]
theorem xhf {α β:Type*} (s:Finset α) (t:Finset β)
    (b:β → ℂ) (z:α → β → ℂ) :
    (∑ m ∈ s,‖∑ n ∈ t,b n*z m n‖ ^ 2) ≤
      ∑ n ∈ t,∑ k ∈ t,‖b n‖ * ‖b k‖ *
        ‖∑ m ∈ s,z m n*(starRingEnd ℂ) (z m k)‖:=by
  have h:=congrArg Complex.re (xdG s t b z)
  simp only [Complex.ofReal_re,Complex.re_sum] at h
  rw [h]
  apply Finset.sum_le_sum
  intro n hn
  apply Finset.sum_le_sum
  intro k hk
  calc
    _ ≤ ‖b n*(starRingEnd ℂ) (b k) *
        ∑ m ∈ s,z m n*(starRingEnd ℂ) (z m k)‖:=Complex.re_le_norm _
    _ = _:=by simp only [norm_mul,Complex.norm_conj]
end Problem337.VaughanBilinear
end
end OAI

namespace OAI
namespace JD
open Finset
open scoped ComplexConjugate
lemma xhM (F:ℤ → ℂ) (a:ℤ) (Y:ℕ) :
    (Y:ℝ)*(∑ n ∈ Ico a (a+Y),‖F n‖^2) ≤
      ∑ u ∈ Ico (0:ℤ) (2*Y),∑ v ∈ Ico (0:ℤ) (2*Y),
        ‖F (a-Y+u+v)‖^2:=by
  have hrow (u:ℤ) (hu:u ∈ Ico (0:ℤ) Y) :
      (∑ n ∈ Ico a (a+Y),‖F n‖^2) ≤
        ∑ v ∈ Ico (0:ℤ) (2*Y),‖F (a-Y+u+v)‖^2:=by
    have hshift:=sum_Ico_add (fun n:ℤ => ‖F n‖^2) 0 (2*Y) (a-Y+u)
    rw [hshift]
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [mem_Ico] at hu hn ⊢
      omega
    · intro n _ _
      exact sq_nonneg _
  calc
    _ = ∑ _u ∈ Ico (0:ℤ) Y,∑ n ∈ Ico a (a+Y),‖F n‖^2:=by simp
    _ ≤ ∑ u ∈ Ico (0:ℤ) Y,∑ v ∈ Ico (0:ℤ) (2*Y),
        ‖F (a-Y+u+v)‖^2:=sum_le_sum hrow
    _ ≤ _:=by
      apply sum_le_sum_of_subset_of_nonneg
      · intro u hu
        simp only [mem_Ico] at hu ⊢
        omega
      · intro u _ _
        exact sum_nonneg (fun v _ => sq_nonneg _)
lemma xeX (x y:ℝ) :
    xaa x*conj (xaa y)=xaa (x-y):=by
  rw [xbM,←xbl,sub_eq_add_neg]
lemma xgF (s:Finset ℤ) (a:ℤ) (t:ℝ) :
    ‖∑ u ∈ s,∑ v ∈ s,xaa (t*(a+u+v))‖ =
      ‖∑ u ∈ s,xaa (t*u)‖^2:=by
  have he:(∑ u ∈ s,∑ v ∈ s,xaa (t*(a+u+v))) =
      xaa (t*a)*(∑ u ∈ s,xaa (t*u))^2:=by
    simp only [pow_two,mul_sum,sum_mul]
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    rw [←xbl,←xbl]
    congr 1
    ring
  rw [he,norm_mul,norm_pow]
  have hn : ‖xaa (t*a)‖ = 1:=Complex.norm_exp_ofReal_mul_I _
  rw [hn,one_mul]
theorem xlF (P:Finset ℕ) (b:ℕ → ℂ)
    (θ:ℝ) (a:ℤ) (Y:ℕ) :
    (Y:ℝ)*(∑ n ∈ Ico a (a+Y),
      ‖∑ p ∈ P,b p*xaa (θ*p*n)‖^2) ≤
      ∑ p ∈ P,∑ r ∈ P,‖b p‖*‖b r‖*
        ‖∑ u ∈ Ico (0:ℤ) (2*Y),xaa (θ*((p:ℝ)-r)*u)‖^2:=by
  let s:=Ico (0:ℤ) (2*Y)
  have henergy:=OAI.Problem337.VaughanBilinear.xhf (s ×ˢ s) P b
    (fun uv p => xaa (θ*p*(a-Y+uv.1+uv.2)))
  simp only [sum_product] at henergy
  have hinterval:=xhM
    (fun n => ∑ p ∈ P,b p*xaa (θ*p*n)) a Y
  simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast] at hinterval
  refine hinterval.trans (henergy.trans_eq ?_)
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro r hr
  congr 1
  have he:(∑ u ∈ s,∑ v ∈ s,
      xaa (θ*p*(a-Y+u+v)) *
        (starRingEnd ℂ) (xaa (θ*r*(a-Y+u+v)))) =
      ∑ u ∈ s,∑ v ∈ s,xaa ((θ*((p:ℝ)-r))*((a-Y)+u+v)):=by
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    rw [show (starRingEnd ℂ)=conj by rfl,xeX]
    congr 1
    ring
  rw [he]
  simpa only [Int.cast_sub,Int.cast_natCast] using
    xgF s (a-Y) (θ*((p:ℝ)-r))
theorem xlE (P:Finset ℕ) (b:ℕ → ℂ)
    (c:ℤ → ℂ) (θ:ℝ) (a:ℤ) (Y:ℕ)
    (hc : ∀ n ∈ Ico a (a+Y),‖c n‖ ≤ 1) :
    ‖∑ n ∈ Ico a (a+Y),c n *
      ∑ p ∈ P,b p*xaa (θ*p*n)‖^2 ≤
      ∑ p ∈ P,∑ r ∈ P,‖b p‖*‖b r‖*
        ‖∑ u ∈ Ico (0:ℤ) (2*Y),xaa (θ*((p:ℝ)-r)*u)‖^2:=by
  let F:=fun n:ℤ => ∑ p ∈ P,b p*xaa (θ*p*n)
  have hnorm : ‖∑ n ∈ Ico a (a+Y),c n*F n‖ ≤
      ∑ n ∈ Ico a (a+Y),‖F n‖:=by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro n hn
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc n hn) (norm_nonneg (F n))
  have hCS:(∑ n ∈ Ico a (a+Y),‖F n‖)^2 ≤
      (Y:ℝ) * ∑ n ∈ Ico a (a+Y),‖F n‖^2:=by
    simpa using sum_mul_sq_le_sq_mul_sq (Ico a (a+Y)) (fun _ => (1:ℝ)) (fun n => ‖F n‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (hCS.trans (xlF P b θ a Y))
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xmf (N:ℕ) :
    (∑ n ∈ Icc 1 N,Real.log n)=Real.log (N.factorial:ℝ):=by
  have hprod:(∏ n ∈ Icc 1 N,n)=N.factorial:=by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [prod_Icc_succ_top (by omega),ih,Nat.factorial_succ]
      ring
  rw [←Real.log_prod (fun n hn => by exact_mod_cast (show n ≠ 0 by have:=(mem_Icc.mp hn).1; omega)),
    ←Nat.cast_prod,hprod]
lemma xmg (N:ℕ) (hN:0 < N) :
    (∑ n ∈ Icc 1 N,(Real.log N-Real.log n))≤(N:ℝ):=by
  rw [sum_sub_distrib,sum_const,Nat.card_Icc]
  simp only [Nat.add_sub_cancel,nsmul_eq_mul,xmf]
  have hs:=Stirling.le_log_factorial_stirling hN.ne'
  have hlog:0≤ Real.log N:=Real.log_nonneg (by exact_mod_cast hN)
  have hpi:0≤ Real.log (2*Real.pi):=Real.log_nonneg (by linarith [Real.pi_gt_three])
  linarith
theorem xia (g:ℕ → ℂ) (N:ℕ) (hN:0 < N)
    (hg : ∀ n ∈ Icc 1 N,‖g n‖ ≤ 1) :
    ‖(Real.log N:ℂ)*(∑ n ∈ Icc 1 N,g n) -
      ∑ n ∈ Icc 1 N,(Real.log n:ℂ)*g n‖ ≤ (N:ℝ):=by
  have he:(Real.log N:ℂ)*(∑ n ∈ Icc 1 N,g n) -
      ∑ n ∈ Icc 1 N,(Real.log n:ℂ)*g n =
      ∑ n ∈ Icc 1 N,((Real.log N-Real.log n:ℝ):ℂ)*g n:=by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro n hn
    push_cast
    ring
  rw [he]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun n hn => ?_)).trans (xmg N hN)
  have hn0:(0:ℝ) < n:=by exact_mod_cast (mem_Icc.mp hn).1
  have hlog:0≤ Real.log N-Real.log n:=sub_nonneg.mpr
    (Real.log_le_log hn0 (by exact_mod_cast (mem_Icc.mp hn).2))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hg n hn) hlog
theorem xmI (g:ℕ → ℂ) (N:ℕ) (hN:0 < N)
    (hg : ∀ n ∈ Icc 1 N,‖g n‖ ≤ 1) :
    Real.log N * ‖∑ n ∈ Icc 1 N,g n‖ ≤
      (N:ℝ) + ‖∑ n ∈ Icc 1 N,(Real.log n:ℂ)*g n‖:=by
  have hlog:0≤ Real.log N:=Real.log_nonneg (by exact_mod_cast hN)
  calc
    _ = ‖(Real.log N:ℂ)*(∑ n ∈ Icc 1 N,g n)‖:=by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog]
    _ ≤ ‖(Real.log N:ℂ)*(∑ n ∈ Icc 1 N,g n) -
        ∑ n ∈ Icc 1 N,(Real.log n:ℂ)*g n‖ +
        ‖∑ n ∈ Icc 1 N,(Real.log n:ℂ)*g n‖:=norm_le_norm_sub_add _ _
    _ ≤ _:=add_le_add (xia g N hN hg) le_rfl
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xce (N:ℕ):ℝ:=
  ∑ n ∈ Ioc 0 N,∑ p ∈ n.primeFactors,if p^2 ∣ n then Real.log p else 0
noncomputable def xbt (f:ArithmeticFunction ℝ) (N:ℕ) (θ:ℝ):ℂ:=
  ∑ p ∈ Nat.primesLE N,∑ m ∈ Ioc 0 (N/p),
    ((f p*f m*Real.log p:ℝ):ℂ)*xaa ((p*m:ℕ)*θ)
lemma xjs (f:ArithmeticFunction ℝ) (N:ℕ) (θ:ℝ) :
    (∑ n ∈ Ioc 0 N,∑ p ∈ n.primeFactors,
      ((f p*f (n/p)*Real.log p:ℝ):ℂ)*xaa ((n:ℝ)*θ)) =
      xbt f N θ:=by
  unfold xbt
  rw [←xmj]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro p hp
  rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hp).2.1]
lemma xlR (f:ArithmeticFunction ℝ)
    (hf:f.IsMultiplicative) (hb : ∀ n,|f n| ≤ 1)
    (hsupport : ∀ n,¬Squarefree n → f n=0) (N:ℕ) (θ:ℝ) :
    ‖(∑ n ∈ Ioc 0 N,((f n*Real.log n:ℝ):ℂ)*xaa ((n:ℝ)*θ)) -
      xbt f N θ‖ ≤ xce N:=by
  rw [←xjs,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n hn
  have he:((f n*Real.log n:ℝ):ℂ)*xaa ((n:ℝ)*θ) -
      (∑ p ∈ n.primeFactors,((f p*f (n/p)*Real.log p:ℝ):ℂ)*xaa ((n:ℝ)*θ)) =
      ((f n*Real.log n - ∑ p ∈ n.primeFactors,f p*f (n/p)*Real.log p:ℝ):ℂ)*
        xaa ((n:ℝ)*θ):=by
    simp only [Complex.ofReal_sub,Complex.ofReal_sum,sub_mul,sum_mul]
  rw [he,norm_mul,xbo,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact xlY f hf hb hsupport n
theorem xlX (f:ArithmeticFunction ℝ)
    (hf:f.IsMultiplicative) (hb : ∀ n,|f n| ≤ 1)
    (hsupport : ∀ n,¬Squarefree n → f n=0) (N:ℕ) (hN:0 < N) (θ:ℝ) :
    Real.log N * ‖∑ n ∈ Ioc 0 N,(f n:ℂ)*xaa ((n:ℝ)*θ)‖ ≤
      (N:ℝ)+xce N + ‖xbt f N θ‖:=by
  let g:ℕ → ℂ:=fun n => (f n:ℂ)*xaa ((n:ℝ)*θ)
  have hg (n:ℕ) (hn:n ∈ Icc 1 N) : ‖g n‖ ≤ 1:=by
    simpa only [g,norm_mul,xbo,mul_one,Complex.norm_real,Real.norm_eq_abs] using hb n
  have hlog:=xmI g N hN hg
  have hi:Ioc 0 N=Icc 1 N:=by
    ext n
    simp only [mem_Ioc,mem_Icc]
    omega
  rw [←hi] at hlog
  have he:(∑ n ∈ Ioc 0 N,(Real.log n:ℂ)*g n) =
      ∑ n ∈ Ioc 0 N,((f n*Real.log n:ℝ):ℂ)*xaa ((n:ℝ)*θ):=by
    apply sum_congr rfl
    intro n hn
    dsimp [g]
    push_cast
    ring
  rw [he] at hlog
  have hnorm:=norm_le_norm_sub_add
    (∑ n ∈ Ioc 0 N,((f n*Real.log n:ℝ):ℂ)*xaa ((n:ℝ)*θ))
    (xbt f N θ)
  have herr:=xlR f hf hb hsupport N θ
  change Real.log N * ‖∑ n ∈ Ioc 0 N,g n‖ ≤ _
  linarith
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xcd (N d:ℕ) (hd:0 < d) :
    ((N/d:ℕ):ℝ)≤(N:ℝ)/d:=by
  apply (le_div_iff₀ (by exact_mod_cast hd:(0:ℝ) < d)).mpr
  exact_mod_cast Nat.div_mul_le_self N d
lemma xjk (c:ℕ → ℕ → ℂ) (N p:ℕ) (hp:p.Prime)
    (hc : ∀ m ∈ Ioc 0 (N/p),‖c p m‖ ≤ Real.log p) :
    ‖∑ m ∈ Ioc 0 (N/p),c p m‖ ≤ (N:ℝ)*(Real.log p/p):=by
  calc
    _ ≤ ∑ m ∈ Ioc 0 (N/p),‖c p m‖:=norm_sum_le _ _
    _ ≤ ∑ _m ∈ Ioc 0 (N/p),Real.log p:=sum_le_sum hc
    _=((N/p:ℕ):ℝ)*Real.log p:=by simp
    _≤((N:ℝ)/p)*Real.log p:=mul_le_mul_of_nonneg_right
      (xcd N p hp.pos) (Real.log_natCast_nonneg p)
    _ = _:=by ring
theorem xlu (c:ℕ → ℕ → ℂ) (N Z:ℕ)
    (hc : ∀ p ∈ Nat.primesLE Z,∀ m ∈ Ioc 0 (N/p),‖c p m‖ ≤ Real.log p) :
    ‖∑ p ∈ Nat.primesLE Z,∑ m ∈ Ioc 0 (N/p),c p m‖ ≤
      N*Real.log 4*(1+Real.log Z):=by
  calc
    _ ≤ ∑ p ∈ Nat.primesLE Z,‖∑ m ∈ Ioc 0 (N/p),c p m‖:=norm_sum_le _ _
    _ ≤ ∑ p ∈ Nat.primesLE Z,(N:ℝ)*(Real.log p/p):=by
      apply sum_le_sum
      intro p hp
      exact xjk c N p (Nat.mem_primesLE.mp hp).2 (hc p hp)
    _=(N:ℝ)*∑ p ∈ Nat.primesLE Z,Real.log p/p:=(mul_sum _ _ _).symm
    _≤(N:ℝ)*(Real.log 4*(1+Real.log Z)):=
      mul_le_mul_of_nonneg_left (xjv Z) (Nat.cast_nonneg N)
    _ = _:=by ring
lemma xlt (c:ℕ → ℕ → ℂ) (N m:ℕ) (hm:0 < m)
    (hc : ∀ p ∈ Nat.primesLE (N/m),‖c p m‖ ≤ Real.log p) :
    ‖∑ p ∈ Nat.primesLE (N/m),c p m‖ ≤ Real.log 4*(N:ℝ)/m:=by
  calc
    _ ≤ ∑ p ∈ Nat.primesLE (N/m),‖c p m‖:=norm_sum_le _ _
    _ ≤ ∑ p ∈ Nat.primesLE (N/m),Real.log p:=sum_le_sum hc
    _=Chebyshev.theta ((N/m:ℕ):ℝ):=(Chebyshev.theta_eq_sum_primesLE_log _).symm
    _≤ Real.log 4*((N/m:ℕ):ℝ):=Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (N/m))
    _≤ Real.log 4*((N:ℝ)/m):=mul_le_mul_of_nonneg_left
      (xcd N m hm) (Real.log_nonneg (by norm_num))
    _ = _:=by ring
theorem xls (c:ℕ → ℕ → ℂ) (N Z:ℕ)
    (hc : ∀ m ∈ Ioc 0 Z,∀ p ∈ Nat.primesLE (N/m),‖c p m‖ ≤ Real.log p) :
    ‖∑ m ∈ Ioc 0 Z,∑ p ∈ Nat.primesLE (N/m),c p m‖ ≤
      N*Real.log 4*(1+Real.log Z):=by
  calc
    _ ≤ ∑ m ∈ Ioc 0 Z,‖∑ p ∈ Nat.primesLE (N/m),c p m‖:=norm_sum_le _ _
    _ ≤ ∑ m ∈ Ioc 0 Z,Real.log 4*(N:ℝ)/m:=by
      apply sum_le_sum
      intro m hm
      exact xlt c N m (mem_Ioc.mp hm).1 (hc m hm)
    _=(N:ℝ)*Real.log 4*∑ m ∈ Ioc 0 Z,1/(m:ℝ):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro m hm
      ring
    _ ≤ _:=mul_le_mul_of_nonneg_left (xct Z) (by positivity)
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xhN (c:ℕ → ℂ) (Z K M:ℕ)
    (hZ:Z≤ K) (hK:K≤ M) (W:ℝ)
    (hc : ∀ m ∈ Ioc K M,‖c m‖ ≤ W) :
    ‖(∑ m ∈ Ioc Z M,c m) - ∑ m ∈ Ioc Z K,c m‖ ≤ (M-K:ℕ)*W:=by
  have he:=sum_Ioc_consecutive c hZ hK
  rw [← he,add_sub_cancel_left]
  calc
    _ ≤ ∑ m ∈ Ioc K M,‖c m‖:=norm_sum_le _ _
    _ ≤ ∑ _m ∈ Ioc K M,W:=sum_le_sum hc
    _ = _:=by simp
lemma xkF (Z D M:ℕ) (hZ:Z≤ M) :
    max Z (D*(M/D))≤ M:=by
  exact max_le hZ (by simpa [mul_comm] using Nat.div_mul_le_self M D)
lemma xkE (Z D M:ℕ) (hD:0 < D) :
    M-max Z (D*(M/D)) < D:=by
  have he:M-D*(M/D)=M%D:=by
    have h:=Nat.mod_add_div M D
    omega
  have hle:M-max Z (D*(M/D))≤ M-D*(M/D):=
    Nat.sub_le_sub_left (le_max_right _ _) M
  exact (hle.trans_eq he).trans_lt (Nat.mod_lt M hD)
lemma xkG (P:Finset ℕ) (M:ℕ → ℕ)
    (c:ℕ → ℕ → ℂ) (Z D:ℕ) (hD:0 < D)
    (hZ : ∀ p ∈ P,Z≤ M p)
    (hc : ∀ p ∈ P,∀ m ∈ Ioc Z (M p),‖c p m‖ ≤ Real.log p) :
    ‖(∑ p ∈ P,∑ m ∈ Ioc Z (M p),c p m) -
      ∑ p ∈ P,∑ m ∈ Ioc Z (max Z (D*(M p/D))),c p m‖ ≤
      (D:ℝ)*∑ p ∈ P,Real.log p:=by
  rw [←sum_sub_distrib,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p hp
  have hK:=xkF Z D (M p) (hZ p hp)
  have hn:=xhN (c p) Z (max Z (D*(M p/D))) (M p)
    (le_max_left _ _) hK (Real.log p) (fun m hm => hc p hp m
      (mem_Ioc.mpr ⟨lt_of_le_of_lt (le_max_left _ _) (mem_Ioc.mp hm).1,
        (mem_Ioc.mp hm).2⟩))
  apply hn.trans
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (xkE Z D (M p) hD).le)
    (Real.log_natCast_nonneg p)
lemma xkI {R:Type*} [AddCommMonoid R]
    (P:Finset ℕ) (M:ℕ → ℕ) (c:ℕ → ℕ → R) (Z D H:ℕ)
    (hH : ∀ p ∈ P,M p/D < H) :
    (∑ p ∈ P,∑ m ∈ Ioc Z (max Z (D*(M p/D))),c p m) =
      ∑ k ∈ range H,∑ p ∈ P.filter (fun p => M p/D=k),
        ∑ m ∈ Ioc Z (max Z (D*k)),c p m:=by
  classical
  symm
  calc
    _ = ∑ k ∈ range H,∑ p ∈ P.filter (fun p => M p/D=k),
        ∑ m ∈ Ioc Z (max Z (D*(M p/D))),c p m:=by
      apply sum_congr rfl
      intro k hk
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]
    _ = _:=sum_fiberwise_of_maps_to (fun p hp => mem_range.mpr (hH p hp)) _
lemma xjF (M H:ℕ) (hH:0 < H) :
    M/(M/H+1) < H:=by
  apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos (M/H))).mpr
  have h:=Nat.lt_mul_div_succ M hH
  simpa [mul_comm] using h
lemma xjG (M H:ℕ) (hH:0 < H) :
    ((M/H+1:ℕ):ℝ)≤(M:ℝ)/H+1:=by
  simp only [Nat.cast_add,Nat.cast_one]
  exact add_le_add (xcd M H hH) le_rfl
end JD
end OAI

namespace OAI
namespace JD
open Finset
open scoped ComplexConjugate
noncomputable def xaB (N:ℕ) (t:ℝ):ℝ:=
  ‖∑ n ∈ range N,xaa (t*n)‖^2
lemma xdJ (N:ℕ) (t:ℝ) :
    0≤ xaB N t:=sq_nonneg _
lemma xdI (N:ℕ) (t:ℝ) :
    xaB N (-t)=xaB N t:=by
  unfold xaB
  have he:(∑ n ∈ range N,xaa (-t*n)) =
      conj (∑ n ∈ range N,xaa (t*n)):=by
    rw [map_sum]
    apply sum_congr rfl
    intro n hn
    rw [xbM,neg_mul]
  rw [he,Complex.norm_conj]
lemma xhB (N:ℕ) :
    xaB N 0=(N:ℝ)^2:=by
  simp [xaB,xaa]
lemma xhA (N:ℕ) (t:ℝ) :
    ‖∑ u ∈ Ico (0:ℤ) N,xaa (t*u)‖^2=xaB N t:=by
  rw [Int.Ico_eq_finset_map,sum_map]
  simp [xaB]
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xbu (p h:ℕ):Finset (ZMod p):={0,-(h:ZMod p)}
lemma xed (p h:ℕ) :
    (xbu p h).card=if p ∣ h then 1 else 2:=by
  classical
  by_cases hh:p ∣ h
  · have hz:(h:ZMod p)=0:=(ZMod.natCast_eq_zero_iff h p).mpr hh
    simp [xbu,hz,hh]
  · have hz:(h:ZMod p) ≠ 0:=mt (ZMod.natCast_eq_zero_iff h p).mp hh
    simp [xbu,hh,hz]
lemma xiU (p h n:ℕ) :
    (n:ZMod p) ∈ xbu p h ↔ p ∣ n ∨ p ∣ n+h:=by
  classical
  simp only [xbu,mem_insert,mem_singleton]
  rw [ZMod.natCast_eq_zero_iff]
  have he:(n:ZMod p) = -(h:ZMod p) ↔ p ∣ n+h:=by
    rw [eq_neg_iff_add_eq_zero,←Nat.cast_add,ZMod.natCast_eq_zero_iff]
  exact or_congr_right he
lemma xee {p h:ℕ} (hp:p.Prime) :
    0≤1-((xbu p h).card:ℝ)/(p:ℝ) ∧
    1-((xbu p h).card:ℝ)/(p:ℝ) ≤
      (1-1/(p:ℝ))^2*(if p ∣ h then (1-1/(p:ℝ))⁻¹ else 1):=by
  have hp2:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
  have hp0:(0:ℝ) < p:=by linarith
  have hu:0 < 1-1/(p:ℝ):=by
    apply sub_pos.mpr
    exact (div_lt_one hp0).mpr (by linarith)
  rw [xed]
  split_ifs with hh
  · norm_num only [Nat.cast_one]
    constructor
    · exact hu.le
    · have he:(1-1/(p:ℝ))^2*(1-1/(p:ℝ))⁻¹=1-1/(p:ℝ):=by field_simp
      rw [he]
  · norm_num only [Nat.cast_ofNat,mul_one]
    constructor
    · exact sub_nonneg.mpr ((div_le_one hp0).mpr hp2)
    · simp only [div_eq_mul_inv,one_mul]
      nlinarith [sq_nonneg ((p:ℝ)⁻¹)]
lemma xiZ {P:Finset ℕ} {h:ℕ}
    (hP : ∀ p ∈ P,p.Prime) (hh:0 < h) :
    (∏ p ∈ P,(1-((xbu p h).card:ℝ)/(p:ℝ))) ≤
      (h:ℝ)/h.totient*(∏ p ∈ P,(1-1/(p:ℝ)))^2:=by
  classical
  have hfactor (p:ℕ) (hp:p.Prime):0 < 1-1/(p:ℝ):=by
    have hp2:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hsub:P.filter (fun p => p ∣ h) ⊆ h.primeFactors:=by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨hP p (mem_filter.mp hp).1,(mem_filter.mp hp).2,hh.ne'⟩
  have hprod:(∏ p ∈ P,if p ∣ h then (1-1/(p:ℝ))⁻¹ else 1) ≤
      ∏ p ∈ h.primeFactors,(1-1/(p:ℝ))⁻¹:=by
    rw [←prod_filter]
    apply prod_le_prod_of_subset_of_one_le hsub
    · intro p hp
      exact inv_nonneg.mpr (hfactor p (Nat.prime_of_mem_primeFactors (hsub hp))).le
    · intro p hp _
      apply (one_le_inv₀ (hfactor p (Nat.prime_of_mem_primeFactors hp))).mpr
      exact sub_le_self _ (by positivity)
  have htot:(h:ℝ)/h.totient = ∏ p ∈ h.primeFactors,(1-1/(p:ℝ))⁻¹:=by
    have he:=congrArg (fun x:ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors h)
    have he' : (h.totient:ℝ)=(h:ℝ)*∏ p ∈ h.primeFactors,(1-1/(p:ℝ)):=by
      simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_inv,one_div] using he
    have hhp:(0:ℝ) < ∏ p ∈ h.primeFactors,(1-1/(p:ℝ)):=
      prod_pos (fun p hp => hfactor p (Nat.prime_of_mem_primeFactors hp))
    rw [he',prod_inv_distrib]
    have hh0:(h:ℝ) ≠ 0:=by exact_mod_cast hh.ne'
    field_simp
  calc
    _ ≤ ∏ p ∈ P,((1-1/(p:ℝ))^2*(if p ∣ h then (1-1/(p:ℝ))⁻¹ else 1)):=
      Finset.prod_le_prod (fun p hp => (xee (hP p hp)).1)
        (fun p hp => (xee (hP p hp)).2)
    _=(∏ p ∈ P,(1-1/(p:ℝ)))^2 *
        (∏ p ∈ P,if p ∣ h then (1-1/(p:ℝ))⁻¹ else 1):=by rw [prod_mul_distrib,prod_pow]
    _≤(∏ p ∈ P,(1-1/(p:ℝ)))^2*((h:ℝ)/h.totient):=
      mul_le_mul_of_nonneg_left (hprod.trans_eq htot.symm) (sq_nonneg _)
    _ = _:=mul_comm _ _
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xaT (S:Finset ℕ) (m:ℕ):ℝ:=
  ∑ D ∈ S.powerset.filter (fun D => D.card ≤ m),(-1:ℝ)^D.card
theorem xfJ (S:Finset ℕ) (m:ℕ) :
    xaT S m = ∑ k ∈ range (m+1),(-1:ℝ)^k*(S.card.choose k):=by
  classical
  have hf:=sum_fiberwise_of_maps_to (g:=Finset.card)
    (s:=S.powerset.filter (fun D => D.card ≤ m)) (t:=range (m+1))
    (fun D hD => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hD).2))
    (fun D => (-1:ℝ)^D.card)
  rw [xaT,← hf]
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
theorem xcJ (S:Finset ℕ) (r:ℕ) :
    xaT S (2*r)=if S = ∅ then 1 else ((S.card-1).choose (2*r):ℝ):=by
  classical
  rw [xfJ]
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
theorem xdy (S:Finset ℕ) (r:ℕ):0≤ xaT S (2*r):=by
  rw [xcJ]
  split_ifs <;> positivity
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xfK (S:Finset ℕ) (r:ℕ) :
    xaT S (2*r)≤(if S = ∅ then 1 else 0)+(4:ℝ)^S.card/(4:ℝ)^r:=by
  classical
  rw [xcJ]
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
    · have hcr:2*r≤ S.card:=by omega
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
  ∑ E ∈ P.powerset,xak P g E*xaT E (2*r)
theorem xfz (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0≤ g p ∧ g p≤1) {B:ℝ} (hB : ∑ p ∈ P,g p≤ B) :
    brunMean P g r≤(∏ p ∈ P,(1-g p))+Real.exp (3*B)/(4:ℝ)^r:=by
  classical
  have he:(∑ E ∈ P.powerset,xak P g E*(if E = ∅ then 1 else 0)) =
      ∏ p ∈ P,(1-g p):=by
    rw [sum_eq_single ∅]
    · simp [xak]
    · intro E _ hE
      simp [hE]
    · simp
  have hm:(∑ E ∈ P.powerset,xak P g E*(4:ℝ)^E.card) =
      ∏ p ∈ P,(1+3*g p):=by
    simpa only [prod_const,show ∀ p,1-g p+g p*4=1+3*g p by intro p; ring] using
      xcH P g (fun _ => 4)
  have hp:(∏ p ∈ P,(1+3*g p))≤ Real.exp (3*B):=by
    calc
      _ ≤ ∏ p ∈ P,Real.exp (3*g p):=Finset.prod_le_prod
        (fun p hp => by linarith [(hg p hp).1])
        (fun p _ => by simpa only [add_comm] using Real.add_one_le_exp (3*g p))
      _=Real.exp (3*∑ p ∈ P,g p):=by rw [mul_sum,Real.exp_sum]
      _ ≤ _:=Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ ∑ E ∈ P.powerset,xak P g E *
        ((if E = ∅ then 1 else 0)+(4:ℝ)^E.card/(4:ℝ)^r):=by
      apply sum_le_sum
      intro E hE
      exact mul_le_mul_of_nonneg_left (xfK E r)
        (xck (mem_powerset.mp hE) hg)
    _=(∏ p ∈ P,(1-g p))+(∏ p ∈ P,(1+3*g p))/(4:ℝ)^r:=by
      simp only [mul_add,← mul_div_assoc,sum_add_distrib,← sum_div,he,hm]
    _ ≤ _:=add_le_add le_rfl (div_le_div_of_nonneg_right hp (pow_nonneg (by norm_num:(0:ℝ)≤4) r))
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xdx (P E:Finset ℕ) (m:ℕ) :
    xaT (P ∩ E) m = ∑ D ∈ P.powerset.filter (fun D => D.card ≤ m),
      if D ⊆ E then (-1:ℝ)^D.card else 0:=by
  classical
  rw [xaT,← sum_filter]
  apply sum_congr
  · ext D
    simp only [mem_filter,mem_powerset,subset_inter_iff]
    tauto
  · intros; rfl
theorem xfy (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ) :
    brunMean P g r = ∑ D ∈ P.powerset.filter (fun D => D.card≤2*r),
      (-1:ℝ)^D.card * ∏ p ∈ D,g p:=by
  classical
  have he (E:Finset ℕ) (hE:E ∈ P.powerset):E=P ∩ E:=by
    symm
    exact inter_eq_right.mpr (mem_powerset.mp hE)
  have hexp (E:Finset ℕ) (hE:E ∈ P.powerset):xaT E (2*r) =
      ∑ D ∈ P.powerset.filter (fun D => D.card≤2*r),
        if D ⊆ E then (-1:ℝ)^D.card else 0:=
    (congrArg (fun T => xaT T (2*r)) (he E hE)).trans (xdx P E (2*r))
  unfold brunMean
  rw [sum_congr rfl (fun E hE => congrArg (fun t => xak P g E*t) (hexp E hE))]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  calc
    _=(-1:ℝ)^D.card * ∑ E ∈ P.powerset,
        if D ⊆ E then xak P g E else 0:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro E _
      split_ifs <;> ring
    _ = _:=by rw [xfm P D g (mem_powerset.mp (mem_filter.mp hD).1)]
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xaW {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (r:ι → ℕ):Finset (ι → Finset ℕ):=by
  classical
  exact Fintype.piFinset (fun i => (P i).powerset.filter (fun D => D.card≤2*r i))
noncomputable def xax {ι:Type*} [Fintype ι] (D:ι → Finset ℕ):Finset ℕ:=
  univ.biUnion D
noncomputable def xbq {ι:Type*} [Fintype ι] (D:ι → Finset ℕ):ℝ:=
  ∏ i,(-1:ℝ)^(D i).card
theorem xbX {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (D:ι → Finset ℕ):D ∈ xaW P r ↔ ∀ i,D i ⊆ P i ∧ (D i).card≤2*r i:=by
  classical
  simp only [xaW,Fintype.mem_piFinset,mem_filter,mem_powerset]
theorem xfr {ι:Type*} [Fintype ι] (D:ι → Finset ℕ) : |xbq D| = 1:=by
  simp [xbq,abs_prod,abs_pow]
theorem xdw {ι:Type*} [Fintype ι] (P D:ι → Finset ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (hD : ∀ i,D i ⊆ P i) (i:ι) :
    xax D ∩ P i=D i:=by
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
theorem xfs {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) :
    Set.InjOn xax (xaW P r:Set (ι → Finset ℕ)):=by
  intro D hD F hF he
  funext i
  rw [← xdw P D hP (fun i => (xbX P r D).mp hD i |>.1),
    ← xdw P F hP (fun i => (xbX P r F).mp hF i |>.1),he]
theorem xfx {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (E:Finset ℕ):xaH (xax P) E ≤
      ∏ i,xaT (P i ∩ E) (2*r i):=by
  classical
  by_cases hd:Disjoint (xax P) E
  · have he (i:ι):P i ∩ E = ∅:=by
      apply disjoint_iff_inter_eq_empty.mp
      apply disjoint_left.mpr
      intro p hp hpe
      exact disjoint_left.mp hd (mem_biUnion.mpr ⟨i,mem_univ i,hp⟩) hpe
    simp [xaH,hd,he,xcJ]
  · simp only [xaH,hd,ite_false]
    exact prod_nonneg (fun i _ => xdy _ _)
theorem xft {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (E:Finset ℕ) :
    (∏ i,xaT (P i ∩ E) (2*r i)) =
      ∑ D ∈ xaW P r,if xax D ⊆ E then xbq D else 0:=by
  classical
  simp_rw [xdx]
  rw [prod_univ_sum]
  unfold xaW
  apply sum_congr rfl
  intro D _
  rw [Fintype.prod_ite_zero]
  have he:(∀ i,D i ⊆ E) ↔ xax D ⊆ E:=by
    simp only [xax,biUnion_subset,mem_univ,forall_true_left]
  simp only [he,xbq]
theorem xfu {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (g:ℕ → ℝ) :
    (∑ D ∈ xaW P r,xbq D * ∏ p ∈ xax D,g p) =
      ∏ i,brunMean (P i) g (r i):=by
  classical
  simp_rw [xfy]
  rw [prod_univ_sum]
  unfold xaW
  apply sum_congr rfl
  intro D hD
  have hDP (i:ι):D i ⊆ P i:=((xbX P r D).mp hD i).1
  have hd:(↑(univ:Finset ι):Set ι).PairwiseDisjoint D:=by
    intro i _ j _ hij
    exact (hP hij).mono (hDP i) (hDP j)
  rw [xax,prod_biUnion hd,xbq,← prod_mul_distrib]
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xfi {P Q E:Finset ℕ} (hQP:Q ⊆ P) :
    xaH P E≤ xaH Q E:=by
  classical
  by_cases h:Disjoint P E
  · simp [xaH,h,h.mono_left hQP]
  · simp only [xaH,h,ite_false]
    split_ifs <;> norm_num
theorem xfw {X ι:Type*} [Fintype X] [Fintype ι]
    (P:ι → Finset ℕ) (r:ι → ℕ) (E:X → Finset ℕ) (w:X → ℝ) :
    (∑ x,w x * ∏ i,xaT (P i ∩ E x) (2*r i)) =
      ∑ D ∈ xaW P r,xbq D*xcx E w (xax D):=by
  classical
  simp_rw [xft,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [xcx,mul_sum]
  apply sum_congr rfl
  intro x _
  split_ifs <;> ring
theorem xfv {X ι:Type*} [Fintype X] [Fintype ι]
    (Q:Finset ℕ) (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (hPQ : ∀ i,P i ⊆ Q)
    (E:X → Finset ℕ) (w:X → ℝ) (hw : ∀ x,0≤ w x)
    (M z:ℝ) (g:ℕ → ℝ)
    (hcut : ∀ D ∈ xaW P r,(∏ p ∈ xax D,p:ℕ)≤ z) :
    (∑ x,w x*xaH Q (E x)) ≤
      M*(∏ i,brunMean (P i) g (r i)) +
      ∑ D ∈ Q.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤ z),|xaZ E w M g D|:=by
  classical
  have hUQ:xax P ⊆ Q:=by
    intro p hp
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
    exact hPQ i hi
  calc
    _ ≤ ∑ x,w x * ∏ i,xaT (P i ∩ E x) (2*r i):=by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      exact (xfi hUQ).trans (xfx P r (E x))
    _=M*(∏ i,brunMean (P i) g (r i)) +
        ∑ D ∈ xaW P r,xbq D*xaZ E w M g (xax D):=by
      rw [xfw,← xfu P r hP,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro D _
      rw [xaZ]
      ring
    _≤ M*(∏ i,brunMean (P i) g (r i)) +
        ∑ D ∈ xaW P r,|xaZ E w M g (xax D)|:=by
      apply add_le_add le_rfl
      apply sum_le_sum
      intro D _
      calc
        _ ≤ |xbq D*xaZ E w M g (xax D)|:=le_abs_self _
        _ = _:=by rw [abs_mul,xfr,one_mul]
    _ ≤ _:=by
      apply add_le_add le_rfl
      refine le_trans (b:=∑ D ∈ (xaW P r).image xax,
        |xaZ E w M g D|) ?_ ?_
      · rw [Finset.sum_image (xfs P r hP)]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro F hF
        obtain ⟨D,hD,rfl⟩:=mem_image.mp hF
        apply mem_filter.mpr
        refine ⟨mem_powerset.mpr ?_,hcut D hD⟩
        intro p hp
        obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
        exact hPQ i (((xbX P r D).mp hD i).1 hi)
      · intro D _ _
        exact abs_nonneg _
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xmd (P:Finset ℕ) (g:ℕ → ℝ)
    (hg : ∀ p ∈ P,0≤ g p ∧ g p < 1) :
    (∑ p ∈ P,g p)≤ Real.log (∏ p ∈ P,(1-g p)⁻¹):=by
  rw [Real.log_prod (fun p hp => inv_ne_zero (by linarith [(hg p hp).2]))]
  apply sum_le_sum
  intro p hp
  rw [Real.log_inv]
  have h:=Real.log_le_sub_one_of_pos (show 0 < 1-g p by linarith [(hg p hp).2])
  linarith
theorem xfA (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0≤ g p ∧ g p≤1):0≤ brunMean P g r:=by
  classical
  apply sum_nonneg
  intro E hE
  exact mul_nonneg (xck (mem_powerset.mp hE) hg)
    (xdy E r)
theorem xfB (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0≤ g p ∧ g p < 1) {B:ℝ}
    (hB:(∏ p ∈ P,(1-g p)⁻¹)≤ Real.exp B) :
    brunMean P g r≤(∏ p ∈ P,(1-g p))*(1+Real.exp (4*B)/(4:ℝ)^r):=by
  have hpos:0 < ∏ p ∈ P,(1-g p):=prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hsum:(∑ p ∈ P,g p)≤ B:=by
    apply (xmd P g hg).trans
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
      xfz P g r (fun p hp => ⟨(hg p hp).1,(hg p hp).2.le⟩) hsum
    _≤(∏ p ∈ P,(1-g p))+((∏ p ∈ P,(1-g p))*Real.exp (4*B))/(4:ℝ)^r:=
      add_le_add le_rfl (div_le_div_of_nonneg_right he (by positivity))
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xfR (N:ℕ) :
    (∑ j ∈ range N,((j:ℝ)+1)/(2:ℝ)^j)=4-2*((N:ℝ)+2)/(2:ℝ)^N:=by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    push_cast
    field_simp
    ring
theorem xfS (N:ℕ) :
    (∑ j ∈ range N,((j:ℝ)+1)/(2:ℝ)^j)≤4:=by
  rw [xfR]
  have:0≤2*((N:ℝ)+2)/(2:ℝ)^N:=by positivity
  linarith
theorem xfO (N:ℕ) :
    (∑ j ∈ range N,1/(4:ℝ)^(j+1))=(1-1/(4:ℝ)^N)/3:=by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    field_simp
    ring
theorem xfQ (N:ℕ):(∑ j ∈ range N,1/(4:ℝ)^(j+1))≤1:=by
  rw [xfO]
  have:0≤1/(4:ℝ)^N:=by positivity
  linarith
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xfN {ι:Type*} [Fintype ι] (e:ι → ℝ)
    (he : ∀ i,0≤ e i):(∏ i,(1+e i))≤ Real.exp (∑ i,e i):=by
  calc
    _ ≤ ∏ i,Real.exp (e i):=Finset.prod_le_prod (fun i _ => by linarith [he i])
      (fun i _ => by simpa only [add_comm] using Real.add_one_le_exp (e i))
    _ = _:=(Real.exp_sum _ _).symm
theorem xfP (N:ℕ):(∑ i:Fin N,1/(4:ℝ)^(i.val+1))≤1:=by
  rw [Fin.sum_univ_eq_sum_range (fun j:ℕ => 1/(4:ℝ)^(j+1)) N]
  exact xfQ N
theorem xfM (N:ℕ) (B:ℝ) :
    (∏ i:Fin N,(1+Real.exp (4*B)/(4:ℝ)^(i.val+1)))≤ Real.exp (Real.exp (4*B)):=by
  have hs:(∑ i:Fin N,Real.exp (4*B)/(4:ℝ)^(i.val+1))≤ Real.exp (4*B):=by
    calc
      _=Real.exp (4*B)*(∑ i:Fin N,1/(4:ℝ)^(i.val+1)):=by rw [mul_sum]; simp only [mul_one_div]
      _ ≤ _:=mul_le_of_le_one_right (Real.exp_pos _).le (xfP N)
  exact (xfN (fun i:Fin N => Real.exp (4*B)/(4:ℝ)^(i.val+1))
    (fun i => by positivity)).trans (Real.exp_le_exp.mpr hs)
theorem xfL {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (g:ℕ → ℝ) (hg : ∀ i p,p ∈ P i → g p≤1) :
    0 ≤ ∏ i,∏ p ∈ P i,(1-g p):=by
  apply prod_nonneg
  intro i _
  exact prod_nonneg (fun p hp => sub_nonneg.mpr (hg i p hp))
theorem xfq {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (g:ℕ → ℝ) (r:ι → ℕ) {B:ℝ}
    (hg : ∀ i p,p ∈ P i → 0≤ g p ∧ g p < 1)
    (hB : ∀ i,(∏ p ∈ P i,(1-g p)⁻¹)≤ Real.exp B) :
    (∏ i,brunMean (P i) g (r i)) ≤
      (∏ i,∏ p ∈ P i,(1-g p)) * ∏ i,(1+Real.exp (4*B)/(4:ℝ)^(r i)):=by
  rw [← prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _
    exact xfA (P i) g (r i) (fun p hp => ⟨(hg i p hp).1,(hg i p hp).2.le⟩)
  · intro i _
    exact xfB (P i) g (r i) (hg i) (hB i)
theorem xfp (N:ℕ) (P:Fin N → Finset ℕ) (g:ℕ → ℝ) {B:ℝ}
    (hg : ∀ i p,p ∈ P i → 0≤ g p ∧ g p < 1)
    (hB : ∀ i,(∏ p ∈ P i,(1-g p)⁻¹)≤ Real.exp B) :
    (∏ i,brunMean (P i) g (i.val+1)) ≤
      (∏ i,∏ p ∈ P i,(1-g p))*Real.exp (Real.exp (4*B)):=by
  exact (xfq P g (fun i => i.val+1) hg hB).trans
    (mul_le_mul_of_nonneg_left (xfM N B)
      (xfL P g (fun i p hp => (hg i p hp).2.le)))
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xeu {P Q:Finset ℕ} {g:ℕ → ℝ} {κ A z a b R:ℝ}
    (hg : ∀ p ∈ P,0≤ g p ∧ g p < 1)
    (hp : ∀ p ∈ P,0 < (p:ℝ)) (hκ:0 ≤ κ) (hA:0≤ A)
    (hd:xbg P g κ A z) (hQP:Q ⊆ P)
    (ha:Real.log 2≤ a) (hab:a≤ b) (hbz:b≤ Real.log z) (hz:0 < z)
    (hQ : ∀ p ∈ Q,a≤ Real.log p ∧ Real.log p≤ b)
    (hR:0 < R) (hba:b≤ R*a) :
    (∏ p ∈ Q,(1-g p)⁻¹)≤ Real.exp (κ*Real.log R+A/Real.log 2):=by
  have h2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have ha0:0 < a:=h2.trans_le ha
  have hsub:Q ⊆ P.filter (fun p:ℕ => Real.exp a≤(p:ℝ) ∧ (p:ℝ)≤ Real.exp b):=by
    intro p hq
    refine mem_filter.mpr ⟨hQP hq,?_,?_⟩
    · exact (Real.exp_le_exp.mpr (hQ p hq).1).trans_eq (Real.exp_log (hp p (hQP hq)))
    · exact (Real.exp_log (hp p (hQP hq))).symm.trans_le (Real.exp_le_exp.mpr (hQ p hq).2)
  calc
    _ ≤ ∏ p ∈ P.filter (fun p:ℕ => Real.exp a≤(p:ℝ) ∧ (p:ℝ)≤ Real.exp b),(1-g p)⁻¹:=by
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
    _≤ R^κ*Real.exp (A/Real.log 2):=by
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
noncomputable def xaS (P:Finset ℕ) (L:ℝ) (j:ℕ):Finset ℕ:=
  P.filter (fun p => L/(2:ℝ)^(j+1) < Real.log p ∧ Real.log p≤ L/(2:ℝ)^j)
theorem xcl (P:Finset ℕ) (L:ℝ) (j:ℕ):xaS P L j ⊆ P:=
  filter_subset _ _
theorem xbY {L:ℝ} (hL:0≤ L) {i j:ℕ} (hij:i≤ j) :
    L/(2:ℝ)^j≤ L/(2:ℝ)^i:=by
  exact div_le_div_of_nonneg_left hL (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij)
theorem xfC (P:Finset ℕ) {L:ℝ} (hL:0≤ L) :
    Pairwise (fun i j:ℕ => Disjoint (xaS P L i) (xaS P L j)):=by
  intro i j hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi:=(mem_filter.mp hpi).2
  have hj:=(mem_filter.mp hpj).2
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (not_lt_of_ge (hj.2.trans (xbY hL hlt))) hi.1
  · exact (not_lt_of_ge (hi.2.trans (xbY hL hgt))) hj.1
theorem xcI (P:Finset ℕ) {L:ℝ} (hL:0≤ L) (N:ℕ) :
    Pairwise (fun i j:Fin N => Disjoint (xaS P L i.val) (xaS P L j.val)):=by
  intro i j hij
  exact xfC P hL (fun h => hij (Fin.ext h))
theorem xfH (P:Finset ℕ) {L:ℝ} (hL:0≤ L) (N:ℕ)
    (hN : ∀ p ∈ P,L/(2:ℝ)^N < Real.log p) :
    xax (fun j:Fin N => xaS P L j.val) =
      P.filter (fun p:ℕ => Real.log p≤ L):=by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
    obtain ⟨hp,hlo,hhi⟩:=mem_filter.mp hi
    exact mem_filter.mpr ⟨hp,hhi.trans (by simpa using xbY hL (Nat.zero_le i.val))⟩
  · intro hp
    obtain ⟨hp,hpL⟩:=mem_filter.mp hp
    have hex : ∃ n:ℕ,L/(2:ℝ)^n < Real.log p:=⟨N,hN p hp⟩
    let n:=Nat.find hex
    have hn:L/(2:ℝ)^n < Real.log p:=Nat.find_spec hex
    have hnN:n≤ N:=Nat.find_min' hex (hN p hp)
    have hn0:n ≠ 0:=by
      intro he
      simp only [he,pow_zero,div_one] at hn
      exact (not_lt_of_ge hpL) hn
    have hj:n-1 < N:=by omega
    have hjp:Real.log p≤ L/(2:ℝ)^(n-1):=by
      exact le_of_not_gt (Nat.find_min hex (show n-1 < n by omega))
    apply mem_biUnion.mpr
    refine ⟨⟨n-1,hj⟩,mem_univ _,mem_filter.mpr ⟨hp,?_,hjp⟩⟩
    simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0)] using hn
theorem xhj (L:ℝ) : ∃ N:ℕ,L/(2:ℝ)^N < Real.log 2:=by
  have hlog:0 < Real.log 2:=Real.log_pos (by norm_num)
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt (L/Real.log 2) (by norm_num:(1:ℝ)<2)
  refine ⟨N,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  exact (div_lt_iff₀ hlog).mp hN |>.trans_eq (mul_comm _ _)
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xcV {p:ℕ} (hp:p.Prime):Real.log 2≤ Real.log p:=
  Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
theorem xfD {P:Finset ℕ} {g:ℕ → ℝ} {κ A z L:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ)≤ z)
    (hg : ∀ p ∈ P,0≤ g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0≤ A)
    (hd:xbg P g κ A z) (hz:2≤ z) (hL:0≤ L) (hLz:L≤ Real.log z)
    (j:ℕ) :
    (∏ p ∈ xaS P L j,(1-g p)⁻¹)≤ Real.exp (κ*Real.log 2+A/Real.log 2):=by
  let a:=max (Real.log 2) (L/(2:ℝ)^(j+1))
  let b:=max (Real.log 2) (L/(2:ℝ)^j)
  have ha0:0≤ a:=(Real.log_pos (by norm_num:(1:ℝ)<2)).le.trans (le_max_left _ _)
  have hb:b≤ Real.log z:=max_le
    (Real.log_le_log (by norm_num) hz)
    ((xbY hL (Nat.zero_le j)).trans (by simpa using hLz))
  have hba:b≤2*a:=by
    apply max_le
    · have:=le_max_left (Real.log 2) (L/(2:ℝ)^(j+1))
      dsimp [a] at ha0 ⊢
      linarith
    · have hh:L/(2:ℝ)^j=2*(L/(2:ℝ)^(j+1)):=by rw [pow_succ]; field_simp
      rw [hh]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  apply xeu hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd (xcl P L j) (le_max_left _ _)
    (max_le_max le_rfl (xbY hL (Nat.le_succ j))) hb (by linarith) _ (by norm_num) hba
  intro p hp
  have hh:=mem_filter.mp hp
  exact ⟨max_le (xcV (hP p hh.1).1) hh.2.1.le,hh.2.2.trans (le_max_right _ _)⟩
theorem xfI {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ)≤ z)
    (hg : ∀ p ∈ P,0≤ g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0≤ A)
    (hd:xbg P g κ A z) (hz:2≤ z) :
    (∏ p ∈ P \ P.filter (fun p:ℕ => Real.log p≤ Real.log z/8),(1-g p)⁻¹) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2):=by
  have hz0:0 < z:=by linarith
  have hlz:0≤ Real.log z:=Real.log_nonneg (by linarith)
  apply xeu (a:=max (Real.log 2) (Real.log z/8)) (b:=Real.log z) (R:=8)
    hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd sdiff_subset (le_max_left _ _)
    (max_le (Real.log_le_log (by norm_num) hz) (by linarith)) le_rfl hz0 _ (by norm_num) _
  · intro p hp
    have hh:=Finset.mem_sdiff.mp hp
    have hlo:Real.log z/8≤ Real.log p:=by
      have hn : ¬ Real.log p≤ Real.log z/8:=fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩)
      linarith
    exact ⟨max_le (xcV (hP p hh.1).1) hlo,
      Real.log_le_log (by exact_mod_cast (hP p hh.1).1.pos) (hP p hh.1).2⟩
  · have hh:=le_max_right (Real.log 2) (Real.log z/8)
    linarith
theorem xlf {P Q:Finset ℕ} {g:ℕ → ℝ} {C:ℝ}
    (hQP:Q ⊆ P) (hg : ∀ p ∈ P,0≤ g p ∧ g p < 1)
    (hC:(∏ p ∈ P \ Q,(1-g p)⁻¹)≤ C) :
    (∏ p ∈ Q,(1-g p))≤ C*(∏ p ∈ P,(1-g p)):=by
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
theorem xfE (P:Finset ℕ) {L z:ℝ} (hL:0≤ L)
    (hscale:8*L≤ Real.log z) (hz:0 < z) (hp : ∀ p ∈ P,0 < (p:ℝ)) (N:ℕ)
    (D:Fin N → Finset ℕ)
    (hD:D ∈ xaW (fun j:Fin N => xaS P L j.val) (fun j => j.val+1)) :
    (∏ p ∈ xax D,p:ℕ)≤ z:=by
  classical
  have hchoice:=(xbX _ _ D).mp hD
  have hd:(↑(univ:Finset (Fin N)):Set (Fin N)).PairwiseDisjoint D:=by
    intro i _ j _ hij
    exact (xcI P hL N hij).mono (hchoice i).1 (hchoice j).1
  have hDP (p:ℕ) (hpu:p ∈ xax D):p ∈ P:=by
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hpu
    exact xcl P L i.val ((hchoice i).1 hi)
  have hpos:0 < (∏ p ∈ xax D,(p:ℝ)):=prod_pos (fun p hpu => hp p (hDP p hpu))
  have heq:((∏ p ∈ xax D,p:ℕ):ℝ) = ∏ p ∈ xax D,(p:ℝ):=by simp only [Nat.cast_prod]
  rw [heq]
  apply (Real.log_le_log_iff hpos hz).mp
  calc
    _ = ∑ i:Fin N,∑ p ∈ D i,Real.log p:=by
      rw [Real.log_prod (fun p hpu => (hp p (hDP p hpu)).ne'),xax,sum_biUnion hd]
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
    _≤2*L*4:=mul_le_mul_of_nonneg_left (xfS N) (by positivity)
    _≤ Real.log z:=by linarith
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xcm (κ A:ℝ):ℝ:=
  Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))+(κ*Real.log 8+A/Real.log 2))
theorem xfG {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ)≤ z)
    (hg : ∀ p ∈ P,0≤ g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0≤ A)
    (hd:xbg P g κ A z) (hz:2≤ z) (N:ℕ)
    (hN : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i:Fin N,∏ p ∈ xaS P (Real.log z/8) i.val,(1-g p)) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p ∈ P,(1-g p)):=by
  have hL:0≤ Real.log z/8:=div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have hdj:(↑(univ:Finset (Fin N)):Set (Fin N)).PairwiseDisjoint
      (fun i:Fin N => xaS P (Real.log z/8) i.val):=by
    intro i _ j _ hij
    exact xcI P hL N hij
  rw [← prod_biUnion hdj]
  change (∏ p ∈ xax (fun i:Fin N => xaS P (Real.log z/8) i.val),(1-g p)) ≤ _
  rw [xfH P hL N hN]
  exact xlf (filter_subset _ _) hg (xfI hP hg hκ hA hd hz)
theorem xfF {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ)≤ z)
    (hg : ∀ p ∈ P,0≤ g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0≤ A)
    (hd:xbg P g κ A z) (hz:2≤ z) (N:ℕ)
    (hN : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i:Fin N,brunMean (xaS P (Real.log z/8) i.val) g (i.val+1)) ≤
      xcm κ A*(∏ p ∈ P,(1-g p)):=by
  have hlog:0≤ Real.log z:=Real.log_nonneg (by linarith)
  have hL:0≤ Real.log z/8:=by positivity
  have hLz:Real.log z/8≤ Real.log z:=by linarith
  calc
    _≤(∏ i:Fin N,∏ p ∈ xaS P (Real.log z/8) i.val,(1-g p))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))):=by
      apply xfp
      · intro i p hp
        exact hg p (xcl _ _ _ hp)
      · intro i
        exact xfD hP hg hκ hA hd hz hL hLz i.val
    _≤(Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p ∈ P,(1-g p)))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))):=
      mul_le_mul_of_nonneg_right (xfG hP hg hκ hA hd hz N hN) (Real.exp_pos _).le
    _ = _:=by
      conv_rhs => rw [xcm,Real.exp_add]
      ring
theorem xhu:PI.xbU:=by
  intro κ A hκ hA
  refine ⟨xcm κ A,Real.exp_pos _,?_⟩
  intro X _ P E w M z g hz hM hw hP hg hd
  have hlog:0≤ Real.log z:=Real.log_nonneg (by linarith)
  have hL:0≤ Real.log z/8:=by positivity
  obtain ⟨N,hN⟩:=xhj (Real.log z/8)
  have hNP : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p:=
    fun p hp => hN.trans_le (xcV (hP p hp).1)
  have hpop:=xfv P (fun i:Fin N => xaS P (Real.log z/8) i.val)
    (fun i => i.val+1) (xcI P hL N)
    (fun i => xcl _ _ _) E w hw M z g
    (fun D hD => xfE P hL (by linarith) (by linarith)
      (fun p hp => by exact_mod_cast (hP p hp).1.pos) N D hD)
  apply hpop.trans
  apply add_le_add _ le_rfl
  calc
    _≤ M*(xcm κ A*(∏ p ∈ P,(1-g p))):=
      mul_le_mul_of_nonneg_left (xfF hP hg hκ.le hA hd hz N hNP) hM
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xbj (Q h:ℕ):ℕ:=by
  classical
  exact ((Ico 0 (Q+1)).filter (fun n => n.Prime ∧ (n+h).Prime)).card
theorem xiX (hPrim:OAI.JD.PI.xac) :
    ∃ C:ℝ,0 < C ∧ ∀ Q Z h:ℕ,3≤ Z → 0 < h →
      (xbj Q h:ℝ) ≤
        C*(Q+1:ℝ)*((h:ℝ)/h.totient)*
          (∏ p ∈ (Nat.primesLE Z).filter (fun p => 3 < p),(1-1/(p:ℝ)))^2 +
        2*(Z+1:ℝ)*(Z:ℝ)^2+(Z+1:ℝ):=by
  classical
  obtain ⟨C,hC,hbound⟩:=xmR xhu
    hPrim (k:=2) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro Q Z h hZ hh
  let P:=(Nat.primesLE Z).filter (fun p => 3 < p)
  have hP (p:ℕ) (hp:p ∈ P):p.Prime ∧ p≤ Z ∧ 2*2≤ p:=by
    obtain ⟨hps,hp3⟩:=mem_filter.mp hp
    obtain ⟨hpZ,hprime⟩:=Nat.mem_primesLE.mp hps
    exact ⟨hprime,hpZ,by omega⟩
  let A:=fun p => xbu p h
  let w:=fun n => ∏ p ∈ rootEvents P A n,(0:ℝ)
  have hw (n:ℕ):0≤ w n:=prod_nonneg (fun _ _ => le_rfl)
  have hsurvive (n:ℕ) (hn:n.Prime) (hnh:(n+h).Prime) (hZn:Z < n) :
      rootEvents P A n = ∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpP,hroot⟩:=mem_filter.mp hp
    have hprime:=(hP p hpP).1
    have hpZ:=(hP p hpP).2.1
    rcases (xiU p h n).mp hroot with hd | hd
    · have he:=(Nat.prime_dvd_prime_iff_eq hprime hn).mp hd
      omega
    · have he:=(Nat.prime_dvd_prime_iff_eq hprime hnh).mp hd
      omega
  have hpoint (n:ℕ) :
      (if n.Prime ∧ (n+h).Prime then (1:ℝ) else 0) ≤
        (if n≤ Z then (1:ℝ) else 0)+w n:=by
    by_cases hp:n.Prime ∧ (n+h).Prime
    · by_cases hnZ:n≤ Z
      · simpa only [if_pos hp,if_pos hnZ] using le_add_of_nonneg_right (hw n)
      · have he:=hsurvive n hp.1 hp.2 (by omega)
        simp [hp,hnZ,w,he]
    · simpa only [if_neg hp] using add_nonneg (by split_ifs <;> norm_num) (hw n)
  have hsmall:(∑ n ∈ Ico 0 (Q+1),if n≤ Z then (1:ℝ) else 0)≤(Z+1:ℝ):=by
    rw [sum_boole]
    have hs:(Ico 0 (Q+1)).filter (fun n => n≤ Z) ⊆ Icc 0 Z:=by
      intro n hn
      exact mem_Icc.mpr ⟨Nat.zero_le _,(mem_filter.mp hn).2⟩
    exact_mod_cast (show ((Ico 0 (Q+1)).filter (fun n => n≤ Z)).card≤ Z+1 by simpa using card_le_card hs)
  have hcount:(xbj Q h:ℝ)≤(Z+1:ℝ)+(∑ n ∈ Ico 0 (Q+1),w n):=by
    calc
      _ = ∑ n ∈ Ico 0 (Q+1),if n.Prime ∧ (n+h).Prime then (1:ℝ) else 0:=by
        simp [xbj]
      _ ≤ ∑ n ∈ Ico 0 (Q+1),((if n≤ Z then (1:ℝ) else 0)+w n):=
        sum_le_sum (fun n _ => hpoint n)
      _=(∑ n ∈ Ico 0 (Q+1),if n≤ Z then (1:ℝ) else 0)+(∑ n ∈ Ico 0 (Q+1),w n):=sum_add_distrib
      _ ≤ _:=add_le_add hsmall le_rfl
  have hsieve:=hbound P A (fun _ => 0) 0 (Q+1) Z (by omega) (by omega) hP
    (fun p _ => by simp [A,xed]; split_ifs <;> omega)
    (fun _ _ => by norm_num)
  simp only [Nat.cast_zero,sub_zero,mul_zero,add_zero] at hsieve
  have hdensity:=xiZ (fun p hp => (hP p hp).1) hh
  have hmult:=mul_le_mul_of_nonneg_left hdensity (show 0≤ C*(Q+1:ℝ) by positivity)
  change (∑ n ∈ Ico 0 (Q+1),w n) ≤ _ at hsieve
  dsimp only [A] at hsieve
  change (∏ p ∈ P,_) ≤ _ at hdensity
  push_cast at hsieve
  dsimp only [P] at hmult hsieve
  nlinarith
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xja (hPrim:OAI.JD.PI.xac) : ∃ A:ℝ,0 < A ∧ ∀ Z:ℕ,3≤ Z →
    (∏ p ∈ (Nat.primesLE Z).filter (fun p => 3 < p),(1-1/(p:ℝ)))≤ A/Real.log Z:=by
  obtain ⟨A,hA,hbound⟩:=xiT hPrim
  refine ⟨A*Real.log 3,by positivity,?_⟩
  intro Z hZ
  have he:xal (Z:ℝ) 3=(Nat.primesLE Z).filter (fun p => 3 < p):=by
    ext p
    simp only [xal,Nat.floor_natCast,mem_filter]
    exact and_congr_right (fun _ => by exact_mod_cast (Iff.rfl:3 < p ↔ 3 < p))
  have hh:=hbound 3 Z 1 (by norm_num) (by exact_mod_cast hZ) (by norm_num) (by norm_num)
  simpa only [xai,he,Real.rpow_one,mul_div_assoc] using hh
theorem xiY (hPrim:OAI.JD.PI.xac) :
    ∃ C:ℝ,0 < C ∧ ∀ Q Z h:ℕ,3≤ Z → 0 < h →
      (xbj Q h:ℝ) ≤
        C*(Q+1:ℝ)*((h:ℝ)/h.totient)/(Real.log Z)^2 +
        2*(Z+1:ℝ)*(Z:ℝ)^2+(Z+1:ℝ):=by
  obtain ⟨C,hC,hbound⟩:=(xiX hPrim)
  obtain ⟨A,hA,hproduct⟩:=(xja hPrim)
  refine ⟨C*A^2,by positivity,?_⟩
  intro Q Z h hZ hh
  have hlog:0 < Real.log Z:=Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hprod0:0 ≤ ∏ p ∈ (Nat.primesLE Z).filter (fun p => 3 < p),(1-1/(p:ℝ)):=by
    apply prod_nonneg
    intro p hp
    have hp3:(3:ℝ) < p:=by exact_mod_cast (mem_filter.mp hp).2
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have hsq:=(sq_le_sq₀ hprod0 (by positivity:0≤ A/Real.log Z)).mpr (hproduct Z hZ)
  calc
    _≤ C*(Q+1:ℝ)*((h:ℝ)/h.totient)*
        (∏ p ∈ (Nat.primesLE Z).filter (fun p => 3 < p),(1-1/(p:ℝ)))^2 +
        2*(Z+1:ℝ)*(Z:ℝ)^2+(Z+1:ℝ):=hbound Q Z h hZ hh
    _≤ C*(Q+1:ℝ)*((h:ℝ)/h.totient)*(A/Real.log Z)^2 +
        2*(Z+1:ℝ)*(Z:ℝ)^2+(Z+1:ℝ):=by
      gcongr
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
theorem xjb : ∀ᶠ X:ℝ in atTop,∃ Z:ℕ,
    3≤ Z ∧ Real.log X/8≤ Real.log Z ∧
      2*(Z+1:ℝ)*(Z:ℝ)^2+(Z+1:ℝ)≤ X/(Real.log X)^2:=by
  have hpower:=(tendsto_rpow_atTop (by norm_num:(0:ℝ) < 1/4)).eventually_ge_atTop 4
  have hsmall:=(xbB 2 (by norm_num:(0:ℝ) < 1/4)).const_mul 6
  simp only [mul_zero] at hsmall
  filter_upwards [hpower,Real.tendsto_log_atTop.eventually_ge_atTop (8*Real.log 2),
    hsmall.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),eventually_ge_atTop (2:ℝ)]
    with X hp hl he hX
  have hX0:0 < X:=by linarith
  have hlog:0 < Real.log X:=Real.log_pos (by linarith)
  let Z:ℕ:=⌊X^(1/4:ℝ)⌋₊
  have hZle:(Z:ℝ)≤ X^(1/4:ℝ):=Nat.floor_le (by positivity)
  have hZlt:X^(1/4:ℝ) < (Z:ℝ)+1:=Nat.lt_floor_add_one _
  have hZ3:3≤ Z:=by
    apply (Nat.le_floor_iff (by positivity:0≤ X^(1/4:ℝ))).mpr
    norm_num
    linarith
  have hZhalf:X^(1/4:ℝ)/2≤(Z:ℝ):=by linarith
  have hlogZ:Real.log X/8≤ Real.log Z:=by
    have hh:=Real.log_le_log (by positivity:0 < X^(1/4:ℝ)/2) hZhalf
    rw [Real.log_div (by positivity) (by norm_num),Real.log_rpow hX0] at hh
    linarith
  refine ⟨Z,hZ3,hlogZ,?_⟩
  have hpow3:(X^(1/4:ℝ))^3=X^(3/4:ℝ):=by
    rw [←Real.rpow_mul_natCast hX0.le]
    norm_num
  have hpowle:X^(1/4:ℝ)≤ X^(3/4:ℝ):=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hpoly:2*(Z+1:ℝ)*(Z:ℝ)^2+(Z+1:ℝ)≤6*X^(3/4:ℝ):=by
    have hZ0:(0:ℝ)≤ Z:=Nat.cast_nonneg _
    have hh:(Z:ℝ)+1≤2*X^(1/4:ℝ):=by linarith
    calc
      _≤2*(2*X^(1/4:ℝ))*(X^(1/4:ℝ))^2+2*X^(1/4:ℝ):=by gcongr
      _=4*X^(3/4:ℝ)+2*X^(1/4:ℝ):=by rw [←hpow3]; ring
      _ ≤ _:=by linarith
  have he' : 6*(Real.log X)^2≤ X^(1/4:ℝ):=by
    apply (div_le_one (by positivity:0 < X^(1/4:ℝ))).mp
    simpa only [Real.rpow_two,mul_div_assoc] using he
  have hmul:X^(1/4:ℝ)*X^(3/4:ℝ)=X:=by rw [←Real.rpow_add hX0]; norm_num
  apply hpoly.trans
  apply (le_div_iff₀ (sq_pos_of_pos hlog)).mpr
  have hh:=mul_le_mul_of_nonneg_right he' (Real.rpow_nonneg hX0.le (3/4))
  rw [hmul] at hh
  nlinarith
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
theorem xiW (hPrim:OAI.JD.PI.xac) : ∃ C:ℝ,0 < C ∧
    ∀ᶠ Q:ℕ in atTop,∀ h:ℕ,0 < h →
      (xbj Q h:ℝ)≤ C*((h:ℝ)/h.totient)*(Q:ℝ)/(Real.log Q)^2:=by
  obtain ⟨C,hC,hbound⟩:=(xiY hPrim)
  refine ⟨128*C+1,by positivity,?_⟩
  have hscale:=tendsto_natCast_atTop_atTop.eventually xjb
  filter_upwards [hscale,eventually_ge_atTop 2] with Q hscale hQ
  intro h hh
  obtain ⟨Z,hZ,hlogZ,herr⟩:=hscale
  have hQR:(2:ℝ)≤ Q:=by exact_mod_cast hQ
  have hQ0:(0:ℝ) < Q:=by linarith
  have hlogQ:0 < Real.log Q:=Real.log_pos (by linarith)
  have hlogZ0:0 < Real.log Z:=Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hφ:(0:ℝ) < h.totient:=by exact_mod_cast (Nat.totient_pos.mpr hh)
  have hw:1≤(h:ℝ)/h.totient:=(one_le_div hφ).mpr (by exact_mod_cast Nat.totient_le h)
  have hrecip:1/(Real.log Z)^2≤64/(Real.log Q)^2:=by
    apply (div_le_div_iff₀ (sq_pos_of_pos hlogZ0) (sq_pos_of_pos hlogQ)).mpr
    nlinarith
  have hmain:C*(Q+1:ℝ)*((h:ℝ)/h.totient)/(Real.log Z)^2 ≤
      128*C*((h:ℝ)/h.totient)*(Q:ℝ)/(Real.log Q)^2:=by
    calc
      _=C*(Q+1:ℝ)*((h:ℝ)/h.totient)*(1/(Real.log Z)^2):=by ring
      _≤ C*(2*(Q:ℝ))*((h:ℝ)/h.totient)*(64/(Real.log Q)^2):=by
        gcongr
        linarith
      _ = _:=by ring
  have herr' : 2*(Z+1:ℝ)*(Z:ℝ)^2+(Z+1:ℝ) ≤
      ((h:ℝ)/h.totient)*(Q:ℝ)/(Real.log Q)^2:=by
    exact herr.trans (by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith)
  have hb:=hbound Q Z h hZ hh
  calc
    _≤ C*(Q+1:ℝ)*((h:ℝ)/h.totient)/(Real.log Z)^2 +
        (2*(Z+1:ℝ)*(Z:ℝ)^2+(Z+1:ℝ)):=by linarith
    _≤128*C*((h:ℝ)/h.totient)*(Q:ℝ)/(Real.log Q)^2 +
        ((h:ℝ)/h.totient)*(Q:ℝ)/(Real.log Q)^2:=add_le_add hmain herr'
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
theorem xiV (Q h:ℕ):xbj Q h≤ Q+1:=by
  classical
  exact (card_filter_le _ _).trans_eq (by simp)
theorem xjc (hPrim:OAI.JD.PI.xac) : ∃ C:ℝ,0 < C ∧
    ∀ Q h:ℕ,2≤ Q → 0 < h →
      (xbj Q h:ℝ)≤ C*((h:ℝ)/h.totient)*(Q:ℝ)/(Real.log Q)^2:=by
  obtain ⟨C,hC,hbound⟩:=(xiW hPrim)
  obtain ⟨Q₀,hQ₀⟩:=eventually_atTop.mp hbound
  let K:ℕ:=max 2 Q₀
  let D:ℝ:=C+2*(Real.log K)^2
  have hD:0 < D:=by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro Q h hQ hh
  have hφ:(0:ℝ) < h.totient:=by exact_mod_cast Nat.totient_pos.mpr hh
  have hw:1≤(h:ℝ)/h.totient:=(one_le_div hφ).mpr (by exact_mod_cast Nat.totient_le h)
  have hlogQ:0 < Real.log Q:=Real.log_pos (by exact_mod_cast (show 1 < Q by omega))
  have hQR:(0:ℝ) < Q:=by exact_mod_cast (show 0 < Q by omega)
  by_cases hlarge:K≤ Q
  · have hb:=hQ₀ Q ((le_max_right _ _).trans hlarge) h hh
    apply hb.trans
    have hCD:C≤ D:=by
      dsimp [D]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))
    gcongr
  · have hQK:(Q:ℝ)≤ K:=by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hlarge))
    have hlogK:0≤ Real.log K:=Real.log_nonneg (by exact_mod_cast (show 1≤ K by dsimp [K]; omega))
    have hlogle:=Real.log_le_log hQR hQK
    have hsq:2*(Real.log Q)^2≤ D:=by dsimp [D]; nlinarith
    have hcoef:2*(Real.log Q)^2≤ D*((h:ℝ)/h.totient):=
      hsq.trans (le_mul_of_one_le_right hD.le hw)
    calc
      (xbj Q h:ℝ)≤ Q+1:=by exact_mod_cast xiV Q h
      _≤2*(Q:ℝ):=by
        have hQr:(2:ℝ)≤ Q:=by exact_mod_cast hQ
        linarith
      _ ≤ _:=by
        apply (le_div_iff₀ (sq_pos_of_pos hlogQ)).mpr
        nlinarith [mul_le_mul_of_nonneg_right hcoef hQR.le]
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xhg (P:Finset ℕ) (K:ℤ → ℝ)
    (hK : ∀ h,K (-h)=K h) :
    (∑ p ∈ P,∑ r ∈ P,K ((r:ℤ)-p)) =
      (P.card:ℝ)*K 0+2*(∑ p ∈ P,∑ r ∈ P,if p < r then K ((r:ℤ)-p) else 0):=by
  classical
  have hpoint (p r:ℕ):K ((r:ℤ)-p) =
      (if p=r then K 0 else 0) +
      (if p < r then K ((r:ℤ)-p) else 0) +
      (if r < p then K ((r:ℤ)-p) else 0):=by
    rcases lt_trichotomy p r with h | h | h
    · simp [h,ne_of_lt h,not_lt_of_ge h.le]
    · subst r
      simp
    · simp [h,ne_of_gt h,not_lt_of_ge h.le]
  have hsym:(∑ p ∈ P,∑ r ∈ P,if r < p then K ((r:ℤ)-p) else 0) =
      ∑ p ∈ P,∑ r ∈ P,if p < r then K ((r:ℤ)-p) else 0:=by
    rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro r hr
    rw [show (p:ℤ)-r = -((r:ℤ)-p) by ring,hK]
  calc
    _ = ∑ p ∈ P,∑ r ∈ P,
        ((if p=r then K 0 else 0) +
        (if p < r then K ((r:ℤ)-p) else 0) +
        (if r < p then K ((r:ℤ)-p) else 0)):=by
      exact sum_congr rfl (fun p _ => sum_congr rfl (fun r _ => hpoint p r))
    _ = _:=by
      simp only [sum_add_distrib]
      rw [hsym]
      simp
      ring
lemma xjw (P:Finset ℕ) (Q X:ℕ)
    (hP : ∀ p ∈ P,p.Prime ∧ p≤ Q)
    (hspan : ∀ p ∈ P,∀ r ∈ P,r-p≤ X) (K:ℕ → ℝ) (hK : ∀ h,0≤ K h) :
    (∑ p ∈ P,∑ r ∈ P,if p < r then K (r-p) else 0) ≤
      ∑ h ∈ Icc 1 X,(xbj Q h:ℝ)*K h:=by
  classical
  let T:=(P ×ˢ P).filter (fun pr => pr.1 < pr.2)
  let e:=fun pr:ℕ × ℕ => (pr.2-pr.1,pr.1)
  let g:=fun hp:ℕ × ℕ => if hp.2.Prime ∧ (hp.2+hp.1).Prime then K hp.1 else 0
  have hT:(∑ p ∈ P,∑ r ∈ P,if p < r then K (r-p) else 0) =
      ∑ pr ∈ T,K (pr.2-pr.1):=by
    simp only [T,sum_filter,sum_product]
  have hi:Set.InjOn e T:=by
    intro pr hpr qr hqr he
    change pr ∈ T at hpr
    change qr ∈ T at hqr
    obtain ⟨hp,hr,hlt⟩:=by simpa only [T,mem_filter,mem_product,and_assoc] using hpr
    obtain ⟨hq,hs,hlt'⟩:=by simpa only [T,mem_filter,mem_product,and_assoc] using hqr
    dsimp [e] at he
    have h1:=congrArg Prod.fst he
    have h2:=congrArg Prod.snd he
    exact Prod.ext h2 (by omega)
  have himage:T.image e ⊆ (Icc 1 X) ×ˢ (Ico 0 (Q+1)):=by
    intro hp hhp
    obtain ⟨⟨p,r⟩,hpr,rfl⟩:=mem_image.mp hhp
    obtain ⟨hp,hr,hlt⟩:=by simpa only [T,mem_filter,mem_product,and_assoc] using hpr
    obtain ⟨_,hpQ⟩:=hP p hp
    obtain ⟨_,hrQ⟩:=hP r hr
    have hd:=hspan p hp r hr
    simp only [e,mem_product,mem_Icc,mem_Ico]
    omega
  have hterm (pr:ℕ × ℕ) (hpr:pr ∈ T):K (pr.2-pr.1)≤ g (e pr):=by
    obtain ⟨hp,hr,hlt⟩:=by simpa only [T,mem_filter,mem_product,and_assoc] using hpr
    have heq:pr.1+(pr.2-pr.1)=pr.2:=Nat.add_sub_of_le hlt.le
    simp [g,e,heq,(hP _ hp).1,(hP _ hr).1]
  rw [hT]
  refine le_trans (b := ∑ a ∈ (Icc 1 X) ×ˢ (Ico 0 (Q+1)),g a) ?_ (le_of_eq ?_)
  · refine le_trans (b := ∑ a ∈ T.image e,g a) ?_ ?_
    · rw [sum_image hi]
      exact sum_le_sum hterm
    · exact sum_le_sum_of_subset_of_nonneg himage (fun hp _ _ => by
        dsimp [g]; split_ifs <;> simp [hK])
  rw [sum_product]
  apply sum_congr rfl
  intro h hh
  change (∑ p ∈ Ico 0 (Q+1),if p.Prime ∧ (p+h).Prime then K h else 0) = _
  rw [←sum_filter]
  simp [xbj]
theorem xjn (hPrim:OAI.JD.PI.xac) : ∃ C:ℝ,0 < C ∧
    ∀ (Q X:ℕ) (P:Finset ℕ),2≤ Q →
    (∀ p ∈ P,p.Prime ∧ p≤ Q) →
    (∀ p ∈ P,∀ r ∈ P,r-p≤ X) → ∀ K:ℤ → ℝ,
    (∀ h,0≤ K h) → (∀ h,K (-h)=K h) →
    (∑ p ∈ P,∑ r ∈ P,K ((r:ℤ)-p)) ≤
      (P.card:ℝ)*K 0+2*C*(Q:ℝ)/(Real.log Q)^2 *
        ∑ h ∈ Icc 1 X,((h:ℝ)/h.totient)*K h:=by
  obtain ⟨C,hC,hbound⟩:=(xjc hPrim)
  refine ⟨C,hC,?_⟩
  intro Q X P hQ hP hspan K hK hsym
  rw [xhg P K hsym]
  have hcast (p r:ℕ) (h:p < r):((r-p:ℕ):ℤ)=(r:ℤ)-p:=
    Int.ofNat_sub h.le
  have hupper:=xjw P Q X hP hspan
    (fun h => K h) (fun h => hK h)
  have heq:(∑ p ∈ P,∑ r ∈ P,if p < r then K ((r-p:ℕ):ℤ) else 0) =
      ∑ p ∈ P,∑ r ∈ P,if p < r then K ((r:ℤ)-p) else 0:=by
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro r hr
    split_ifs with h
    · rw [hcast p r h]
    · rfl
  rw [heq] at hupper
  have hweighted:(∑ h ∈ Icc 1 X,(xbj Q h:ℝ)*K h) ≤
      C*(Q:ℝ)/(Real.log Q)^2 * ∑ h ∈ Icc 1 X,((h:ℝ)/h.totient)*K h:=by
    rw [mul_sum]
    apply sum_le_sum
    intro h hh
    have hhpos:0 < h:=(mem_Icc.mp hh).1
    have hb:=mul_le_mul_of_nonneg_right (hbound Q h hQ hhpos) (hK h)
    convert! hb using 1
    ring
  have hs:=hupper.trans hweighted
  calc
    _≤(P.card:ℝ)*K 0+2*(C*(Q:ℝ)/(Real.log Q)^2 *
        ∑ h ∈ Icc 1 X,((h:ℝ)/h.totient)*K h):=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by norm_num:(0:ℝ)≤2))
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
theorem xiN (N:ℕ):Nat.primeCounting N≤ N:=by
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc
    _≤(Icc 1 N).card:=card_le_card (fun p hp =>
      mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le,(Nat.mem_primesLE.mp hp).1⟩)
    _=N:=by simp
theorem xfV:PI.xeU:=by
  obtain ⟨x₀,hx₀⟩:=eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (by norm_num:(0:ℝ) < 1))
  let C:ℝ:=max (Real.log 4+1) (Real.log (max 2 x₀))
  have hC:0≤ C:=(by positivity:(0:ℝ)≤ Real.log 4+1).trans (le_max_left _ _)
  refine ⟨C,hC,fun x hx => ?_⟩
  have hlog:0 < Real.log x:=Real.log_pos (by linarith)
  by_cases hxx:x₀≤ x
  · exact (hx₀ x hxx).trans (by
      apply div_le_div_of_nonneg_right _ hlog.le
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · have hpn:(Nat.primeCounting ⌊x⌋₊ : ℝ)≤(⌊x⌋₊ : ℝ):=by
      exact_mod_cast xiN ⌊x⌋₊
    have hp:(Nat.primeCounting ⌊x⌋₊ : ℝ)≤ x:=
      hpn.trans (Nat.floor_le (by linarith))
    have hlC:Real.log x≤ C:=
      (Real.log_le_log (by linarith) ((le_of_not_ge hxx).trans (le_max_right _ _))).trans
        (le_max_right _ _)
    apply (le_div_iff₀ hlog).mpr
    calc
      _≤ x*Real.log x:=mul_le_mul_of_nonneg_right hp hlog.le
      _≤ x*C:=mul_le_mul_of_nonneg_left hlC (by linarith)
      _ = _:=mul_comm _ _
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xjl (hPrim:OAI.JD.PI.xac) : ∃ C:ℝ,0 < C ∧
    ∀ (Q X Y:ℕ) (P:Finset ℕ) (b:ℕ → ℂ) (c:ℤ → ℂ) (θ:ℝ) (a:ℤ),
    2≤ Q → (∀ p ∈ P,p.Prime ∧ p≤ Q) →
    (∀ p ∈ P,∀ r ∈ P,r-p≤ X) →
    (∀ p ∈ P,‖b p‖ ≤ Real.log Q) →
    (∀ n ∈ Ico a (a+Y),‖c n‖ ≤ 1) →
    ‖∑ n ∈ Ico a (a+Y),c n * ∑ p ∈ P,b p*xaa (θ*p*n)‖^2 ≤
      C*((Q:ℝ)*Real.log Q*(Y:ℝ)^2+(Q:ℝ)*
        ∑ h ∈ Icc 1 X,((h:ℝ)/h.totient)*xaB (2*Y) (θ*h)):=by
  obtain ⟨C₁,hC₁,hpair⟩:=(xjn hPrim)
  obtain ⟨C₂,hC₂,hcount⟩:=xfV
  refine ⟨4*C₂+2*C₁,by positivity,?_⟩
  intro Q X Y P b c θ a hQ hP hspan hb hc
  have hQ' : (2:ℝ)≤ Q:=by exact_mod_cast hQ
  have hlog:0 < Real.log Q:=Real.log_pos (by linarith)
  have hcountP:(P.card:ℝ)≤ C₂*(Q:ℝ)/Real.log Q:=by
    have hsub:P ⊆ Nat.primesLE Q:=fun p hp => Nat.mem_primesLE.mpr ⟨(hP p hp).2,(hP p hp).1⟩
    have hcard:(P.card:ℝ)≤ Nat.primeCounting Q:=by
      exact_mod_cast (card_le_card hsub).trans_eq (Nat.primesLE_card_eq_primeCounting Q)
    exact hcard.trans (by simpa using hcount Q hQ')
  let K:=fun h:ℤ => xaB (2*Y) (θ*h)
  have hK : ∀ h,0≤ K h:=fun h => xdJ _ _
  have heven : ∀ h,K (-h)=K h:=by
    intro h
    simp only [K,Int.cast_neg,mul_neg,xdI]
  have hpairs:=hpair Q X P hQ hP hspan K hK heven
  have hgeom (p r:ℕ) :
      ‖∑ u ∈ Ico (0:ℤ) (2*Y),xaa (θ*((p:ℝ)-r)*u)‖^2=K ((r:ℤ)-p):=by
    have hg:=xhA (2*Y) (θ*((p:ℝ)-r))
    simp only [Nat.cast_mul,Nat.cast_ofNat] at hg
    rw [hg]
    change xaB (2*Y) (θ*((p:ℝ)-r)) =
      xaB (2*Y) (θ*(((r:ℤ)-p:ℤ):ℝ))
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
      show θ*((p:ℝ)-r) = -(θ*((r:ℝ)-p)) by ring,xdI]
  have hcoeff:(∑ p ∈ P,∑ r ∈ P,‖b p‖*‖b r‖*
      ‖∑ u ∈ Ico (0:ℤ) (2*Y),xaa (θ*((p:ℝ)-r)*u)‖^2) ≤
      (Real.log Q)^2 * ∑ p ∈ P,∑ r ∈ P,K ((r:ℤ)-p):=by
    simp only [mul_sum]
    apply sum_le_sum
    intro p hp
    apply sum_le_sum
    intro r hr
    rw [hgeom]
    apply mul_le_mul_of_nonneg_right _ (hK _)
    simpa only [pow_two] using mul_le_mul (hb p hp) (hb r hr) (norm_nonneg _) hlog.le
  have hmain:=(xlE P b c θ a Y hc).trans
    (hcoeff.trans (mul_le_mul_of_nonneg_left hpairs (sq_nonneg (Real.log Q))))
  have hdiag:(Real.log Q)^2*(P.card:ℝ)*(2*(Y:ℝ))^2 ≤
      4*C₂*((Q:ℝ)*Real.log Q*(Y:ℝ)^2):=by
    have hh:=mul_le_mul_of_nonneg_left hcountP
      (show 0≤(Real.log Q)^2*(2*(Y:ℝ))^2 by positivity)
    convert! hh using 1 <;> field_simp
    ring
  have heq:(Real.log Q)^2*((P.card:ℝ)*K 0 +
      2*C₁*(Q:ℝ)/(Real.log Q)^2 * ∑ h ∈ Icc 1 X,((h:ℝ)/h.totient)*K h) =
      (Real.log Q)^2*(P.card:ℝ)*(2*(Y:ℝ))^2 +
      2*C₁*((Q:ℝ)*∑ h ∈ Icc 1 X,((h:ℝ)/h.totient)*K h):=by
    simp only [K,Int.cast_zero,mul_zero,xhB,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  rw [heq] at hmain
  have hA:0≤(Q:ℝ)*Real.log Q*(Y:ℝ)^2:=by positivity
  have hB:0≤(Q:ℝ)*∑ h ∈ Icc 1 X,((h:ℝ)/h.totient)*K h:=by
    apply mul_nonneg (Nat.cast_nonneg _)
    exact sum_nonneg (fun h _ => mul_nonneg (by positivity) (hK h))
  change _≤(4*C₂+2*C₁)*((Q:ℝ)*Real.log Q*(Y:ℝ)^2 +
    (Q:ℝ)*∑ h ∈ Icc 1 X,((h:ℝ)/h.totient)*K h)
  nlinarith [mul_nonneg hC₂ hB,mul_nonneg hC₁.le hA]
end JD
end OAI

namespace OAI
namespace JD
open Finset
open scoped ComplexConjugate
noncomputable def xaI {q:ℕ} [NeZero q] (N:ℕ) (x:ZMod q):ℝ:=
  ‖∑ n ∈ range N,ZMod.stdAddChar (x*(n:ZMod q))‖^2
lemma xdD {q:ℕ} [NeZero q] (N:ℕ) (x:ZMod q) :
    0≤ xaI N x:=sq_nonneg _
lemma xgT {q:ℕ} [NeZero q] (n m:ℕ) :
    (∑ x:ZMod q,ZMod.stdAddChar (x*(n:ZMod q))*conj (ZMod.stdAddChar (x*(m:ZMod q)))) =
      if (n:ZMod q) = m then (q:ℂ) else 0:=by
  have he (x:ZMod q):ZMod.stdAddChar (x*(n:ZMod q))*conj (ZMod.stdAddChar (x*(m:ZMod q))) =
      ZMod.stdAddChar (x*((n:ZMod q)-(m:ZMod q))):=by
    rw [xeL,←AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [he]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
  simp only [sub_eq_zero,ZMod.card]
  split_ifs <;> simp
lemma xgQ {q:ℕ} [NeZero q] {N:ℕ} (hN:N≤ q) :
    (∑ x:ZMod q,xaI N x)=(q:ℝ)*N:=by
  have he:=OAI.Problem337.VaughanBilinear.xdG (univ:Finset (ZMod q)) (range N)
    (fun _ => (1:ℂ)) (fun x n => ZMod.stdAddChar (x*(n:ZMod q)))
  simp only [one_mul,map_one,mul_one] at he
  apply Complex.ofReal_injective
  change ((∑ x:ZMod q,‖∑ n ∈ range N,ZMod.stdAddChar (x*(n:ZMod q))‖^2:ℝ):ℂ) = _
  rw [he]
  simp_rw [xgT]
  have hi (n:ℕ) (hn:n ∈ range N) (m:ℕ) (hm:m ∈ range N) :
      ((n:ZMod q) = m) ↔ n = m:=by
    rw [ZMod.natCast_eq_natCast_iff']
    rw [Nat.mod_eq_of_lt ((mem_range.mp hn).trans_le hN),
      Nat.mod_eq_of_lt ((mem_range.mp hm).trans_le hN)]
  have hs:(∑ n ∈ range N,∑ m ∈ range N,
      if (n:ZMod q) = m then (q:ℂ) else 0)=(N:ℂ)*q:=by
    calc
      _ = ∑ n ∈ range N,∑ m ∈ range N,if n=m then (q:ℂ) else 0:=by
        apply sum_congr rfl
        intro n hn
        apply sum_congr rfl
        intro m hm
        simp only [hi n hn m hm]
      _ = ∑ _n ∈ range N,(q:ℂ):=by
        apply sum_congr rfl
        intro n hn
        simp [hn]
      _ = _:=by simp
  rw [hs]
  push_cast
  ring
lemma xgR {q:ℕ} [NeZero q] (N:ℕ)
    (x:ZMod q) (hx:x ≠ 0) :
    xaI N x=xaI (N%q) x:=by
  have hzero:(∑ n ∈ range q,ZMod.stdAddChar (x*(n:ZMod q)))=0:=by
    rw [←xcY (fun y => ZMod.stdAddChar (x*y))]
    simpa only [mul_comm x,ZMod.card,if_neg hx,Nat.cast_zero] using
      AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar q)
  have he:=xcS (fun y:ZMod q => ZMod.stdAddChar (x*y)) N
  rw [hzero,mul_zero,zero_add] at he
  exact congrArg (fun z:ℂ => ‖z‖^2) he
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xka {q:ℕ} [NeZero q] (f:ZMod q → ℝ) :
    (∑ x:ZMod q,f x) = ∑ n ∈ range q,f (n:ZMod q):=by
  apply Complex.ofReal_injective
  push_cast
  exact xcY (fun x => (f x:ℂ))
lemma xiD {q:ℕ} (f:ZMod q → ℝ) (L:ℕ) :
    (∑ n ∈ range L,f (n:ZMod q))=((L/q:ℕ):ℝ) *
      (∑ n ∈ range q,f (n:ZMod q)) + ∑ n ∈ range (L%q),f (n:ZMod q):=by
  apply Complex.ofReal_injective
  push_cast
  exact xcS (fun x => (f x:ℂ)) L
lemma xiC {q:ℕ} [NeZero q]
    (f:ZMod q → ℝ) (hf : ∀ x,0≤ f x) {A:ℝ} (hA:0≤ A)
    (hperiod:(∑ x:ZMod q,f x)≤(q:ℝ)*A) (L:ℕ) :
    (∑ n ∈ range L,f (n:ZMod q))≤((L:ℝ)+q)*A:=by
  rw [xiD]
  have hrem:(∑ n ∈ range (L%q),f (n:ZMod q)) ≤ ∑ n ∈ range q,f (n:ZMod q):=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mod_lt L (NeZero.pos q)).le)
      (fun n _ _ => hf _)
  have hdiv:((L/q:ℕ):ℝ)*(q:ℝ)≤ L:=by exact_mod_cast Nat.div_mul_le_self L q
  have hp:(∑ n ∈ range q,f (n:ZMod q))≤(q:ℝ)*A:=by
    rw [←xka]
    exact hperiod
  calc
    _≤((L/q:ℕ):ℝ)*(∑ n ∈ range q,f (n:ZMod q)) +
        ∑ n ∈ range q,f (n:ZMod q):=add_le_add le_rfl hrem
    _=(((L/q:ℕ):ℝ)+1)*(∑ n ∈ range q,f (n:ZMod q)):=by ring
    _≤(((L/q:ℕ):ℝ)+1)*((q:ℝ)*A):=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ _:=by nlinarith [mul_le_mul_of_nonneg_right hdiv hA]
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xgS {q:ℕ} [NeZero q] (N:ℕ) :
    xaI N (0:ZMod q)=(N:ℝ)^2:=by
  simp [xaI]
theorem xgV {q:ℕ} [NeZero q]
    (N L:ℕ) (u:(ZMod q)ˣ) :
    (∑ n ∈ Icc 1 L,if q ∣ n then 0 else
      xaI N ((n:ZMod q)*(u:ZMod q))) ≤
      (N:ℝ)*((L:ℝ)+2*q):=by
  classical
  let g:ZMod q → ℝ:=fun x => if x=0 then 0 else xaI N x
  let f:ZMod q → ℝ:=fun x => g (u.mulRight x)
  have hg (x:ZMod q):0≤ g x:=by
    dsimp [g]
    split_ifs
    · exact le_rfl
    · exact xdD _ _
  have hperiodg:(∑ x:ZMod q,g x)≤(q:ℝ)*N:=by
    calc
      _ ≤ ∑ x:ZMod q,xaI (N%q) x:=by
        apply sum_le_sum
        intro x hx
        by_cases hx0:x=0
        · simpa only [g,if_pos hx0] using xdD (N%q) x
        · simp only [g,if_neg hx0,xgR N x hx0]
          exact le_rfl
      _=(q:ℝ)*((N%q:ℕ):ℝ):=xgQ (Nat.mod_lt N (NeZero.pos q)).le
      _ ≤ _:=mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mod_le N q) (Nat.cast_nonneg q)
  have hperiod:(∑ x:ZMod q,f x)≤(q:ℝ)*N:=by
    have he:(∑ x:ZMod q,f x) = ∑ x:ZMod q,g x:=
      Fintype.sum_equiv u.mulRight _ _ (fun _ => rfl)
    rw [he]
    exact hperiodg
  have hvalue (n:ℕ):f (n:ZMod q)=if q ∣ n then 0 else
      xaI N ((n:ZMod q)*(u:ZMod q)):=by
    have hz:((n:ZMod q)*(u:ZMod q)=0) ↔ (n:ZMod q)=0:=by
      constructor
      · intro hn
        apply u.mulRight.injective
        simpa only [Units.mulRight_apply,zero_mul] using hn
      · intro hn
        simp [hn]
    change (if (n:ZMod q)*(u:ZMod q)=0 then 0 else _) = _
    simp only [hz,ZMod.natCast_eq_zero_iff,Units.mulRight_apply]
  have hpre:=xiC f (fun x => hg _) (Nat.cast_nonneg N)
    hperiod (L+1)
  have hsub:Icc 1 L ⊆ range (L+1):=by
    intro n hn
    simp only [mem_Icc,mem_range] at hn ⊢
    omega
  have hsum:(∑ n ∈ Icc 1 L,f (n:ZMod q)) ≤
      ∑ n ∈ range (L+1),f (n:ZMod q):=
    sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hg _)
  simp_rw [←hvalue]
  refine hsum.trans (hpre.trans ?_)
  have hq:(1:ℝ)≤ q:=by exact_mod_cast NeZero.pos q
  push_cast
  nlinarith [(Nat.cast_nonneg N:(0:ℝ)≤ N)]
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xeO (L q:ℕ) :
    (∑ n ∈ Icc 1 L,if q ∣ n then (1:ℝ) else 0)=((L/q:ℕ):ℝ):=by
  have hi:Icc 1 L=Ico 1 (L+1):=by
    ext n
    simp only [mem_Icc,mem_Ico]
    omega
  have hs:(∑ n ∈ Icc 1 L,if q ∣ n then (1:ℝ) else 0) =
      ∑ n ∈ range L,if q ∣ n+1 then (1:ℝ) else 0:=by
    rw [hi]
    symm
    simpa only [Nat.zero_add,Nat.Ico_zero_eq_range] using
      sum_Ico_add' (fun n => if q ∣ n then (1:ℝ) else 0) 0 L 1
  rw [hs,sum_boole,Nat.card_multiples]
theorem xgW {q:ℕ} [NeZero q] (N L:ℕ) (u:(ZMod q)ˣ) :
    (∑ n ∈ Icc 1 L,xaI N ((n:ZMod q)*(u:ZMod q))) ≤
      (N:ℝ)^2*(L:ℝ)/q+(N:ℝ)*((L:ℝ)+2*q):=by
  have hzero (n:ℕ) (hn:q ∣ n) :
      xaI N ((n:ZMod q)*(u:ZMod q))=(N:ℝ)^2:=by
    have hz:=(ZMod.natCast_eq_zero_iff n q).mpr hn
    rw [hz,zero_mul,xgS]
  have hsplit (n:ℕ):xaI N ((n:ZMod q)*(u:ZMod q)) =
      (if q ∣ n then (N:ℝ)^2 else 0) +
      (if q ∣ n then 0 else xaI N ((n:ZMod q)*(u:ZMod q))):=by
    by_cases hn:q ∣ n <;> simp [hn,hzero]
  have hpeak:(∑ n ∈ Icc 1 L,if q ∣ n then (N:ℝ)^2 else 0) =
      (N:ℝ)^2*((L/q:ℕ):ℝ):=by
    calc
      _=(N:ℝ)^2*(∑ n ∈ Icc 1 L,if q ∣ n then (1:ℝ) else 0):=by
        rw [mul_sum]
        apply sum_congr rfl
        intro n hn
        split_ifs <;> simp
      _ = _:=by rw [xeO]
  have hsum:(∑ n ∈ Icc 1 L,xaI N ((n:ZMod q)*(u:ZMod q))) =
      (N:ℝ)^2*((L/q:ℕ):ℝ) +
      ∑ n ∈ Icc 1 L,if q ∣ n then 0 else xaI N ((n:ZMod q)*(u:ZMod q)):=by
    have ht:=sum_congr rfl (fun n (_:n ∈ Icc 1 L) => hsplit n)
    rw [ht,sum_add_distrib,hpeak]
  have hdiv:((L/q:ℕ):ℝ)≤(L:ℝ)/q:=by
    apply (le_div_iff₀ (by exact_mod_cast NeZero.pos q:(0:ℝ) < q)).mpr
    exact_mod_cast Nat.div_mul_le_self L q
  rw [hsum]
  exact add_le_add (by simpa only [mul_div_assoc] using
    mul_le_mul_of_nonneg_left hdiv (sq_nonneg (N:ℝ)))
    (xgV N L u)
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xgU {q:ℕ} [NeZero q]
    (N h a:ℕ) (ha:a.Coprime q) :
    xaI N ((h:ZMod q)*(ZMod.unitOfCoprime a ha:ZMod q)) =
      xaB N ((a:ℝ)/q*h):=by
  unfold xaI xaB
  congr 1
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [ZMod.coe_unitOfCoprime]
  have he:((h:ZMod q)*(a:ZMod q))*(j:ZMod q)=((a*h*j:ℕ):ZMod q):=by
    push_cast
    ring
  rw [he,xeK]
  congr 1
  push_cast
  ring
theorem xjN {q:ℕ} [NeZero q]
    (N L a:ℕ) (ha:a.Coprime q) :
    (∑ h ∈ Icc 1 L,xaB N ((a:ℝ)/q*h)) ≤
      (N:ℝ)^2*(L:ℝ)/q+(N:ℝ)*((L:ℝ)+2*q):=by
  simp_rw [←xgU N _ a ha]
  exact xgW N L (ZMod.unitOfCoprime a ha)
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xjO (q:ℕ) (hq:0 < q)
    (a:ℕ) (ha:a.Coprime q) (d N L:ℕ) :
    (∑ k ∈ Icc 1 L,xaB N ((a:ℝ)/q*d*k)) ≤
      (N:ℝ)^2*(L:ℝ)*(Nat.gcd d q:ℝ)/q +
      (N:ℝ)*((L:ℝ)+2*((q/Nat.gcd d q:ℕ):ℝ)):=by
  let g:=Nat.gcd d q
  let q':=q/g
  let d':=d/g
  have hg:0 < g:=Nat.gcd_pos_of_pos_right d hq
  have hgd:g ∣ d:=Nat.gcd_dvd_left d q
  have hgq:g ∣ q:=Nat.gcd_dvd_right d q
  have hq' : 0 < q':=Nat.div_pos (Nat.le_of_dvd hq hgq) hg
  let:NeZero q':=⟨hq'.ne'⟩
  have hd' : d'.Coprime q':=Nat.coprime_div_gcd_div_gcd hg
  have ha' : a.Coprime q':=ha.of_dvd_right (Nat.div_dvd_of_dvd hgq)
  have hc:(a*d').Coprime q':=ha'.mul_left hd'
  have hqr:(q:ℝ)=(g:ℝ)*(q':ℝ):=by
    exact_mod_cast (Nat.mul_div_cancel' hgq).symm
  have hdr:(d:ℝ)=(g:ℝ)*(d':ℝ):=by
    exact_mod_cast (Nat.mul_div_cancel' hgd).symm
  have hgR:(g:ℝ) ≠ 0:=by exact_mod_cast hg.ne'
  have hqR:(q':ℝ) ≠ 0:=by exact_mod_cast hq'.ne'
  have hphase:(a:ℝ)/(q:ℝ)*d=((a*d':ℕ):ℝ)/(q':ℝ):=by
    rw [hqr,hdr,Nat.cast_mul]
    field_simp
  have hbound:=xjN N L (a*d') hc
  simp_rw [hphase]
  apply hbound.trans_eq
  change (N:ℝ)^2*(L:ℝ)/(q':ℝ)+(N:ℝ)*((L:ℝ)+2*(q':ℝ)) =
    (N:ℝ)^2*(L:ℝ)*(g:ℝ)/(q:ℝ)+(N:ℝ)*((L:ℝ)+2*(q':ℝ))
  congr 1
  rw [hqr]
  field_simp
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xjB {n:ℕ} (hn:0 < n) :
    (∏ p ∈ n.primeFactors,(1+1/(p:ℝ))) ≤
      ∑ d ∈ n.divisors,1/(d:ℝ):=by
  classical
  rw [prod_one_add]
  let e:=fun S:Finset ℕ => ∏ p ∈ S,p
  have hi:Set.InjOn e n.primeFactors.powerset:=by
    intro S hS T hT he
    change S ∈ n.primeFactors.powerset at hS
    change T ∈ n.primeFactors.powerset at hT
    have hSP:=mem_powerset.mp hS
    have hTP:=mem_powerset.mp hT
    have hpS : ∀ p ∈ S,p.Prime:=fun p hp => Nat.prime_of_mem_primeFactors (hSP hp)
    have hpT : ∀ p ∈ T,p.Prime:=fun p hp => Nat.prime_of_mem_primeFactors (hTP hp)
    have he':=congrArg Nat.primeFactors he
    simpa only [e,Nat.primeFactors_prod hpS,Nat.primeFactors_prod hpT] using he'
  have him:n.primeFactors.powerset.image e ⊆ n.divisors:=by
    intro d hd
    obtain ⟨S,hS,rfl⟩:=mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨
      (prod_dvd_prod_of_subset S n.primeFactors id (mem_powerset.mp hS)).trans
        (Nat.prod_primeFactors_dvd n),hn.ne'⟩
  refine le_trans (b := ∑ d ∈ n.primeFactors.powerset.image e,1/(d:ℝ)) ?_ ?_
  · rw [sum_image hi]
    apply sum_le_sum
    intro S hS
    simp [e,Nat.cast_prod,one_div,prod_inv_distrib]
  · exact sum_le_sum_of_subset_of_nonneg him (fun d _ _ => by positivity)
lemma xmu {n:ℕ} (hn:0 < n) :
    (n:ℝ)/n.totient = ∏ p ∈ n.primeFactors,(1-1/(p:ℝ))⁻¹:=by
  have hfactor (p:ℕ) (hp:p ∈ n.primeFactors):0 < 1-1/(p:ℝ):=by
    have hp2:(2:ℝ)≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hprod:0 < ∏ p ∈ n.primeFactors,(1-1/(p:ℝ)):=prod_pos hfactor
  have hn0:(n:ℝ) ≠ 0:=by exact_mod_cast hn.ne'
  rw [xeR,prod_inv_distrib]
  field_simp
theorem xmt {n:ℕ} (hn:0 < n) :
    (n:ℝ)/n.totient≤ Real.exp 2 * ∑ d ∈ n.divisors,1/(d:ℝ):=by
  have hp2 (p:ℕ) (hp:p ∈ n.primeFactors):(2:ℝ)≤ p:=by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hx (p:ℕ) (hp:p ∈ n.primeFactors) :
      0≤1/(p:ℝ)^2 ∧ 1/(p:ℝ)^2≤1/2:=by
    constructor
    · positivity
    · have hp':=hp2 p hp
      apply (div_le_iff₀ (sq_pos_of_pos (by linarith:(0:ℝ) < p))).mpr
      nlinarith
  have hquad:=xcq n.primeFactors (fun p => 1/(p:ℝ)^2) hx
  have hsum:(∑ p ∈ n.primeFactors,1/(p:ℝ)^2)≤1:=by
    simpa using xeQ n.primeFactors (N:=1) (by decide)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt)
  have hquad' : (∏ p ∈ n.primeFactors,(1-1/(p:ℝ)^2)⁻¹)≤ Real.exp 2:=
    hquad.trans (Real.exp_le_exp.mpr (by linarith))
  have he (p:ℕ) (hp:p ∈ n.primeFactors) :
      (1-1/(p:ℝ))⁻¹=(1+1/(p:ℝ))*(1-1/(p:ℝ)^2)⁻¹:=by
    have hp':=hp2 p hp
    have hp0:(p:ℝ) ≠ 0:=by linarith
    have h1:1-1/(p:ℝ) ≠ 0:=by
      have hh:=(div_lt_one (by linarith:(0:ℝ) < p)).mpr (by linarith:(1:ℝ) < p)
      linarith
    have h2:1-1/(p:ℝ)^2 ≠ 0:=by linarith [(hx p hp).2]
    have hid:(1-1/(p:ℝ))*(1+1/(p:ℝ))=1-1/(p:ℝ)^2:=by
      field_simp
      ring
    rw [←div_eq_mul_inv]
    apply (eq_div_iff h2).mpr
    rw [←hid,←mul_assoc,inv_mul_cancel₀ h1,one_mul]
  rw [xmu hn]
  calc
    _=(∏ p ∈ n.primeFactors,(1+1/(p:ℝ))) *
        (∏ p ∈ n.primeFactors,(1-1/(p:ℝ)^2)⁻¹):=by
      rw [←prod_mul_distrib]
      exact prod_congr rfl he
    _≤(∏ p ∈ n.primeFactors,(1+1/(p:ℝ)))*Real.exp 2:=
      mul_le_mul_of_nonneg_left hquad' (prod_nonneg (fun p hp => by positivity))
    _≤ Real.exp 2 * ∑ d ∈ n.divisors,1/(d:ℝ):=by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (xjB hn) (Real.exp_pos 2).le
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xmw (F:ℕ → ℝ)
    (hF : ∀ n,0≤ F n) (X:ℕ) :
    (∑ h ∈ Ioc 0 X,((h:ℝ)/h.totient)*F h) ≤
      Real.exp 2 * ∑ d ∈ Ioc 0 X,(1/(d:ℝ)) * ∑ k ∈ Ioc 0 (X/d),F (d*k):=by
  have hpoint (h:ℕ) (hh:h ∈ Ioc 0 X) :
      ((h:ℝ)/h.totient)*F h ≤
        Real.exp 2 * ∑ d ∈ h.divisors,(1/(d:ℝ))*F (d*(h/d)):=by
    calc
      _≤(Real.exp 2 * ∑ d ∈ h.divisors,1/(d:ℝ))*F h:=
        mul_le_mul_of_nonneg_right (xmt (mem_Ioc.mp hh).1) (hF h)
      _=Real.exp 2 * ∑ d ∈ h.divisors,(1/(d:ℝ))*F (d*(h/d)):=by
        rw [mul_assoc,sum_mul]
        congr 1
        apply sum_congr rfl
        intro d hd
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  calc
    _ ≤ ∑ h ∈ Ioc 0 X,Real.exp 2 * ∑ d ∈ h.divisors,(1/(d:ℝ))*F (d*(h/d)):=
      sum_le_sum hpoint
    _=Real.exp 2 * ∑ d ∈ Ioc 0 X,∑ k ∈ Ioc 0 (X/d),(1/(d:ℝ))*F (d*k):=by
      rw [←mul_sum]
      exact congrArg (fun x:ℝ => Real.exp 2*x)
        (xdh (fun d k => (1/(d:ℝ))*F (d*k)) X)
    _ = _:=by simp only [mul_sum]
end JD
end OAI

namespace OAI
namespace JD
open Finset
private lemma xjQ (q:ℕ) (hq:0 < q)
    (a:ℕ) (ha:a.Coprime q) (d:ℕ) (hd:0 < d) (N X:ℕ) :
    (1/(d:ℝ))*(∑ k ∈ Ioc 0 (X/d),xaB N ((a:ℝ)/q*d*k)) ≤
      ((N:ℝ)^2*X/q)*((Nat.gcd d q:ℝ)/(d:ℝ)^2) +
      ((N:ℝ)*X)*(1/(d:ℝ)^2)+(2*(N:ℝ)*q)*(1/(d:ℝ)):=by
  have hi:Ioc 0 (X/d)=Icc 1 (X/d):=by
    ext k
    simp only [mem_Ioc,mem_Icc]
    omega
  have hp:=xjO q hq a ha d N (X/d)
  rw [←hi] at hp
  have hdR:(0:ℝ) < d:=by exact_mod_cast hd
  have hqR:(0:ℝ) < q:=by exact_mod_cast hq
  have hfloor:((X/d:ℕ):ℝ)≤(X:ℝ)/d:=by
    apply (le_div_iff₀ hdR).mpr
    exact_mod_cast Nat.div_mul_le_self X d
  have hquot:((q/Nat.gcd d q:ℕ):ℝ)≤ q:=by exact_mod_cast Nat.div_le_self q (Nat.gcd d q)
  have hpeak:(N:ℝ)^2*((X/d:ℕ):ℝ)*(Nat.gcd d q:ℝ)/q ≤
      (N:ℝ)^2*((X:ℝ)/d)*(Nat.gcd d q:ℝ)/q:=by
    convert! mul_le_mul_of_nonneg_left hfloor
      (show 0≤(N:ℝ)^2*(Nat.gcd d q:ℝ)/q by positivity) using 1 <;> ring
  have hrest:(N:ℝ)*(((X/d:ℕ):ℝ)+2*((q/Nat.gcd d q:ℕ):ℝ)) ≤
      (N:ℝ)*((X:ℝ)/d+2*q):=by
    gcongr
  have hm:=mul_le_mul_of_nonneg_left (hp.trans (add_le_add hpeak hrest))
    (show 0≤1/(d:ℝ) by positivity)
  convert! hm using 1
  field_simp
  ring
theorem xmv (q:ℕ) (hq:0 < q)
    (a:ℕ) (ha:a.Coprime q) (N X:ℕ) :
    (∑ h ∈ Ioc 0 X,((h:ℝ)/h.totient)*xaB N ((a:ℝ)/q*h)) ≤
      2*Real.exp 2*((N:ℝ)^2*X*(1+Real.log q)/q +
        (N:ℝ)*X+(N:ℝ)*q*(1+Real.log X)):=by
  have hstart:=xmw
    (fun h => xaB N ((a:ℝ)/q*h))
    (fun h => xdJ _ _) X
  have hp (d:ℕ) (hd:d ∈ Ioc 0 X) :
      (1/(d:ℝ))*(∑ k ∈ Ioc 0 (X/d),xaB N ((a:ℝ)/q*(d*k:ℕ))) ≤
      ((N:ℝ)^2*X/q)*((Nat.gcd d q:ℝ)/(d:ℝ)^2) +
      ((N:ℝ)*X)*(1/(d:ℝ)^2)+(2*(N:ℝ)*q)*(1/(d:ℝ)):=by
    simpa only [Nat.cast_mul,mul_assoc] using
      xjQ q hq a ha d (mem_Ioc.mp hd).1 N X
  have hsum:=sum_le_sum hp
  simp only [sum_add_distrib,←mul_sum] at hsum
  have hbound:((N:ℝ)^2*X/q)*(∑ d ∈ Ioc 0 X,(Nat.gcd d q:ℝ)/(d:ℝ)^2) +
      ((N:ℝ)*X)*(∑ d ∈ Ioc 0 X,1/(d:ℝ)^2) +
      (2*(N:ℝ)*q)*(∑ d ∈ Ioc 0 X,1/(d:ℝ)) ≤
      ((N:ℝ)^2*X/q)*(2*(1+Real.log q))+((N:ℝ)*X)*2 +
        (2*(N:ℝ)*q)*(1+Real.log X):=by
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (xhz q X hq) (by positivity))
      (mul_le_mul_of_nonneg_left (xei X) (by positivity)))
      (mul_le_mul_of_nonneg_left (xct X) (by positivity))
  have hh:=hstart.trans (mul_le_mul_of_nonneg_left (hsum.trans hbound) (Real.exp_pos 2).le)
  convert! hh using 1
  ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xjx (hPrim:OAI.JD.PI.xac) : ∃ C:ℝ,0 < C ∧
    ∀ (Q X Y q a:ℕ) (P:Finset ℕ) (b:ℕ → ℂ) (c:ℤ → ℂ) (v:ℤ),
    2≤ Q → 1≤ X → 0 < q → a.Coprime q →
    (∀ p ∈ P,p.Prime ∧ p≤ Q) → (∀ p ∈ P,∀ r ∈ P,r-p≤ X) →
    (∀ p ∈ P,‖b p‖ ≤ Real.log Q) →
    (∀ n ∈ Ico v (v+Y),‖c n‖ ≤ 1) →
    ‖∑ n ∈ Ico v (v+Y),c n * ∑ p ∈ P,b p*xaa ((a:ℝ)/q*p*n)‖^2 ≤
      C*((Q:ℝ)*Real.log Q*(Y:ℝ)^2 +
        Q*(Y:ℝ)^2*X*(1+Real.log q)/q+Q*Y*X+Q*Y*q*(1+Real.log X)):=by
  obtain ⟨C,hC,hbase⟩:=(xjl hPrim)
  refine ⟨8*Real.exp 2*C,by positivity,?_⟩
  intro Q X Y q a P b c v hQ hX hq ha hP hspan hb hc
  let A:=(Q:ℝ)*Real.log Q*(Y:ℝ)^2
  let B:=(Y:ℝ)^2*X*(1+Real.log q)/q
  let D:=(Y:ℝ)*X
  let E:=(Y:ℝ)*q*(1+Real.log X)
  have hqlog:0≤ Real.log q:=Real.log_nonneg (by exact_mod_cast hq)
  have hXlog:0≤ Real.log X:=Real.log_nonneg (by exact_mod_cast hX)
  have hA:0≤ A:=by
    dsimp [A]
    have hlog:0≤ Real.log Q:=Real.log_nonneg (by exact_mod_cast (show 1≤ Q by omega))
    positivity
  have hB:0≤ B:=by dsimp [B]; positivity
  have hD:0≤ D:=by dsimp [D]; positivity
  have hE:0≤ E:=by dsimp [E]; positivity
  have hi:Ioc 0 X=Icc 1 X:=by
    ext h
    simp only [mem_Ioc,mem_Icc]
    omega
  have hk:=xmv q hq a ha (2*Y) X
  rw [hi] at hk
  have hk' : (∑ h ∈ Icc 1 X,((h:ℝ)/h.totient)*
      xaB (2*Y) ((a:ℝ)/q*h)) ≤
      2*Real.exp 2*(4*B+2*D+2*E):=by
    convert! hk using 1
    dsimp [B,D,E]
    push_cast
    ring
  have hk'' : (∑ h ∈ Icc 1 X,((h:ℝ)/h.totient)*
      xaB (2*Y) ((a:ℝ)/q*h))≤8*Real.exp 2*(B+D+E):=by
    apply hk'.trans
    nlinarith [mul_nonneg (Real.exp_pos 2).le hD,mul_nonneg (Real.exp_pos 2).le hE]
  have hp:=hbase Q X Y P b c ((a:ℝ)/q) v hQ hP hspan hb hc
  have hp':=hp.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hk'' (Nat.cast_nonneg Q))) hC.le)
  have hexp:1≤8*Real.exp 2:=by
    have h:=Real.one_le_exp (by norm_num:(0:ℝ)≤2)
    linarith
  have heq:(Q:ℝ)*Real.log Q*(Y:ℝ)^2 +
      Q*(Y:ℝ)^2*X*(1+Real.log q)/q+Q*Y*X+Q*Y*q*(1+Real.log X) =
      A+(Q:ℝ)*(B+D+E):=by dsimp [A,B,D,E]; ring
  rw [heq]
  change _≤ C*(A+(Q:ℝ)*(8*Real.exp 2*(B+D+E))) at hp'
  apply hp'.trans
  have haexp:=mul_le_mul_of_nonneg_right hexp hA
  nlinarith
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xmb {R:Type*} [AddCommMonoid R] (F:ℤ → R) (Z K:ℕ) :
    (∑ n ∈ Ioc Z K,F n) = ∑ n ∈ Ioc (Z:ℤ) K,F n:=by
  apply sum_bij (fun (n:ℕ) _ => (n:ℤ))
  · intro n hn
    simp only [mem_Ioc] at hn ⊢
    exact_mod_cast hn
  · intro n hn m hm he
    exact_mod_cast he
  · intro n hn
    have hn0:0≤ n:=(Int.natCast_nonneg Z).trans (mem_Ioc.mp hn).1.le
    refine ⟨n.toNat,?_,Int.toNat_of_nonneg hn0⟩
    simp only [mem_Ioc] at hn ⊢
    omega
  · intro n hn
    rfl
lemma xjy (P:Finset ℕ) (b c:ℕ → ℂ)
    (θ:ℝ) (Z K:ℕ) (hZ:Z≤ K) :
    (∑ p ∈ P,∑ n ∈ Ioc Z K,b p*c n*xaa (θ*p*n)) =
      ∑ n ∈ Ico ((Z:ℤ)+1) ((Z:ℤ)+1+(K-Z:ℕ)),c n.toNat *
        ∑ p ∈ P,b p*xaa (θ*p*n):=by
  rw [sum_comm]
  have he:Ioc (Z:ℤ) K=Ico ((Z:ℤ)+1) ((Z:ℤ)+1+(K-Z:ℕ)):=by
    ext n
    simp only [mem_Ioc,mem_Ico]
    omega
  rw [←he,←xmb]
  apply sum_congr rfl
  intro n hn
  simp only [Int.toNat_natCast,Int.cast_natCast,mul_sum]
  apply sum_congr rfl
  intro p hp
  ring
theorem xit (hPrim:OAI.JD.PI.xac) : ∃ C:ℝ,0 < C ∧
    ∀ (Q U q a Z K:ℕ) (P:Finset ℕ) (b c:ℕ → ℂ),
    2≤ Q → 0 < q → a.Coprime q → Z≤ K → K-Z≤ U →
    (∀ p ∈ P,p.Prime ∧ p≤ Q) →
    (∀ p ∈ P,‖b p‖ ≤ Real.log Q) → (∀ n,‖c n‖ ≤ 1) →
    ‖∑ p ∈ P,∑ n ∈ Ioc Z K,b p*c n*xaa ((a:ℝ)/q*p*n)‖^2 ≤
      C*((Q:ℝ)*Real.log Q*(U:ℝ)^2 +
        Q*(U:ℝ)^2*Q*(1+Real.log q)/q+Q*U*Q+Q*U*q*(1+Real.log Q)):=by
  obtain ⟨C,hC,hbound⟩:=(xjx hPrim)
  refine ⟨C,hC,?_⟩
  intro Q U q a Z K P b c hQ hq ha hZ hU hP hb hc
  rw [xjy P b c ((a:ℝ)/q) Z K hZ]
  have h:=hbound Q Q (K-Z) q a P b (fun n => c n.toNat) ((Z:ℤ)+1)
    hQ (by omega) hq ha hP
    (fun p hp r hr => (Nat.sub_le r p).trans (hP r hr).2) hb (fun n _ => hc n.toNat)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hlogQ:0≤ Real.log Q:=Real.log_nonneg (by exact_mod_cast (show 1≤ Q by omega))
  have hlogq:0≤ Real.log q:=Real.log_nonneg (by exact_mod_cast hq)
  have hUR:((K-Z:ℕ):ℝ)≤ U:=by exact_mod_cast hU
  have hsq:(((K-Z:ℕ):ℝ))^2≤(U:ℝ)^2:=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hUR 2
  gcongr
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xjA (P:Finset ℕ) (Q:ℕ)
    (hP : ∀ p ∈ P,p.Prime ∧ p≤ Q) :
    (∑ p ∈ P,Real.log p)≤ Real.log 4*Q:=by
  calc
    _ ≤ ∑ p ∈ Nat.primesLE Q,Real.log p:=by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact Nat.mem_primesLE.mpr ⟨(hP p hp).2,(hP p hp).1⟩
      · intro p hp hnot
        exact Real.log_natCast_nonneg p
    _=Chebyshev.theta Q:=(Chebyshev.theta_eq_sum_primesLE_log _).symm
    _ ≤ _:=Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg Q)
lemma xkH (P:Finset ℕ) (M:ℕ → ℕ)
    (c:ℕ → ℕ → ℂ) (Z D H Q:ℕ) (T:ℝ)
    (hD:0 < D) (hZ : ∀ p ∈ P,Z≤ M p)
    (hH : ∀ p ∈ P,M p/D < H)
    (hP : ∀ p ∈ P,p.Prime ∧ p≤ Q)
    (hc : ∀ p ∈ P,∀ m ∈ Ioc Z (M p),‖c p m‖ ≤ Real.log p)
    (hrect : ∀ k ∈ range H,
      ‖∑ p ∈ P.filter (fun p => M p/D=k),
        ∑ m ∈ Ioc Z (max Z (D*k)),c p m‖ ≤ T) :
    ‖∑ p ∈ P,∑ m ∈ Ioc Z (M p),c p m‖ ≤
      (D:ℝ)*Real.log 4*Q+H*T:=by
  let S:=∑ p ∈ P,∑ m ∈ Ioc Z (M p),c p m
  let A:=∑ p ∈ P,∑ m ∈ Ioc Z (max Z (D*(M p/D))),c p m
  have herr : ‖S-A‖ ≤ (D:ℝ)*Real.log 4*Q:=by
    apply (xkG P M c Z D hD hZ hc).trans
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (xjA P Q hP) (Nat.cast_nonneg D)
  have hA : ‖A‖ ≤ (H:ℝ)*T:=by
    dsimp [A]
    rw [xkI P M c Z D H hH]
    apply (norm_sum_le _ _).trans
    simpa using sum_le_sum hrect
  calc
    _ = ‖(S-A)+A‖:=by congr 1; dsimp [S]; abel
    _ ≤ ‖S-A‖+‖A‖:=norm_add_le _ _
    _ ≤ _:=add_le_add herr hA
theorem xjo (hPrim:OAI.JD.PI.xac) : ∃ C:ℝ,0 < C ∧
    ∀ (P:Finset ℕ) (M:ℕ → ℕ) (b c:ℕ → ℂ) (Z U H Q q a:ℕ),
    0 < H → 2≤ Q → 0 < q → a.Coprime q →
    (∀ p ∈ P,p.Prime ∧ p≤ Q) → (∀ p ∈ P,Z≤ M p ∧ M p≤ U) →
    (∀ p ∈ P,‖b p‖ ≤ Real.log p) → (∀ m,‖c m‖ ≤ 1) →
    ‖∑ p ∈ P,∑ m ∈ Ioc Z (M p),b p*c m*xaa ((a:ℝ)/q*p*m)‖ ≤
      ((U/H+1:ℕ):ℝ)*Real.log 4*Q+(H:ℝ)*Real.sqrt
        (C*((Q:ℝ)*Real.log Q*(U:ℝ)^2+Q*(U:ℝ)^2*Q*(1+Real.log q)/q +
          Q*U*Q+Q*U*q*(1+Real.log Q))):=by
  classical
  obtain ⟨C,hC,hrectangle⟩:=(xit hPrim)
  refine ⟨C,hC,?_⟩
  intro P M b c Z U H Q q a hH hQ hq ha hP hM hb hc
  let D:=U/H+1
  have hD:0 < D:=Nat.succ_pos _
  have hcell (p:ℕ) (hp:p ∈ P):M p/D < H:=
    (Nat.div_le_div_right (hM p hp).2).trans_lt (xjF U H hH)
  have hcoeff (p:ℕ) (hp:p ∈ P) (m:ℕ) (_hm:m ∈ Ioc Z (M p)) :
      ‖b p*c m*xaa ((a:ℝ)/q*p*m)‖ ≤ Real.log p:=by
    rw [norm_mul,norm_mul,show ‖xaa ((a:ℝ)/q*p*m)‖=1 from
      Complex.norm_exp_ofReal_mul_I _,mul_one]
    exact (mul_le_mul_of_nonneg_left (hc m) (norm_nonneg _)).trans
      (by simpa using hb p hp)
  apply xkH P M
    (fun p m => b p*c m*xaa ((a:ℝ)/q*p*m)) Z D H Q _ hD
    (fun p hp => (hM p hp).1) hcell hP hcoeff
  intro k hk
  let R:=P.filter (fun p => M p/D=k)
  by_cases hempty:R=∅
  · simp only [show P.filter (fun p => M p/D=k)=∅ from hempty,sum_empty,norm_zero]
    exact Real.sqrt_nonneg _
  obtain ⟨p,hp⟩:=nonempty_iff_ne_empty.mpr hempty
  have hpP:=(mem_filter.mp hp).1
  have hpk:=(mem_filter.mp hp).2
  have hround:D*(M p/D)≤ M p:=by
    simpa [mul_comm] using Nat.div_mul_le_self (M p) D
  have hKU:max Z (D*k)≤ U:=max_le ((hM p hpP).1.trans (hM p hpP).2)
    (by rw [←hpk]; exact hround.trans (hM p hpP).2)
  apply Real.le_sqrt_of_sq_le
  apply hrectangle Q U q a Z (max Z (D*k)) R b c hQ hq ha (le_max_left _ _)
    ((Nat.sub_le _ _).trans hKU)
    (fun p hp => hP p (mem_filter.mp hp).1)
  · intro p hp
    have hpP:=(mem_filter.mp hp).1
    exact (hb p hpP).trans (Real.log_le_log (by exact_mod_cast (hP p hpP).1.pos)
      (by exact_mod_cast (hP p hpP).2))
  · exact hc
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xmh {R:Type*} [AddCommMonoid R]
    (P:Finset ℕ) (F:ℕ → R) (L:ℕ → ℕ) (hL:Monotone L) (J:ℕ) :
    (∑ j ∈ range J,∑ p ∈ P.filter (fun p => L j < p ∧ p≤ L (j+1)),F p) =
      ∑ p ∈ P.filter (fun p => L 0 < p ∧ p≤ L J),F p:=by
  induction J with
  | zero =>
    simp only [range_zero,sum_empty,sum_filter]
    symm
    apply sum_eq_zero
    intro p hp
    split_ifs with h
    · omega
    · rfl
  | succ J ih =>
    rw [sum_range_succ,ih]
    simp only [sum_filter]
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have h0J:=hL (Nat.zero_le J)
    have hJS:=hL (Nat.le_succ J)
    by_cases h0:L 0 < p
    · by_cases hJ:p≤ L J
      · have hS:p≤ L (J+1):=hJ.trans hJS
        have hn : ¬ L J < p:=by omega
        simp [h0,hJ,hS,hn]
      · have hJ' : L J < p:=by omega
        by_cases hS:p≤ L (J+1) <;> simp [h0,hJ,hJ',hS]
    · have hJ : ¬ L J < p:=by omega
      simp [h0,hJ]
lemma xmc {R:Type*} [AddCommMonoid R]
    (P:Finset ℕ) (F:ℕ → R) (Z J:ℕ)
    (hP : ∀ p ∈ P,Z < p ∧ p≤2^J*Z) :
    (∑ p ∈ P,F p) = ∑ j ∈ range J,
      ∑ p ∈ P.filter (fun p => 2^j*Z < p ∧ p≤2^(j+1)*Z),F p:=by
  rw [xmh P F (fun j => 2^j*Z)
    (fun i j hij => Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by norm_num) hij))]
  simp only [pow_zero,one_mul]
  symm
  apply sum_filter_of_ne
  intro p hp hn
  exact hP p hp
lemma xgZ (N Z:ℕ) (hZ:0 < Z) :
    N≤2^(Nat.log 2 N+1)*Z:=by
  apply (Nat.lt_pow_succ_log_self (by norm_num:1 < 2) N).le.trans
  exact Nat.le_mul_of_pos_right _ hZ
lemma xgY (N:ℕ) :
    ((Nat.log 2 N+1:ℕ):ℝ)≤1+Real.log N/Real.log 2:=by
  have h:=Real.natLog_le_logb N 2
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Real.logb,add_comm] using
    add_le_add h (le_refl (1:ℝ))
end JD
end OAI

namespace OAI
namespace JD
lemma xjU (Q U q:ℕ) (N Z L:ℝ)
    (hN:0 < N) (hZ:0 < Z) (hq:0 < q) (_hL:0≤ L)
    (hlog:Real.log Q≤ L) (hQU:(Q:ℝ)*U≤2*N)
    (hU:(U:ℝ)≤ N/Z) (hQ:(Q:ℝ)≤2*N/Z) :
    (Q:ℝ)*Real.log Q*(U:ℝ)^2+Q*(U:ℝ)^2*Q*(1+Real.log q)/q +
      Q*U*Q+Q*U*q*(1+Real.log Q) ≤
    N^2*(2*L/Z+4*(1+Real.log q)/q+4/Z+2*q*(1+L)/N):=by
  have hlogq:0≤ Real.log q:=Real.log_nonneg (by exact_mod_cast hq)
  have hlogQ:0≤ Real.log Q:=Real.log_natCast_nonneg Q
  have hN0:=hN.le
  have hZ0:=hZ.le
  have hquad:((Q:ℝ)*U)^2≤(2*N)^2:=
    pow_le_pow_left₀ (by positivity) hQU 2
  calc
    _=((Q:ℝ)*U)*U*Real.log Q+((Q:ℝ)*U)^2*(1+Real.log q)/q +
        ((Q:ℝ)*U)*Q+((Q:ℝ)*U)*q*(1+Real.log Q):=by ring
    _≤(2*N)*(N/Z)*L+(2*N)^2*(1+Real.log q)/q+
        (2*N)*(2*N/Z)+(2*N)*q*(1+L):=by
      gcongr
    _ = _:=by field_simp; ring
lemma xkJ (U H Q:ℕ) (N Z:ℝ)
    (hH:0 < H) (_hN:0≤ N) (_hZ:0 < Z)
    (hQU:(Q:ℝ)*U≤2*N) (hQ:(Q:ℝ)≤2*N/Z) :
    ((U/H+1:ℕ):ℝ)*Real.log 4*Q ≤
      N*Real.log 4*(2/(H:ℝ)+2/Z):=by
  have hHR:(0:ℝ) < H:=by exact_mod_cast hH
  have hlog:0≤ Real.log 4:=Real.log_nonneg (by norm_num)
  have hwidth:=xjG U H hH
  calc
    _≤((U:ℝ)/H+1)*Real.log 4*Q:=by gcongr
    _=Real.log 4*(((Q:ℝ)*U)/H+Q):=by ring
    _≤ Real.log 4*((2*N)/(H:ℝ)+2*N/Z):=by gcongr
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xaY (N Z L:ℝ) (q:ℕ):ℝ:=
  2*L/Z+4*(1+Real.log q)/q+4/Z+2*q*(1+L)/N
theorem xmE (hPrim:OAI.JD.PI.xac) : ∃ C:ℝ,0 < C ∧
    ∀ (P:Finset ℕ) (M:ℕ → ℕ) (b c:ℕ → ℂ) (z U H Q q a:ℕ)
      (N Z L:ℝ),
    0 < H → 2≤ Q → 0 < q → a.Coprime q → 0 < N → 0 < Z → 0≤ L →
    Real.log Q≤ L → (Q:ℝ)*U≤2*N → (U:ℝ)≤ N/Z → (Q:ℝ)≤2*N/Z →
    (∀ p ∈ P,p.Prime ∧ p≤ Q) → (∀ p ∈ P,z≤ M p ∧ M p≤ U) →
    (∀ p ∈ P,‖b p‖ ≤ Real.log p) → (∀ m,‖c m‖ ≤ 1) →
    ‖∑ p ∈ P,∑ m ∈ Ioc z (M p),b p*c m*xaa ((a:ℝ)/q*p*m)‖ ≤
      N*(Real.log 4*(2/(H:ℝ)+2/Z)+H*Real.sqrt (C*xaY N Z L q)):=by
  obtain ⟨C,hC,hblock⟩:=(xjo hPrim)
  refine ⟨C,hC,?_⟩
  intro P M b c z U H Q q a N Z L hH hQ hq ha hN hZ hL hlog hQU hU hQZ hP hM hb hc
  have h:=hblock P M b c z U H Q q a hH hQ hq ha hP hM hb hc
  have hbudget:=xjU Q U q N Z L hN hZ hq hL hlog hQU hU hQZ
  have hsqrt:Real.sqrt (C*((Q:ℝ)*Real.log Q*(U:ℝ)^2 +
      Q*(U:ℝ)^2*Q*(1+Real.log q)/q+Q*U*Q+Q*U*q*(1+Real.log Q))) ≤
      N*Real.sqrt (C*xaY N Z L q):=by
    have hmul:=mul_le_mul_of_nonneg_left hbudget hC.le
    have he:C*(N^2*(2*L/Z+4*(1+Real.log q)/q+4/Z+2*q*(1+L)/N)) =
        N^2*(C*xaY N Z L q):=by
      unfold xaY
      ring
    rw [he] at hmul
    apply (Real.sqrt_le_sqrt hmul).trans_eq
    rw [Real.sqrt_mul (sq_nonneg N),Real.sqrt_sq hN.le]
  apply h.trans
  have hround:=xkJ U H Q N Z hH hN.le hZ hQU hQZ
  have htotal:=add_le_add hround (mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg H))
  convert! htotal using 1
  ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
noncomputable def xeS (b c:ℕ → ℂ) (N Z:ℕ) (θ:ℝ):ℂ:=
  ∑ p ∈ (Nat.primesLE (N/Z)).filter (fun p => Z < p),
    ∑ m ∈ Ioc Z (N/p),b p*c m*xaa (θ*p*m)
theorem xmy (hPrim:OAI.JD.PI.xac) : ∃ C:ℝ,0 < C ∧
    ∀ (b c:ℕ → ℂ) (N Z H q a:ℕ),
    0 < N → 0 < Z → 0 < H → 0 < q → a.Coprime q →
    (∀ p,p.Prime → ‖b p‖ ≤ Real.log p) → (∀ m,‖c m‖ ≤ 1) →
    ‖xeS b c N Z ((a:ℝ)/q)‖ ≤
      (1+Real.log N/Real.log 2)*(N:ℝ)*
        (Real.log 4*(2/(H:ℝ)+2/(Z:ℝ))+H*Real.sqrt
          (C*xaY N Z (Real.log (2*(N:ℝ))) q)):=by
  classical
  obtain ⟨C,hC,hblock⟩:=(xmE hPrim)
  refine ⟨C,hC,?_⟩
  intro b c N Z H q a hN hZ hH hq ha hb hc
  let P:=(Nat.primesLE (N/Z)).filter (fun p => Z < p)
  let J:=Nat.log 2 N+1
  let T:=(N:ℝ)*(Real.log 4*(2/(H:ℝ)+2/(Z:ℝ))+H*Real.sqrt
    (C*xaY N Z (Real.log (2*(N:ℝ))) q))
  have hNR:(0:ℝ) < N:=by exact_mod_cast hN
  have hZR:(0:ℝ) < Z:=by exact_mod_cast hZ
  have hL:0≤ Real.log (2*(N:ℝ)):=Real.log_nonneg (by
    have hN1:(1:ℝ)≤ N:=by exact_mod_cast hN
    linarith)
  have hT:0≤ T:=by dsimp [T]; positivity
  have hcover (p:ℕ) (hp:p ∈ P):Z < p ∧ p≤2^J*Z:=by
    obtain ⟨hp0,hpZ⟩:=mem_filter.mp hp
    refine ⟨hpZ,?_⟩
    exact (Nat.mem_primesLE.mp hp0).1.trans
      ((Nat.div_le_self N Z).trans (xgZ N Z hZ))
  have he:=xmc P
    (fun p => ∑ m ∈ Ioc Z (N/p),b p*c m*xaa ((a:ℝ)/q*p*m)) Z J hcover
  unfold xeS
  change ‖∑ p ∈ P,_‖ ≤ _
  rw [he]
  have hsum : ‖∑ j ∈ range J,∑ p ∈ P.filter
      (fun p => 2^j*Z < p ∧ p≤2^(j+1)*Z),
      ∑ m ∈ Ioc Z (N/p),b p*c m*xaa ((a:ℝ)/q*p*m)‖ ≤ (J:ℝ)*T:=by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ range J,T:=by
        apply sum_le_sum
        intro j hj
        let W:=2^j*Z
        let S:=P.filter (fun p => W < p ∧ p≤2*W)
        have heS:P.filter (fun p => 2^j*Z < p ∧ p≤2^(j+1)*Z)=S:=by
          dsimp [S,W]
          congr 2
          funext p
          rw [pow_succ]
          ring_nf
        rw [heS]
        by_cases hS:S=∅
        · simpa [hS] using hT
        obtain ⟨p,hp⟩:=nonempty_iff_ne_empty.mpr hS
        obtain ⟨hpP,hpW,hpQ⟩:=mem_filter.mp hp
        obtain ⟨hpPrime,hpZ⟩:=mem_filter.mp hpP
        have hpNZ:=(Nat.mem_primesLE.mp hpPrime).1
        have hW0:0 < W:=Nat.mul_pos (pow_pos (by norm_num) j) hZ
        have hZW:Z≤ W:=by
          dsimp [W]
          exact Nat.le_mul_of_pos_left Z (pow_pos (by norm_num) j)
        have hWN:W≤ N:=hpW.le.trans (hpNZ.trans (Nat.div_le_self N Z))
        have hQU:((2*W:ℕ):ℝ)*((N/W:ℕ):ℝ)≤2*(N:ℝ):=by
          have hh:(2*W)*(N/W)≤2*N:=by
            simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 (Nat.mul_div_le N W)
          exact_mod_cast hh
        have hU:((N/W:ℕ):ℝ)≤(N:ℝ)/Z:=by
          exact (xcd N W hW0).trans
            (div_le_div_of_nonneg_left hNR.le hZR (by exact_mod_cast hZW))
        have hQZ:((2*W:ℕ):ℝ)≤2*(N:ℝ)/Z:=by
          have hwN:(W:ℝ)≤((N/Z:ℕ):ℝ):=by exact_mod_cast hpW.le.trans hpNZ
          have hw:=hwN.trans (xcd N Z hZ)
          push_cast
          calc
            2*(W:ℝ)≤2*((N:ℝ)/Z):=mul_le_mul_of_nonneg_left hw (by norm_num)
            _ = _:=by ring
        have hlog:Real.log ((2*W:ℕ):ℝ)≤ Real.log (2*(N:ℝ)):=by
          apply Real.log_le_log (by positivity)
          exact_mod_cast Nat.mul_le_mul_left 2 hWN
        have hPS (r:ℕ) (hr:r ∈ S):r.Prime ∧ r≤2*W:=by
          obtain ⟨hrP,hrW,hrQ⟩:=mem_filter.mp hr
          exact ⟨(Nat.mem_primesLE.mp (mem_filter.mp hrP).1).2,hrQ⟩
        have hM (r:ℕ) (hr:r ∈ S):Z≤ N/r ∧ N/r≤ N/W:=by
          obtain ⟨hrP,hrW,hrQ⟩:=mem_filter.mp hr
          have hrPrime:=(Nat.mem_primesLE.mp (mem_filter.mp hrP).1).2
          have hrNZ:=(Nat.mem_primesLE.mp (mem_filter.mp hrP).1).1
          constructor
          · apply (Nat.le_div_iff_mul_le hrPrime.pos).mpr
            have hh:=(Nat.le_div_iff_mul_le hZ).mp hrNZ
            simpa [mul_comm] using hh
          · apply (Nat.le_div_iff_mul_le hW0).mpr
            exact (Nat.mul_le_mul_left (N/r) hrW.le).trans (Nat.div_mul_le_self N r)
        exact hblock S (fun p => N/p) b c Z (N/W) H (2*W) q a
          N Z (Real.log (2*(N:ℝ))) hH (by omega) hq ha hNR hZR hL hlog hQU hU hQZ
          hPS hM (fun p hp => hb p (hPS p hp).1) hc
      _ = _:=by simp
  apply hsum.trans
  have hj:=mul_le_mul_of_nonneg_right (xgY N) hT
  convert! hj using 1
  dsimp [J,T]
  ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xjp {R:Type*} [AddCommMonoid R]
    (G:ℕ → ℕ → R) (N Z:ℕ) :
    (∑ p ∈ Nat.primesLE N,∑ m ∈ Ioc 0 (min Z (N/p)),G p m) =
      ∑ m ∈ Ioc 0 Z,∑ p ∈ Nat.primesLE (N/m),G p m:=by
  have he (p:ℕ) (hp:p ∈ Nat.primesLE N) :
      (Ioc 0 (min Z (N/p)))=(Ioc 0 Z).filter (fun m => p*m≤ N):=by
    ext m
    simp only [mem_Ioc,mem_filter,le_min_iff]
    have hp0:=(Nat.mem_primesLE.mp hp).2.pos
    constructor
    · rintro ⟨hm0,hmZ,hmN⟩
      exact ⟨⟨hm0,hmZ⟩,by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp0).mp hmN⟩
    · rintro ⟨⟨hm0,hmZ⟩,hmN⟩
      exact ⟨hm0,hmZ,(Nat.le_div_iff_mul_le hp0).mpr (by simpa [mul_comm] using hmN)⟩
  calc
    _ = ∑ p ∈ Nat.primesLE N,∑ m ∈ (Ioc 0 Z).filter (fun m => p*m≤ N),G p m:=by
      apply sum_congr rfl
      intro p hp
      rw [he p hp]
    _ = ∑ m ∈ Ioc 0 Z,∑ p ∈ (Nat.primesLE N).filter (fun p => p*m≤ N),G p m:=by
      simp_rw [sum_filter]
      rw [sum_comm]
    _ = _:=by
      apply sum_congr rfl
      intro m hm
      congr 1
      ext p
      simp only [mem_filter,Nat.mem_primesLE]
      have hm0:=(mem_Ioc.mp hm).1
      constructor
      · rintro ⟨⟨hpN,hp⟩,hprod⟩
        exact ⟨(Nat.le_div_iff_mul_le hm0).mpr hprod,hp⟩
      · rintro ⟨hpM,hp⟩
        exact ⟨⟨hpM.trans (Nat.div_le_self N m),hp⟩,(Nat.le_div_iff_mul_le hm0).mp hpM⟩
lemma xhO {R:Type*} [AddCommMonoid R]
    (G:ℕ → R) (M Z:ℕ) :
    (∑ m ∈ Ioc 0 M,G m) =
      (∑ m ∈ Ioc 0 (min Z M),G m) + ∑ m ∈ Ioc Z M,G m:=by
  have he:Ioc (min Z M) M=Ioc Z M:=by
    ext m
    simp only [mem_Ioc]
    omega
  rw [←he]
  exact (sum_Ioc_consecutive G (Nat.zero_le _) (min_le_right Z M)).symm
lemma xjq {R:Type*} [AddCommMonoid R]
    (G:ℕ → ℕ → R) (N Z:ℕ) (hZN:Z≤ N) (hZ:0 < Z) :
    (∑ p ∈ Nat.primesLE N,∑ m ∈ Ioc 0 (N/p),G p m) =
      (∑ p ∈ Nat.primesLE Z,∑ m ∈ Ioc 0 (N/p),G p m) +
      (∑ m ∈ Ioc 0 Z,∑ p ∈ Nat.primesLE (N/m),if Z < p then G p m else 0) +
      ∑ p ∈ (Nat.primesLE (N/Z)).filter (fun p => Z < p),
        ∑ m ∈ Ioc Z (N/p),G p m:=by
  classical
  let P:=(Nat.primesLE N).filter (fun p => Z < p)
  have hsmall:(Nat.primesLE N).filter (fun p => ¬ Z < p)=Nat.primesLE Z:=by
    ext p
    simp only [mem_filter,Nat.mem_primesLE,not_lt]
    constructor
    · rintro ⟨⟨hpN,hp⟩,hpZ⟩
      exact ⟨hpZ,hp⟩
    · rintro ⟨hpZ,hp⟩
      exact ⟨⟨hpZ.trans hZN,hp⟩,hpZ⟩
  have hs:=sum_filter_add_sum_filter_not (Nat.primesLE N) (fun p => Z < p)
    (fun p => ∑ m ∈ Ioc 0 (N/p),G p m)
  rw [hsmall] at hs
  have hsplit:(∑ p ∈ P,∑ m ∈ Ioc 0 (N/p),G p m) =
      (∑ p ∈ P,∑ m ∈ Ioc 0 (min Z (N/p)),G p m) +
      ∑ p ∈ P,∑ m ∈ Ioc Z (N/p),G p m:=by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    exact xhO (G p) (N/p) Z
  have hfirst:(∑ p ∈ P,∑ m ∈ Ioc 0 (min Z (N/p)),G p m) =
      ∑ m ∈ Ioc 0 Z,∑ p ∈ Nat.primesLE (N/m),if Z < p then G p m else 0:=by
    rw [←xjp]
    dsimp [P]
    rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    split_ifs <;> simp
  have htail:(∑ p ∈ P,∑ m ∈ Ioc Z (N/p),G p m) =
      ∑ p ∈ (Nat.primesLE (N/Z)).filter (fun p => Z < p),∑ m ∈ Ioc Z (N/p),G p m:=by
    symm
    apply sum_subset
    · intro p hp
      obtain ⟨hpNZ,hpZ⟩:=mem_filter.mp hp
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨(Nat.mem_primesLE.mp hpNZ).1.trans (Nat.div_le_self N Z),(Nat.mem_primesLE.mp hpNZ).2⟩,hpZ⟩
    · intro p hp hn
      have hprime:=(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
      have hlarge:N/Z < p:=by
        by_contra h
        apply hn
        exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hprime⟩,(mem_filter.mp hp).2⟩
      have hNp:N/p≤ Z:=by
        by_contra hnZ
        have hh:=(Nat.le_div_iff_mul_le hprime.pos).mp (show Z+1≤ N/p by omega)
        have hpZ:N < p*Z:=(Nat.div_lt_iff_lt_mul hZ).mp hlarge
        nlinarith
      have hempty:Ioc Z (N/p) = ∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        intro m hm
        have hh:=mem_Ioc.mp hm
        omega
      rw [hempty,sum_empty]
  rw [←hs]
  change _ = _
  rw [show (∑ p ∈ (Nat.primesLE N).filter (fun p => Z < p),∑ m ∈ Ioc 0 (N/p),G p m) =
    (∑ p ∈ P,∑ m ∈ Ioc 0 (N/p),G p m) from rfl,hsplit,hfirst,htail]
  ac_rfl
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xeg (b c:ℕ → ℂ) (θ:ℝ)
    (hb : ∀ p,p.Prime → ‖b p‖ ≤ Real.log p) (hc : ∀ m,‖c m‖ ≤ 1)
    (p m:ℕ) (hp:p.Prime) :
    ‖b p*c m*xaa (θ*p*m)‖ ≤ Real.log p:=by
  rw [norm_mul,norm_mul,xbo,mul_one]
  exact (mul_le_mul_of_nonneg_left (hc m) (norm_nonneg _)).trans (by simpa using hb p hp)
theorem xhy (hPrim:OAI.JD.PI.xac) : ∃ C:ℝ,0 < C ∧
    ∀ (b c:ℕ → ℂ) (N Z H q a:ℕ),
    0 < N → 0 < Z → Z≤ N → 0 < H → 0 < q → a.Coprime q →
    (∀ p,p.Prime → ‖b p‖ ≤ Real.log p) → (∀ m,‖c m‖ ≤ 1) →
    ‖∑ p ∈ Nat.primesLE N,∑ m ∈ Ioc 0 (N/p),
      b p*c m*xaa ((a:ℝ)/q*p*m)‖ ≤
      2*N*Real.log 4*(1+Real.log Z) +
      (1+Real.log N/Real.log 2)*(N:ℝ)*
        (Real.log 4*(2/(H:ℝ)+2/(Z:ℝ))+H*Real.sqrt
          (C*xaY N Z (Real.log (2*(N:ℝ))) q)):=by
  obtain ⟨C,hC,htail⟩:=(xmy hPrim)
  refine ⟨C,hC,?_⟩
  intro b c N Z H q a hN hZ hZN hH hq ha hb hc
  let G:=fun p m:ℕ => b p*c m*xaa ((a:ℝ)/q*p*m)
  have hp : ‖∑ p ∈ Nat.primesLE Z,∑ m ∈ Ioc 0 (N/p),G p m‖ ≤
      N*Real.log 4*(1+Real.log Z):=by
    apply xlu
    intro p hp m hm
    exact xeg b c _ hb hc p m (Nat.mem_primesLE.mp hp).2
  have hm : ‖∑ m ∈ Ioc 0 Z,∑ p ∈ Nat.primesLE (N/m),if Z< p then G p m else 0‖ ≤
      N*Real.log 4*(1+Real.log Z):=by
    apply xls (fun p m => if Z< p then G p m else 0)
    intro m hm p hp
    split_ifs
    · exact xeg b c _ hb hc p m (Nat.mem_primesLE.mp hp).2
    · simpa only [norm_zero] using Real.log_natCast_nonneg p
  have he:=xjq G N Z hZN hZ
  change ‖∑ p ∈ Nat.primesLE N,∑ m ∈ Ioc 0 (N/p),G p m‖ ≤ _
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  have ht:=htail b c N Z H q a hN hZ hH hq ha hb hc
  change ‖∑ p ∈ (Nat.primesLE (N/Z)).filter (fun p => Z< p),∑ m ∈ Ioc Z (N/p),G p m‖ ≤ _ at ht
  have hsum:=add_le_add (add_le_add hp hm) ht
  convert! hsum using 1
  ring
end JD
end OAI

namespace OAI
namespace JD
lemma xjP (N B:ℝ) (q:ℕ)
    (hN:0 < N) (hB:2≤ B) (hq:0 < q)
    (hlog:Real.log N≤3*B) (hqlo:B^12≤ q) (hqhi:(q:ℝ)≤ N/B^8) :
    xaY N (B^20) (Real.log (2*N)) q≤64/B^6:=by
  have hB0:0 < B:=by linarith
  have hB1:1≤ B:=by linarith
  have hq0:(0:ℝ) < q:=by exact_mod_cast hq
  have hpow8:1≤ B^8:=one_le_pow₀ hB1
  have hqN:(q:ℝ)≤ N:=hqhi.trans (div_le_self hN.le hpow8)
  have hlq:Real.log q≤3*B:=(Real.log_le_log hq0 hqN).trans hlog
  have hl2:Real.log 2≤1:=by
    have h:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 2)
    linarith
  have hL:Real.log (2*N)≤4*B:=by
    rw [Real.log_mul (by norm_num) hN.ne']
    linarith
  have hL0:0≤ Real.log (2*N):=by
    have hN1:1≤ N:=by
      have hq1:(1:ℝ)≤ q:=by exact_mod_cast hq
      exact hq1.trans hqN
    apply Real.log_nonneg
    linarith
  have hlogq0:0≤ Real.log q:=Real.log_nonneg (by exact_mod_cast hq)
  have hpower (k:ℕ) (hk:6≤ k) (c:ℝ) (hc:0≤ c):c/B^k≤ c/B^6:=by
    apply div_le_div_of_nonneg_left hc (pow_pos hB0 6)
    exact pow_le_pow_right₀ hB1 hk
  have h1:2*Real.log (2*N)/B^20≤8/B^6:=by
    calc
      _≤2*(4*B)/B^20:=by gcongr
      _=8/B^19:=by field_simp; ring
      _ ≤ _:=hpower 19 (by norm_num) 8 (by norm_num)
  have h2:4*(1+Real.log q)/(q:ℝ)≤16/B^6:=by
    calc
      _≤4*(1+3*B)/B^12:=by gcongr
      _≤16*B/B^12:=by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hB0.le 12)
        linarith
      _=16/B^11:=by field_simp
      _ ≤ _:=hpower 11 (by norm_num) 16 (by norm_num)
  have h3:4/B^20≤4/B^6:=hpower 20 (by norm_num) 4 (by norm_num)
  have h4:2*(q:ℝ)*(1+Real.log (2*N))/N≤10/B^6:=by
    calc
      _≤2*(N/B^8)*(5*B)/N:=by gcongr; linarith
      _=10/B^7:=by field_simp; ring
      _ ≤ _:=hpower 7 (by norm_num) 10 (by norm_num)
  unfold xaY
  calc
    _≤8/B^6+16/B^6+4/B^6+10/B^6:=add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _=38/B^6:=by ring
    _ ≤ _:=div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hB0.le 6)
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xlG (C N B:ℝ) (q:ℕ)
    (hC:0≤ C) (hN:0 < N) (hB:2≤ B) (hq:0 < q)
    (hlog:Real.log N≤3*B) (hqlo:B^12≤ q) (hqhi:(q:ℝ)≤ N/B^8) :
    Real.sqrt (C*xaY N (B^20) (Real.log (2*N)) q) ≤
      8*Real.sqrt C/B^3:=by
  have hB0:0 < B:=by linarith
  have h:=mul_le_mul_of_nonneg_left
    (xjP N B q hN hB hq hlog hqlo hqhi) hC
  have he:(8*Real.sqrt C/B^3)^2=C*(64/B^6):=by
    have hs:=Real.sq_sqrt hC
    field_simp
    nlinarith
  calc
    _≤ Real.sqrt ((8*Real.sqrt C/B^3)^2):=Real.sqrt_le_sqrt (by simpa [he] using h)
    _ = _:=Real.sqrt_sq (by positivity)
lemma xiG (C N B:ℝ) (q:ℕ)
    (hC:0≤ C) (hN:0 < N) (hB:2≤ B) (hq:0 < q)
    (hlog:Real.log N≤3*B) (hqlo:B^12≤ q) (hqhi:(q:ℝ)≤ N/B^8) :
    (1+Real.log N/Real.log 2)*
      (Real.log 4*(2/B^2+2/B^20)+B^2*Real.sqrt
        (C*xaY N (B^20) (Real.log (2*N)) q)) ≤
      (1+3/Real.log 2)*(4*Real.log 4+8*Real.sqrt C):=by
  have hB0:0 < B:=by linarith
  have hB1:1≤ B:=by linarith
  have hlog2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hlog4:0≤ Real.log 4:=Real.log_nonneg (by norm_num)
  have hBsquare:B≤ B^2:=le_self_pow₀ hB1 (by norm_num:2 ≠ 0)
  have hBtwenty:B≤ B^20:=le_self_pow₀ hB1 (by norm_num:20 ≠ 0)
  have hround:Real.log 4*(2/B^2+2/B^20)≤4*Real.log 4/B:=by
    calc
      _≤ Real.log 4*(2/B+2/B):=by gcongr
      _ = _:=by ring
  have hsqrt:=xlG C N B q hC hN hB hq hlog hqlo hqhi
  have hcore:Real.log 4*(2/B^2+2/B^20)+B^2*Real.sqrt
      (C*xaY N (B^20) (Real.log (2*N)) q) ≤
      (4*Real.log 4+8*Real.sqrt C)/B:=by
    calc
      _≤4*Real.log 4/B+B^2*(8*Real.sqrt C/B^3):=
        add_le_add hround (mul_le_mul_of_nonneg_left hsqrt (sq_nonneg B))
      _ = _:=by field_simp
  have hprefix:1+Real.log N/Real.log 2≤(1+3/Real.log 2)*B:=by
    have hh:=div_le_div_of_nonneg_right hlog hlog2.le
    calc
      _≤1+3*B/Real.log 2:=add_le_add le_rfl hh
      _≤ B+3*B/Real.log 2:=add_le_add hB1 le_rfl
      _ = _:=by ring
  calc
    _≤((1+3/Real.log 2)*B)*((4*Real.log 4+8*Real.sqrt C)/B):=by
      apply mul_le_mul hprefix hcore
      · positivity
      · positivity
    _ = _:=by field_simp
theorem xiH (hPrim:OAI.JD.PI.xac) : ∃ C:ℝ,0 < C ∧
    ∀ (b c:ℕ → ℂ) (N B q a:ℕ),2≤ B → B^20≤ N →
    0 < q → a.Coprime q → Real.log N≤3*(B:ℝ) →
    (B:ℝ)^12≤ q → (q:ℝ)≤ N/(B:ℝ)^8 →
    (∀ p,p.Prime → ‖b p‖ ≤ Real.log p) → (∀ m,‖c m‖ ≤ 1) →
    ‖∑ p ∈ Nat.primesLE N,∑ m ∈ Ioc 0 (N/p),
      b p*c m*xaa ((a:ℝ)/q*p*m)‖ ≤ C*N*(1+Real.log B):=by
  obtain ⟨C,hC,hbound⟩:=(xhy hPrim)
  let D:=(1+3/Real.log 2)*(4*Real.log 4+8*Real.sqrt C)
  have hD:0 < D:=by dsimp [D]; positivity
  refine ⟨40*Real.log 4+D,by positivity,?_⟩
  intro b c N B q a hB hBN hq ha hlog hqlo hqhi hb hc
  have hB0:0 < B:=by omega
  have hBR:(2:ℝ)≤ B:=by exact_mod_cast hB
  have hNR:(0:ℝ) < N:=by exact_mod_cast (lt_of_lt_of_le (pow_pos hB0 20) hBN)
  have hlogB:0≤ Real.log B:=Real.log_nonneg (by exact_mod_cast (show 1≤ B by omega))
  have h:=hbound b c N (B^20) (B^2) q a
    (by exact_mod_cast hNR) (pow_pos hB0 20) hBN (pow_pos hB0 2) hq ha hb hc
  have hf:=xiG C N B q hC.le hNR hBR hq hlog hqlo hqhi
  have hf' : (1+Real.log N/Real.log 2)*(N:ℝ)*
      (Real.log 4*(2/(B:ℝ)^2+2/(B:ℝ)^20)+(B:ℝ)^2*Real.sqrt
        (C*xaY N ((B:ℝ)^20) (Real.log (2*(N:ℝ))) q))≤ N*D:=by
    dsimp [D]
    convert! mul_le_mul_of_nonneg_left hf hNR.le using 1; ring
  have hsmall:2*(N:ℝ)*Real.log 4*(1+Real.log ((B:ℝ)^20)) ≤
      40*Real.log 4*N*(1+Real.log B):=by
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith [mul_nonneg hNR.le (Real.log_nonneg (by norm_num:(1:ℝ)≤4))]
  push_cast at h
  have hh:=h.trans (add_le_add hsmall hf')
  have hDlog:(N:ℝ)*D≤ D*N*(1+Real.log B):=by
    nlinarith [mul_nonneg (mul_nonneg hNR.le hD.le) hlogB]
  nlinarith
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xmp :
    Summable (fun n:ℕ => Real.log n/(n:ℝ)^2):=by
  have hs:Summable (fun n:ℕ => 2*(n:ℝ)^(-3/2:ℝ)):=
    (Real.summable_nat_rpow.mpr (by norm_num:(-3/2:ℝ) < -1)).mul_left 2
  apply hs.of_nonneg_of_le (fun n => div_nonneg (Real.log_natCast_nonneg n) (sq_nonneg _))
  intro n
  by_cases hn:n=0
  · simp [hn]
  have hnR:(0:ℝ) < n:=by exact_mod_cast Nat.pos_of_ne_zero hn
  have hl:=Real.log_natCast_le_rpow_div n (by norm_num:(0:ℝ) < 1/2)
  calc
    _≤((n:ℝ)^(1/2:ℝ)/(1/2:ℝ))/(n:ℝ)^2:=div_le_div_of_nonneg_right hl (sq_nonneg _)
    _ = _:=by
      have hp:(n:ℝ)^(-3/2:ℝ)=(n:ℝ)^(1/2:ℝ)/(n:ℝ)^2:=by
        rw [show (n:ℝ)^2=(n:ℝ)^(2:ℝ) by rw [Real.rpow_two],←Real.rpow_sub hnR]
        norm_num
      rw [hp]
      ring
lemma xji (N:ℕ) :
    xce N = ∑ p ∈ Nat.primesLE N,Real.log p*((N/p^2:ℕ):ℝ):=by
  classical
  have hi:Ioc 0 N=Icc 1 N:=by
    ext n
    simp only [mem_Ioc,mem_Icc]
    omega
  have he (n:ℕ) (hn:n ∈ Ioc 0 N) :
      (∑ p ∈ n.primeFactors,if p^2 ∣ n then Real.log p else 0) =
      ∑ p ∈ Nat.primesLE N,if p^2 ∣ n then Real.log p else 0:=by
    have hsub:n.primeFactors ⊆ Nat.primesLE N:=by
      intro p hp
      obtain ⟨hprime,hpn,hn0⟩:=Nat.mem_primeFactors.mp hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (mem_Ioc.mp hn).1 hpn).trans (mem_Ioc.mp hn).2,hprime⟩
    apply sum_subset hsub
    intro p hp hnot
    have hpd : ¬p^2 ∣ n:=by
      intro hpp
      apply hnot
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hp).2,
        (dvd_pow_self p (by norm_num:2 ≠ 0)).trans hpp,(mem_Ioc.mp hn).1.ne'⟩
    simp [hpd]
  unfold xce
  rw [sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro p hp
  calc
    _=Real.log p*(∑ n ∈ Icc 1 N,if p^2 ∣ n then (1:ℝ) else 0):=by
      rw [hi,mul_sum]
      apply sum_congr rfl
      intro n hn
      split_ifs <;> simp
    _ = _:=by rw [xeO]
theorem xjj : ∃ C:ℝ,0 < C ∧
    ∀ N:ℕ,xce N≤ C*N:=by
  let S:=∑' n:ℕ,Real.log n/(n:ℝ)^2
  have hS:0≤ S:=tsum_nonneg (fun n => div_nonneg (Real.log_natCast_nonneg n) (sq_nonneg _))
  refine ⟨1+S,by positivity,fun N => ?_⟩
  rw [xji]
  have hpoint (p:ℕ) (hp:p ∈ Nat.primesLE N) :
      Real.log p*((N/p^2:ℕ):ℝ)≤(N:ℝ)*(Real.log p/(p:ℝ)^2):=by
    have hp0:=(Nat.mem_primesLE.mp hp).2.pos
    have hpsq:(0:ℝ) < (p:ℝ)^2:=sq_pos_of_pos (by exact_mod_cast hp0)
    have hfloor:((N/p^2:ℕ):ℝ)≤(N:ℝ)/(p:ℝ)^2:=by
      apply (le_div_iff₀ hpsq).mpr
      exact_mod_cast Nat.div_mul_le_self N (p^2)
    convert! mul_le_mul_of_nonneg_left hfloor (Real.log_natCast_nonneg p) using 1
    ring
  calc
    _ ≤ ∑ p ∈ Nat.primesLE N,(N:ℝ)*(Real.log p/(p:ℝ)^2):=sum_le_sum hpoint
    _=(N:ℝ)*(∑ p ∈ Nat.primesLE N,Real.log p/(p:ℝ)^2):=(mul_sum _ _ _).symm
    _≤(N:ℝ)*S:=mul_le_mul_of_nonneg_left
      (xmp.sum_le_tsum _ (fun n _ => div_nonneg (Real.log_natCast_nonneg n) (sq_nonneg _)))
      (Nat.cast_nonneg N)
    _ ≤ _:=by nlinarith [(Nat.cast_nonneg N:(0:ℝ)≤ N)]
theorem xlW : ∃ C:ℝ,0 < C ∧
    ∀ (f:ArithmeticFunction ℝ),f.IsMultiplicative → (∀ n,|f n| ≤ 1) →
    (∀ n,¬Squarefree n → f n=0) → ∀ N:ℕ,0 < N → ∀ θ:ℝ,
    Real.log N * ‖∑ n ∈ Ioc 0 N,(f n:ℂ)*xaa ((n:ℝ)*θ)‖ ≤
      C*N + ‖xbt f N θ‖:=by
  obtain ⟨C,hC,hbound⟩:=xjj
  refine ⟨1+C,by positivity,?_⟩
  intro f hf hb hs N hN θ
  have h:=xlX f hf hb hs N hN θ
  have he:=hbound N
  linarith
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xjr (f:ArithmeticFunction ℝ) (N:ℕ) (θ:ℝ) :
    xbt f N θ =
      ∑ p ∈ Nat.primesLE N,∑ m ∈ Ioc 0 (N/p),
        (f p*Real.log p:ℂ)*(f m:ℂ)*xaa (θ*p*m):=by
  unfold xbt
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro m hm
  simp only [Complex.ofReal_mul,Nat.cast_mul]
  rw [show (p:ℝ)*m*θ=θ*p*m by ring]
  ring
lemma xju (f:ArithmeticFunction ℝ) (hb : ∀ n,|f n| ≤ 1)
    (p:ℕ) : ‖(f p*Real.log p:ℂ)‖ ≤ Real.log p:=by
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.log_natCast_nonneg p)]
  exact (mul_le_mul_of_nonneg_right (hb p) (Real.log_natCast_nonneg p)).trans_eq (one_mul _)
theorem xjt (hPrim:OAI.JD.PI.xac) : ∃ C:ℝ,0 < C ∧
    ∀ (f:ArithmeticFunction ℝ) (N B q a:ℕ),
    (∀ n,|f n| ≤ 1) → 2≤ B → B^20≤ N → 0 < q → a.Coprime q →
    Real.log N≤3*(B:ℝ) → (B:ℝ)^12≤ q → (q:ℝ)≤ N/(B:ℝ)^8 →
    ‖xbt f N ((a:ℝ)/q)‖ ≤ C*N*(1+Real.log B):=by
  obtain ⟨C,hC,hbound⟩:=(xiH hPrim)
  refine ⟨C,hC,?_⟩
  intro f N B q a hb hB hBN hq ha hlog hqlo hqhi
  rw [xjr]
  apply hbound (fun p => (f p*Real.log p:ℂ)) (fun m => (f m:ℂ))
    N B q a hB hBN hq ha hlog hqlo hqhi
  · exact fun p _ => xju f hb p
  · intro m
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hb m
theorem xlU (hPrim:OAI.JD.PI.xac) : ∃ C:ℝ,0 < C ∧
    ∀ (f:ArithmeticFunction ℝ),f.IsMultiplicative → (∀ n,|f n| ≤ 1) →
    (∀ n,¬Squarefree n → f n=0) → ∀ (N B q a:ℕ),
    2≤ B → B^20≤ N → 0 < q → a.Coprime q → Real.log N≤3*(B:ℝ) →
    (B:ℝ)^12≤ q → (q:ℝ)≤ N/(B:ℝ)^8 →
    ‖∑ n ∈ Ioc 0 N,(f n:ℂ)*xaa ((n:ℝ)*((a:ℝ)/q))‖ ≤
      C*N*(1+Real.log B)/Real.log N:=by
  obtain ⟨C₀,hC₀,hreduce⟩:=xlW
  obtain ⟨C₁,hC₁,hbilinear⟩:=(xjt hPrim)
  refine ⟨C₀+C₁,by positivity,?_⟩
  intro f hf hb hs N B q a hB hBN hq ha hlog hqlo hqhi
  have hB0:0 < B:=by omega
  have hN:0 < N:=lt_of_lt_of_le (pow_pos hB0 20) hBN
  have hN1:(1:ℝ) < N:=by
    have hpow:1 < B^20:=Nat.one_lt_pow (by norm_num) hB
    exact_mod_cast hpow.trans_le hBN
  have hlogN:0 < Real.log N:=Real.log_pos hN1
  have hlogB:0≤ Real.log B:=Real.log_nonneg (by exact_mod_cast (show 1≤ B by omega))
  have h:=hreduce f hf hb hs N hN ((a:ℝ)/q)
  have hbili:=hbilinear f N B q a hb hB hBN hq ha hlog hqlo hqhi
  apply (le_div_iff₀ hlogN).mpr
  have hm:C₀*(N:ℝ)≤ C₀*N*(1+Real.log B):=by
    nlinarith [mul_nonneg (mul_nonneg hC₀.le (Nat.cast_nonneg N)) hlogB]
  nlinarith
end JD
end OAI

namespace OAI
namespace JD
open Finset
open scoped ComplexConjugate
lemma xjS (f:ℕ → ℝ) (S:Finset ℕ) (θ:ℝ) :
    ‖∑ n ∈ S,(f n:ℂ)*xaa ((n:ℝ)*(-θ))‖ =
      ‖∑ n ∈ S,(f n:ℂ)*xaa ((n:ℝ)*θ)‖:=by
  have he:conj (∑ n ∈ S,(f n:ℂ)*xaa ((n:ℝ)*θ)) =
      ∑ n ∈ S,(f n:ℂ)*xaa ((n:ℝ)*(-θ)):=by
    rw [map_sum]
    apply sum_congr rfl
    intro n hn
    rw [map_mul,Complex.conj_ofReal,xbM,mul_neg]
  rw [←he,Complex.norm_conj]
theorem xlP (hPrim:OAI.JD.PI.xac) : ∃ C:ℝ,0 < C ∧
    ∀ (f:ArithmeticFunction ℝ),f.IsMultiplicative → (∀ n,|f n| ≤ 1) →
    (∀ n,¬Squarefree n → f n=0) → ∀ (N B q:ℕ) (u:ℤ),
    2≤ B → B^20≤ N → 0 < q → u.natAbs.Coprime q → Real.log N≤3*(B:ℝ) →
    (B:ℝ)^12≤ q → (q:ℝ)≤ N/(B:ℝ)^8 →
    ‖∑ n ∈ Ioc 0 N,(f n:ℂ)*xaa ((n:ℝ)*((u:ℝ)/q))‖ ≤
      C*N*(1+Real.log B)/Real.log N:=by
  obtain ⟨C,hC,hbound⟩:=(xlU hPrim)
  refine ⟨C,hC,?_⟩
  intro f hf hb hs N B q u hB hBN hq hu hlog hqlo hqhi
  obtain ⟨a,rfl|rfl⟩:=Int.eq_nat_or_neg u
  · exact hbound f hf hb hs N B q a hB hBN hq (by simpa using hu) hlog hqlo hqhi
  · have h:=hbound f hf hb hs N B q a hB hBN hq (by simpa using hu) hlog hqlo hqhi
    simpa only [Int.cast_neg,Int.cast_natCast,neg_div,xjS] using h
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xfo (f:ℕ → ℝ) (hf : ∀ n,|f n| ≤ 1) (N:ℕ) (θ:ℝ) :
    ‖∑ n ∈ Ioc 0 N,(f n:ℂ)*xaa ((n:ℝ)*θ)‖ ≤ N:=by
  calc
    _ ≤ ∑ n ∈ Ioc 0 N,‖(f n:ℂ)*xaa ((n:ℝ)*θ)‖:=norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc 0 N,(1:ℝ):=by
      apply sum_le_sum
      intro n hn
      simpa only [norm_mul,xbo,mul_one,Complex.norm_real,Real.norm_eq_abs] using hf n
    _ = _:=by simp
theorem xlV (hPrim:OAI.JD.PI.xac) : ∃ C:ℝ,0 < C ∧
    ∀ (f:ArithmeticFunction ℝ),f.IsMultiplicative → (∀ n,|f n| ≤ 1) →
    (∀ n,¬Squarefree n → f n=0) → ∀ (N B q:ℕ) (u:ℤ),
    0 < N → 2≤ B → (80:ℝ)*Real.log B≤ B →
    (B:ℝ)/2≤ Real.log N → Real.log N≤3*(B:ℝ) →
    0 < q → u.natAbs.Coprime q → (B:ℝ)^12≤ q → (q:ℝ)≤ N/(B:ℝ)^10 →
    ∀ M≤ N,‖∑ n ∈ Ioc 0 M,(f n:ℂ)*xaa ((n:ℝ)*((u:ℝ)/q))‖ ≤
      C*N*(1+Real.log B)/(B:ℝ):=by
  obtain ⟨C,hC,hbound⟩:=(xlP hPrim)
  refine ⟨1+4*C,by positivity,?_⟩
  intro f hf hb hs N B q u hN hB hlogB hloglo hloghi hq hu hqlo hqhi M hMN
  have hNR:(0:ℝ) < N:=by exact_mod_cast hN
  have hBR:(0:ℝ) < B:=by exact_mod_cast (show 0 < B by omega)
  have hB1:(1:ℝ)≤ B:=by exact_mod_cast (show 1≤ B by omega)
  have hlB:0≤ Real.log B:=Real.log_nonneg hB1
  let T:=(N:ℝ)*(1+Real.log B)/(B:ℝ)
  have hT:0≤ T:=by dsimp [T]; positivity
  by_cases hsmall:(M:ℝ)≤(N:ℝ)/(B:ℝ)^2
  · have htriv:=xfo f hb M ((u:ℝ)/q)
    have hscale:(N:ℝ)/(B:ℝ)^2≤ T:=by
      dsimp [T]
      apply (div_le_div_iff₀ (pow_pos hBR 2) hBR).mpr
      have hBB:(B:ℝ)≤(B:ℝ)^2:=le_self_pow₀ hB1 (by norm_num:2 ≠ 0)
      nlinarith [mul_nonneg hlB (sq_nonneg (B:ℝ))]
    have hCT:T≤(1+4*C)*T:=by nlinarith
    convert! htriv.trans (hsmall.trans (hscale.trans hCT)) using 1
    dsimp [T]
    ring
  have hMlo:(N:ℝ)/(B:ℝ)^2≤ M:=(lt_of_not_ge hsmall).le
  have hMR:(0:ℝ) < M:=(div_pos hNR (pow_pos hBR 2)).trans_le hMlo
  have hlogM:(B:ℝ)/4≤ Real.log M:=by
    have hh:=Real.log_le_log (div_pos hNR (pow_pos hBR 2)) hMlo
    rw [Real.log_div hNR.ne' (pow_ne_zero 2 hBR.ne'),Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have hBM:B^20≤ M:=by
    have hpow:(0:ℝ) < (B:ℝ)^20:=pow_pos hBR 20
    have hlogpow:Real.log ((B:ℝ)^20)≤ Real.log M:=by
      rw [Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith
    have he:=(Real.log_le_log_iff hpow hMR).mp hlogpow
    exact_mod_cast he
  have hqM:(q:ℝ)≤(M:ℝ)/(B:ℝ)^8:=by
    calc
      _≤(N:ℝ)/(B:ℝ)^10:=hqhi
      _=((N:ℝ)/(B:ℝ)^2)/(B:ℝ)^8:=by field_simp
      _ ≤ _:=div_le_div_of_nonneg_right hMlo (pow_nonneg hBR.le 8)
  have hlogMhi:Real.log M≤3*(B:ℝ):=
    (Real.log_le_log hMR (by exact_mod_cast hMN)).trans hloghi
  have h:=hbound f hf hb hs M B q u hB hBM hq hu hlogMhi hqlo hqM
  have hmain:C*M*(1+Real.log B)/Real.log M≤4*C*T:=by
    calc
      _≤ C*N*(1+Real.log B)/((B:ℝ)/4):=by
        apply div_le_div₀ (by positivity) (by gcongr) (by positivity) hlogM
      _ = _:=by dsimp [T]; ring
  have hCT:4*C*T≤(1+4*C)*T:=by nlinarith
  convert! h.trans (hmain.trans hCT) using 1
  dsimp [T]
  ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xeY (t:ℝ) :
    ‖xaa t-1‖ ≤ 2*Real.pi*|t|:=by
  have he:xaa t=Complex.exp (Complex.I*((2*Real.pi*t:ℝ):ℂ)):=by
    unfold xaa
    congr 1
    push_cast
    ring
  rw [he]
  have h:=Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*t)
  simpa [Real.norm_eq_abs,abs_mul,abs_of_pos Real.pi_pos] using h
lemma xeV (x y:ℝ) :
    ‖xaa x-xaa y‖ ≤ 2*Real.pi*|x-y|:=by
  have he:xaa x=xaa y*xaa (x-y):=by
    rw [←xbl]
    congr 1
    ring
  rw [he,show xaa y*xaa (x-y)-xaa y =
    xaa y*(xaa (x-y)-1) by ring,norm_mul,xbo,one_mul]
  exact xeY (x-y)
lemma xfn (z w:ℕ → ℂ) (N:ℕ) (T M L:ℝ)
    (hT:0≤ T) (hM:0≤ M) (hL:0≤ L)
    (hz : ∀ k≤ N,‖∑ i ∈ range k,z i‖ ≤ T)
    (hw : ∀ i < N,‖w i‖ ≤ M)
    (hd : ∀ i < N,‖w (i+1)-w i‖ ≤ L) :
    ‖∑ i ∈ range N,w i*z i‖ ≤ T*(M+N*L):=by
  cases N with
  | zero => simpa using mul_nonneg hT hM
  | succ N =>
    rw [show (∑ i ∈ range (N+1),w i*z i) = ∑ i ∈ range (N+1),w i • z i by simp]
    rw [sum_range_by_parts]
    simp only [Nat.add_sub_cancel,smul_eq_mul]
    have hf : ‖w N*(∑ i ∈ range (N+1),z i)‖ ≤ M*T:=by
      rw [norm_mul]
      exact mul_le_mul (hw N (by omega)) (hz (N+1) le_rfl) (norm_nonneg _) hM
    have hs : ‖∑ i ∈ range N,(w (i+1)-w i)*(∑ j ∈ range (i+1),z j)‖ ≤ (N:ℝ)*(L*T):=by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _i ∈ range N,L*T:=by
          apply sum_le_sum
          intro i hi
          rw [norm_mul]
          exact mul_le_mul (hd i (by have:=mem_range.mp hi; omega))
            (hz (i+1) (by have:=mem_range.mp hi; omega)) (norm_nonneg _) hL
        _ = _:=by simp
    have hh:=(norm_sub_le _ _).trans (add_le_add hf hs)
    apply hh.trans
    push_cast
    nlinarith
end JD
end OAI

namespace OAI
namespace JD
open Finset
lemma xeN {R:Type*} [AddCommMonoid R] (f:ℕ → R) (N:ℕ) :
    (∑ n ∈ Ioc 0 N,f n) = ∑ i ∈ range N,f (i+1):=by
  have hi:Ioc 0 N=Ico 1 (N+1):=by
    ext n
    simp only [mem_Ioc,mem_Ico]
    omega
  rw [hi]
  symm
  simpa only [Nat.zero_add,Nat.Ico_zero_eq_range] using sum_Ico_add' f 0 N 1
theorem xiu (f:ℕ → ℂ) (N:ℕ) (θ φ T:ℝ)
    (hT:0≤ T)
    (hf : ∀ k≤ N,‖∑ n ∈ Ioc 0 k,f n*xaa ((n:ℝ)*φ)‖ ≤ T) :
    ‖∑ n ∈ Ioc 0 N,f n*xaa ((n:ℝ)*θ)‖ ≤
      T*(1+2*Real.pi*N*|θ-φ|):=by
  let z:=fun i:ℕ => f (i+1)*xaa (((i+1:ℕ):ℝ)*φ)
  let w:=fun i:ℕ => xaa (((i+1:ℕ):ℝ)*(θ-φ))
  have hz (k:ℕ) (hk:k≤ N) : ‖∑ i ∈ range k,z i‖ ≤ T:=by
    simpa only [xeN] using hf k hk
  have hw (i:ℕ) (_hi:i < N) : ‖w i‖ ≤ 1:=(xbo _).le
  have hd (i:ℕ) (_hi:i < N) : ‖w (i+1)-w i‖ ≤ 2*Real.pi*|θ-φ|:=by
    apply (xeV _ _).trans_eq
    congr 2
    push_cast
    ring
  have he:(∑ n ∈ Ioc 0 N,f n*xaa ((n:ℝ)*θ)) =
      ∑ i ∈ range N,w i*z i:=by
    rw [xeN]
    apply sum_congr rfl
    intro i hi
    dsimp [w,z]
    rw [show (((i+1:ℕ):ℝ)*θ)=(((i+1:ℕ):ℝ)*(θ-φ))+(((i+1:ℕ):ℝ)*φ) by ring,
      xbl]
    ring
  rw [he]
  have h:=xfn z w N T 1 (2*Real.pi*|θ-φ|)
    hT zero_le_one (by positivity) hz hw hd
  convert! h using 1
  ring
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xlT (hPrim:OAI.JD.PI.xac) : ∃ C:ℝ,0 < C ∧
    ∀ (f:ArithmeticFunction ℝ),f.IsMultiplicative → (∀ n,|f n| ≤ 1) →
    (∀ n,¬Squarefree n → f n=0) → ∀ (N B q:ℕ) (u:ℤ) (θ V:ℝ),
    0 < N → 2≤ B → (80:ℝ)*Real.log B≤ B →
    (B:ℝ)/2≤ Real.log N → Real.log N≤3*(B:ℝ) →
    0 < q → u.natAbs.Coprime q → (B:ℝ)^12≤ q → (q:ℝ)≤ N/(B:ℝ)^10 →
    (N:ℝ)*|θ-(u:ℝ)/q| ≤ V →
    ‖∑ n ∈ Ioc 0 N,(f n:ℂ)*xaa ((n:ℝ)*θ)‖ ≤
      C*(1+2*Real.pi*V)*N*(1+Real.log B)/(B:ℝ):=by
  obtain ⟨C,hC,hpartial⟩:=(xlV hPrim)
  refine ⟨C,hC,?_⟩
  intro f hf hb hs N B q u θ V hN hB hlogB hloglo hloghi hq hu hqlo hqhi hV
  let T:=C*N*(1+Real.log B)/(B:ℝ)
  have hT:0≤ T:=by
    dsimp [T]
    have hlog:0≤ Real.log B:=Real.log_natCast_nonneg B
    positivity
  have h:=xiu (fun n => (f n:ℂ)) N θ ((u:ℝ)/q) T hT
    (hpartial f hf hb hs N B q u hN hB hlogB hloglo hloghi hq hu hqlo hqhi)
  apply h.trans
  calc
    _≤ T*(1+2*Real.pi*V):=by
      apply mul_le_mul_of_nonneg_left _ hT
      nlinarith [Real.pi_pos]
    _ = _:=by dsimp [T]; ring
end JD
end OAI

namespace OAI
namespace JD
theorem xim {θ Q X:ℝ}
    (hQ:0 < Q) (hX:Q≤ X) (hminor : ¬ xbf θ Q (Q/X)) :
    ∃ r:ℚ,Q < (r.den:ℝ) ∧ (r.den:ℝ)≤ X/Q ∧ |θ-(r:ℝ)| ≤ 1/X:=by
  have hX0:0 < X:=hQ.trans_le hX
  have hratio:1≤ X/Q:=(le_div_iff₀ hQ).mpr (by simpa using hX)
  let n:=⌊X/Q⌋₊
  have hn:0 < n:=Nat.floor_pos.mpr hratio
  obtain ⟨r,herr,hden⟩:=Real.exists_rat_abs_sub_le_and_den_le θ hn
  have hrpos:(0:ℝ) < r.den:=by exact_mod_cast r.pos
  have hden' : (r.den:ℝ)≤ n:=by exact_mod_cast hden
  have hnX:(n:ℝ)≤ X/Q:=Nat.floor_le (by positivity)
  have hnlarge:X/Q < (n:ℝ)+1:=Nat.lt_floor_add_one (X/Q)
  have happrox : |θ-(r:ℝ)| ≤ Q/X:=by
    refine herr.trans ?_
    calc
      _≤1/((n:ℝ)+1):=by
        apply one_div_le_one_div_of_le (by positivity)
        have hr1:(1:ℝ)≤ r.den:=by exact_mod_cast r.pos
        nlinarith
      _≤1/(X/Q):=one_div_le_one_div_of_le (by positivity) hnlarge.le
      _ = _:=by field_simp
  have hrlo:Q < (r.den:ℝ):=by
    by_contra h
    exact hminor ⟨r,le_of_not_gt h,happrox⟩
  refine ⟨r,hrlo,hden'.trans hnX,herr.trans ?_⟩
  apply one_div_le_one_div_of_le hX0
  have hscaled:X < Q*((n:ℝ)+1):=by
    simpa only [mul_comm] using (div_lt_iff₀ hQ).mp hnlarge
  nlinarith
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xlS (hPrim:OAI.JD.PI.xac) : ∃ C:ℝ,0 < C ∧
    ∀ (f:ArithmeticFunction ℝ),f.IsMultiplicative → (∀ n,|f n| ≤ 1) →
    (∀ n,¬Squarefree n → f n=0) → ∀ (N B:ℕ) (X θ V:ℝ),
    0 < N → 2≤ B → (80:ℝ)*Real.log B≤ B →
    (B:ℝ)/2≤ Real.log N → Real.log N≤3*(B:ℝ) →
    (B:ℝ)^12≤ X → X≤(N:ℝ)*(B:ℝ)^2 → (N:ℝ)≤ V*X →
    ¬ xbf θ ((B:ℝ)^12) ((B:ℝ)^13/X) →
    ‖∑ n ∈ Ioc 0 N,(f n:ℂ)*xaa ((n:ℝ)*θ)‖ ≤
      C*(1+2*Real.pi*V)*N*(1+Real.log B)/(B:ℝ):=by
  obtain ⟨C,hC,hnear⟩:=(xlT hPrim)
  refine ⟨C,hC,?_⟩
  intro f hf hb hs N B X θ V hN hB hlogB hloglo hloghi hX hXN hNV hminor
  have hB0:(0:ℝ) < B:=by exact_mod_cast (show 0 < B by omega)
  have hB1:(1:ℝ)≤ B:=by exact_mod_cast (show 1≤ B by omega)
  have hX0:0 < X:=(pow_pos hB0 12).trans_le hX
  have hm : ¬ xbf θ ((B:ℝ)^12) ((B:ℝ)^12/X):=by
    rintro ⟨r,hr,he⟩
    apply hminor
    refine ⟨r,hr,he.trans ?_⟩
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hB1 (by norm_num:12≤13)) hX0.le
  obtain ⟨r,hrlo,hrhi,herr⟩:=xim (pow_pos hB0 12) hX hm
  have hqN:(r.den:ℝ)≤(N:ℝ)/(B:ℝ)^10:=by
    apply hrhi.trans
    calc
      _≤((N:ℝ)*(B:ℝ)^2)/(B:ℝ)^12:=div_le_div_of_nonneg_right hXN (pow_nonneg hB0.le 12)
      _ = _:=by field_simp
  apply hnear f hf hb hs N B r.den r.num θ V hN hB hlogB hloglo hloghi
    r.pos r.reduced hrlo.le hqN
  have hh:=mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg N)
  have hv:(N:ℝ)/X≤ V:=(div_le_iff₀ hX0).mpr hNV
  have hh' : (N:ℝ)*|θ-(r:ℝ)| ≤ (N:ℝ)/X:=by
    simpa only [mul_one_div] using hh
  simpa only [Rat.cast_def] using hh'.trans hv
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
theorem xhh (A:ℝ) :
    ∀ᶠ B:ℕ in atTop,A*Real.log B≤(B:ℝ):=by
  have hlim:Tendsto (fun B:ℕ => A*Real.log B/(B:ℝ)) atTop (𝓝 0):=by
    have h:=((xbB 1 (by norm_num:(0:ℝ) < 1)).const_mul A).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def,Real.rpow_one,mul_zero,mul_div_assoc] using h
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_ge_atTop 1] with B hsmall hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  exact (div_le_one hB0).mp hsmall
theorem xhi {δ:ℝ} (hδ:0 < δ) :
    ∀ᶠ B:ℕ in atTop,1+Real.log B≤2*(B:ℝ)^δ:=by
  have hlim:Tendsto (fun B:ℕ => Real.log B/(B:ℝ)^δ) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Real.rpow_one] using
      (xbB 1 hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_ge_atTop 1] with B hsmall hB
  have hB1:(1:ℝ)≤ B:=by exact_mod_cast hB
  have hp:0 < (B:ℝ)^δ:=Real.rpow_pos_of_pos (by linarith) δ
  have hl:Real.log B≤(B:ℝ)^δ:=(div_le_one hp).mp hsmall
  have h1:1≤(B:ℝ)^δ:=Real.one_le_rpow hB1 hδ.le
  linarith
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology
theorem xgv (hPrim:OAI.JD.PI.xac) {ε:ℝ} (hε:0 < ε) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,
    ∀ (Y:ℕ) (X θ V:ℝ),0 < Y →
      (B:ℝ)/2≤ Real.log Y → Real.log Y≤3*(B:ℝ) →
      (B:ℝ)^12≤ X → X≤(Y:ℝ)*(B:ℝ)^2 → (Y:ℝ)≤ V*X →
      ¬ xbf θ ((B:ℝ)^12) ((B:ℝ)^13/X) →
      ‖xbZ B Y θ‖ ≤
        C*(1+2*Real.pi*V)*Y*(B:ℝ)^(-1/2+ε):=by
  obtain ⟨C,hC,hminor⟩:=(xlS hPrim)
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [xhh 80,xgk (half_pos hε),
    xhi (half_pos hε),eventually_ge_atTop 2]
    with B hlinear hscale hlog hB
  intro Y X θ V hY hYlo hYhi hX hXY hYV hnot
  have hB0:(0:ℝ) < B:=by exact_mod_cast (show 0 < B by omega)
  have hX0:0 < X:=(pow_pos hB0 12).trans_le hX
  have hY0:(0:ℝ) < Y:=by exact_mod_cast hY
  have hV:0≤ V:=by nlinarith
  have hfactor:0≤1+2*Real.pi*V:=by positivity
  have hraw:=hminor (xam (Nat.primesLE (xab B)) (1/2))
    (xen _ _)
    (xkw _)
    (by intro n hn; simp [xam,xat,hn])
    Y B X θ V hY hB hlinear hYlo hYhi hX hXY hYV hnot
  have hi:Ioc 0 Y=Icc 1 Y:=by
    ext n
    simp only [mem_Ioc,mem_Icc]
    omega
  rw [hi] at hraw
  rw [xfY,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (xbP B)]
  calc
    _≤ xap B*(C*(1+2*Real.pi*V)*Y*(1+Real.log B)/(B:ℝ)):=
      mul_le_mul_of_nonneg_left hraw (xbP B)
    _≤(B:ℝ)^(1/2+ε/2)*(C*(1+2*Real.pi*V)*Y*(2*(B:ℝ)^(ε/2))/(B:ℝ)):=by
      apply mul_le_mul hscale
      · gcongr
      · positivity
      · positivity
    _ = _:=by
      have hp:(B:ℝ)^(1/2+ε/2)*(B:ℝ)^(ε/2)/(B:ℝ)=(B:ℝ)^(-1/2+ε):=by
        calc
          _=(B:ℝ)^((1/2+ε/2)+(ε/2))/(B:ℝ):=by rw [←Real.rpow_add hB0]
          _=(B:ℝ)^((1/2+ε/2)+(ε/2))/(B:ℝ)^(1:ℝ):=by rw [Real.rpow_one]
          _ = _:=by
            rw [←Real.rpow_sub hB0]
            congr 1
            ring
      calc
        _=2*C*(1+2*Real.pi*V)*Y*((B:ℝ)^(1/2+ε/2)*(B:ℝ)^(ε/2)/(B:ℝ)):=by ring
        _ = _:=by rw [hp]
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset
open scoped Topology
open Classical in
theorem xlD (hPrim:OAI.JD.PI.xac)
    {a b ε:ℝ} (ha:0 < a) (hab:a≤ b) (hε:0 < ε) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,∀ X θ:ℝ,0 < X →
      (9/10:ℝ)*B≤ Real.log X → Real.log X≤(11/5:ℝ)*B →
      ¬ xbf θ ((B:ℝ)^12) ((B:ℝ)^13/X) →
      ∀ (w w' : ℝ → ℝ) (M N:ℝ),0≤ M → 0≤ N →
      (∀ t,HasDerivAt w (w' t) t) → Continuous w' →
      (∀ t,|w t| ≤ M) → (∀ t,|w' t| ≤ N) →
      (∀ t,t≤ a ∨ b < t → w t=0) →
      ‖xaq B X θ w‖ ≤
        C*b*(2*M+N*(b-a))*X*(B:ℝ)^(-1/2+ε):=by
  obtain ⟨C₀,hC₀,hbound⟩:=(xgv hPrim) hε
  have hb:0 < b:=ha.trans_le hab
  let C:=C₀*(1+2*Real.pi*b)
  have hC:0 < C:=by dsimp [C]; positivity
  have hlogb : ∀ᶠ B:ℕ in atTop,Real.log b≤(4/5:ℝ)*B:=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:(0:ℝ)<4/5)).eventually_ge_atTop _
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,xin (b:=b) ha,eventually_ge_atTop 1,hlogb]
    with B hboundB hwindow hB hlogbB
  intro X θ hX hlogX hlogXhi hminor w w' M N hM hN hw hw' hwbound hw'bound hsupport
  obtain ⟨hXlarge,hwindowX⟩:=hwindow X hX hlogX
  let D:=C*b*X*(B:ℝ)^(-1/2+ε)
  have hpartial : ∀ t ∈ Set.Icc (a*X) (b*X),
      ‖∑ n ∈ Icc 0 ⌊t⌋₊,(xag B n:ℂ)*xaa ((n:ℝ)*θ)‖ ≤ D:=by
    intro t ht
    obtain ⟨hY,hlogY,hXY,hYb⟩:=hwindowX t ht
    rw [xgx]
    have hY0:(0:ℝ) < ⌊t⌋₊:=by exact_mod_cast (show 0 < ⌊t⌋₊ by omega)
    have hlogYhi:Real.log (⌊t⌋₊:ℝ)≤3*(B:ℝ):=by
      have hh:=Real.log_le_log hY0 hYb
      rw [Real.log_mul hb.ne' hX.ne'] at hh
      linarith
    exact (hboundB ⌊t⌋₊ X θ b (by omega) hlogY hlogYhi hXlarge hXY hYb hminor).trans
      (by
        dsimp [D,C]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg B) _)
        nlinarith)
  have htest:=xgE
    (fun n => (xag B n:ℂ)*xaa ((n:ℝ)*θ))
    (xaR w 0 X) (xbJ w w' 0 X)
    (a:=a*X) (b:=b*X) (D:=D) (M:=M) (N:=N/X)
    (mul_nonneg ha.le hX.le) (mul_le_mul_of_nonneg_right hab hX.le)
    (by dsimp [D]; positivity) hM (div_nonneg hN hX.le)
    (fun t _ => xdO (hw (t/X)))
    (xeq (continuous_iff_continuousAt.mpr (fun t => (hw t).continuousAt)) hw' 0 X).continuousOn
    (fun t _ => xes (hwbound (t/X)))
    (fun t _ => by
      simpa using xer (ξ:=0) hX
        (hwbound (t/X)) (hw'bound (t/X))) hpartial
  have hsum:=xdj ha.le hab hX hsupport
    (fun n => (xag B n:ℂ)*(w (n/X):ℂ)*xaa ((n:ℝ)*θ))
    (fun n hn => by simp [hn])
  have hsum' : xaq B X θ w =
      ∑ n ∈ Ioc ⌊a*X⌋₊ ⌊b*X⌋₊,
        xaR w 0 X n *
          ((xag B n:ℂ)*xaa ((n:ℝ)*θ)):=by
    rw [xaq,hsum]
    apply sum_congr rfl
    intro n _
    simp only [xaR,xaF,zero_mul]
    have hzero:xaa 0=1:=by simp [xaa]
    rw [hzero,mul_one]
    ring
  rw [hsum']
  refine htest.trans_eq ?_
  dsimp [D]
  field_simp
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset MeasureTheory
open scoped Topology
theorem xil
    (hSD:PI.xar)
    (hM:PI.xac)
    (hMP:PI.xau)
    {a b c d ε:ℝ} (ha:0 < a) (hab:a≤ b)
    (hc:0 < c) (hcd:c≤ d) (hε:0 < ε) :
    ∃ K:ℝ,0≤ K ∧ ∀ᶠ B:ℕ in atTop,∀ T X:ℝ,0 < T → 0 < X →
      (9/10:ℝ)*B≤ Real.log X → Real.log X≤(11/5:ℝ)*B →
      Real.log (T*X) ∈ Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B) →
      ∀ j:ℕ,∀ g h:Finset ℕ → ℝ,
      (∀ S ⊆ xae B,|g S| ≤ 1) →
      (∀ S ⊆ xae B,|h S| ≤ 1) →
      ∀ (w₁ w₂ w₃ w₃' : ℝ → ℝ) (M M₃ N₃:ℝ),
      0≤ M → 0≤ M₃ → 0≤ N₃ →
      (∀ t,|w₁ t| ≤ M) → (∀ t,|w₂ t| ≤ M) →
      (∀ t,HasDerivAt w₃ (w₃' t) t) → Continuous w₃' →
      (∀ t,|w₃ t| ≤ M₃) → (∀ t,|w₃' t| ≤ N₃) →
      (∀ t,t≤ c ∨ d < t → w₃ t=0) →
      ‖(B:ℂ)*(∫ θ in xbi B j X,
        xas B a b (T*X) g w₁ θ *
        xas B a b (T*X) h w₂ (-θ) *
        xaq B X (-(j:ℝ)*θ) w₃)‖ ≤
      K*M^2*(2*M₃+N₃*(d-c))*(B:ℝ)^(-5/4+ε)/T:=by
  obtain ⟨C₁,C₂,hC₁,hC₂,hmom⟩:=xcP hSD hM hMP ha hab (half_pos hε)
  obtain ⟨C₃,hC₃,hminor⟩:=(xlD hM) hc hcd (half_pos hε)
  have hd:0 < d:=hc.trans_le hcd
  refine ⟨C₂*C₃*d,by positivity,?_⟩
  filter_upwards [hmom,hminor,eventually_gt_atTop 0] with B hmomB hminorB hB
  intro T X hT hX hlogX hlogXhi hlogTX j g h hg hh w₁ w₂ w₃ w₃' M M₃ N₃ hM0 hM₃ hN₃
    hw₁ hw₂ hw₃ hw₃' hbw₃ hbw₃' hsupp
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  let Q:=C₂*M^2*(B:ℝ)^(-7/4+ε/2)/(T*X)
  let D:=C₃*d*(2*M₃+N₃*(d-c))*X*(B:ℝ)^(-1/2+ε/2)
  have hD:0≤ D:=by dsimp [D]; positivity
  have hF:=(hmomB (T*X) (mul_pos hT hX) hlogTX.1 hlogTX.2 g hg w₁ M hM0 hw₁).2
  have hG:(∫ θ in (0:ℝ)..1,‖xas B a b (T*X) h w₂ (-θ)‖^2)≤ Q:=by
    simpa only [xcO] using
      (hmomB (T*X) (mul_pos hT hX) hlogTX.1 hlogTX.2 h hh w₂ M hM0 hw₂).2
  have hint:=xdE
    (H:=fun θ => xaq B X (-(j:ℝ)*θ) w₃)
    (xdS B j X) (xdT B j X) hD
    (xbA B a b (T*X) g w₁)
    ((xbA B a b (T*X) h w₂).comp continuous_neg)
    (fun θ hθ => hminorB X (-(j:ℝ)*θ) hX hlogX hlogXhi hθ.2 w₃ w₃' M₃ N₃
      hM₃ hN₃ hw₃ hw₃' hbw₃ hbw₃' hsupp)
  rw [norm_mul,Complex.norm_natCast]
  calc
    _≤(B:ℝ)*(D/2*(Q+Q)):=mul_le_mul_of_nonneg_left
      (hint.trans (mul_le_mul_of_nonneg_left (add_le_add hF hG) (div_nonneg hD (by norm_num)))) hB0.le
    _ = _:=by
      have hp:(B:ℝ)^(-5/4+ε) =
          (B:ℝ)*(B:ℝ)^(-1/2+ε/2)*(B:ℝ)^(-7/4+ε/2):=by
        calc
          _=(B:ℝ)^((1+(-1/2+ε/2))+(-7/4+ε/2)):=by congr 1; ring
          _ = _:=by rw [Real.rpow_add hB0,Real.rpow_add hB0,Real.rpow_one]
      rw [hp]
      dsimp [D,Q]
      field_simp
      ring
end JD
end OAI

namespace OAI
namespace JD
open Filter Finset MeasureTheory
open scoped Topology ArithmeticFunction.Moebius
theorem xgD {a b M D ξ:ℝ} {w ρ:ℝ → ℝ}
    (hab:a≤ b) (hM:0≤ M) (_hD:0≤ D)
    (hw : ∀ t,|w t| ≤ M) (hρ : ∀ t ∈ Set.Icc a b,|ρ t| ≤ D)
    (hsupp : ∀ t,t≤ a ∨ b < t → w t=0) :
    ‖∫ s:ℝ,(w s:ℂ)*(ρ s:ℂ)*xaa (ξ*s)‖ ≤ M*D*(b-a):=by
  have he:(fun s:ℝ => (w s:ℂ)*(ρ s:ℂ)*xaa (ξ*s)) =
      (fun s => xaF w ξ s*(ρ s:ℂ)):=by
    funext s
    unfold xaF
    ring
  rw [he,← xdZ hab hsupp ξ (fun s => (ρ s:ℂ))]
  have hh:=intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=a) (b:=b) (C:=M*D)
    (f:=fun s => xaF w ξ s*(ρ s:ℂ)) (fun s hs => by
      have hs' : s ∈ Set.Icc a b:=Set.uIcc_of_le hab ▸ Set.uIoc_subset_uIcc hs
      rw [norm_mul,xdY,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (hw s) (hρ s hs') (abs_nonneg _) hM)
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hh
theorem xgu
    (hSD:PI.xar)
    (hSW:PI.xaA)
    (hM:PI.xac)
    (hMP:PI.xau) :
    ∃ D K:ℝ,0≤ D ∧ 0≤ K ∧ ∀ a b:ℝ,0 < a → a≤ b →
      ∀ᶠ B:ℕ in atTop,∀ X:ℝ,0 < X →
      Real.log X ∈ Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B) →
      ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(15:ℝ) → ∀ u:(ZMod q)ˣ,
      ∀ (w w' : ℝ → ℝ) (M N ξ:ℝ),0≤ M → 0≤ N →
      (∀ t,HasDerivAt w (w' t) t) → Continuous w' →
      (∀ t,|w t| ≤ M) → (∀ t,|w' t| ≤ N) →
      (∀ t,t≤ a ∨ b < t → w t=0) → |ξ| ≤ (B:ℝ)^(14:ℝ) →
      ‖xaX B q u ξ X w‖ ≤
        X*(D*M*(b-a)/q.totient +
          K*b*(2*M+(N+2*Real.pi*M)*(b-a))*(B:ℝ)^(-50:ℝ)):=by
  obtain ⟨c,hc,_,H,K,hK,hexp⟩:=xdA hSD hSW hM
  obtain ⟨D,hD,hdensity⟩:=xfZ hM hMP c hc
    (by norm_num:(0:ℝ) < 1/2) H
  refine ⟨D,K,hD,hK,?_⟩
  intro a b ha hab
  filter_upwards [hexp a b ha hab,hdensity,xdF ha,eventually_gt_atTop 0]
    with B hexpB hdensityB hwindow hB
  intro X hX hlog q _ hq u w w' M N ξ hM0 hN hw hw' hbw hbw' hsupp hξ
  have hloga:=(hwindow X hX hlog.1 (hlog.2.trans (by
    have hB0:(0:ℝ)≤ B:=Nat.cast_nonneg B
    nlinarith))).2.1
  have hρ : ∀ s ∈ Set.Icc a b,|xaf c H B (Real.log (s*X)/B)| ≤ D:=by
    intro s hs
    apply hdensityB
    have hB0:(0:ℝ) < B:=by exact_mod_cast hB
    apply (le_div_iff₀ hB0).mpr
    exact hloga.trans (Real.log_le_log (mul_pos ha hX) (mul_le_mul_of_nonneg_right hs.1 hX.le))
  have hI:=xgD hab hM0 hD hbw hρ hsupp (ξ:=ξ)
  have hμ : ‖(μ q:ℂ)‖ ≤ 1:=by
    simpa only [Complex.norm_intCast,Int.cast_one] using
      (show |((μ q:ℤ):ℝ)| ≤ 1 by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=q))
  have hφ:0 < (q.totient:ℝ):=by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q))
  have hmain : ‖(X:ℂ)*((μ q:ℂ)/(q.totient:ℂ))*
      ∫ s:ℝ,(w s:ℂ)*(xaf c H B (Real.log (s*X)/B):ℂ)*
        xaa (ξ*s)‖ ≤ X*(D*M*(b-a)/q.totient):=by
    rw [norm_mul,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hX,
      Complex.norm_natCast]
    have hfrac : ‖(μ q:ℂ)‖/(q.totient:ℝ)≤1/(q.totient:ℝ):=
      div_le_div_of_nonneg_right hμ hφ.le
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hfrac hX.le) hI
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have herr:=hexpB X hX hlog q hq u w w' M N ξ hM0 hN hw hw' hbw hbw' hsupp hξ
  calc
    _ ≤ ‖xaX B q u ξ X w -
        (X:ℂ)*((μ q:ℂ)/(q.totient:ℂ))*
          ∫ s:ℝ,(w s:ℂ)*(xaf c H B (Real.log (s*X)/B):ℂ)*xaa (ξ*s)‖ +
        ‖(X:ℂ)*((μ q:ℂ)/(q.totient:ℂ))*
          ∫ s:ℝ,(w s:ℂ)*(xaf c H B (Real.log (s*X)/B):ℂ)*xaa (ξ*s)‖:=
      norm_le_norm_sub_add _ _
    _ ≤ _:=by nlinarith [add_le_add herr hmain]
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
theorem coefficientExponentialSum_eq_smooth (B q:ℕ) [NeZero q]
    (u:(ZMod q)ˣ) (ξ X:ℝ) (w:ℝ → ℝ) :
    xaX B q u ξ X w =
      xaq B X (((u:ZMod q).val:ℝ)/q+ξ/X) w:=by
  unfold xaX xaq
  apply tsum_congr
  intro n
  congr 2
  ring
theorem xgs
    (hSD:PI.xar)
    (hSW:PI.xaA)
    (hM:PI.xac)
    (hMP:PI.xau) :
    ∃ D K:ℝ,0≤ D ∧ 0≤ K ∧ ∀ a b ε:ℝ,0 < a → a≤ b → 0 < ε →
      ∀ᶠ B:ℕ in atTop,∀ X:ℝ,0 < X →
      Real.log X ∈ Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B) →
      ∀ (q:ℕ) [NeZero q],q≤ B^15 → (B:ℝ)^(2/5:ℝ)≤ q →
      ∀ u:(ZMod q)ˣ,∀ (w w' : ℝ → ℝ) (M N ξ:ℝ),0≤ M → 0≤ N →
      (∀ t,HasDerivAt w (w' t) t) → Continuous w' →
      (∀ t,|w t| ≤ M) → (∀ t,|w' t| ≤ N) →
      (∀ t,t≤ a ∨ b < t → w t=0) → |ξ| ≤ (B:ℝ)^(14:ℝ) →
      ‖xaX B q u ξ X w‖ ≤
        (D*M*(b-a)+K*b*(2*M+(N+2*Real.pi*M)*(b-a)))*X*(B:ℝ)^(-2/5+ε):=by
  obtain ⟨D,K,hD,hK,hbound⟩:=xgu hSD hSW hM hMP
  refine ⟨D,K,hD,hK,?_⟩
  intro a b ε ha hab hε
  filter_upwards [hbound a b ha hab,xie hMP hε,eventually_ge_atTop 1]
    with B hboundB hφB hB
  intro X hX hlog q _ hq hqlo u w w' M N ξ hM0 hN hw hw' hbw hbw' hsupp hξ
  have hqreal:(q:ℝ)≤(B:ℝ)^(15:ℝ):=by
    norm_cast
  have hB1:(1:ℝ)≤ B:=by exact_mod_cast hB
  have hφ:=hφB q (NeZero.pos q) hq hqlo
  have hpow:(B:ℝ)^(-50:ℝ)≤(B:ℝ)^(-2/5+ε):=
    Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
  have hDM:0≤ D*M*(b-a):=mul_nonneg (mul_nonneg hD hM0) (sub_nonneg.mpr hab)
  have hnorm:0≤ K*b*(2*M+(N+2*Real.pi*M)*(b-a)):=by
    have hb:0 < b:=ha.trans_le hab
    positivity
  refine (hboundB X hX hlog q hqreal u w w' M N ξ hM0 hN hw hw' hbw hbw' hsupp hξ).trans ?_
  calc
    _≤ X*(D*M*(b-a)*(B:ℝ)^(-2/5+ε)+
        K*b*(2*M+(N+2*Real.pi*M)*(b-a))*(B:ℝ)^(-2/5+ε)):=by
      apply mul_le_mul_of_nonneg_left _ hX.le
      apply add_le_add
      · simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hφ hDM
      · exact mul_le_mul_of_nonneg_left hpow hnorm
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Filter
open scoped Topology
theorem xgw
    (hSD:PI.xar)
    (hSW:PI.xaA)
    (hM:PI.xac)
    (hMP:PI.xau) :
    ∃ D K:ℝ,0≤ D ∧ 0≤ K ∧ ∀ a b ε:ℝ,0 < a → a≤ b → 0 < ε →
      ∀ᶠ B:ℕ in atTop,∀ X θ:ℝ,0 < X →
      Real.log X ∈ Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B) →
      ∀ r:ℚ,r.den≤ B^15 → (B:ℝ)^(2/5:ℝ)≤ r.den →
      |θ-(r:ℝ)| ≤ (B:ℝ)^13/X →
      ∀ (w w' : ℝ → ℝ) (M N:ℝ),0≤ M → 0≤ N →
      (∀ t,HasDerivAt w (w' t) t) → Continuous w' →
      (∀ t,|w t| ≤ M) → (∀ t,|w' t| ≤ N) →
      (∀ t,t≤ a ∨ b < t → w t=0) →
      ‖xaq B X θ w‖ ≤
        (D*M*(b-a)+K*b*(2*M+(N+2*Real.pi*M)*(b-a)))*X*(B:ℝ)^(-2/5+ε):=by
  obtain ⟨D,K,hD,hK,hbound⟩:=xgs hSD hSW hM hMP
  refine ⟨D,K,hD,hK,?_⟩
  intro a b ε ha hab hε
  filter_upwards [hbound a b ε ha hab hε,eventually_ge_atTop 1] with B hboundB hB
  intro X θ hX hlog r hq hqlo hnear w w' M N hM0 hN hw hw' hwb hw'b hsupp
  let:NeZero r.den:=⟨r.pos.ne'⟩
  obtain ⟨u,k,hr⟩:=xeh r
  let ξ:ℝ:=X*(θ-r)
  have hθ:θ=(((u:ZMod r.den).val:ℝ)/r.den+ξ/X)+(k:ℝ):=by
    dsimp [ξ]
    rw [hr]
    field_simp
    ring
  have hξ : |ξ| ≤ (B:ℝ)^(14:ℝ):=by
    have hB1:(1:ℝ)≤ B:=by exact_mod_cast hB
    dsimp [ξ]
    rw [abs_mul,abs_of_pos hX,Real.rpow_ofNat]
    calc
      _≤ X*((B:ℝ)^13/X):=mul_le_mul_of_nonneg_left hnear hX.le
      _=(B:ℝ)^13:=by field_simp
      _≤(B:ℝ)^14:=pow_le_pow_right₀ hB1 (by norm_num)
  rw [hθ,xdf,← coefficientExponentialSum_eq_smooth]
  exact hboundB X hX hlog r.den hq hqlo u w w' M N ξ hM0 hN hw hw' hwb hw'b hsupp hξ
end JD
end OAI

namespace OAI
namespace JD
open Filter MeasureTheory Finset
open scoped Topology
theorem xhS
    (hSD:PI.xar)
    (hSW:PI.xaA)
    (hM:PI.xac)
    (hMP:PI.xau)
    {a b c d ε:ℝ} (ha:0 < a) (hab:a≤ b)
    (hc:0 < c) (hcd:c≤ d) (hε:0 < ε) :
    ∃ C D K:ℝ,0≤ C ∧ 0≤ D ∧ 0≤ K ∧
      ∀ᶠ B:ℕ in atTop,∀ T X:ℝ,0 < T → 0 < X →
      Real.log X ∈ Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B) →
      Real.log (T*X) ∈ Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B) →
      ∀ Q:ℕ,(B:ℝ)^(2/5:ℝ)≤ Q → ∀ j:ℕ,
      ∀ g h:Finset ℕ → ℝ,
      (∀ S ⊆ xae B,|g S| ≤ 1) →
      (∀ S ⊆ xae B,|h S| ≤ 1) →
      ∀ (w₁ w₂ w₃ w₃' : ℝ → ℝ) (M M₃ N₃:ℝ),
      0≤ M → 0≤ M₃ → 0≤ N₃ →
      (∀ t,|w₁ t| ≤ M) → (∀ t,|w₂ t| ≤ M) →
      (∀ t,HasDerivAt w₃ (w₃' t) t) → Continuous w₃' →
      (∀ t,|w₃ t| ≤ M₃) → (∀ t,|w₃' t| ≤ N₃) →
      (∀ t,t≤ c ∨ d < t → w₃ t=0) →
      ‖(B:ℂ)*(∫ θ in xbs B j X Q,
        xas B a b (T*X) g w₁ θ *
        xas B a b (T*X) h w₂ (-θ) *
        xaq B X (-(j:ℝ)*θ) w₃)‖ ≤
      C*M^2*(D*M₃*(d-c)+K*d*(2*M₃+(N₃+2*Real.pi*M₃)*(d-c)))*
        (B:ℝ)^(-23/20+ε)/T:=by
  obtain ⟨C₁,C₂,hC₁,hC₂,hmom⟩:=xcP hSD hM hMP ha hab (half_pos hε)
  obtain ⟨D,K,hD,hK,hcoeff⟩:=xgw hSD hSW hM hMP
  refine ⟨C₂,D,K,hC₂,hD,hK,?_⟩
  filter_upwards [hmom,hcoeff c d (ε/2) hc hcd (half_pos hε),eventually_ge_atTop 1]
    with B hmomB hcoeffB hB
  intro T X hT hX hlogX hlogTX Q hQ j g h hg hh w₁ w₂ w₃ w₃' M M₃ N₃
    hM0 hM₃ hN₃ hw₁ hw₂ hw₃ hw₃' hbw₃ hbw₃' hsupp
  have hB1:(1:ℝ)≤ B:=by exact_mod_cast hB
  have hB0:(0:ℝ) < B:=lt_of_lt_of_le zero_lt_one hB1
  let P:=C₂*M^2*(B:ℝ)^(-7/4+ε/2)/(T*X)
  let R:=(D*M₃*(d-c)+K*d*(2*M₃+(N₃+2*Real.pi*M₃)*(d-c)))*X*
    (B:ℝ)^(-2/5+ε/2)
  have hR:0≤ R:=by dsimp [R]; have hd:=hc.trans_le hcd; positivity
  have hF:=(hmomB (T*X) (mul_pos hT hX) hlogTX.1 hlogTX.2 g hg w₁ M hM0 hw₁).2
  have hG:(∫ θ in (0:ℝ)..1,‖xas B a b (T*X) h w₂ (-θ)‖^2)≤ P:=by
    simpa only [xcO] using
      (hmomB (T*X) (mul_pos hT hX) hlogTX.1 hlogTX.2 h hh w₂ M hM0 hw₂).2
  have hint:=xdE
    (H:=fun θ => xaq B X (-(j:ℝ)*θ) w₃)
    (xdP B j X Q) (fun _ hx => hx.1.1) hR
    (xbA B a b (T*X) g w₁)
    ((xbA B a b (T*X) h w₂).comp continuous_neg)
    (fun θ hθ => by
      obtain ⟨r,hrQ,hrB,hnear⟩:=xhR hθ
      have hr15:r.den≤ B^15:=by
        have hr12:r.den≤ B^12:=by exact_mod_cast hrB
        exact hr12.trans (pow_le_pow_right₀ hB (by norm_num:12≤15))
      have hrlo:(B:ℝ)^(2/5:ℝ)≤ r.den:=
        hQ.trans (by exact_mod_cast hrQ.le)
      exact hcoeffB X (-(j:ℝ)*θ) hX hlogX r hr15 hrlo hnear
        w₃ w₃' M₃ N₃ hM₃ hN₃ hw₃ hw₃' hbw₃ hbw₃' hsupp)
  rw [norm_mul,Complex.norm_natCast]
  calc
    _≤(B:ℝ)*(R/2*(P+P)):=mul_le_mul_of_nonneg_left
      (hint.trans (mul_le_mul_of_nonneg_left (add_le_add hF hG) (div_nonneg hR (by norm_num)))) hB0.le
    _ = _:=by
      have hp:(B:ℝ)^(-23/20+ε) =
          (B:ℝ)*(B:ℝ)^(-2/5+ε/2)*(B:ℝ)^(-7/4+ε/2):=by
        calc
          _=(B:ℝ)^((1+(-2/5+ε/2))+(-7/4+ε/2)):=by congr 1; ring
          _ = _:=by rw [Real.rpow_add hB0,Real.rpow_add hB0,Real.rpow_one]
      rw [hp]
      dsimp [R,P]
      field_simp
      ring
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter MeasureTheory
open scoped Topology
noncomputable def xaP (B j:ℕ) (a b T t:ℝ)
    (g h:(xae B → Bool) → ℝ) (w₁ w₂ w₃:ℝ → ℝ)
    (k:ℤ) (θ:ℝ):ℂ:=
  xas B a b (Real.exp ((k:ℝ)*t)) (xaL (xae B) g) w₁ θ*
    xas B a b (Real.exp ((k:ℝ)*t)) (xaL (xae B) h) w₂ (-θ)*
    xaq B (Real.exp ((k:ℝ)*t)/T) (-(j:ℝ)*θ) w₃
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter
open scoped Topology SchwartzMap ArithmeticFunction.Moebius
noncomputable def xcp (B j Q:ℕ) [NeZero j]
    (a b T t:ℝ) (S:Finset ℤ) (d:ℤ → ℝ)
    (g h:(xae B → Bool) → ℝ) (w₁ w₂:ℝ → ℝ) (w:𝓢(ℝ,ℝ)):ℂ:=
  (B:ℂ)*∑ k ∈ S,
    xbn B j (Real.exp ((k:ℝ)*t)/T) Q
      (fun θ => xas B a b (Real.exp ((k:ℝ)*t)) (xaL (xae B) g) w₁ θ*
        xas B a b (Real.exp ((k:ℝ)*t)) (xaL (xae B) h) w₂ (-θ))
      (fun ξ => (d k:ℂ)*xah w ξ) (fun q => (μ (q:ℕ):ℂ)/((q:ℕ).totient:ℂ))
end JD
end OAI

namespace OAI
namespace JD
open Finset MeasureTheory
open scoped SchwartzMap
theorem xhx (B j:ℕ) [NeZero j] (X:ℝ) (Q:ℕ)
    (F W:ℝ → ℂ) (a:ℕ+ → ℂ) (r:ℂ) :
    xbn B j X Q F (fun ξ => r*W ξ) a =
      r*xbn B j X Q F W a:=by
  classical
  unfold xbn
  have hi (q:ℕ+) (h:ZMod (j*(q:ℕ))) :
      (∫ ξ:ℝ,F ((h.val:ℝ)/(j*(q:ℕ):ℕ)+ξ/((j:ℝ)*X))*(r*W ξ)) =
      r*∫ ξ:ℝ,F ((h.val:ℝ)/(j*(q:ℕ):ℕ)+ξ/((j:ℝ)*X))*W ξ:=by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun ξ => by ring)
  simp_rw [hi]
  rw [mul_left_comm r]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  split_ifs
  · rw [mul_sum]
    apply sum_congr rfl
    intro h _
    split_ifs <;> ring
  · ring
noncomputable def xdn (B j:ℕ) (a b T t:ℝ)
    (S:Finset ℤ) (r:ℤ → ℝ) (g h:(xae B → Bool) → ℝ)
    (w₁ w₂ w:ℝ → ℝ):ℂ:=
  (B:ℂ)*∑ k ∈ S,(r k:ℂ)*(∫ θ in (0:ℝ)..1,
    xaP B j a b T t g h w₁ w₂ w k θ)
noncomputable def xci (B j Q:ℕ) (a b T t:ℝ)
    (S:Finset ℤ) (r:ℤ → ℝ) (g h:(xae B → Bool) → ℝ)
    (w₁ w₂ w:ℝ → ℝ):ℂ:=
  (B:ℂ)*∑ k ∈ S,(r k:ℂ)*(∫ θ in xaK B j (Real.exp ((k:ℝ)*t)/T) Q,
    xaP B j a b T t g h w₁ w₂ w k θ)
theorem xmJ (B j Q:ℕ) [NeZero j] (a b T t:ℝ)
    (S:Finset ℤ) (r d:ℤ → ℝ) (g h:(xae B → Bool) → ℝ)
    (w₁ w₂:ℝ → ℝ) (w:𝓢(ℝ,ℝ)) :
    xci B j Q a b T t S r g h w₁ w₂ w-
      xcp B j Q a b T t S (fun k => r k*d k) g h w₁ w₂ w =
      ∑ k ∈ S,(r k:ℂ)*((B:ℂ)*
        ((∫ θ in xaK B j (Real.exp ((k:ℝ)*t)/T) Q,
          xaP B j a b T t g h w₁ w₂ w k θ)-
        xbn B j (Real.exp ((k:ℝ)*t)/T) Q
          (fun θ => xas B a b (Real.exp ((k:ℝ)*t))
              (xaL (xae B) g) w₁ θ*
            xas B a b (Real.exp ((k:ℝ)*t))
              (xaL (xae B) h) w₂ (-θ))
          (fun ξ => (d k:ℂ)*xah w ξ)
          (fun q => (ArithmeticFunction.moebius (q:ℕ):ℂ)/((q:ℕ).totient:ℂ)))):=by
  unfold xci xcp
  simp only [Complex.ofReal_mul,← mul_assoc,xhx]
  rw [← mul_sub,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro k _
  ring
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ArithmeticFunction.Moebius
theorem xmL
    (hSD:PI.xar)
    (hSW:PI.xaA)
    (hM:PI.xac)
    (hMP:PI.xau)
    {a b l u t η:ℝ} (ha:0 < a) (hab:a≤ b) (hl:0 < l) (hlu:l≤ u)
    (ht:0 < t) (hη:0 < η)
    (w₁ w₂:ℝ → ℝ) (w:𝓢(ℝ,ℝ)) (w' : ℝ → ℝ) {M M₀ D₀ R:ℝ}
    (hR:0≤ R)
    (hM0:0≤ M) (hM₀:0≤ M₀) (hD₀:0≤ D₀)
    (hw₁ : ∀ x,|w₁ x| ≤ M) (hw₂ : ∀ x,|w₂ x| ≤ M)
    (hw : ∀ x,HasDerivAt w (w' x) x) (hw' : Continuous w')
    (hwb : ∀ x,|w x| ≤ M₀) (hwd : ∀ x,|w' x| ≤ D₀)
    (hsupp : ∀ x,x≤ l ∨ u < x → w x=0) :
    ∃ c:ℕ → ℝ,c 0=xao (1/2) ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ ε:ℕ → ℝ,Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ B:ℕ in atTop,
      ∀ T:ℝ,0 < T → η*T≤ B → ∀ S:Finset ℤ,
      (∀ k ∈ S,(k:ℝ)*t ∈ Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B)) →
      (∀ k ∈ S,Real.log (Real.exp ((k:ℝ)*t)/T) ∈
        Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B)) →
      ∀ r:ℤ → ℝ,(∀ k ∈ S,|r k| ≤ R) →
      ∀ j:ℕ,[NeZero j] → ∀ Q:ℕ,
      ∀ g h:(xae B → Bool) → ℝ,
      (∀ x,|g x| ≤ 1) → (∀ x,|h x| ≤ 1) →
      let d:=fun k:ℤ => xaf c H B (Real.log (Real.exp ((k:ℝ)*t)/T)/B)
      T*‖xci B j Q a b T t S r g h w₁ w₂ w-
        xcp B j Q a b T t S (fun k => r k*d k) g h w₁ w₂ w‖ ≤ ε B:=by
  obtain ⟨c,hc,hcpos,H,K,C,C₁,C₂,hK,hC,hC₁,hC₂,he⟩:=
    xhd hSD hSW hM hMP ha hab hl hlu
  obtain ⟨D,L,hD,_,hden⟩:=xdz hM hMP c hc
    (by norm_num:(0:ℝ) < 1/2) H
  let A:=K*u*(2*M₀+(D₀+2*Real.pi*M₀)*(u-l))
  let G:=D*(∫ ξ:ℝ,|ξ|^10*‖xah w ξ‖)
  let Cerror:=(C₂*M^2)*(A+C*M₀)+2*(C₁*M)^2*G/η
  have hA:0≤ A:=by dsimp [A]; have hu:=hl.trans_le hlu; positivity
  have hG:0≤ G:=by dsimp [G]; positivity
  have hCerror:0≤ Cerror:=by dsimp [Cerror]; positivity
  let ε:=fun B:ℕ => ((8/(5*t)+1)*(R*Cerror))*(B:ℝ)^((-(3/2:ℝ))+1)
  refine ⟨c,hc,hcpos,H,ε,xcQ ht (by norm_num),?_⟩
  filter_upwards [he,hden,eventually_ge_atTop 1] with B heB hdenB hB
  intro T hT hscale S hbox hlog r hr j _ Q g h hg hh
  dsimp only
  let d:=fun k:ℤ => xaf c H B (Real.log (Real.exp ((k:ℝ)*t)/T)/B)
  let I:=fun k:ℤ => ∫ θ in xaK B j (Real.exp ((k:ℝ)*t)/T) Q,
    xaP B j a b T t g h w₁ w₂ w k θ
  let P:=fun k:ℤ => xbn B j (Real.exp ((k:ℝ)*t)/T) Q
    (fun θ => xas B a b (Real.exp ((k:ℝ)*t)) (xaL (xae B) g) w₁ θ*
      xas B a b (Real.exp ((k:ℝ)*t)) (xaL (xae B) h) w₂ (-θ))
    (fun ξ => (d k:ℂ)*xah w ξ) (fun q => (μ (q:ℕ):ℂ)/((q:ℕ).totient:ℂ))
  let E:=fun k:ℤ => (B:ℂ)*(I k-P k)
  have hBr:(1:ℝ)≤ B:=by exact_mod_cast hB
  have hBpos:(0:ℝ) < B:=lt_of_lt_of_le zero_lt_one hBr
  have hN (k:ℤ):T*(Real.exp ((k:ℝ)*t)/T)=Real.exp ((k:ℝ)*t):=by field_simp
  have hlocal : ∀ k ∈ S,T*‖E k‖ ≤ Cerror*(B:ℝ)^(-(3/2:ℝ)):=by
    intro k hk
    have hdk : |d k| ≤ D:=by
      apply hdenB.1
      apply (le_div_iff₀ hBpos).mpr
      nlinarith [(hlog k hk).1]
    have hNk:Real.log (T*(Real.exp ((k:ℝ)*t)/T)) ∈
        Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B):=by
      rw [hN,Real.log_exp]
      exact hbox k hk
    have hh:=heB T (Real.exp ((k:ℝ)*t)/T) hT (div_pos (Real.exp_pos _) hT)
      (hlog k hk) hNk j Q g h hg hh w₁ w₂ w w' M M₀ D₀ hM0 hM₀ hD₀ hw₁ hw₂ hw hw' hwb hwd hsupp
    simp only [hN,Nat.cast_pow] at hh
    have hraw : ‖I k-P k‖ ≤ (Real.exp ((k:ℝ)*t)/T)*
        (A*(B:ℝ)^(-50:ℝ)+(C*M₀)/B)*((C₂*M^2)*(B:ℝ)^(-(3/2:ℝ))/(T*(Real.exp ((k:ℝ)*t)/T)))+
        (B:ℝ)^12*((B:ℝ)^12+1)*((C₁*M/B)^2*(((B:ℝ)^13)^10)⁻¹*G):=by
      rw [hN]
      refine hh.trans ?_
      apply add_le_add le_rfl
      have hmul:=mul_le_mul_of_nonneg_left hdk (show 0 ≤
        (B:ℝ)^12*((B:ℝ)^12+1)*(C₁*M/B)^2*(((B:ℝ)^13)^10)⁻¹*
          (∫ ξ:ℝ,|ξ|^10*‖xah w ξ‖) by positivity)
      convert! hmul using 1 <;> dsimp [d,G] <;> ring
    have hh':=xgn hBr hT (div_pos (Real.exp_pos _) hT) hη hscale
      hA (mul_nonneg hC hM₀) (mul_nonneg hC₂ (sq_nonneg M)) (mul_nonneg hC₁ hM0) hG hraw
    simpa only [E,norm_mul,Complex.norm_natCast,mul_assoc,Cerror] using hh'
  have hweighted : ∀ k ∈ S,T*‖(r k:ℂ)*E k‖ ≤ (R*Cerror)*(B:ℝ)^(-(3/2:ℝ)):=by
    intro k hk
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ = |r k| *(T*‖E k‖):=by ring
      _≤ R*(Cerror*(B:ℝ)^(-(3/2:ℝ))):=
        mul_le_mul (hr k hk) (hlocal k hk) (by positivity) hR
      _ = _:=by ring
  have hsum:=xdK hB ht S hbox (fun k => (r k:ℂ)*E k)
    hT.le (mul_nonneg hR hCerror) hweighted
  rw [xmJ]
  exact hsum
end JD
end OAI

namespace OAI
namespace JD
open Finset
theorem xdL {B:ℕ} (hB:1≤ B) {t:ℝ} (ht:0 < t)
    (S:Finset ℤ)
    (hS : ∀ k ∈ S,(k:ℝ)*t ∈ Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B))
    (E r:ℤ → ℂ) {T C R p:ℝ} (hT:0≤ T) (hC:0≤ C) (hR:0≤ R)
    (hr : ∀ k ∈ S,‖r k‖ ≤ R) (hE : ∀ k ∈ S,T*‖E k‖ ≤ C*(B:ℝ)^p) :
    T*‖∑ k ∈ S,r k*E k‖ ≤ ((8/(5*t)+1)*(R*C))*(B:ℝ)^(p+1):=by
  apply xdK hB ht S hS (fun k => r k*E k) hT (mul_nonneg hR hC)
  intro k hk
  rw [norm_mul]
  calc
    _ = ‖r k‖*(T*‖E k‖):=by ring
    _≤ R*(C*(B:ℝ)^p):=mul_le_mul (hr k hk) (hE k hk) (by positivity) hR
    _ = _:=by ring
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter MeasureTheory
open scoped Topology
theorem xmM
    (hSD:PI.xar)
    (hSW:PI.xaA)
    (hM:PI.xac)
    (hMP:PI.xau)
    {a b l u t:ℝ} (ha:0 < a) (hab:a≤ b) (hl:0 < l) (hlu:l≤ u) (ht:0 < t)
    (w₁ w₂ w₃ w₃' : ℝ → ℝ) {M M₃ N₃ R:ℝ}
    (hR:0≤ R)
    (hM0:0≤ M) (hM₃:0≤ M₃) (hN₃:0≤ N₃)
    (hw₁ : ∀ x,|w₁ x| ≤ M) (hw₂ : ∀ x,|w₂ x| ≤ M)
    (hw₃ : ∀ x,HasDerivAt w₃ (w₃' x) x) (hw₃' : Continuous w₃')
    (hwb₃ : ∀ x,|w₃ x| ≤ M₃) (hwd₃ : ∀ x,|w₃' x| ≤ N₃)
    (hsupp : ∀ x,x≤ l ∨ u < x → w₃ x=0) :
    ∃ ε:ℕ → ℝ,Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ B:ℕ in atTop,
      ∀ T:ℝ,0 < T → ∀ S:Finset ℤ,
      (∀ k ∈ S,(k:ℝ)*t ∈ Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B)) →
      (∀ k ∈ S,Real.log (Real.exp ((k:ℝ)*t)/T) ∈
        Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B)) →
      ∀ r:ℤ → ℝ,(∀ k ∈ S,|r k| ≤ R) →
      ∀ Q:ℕ,(B:ℝ)^(2/5:ℝ)≤ Q → ∀ j:ℕ,
      ∀ g h:(xae B → Bool) → ℝ,
      (∀ x,|g x| ≤ 1) → (∀ x,|h x| ≤ 1) →
      T*‖(B:ℂ)*∑ k ∈ S,(r k:ℂ)*
        ((∫ θ in xbi B j (Real.exp ((k:ℝ)*t)/T),
            xaP B j a b T t g h w₁ w₂ w₃ k θ)+
          (∫ θ in xbs B j (Real.exp ((k:ℝ)*t)/T) Q,
            xaP B j a b T t g h w₁ w₂ w₃ k θ))‖ ≤ ε B:=by
  obtain ⟨C₁,hC₁,hminor⟩:=xil hSD hM hMP ha hab hl hlu
    (by norm_num:(0:ℝ) < 1/20)
  obtain ⟨C₂,D,K,hC₂,hD,hK,hmajor⟩:=xhS hSD hSW hM hMP ha hab hl hlu
    (by norm_num:(0:ℝ) < 1/20)
  let A:=C₁*M^2*(2*M₃+N₃*(u-l))
  let C:=C₂*M^2*(D*M₃*(u-l)+K*u*(2*M₃+(N₃+2*Real.pi*M₃)*(u-l)))
  have hA:0≤ A:=by dsimp [A]; positivity
  have hC:0≤ C:=by dsimp [C]; have hu:=hl.trans_le hlu; positivity
  let ε₁:=fun B:ℕ => ((8/(5*t)+1)*(R*A))*(B:ℝ)^((-(6/5:ℝ))+1)
  let ε₂:=fun B:ℕ => ((8/(5*t)+1)*(R*C))*(B:ℝ)^((-(11/10:ℝ))+1)
  refine ⟨fun B => ε₁ B+ε₂ B,?_,?_⟩
  · simpa using (xcQ (C:=R*A) (r:=-(6/5:ℝ)) ht (by norm_num)).add
      (xcQ (C:=R*C) (r:=-(11/10:ℝ)) ht (by norm_num))
  filter_upwards [hminor,hmajor,eventually_ge_atTop 1] with B hmin hmaj hB
  intro T hT S hbox hlog r hr Q hQ j g h hg hh
  have hN (k:ℤ):T*(Real.exp ((k:ℝ)*t)/T)=Real.exp ((k:ℝ)*t):=by field_simp
  have hNlog (k:ℤ) (hk:k ∈ S):Real.log (T*(Real.exp ((k:ℝ)*t)/T)) ∈
      Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B):=by rw [hN,Real.log_exp]; exact hbox k hk
  let E₁:=fun k:ℤ => (B:ℂ)*(∫ θ in xbi B j (Real.exp ((k:ℝ)*t)/T),
    xaP B j a b T t g h w₁ w₂ w₃ k θ)
  let E₂:=fun k:ℤ => (B:ℂ)*(∫ θ in xbs B j (Real.exp ((k:ℝ)*t)/T) Q,
    xaP B j a b T t g h w₁ w₂ w₃ k θ)
  have he₁ : ∀ k ∈ S,T*‖E₁ k‖ ≤ A*(B:ℝ)^(-(6/5:ℝ)):=by
    intro k hk
    have he:=hmin T (Real.exp ((k:ℝ)*t)/T) hT (div_pos (Real.exp_pos _) hT)
      (hlog k hk).1 (hlog k hk).2 (hNlog k hk) j (xaL (xae B) g)
      (xaL (xae B) h) (fun _ _ => hg _) (fun _ _ => hh _)
      w₁ w₂ w₃ w₃' M M₃ N₃ hM0 hM₃ hN₃ hw₁ hw₂ hw₃ hw₃' hwb₃ hwd₃ hsupp
    rw [hN] at he
    norm_num only [show (-5/4+(1/20:ℝ)) = -6/5 by norm_num] at he
    simpa only [E₁,E₂,xaP,A,C,mul_comm T] using (le_div_iff₀ hT).mp he
  have he₂ : ∀ k ∈ S,T*‖E₂ k‖ ≤ C*(B:ℝ)^(-(11/10:ℝ)):=by
    intro k hk
    have he:=hmaj T (Real.exp ((k:ℝ)*t)/T) hT (div_pos (Real.exp_pos _) hT)
      (hlog k hk) (hNlog k hk) Q hQ j (xaL (xae B) g)
      (xaL (xae B) h) (fun _ _ => hg _) (fun _ _ => hh _)
      w₁ w₂ w₃ w₃' M M₃ N₃ hM0 hM₃ hN₃ hw₁ hw₂ hw₃ hw₃' hwb₃ hwd₃ hsupp
    rw [hN] at he
    norm_num only [show (-23/20+(1/20:ℝ)) = -11/10 by norm_num] at he
    simpa only [E₁,E₂,xaP,A,C,mul_comm T] using (le_div_iff₀ hT).mp he
  have hr' : ∀ k ∈ S,‖(r k:ℂ)‖ ≤ R:=by
    intro k hk
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hr k hk
  have hsum₁:=xdL hB ht S hbox E₁ (fun k => (r k:ℂ))
    hT.le hA hR hr' he₁
  have hsum₂:=xdL hB ht S hbox E₂ (fun k => (r k:ℂ))
    hT.le hC hR hr' he₂
  have heq:(B:ℂ)*∑ k ∈ S,(r k:ℂ)*
      ((∫ θ in xbi B j (Real.exp ((k:ℝ)*t)/T),
          xaP B j a b T t g h w₁ w₂ w₃ k θ)+
        (∫ θ in xbs B j (Real.exp ((k:ℝ)*t)/T) Q,
          xaP B j a b T t g h w₁ w₂ w₃ k θ)) =
      (∑ k ∈ S,(r k:ℂ)*E₁ k)+(∑ k ∈ S,(r k:ℂ)*E₂ k):=by
    simp only [mul_sum,mul_add,sum_add_distrib,E₁,E₂]
    congr 1 <;> apply sum_congr rfl <;> intro k _ <;> ring
  rw [heq]
  exact ((mul_le_mul_of_nonneg_left (norm_add_le _ _) hT.le).trans_eq (mul_add _ _ _)).trans
    (add_le_add hsum₁ hsum₂)
end JD
end OAI

namespace OAI
namespace JD
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap
theorem xmO (B j Q:ℕ) {a b T t l u:ℝ} (hT:0 < T)
    (S:Finset ℤ) (r:ℤ → ℝ) (g h:(xae B → Bool) → ℝ) (w₁ w₂ w:ℝ → ℝ)
    (hl:0 < l) (hlu:l≤ u) (hsupp : ∀ x,x≤ l ∨ u < x → w x=0) :
    xdn B j a b T t S r g h w₁ w₂ w-
      xci B j Q a b T t S r g h w₁ w₂ w =
      (B:ℂ)*∑ k ∈ S,
        (r k:ℂ)*((∫ θ in xbi B j (Real.exp ((k:ℝ)*t)/T),
          xaP B j a b T t g h w₁ w₂ w k θ)+
        (∫ θ in xbs B j (Real.exp ((k:ℝ)*t)/T) Q,
          xaP B j a b T t g h w₁ w₂ w k θ)):=by
  unfold xdn xci
  rw [← mul_sub,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  have hc:Continuous (xaP B j a b T t g h w₁ w₂ w k):=
    ((xbA _ _ _ _ _ _).mul
      ((xbA _ _ _ _ _ _).comp continuous_neg)).mul
      ((xex B hl.le hlu (div_pos (Real.exp_pos _) hT) hsupp).comp
        (continuous_const.mul continuous_id))
  rw [xii B j _ hc,xif B j Q _ hc]
  ring
theorem xmN
    (hSD:PI.xar)
    (hSW:PI.xaA)
    (hM:PI.xac)
    (hMP:PI.xau)
    {a b l u t η:ℝ} (ha:0 < a) (hab:a≤ b) (hl:0 < l) (hlu:l≤ u)
    (ht:0 < t) (hη:0 < η)
    (w₁ w₂:ℝ → ℝ) (w:𝓢(ℝ,ℝ)) (w' : ℝ → ℝ) {M M₀ D₀ R:ℝ}
    (hR:0≤ R)
    (hM0:0≤ M) (hM₀:0≤ M₀) (hD₀:0≤ D₀)
    (hw₁ : ∀ x,|w₁ x| ≤ M) (hw₂ : ∀ x,|w₂ x| ≤ M)
    (hw : ∀ x,HasDerivAt w (w' x) x) (hw' : Continuous w')
    (hwb : ∀ x,|w x| ≤ M₀) (hwd : ∀ x,|w' x| ≤ D₀)
    (hsupp : ∀ x,x≤ l ∨ u < x → w x=0) :
    ∃ c:ℕ → ℝ,c 0=xao (1/2) ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ ε:ℕ → ℝ,Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ B:ℕ in atTop,
      ∀ T:ℝ,0 < T → η*T≤ B → ∀ S:Finset ℤ,
      (∀ k ∈ S,(k:ℝ)*t ∈ Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B)) →
      (∀ k ∈ S,Real.log (Real.exp ((k:ℝ)*t)/T) ∈
        Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B)) →
      ∀ r:ℤ → ℝ,(∀ k ∈ S,|r k| ≤ R) →
      ∀ j:ℕ,[NeZero j] → ∀ Q:ℕ,(B:ℝ)^(2/5:ℝ)≤ Q →
      ∀ g h:(xae B → Bool) → ℝ,
      (∀ x,|g x| ≤ 1) → (∀ x,|h x| ≤ 1) →
      let d:=fun k:ℤ => xaf c H B (Real.log (Real.exp ((k:ℝ)*t)/T)/B)
      T*‖xdn B j a b T t S r g h w₁ w₂ w-
        xcp B j Q a b T t S (fun k => r k*d k) g h w₁ w₂ w‖ ≤ ε B:=by
  obtain ⟨c,hc,hcpos,H,ε₁,hε₁,hcoef⟩:=xmL hSD hSW hM hMP
    ha hab hl hlu ht hη w₁ w₂ w w' hR hM0 hM₀ hD₀ hw₁ hw₂ hw hw' hwb hwd hsupp
  obtain ⟨ε₂,hε₂,hdiscard⟩:=xmM hSD hSW hM hMP
    ha hab hl hlu ht w₁ w₂ w w' hR hM0 hM₀ hD₀ hw₁ hw₂ hw hw' hwb hwd hsupp
  refine ⟨c,hc,hcpos,H,fun B => ε₂ B+ε₁ B,by simpa using hε₂.add hε₁,?_⟩
  filter_upwards [hcoef,hdiscard] with B hcoefB hdiscardB
  intro T hT hscale S hbox hlog r hr j _ Q hQ g h hg hh
  dsimp only
  have hfirst:=hdiscardB T hT S hbox hlog r hr Q hQ j g h hg hh
  rw [← xmO B j Q hT S r g h w₁ w₂ w hl hlu hsupp] at hfirst
  have hsecond:=hcoefB T hT hscale S hbox hlog r hr j Q g h hg hh
  exact ((mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) hT.le).trans_eq
    (mul_add _ _ _)).trans (add_le_add hfirst hsecond)
end JD
end OAI

open OAI.JD OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1 OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1 OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
theorem OMA.solution:OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2:=by
  intro hd hw hp hr
  rw [grid.choose_spec,period.choose_spec,leading.choose_spec]
  intro a b l u t v ha hab hl hlu ht hv x y w z M N L R
  exact xmN hd hw hr hp ha hab hl hlu ht hv x y w z
    (M:=M) (M₀:=N) (D₀:=L) (R:=R)
