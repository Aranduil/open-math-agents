import OMAReductions.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H2_R1
/-!
改编自 OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15 的 JointDickman。
从扭转均方估计推导余数类和算术核的前缀均值界。
-/
namespace OAI
namespace JointDickman
open ArithmeticFunction Finset
noncomputable def xaG (z:ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if Squarefree n then z^cardFactors n else 0,by simp⟩
@[simp] theorem xeY (z:ℝ):xaG z 1 = 1:=by
  simp [xaG]
theorem xeW (z:ℝ) :
    (xaG z).IsMultiplicative:=by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨xeY z,fun {m n} hm hn hmn => ?_⟩
  simp only [xaG,coe_mk,Nat.squarefree_mul hmn,
    ite_zero_mul_ite_zero,cardFactors_mul hm hn,pow_add]
noncomputable def xad (E:Finset ℕ) (z:ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if n = 0 then 0 else
    if n.primeFactors ⊆ E then (-z)^cardFactors n else 0,by simp⟩
@[simp] theorem xkY (E:Finset ℕ) (z:ℝ) :
    xad E z 1 = 1:=by simp [xad]
theorem xeQ (E:Finset ℕ) (z:ℝ) :
    (xad E z).IsMultiplicative:=by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨xkY E z,fun {m n} hm hn _ => ?_⟩
  simp only [xad,coe_mk,hm,hn,mul_ne_zero hm hn,
    ↓reduceIte,Nat.primeFactors_mul hm hn,union_subset_iff,
    cardFactors_mul hm hn,pow_add,ite_zero_mul_ite_zero]
noncomputable def xaz (E:Finset ℕ) (z:ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if Disjoint n.primeFactors E then xaG z n else 0,by simp⟩
@[simp] theorem xkh (E:Finset ℕ) (z:ℝ) :
    xaz E z 1 = 1:=by simp [xaz]
theorem xkg (E:Finset ℕ) (z:ℝ) :
    (xaz E z).IsMultiplicative:=by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨xkh E z,fun {m n} hm hn hmn => ?_⟩
  simp only [xaz,coe_mk,Nat.primeFactors_mul hm hn,
    disjoint_union_left,(xeW z).2 hmn,
    ite_zero_mul_ite_zero]
theorem xeZ (z:ℝ) {p k:ℕ} (hp:p.Prime) (hk:k ≠ 0) :
    xaG z (p^k) = if k = 1 then z else 0:=by
  by_cases hk1:k = 1
  · simp [hk1,xaG,hp.squarefree,cardFactors_apply_prime hp]
  · have hsq : ¬Squarefree (p^k):=by
      rw [Nat.squarefree_pow_iff hp.ne_one hk]
      simp [hk1]
    simp [xaG,hsq,hk1]
theorem xda (E:Finset ℕ) (z:ℝ) {p k:ℕ}
    (hp:p.Prime) (hk:k ≠ 0) :
    xad E z (p^k) = if p ∈ E then (-z)^k else 0:=by
  rw [xad,coe_mk,if_neg (pow_ne_zero k hp.ne_zero),
    Nat.primeFactors_pow p hk,hp.primeFactors]
  simp [cardFactors_apply_prime_pow hp]
theorem xki (E:Finset ℕ) (z:ℝ) {p k:ℕ}
    (hp:p.Prime) (hk:k ≠ 0) :
    xaz E z (p^k) =
      if p ∈ E then 0 else if k = 1 then z else 0:=by
  simp [xaz,Nat.primeFactors_pow p hk,hp.primeFactors,
    xeZ z hp hk]
theorem xlk (z:ℝ) (h:ArithmeticFunction ℝ)
    {p k:ℕ} (hp:p.Prime) (hk:k ≠ 0) :
    (xaG z*h) (p^k) = h (p^k)+z*h (p^(k - 1)):=by
  rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => xaG z a*h b),
    Nat.sum_divisors_prime_pow hp,
    Finset.sum_range_succ']
  simp only [pow_zero,xeY,one_mul,Nat.div_one]
  have hpdiv:p^k/p = p^(k - 1):=by
    have hh:=Nat.pow_div (m:=k) (n:=1) (by omega:1 ≤ k) hp.pos
    simpa only [pow_one] using hh
  simp_rw [xeZ z hp (Nat.succ_ne_zero _)]
  simp [hk,hpdiv,add_comm]
theorem xeX (E:Finset ℕ) (z:ℝ) :
    xaG z*xad E z = xaz E z:=by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((xeW z).mul (xeQ E z))
    _ (xkg E z)).mpr
  intro p k hp
  by_cases hk:k = 0
  · simp [hk]
  rw [xlk z _ hp hk,
    xda E z hp hk,xki E z hp hk]
  by_cases hpE:p ∈ E
  · simp only [hpE,if_pos]
    by_cases hk1:k = 1
    · simp [hk1]
    · rw [xda E z hp (by omega)]
      simp only [hpE,if_pos]
      have hpow:k = (k - 1)+1:=by omega
      nth_rw 1 [hpow]
      rw [pow_succ]
      ring
  · simp only [hpE,↓reduceIte,zero_add]
    by_cases hk1:k = 1
    · simp [hk1]
    · rw [xda E z hp (by omega)]
      simp [hpE,hk1]
theorem xkj (E:Finset ℕ) (z:ℝ) (N:ℕ) :
    (∑ n ∈ Ioc 0 N,xaz E z n) =
      ∑ v ∈ Ioc 0 N,xad E z v *
        ∑ m ∈ Ioc 0 (N/v),xaG z m:=by
  rw [← xeX,mul_comm]
  exact sum_Ioc_mul_eq_sum_sum _ _ _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xbZ (z Y:ℝ):ℝ:=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊,xaG z n
noncomputable def xaj (z:ℝ):ℝ:=
  (∏' p : {p:ℕ // p.Prime},
    (1+z/(p.val:ℝ))*(1 - 1/(p.val:ℝ))^z)/Real.Gamma z
namespace PublishedInputs
def xaA:Prop:=
  ∀ z:ℝ,z = 1/4 ∨ z = 1/2 →
    ∃ c:ℕ → ℝ,c 0 = xaj z ∧ 0 < c 0 ∧
      ∀ H:ℕ,∃ C:ℝ,0 ≤ C ∧ ∀ Y:ℝ,3 ≤ Y →
        |xbZ z Y -
          Y * ∑ j ∈ range (H+1),c j*(Real.log Y)^(z - 1 - j)| ≤
            C*Y*(Real.log Y)^(z - 2 - H)
def xaf:Prop:=
  ∃ M C:ℝ,0 ≤ C ∧ ∀ x:ℝ,2 ≤ x →
    |(∑ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ)) -
      Real.log (Real.log x) - M| ≤ C/Real.log x
def xag:Prop:=
  Tendsto (fun x:ℝ => Real.log x *
    ∏ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime,(1 - 1/(p:ℝ)))
    atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant)))
end PublishedInputs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Asymptotics
open scoped Topology
theorem xdq (r:ℝ) {s:ℝ} (hs:0 < s) :
    Tendsto (fun B:ℝ => (Real.log B)^r/B^s) atTop (𝓝 0):=
  (isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology BigOperators
noncomputable def xas (N y:ℝ):Finset ℕ:=
  (Nat.primesLE ⌊N⌋₊).filter (fun p => y < (p:ℝ))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xbi (x:ℝ):ℝ:=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊,1/(p:ℝ)
theorem xcC (N:ℕ) :
    Nat.primesLE N = (Icc 2 N).filter Nat.Prime:=by
  apply Finset.ext
  intro p
  simp only [Nat.mem_primesLE,mem_filter,mem_Icc]
  constructor
  · rintro ⟨hle,hp⟩
    exact ⟨⟨hp.two_le,hle⟩,hp⟩
  · rintro ⟨⟨_,hle⟩,hp⟩
    exact ⟨hle,hp⟩
theorem xhX {N y:ℝ} (hy:0 ≤ y) :
    xas N y = Nat.primesLE ⌊N⌋₊ \ Nat.primesLE ⌊y⌋₊:=by
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff]
  simp only [xas,Finset.mem_filter,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpN,hp⟩,hpy⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    rintro ⟨hpy',_⟩
    exact (not_le_of_gt hpy) ((Nat.le_floor_iff hy).mp hpy')
  · rintro ⟨⟨hpN,hp⟩,hnot⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    by_contra h
    exact hnot ⟨Nat.le_floor (le_of_not_gt h),hp⟩
theorem xhY {N y:ℝ} (hy:0 ≤ y) (hyN:y ≤ N) :
    (∑ p ∈ xas N y,1/(p:ℝ)) = xbi N - xbi y:=by
  have hsub:Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊N⌋₊:=by
    intro p hp
    obtain ⟨hpy,hp⟩:=Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpy.trans (Nat.floor_mono hyN),hp⟩
  rw [xhX hy]
  exact eq_sub_of_add_eq (sum_sdiff hsub)
namespace PublishedInputs
end PublishedInputs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def xaD {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (S:Finset α):ℝ:=
  (∏ p ∈ S,q p) * ∏ p ∈ P \ S,(1 - q p)
theorem xdJ {α:Type*} [DecidableEq α]
    {P S:Finset α} {q:α → ℝ} (hS:S ⊆ P)
    (hq : ∀ p ∈ P,0 ≤ q p ∧ q p ≤ 1) :
    0 ≤ xaD P q S:=by
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun p hp => (hq p (hS hp)).1)
  · exact Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hq p
      (Finset.mem_sdiff.mp hp).1).2)
theorem xfz {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) :
    ∑ S ∈ P.powerset,xaD P q S = 1:=by
  simp only [xaD]
  rw [← Finset.prod_add]
  simp
theorem xdK {α:Type*} [DecidableEq α]
    (P:Finset α) (q v:α → ℝ) :
    ∑ S ∈ P.powerset,xaD P q S*(∏ p ∈ S,v p) =
      ∏ p ∈ P,(1 - q p+q p*v p):=by
  calc
    _ = ∑ S ∈ P.powerset,
        (∏ p ∈ S,q p*v p) * ∏ p ∈ P \ S,(1 - q p):=by
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.prod_mul_distrib]
      unfold xaD
      ring
    _ = _:=by rw [← Finset.prod_add]; congr 1; ext p; ring
theorem xje {P:Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    {S T:Finset ℕ} (hS:S ⊆ P) (hT:T ⊆ P)
    (heq:(∏ p ∈ S,p) = ∏ p ∈ T,p):S = T:=by
  have hSF:=Nat.primeFactors_prod (fun p hp => hP p (hS hp))
  have hTF:=Nat.primeFactors_prod (fun p hp => hP p (hT hp))
  rw [← hSF,← hTF,heq]
noncomputable def xbM (P:Finset ℕ) (z:ℝ) (n:ℕ):ℝ:=
  ∑ S ∈ P.powerset,if (∏ p ∈ S,p) = n then
    xaD P (fun p => z/p) S else 0
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def xaZ {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    (a : ∀ i,Ω i → ℝ) (x : ∀ i,Ω i):ℝ:=∏ i,a i (x i)
theorem xdY {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    (a : ∀ i,Ω i → ℝ) (ha : ∀ i x,0 ≤ a i x) (x : ∀ i,Ω i) :
    0 ≤ xaZ a x:=
  Finset.prod_nonneg (fun i _ => ha i (x i))
theorem xdZ {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    [∀ i,Fintype (Ω i)] (a : ∀ i,Ω i → ℝ)
    (ha : ∀ i,∑ x,a i x = 1) : ∑ x,xaZ a x = 1:=by
  classical
  unfold xaZ
  rw [← Fintype.prod_sum]
  simp only [ha,Finset.prod_const_one]
noncomputable def xaW (q:ℝ) (b:Bool):ℝ:=if b then q else 1 - q
theorem xfv (q:ℝ) : ∑ b,xaW q b = 1:=by
  simp [xaW]
theorem xfu {q:ℝ} (hq:0 ≤ q ∧ q ≤ 1) (b:Bool) :
    0 ≤ xaW q b:=by
  cases b <;> simp only [xaW,Bool.false_eq_true,↓reduceIte]
  · exact sub_nonneg.mpr hq.2
  · exact hq.1
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def xbH {A B:Type*} [Fintype A]
    (a:A → ℝ) (f:A → B) (y:B):ℝ:=by
  classical
  exact ∑ x,if f x = y then a x else 0
theorem xhq {A B:Type*} [Fintype A] [Fintype B]
    (a:A → ℝ) (f:A → B) (F:B → ℂ) :
    (∑ y,(xbH a f y:ℂ)*F y) = ∑ x,(a x:ℂ)*F (f x):=by
  classical
  calc
    _ = ∑ y,∑ x,if f x = y then (a x:ℂ)*F y else 0:=by
      apply Finset.sum_congr rfl
      intro y _
      rw [xbH,Complex.ofReal_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp
    _ = ∑ x,∑ y,if f x = y then (a x:ℂ)*F y else 0:=Finset.sum_comm
    _ = _:=by
      apply Finset.sum_congr rfl
      intro x _
      simp
theorem xho {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A B:ι → Type*} [∀ i,Fintype (A i)] [∀ i,Fintype (B i)]
    (a : ∀ i,A i → ℝ) (f : ∀ i,A i → B i) (y : ∀ i,B i) :
    xaZ (fun i => xbH (a i) (f i)) y =
      xbH (xaZ a) (fun x i => f i (x i)) y:=by
  classical
  unfold xaZ xbH
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h:(fun i => f i (x i)) = y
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
theorem xhp {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A B:ι → Type*} [∀ i,Fintype (A i)] [∀ i,Fintype (B i)]
    (a : ∀ i,A i → ℝ) (f : ∀ i,A i → B i) (F:(∀ i,B i) → ℂ) :
    (∑ y,(xaZ (fun i => xbH (a i) (f i)) y:ℂ)*F y) =
      ∑ x,(xaZ a x:ℂ)*F (fun i => f i (x i)):=by
  simp_rw [xho]
  exact xhq _ _ _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xcH (Q:Finset ℕ) {N:ℕ} (hN:N ≠ 0)
    (hQ : ∀ q ∈ Q,N < q):(∑ q ∈ Q,1/(q:ℝ)^2) ≤ 1/(N:ℝ):=by
  let M:=max N (Q.sup id)
  have hsub:Q ⊆ Ioc N M:=by
    intro q hq
    exact mem_Ioc.mpr ⟨hQ q hq,(le_sup (f:=id) hq).trans (le_max_right _ _)⟩
  calc
    _ ≤ ∑ q ∈ Ioc N M,1/(q:ℝ)^2:=
      sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
    _ ≤ 1/(N:ℝ) - 1/(M:ℝ):=by
      simpa only [one_div] using (sum_Ioc_inv_sq_le_sub (α:=ℝ) hN (le_max_left _ _))
    _ ≤ _:=sub_le_self _ (by positivity)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xdp {x:ℝ} (hx:0 ≤ x) (hxhalf:x ≤ 1/2) :
    |Real.log (1 - x)+x| ≤ 2*x^2:=by
  have habs : |x| < 1:=by rw [abs_of_nonneg hx]; linarith
  have h:=Real.abs_log_sub_add_sum_range_le habs 1
  have hbase : |Real.log (1 - x)+x| ≤ x^2/(1 - x):=by
    simpa [abs_of_nonneg hx,add_comm] using h
  have hden:0 < 1 - x:=by linarith
  apply hbase.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith [sq_nonneg x,mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2*x by linarith)]
theorem xht {ι:Type*} (P:Finset ι) (x:ι → ℝ)
    (hx : ∀ i ∈ P,0 ≤ x i ∧ x i ≤ 1/2) :
    |Real.log (∏ i ∈ P,(1 - x i)) + ∑ i ∈ P,x i| ≤ 2 * ∑ i ∈ P,(x i)^2:=by
  rw [Real.log_prod (fun i hi => by linarith [(hx i hi).2]),← sum_add_distrib]
  calc
    _ ≤ ∑ i ∈ P,|Real.log (1 - x i)+x i|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ P,2*(x i)^2:=sum_le_sum fun i hi =>
      xdp (hx i hi).1 (hx i hi).2
    _ = _:=(mul_sum _ _ _).symm
theorem xjq (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) {N:ℕ} (hN:N ≠ 0)
    (hcut : ∀ p ∈ P,N < p) :
    |Real.log (∏ p ∈ P,(1 - z/(p:ℝ)))+z * ∑ p ∈ P,1/(p:ℝ)| ≤
      2*z^2/(N:ℝ):=by
  have hx (p:ℕ) (hp:p ∈ P):0 ≤ z/(p:ℝ) ∧ z/(p:ℝ) ≤ 1/2:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).pos
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hP p hp).two_le
    exact ⟨div_nonneg hz hp0.le,(div_le_iff₀ hp0).mpr (by linarith)⟩
  have h:=xht P (fun p => z/(p:ℝ)) hx
  have heq:(∑ p ∈ P,(z/(p:ℝ))^2) = z^2 * ∑ p ∈ P,1/(p:ℝ)^2:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    simp only [div_pow,mul_one_div]
  rw [heq] at h
  have hlin:(∑ p ∈ P,z/(p:ℝ)) = z * ∑ p ∈ P,1/(p:ℝ):=by
    simp only [mul_sum,mul_one_div]
  rw [hlin] at h
  calc
    _ ≤ 2*(z^2 * ∑ p ∈ P,1/(p:ℝ)^2):=h
    _ ≤ 2*(z^2*(1/(N:ℝ))):=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (xcH P hN hcut) (sq_nonneg z))
        (by norm_num)
    _ = _:=by ring
theorem xhS {ι:Type*} (P:Finset ι) (x:ι → ℝ)
    (hx : ∀ i ∈ P,0 ≤ x i ∧ x i ≤ 1/2) :
    (∏ i ∈ P,(1 - x i)⁻¹) ≤ Real.exp (2 * ∑ i ∈ P,x i):=by
  have hpoint (i:ι) (hi:i ∈ P):(1 - x i)⁻¹ ≤ Real.exp (2*x i):=by
    have hpos:0 < 1 - x i:=by linarith [(hx i hi).2]
    have herr:=xdp (hx i hi).1 (hx i hi).2
    have hlog:Real.log ((1 - x i)⁻¹) ≤ 2*x i:=by
      rw [Real.log_inv]
      have hmul:=mul_nonneg (hx i hi).1 (show 0 ≤ 1 - 2*x i by linarith [(hx i hi).2])
      nlinarith [(abs_le.mp herr).1]
    calc
      _ = Real.exp (Real.log ((1 - x i)⁻¹)):=(Real.exp_log (inv_pos.mpr hpos)).symm
      _ ≤ _:=Real.exp_le_exp.mpr hlog
  calc
    _ ≤ ∏ i ∈ P,Real.exp (2*x i):=Finset.prod_le_prod
      (fun i hi => inv_nonneg.mpr (by linarith [(hx i hi).2])) hpoint
    _ = Real.exp (∑ i ∈ P,2*x i):=(Real.exp_sum P (fun i => 2*x i)).symm
    _ = _:=by rw [← mul_sum]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xam (P:Finset ℕ) (z:ℝ):ℝ:=
  ∏ p ∈ P,(1 - z/(p:ℝ))
theorem xjp
    (hM:PublishedInputs.xaf) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ X Y:ℝ,2 ≤ X → X ≤ Y →
      |(∑ p ∈ xas Y X,1/(p:ℝ)) -
        (Real.log (Real.log Y) - Real.log (Real.log X))| ≤
        C/Real.log Y+C/Real.log X:=by
  obtain ⟨M,C,hC,hbound⟩:=hM
  refine ⟨C,hC,fun X Y hX hXY => ?_⟩
  have hY:2 ≤ Y:=hX.trans hXY
  have h₁ : |xbi X - Real.log (Real.log X) - M| ≤ C/Real.log X:=by
    simpa [xbi,xcC] using hbound X hX
  have h₂ : |xbi Y - Real.log (Real.log Y) - M| ≤ C/Real.log Y:=by
    simpa [xbi,xcC] using hbound Y hY
  rw [xhY (by linarith) hXY]
  calc
    _ = |(xbi Y - Real.log (Real.log Y) - M) -
        (xbi X - Real.log (Real.log X) - M)|:=by congr 1; ring
    _ ≤ |xbi Y - Real.log (Real.log Y) - M| +
        |xbi X - Real.log (Real.log X) - M|:=abs_sub _ _
    _ ≤ _:=add_le_add h₂ h₁
theorem xja
    (hM:PublishedInputs.xaf) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ (N:ℕ) (Y z:ℝ),2 ≤ N → (N:ℝ) ≤ Y →
      0 ≤ z → z ≤ 1 →
      |Real.log (xam (xas Y N) z) +
        z*Real.log (Real.log Y/Real.log N)| ≤
        2*z^2/(N:ℝ)+z*(C/Real.log Y+C/Real.log N):=by
  obtain ⟨C,hC,hinterval⟩:=xjp hM
  refine ⟨C,hC,fun N Y z hN hNY hz hz1 => ?_⟩
  have hNreal:(2:ℝ) ≤ N:=by exact_mod_cast hN
  have hlogN:0 < Real.log N:=Real.log_pos (by linarith)
  have hlogY:0 < Real.log Y:=Real.log_pos (by linarith)
  have hP : ∀ p ∈ xas Y (N:ℝ),p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hcut : ∀ p ∈ xas Y (N:ℝ),N < p:=by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2
  have h₁:=xjq (xas Y N) hP hz hz1
    (show N ≠ 0 by omega) hcut
  have h₂:=hinterval (N:ℝ) Y hNreal hNY
  have hlog:Real.log (Real.log Y/Real.log N) =
      Real.log (Real.log Y) - Real.log (Real.log N):=
    Real.log_div hlogY.ne' hlogN.ne'
  let S:=∑ p ∈ xas Y (N:ℝ),1/(p:ℝ)
  change |Real.log (xam (xas Y N) z)+z*Real.log (Real.log Y/Real.log N)| ≤ _
  calc
    _ = |(Real.log (xam (xas Y N) z)+z*S) +
        z*(Real.log (Real.log Y/Real.log N) - S)|:=by congr 1; ring
    _ ≤ |Real.log (xam (xas Y N) z)+z*S| +
        |z*(Real.log (Real.log Y/Real.log N) - S)|:=abs_add_le _ _
    _ ≤ 2*z^2/(N:ℝ)+z*(C/Real.log Y+C/Real.log N):=by
      apply add_le_add h₁
      rw [abs_mul,abs_of_nonneg hz,abs_sub_comm,hlog]
      exact mul_le_mul_of_nonneg_left h₂ hz
theorem xjb
    (hM:PublishedInputs.xaf)
    (N:ℕ → ℕ) (Y:ℕ → ℝ) (hN:Tendsto N atTop atTop)
    (hY:Tendsto Y atTop atTop) (hNY : ∀ᶠ B in atTop,(N B:ℝ) ≤ Y B)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) :
    Tendsto (fun B => xam (xas (Y B) (N B)) z *
      (Real.log (Y B)/Real.log (N B))^z) atTop (𝓝 1):=by
  obtain ⟨C,_,hbound⟩:=xja hM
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
  let E:=fun B => Real.log (xam (xas (Y B) (N B)) z) +
    z*Real.log (Real.log (Y B)/Real.log (N B))
  have hE:Tendsto E atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
    filter_upwards [hN.eventually (eventually_ge_atTop 2),hNY] with B hNB hNYB
    simpa [E,Real.norm_eq_abs] using hbound (N B) (Y B) z hNB hNYB hz hz1
  have hexp:=Real.continuous_exp.continuousAt.tendsto.comp hE
  have heq:(fun B => Real.exp (E B)) =ᶠ[atTop]
      (fun B => xam (xas (Y B) (N B)) z *
        (Real.log (Y B)/Real.log (N B))^z):=by
    filter_upwards [hN.eventually (eventually_ge_atTop 2),hNY] with B hNB hNYB
    have hN2:(2:ℝ) ≤ N B:=by exact_mod_cast hNB
    have hlogN:0 < Real.log (N B):=Real.log_pos (by linarith)
    have hlogY:0 < Real.log (Y B):=Real.log_pos (by linarith)
    have hprod:0 < xam (xas (Y B) (N B)) z:=by
      apply prod_pos
      intro p hp
      have hprime:=(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
      have hp0:(0:ℝ) < p:=by exact_mod_cast hprime.pos
      have hp2:(2:ℝ) ≤ p:=by exact_mod_cast hprime.two_le
      have hfrac:z/(p:ℝ) < 1:=(div_lt_one hp0).mpr (by linarith)
      linarith
    dsimp [E]
    rw [Real.exp_add,Real.exp_log hprod,
      Real.rpow_def_of_pos (div_pos hlogY hlogN)]
    congr 1
    congr 1
    ring
  simpa using hexp.congr' heq
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbk (P:Finset ℕ) (q:ℕ → ℝ) (S:Finset ℕ):ℝ:=
  (∏ p ∈ P,(1 - q p)) * ∏ p ∈ S,q p
theorem xfe {P S:Finset ℕ} (q:ℕ → ℝ) (hS:S ⊆ P) :
    xbk P q S = xaD P q S * ∏ p ∈ S,(1 - q p):=by
  unfold xbk xaD
  rw [← prod_sdiff hS (f:=fun p => 1 - q p)]
  ring
theorem xlL {P S:Finset ℕ} {q:ℕ → ℝ} (hS:S ⊆ P)
    (hq : ∀ p ∈ P,0 ≤ q p ∧ q p ≤ 1) :
    xbk P q S ≤ xaD P q S:=by
  rw [xfe q hS]
  have hp:(∏ p ∈ S,(1 - q p)) ≤ 1:=prod_le_one
    (fun p hp => sub_nonneg.mpr (hq p (hS hp)).2)
    (fun p hp => by linarith [(hq p (hS hp)).1])
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (xdJ hS hq)
theorem xlM (P:Finset ℕ) (q:ℕ → ℝ) :
    (∑ S ∈ P.powerset,xbk P q S) = ∏ p ∈ P,(1 - (q p)^2):=by
  calc
    _ = ∑ S ∈ P.powerset,xaD P q S * ∏ p ∈ S,(1 - q p):=by
      apply sum_congr rfl
      intro S hS
      exact xfe q (mem_powerset.mp hS)
    _ = ∏ p ∈ P,(1 - q p+q p*(1 - q p)):=xdK P q _
    _ = _:=prod_congr rfl (fun p _ => by ring)
theorem xix (P:Finset ℕ) {f:ℕ → ℝ}
    (hf : ∀ p ∈ P,0 ≤ f p ∧ f p ≤ 1) :
    1 - ∏ p ∈ P,(1 - f p) ≤ ∑ p ∈ P,f p:=by
  rw [prod_one_sub_ordered,sub_sub_cancel]
  apply sum_le_sum
  intro p hp
  have hprod:(∏ q ∈ P with q < p,(1 - f q)) ≤ 1:=prod_le_one
    (fun q hq => sub_nonneg.mpr (hf q (mem_filter.mp hq).1).2)
    (fun q hq => by linarith [(hf q (mem_filter.mp hq).1).1])
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod (hf p hp).1
open Classical in
theorem xlJ (P:Finset ℕ) (q:ℕ → ℝ)
    (hq : ∀ p ∈ P,0 ≤ q p ∧ q p ≤ 1) (E:Finset ℕ → Prop) :
    |(∑ S ∈ P.powerset,if E S then xaD P q S else 0) -
      (∑ S ∈ P.powerset,if E S then xbk P q S else 0)| ≤
      ∑ p ∈ P,(q p)^2:=by
  have hδ (S:Finset ℕ) (hS:S ∈ P.powerset) :
      0 ≤ xaD P q S - xbk P q S:=
    sub_nonneg.mpr (xlL (mem_powerset.mp hS) hq)
  calc
    _ = |∑ S ∈ P.powerset,if E S then
        xaD P q S - xbk P q S else 0|:=by
      congr 1
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro S _
      split_ifs <;> ring
    _ = ∑ S ∈ P.powerset,if E S then
        xaD P q S - xbk P q S else 0:=
      abs_of_nonneg (sum_nonneg (fun S hS => by split_ifs <;> first | exact hδ S hS | rfl))
    _ ≤ ∑ S ∈ P.powerset,(xaD P q S - xbk P q S):=by
      apply sum_le_sum
      intro S hS
      split_ifs <;> first | exact le_refl _ | exact hδ S hS
    _ = 1 - ∏ p ∈ P,(1 - (q p)^2):=by
      rw [sum_sub_distrib,xfz,xlM]
    _ ≤ _:=xix P (fun p hp => ⟨sq_nonneg _,by nlinarith [(hq p hp).1,(hq p hp).2]⟩)
open Classical in
theorem xjo (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    {N:ℕ} (hN:N ≠ 0) (hcut : ∀ p ∈ P,N < p)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) (E:Finset ℕ → Prop) :
    |(∑ S ∈ P.powerset,if E S then xaD P (fun p => z/p) S else 0) -
      (∑ S ∈ P.powerset,if E S then xbk P (fun p => z/p) S else 0)| ≤
      z^2/(N:ℝ):=by
  have hq : ∀ p ∈ P,0 ≤ z/(p:ℝ) ∧ z/(p:ℝ) ≤ 1:=by
    intro p hp
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).pos
    have hp1:(1:ℝ) ≤ p:=by exact_mod_cast (hP p hp).one_le
    exact ⟨div_nonneg hz hp0.le,(div_le_one hp0).mpr (hz1.trans hp1)⟩
  calc
    _ ≤ ∑ p ∈ P,(z/(p:ℝ))^2:=xlJ P _ hq E
    _ = z^2 * ∑ p ∈ P,1/(p:ℝ)^2:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ z^2*(1/(N:ℝ)):=
      mul_le_mul_of_nonneg_left (xcH P hN hcut) (sq_nonneg z)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset ArithmeticFunction
theorem xji (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
    Squarefree (∏ p ∈ S,p):=by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
  · exact fun p hp => (hS p hp).squarefree
theorem xjd (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
    cardFactors (∏ p ∈ S,p) = S.card:=by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
      have hpprime:=hS p (mem_insert_self p S)
      have hrest : ∀ q ∈ S,q.Prime:=fun q hq => hS q (mem_insert_of_mem hq)
      rw [prod_insert hp,cardFactors_mul hpprime.ne_zero
        (prod_ne_zero_iff.mpr (fun q hq => (hrest q hq).ne_zero)),
        cardFactors_apply_prime hpprime,ih hrest,card_insert_of_notMem hp]
      omega
theorem xlK {P S E:Finset ℕ} (z:ℝ)
    (hP : ∀ p ∈ P,p.Prime) (hS:S ⊆ P) (hE:Disjoint S E) :
    xbk P (fun p => z/p) S =
      xam P z*xaz E z (∏ p ∈ S,p)/(∏ p ∈ S,p:ℕ):=by
  have hSP : ∀ p ∈ S,p.Prime:=fun p hp => hP p (hS hp)
  have hrough:xaz E z (∏ p ∈ S,p) = z^S.card:=by
    simp only [xaz,ArithmeticFunction.coe_mk,Nat.primeFactors_prod hSP,
      hE,if_pos,xaG,xji S hSP,
      xjd S hSP]
  rw [hrough]
  simp only [xbk,xam,prod_div_distrib,prod_const,Nat.cast_prod]
  ring
noncomputable def xci (P:Finset ℕ) (z:ℝ) (n:ℕ):ℝ:=
  ∑ S ∈ P.powerset,if (∏ p ∈ S,p) = n then
    xbk P (fun p => z/p) S else 0
theorem xlF {P S:Finset ℕ} (z:ℝ)
    (hP : ∀ p ∈ P,p.Prime) (hS:S ⊆ P) :
    xci P z (∏ p ∈ S,p) = xbk P (fun p => z/p) S:=by
  classical
  unfold xci
  rw [sum_eq_single S]
  · simp
  · intro T hT hTS
    have hne:(∏ p ∈ T,p) ≠ ∏ p ∈ S,p:=
      fun heq => hTS (xje hP (mem_powerset.mp hT) hS heq)
    simp [hne]
  · intro hn
    exact False.elim (hn (mem_powerset.mpr hS))
theorem xlG {P:Finset ℕ} (z:ℝ) (n:ℕ)
    (hn:n ∉ P.powerset.image (fun S => ∏ p ∈ S,p)) :
    xci P z n = 0:=by
  classical
  apply sum_eq_zero
  intro S hS
  have hne:(∏ p ∈ S,p) ≠ n:=fun heq => hn (mem_image.mpr ⟨S,hS,heq⟩)
  simp [hne]
theorem xlH {U:ℝ} {N n:ℕ}
    (hnU:(n:ℝ) ≤ U) (z:ℝ) :
    xci (xas U N) z n =
      xam (xas U N) z*xaz (Nat.primesLE N) z n/n:=by
  classical
  let P:=xas U N
  have hP : ∀ p ∈ P,p.Prime:=fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  by_cases hn:n ∈ P.powerset.image (fun S => ∏ p ∈ S,p)
  · obtain ⟨S,hSP,hSn⟩:=mem_image.mp hn
    have hS:S ⊆ P:=mem_powerset.mp hSP
    have hd:Disjoint S (Nat.primesLE N):=by
      apply disjoint_left.mpr
      intro p hp hsmall
      have hgt:(N:ℝ) < p:=(mem_filter.mp (hS hp)).2
      have hle:p ≤ N:=(Nat.mem_primesLE.mp hsmall).1
      exact (not_lt_of_ge (by exact_mod_cast hle)) hgt
    rw [← hSn,xlF z hP hS]
    exact xlK z hP hS hd
  · rw [xlG z n hn]
    by_cases hd:Disjoint n.primeFactors (Nat.primesLE N)
    · by_cases hsq:Squarefree n
      · have hsub:n.primeFactors ⊆ P:=by
          intro p hp
          have hpprime:=Nat.prime_of_mem_primeFactors hp
          have hpn:p ≤ n:=Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)
          have hpU:(p:ℝ) ≤ U:=(by exact_mod_cast hpn:(p:ℝ) ≤ n).trans hnU
          have hpN:N < p:=by
            by_contra hnot
            exact disjoint_left.mp hd hp (Nat.mem_primesLE.mpr ⟨by omega,hpprime⟩)
          exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpU,hpprime⟩,by exact_mod_cast hpN⟩
        exact False.elim (hn (mem_image.mpr ⟨n.primeFactors,mem_powerset.mpr hsub,
          Nat.prod_primeFactors_of_squarefree hsq⟩))
      · simp [xaz,hd,xaG,hsq]
    · simp [xaz,hd]
open Classical in
theorem xey (P:Finset ℕ) (z:ℝ) (K:Finset ℕ) :
    (∑ n ∈ K,xbM P z n) =
      ∑ S ∈ P.powerset,if (∏ p ∈ S,p) ∈ K then xaD P (fun p => z/p) S else 0:=by
  unfold xbM
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  simp only [eq_comm (a:=∏ p ∈ S,p)]
  simp
open Classical in
theorem xlI (P:Finset ℕ) (z:ℝ) (K:Finset ℕ) :
    (∑ n ∈ K,xci P z n) =
      ∑ S ∈ P.powerset,if (∏ p ∈ S,p) ∈ K then xbk P (fun p => z/p) S else 0:=by
  unfold xci
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  simp only [eq_comm (a:=∏ p ∈ S,p)]
  simp
theorem xjc {U:ℝ} {N:ℕ} (hN:N ≠ 0)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) (K:Finset ℕ)
    (hK : ∀ n ∈ K,(n:ℝ) ≤ U) :
    |(∑ n ∈ K,xbM (xas U N) z n) -
      xam (xas U N) z *
        ∑ n ∈ K,xaz (Nat.primesLE N) z n/n| ≤ z^2/(N:ℝ):=by
  have heq:xam (xas U N) z *
      (∑ n ∈ K,xaz (Nat.primesLE N) z n/n) =
      ∑ n ∈ K,xci (xas U N) z n:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    rw [xlH (hK n hn) z]
    ring
  classical
  have hP : ∀ p ∈ xas U (N:ℝ),p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hcut : ∀ p ∈ xas U (N:ℝ),N < p:=by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2
  have h:=xjo (xas U (N:ℝ)) hP hN hcut hz hz1
    (fun S:Finset ℕ => (∏ p ∈ S,p) ∈ K)
  rw [heq,xey,xlI]
  convert! h using 1
  congr 1
  congr 1 <;> apply sum_congr rfl <;> intro S _ <;> split_ifs <;> rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xbe (z:ℝ) (p:ℕ):ℝ:=
  (1+z/(p:ℝ))*(1 - 1/(p:ℝ))^z
noncomputable def xbx (z:ℝ) (n:ℕ):ℝ:=
  if n.Prime then xbe z n else 1
theorem xif {x:ℝ} (hx:0 ≤ x) (hxhalf:x ≤ 1/2) :
    |Real.log (1+x) - x| ≤ 2*x^2:=by
  have h:=Real.abs_log_sub_add_sum_range_le
    (show |-x| < 1 by rw [abs_neg,abs_of_nonneg hx]; linarith) 1
  have hbase : |Real.log (1+x) - x| ≤ x^2/(1 - x):=by
    simpa [abs_neg,abs_of_nonneg hx,sub_neg_eq_add,sub_eq_add_neg,add_comm] using h
  apply hbase.trans
  apply (div_le_iff₀ (show 0 < 1 - x by linarith)).mpr
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2*x by linarith)]
theorem xlg {z:ℝ} (hz:0 ≤ z) {p:ℕ} (hp:p.Prime) :
    0 < xbe z p:=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
  have hp1:(1:ℝ) < p:=by exact_mod_cast hp.one_lt
  apply mul_pos
  · have h:=div_nonneg hz hp0.le
    linarith
  · apply Real.rpow_pos_of_pos
    have h:=(div_lt_one hp0).mpr hp1
    linarith
theorem xlf {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1)
    {p:ℕ} (hp:p.Prime) :
    |Real.log (xbe z p)| ≤ 4/(p:ℝ)^2:=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
  have hp1:(1:ℝ) < p:=by exact_mod_cast hp.one_lt
  have hp2:(2:ℝ) ≤ p:=by exact_mod_cast hp.two_le
  have hsub:0 < 1 - 1/(p:ℝ):=by
    have h:=(div_lt_one hp0).mpr hp1
    linarith
  have hadd:0 < 1+z/(p:ℝ):=by positivity
  have hfrac:z/(p:ℝ) ≤ 1/2:=(div_le_iff₀ hp0).mpr (by linarith)
  have hrec:1/(p:ℝ) ≤ 1/2:=(div_le_iff₀ hp0).mpr (by linarith)
  have h₁:=xif (div_nonneg hz hp0.le) hfrac
  have h₂:=xdp (by positivity:(0:ℝ) ≤ 1/p) hrec
  have heq:Real.log (xbe z p) =
      (Real.log (1+z/(p:ℝ)) - z/p)+z *
        (Real.log (1 - 1/(p:ℝ))+1/p):=by
    rw [xbe,Real.log_mul hadd.ne' (Real.rpow_pos_of_pos hsub z).ne',
      Real.log_rpow hsub]
    ring
  rw [heq]
  calc
    _ ≤ |Real.log (1+z/(p:ℝ)) - z/p| +
        |z*(Real.log (1 - 1/(p:ℝ))+1/p)|:=abs_add_le _ _
    _ ≤ 2*(z/(p:ℝ))^2+z*(2*(1/(p:ℝ))^2):=by
      rw [abs_mul,abs_of_nonneg hz]
      exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hz)
    _ ≤ 4/(p:ℝ)^2:=by
      have hzsq:z^2 ≤ 1:=by nlinarith
      field_simp
      nlinarith
theorem xew {z:ℝ} (hz:0 ≤ z) (n:ℕ) :
    0 < xbx z n:=by
  by_cases hn:n.Prime
  · simpa only [xbx,if_pos hn] using xlg hz hn
  · simp [xbx,hn]
theorem xev {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) :
    Summable (fun n => Real.log (xbx z n)):=by
  have hsum:=(Real.summable_one_div_nat_pow.mpr (by norm_num:1 < (2:ℕ))).mul_left 4
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hsum
  intro n
  rw [Real.norm_eq_abs]
  by_cases hn:n.Prime
  · simpa only [xbx,if_pos hn,mul_one_div] using xlf hz hz1 hn
  · simp [xbx,hn]
theorem xiW {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) :
    Multipliable (xbx z):=
  Real.multipliable_of_summable_log (xew hz) (xev hz hz1)
theorem xlj {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) :
    0 < ∏' n:ℕ,xbx z n:=by
  rw [← Real.rexp_tsum_eq_tprod (xew hz) (xev hz hz1)]
  exact Real.exp_pos _
theorem xeV (z:ℝ) :
    (∏' n:ℕ,xbx z n) =
      ∏' p : {p:ℕ // p.Prime},xbe z p:=by
  calc
    _ = ∏' n:ℕ,({p:ℕ | p.Prime}.mulIndicator (xbe z)) n:=by
      apply tprod_congr
      intro n
      by_cases hn:n.Prime <;> simp [xbx,Set.mulIndicator,hn]
    _ = _:=(tprod_subtype {p:ℕ | p.Prime} (xbe z)).symm
theorem xlh (z:ℝ) (N:ℕ) :
    (∏ n ∈ range (N+1),xbx z n) =
      ∏ p ∈ Nat.primesLE N,xbe z p:=by
  have hset:(range (N+1)).filter Nat.Prime = Nat.primesLE N:=by
    ext p
    simp only [mem_filter,mem_range,Nat.mem_primesLE]
    constructor
    · rintro ⟨hpN,hp⟩
      exact ⟨by omega,hp⟩
    · rintro ⟨hpN,hp⟩
      exact ⟨by omega,hp⟩
  simp only [xbx]
  rw [← prod_filter,hset]
theorem xli {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) :
    Tendsto (fun N => ∏ p ∈ Nat.primesLE N,xbe z p)
      atTop (𝓝 (∏' p : {p:ℕ // p.Prime},xbe z p)):=by
  have h:=(xiW hz hz1).tendsto_prod_tprod_nat.comp
    (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,xlh,xeV] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem Zad {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) (n:ℕ) :
    |xaG z n| ≤ 1:=by
  unfold xaG
  simp only [ArithmeticFunction.coe_mk]
  split_ifs
  · rw [abs_of_nonneg (pow_nonneg hz _)]
    exact pow_le_one₀ hz hz1
  · norm_num
theorem xll {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) (N:ℕ) :
    |∑ n ∈ Ioc 0 N,xaG z n| ≤ N:=by
  calc
    _ ≤ ∑ n ∈ Ioc 0 N,|xaG z n|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Ioc 0 N,(1:ℝ):=sum_le_sum fun n _ => Zad hz hz1 n
    _ = _:=by simp
noncomputable def xbP (E:Finset ℕ) (z:ℝ) (N V:ℕ):ℝ:=
  ∑ v ∈ Ioc V N,xad E z v *
    ∑ m ∈ Ioc 0 (N/v),xaG z m
theorem xjU (E:Finset ℕ) {z:ℝ}
    (hz:0 ≤ z) (hz1:z ≤ 1) (N V:ℕ) :
    |xbP E z N V| ≤
      (N:ℝ) * ∑ v ∈ Ioc V N,|xad E z v| / (v:ℝ):=by
  unfold xbP
  calc
    _ ≤ ∑ v ∈ Ioc V N,|xad E z v *
        ∑ m ∈ Ioc 0 (N/v),xaG z m|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ Ioc V N,(N:ℝ)*(|xad E z v| / v):=by
      apply sum_le_sum
      intro v hv
      have hvpos:0 < v:=(mem_Ioc.mp hv).1.trans_le' (Nat.zero_le V)
      have hvpos' : (0:ℝ) < v:=by exact_mod_cast hvpos
      have hfloor:((N/v:ℕ):ℝ) ≤ (N:ℝ)/v:=by
        apply (le_div_iff₀ hvpos').mpr
        exact_mod_cast Nat.div_mul_le_self N v
      rw [abs_mul]
      calc
        _ ≤ |xad E z v| * ((N/v:ℕ):ℝ):=
          mul_le_mul_of_nonneg_left (xll hz hz1 _) (abs_nonneg _)
        _ ≤ |xad E z v| * ((N:ℝ)/v):=
          mul_le_mul_of_nonneg_left hfloor (abs_nonneg _)
        _ = _:=by ring
    _ = _:=(mul_sum _ _ _).symm
theorem xeg {ι:Type*} (s:Finset ι) (v a:ι → ℝ)
    {V ε:ℝ} (hV:0 < V) (hε:0 ≤ ε)
    (hv : ∀ i ∈ s,V ≤ v i) (ha : ∀ i ∈ s,0 ≤ a i) :
    (∑ i ∈ s,a i/v i) ≤
      (∑ i ∈ s,a i/(v i)^(1 - ε))/V^ε:=by
  have hVpow:0 < V^ε:=Real.rpow_pos_of_pos hV _
  apply (le_div_iff₀ hVpow).mpr
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have hvi:0 < v i:=hV.trans_le (hv i hi)
  have hpow:V^ε ≤ (v i)^ε:=Real.rpow_le_rpow hV.le (hv i hi) hε
  calc
    a i/v i*V^ε ≤ a i/v i*(v i)^ε:=
      mul_le_mul_of_nonneg_left hpow (div_nonneg (ha i hi) hvi.le)
    _ = a i/(v i)^(1 - ε):=by
      rw [Real.rpow_sub hvi,Real.rpow_one]
      field_simp
theorem xjV (E:Finset ℕ) {z ε:ℝ}
    (hz:0 ≤ z) (hz1:z ≤ 1) (hε:0 ≤ ε) (N V:ℕ) (hV:0 < V) :
    |xbP E z N V| ≤
      ((N:ℝ)/(V:ℝ)^ε) *
        ∑ v ∈ Ioc V N,|xad E z v| / (v:ℝ)^(1 - ε):=by
  have hV' : (0:ℝ) < V:=by exact_mod_cast hV
  have h:=xeg (Ioc V N) (fun v:ℕ => (v:ℝ))
    (fun v => |xad E z v|) hV' hε
    (fun v hv => by exact_mod_cast (mem_Ioc.mp hv).1.le)
    (fun _ _ => abs_nonneg _)
  calc
    _ ≤ (N:ℝ) * ∑ v ∈ Ioc V N,|xad E z v| / (v:ℝ):=
      xjU E hz hz1 N V
    _ ≤ (N:ℝ)*((∑ v ∈ Ioc V N,|xad E z v| /
        (v:ℝ)^(1 - ε))/(V:ℝ)^ε):=
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xaL (E:Finset ℕ) (z s:ℝ) (n:ℕ):ℝ:=
  xad E z n/(n:ℝ)^s
@[simp] theorem xlc (E:Finset ℕ) (z s:ℝ) :
    xaL E z s 1 = 1:=by
  simp [xaL]
theorem xlb (E:Finset ℕ) (z s:ℝ) {m n:ℕ}
    (hmn:m.Coprime n) :
    xaL E z s (m*n) =
      xaL E z s m*xaL E z s n:=by
  simp only [xaL,(xeQ E z).map_mul_of_coprime hmn,
    Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring
theorem xeS (E:Finset ℕ) (z s:ℝ) {p:ℕ}
    (hp:p.Prime) (k:ℕ) :
    xaL E z s (p^k) =
      (if p ∈ E then -z/(p:ℝ)^s else 0)^k:=by
  by_cases hk:k = 0
  · simp [hk]
  simp only [xaL,xda E z hp hk,Nat.cast_pow,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg p),mul_comm (k:ℝ) s,
    Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  split_ifs <;> simp [div_pow,hk]
theorem xeT (E:Finset ℕ) {z s:ℝ}
    (hz : |z| < 1) (hs:0 ≤ s) {p:ℕ} (hp:p.Prime) :
    ‖(if p ∈ E then -z/(p:ℝ)^s else 0)‖ < 1:=by
  by_cases hpE:p ∈ E
  · have hp1:(1:ℝ) ≤ p:=by exact_mod_cast hp.one_lt.le
    have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
    have hpow:(1:ℝ) ≤ (p:ℝ)^s:=Real.one_le_rpow hp1 hs
    simp only [hpE,if_pos,Real.norm_eq_abs,abs_div,abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos hp0 s)]
    exact (div_lt_one (Real.rpow_pos_of_pos hp0 s)).mpr (hz.trans_le hpow)
  · simp [hpE]
theorem xld (E:Finset ℕ) (z s:ℝ) :
    Function.support (xaL E z s) ⊆ Nat.factoredNumbers E:=by
  intro n hn
  rw [Function.mem_support] at hn
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
  have hn0:n ≠ 0:=by
    intro h
    subst n
    simp [xaL] at hn
  refine ⟨hn0,?_⟩
  by_contra h
  simp [xaL,xad,hn0,h] at hn
theorem xeP (E:Finset ℕ) {z s:ℝ}
    (hz : |z| < 1) (hs:0 ≤ s) :
    Summable (fun n => ‖xaL E z s n‖) ∧
      HasSum (xaL E z s)
        (∏ p ∈ E with p.Prime,(1+z/(p:ℝ)^s)⁻¹):=by
  have hlocal : ∀ {p:ℕ},p.Prime →
      Summable (fun k => ‖xaL E z s (p^k)‖):=by
    intro p hp
    simp_rw [xeS E z s hp]
    exact summable_norm_geometric_of_norm_lt_one
      (xeT E hz hs hp)
  obtain ⟨hnorm,hsum⟩:=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      (xlc E z s) (xlb E z s) hlocal E
  have hsupport:=xld E z s
  have habs_support:Function.support (fun n => ‖xaL E z s n‖) ⊆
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
  simp_rw [xeS E z s hprime]
  rw [(hasSum_geometric_of_norm_lt_one
    (xeT E hz hs hprime)).tsum_eq]
  simp [mem_of_mem_filter p hp,sub_eq_add_neg,neg_div]
theorem xkZ (E:Finset ℕ) {z:ℝ} (hz : |z| < 1) :
    HasSum (fun n => xad E z n/(n:ℝ))
      (∏ p ∈ E with p.Prime,(1+z/(p:ℝ))⁻¹):=by
  have h:=(xeP E hz (by norm_num:(0:ℝ) ≤ 1)).2
  have hf:xaL E z 1 = fun n => xad E z n/(n:ℝ):=by
    funext n
    simp [xaL]
  rw [hf] at h
  simpa using h
theorem xla (E:Finset ℕ) {z:ℝ} (hz:0 ≤ z)
    (s:ℝ) (n:ℕ) :
    |xaL E z s n| = xaL E (-z) s n:=by
  simp only [xaL,abs_div,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s),
    xad,ArithmeticFunction.coe_mk]
  split_ifs <;> simp [abs_pow,abs_neg,abs_of_nonneg hz]
theorem xdy (E:Finset ℕ) {z s:ℝ}
    (hz:0 ≤ z) (hz1:z < 1) (hs:0 ≤ s) :
    HasSum (fun n => |xad E z n| / (n:ℝ)^s)
      (∏ p ∈ E with p.Prime,(1 - z/(p:ℝ)^s)⁻¹):=by
  have hz' : |-z| < 1:=by simpa [abs_of_nonneg hz] using hz1
  have h:=(xeP E hz' hs).2
  have hf:xaL E (-z) s =
      fun n => |xad E z n| / (n:ℝ)^s:=by
    funext n
    rw [← xla E hz]
    simp [xaL,abs_div,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s)]
  rw [hf] at h
  simpa [neg_div,sub_eq_add_neg] using h
theorem xkX (E S:Finset ℕ) {z s:ℝ}
    (hz:0 ≤ z) (hzhalf:z ≤ 1/2) (hs:0 ≤ s) :
    (∑ n ∈ S,|xad E z n| / (n:ℝ)^s) ≤
      Real.exp (2*z * ∑ p ∈ E with p.Prime,1/(p:ℝ)^s):=by
  have hsum:=xdy E hz (by linarith) hs
  calc
    _ ≤ ∏ p ∈ E with p.Prime,(1 - z/(p:ℝ)^s)⁻¹:=by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum S (fun n _ =>
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) s))
    _ ≤ Real.exp (2 * ∑ p ∈ E with p.Prime,z/(p:ℝ)^s):=by
      apply xhS
      intro p hp
      have hp1:(1:ℝ) ≤ p:=by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
      have hpow:=Real.one_le_rpow hp1 hs
      refine ⟨div_nonneg hz (by positivity),?_⟩
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    _ = _:=by
      congr 1
      simp only [div_eq_mul_inv,one_mul,← mul_sum]
      ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Asymptotics
open scoped Topology
def xab (B:ℕ):ℕ:=B^1000
noncomputable def xbt (B:ℕ):ℝ:=Real.exp (4*(B:ℝ))
noncomputable def xax (B:ℕ):ℝ:=
  (B:ℝ)/(1000*Real.log B)
noncomputable def xaa (B:ℕ):Finset ℕ:=
  xas (xbt B) (xab B)
theorem xbJ:Tendsto xab atTop atTop:=
  tendsto_pow_atTop (by norm_num:(1000:ℕ) ≠ 0)
theorem xfm:Tendsto xbt atTop atTop:=
  Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:(0:ℝ) < 4))
theorem xfj :
    ∀ᶠ B in atTop,(xab B:ℝ) ≤ xbt B:=by
  have h:=(isLittleO_pow_exp_pos_mul_atTop 1000 (by norm_num:(0:ℝ) < 4)).def
    (by norm_num:(0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with B hB
  have hpow:(0:ℝ) ≤ (B:ℝ)^1000:=pow_nonneg (Nat.cast_nonneg B) _
  simpa only [Real.norm_eq_abs,abs_of_nonneg hpow,
    abs_of_pos (Real.exp_pos _),one_mul,xab,xbt,
    Nat.cast_pow] using hB
theorem xdd {B:ℕ} (hB:1 < B):0 < xax B:=by
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  exact div_pos (by linarith) (mul_pos (by norm_num) (Real.log_pos hBreal))
theorem xfp (B:ℕ) :
    Real.log (xbt B)/Real.log (xab B) =
      4*xax B:=by
  simp only [xbt,Real.log_exp,xab,Nat.cast_pow,
    Real.log_pow,xax]
  ring
theorem xde
    (hM:PublishedInputs.xaf)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) :
    Tendsto (fun B => xam (xaa B) z *
      xax B^z) atTop (𝓝 ((4:ℝ)^(-z))):=by
  have h:=xjb hM xab xbt
    xbJ xfm xfj hz hz1
  simp_rw [xfp] at h
  have hdiv:=h.div_const ((4:ℝ)^z)
  have heq:(fun B => xam (xas (xbt B)
      (xab B)) z*(4*xax B)^z/(4:ℝ)^z)
      =ᶠ[atTop] (fun B => xam (xaa B) z*xax B^z):=by
    filter_upwards [eventually_gt_atTop 1] with B hB
    rw [Real.mul_rpow (by norm_num:(0:ℝ) ≤ 4) (xdd hB).le]
    change _ = xam (xas (xbt B) (xab B)) z*_
    have hfour:(4:ℝ)^z ≠ 0:=(Real.rpow_pos_of_pos (by norm_num) z).ne'
    field_simp
  simpa [Real.rpow_neg (by norm_num:(0:ℝ) ≤ 4)] using hdiv.congr' heq
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xkD {p P:ℝ} (hp:0 < p) (hpP:p ≤ P)
    (hlog:0 < Real.log P) :
    1/p^(1 - 1/Real.log P) ≤ Real.exp 1/p:=by
  have hpow:p^(1/Real.log P) ≤ Real.exp 1:=by
    rw [Real.rpow_def_of_pos hp]
    apply Real.exp_le_exp.mpr
    have hle:Real.log p ≤ Real.log P:=Real.log_le_log hp hpP
    simpa only [mul_one_div] using (div_le_one hlog).mpr hle
  rw [Real.rpow_sub hp,Real.rpow_one]
  simpa only [one_div_div] using div_le_div_of_nonneg_right hpow hp.le
theorem xkC (P:ℕ) (hlog:0 < Real.log P) :
    (∑ p ∈ Nat.primesLE P,1/(p:ℝ)^(1 - 1/Real.log P)) ≤
      Real.exp 1*xbi P:=by
  simp only [xbi,Nat.floor_natCast,mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpP,hprime⟩:=Nat.mem_primesLE.mp hp
  simpa only [mul_one_div] using xkD
    (by exact_mod_cast hprime.pos) (by exact_mod_cast hpP) hlog
theorem xdb
    (hM:PublishedInputs.xaf) :
    ∃ A:ℝ,0 < A ∧ ∀ (P:ℕ) (S:Finset ℕ) (z:ℝ),
      2 ≤ P → 1 ≤ Real.log P → 0 ≤ z → z ≤ 1/2 →
      (∑ n ∈ S,|xad (Nat.primesLE P) z n| /
        (n:ℝ)^(1 - 1/Real.log P)) ≤
        A*(Real.log P)^(Real.exp 1):=by
  obtain ⟨M,C,hC,hbound⟩:=hM
  refine ⟨Real.exp (Real.exp 1*(|M| + C)),Real.exp_pos _,?_⟩
  intro P S z hP hlog hz hzhalf
  have hlogpos:0 < Real.log P:=by linarith
  have hshift:0 ≤ 1 - 1/Real.log P:=by
    have h:=(div_le_one hlogpos).mpr hlog
    linarith
  have hMertens:xbi P ≤ Real.log (Real.log P) + |M| + C:=by
    have h:=(abs_le.mp (hbound P (by exact_mod_cast hP))).2
    have hCdiv:C/Real.log P ≤ C:=(div_le_iff₀ hlogpos).mpr (by nlinarith)
    have hMabs:=le_abs_self M
    simp only [← xcC] at h
    change xbi P - Real.log (Real.log P) - M ≤ C/Real.log P at h
    linarith
  have hprime:(Nat.primesLE P).filter Nat.Prime = Nat.primesLE P:=
    filter_true_of_mem (fun p hp => (Nat.mem_primesLE.mp hp).2)
  calc
    _ ≤ Real.exp (2*z * ∑ p ∈ Nat.primesLE P,
        1/(p:ℝ)^(1 - 1/Real.log P)):=by
      simpa only [hprime] using xkX
        (Nat.primesLE P) S hz hzhalf hshift
    _ ≤ Real.exp (∑ p ∈ Nat.primesLE P,1/(p:ℝ)^(1 - 1/Real.log P)):=by
      apply Real.exp_le_exp.mpr
      have hsum:0 ≤ ∑ p ∈ Nat.primesLE P,1/(p:ℝ)^(1 - 1/Real.log P):=
        sum_nonneg (fun p _ => by positivity)
      nlinarith
    _ ≤ Real.exp (Real.exp 1*xbi P):=
      Real.exp_le_exp.mpr (xkC P hlogpos)
    _ ≤ Real.exp (Real.exp 1*(Real.log (Real.log P) + |M| + C)):=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hMertens (Real.exp_pos _).le)
    _ = _:=by
      rw [show Real.exp 1*(Real.log (Real.log P) + |M| + C) =
        Real.exp 1*(|M| + C)+Real.log (Real.log P)*Real.exp 1 by ring,
        Real.exp_add,← Real.rpow_def_of_pos hlogpos]
theorem xjW
    (hM:PublishedInputs.xaf) :
    ∃ A:ℝ,0 < A ∧ ∀ (P N V:ℕ) (z:ℝ),
      2 ≤ P → 1 ≤ Real.log P → 0 < V → 0 ≤ z → z ≤ 1/2 →
      |xbP (Nat.primesLE P) z N V| ≤
        (N:ℝ)/(V:ℝ)^(1/Real.log P) *
          (A*(Real.log P)^(Real.exp 1)):=by
  obtain ⟨A,hA,hmoment⟩:=xdb hM
  refine ⟨A,hA,fun P N V z hP hlog hV hz hzhalf => ?_⟩
  have hlogpos:0 < Real.log P:=by linarith
  exact (xjV (Nat.primesLE P) hz (by linarith)
    (by positivity) N V hV).trans
      (mul_le_mul_of_nonneg_left (hmoment P (Ioc V N) z hP hlog hz hzhalf)
        (by positivity))
theorem xeq (k:ℕ) {v ε:ℝ} (hv:1 ≤ v) (hε:0 < ε) :
    (Real.log v)^k ≤ ((k.factorial:ℝ)/ε^k)*v^ε:=by
  have hv0:0 < v:=lt_of_lt_of_le zero_lt_one hv
  have hfact:(0:ℝ) < k.factorial:=by exact_mod_cast k.factorial_pos
  have h:=(div_le_iff₀ hfact).mp
    (Real.pow_div_factorial_le_exp (ε*Real.log v) (mul_nonneg hε.le (Real.log_nonneg hv)) k)
  have hexp:Real.exp (ε*Real.log v) = v^ε:=by
    rw [Real.rpow_def_of_pos hv0,mul_comm]
  rw [mul_pow,hexp] at h
  calc
    (Real.log v)^k ≤ (v^ε*(k.factorial:ℝ))/ε^k:=
      (le_div_iff₀ (pow_pos hε k)).mpr (by nlinarith [h])
    _ = _:=by ring
theorem xeR (E S:Finset ℕ) (k:ℕ)
    (z:ℝ) {ε:ℝ} (hε:0 < ε) :
    (∑ n ∈ S,|xad E z n| / (n:ℝ)*(Real.log n)^k) ≤
      ((k.factorial:ℝ)/ε^k) *
        ∑ n ∈ S,|xad E z n| / (n:ℝ)^(1 - ε):=by
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  by_cases hn0:n = 0
  · simp [hn0]
  have hnpos:(0:ℝ) < n:=by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hn1:(1:ℝ) ≤ n:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  calc
    _ ≤ (|xad E z n| / (n:ℝ)) *
        (((k.factorial:ℝ)/ε^k)*(n:ℝ)^ε):=
      mul_le_mul_of_nonneg_left (xeq k hn1 hε) (by positivity)
    _ = _:=by
      rw [Real.rpow_sub hnpos,Real.rpow_one]
      field_simp
theorem xcZ
    (hM:PublishedInputs.xaf) :
    ∃ A:ℝ,0 < A ∧ ∀ (P:ℕ) (S:Finset ℕ) (z:ℝ) (k:ℕ),
      2 ≤ P → 1 ≤ Real.log P → 0 ≤ z → z ≤ 1/2 →
      (∑ n ∈ S,|xad (Nat.primesLE P) z n| / (n:ℝ) *
        (Real.log n)^k) ≤
        A*(k.factorial:ℝ)*(Real.log P)^(Real.exp 1+k):=by
  obtain ⟨A,hA,hbound⟩:=xdb hM
  refine ⟨A,hA,fun P S z k hP hlog hz hzhalf => ?_⟩
  have hlogpos:0 < Real.log P:=by linarith
  calc
    _ ≤ ((k.factorial:ℝ)/(1/Real.log P)^k) *
        ∑ n ∈ S,|xad (Nat.primesLE P) z n| /
          (n:ℝ)^(1 - 1/Real.log P):=
      xeR _ _ k z (by positivity)
    _ ≤ ((k.factorial:ℝ)/(1/Real.log P)^k) *
        (A*(Real.log P)^(Real.exp 1)):=
      mul_le_mul_of_nonneg_left (hbound P S z hP hlog hz hzhalf) (by positivity)
    _ = _:=by
      rw [Real.rpow_add hlogpos,Real.rpow_natCast]
      simp only [one_div,inv_pow,div_inv_eq_mul]
      ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbl (E:Finset ℕ) (z:ℝ) (k n:ℕ):ℝ:=
  xad E z n/(n:ℝ)*(Real.log n)^k
noncomputable def xbg (E:Finset ℕ) (z:ℝ) (k:ℕ):ℝ:=
  ∑' n,xbl E z k n
theorem xdj (E:Finset ℕ) (z:ℝ) (k n:ℕ) :
    ‖xbl E z k n‖ =
      |xad E z n| / (n:ℝ)*(Real.log n)^k:=by
  rw [xbl,Real.norm_eq_abs,abs_mul,abs_div,
    abs_of_nonneg (Nat.cast_nonneg n:(0:ℝ) ≤ n),
    abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) k)]
theorem xdQ (E:Finset ℕ) {z:ℝ}
    (hz:0 ≤ z) (hz1:z < 1) (k:ℕ) :
    Summable (fun n => ‖xbl E z k n‖):=by
  have hbase:=(xdy E hz hz1 (by norm_num:(0:ℝ) ≤ 1/2)).summable
  have hdom:Summable (fun n => ((k.factorial:ℝ)/(1/2:ℝ)^k) *
      (|xad E z n| / (n:ℝ)^(1 - (1/2:ℝ)))):=by
    simpa only [show (1:ℝ) - 1/2 = 1/2 by norm_num] using
      hbase.mul_left ((k.factorial:ℝ)/(1/2:ℝ)^k)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hdom
  intro n
  rw [xdj]
  simpa using xeR E {n} k z (by norm_num:(0:ℝ) < 1/2)
theorem xgg (E:Finset ℕ) {z:ℝ} (hz : |z| < 1) :
    xbg E z 0 =
      ∏ p ∈ E with p.Prime,(1+z/(p:ℝ))⁻¹:=by
  simpa [xbg,xbl] using
    (xkZ E hz).tsum_eq
theorem xge
    (hM:PublishedInputs.xaf) :
    ∃ A:ℝ,0 < A ∧ ∀ (P:ℕ) (z:ℝ) (k:ℕ),
      2 ≤ P → 1 ≤ Real.log P → 0 ≤ z → z ≤ 1/2 →
      |xbg (Nat.primesLE P) z k| ≤
        A*(k.factorial:ℝ)*(Real.log P)^(Real.exp 1+k):=by
  obtain ⟨A,hA,hbound⟩:=xcZ hM
  refine ⟨A,hA,fun P z k hP hlog hz hzhalf => ?_⟩
  have hsum:=xdQ (Nat.primesLE P) hz (by linarith) k
  have hnorm:=hsum.tsum_le_of_sum_le (fun S => by
    simpa only [xdj] using hbound P S z k hP hlog hz hzhalf)
  calc
    _ = ‖∑' n,xbl (Nat.primesLE P) z k n‖:=by
      rw [Real.norm_eq_abs,xbg]
    _ ≤ ∑' n,‖xbl (Nat.primesLE P) z k n‖:=norm_tsum_le_tsum_norm hsum
    _ ≤ _:=hnorm
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Set
noncomputable def xan (a:ℝ) (k:ℕ):ℝ:=
  (k.factorial:ℝ)⁻¹ *
    iteratedDerivWithin k (fun t:ℝ => (1 - t)^a) (Icc 0 (1/2)) 0
@[simp] theorem xmh (a:ℝ):xan a 0 = 1:=by
  simp [xan]
theorem xko (a:ℝ) (n:ℕ) :
    ContDiffOn ℝ n (fun t:ℝ => (1 - t)^a) (Icc 0 (1/2)):=by
  apply ContDiffOn.rpow_const_of_ne
  · exact contDiffOn_const.sub contDiffOn_id
  · intro t ht
    linarith [ht.2]
theorem xkr (a t:ℝ) (H:ℕ) :
    taylorWithinEval (fun u:ℝ => (1 - u)^a) H (Icc 0 (1/2)) 0 t =
      ∑ k ∈ range (H+1),xan a k*t^k:=by
  rw [taylor_within_apply]
  apply sum_congr rfl
  intro k _
  simp only [sub_zero,smul_eq_mul,xan]
  ring
theorem xkp (a:ℝ) (H:ℕ) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ t:ℝ,0 ≤ t → t ≤ 1/2 →
      |(1 - t)^a - ∑ k ∈ range (H+1),xan a k*t^k| ≤
        C*t^(H+1):=by
  obtain ⟨C,hC⟩:=exists_taylor_mean_remainder_bound
    (by norm_num:(0:ℝ) ≤ 1/2) (xko a (H+1))
  refine ⟨max C 0,le_max_right _ _,fun t ht ht1 => ?_⟩
  have h:=hC t ⟨ht,ht1⟩
  rw [Real.norm_eq_abs,xkr,sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht _))
theorem xkq (a L v:ℝ) (k:ℕ) (hL:0 < L) :
    L^a*(xan a k*(v/L)^k) =
      xan a k*v^k*L^(a - k):=by
  rw [Real.rpow_sub hL,Real.rpow_natCast,div_pow]
  ring
theorem xks (a:ℝ) (H:ℕ) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ L v:ℝ,0 < L → 0 ≤ v → v ≤ L/2 →
      |(L - v)^a - ∑ k ∈ range (H+1),
        xan a k*v^k*L^(a - k)| ≤
          C*L^(a - (H+1))*v^(H+1):=by
  obtain ⟨C,hC,hbound⟩:=xkp a H
  refine ⟨C,hC,fun L v hL hv hvL => ?_⟩
  have ht:0 ≤ v/L:=div_nonneg hv hL.le
  have ht1:v/L ≤ 1/2:=(div_le_iff₀ hL).mpr (by linarith)
  have hfactor:(L - v)^a = L^a*(1 - v/L)^a:=by
    rw [← Real.mul_rpow hL.le (by linarith:0 ≤ 1 - v/L)]
    congr 1
    field_simp
  have hsum:(∑ k ∈ range (H+1),xan a k*v^k*L^(a - k)) =
      L^a * ∑ k ∈ range (H+1),xan a k*(v/L)^k:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    exact (xkq a L v k hL).symm
  rw [hfactor,hsum,← mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg hL.le a)]
  calc
    _ ≤ L^a*(C*(v/L)^(H+1)):=
      mul_le_mul_of_nonneg_left (hbound _ ht ht1) (Real.rpow_nonneg hL.le a)
    _ = _:=by
      rw [Real.rpow_sub hL,
        show (H:ℝ)+1 = ((H+1:ℕ):ℝ) by norm_cast,
        Real.rpow_natCast,div_pow]
      ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xaN (c:ℕ → ℝ) (E:Finset ℕ) (z:ℝ) (ν:ℕ):ℝ:=
  ∑ j ∈ range (ν+1),c j*xan (z - 1 - j) (ν - j) *
    xbg E z (ν - j)
theorem xjS (c:ℕ → ℝ) (E:Finset ℕ) {z:ℝ} (hz : |z| < 1) :
    xaN c E z 0 = c 0 *
      ∏ p ∈ E with p.Prime,(1+z/(p:ℝ))⁻¹:=by
  simp [xaN,xgg E hz]
theorem xjR (c:ℕ → ℝ) (E:Finset ℕ)
    (z L:ℝ) (H:ℕ) :
    (∑ ν ∈ range (H+1),xaN c E z ν*L^(z - 1 - ν)) =
      ∑ j ∈ range (H+1),c j *
        ∑ k ∈ range (H - j+1),xan (z - 1 - j) k *
          xbg E z k*L^(z - 1 - j - k):=by
  let f:=fun j k:ℕ => c j*xan (z - 1 - j) k *
    xbg E z k*L^(z - 1 - j - k)
  calc
    _ = ∑ ν ∈ range (H+1),∑ j ∈ range (ν+1),f j (ν - j):=by
      apply sum_congr rfl
      intro ν _
      rw [xaN,sum_mul]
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
      have hjH:j ≤ H:=by simpa only [mem_range,Nat.lt_succ_iff] using hj
      rw [show H+1 - j = H - j+1 by omega,mul_sum]
      apply sum_congr rfl
      intro k _
      dsimp [f]
      ring
theorem xjQ
    (hM:PublishedInputs.xaf) (c:ℕ → ℝ)
    {z:ℝ} (hz:0 ≤ z) (hzhalf:z ≤ 1/2) (ν:ℕ) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ P:ℕ,2 ≤ P → 1 ≤ Real.log P →
      |xaN c (Nat.primesLE P) z ν| ≤
        C*(Real.log P)^(Real.exp 1+ν):=by
  obtain ⟨A,hA,hmom⟩:=xge hM
  let C:=∑ j ∈ range (ν+1),
    |c j*xan (z - 1 - j) (ν - j)| * A*((ν - j).factorial:ℝ)
  have hC:0 ≤ C:=sum_nonneg (fun _ _ => by positivity)
  refine ⟨C,hC,fun P hP hlog => ?_⟩
  unfold xaN
  calc
    _ ≤ ∑ j ∈ range (ν+1),
        |c j*xan (z - 1 - j) (ν - j) *
          xbg (Nat.primesLE P) z (ν - j)|:=abs_sum_le_sum_abs _ _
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
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xcV (z:ℝ) (P:ℕ):ℝ:=
  xaj z * ∏ p ∈ Nat.primesLE P,(1+z/(p:ℝ))⁻¹
theorem xjX {z:ℝ} (hz:0 ≤ z) (P:ℕ) :
    xcV z P*(Real.log P)^z =
      (xaj z / ∏ p ∈ Nat.primesLE P,xbe z p) *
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
  have hF:(∏ p ∈ S,xbe z p) =
      (∏ p ∈ S,(1+z/(p:ℝ)))*(∏ p ∈ S,(1 - 1/(p:ℝ)))^z:=by
    simp only [xbe,prod_mul_distrib]
    rw [Real.finsetProd_rpow S _ (fun p hp => (hlocal p hp).le)]
  change (xaj z * ∏ p ∈ S,(1+z/(p:ℝ))⁻¹) *
    (Real.log P)^z = (xaj z / ∏ p ∈ S,xbe z p) *
      (Real.log P * ∏ p ∈ S,(1 - 1/(p:ℝ)))^z
  rw [hF,Real.mul_rpow (Real.log_natCast_nonneg P) hU.le,prod_inv_distrib]
  have hUz:=(Real.rpow_pos_of_pos hU z).ne'
  field_simp [hA.ne',hUz]
theorem xjY
    (hM:PublishedInputs.xag) {z:ℝ}
    (hz:0 < z) (hz1:z ≤ 1) :
    Tendsto (fun P => xcV z P*(Real.log P)^z) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)):=by
  let G:=∏' p : {p:ℕ // p.Prime},xbe z p
  have hG:0 < G:=by
    dsimp only [G]
    rw [← xeV]
    exact xlj hz.le hz1
  have hprod:Tendsto (fun P:ℕ => Real.log P *
      ∏ p ∈ Nat.primesLE P,(1 - 1/(p:ℝ))) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))):=by
    simpa only [← xcC,Function.comp_def,Nat.floor_natCast] using
      hM.comp tendsto_natCast_atTop_atTop
  have h:=((tendsto_const_nhds:Tendsto (fun _:ℕ => xaj z) atTop
      (𝓝 (xaj z))).div
        (xli hz.le hz1) hG.ne').mul
          (hprod.rpow_const (Or.inr hz.le))
  have hconstant:xaj z/G *
      Real.exp (-Real.eulerMascheroniConstant)^z =
        Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z:=by
    change (G/Real.Gamma z)/G*_ = _
    rw [← Real.exp_mul]
    field_simp [hG.ne',(Real.Gamma_pos_of_pos hz).ne']
  rw [hconstant] at h
  exact h.congr' (Eventually.of_forall (fun P => (xjX hz.le P).symm))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xaO (c:ℕ → ℝ) (z:ℝ) (j B:ℕ):ℝ:=
  xam (xaa B) z *
    xaN c (Nat.primesLE (xab B)) z j*(B:ℝ)^(z - j)
theorem xex (E:Finset ℕ) (hE : ∀ p ∈ E,p.Prime)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) :
    0 ≤ xam E z ∧ xam E z ≤ 1:=by
  have hlocal (p:ℕ) (hp:p ∈ E):0 ≤ 1 - z/(p:ℝ) ∧ 1 - z/(p:ℝ) ≤ 1:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hE p hp).pos
    have hp1:(1:ℝ) ≤ p:=by exact_mod_cast (hE p hp).one_le
    have hdiv:z/(p:ℝ) ≤ 1:=(div_le_one hp0).mpr (hz1.trans hp1)
    constructor
    · linarith
    · linarith [div_nonneg hz hp0.le]
  exact ⟨prod_nonneg (fun p hp => (hlocal p hp).1),
    prod_le_one (fun p hp => (hlocal p hp).1) (fun p hp => (hlocal p hp).2)⟩
theorem xbz (B:ℕ) : ∀ p ∈ xaa B,p.Prime:=by
  intro p hp
  exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
theorem xjT (c:ℕ → ℝ) {z:ℝ}
    (hc:c 0 = xaj z) (hz : |z| < 1) (P:ℕ) :
    xaN c (Nat.primesLE P) z 0 = xcV z P:=by
  rw [xjS c _ hz,hc]
  have hp:(Nat.primesLE P).filter Nat.Prime = Nat.primesLE P:=
    filter_true_of_mem (fun p hp => (Nat.mem_primesLE.mp hp).2)
  simp only [xcV,hp]
theorem xdF {B:ℕ} (hB:1 < B) :
    xax B*Real.log (xab B) = B:=by
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  have hlog:Real.log B ≠ 0:=(Real.log_pos hBreal).ne'
  simp only [xax,xab,Nat.cast_pow,Real.log_pow]
  norm_num
  field_simp
theorem xeJ
    (hM:PublishedInputs.xaf)
    (hMP:PublishedInputs.xag)
    (c:ℕ → ℝ) {z:ℝ} (hc:c 0 = xaj z)
    (hz:0 < z) (hz1:z < 1) :
    Tendsto (fun B => xaO c z 0 B) atTop
      (𝓝 ((4:ℝ)^(-z) *
        (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z))):=by
  have hlead:=(xjY hMP hz hz1.le).comp xbJ
  have h:=(xde hM hz.le hz1.le).mul hlead
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with B hB
  have hR:0 ≤ xax B:=(xdd hB).le
  have hlog:0 ≤ Real.log (xab B):=Real.log_natCast_nonneg _
  have hpow:(xax B)^z*(Real.log (xab B))^z = (B:ℝ)^z:=by
    rw [← Real.mul_rpow hR hlog,xdF hB]
  unfold xaO
  rw [Nat.cast_zero,sub_zero,
    xjT c hc (by rwa [abs_of_pos hz])]
  dsimp only [Function.comp_def]
  rw [mul_mul_mul_comm,hpow]
theorem xeI
    (hM:PublishedInputs.xaf)
    (c:ℕ → ℝ) {z:ℝ} (hz:0 ≤ z) (hzhalf:z ≤ 1/2) (j:ℕ) :
    Tendsto (fun B => xaO c z (j+1) B) atTop (𝓝 0):=by
  obtain ⟨C,hC,hbound⟩:=xjQ hM c hz hzhalf (j+1)
  let a:ℝ:=(j+1:ℕ) - z
  let r:ℝ:=Real.exp 1+(j+1:ℕ)
  have ha:0 < a:=by dsimp [a]; push_cast; linarith [Nat.cast_nonneg j (α:=ℝ)]
  have hlimit:=((xdq r ha).const_mul
    (C*(1000:ℝ)^r)).comp tendsto_natCast_atTop_atTop
  simp only [mul_zero] at hlimit
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlimit
  have hP : ∀ᶠ B:ℕ in atTop,2 ≤ xab B:=
    xbJ.eventually (eventually_ge_atTop 2)
  have hlogP : ∀ᶠ B:ℕ in atTop,1 ≤ Real.log (xab B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xbJ)).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hP,hlogP,eventually_gt_atTop 1] with B hp hlog hB
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  have hB0:(0:ℝ) < B:=by linarith
  have hQ:=xex _ (xbz B) hz (by linarith:z ≤ 1)
  have hb:=hbound (xab B) hp hlog
  rw [Real.norm_eq_abs,xaO,abs_mul,abs_mul,
    abs_of_nonneg hQ.1,abs_of_pos (Real.rpow_pos_of_pos hB0 _)]
  calc
    _ ≤ 1*(C*(Real.log (xab B))^(Real.exp 1+(j+1:ℕ))) *
        (B:ℝ)^(z - (j+1:ℕ)):=by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hQ.2 hb (abs_nonneg _) (by norm_num)) (Real.rpow_nonneg hB0.le _)
    _ = C*(1000:ℝ)^r*((Real.log B)^r/(B:ℝ)^a):=by
      have hcut:Real.log (xab B) = 1000*Real.log B:=by
        simp only [xab,Nat.cast_pow,Real.log_pow]; norm_num
      rw [one_mul,hcut,Real.mul_rpow (by norm_num:(0:ℝ) ≤ 1000) (Real.log_pos hBreal).le]
      have hexp:z - (j+1:ℕ) = -a:=by dsimp [a]; ring
      rw [hexp,Real.rpow_neg hB0.le]
      dsimp [r]
      ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xbs (c:ℕ → ℝ) (E:Finset ℕ)
    (z:ℝ) (H:ℕ) (L:ℝ):ℝ:=
  ∑ j ∈ range (H+1),xaN c E z j *
    (L^(z - 1 - j)+(z - 1 - j)*L^(z - 2 - j))
noncomputable def xbj (c:ℕ → ℝ) (z:ℝ) (H B:ℕ) (s:ℝ):ℝ:=
  (∑ j ∈ range (H+1),xaO c z j B*s^(z - 1 - j)) +
    ∑ j ∈ range (H+1),
      (xaO c z j B/B*(z - 1 - j))*s^(z - 2 - j)
theorem xeL (c:ℕ → ℝ) (z:ℝ) (H B:ℕ) {s:ℝ}
    (hB:0 < B) (hs:0 < s) :
    xbj c z H B s =
      B*xam (xaa B) z *
        xbs c (Nat.primesLE (xab B)) z H (B*s):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  unfold xbj xbs
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold xaO
  have hfirst:(B:ℝ)^(z - j) = B*(B:ℝ)^(z - 1 - j):=by
    rw [show z - (j:ℝ) = 1+(z - 1 - j) by ring,Real.rpow_add hB0,Real.rpow_one]
  have hsecond:(B:ℝ)^(z - 1 - j) = B*(B:ℝ)^(z - 2 - j):=by
    rw [show z - 1 - (j:ℝ) = 1+(z - 2 - j) by ring,Real.rpow_add hB0,Real.rpow_one]
  rw [Real.mul_rpow hB0.le hs.le,Real.mul_rpow hB0.le hs.le,hfirst]
  have hBn:(B:ℝ) ≠ 0:=hB0.ne'
  field_simp
  rw [hsecond]
  ring
theorem xkt {a δ c:ℝ} {u:ℕ → ℝ}
    (ha:a ≤ 0) (hδ:0 < δ) (hu:Tendsto u atTop (𝓝 c)) :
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
theorem xcM (S:Finset ℕ) (a c:ℕ → ℝ) (u:ℕ → ℕ → ℝ)
    {δ:ℝ} (hδ:0 < δ) (ha : ∀ j ∈ S,a j ≤ 0)
    (hu : ∀ j ∈ S,Tendsto (fun B => u B j) atTop (𝓝 (c j))) :
    TendstoUniformlyOn (fun B s => ∑ j ∈ S,u B j*s^a j)
      (fun s => ∑ j ∈ S,c j*s^a j) atTop (Set.Ici δ):=by
  induction S using Finset.induction_on with
  | empty =>
      simpa using (tendsto_const_nhds:Tendsto (fun _:ℕ => (0:ℝ)) atTop (𝓝 0)).tendstoUniformlyOn_const (Set.Ici δ)
  | @insert i S hi ih =>
      have hfirst:=xkt (ha i (mem_insert_self i S)) hδ (hu i (mem_insert_self i S))
      have hrest:=ih (fun j hj => ha j (mem_insert_of_mem hj))
        (fun j hj => hu j (mem_insert_of_mem hj))
      convert! hfirst.add hrest using 1 <;> ext <;> simp [sum_insert hi]
theorem xkx
    (hM:PublishedInputs.xaf)
    (hMP:PublishedInputs.xag)
    (c:ℕ → ℝ) {z δ:ℝ} (hc:c 0 = xaj z)
    (hz:0 < z) (hzhalf:z ≤ 1/2) (hδ:0 < δ) (H:ℕ) :
    TendstoUniformlyOn (fun B s => xbj c z H B s)
      (fun s => ((4:ℝ)^(-z) *
        (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z))*s^(z - 1))
      atTop (Set.Ici δ):=by
  let k:=(4:ℝ)^(-z)*(Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)
  let b:ℕ → ℝ:=fun j => if j = 0 then k else 0
  have hcoef (j:ℕ):Tendsto (fun B => xaO c z j B) atTop (𝓝 (b j)):=by
    cases j with
    | zero => exact xeJ hM hMP c hc hz (by linarith)
    | succ j => simpa [b] using xeI hM c hz.le hzhalf j
  have hfirst:=xcM (range (H+1)) (fun j => z - 1 - j) b
    (fun B j => xaO c z j B) hδ
    (fun j _ => by linarith [Nat.cast_nonneg j (α:=ℝ)]) (fun j _ => hcoef j)
  have hsecond:=xcM (range (H+1)) (fun j => z - 2 - j) (fun _ => 0)
    (fun B j => xaO c z j B/B*(z - 1 - j)) hδ
    (fun j _ => by linarith [Nat.cast_nonneg j (α:=ℝ)]) (fun j _ => by
      simpa using ((hcoef j).div_atTop tendsto_natCast_atTop_atTop).mul_const (z - 1 - j))
  convert! hfirst.add hsecond using 1
  · funext s
    simp [b,k]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xdu (c:ℕ → ℝ) (z:ℝ) (H B:ℕ) (s:ℝ):ℝ:=
  (∑ j ∈ range (H+1),(xaO c z j B*(z - 1 - j))*s^(z - 2 - j)) +
    ∑ j ∈ range (H+1),
      (xaO c z j B/B*(z - 1 - j)*(z - 2 - j))*s^(z - 3 - j)
theorem xeh (c:ℕ → ℝ) (z:ℝ) (H B:ℕ)
    {s:ℝ} (hs:0 < s) :
    HasDerivAt (xbj c z H B) (xdu c z H B s) s:=by
  have hfirst : ∀ j ∈ range (H+1),
      HasDerivAt (fun t => xaO c z j B*t^(z - 1 - j))
        ((xaO c z j B*(z - 1 - j))*s^(z - 2 - j)) s:=by
    intro j _
    convert! (Real.hasDerivAt_rpow_const (p:=z - 1 - j) (Or.inl hs.ne')).const_mul
      (xaO c z j B) using 1
    rw [show z - 1 - (j:ℝ) - 1 = z - 2 - j by ring]
    ring
  have hsecond : ∀ j ∈ range (H+1),
      HasDerivAt (fun t => (xaO c z j B/B*(z - 1 - j))*t^(z - 2 - j))
        ((xaO c z j B/B*(z - 1 - j)*(z - 2 - j))*s^(z - 3 - j)) s:=by
    intro j _
    convert! (Real.hasDerivAt_rpow_const (p:=z - 2 - j) (Or.inl hs.ne')).const_mul
      (xaO c z j B/B*(z - 1 - j)) using 1
    rw [show z - 2 - (j:ℝ) - 1 = z - 3 - j by ring]
    ring
  exact (HasDerivAt.fun_sum hfirst).add (HasDerivAt.fun_sum hsecond)
theorem xhL (c:ℕ → ℝ) (E:Finset ℕ) (z:ℝ) (H:ℕ)
    {Y:ℝ} (hY:1 < Y) :
    HasDerivAt (fun X => X * ∑ j ∈ range (H+1),
      xaN c E z j*(Real.log X)^(z - 1 - j))
      (xbs c E z H (Real.log Y)) Y:=by
  have hY0:0 < Y:=by linarith
  have hlog:0 < Real.log Y:=Real.log_pos hY
  have hterm : ∀ j ∈ range (H+1),
      HasDerivAt (fun X => X*(xaN c E z j*(Real.log X)^(z - 1 - j)))
        (xaN c E z j*((Real.log Y)^(z - 1 - j) +
          (z - 1 - j)*(Real.log Y)^(z - 2 - j))) Y:=by
    intro j _
    have hp:=(Real.hasDerivAt_rpow_const (p:=z - 1 - j) (Or.inl hlog.ne')).comp Y
      (Real.hasDerivAt_log hY0.ne')
    convert! (hasDerivAt_id Y).mul (hp.const_mul (xaN c E z j)) using 1
    · dsimp only [Function.comp_def,id_eq]
      rw [show z - 1 - (j:ℝ) - 1 = z - 2 - j by ring]
      field_simp
  convert! HasDerivAt.fun_sum hterm using 1
  · ext X
    rw [mul_sum]
theorem xku
    (hM:PublishedInputs.xaf)
    (hMP:PublishedInputs.xag)
    (c:ℕ → ℝ) {z δ:ℝ} (hc:c 0 = xaj z)
    (hz:0 < z) (hzhalf:z ≤ 1/2) (hδ:0 < δ) (H:ℕ) :
    TendstoUniformlyOn (fun B s => xdu c z H B s)
      (fun s => ((4:ℝ)^(-z) *
        (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)) *
          (z - 1)*s^(z - 2)) atTop (Set.Ici δ):=by
  let k:=(4:ℝ)^(-z)*(Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)
  let b:ℕ → ℝ:=fun j => if j = 0 then k else 0
  have hcoef (j:ℕ):Tendsto (fun B => xaO c z j B) atTop (𝓝 (b j)):=by
    cases j with
    | zero => exact xeJ hM hMP c hc hz (by linarith)
    | succ j => simpa [b] using xeI hM c hz.le hzhalf j
  have hfirst:=xcM (range (H+1)) (fun j => z - 2 - j)
    (fun j => b j*(z - 1 - j)) (fun B j => xaO c z j B*(z - 1 - j))
    hδ (fun j _ => by linarith [Nat.cast_nonneg j (α:=ℝ)])
    (fun j _ => (hcoef j).mul_const _)
  have hsecond:=xcM (range (H+1)) (fun j => z - 3 - j) (fun _ => 0)
    (fun B j => xaO c z j B/B*(z - 1 - j)*(z - 2 - j)) hδ
    (fun j _ => by linarith [Nat.cast_nonneg j (α:=ℝ)]) (fun j _ => by
      simpa using (((hcoef j).div_atTop tendsto_natCast_atTop_atTop).mul_const
        (z - 1 - j)).mul_const (z - 2 - j))
  convert! hfirst.add hsecond using 1
  · funext s
    simp [b,k]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory
open scoped Interval
noncomputable def xav (w:ℕ → ℝ) (t:ℝ):ℝ:=
  ∑ n ∈ Icc 0 ⌊t⌋₊,w n
theorem xlo (w:ℕ → ℝ) {a b:ℝ}
    (ha:0 < a) (hab:a ≤ b) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,w n/(n:ℝ)) =
      xav w b/b - xav w a/a +
        ∫ t in a..b,xav w t/t^2:=by
  have hd : ∀ t ∈ Set.Icc a b,DifferentiableAt ℝ (fun t:ℝ => t⁻¹) t:=by
    intro t ht
    exact differentiableAt_inv (ne_of_gt (ha.trans_le ht.1))
  have hi:IntegrableOn (deriv (fun t:ℝ => t⁻¹)) (Set.Icc a b):=by
    apply ContinuousOn.integrableOn_Icc
    simp only [deriv_inv']
    intro t ht
    have ht0:t ≠ 0:=ne_of_gt (ha.trans_le ht.1)
    exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 ht0)).neg.continuousWithinAt
  have h:=sum_mul_eq_sub_sub_integral_mul (c:=w) ha.le hab hd hi
  rw [← intervalIntegral.integral_of_le hab] at h
  simp only [deriv_inv] at h
  have heq:(fun t:ℝ => -(t^2)⁻¹ * ∑ n ∈ Icc 0 ⌊t⌋₊,w n) =
      (fun t => -(xav w t/t^2)):=by
    funext t
    unfold xav
    ring
  rw [heq,intervalIntegral.integral_neg] at h
  simpa only [div_eq_mul_inv,mul_comm,xav,sub_neg_eq_add] using h
theorem xhj (w:ℕ → ℝ) {a b:ℝ}
    (ha:0 < a) (hab:a ≤ b) :
    IntervalIntegrable (fun t => xav w t/t^2) volume a b:=by
  have hcont:ContinuousOn (fun t:ℝ => (t^2)⁻¹) (Set.Icc a b):=by
    intro t ht
    have ht0:t ≠ 0:=ne_of_gt (ha.trans_le ht.1)
    exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 ht0)).continuousWithinAt
  have hi:=integrableOn_mul_sum_Icc (m:=0) w ha.le hcont.integrableOn_Icc
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  simpa only [xav,div_eq_mul_inv,mul_comm] using hi
theorem xhQ (w:ℕ → ℝ) (F:ℝ → ℝ) {a b ε:ℝ}
    (ha:0 < a) (hab:a ≤ b)
    (herr : ∀ t ∈ Set.Icc a b,|xav w t - F t| ≤ ε*t) :
    |∫ t in a..b,(xav w t - F t)/t^2| ≤ ε*Real.log (b/a):=by
  have hb:0 < b:=ha.trans_le hab
  have hmajor:IntervalIntegrable (fun t => ε/t) volume a b:=by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht0:t ≠ 0:=ne_of_gt (ha.trans_le (Set.uIcc_of_le hab ▸ ht).1)
    fun_prop
  have h:=intervalIntegral.norm_integral_le_of_norm_le hab
    (f:=fun t => (xav w t - F t)/t^2)
    (g:=fun t => ε/t) (Filter.Eventually.of_forall (fun t ht => ?_)) hmajor
  · simpa only [Real.norm_eq_abs,div_eq_mul_inv,intervalIntegral.integral_const_mul,
      integral_inv_of_pos ha hb] using h
  have ht0:0 < t:=ha.trans_le ht.1.le
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos ht0)]
  calc
    _ ≤ ε*t/t^2:=div_le_div_of_nonneg_right (herr t ⟨ht.1.le,ht.2⟩) (sq_nonneg t)
    _ = ε/t:=by field_simp
theorem xhJ (w:ℕ → ℝ) (F:ℝ → ℝ) {a b ε:ℝ}
    (ha:0 < a) (hab:a ≤ b) (hF:ContinuousOn F (Set.Icc a b))
    (herr : ∀ t ∈ Set.Icc a b,|xav w t - F t| ≤ ε*t) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,w n/(n:ℝ)) -
      (F b/b - F a/a + ∫ t in a..b,F t/t^2)| ≤
        ε*(2+Real.log (b/a)):=by
  have hb:0 < b:=ha.trans_le hab
  have hFi:IntervalIntegrable (fun t => F t/t^2) volume a b:=by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hF.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero 2 (ne_of_gt (ha.trans_le ht.1)))
  have hGi:=xhj w ha hab
  have hint:(∫ t in a..b,xav w t/t^2) -
      (∫ t in a..b,F t/t^2) =
      ∫ t in a..b,(xav w t - F t)/t^2:=by
    rw [← intervalIntegral.integral_sub hGi hFi]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have hbound (t:ℝ) (ht:t ∈ Set.Icc a b) :
      |(xav w t - F t)/t| ≤ ε:=by
    have ht0:0 < t:=ha.trans_le ht.1
    rw [abs_div,abs_of_pos ht0]
    exact (div_le_iff₀ ht0).mpr (herr t ht)
  rw [xlo w ha hab]
  have heq:xav w b/b - xav w a/a +
      (∫ t in a..b,xav w t/t^2) -
      (F b/b - F a/a + ∫ t in a..b,F t/t^2) =
      ((xav w b - F b)/b - (xav w a - F a)/a) +
        ((∫ t in a..b,xav w t/t^2) -
          (∫ t in a..b,F t/t^2)):=by ring
  rw [heq,hint]
  calc
    _ ≤ |(xav w b - F b)/b| + |(xav w a - F a)/a| +
        |∫ t in a..b,(xav w t - F t)/t^2|:=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (le_refl _))
    _ ≤ ε+ε+ε*Real.log (b/a):=
      add_le_add (add_le_add (hbound b ⟨hab,le_rfl⟩) (hbound a ⟨le_rfl,hab⟩))
        (xhQ w F ha hab herr)
    _ = _:=by ring
theorem xhK (F M:ℝ → ℝ) {a b:ℝ}
    (ha:0 < a) (hab:a ≤ b)
    (hF : ∀ t ∈ Set.Icc a b,HasDerivAt F (M t) t)
    (hM:ContinuousOn M (Set.Icc a b)) :
    (∫ t in a..b,M t/t) = F b/b - F a/a + ∫ t in a..b,F t/t^2:=by
  have hFc:ContinuousOn F (Set.Icc a b):=fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hMi:IntervalIntegrable (fun t => M t/t) volume a b:=by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hM.div continuousOn_id (fun t ht => ne_of_gt (ha.trans_le ht.1))
  have hFi:IntervalIntegrable (fun t => F t/t^2) volume a b:=by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hFc.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero 2 (ne_of_gt (ha.trans_le ht.1)))
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x => F x/x) (M t/t - F t/t^2) t:=by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0:t ≠ 0:=ne_of_gt (ha.trans_le ht.1)
    convert! (hF t ht).div (hasDerivAt_id t) ht0 using 1
    · dsimp only [id_eq]
      field_simp
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hMi.sub hFi)
  rw [intervalIntegral.integral_sub hMi hFi] at h
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbQ (c:ℕ → ℝ) (z:ℝ) (H:ℕ) (L:ℝ):ℝ:=
  ∑ j ∈ range (H+1),c j*L^(z - 1 - j)
noncomputable def xbd (E:Finset ℕ) (z Y:ℝ):ℝ:=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊,xaz E z n
theorem xeU {Y:ℝ} {V:ℕ}
    (hY:9 ≤ Y) (hV:(V:ℝ)^2 ≤ Y) :
    V ≤ ⌊Y⌋₊ ∧ ∀ v ∈ Ioc 0 V,
      3 ≤ Y/(v:ℝ) ∧ Real.log Y/2 ≤ Real.log (Y/(v:ℝ)):=by
  have hY0:0 < Y:=by linarith
  have hV0:(0:ℝ) ≤ V:=Nat.cast_nonneg V
  refine ⟨Nat.le_floor (by nlinarith),fun v hv => ?_⟩
  have hv0:(0:ℝ) < v:=by exact_mod_cast (mem_Ioc.mp hv).1
  have hvV:(v:ℝ) ≤ V:=by exact_mod_cast (mem_Ioc.mp hv).2
  have hv2:(v:ℝ)^2 ≤ Y:=by nlinarith
  constructor
  · apply (le_div_iff₀ hv0).mpr
    nlinarith
  · have hlog:=Real.log_le_log (sq_pos_of_pos hv0) hv2
    rw [Real.log_pow] at hlog
    rw [Real.log_div hY0.ne' hv0.ne']
    norm_num at hlog
    linarith
theorem xke (E:Finset ℕ) (z Y:ℝ)
    (V:ℕ) (hV:V ≤ ⌊Y⌋₊) :
    xbd E z Y =
      (∑ v ∈ Ioc 0 V,xad E z v*xbZ z (Y/v)) +
        xbP E z ⌊Y⌋₊ V:=by
  unfold xbd
  rw [xkj,
    ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le V) hV,sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  congr 1
  apply sum_congr rfl
  intro v _
  simp only [xbZ,Nat.floor_div_natCast]
theorem xkW (E:Finset ℕ) (c:ℕ → ℝ)
    (z Y:ℝ) (H V:ℕ) {C:ℝ} (hC:0 ≤ C) (hY:1 < Y)
    (hz:z ≤ 1)
    (hSD : ∀ X:ℝ,3 ≤ X →
      |xbZ z X - X*xbQ c z H (Real.log X)| ≤
        C*X*(Real.log X)^(z - 2 - H))
    (hsize : ∀ v ∈ Ioc 0 V,3 ≤ Y/(v:ℝ))
    (hlog : ∀ v ∈ Ioc 0 V,Real.log Y/2 ≤ Real.log (Y/(v:ℝ))) :
    |(∑ v ∈ Ioc 0 V,xad E z v*xbZ z (Y/v)) -
      Y * ∑ v ∈ Ioc 0 V,xad E z v/(v:ℝ) *
        xbQ c z H (Real.log (Y/v))| ≤
      C*Y*(Real.log Y/2)^(z - 2 - H) *
        ∑ v ∈ Ioc 0 V,|xad E z v| / (v:ℝ):=by
  have hlogpos:0 < Real.log Y/2:=div_pos (Real.log_pos hY) (by norm_num)
  have hexp:z - 2 - (H:ℝ) ≤ 0:=by linarith [Nat.cast_nonneg H (α:=ℝ)]
  have heq:(∑ v ∈ Ioc 0 V,xad E z v*xbZ z (Y/v)) -
      Y * ∑ v ∈ Ioc 0 V,xad E z v/(v:ℝ) *
        xbQ c z H (Real.log (Y/v)) =
      ∑ v ∈ Ioc 0 V,xad E z v *
        (xbZ z (Y/v) -
          (Y/v)*xbQ c z H (Real.log (Y/v))):=by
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
theorem xkd
    (hSD:PublishedInputs.xaA) {z:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) :
    ∃ c:ℕ → ℝ,c 0 = xaj z ∧ 0 < c 0 ∧
      ∀ H:ℕ,∃ C:ℝ,0 ≤ C ∧ ∀ (E:Finset ℕ) (Y:ℝ) (V:ℕ),
        1 < Y → V ≤ ⌊Y⌋₊ →
        (∀ v ∈ Ioc 0 V,3 ≤ Y/(v:ℝ)) →
        (∀ v ∈ Ioc 0 V,Real.log Y/2 ≤ Real.log (Y/(v:ℝ))) →
        |xbd E z Y -
          Y * ∑ v ∈ Ioc 0 V,xad E z v/(v:ℝ) *
            xbQ c z H (Real.log (Y/v))| ≤
          C*Y*(Real.log Y/2)^(z - 2 - H) *
            (∑ v ∈ Ioc 0 V,|xad E z v| / (v:ℝ)) +
              |xbP E z ⌊Y⌋₊ V|:=by
  obtain ⟨c,hc0,hcpos,horders⟩:=hSD z hz
  refine ⟨c,hc0,hcpos,fun H => ?_⟩
  obtain ⟨C,hC,hbound⟩:=horders H
  refine ⟨C,hC,fun E Y V hY hV hsize hlog => ?_⟩
  have hz1:z ≤ 1:=by rcases hz with rfl | rfl <;> norm_num
  have hsmall:=xkW E c z Y H V hC hY hz1 hbound hsize hlog
  rw [xke E z Y V hV]
  calc
    _ = |((∑ v ∈ Ioc 0 V,xad E z v*xbZ z (Y/v)) -
        Y * ∑ v ∈ Ioc 0 V,xad E z v/(v:ℝ) *
          xbQ c z H (Real.log (Y/v))) +
            xbP E z ⌊Y⌋₊ V|:=by congr 1; ring
    _ ≤ _:=(abs_add_le _ _).trans (add_le_add hsmall (le_refl _))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xig (k:ℕ) {v V ε:ℝ}
    (hv:1 ≤ v) (hV:0 < V) (hVv:V ≤ v) (hε:0 < ε) :
    (Real.log v)^k ≤
      ((k.factorial:ℝ)/(ε/2)^k/V^(ε/2))*v^ε:=by
  have hhalf:0 < ε/2:=by positivity
  have hv0:0 < v:=lt_of_lt_of_le zero_lt_one hv
  have hcut:=Real.rpow_le_rpow hV.le hVv hhalf.le
  have hlog:=xeq k hv hhalf
  have hfact:0 ≤ (k.factorial:ℝ)/(ε/2)^k:=by positivity
  have hmul:=mul_le_mul hlog hcut (Real.rpow_nonneg hV.le _) (mul_nonneg hfact
    (Real.rpow_nonneg hv0.le _))
  have hsquare:v^(ε/2)*v^(ε/2) = v^ε:=by
    rw [← Real.rpow_add hv0]
    congr 1
    ring
  have hquot:=(le_div_iff₀ (Real.rpow_pos_of_pos hV _)).mpr hmul
  calc
    _ ≤ (((k.factorial:ℝ)/(ε/2)^k*v^(ε/2))*v^(ε/2)) /
        V^(ε/2):=hquot
    _ = _:=by rw [mul_assoc,hsquare]; ring
theorem xgh (E:Finset ℕ) (z:ℝ) (k:ℕ)
    {n:ℕ} {V ε:ℝ} (hV:0 < V) (hn:V ≤ n) (hε:0 < ε) :
    ‖xbl E z k n‖ ≤
      ((k.factorial:ℝ)/(ε/2)^k/V^(ε/2)) *
        (|xad E z n| / (n:ℝ)^(1 - ε)):=by
  have hn0:(0:ℝ) < n:=hV.trans_le hn
  have hnNat:0 < n:=by exact_mod_cast hn0
  have hn1:(1:ℝ) ≤ n:=by exact_mod_cast hnNat
  rw [xdj]
  calc
    _ ≤ (|xad E z n| / (n:ℝ)) *
        (((k.factorial:ℝ)/(ε/2)^k/V^(ε/2))*(n:ℝ)^ε):=
      mul_le_mul_of_nonneg_left (xig k hn1 hV hn hε) (by positivity)
    _ = _:=by
      rw [Real.rpow_sub hn0,Real.rpow_one]
      field_simp
theorem xgf
    (hM:PublishedInputs.xaf) :
    ∃ A:ℝ,0 < A ∧ ∀ (P V:ℕ) (z:ℝ) (k:ℕ),
      2 ≤ P → 1 ≤ Real.log P → 0 < V → 0 ≤ z → z ≤ 1/2 →
      |xbg (Nat.primesLE P) z k -
        ∑ n ∈ range (V+1),xbl (Nat.primesLE P) z k n| ≤
          ((k.factorial:ℝ)/((1/Real.log P)/2)^k /
            (V:ℝ)^((1/Real.log P)/2)) *
              (A*(Real.log P)^(Real.exp 1)):=by
  obtain ⟨A,hA,hbound⟩:=xdb hM
  refine ⟨A,hA,fun P V z k hP hlog hV hz hzhalf => ?_⟩
  let E:=Nat.primesLE P
  let ε:=1/Real.log (P:ℝ)
  let D:=(k.factorial:ℝ)/(ε/2)^k/(V:ℝ)^(ε/2)
  let f:=xbl E z k
  let g:=fun n:ℕ => |xad E z n| / (n:ℝ)^(1 - ε)
  have hε:0 < ε:=by dsimp [ε]; positivity
  have hε1:ε ≤ 1:=by
    dsimp [ε]
    exact (div_le_one (by linarith)).mpr hlog
  have hVreal:(0:ℝ) < V:=by exact_mod_cast hV
  have hD:0 ≤ D:=by dsimp [D]; positivity
  have hg:Summable g:=
    (xdy E hz (by linarith) (by linarith:0 ≤ 1 - ε)).summable
  have hf:=xdQ E hz (by linarith) k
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
    exact xgh E z k hVreal (by exact_mod_cast hnV.le) hε
  have htotal:(∑' n,g n) ≤ A*(Real.log P)^(Real.exp 1):=by
    apply hg.tsum_le_of_sum_le
    intro S
    exact hbound P S z hP hlog hz hzhalf
  have hsplit:=hf.of_norm.sum_add_tsum_subtype_compl (range (V+1))
  have heq:xbg E z k - ∑ n ∈ range (V+1),f n =
      ∑' n : {n // n ∉ range (V+1)},f n:=by
    change (∑' n,f n) - _ = _
    linarith [hsplit]
  change |xbg E z k - ∑ n ∈ range (V+1),f n| ≤ D*_
  rw [heq,← Real.norm_eq_abs]
  calc
    _ ≤ ∑' n : {n // n ∉ range (V+1)},‖f n‖:=norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n:ℕ,D*g n:=hcomparison
    _ = D * ∑' n,g n:=hg.tsum_mul_left D
    _ ≤ _:=mul_le_mul_of_nonneg_left htotal hD
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xch (E:Finset ℕ) (z:ℝ) (V k:ℕ):ℝ:=
  ∑ v ∈ Ioc 0 V,xbl E z k v
theorem xlD (E:Finset ℕ) (z:ℝ) (V k:ℕ) :
    xch E z V k = ∑ v ∈ range (V+1),xbl E z k v:=by
  have hset:insert 0 (Ioc 0 V) = range (V+1):=by
    ext n
    simp only [mem_insert,mem_Ioc,mem_range]
    omega
  rw [← hset,sum_insert (by simp)]
  simp [xch,xbl]
theorem xgi (E:Finset ℕ) (z a L:ℝ) (V H:ℕ) :
    (∑ k ∈ range (H+1),xan a k*xch E z V k*L^(a - k)) =
      ∑ v ∈ Ioc 0 V,xad E z v/(v:ℝ) *
        ∑ k ∈ range (H+1),xan a k*(Real.log v)^k*L^(a - k):=by
  unfold xch xbl
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro k _
  ring
theorem xgj
    (hM:PublishedInputs.xaf) :
    ∃ A:ℝ,0 < A ∧ ∀ (z a:ℝ) (H:ℕ),0 ≤ z → z ≤ 1/2 →
      ∃ C:ℝ,0 ≤ C ∧ ∀ (P V:ℕ) (L:ℝ),
        2 ≤ P → 1 ≤ Real.log P → 0 < V → 0 < L →
        (∀ v ∈ Ioc 0 V,Real.log v ≤ L/2) →
        |(∑ v ∈ Ioc 0 V,xad (Nat.primesLE P) z v/(v:ℝ) *
            (L - Real.log v)^a) -
          ∑ k ∈ range (H+1),xan a k *
            xbg (Nat.primesLE P) z k*L^(a - k)| ≤
          C*L^(a - (H+1))*(Real.log P)^(Real.exp 1+(H+1:ℕ)) +
            A*(Real.log P)^(Real.exp 1) *
              ∑ k ∈ range (H+1),|xan a k| * L^(a - k) *
                ((k.factorial:ℝ)/((1/Real.log P)/2)^k /
                  (V:ℝ)^((1/Real.log P)/2)):=by
  obtain ⟨A,hA,htail⟩:=xgf hM
  obtain ⟨B,hB,hmom⟩:=xcZ hM
  refine ⟨A,hA,fun z a H hz hzhalf => ?_⟩
  obtain ⟨C₀,hC₀,hunit⟩:=xks a H
  refine ⟨C₀*B*((H+1).factorial:ℝ),by positivity,
    fun P V L hP hlog hV hL hsmall => ?_⟩
  let E:=Nat.primesLE P
  let T:=∑ k ∈ range (H+1),xan a k*xch E z V k*L^(a - k)
  let F:=∑ k ∈ range (H+1),xan a k*xbg E z k*L^(a - k)
  have hfirst : |(∑ v ∈ Ioc 0 V,xad E z v/(v:ℝ) *
      (L - Real.log v)^a) - T| ≤
      C₀*L^(a - (H+1)) *
        ∑ v ∈ Ioc 0 V,|xad E z v| / (v:ℝ)*(Real.log v)^(H+1):=by
    dsimp only [T]
    rw [xgi,← sum_sub_distrib,mul_sum]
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
    rw [← xlD,abs_sub_comm] at hk
    have heq:xan a k*xch E z V k*L^(a - k) -
        xan a k*xbg E z k*L^(a - k) =
        (xan a k*L^(a - k)) *
          (xch E z V k - xbg E z k):=by ring
    rw [heq,abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hL _)]
    exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans_eq (by ring)
  have heq:(∑ v ∈ Ioc 0 V,xad E z v/(v:ℝ) *
      (L - Real.log v)^a) - F =
      ((∑ v ∈ Ioc 0 V,xad E z v/(v:ℝ)*(L - Real.log v)^a) - T) +
        (T - F):=by ring
  change |(∑ v ∈ Ioc 0 V,xad E z v/(v:ℝ)*(L - Real.log v)^a) - F| ≤ _
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add hfirst' hsecond)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xcq (A C a:ℝ) (H P V:ℕ) (L:ℝ):ℝ:=
  C*L^(a - (H+1))*(Real.log P)^(Real.exp 1+(H+1:ℕ)) +
    A*(Real.log P)^(Real.exp 1) *
      ∑ k ∈ range (H+1),|xan a k| * L^(a - k) *
        ((k.factorial:ℝ)/((1/Real.log P)/2)^k /
          (V:ℝ)^((1/Real.log P)/2))
theorem xiK {A C a L:ℝ} {H P V:ℕ}
    (hA:0 ≤ A) (ha:a ≤ 0) (hL:1 ≤ L)
    (hlog:1 ≤ Real.log P) (hV:0 < V) :
    xcq A C a H P V L ≤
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
    have hkH:k ≤ H:=by simpa only [mem_range,Nat.lt_succ_iff] using hk
    have hpow:(Real.log P)^k ≤ (Real.log P)^H:=pow_le_pow_right₀ hlog hkH
    have hunit:L^(a - k) ≤ 1:=
      Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith [Nat.cast_nonneg k (α:=ℝ)])
    have hc:0 ≤ |xan a k| * (k.factorial:ℝ)*2^k:=by positivity
    calc
      _ = (|xan a k| * (k.factorial:ℝ)*2^k) *
          ((Real.log P)^k*L^(a - k))/(V:ℝ)^((1/Real.log P)/2):=by
        simp only [div_pow,one_pow]
        field_simp
      _ ≤ _:=by
        apply div_le_div_of_nonneg_right _ hVpow.le
        apply mul_le_mul_of_nonneg_left _ hc
        simpa using mul_le_mul hpow hunit (Real.rpow_nonneg hL0.le _) (by positivity:(0:ℝ) ≤ (Real.log P)^H)
  unfold xcq
  refine add_le_add (le_refl _) ?_
  calc
    _ ≤ A*(Real.log P)^(Real.exp 1) *
        ((∑ k ∈ range (H+1),|xan a k| * (k.factorial:ℝ)*2^k) *
          (Real.log P)^H/(V:ℝ)^((1/Real.log P)/2)):=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hA (Real.rpow_nonneg hlog0.le _))
    _ = _:=by
      rw [Real.rpow_add hlog0,Real.rpow_natCast]
      ring
theorem xgk (c:ℕ → ℝ) (E:Finset ℕ)
    (z Y:ℝ) (H V:ℕ) (hY:0 < Y) :
    (∑ v ∈ Ioc 0 V,xad E z v/(v:ℝ) *
      xbQ c z H (Real.log (Y/v))) =
      ∑ j ∈ range (H+1),c j * ∑ v ∈ Ioc 0 V,
        xad E z v/(v:ℝ)*(Real.log Y - Real.log v)^(z - 1 - j):=by
  unfold xbQ
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro v hv
  have hv0:(0:ℝ) < v:=by exact_mod_cast (mem_Ioc.mp hv).1
  rw [Real.log_div hY.ne' hv0.ne']
  ring
theorem xil
    (hSD:PublishedInputs.xaA)
    (hM:PublishedInputs.xaf) {z:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) :
    ∃ c:ℕ → ℝ,c 0 = xaj z ∧ 0 < c 0 ∧
      ∃ A:ℝ,0 < A ∧ ∀ H:ℕ,∃ Csd:ℝ,∃ C:ℕ → ℝ,
        0 ≤ Csd ∧ (∀ j,0 ≤ C j) ∧ ∀ (P V:ℕ) (Y:ℝ),
          2 ≤ P → 1 ≤ Real.log P → 0 < V → 9 ≤ Y → (V:ℝ)^2 ≤ Y →
          |xbd (Nat.primesLE P) z Y -
            Y * ∑ ν ∈ range (H+1),xaN c (Nat.primesLE P) z ν *
              (Real.log Y)^(z - 1 - ν)| ≤
            Csd*Y*(Real.log Y/2)^(z - 2 - H) *
              (∑ v ∈ Ioc 0 V,|xad (Nat.primesLE P) z v| / (v:ℝ)) +
              |xbP (Nat.primesLE P) z ⌊Y⌋₊ V| +
              Y * ∑ j ∈ range (H+1),|c j| *
                xcq A (C j) (z - 1 - j) (H - j) P V (Real.log Y):=by
  obtain ⟨c,hc0,hcpos,hclassical⟩:=xkd hSD hz
  obtain ⟨A,hA,hexp⟩:=xgj hM
  have hz0:0 ≤ z:=by rcases hz with rfl | rfl <;> norm_num
  have hzhalf:z ≤ 1/2:=by rcases hz with rfl | rfl <;> norm_num
  refine ⟨c,hc0,hcpos,A,hA,fun H => ?_⟩
  obtain ⟨Csd,hCsd,hraw⟩:=hclassical H
  have hexists:=fun j:ℕ => hexp z (z - 1 - j) (H - j) hz0 hzhalf
  choose C hC hpower using hexists
  refine ⟨Csd,C,hCsd,hC,fun P V Y hP hlogP hV hY hV2 => ?_⟩
  have hY0:0 < Y:=by linarith
  have hY1:1 < Y:=by linarith
  have hL:0 < Real.log Y:=Real.log_pos hY1
  obtain ⟨hVfloor,hcut⟩:=xeU hY hV2
  have hsmall : ∀ v ∈ Ioc 0 V,Real.log v ≤ Real.log Y/2:=by
    intro v hv
    have hv0:(0:ℝ) < v:=by exact_mod_cast (mem_Ioc.mp hv).1
    have hh:=(hcut v hv).2
    rw [Real.log_div hY0.ne' hv0.ne'] at hh
    linarith
  let W:=∑ v ∈ Ioc 0 V,xad (Nat.primesLE P) z v/(v:ℝ) *
    xbQ c z H (Real.log (Y/v))
  let Q:=∑ ν ∈ range (H+1),xaN c (Nat.primesLE P) z ν *
    (Real.log Y)^(z - 1 - ν)
  have hfirst:=hraw (Nat.primesLE P) Y V hY1 hVfloor
    (fun v hv => (hcut v hv).1) (fun v hv => (hcut v hv).2)
  have hsecond : |W - Q| ≤ ∑ j ∈ range (H+1),|c j| *
      xcq A (C j) (z - 1 - j) (H - j) P V (Real.log Y):=by
    dsimp [W,Q]
    rw [xgk c _ z Y H V hY0,
      xjR,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j hj
    rw [← mul_sub,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact hpower j P V (Real.log Y) hP hlogP hV hL hsmall
  have heq:xbd (Nat.primesLE P) z Y - Y*Q =
      (xbd (Nat.primesLE P) z Y - Y*W)+Y*(W - Q):=by ring
  change |xbd (Nat.primesLE P) z Y - Y*Q| ≤ _
  rw [heq]
  calc
    _ ≤ |xbd (Nat.primesLE P) z Y - Y*W| + |Y*(W - Q)|:=
      abs_add_le _ _
    _ = |xbd (Nat.primesLE P) z Y - Y*W| + Y * |W - Q|:=by
      rw [abs_mul,abs_of_pos hY0]
    _ ≤ _:=add_le_add hfirst (mul_le_mul_of_nonneg_left hsecond hY0.le)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xcQ (a:ℝ) (H:ℕ):ℝ:=
  ∑ k ∈ range (H+1),|xan a k| * (k.factorial:ℝ)*2^k
theorem xet (a:ℝ) (H:ℕ) :
    0 ≤ xcQ a H:=sum_nonneg (fun _ _ => by positivity)
theorem xiL {A C z L:ℝ} {H j P V:ℕ}
    (hA:0 ≤ A) (hC:0 ≤ C) (hz:z ≤ 1) (hj:j ≤ H)
    (hL:1 ≤ L) (hlog:1 ≤ Real.log P) (hV:0 < V) :
    xcq A C (z - 1 - j) (H - j) P V L ≤
      C*L^(z - 2 - H)*(Real.log P)^(Real.exp 1+(H+1:ℕ)) +
        A*xcQ (z - 1 - j) (H - j) *
          (Real.log P)^(Real.exp 1+H)/(V:ℝ)^((1/Real.log P)/2):=by
  have hj0:(0:ℝ) ≤ j:=Nat.cast_nonneg j
  have hsub:((H - j:ℕ):ℝ) = H - j:=Nat.cast_sub hj
  have hexp:z - 1 - j - ((H - j:ℕ)+1) = z - 2 - H:=by
    rw [hsub]
    ring
  have hpow1:(Real.log P)^(Real.exp 1+(H - j+1:ℕ)) ≤
      (Real.log P)^(Real.exp 1+(H+1:ℕ)):=by
    apply Real.rpow_le_rpow_of_exponent_le hlog
    have hcast:((H - j+1:ℕ):ℝ) ≤ (H+1:ℕ):=by
      exact_mod_cast Nat.add_le_add_right (Nat.sub_le H j) 1
    linarith
  have hpow2:(Real.log P)^(Real.exp 1+(H - j:ℕ)) ≤
      (Real.log P)^(Real.exp 1+H):=by
    apply Real.rpow_le_rpow_of_exponent_le hlog
    have hcast:((H - j:ℕ):ℝ) ≤ H:=by exact_mod_cast Nat.sub_le H j
    linarith
  have h:=xiK (C:=C) (H:=H - j) hA (by linarith:z - 1 - j ≤ 0) hL hlog hV
  rw [hexp] at h
  refine h.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left hpow1 (by positivity)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hpow2
      (mul_nonneg hA (xet _ _))
theorem xin
    (hSD:PublishedInputs.xaA)
    (hM:PublishedInputs.xaf) {z:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) :
    ∃ c:ℕ → ℝ,c 0 = xaj z ∧ 0 < c 0 ∧
      ∀ H:ℕ,∃ K:ℝ,0 ≤ K ∧ ∀ (P V:ℕ) (Y:ℝ),
        2 ≤ P → 1 ≤ Real.log P → 0 < V → 9 ≤ Y → 1 ≤ Real.log Y →
        (V:ℝ)^2 ≤ Y →
        |xbd (Nat.primesLE P) z Y -
          Y * ∑ ν ∈ range (H+1),xaN c (Nat.primesLE P) z ν *
            (Real.log Y)^(z - 1 - ν)| ≤
          Y*K*((Real.log Y)^(z - 2 - H) *
            (Real.log P)^(Real.exp 1+(H+1:ℕ)) +
            (Real.log P)^(Real.exp 1+H)/(V:ℝ)^((1/Real.log P)/2)):=by
  obtain ⟨c,hc0,hcpos,A,hA,hraw⟩:=xil hSD hM hz
  obtain ⟨M,hMpos,hmom⟩:=xcZ hM
  obtain ⟨T,hTpos,htail⟩:=xjW hM
  have hz0:0 ≤ z:=by rcases hz with rfl | rfl <;> norm_num
  have hzhalf:z ≤ 1/2:=by rcases hz with rfl | rfl <;> norm_num
  refine ⟨c,hc0,hcpos,fun H => ?_⟩
  obtain ⟨Csd,C,hCsd,hC,hbound⟩:=hraw H
  let E:=Csd*M*(2:ℝ)^(-(z - 2 - H))
  let F:=∑ j ∈ range (H+1),|c j| * C j
  let G:=∑ j ∈ range (H+1),|c j| * A*xcQ (z - 1 - j) (H - j)
  have hE:0 ≤ E:=by dsimp [E]; positivity
  have hF:0 ≤ F:=sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (hC j))
  have hG:0 ≤ G:=sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) hA.le) (xet _ _))
  refine ⟨E+F+T+G,by positivity,fun P V Y hP hlog hV hY hLY hV2 => ?_⟩
  let L:=Real.log Y
  let U:=L^(z - 2 - H)*(Real.log P)^(Real.exp 1+(H+1:ℕ))
  let W:=(Real.log P)^(Real.exp 1+H)/(V:ℝ)^((1/Real.log P)/2)
  have hL:0 < L:=by dsimp [L]; linarith
  have hlog0:0 < Real.log P:=by linarith
  have hY0:0 ≤ Y:=by linarith
  have hU:0 ≤ U:=by dsimp [U]; positivity
  have hW:0 ≤ W:=by dsimp [W]; positivity
  have hm:=hmom P (Ioc 0 V) z 0 hP hlog hz0 hzhalf
  simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,Nat.cast_zero,add_zero] at hm
  have hlogpow:(Real.log P)^(Real.exp 1) ≤
      (Real.log P)^(Real.exp 1+(H+1:ℕ)):=by
    apply Real.rpow_le_rpow_of_exponent_le hlog
    have hn:(0:ℝ) ≤ (H+1:ℕ):=Nat.cast_nonneg _
    linarith
  have hclassical:Csd*Y*(L/2)^(z - 2 - H) *
      (∑ v ∈ Ioc 0 V,|xad (Nat.primesLE P) z v| / (v:ℝ)) ≤
      Y*E*U:=by
    calc
      _ ≤ Csd*Y*(L/2)^(z - 2 - H) *
          (M*(Real.log P)^(Real.exp 1)):=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ Csd*Y*(L/2)^(z - 2 - H) *
          (M*(Real.log P)^(Real.exp 1+(H+1:ℕ))):=by gcongr
      _ = _:=by
        dsimp [E,U]
        rw [Real.div_rpow hL.le (by norm_num:(0:ℝ) ≤ 2),
          Real.rpow_neg (by norm_num:(0:ℝ) ≤ 2)]
        ring
  have htail' : |xbP (Nat.primesLE P) z ⌊Y⌋₊ V| ≤ Y*T*W:=by
    have h:=htail P ⌊Y⌋₊ V z hP hlog hV hz0 hzhalf
    have hV1:(1:ℝ) ≤ V:=by exact_mod_cast hV
    have hp:(V:ℝ)^((1/Real.log P)/2) ≤ (V:ℝ)^(1/Real.log P):=by
      apply Real.rpow_le_rpow_of_exponent_le hV1
      have hpos:0 < 1/Real.log P:=by positivity
      linarith
    have hlogpow' : (Real.log P)^(Real.exp 1) ≤
        (Real.log P)^(Real.exp 1+H):=by
      apply Real.rpow_le_rpow_of_exponent_le hlog
      linarith [Nat.cast_nonneg H (α:=ℝ)]
    calc
      _ ≤ (⌊Y⌋₊ : ℝ)/(V:ℝ)^(1/Real.log P) *
          (T*(Real.log P)^(Real.exp 1)):=h
      _ ≤ Y/(V:ℝ)^((1/Real.log P)/2) *
          (T*(Real.log P)^(Real.exp 1+H)):=by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · exact div_le_div₀ (by positivity) (Nat.floor_le hY0) (by positivity) hp
        · exact mul_le_mul_of_nonneg_left hlogpow' hTpos.le
      _ = _:=by dsimp [W]; ring
  have hpowers:(∑ j ∈ range (H+1),|c j| *
      xcq A (C j) (z - 1 - j) (H - j) P V L) ≤ F*U+G*W:=by
    calc
      _ ≤ ∑ j ∈ range (H+1),|c j| * (C j*U +
          A*xcQ (z - 1 - j) (H - j)*W):=by
        apply sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hjH:j ≤ H:=by simpa only [mem_range,Nat.lt_succ_iff] using hj
        simpa only [U,W,mul_div_assoc,mul_assoc] using
          xiL hA.le (hC j) (by linarith:z ≤ 1) hjH hLY hlog hV
      _ = _:=by
        dsimp [F,G]
        simp only [mul_add,sum_add_distrib,sum_mul]
        apply congrArg₂ (· + ·) <;> apply sum_congr rfl <;> intro j _ <;> ring
  have h:=hbound P V Y hP hlog hV hY hV2
  change _ ≤ Y*(E+F+T+G)*(U+W)
  refine h.trans ?_
  change _+_+Y*_ ≤ _
  have hsum:=add_le_add (add_le_add hclassical htail')
    (mul_le_mul_of_nonneg_left hpowers hY0)
  refine hsum.trans ?_
  nlinarith [mul_nonneg hY0 (mul_nonneg (add_nonneg hE hF) hW),
    mul_nonneg hY0 (mul_nonneg (add_nonneg hTpos.le hG) hU)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Asymptotics
open scoped Topology
theorem xkm {a K C:ℝ}
    (ha:0 < a) (hK:0 < K) (hC:0 ≤ C) (D:ℝ) :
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
    have hlogpow:Real.log B ≤ B^(a/2):=by
      simpa only [Real.norm_eq_abs,abs_of_pos hlog,
        abs_of_pos (Real.rpow_pos_of_pos hB0 _),one_mul] using hs
    have hlogB:Real.log B ≤ B:=by linarith [Real.log_le_sub_one_of_pos hB0]
    have hlogC:(Real.log B)^C ≤ B^C:=
      Real.rpow_le_rpow hlog.le hlogB hC
    have hden:K*Real.log B ≤ K*B^(a/2):=
      mul_le_mul_of_nonneg_left hlogpow hK.le
    have hquot:(1/K)*B^(a/2) ≤ B^a/(K*Real.log B):=by
      calc
        _ = B^a/(K*B^(a/2)):=by
          have hsquare:B^a = B^(a/2)*B^(a/2):=by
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
      _ ≤ (B^D*B^C)*Real.exp (-(1/K)*B^(a/2)):=
        mul_le_mul (mul_le_mul_of_nonneg_left hlogC (Real.rpow_nonneg hB0.le _))
          hexp (Real.exp_pos _).le (by positivity)
      _ = _:=by rw [← Real.rpow_add hB0]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def xaJ (Y:ℝ):ℕ:=⌊Real.exp (Real.log Y/2)⌋₊
theorem xcW {Y:ℝ} (hY:0 < Y) (hL:16 ≤ Real.log Y) :
    0 < xaJ Y ∧ (xaJ Y:ℝ)^2 ≤ Y ∧
      Real.log Y/4 ≤ Real.log (xaJ Y):=by
  let t:=Real.exp (Real.log Y/2)
  have ht0:0 < t:=Real.exp_pos _
  have ht2:2 ≤ t:=by
    have h:=Real.add_one_le_exp (Real.log Y/2)
    dsimp [t]
    linarith
  have ht1:1 ≤ t:=by linarith
  have hV:0 < xaJ Y:=Nat.floor_pos.mpr ht1
  have hVle:(xaJ Y:ℝ) ≤ t:=Nat.floor_le ht0.le
  have hVhalf:t/2 ≤ (xaJ Y:ℝ):=by
    have h:=Nat.lt_floor_add_one t
    change t < (xaJ Y:ℝ)+1 at h
    linarith
  refine ⟨hV,?_,?_⟩
  · have heq:t^2 = Y:=by
      dsimp [t]
      rw [sq,← Real.exp_add,add_halves,Real.exp_log hY]
    have hV0:(0:ℝ) ≤ xaJ Y:=Nat.cast_nonneg _
    nlinarith
  · have h:=Real.log_le_log (div_pos ht0 (by norm_num)) hVhalf
    rw [Real.log_div ht0.ne' (by norm_num:(2:ℝ) ≠ 0),Real.log_exp] at h
    have hlog2:=Real.log_two_lt_d9
    linarith
theorem xkk {Y:ℝ} {P:ℕ}
    (hY:0 < Y) (hL:16 ≤ Real.log Y) (hP:0 < Real.log P) :
    1/(xaJ Y:ℝ)^((1/Real.log P)/2) ≤
      Real.exp (-(Real.log Y/(8*Real.log P))):=by
  obtain ⟨hV,_,hlogV⟩:=xcW hY hL
  have hV0:(0:ℝ) < xaJ Y:=by exact_mod_cast hV
  rw [Real.rpow_def_of_pos hV0,one_div,← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have h:=mul_le_mul_of_nonneg_right hlogV
    (show 0 ≤ (1/Real.log P)/2 by positivity)
  have heq:(Real.log Y/4)*((1/Real.log P)/2) =
      Real.log Y/(8*Real.log P):=by ring
  rw [heq] at h
  linarith
theorem xim
    (hSD:PublishedInputs.xaA)
    (hM:PublishedInputs.xaf) {z:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) :
    ∃ c:ℕ → ℝ,c 0 = xaj z ∧ 0 < c 0 ∧
      ∀ H:ℕ,∃ K:ℝ,0 ≤ K ∧ ∀ (P:ℕ) (Y:ℝ),
        2 ≤ P → 1 ≤ Real.log P → 9 ≤ Y → 16 ≤ Real.log Y →
        |xbd (Nat.primesLE P) z Y -
          Y * ∑ ν ∈ range (H+1),xaN c (Nat.primesLE P) z ν *
            (Real.log Y)^(z - 1 - ν)| ≤
          Y*K*((Real.log Y)^(z - 2 - H) *
            (Real.log P)^(Real.exp 1+(H+1:ℕ)) +
            (Real.log P)^(Real.exp 1+H) *
              Real.exp (-(Real.log Y/(8*Real.log P)))):=by
  obtain ⟨c,hc0,hcpos,horders⟩:=xin hSD hM hz
  refine ⟨c,hc0,hcpos,fun H => ?_⟩
  obtain ⟨K,hK,hbound⟩:=horders H
  refine ⟨K,hK,fun P Y hP hlog hY hL => ?_⟩
  have hY0:0 < Y:=by linarith
  obtain ⟨hV,hV2,_⟩:=xcW hY0 hL
  refine (hbound P (xaJ Y) Y hP hlog hV hY (by linarith) hV2).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hY0.le hK)
  apply add_le_add (le_refl _)
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (xkk hY0 hL (by linarith))
    (Real.rpow_nonneg (by linarith) _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xbD (z:ℝ) (H:ℕ) (B:ℝ):ℝ:=
  (B^(89/100:ℝ))^(z - 2 - H) *
      (1000*Real.log B)^(Real.exp 1+(H+1:ℕ)) +
    (1000*Real.log B)^(Real.exp 1+H) *
      Real.exp (-(B^(89/100:ℝ)/(8000*Real.log B)))
theorem xeG {z D:ℝ} {H:ℕ}
    (hH:D+(89/100:ℝ)*(z - 2 - H) < 0) :
    Tendsto (fun B:ℝ => B^D*xbD z H B) atTop (𝓝 0):=by
  let a:ℝ:=D+(89/100:ℝ)*(z - 2 - H)
  let C:ℝ:=Real.exp 1+(H+1:ℕ)
  have ha:0 < -a:=by dsimp [a]; linarith
  have hfirst:=(xdq C ha).const_mul ((1000:ℝ)^C)
  have hsecond:=(xkm (by norm_num:(0:ℝ) < 89/100)
    (by norm_num:(0:ℝ) < 8000)
    (by positivity:0 ≤ Real.exp 1+H) D).const_mul
      ((1000:ℝ)^(Real.exp 1+H))
  have hsum:=hfirst.add hsecond
  simp only [mul_zero,add_zero] at hsum
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with B hB
  have hB0:0 < B:=by linarith
  have hlog:0 ≤ Real.log B:=(Real.log_pos hB).le
  dsimp [xbD,a,C]
  rw [Real.mul_rpow (by norm_num:(0:ℝ) ≤ 1000) hlog,
    Real.mul_rpow (by norm_num:(0:ℝ) ≤ 1000) hlog,
    Real.rpow_neg hB0.le,div_inv_eq_mul,← Real.rpow_mul hB0.le]
  rw [mul_add,← mul_assoc (B^D),← Real.rpow_add hB0]
  congr 1 <;> ring
theorem xeH {z Y:ℝ} {B H:ℕ}
    (hB:1 < B) (hz:z ≤ 1) (hY:(B:ℝ)^(89/100:ℝ) ≤ Real.log Y) :
    (Real.log Y)^(z - 2 - H) *
        (Real.log (xab B))^(Real.exp 1+(H+1:ℕ)) +
      (Real.log (xab B))^(Real.exp 1+H) *
        Real.exp (-(Real.log Y/(8*Real.log (xab B)))) ≤
      xbD z H B:=by
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  have hB0:(0:ℝ) < B:=by linarith
  have hlog:0 < Real.log B:=Real.log_pos hBreal
  have hcut:Real.log (xab B) = 1000*Real.log B:=by
    simp only [xab,Nat.cast_pow,Real.log_pow]
    norm_num
  have hexp:z - 2 - (H:ℝ) ≤ 0:=by linarith [Nat.cast_nonneg H (α:=ℝ)]
  have hpow:=Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hB0 _) hY hexp
  rw [hcut]
  unfold xbD
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by positivity) _)
  · apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
    apply Real.exp_le_exp.mpr
    have hdiv:=div_le_div_of_nonneg_right hY (by positivity:0 ≤ 8000*Real.log B)
    convert! neg_le_neg hdiv using 1
    congr 1
    ring
theorem xij
    (hSD:PublishedInputs.xaA)
    (hM:PublishedInputs.xaf) {z:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) (D:ℝ) :
    ∃ c:ℕ → ℝ,c 0 = xaj z ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K:ℝ,0 ≤ K ∧ ∀ᶠ B:ℕ in atTop,∀ Y:ℝ,
        (B:ℝ)^(89/100:ℝ) ≤ Real.log Y → 9 ≤ Y →
        |xbd (Nat.primesLE (xab B)) z Y -
          Y * ∑ ν ∈ range (H+1),
            xaN c (Nat.primesLE (xab B)) z ν *
              (Real.log Y)^(z - 1 - ν)| ≤ K*Y*(B:ℝ)^(-D):=by
  obtain ⟨c,hc0,hcpos,horders⟩:=xim hSD hM hz
  obtain ⟨H,hH⟩:=exists_nat_gt (D/(89/100:ℝ))
  have hz1:z ≤ 1:=by rcases hz with rfl | rfl <;> norm_num
  have hgap:D+(89/100:ℝ)*(z - 2 - H) < 0:=by
    have hHD:D < (H:ℝ)*(89/100:ℝ):=
      (div_lt_iff₀ (by norm_num:(0:ℝ) < 89/100)).mp hH
    linarith
  obtain ⟨K,hK,hbound⟩:=horders H
  refine ⟨c,hc0,hcpos,H,K,hK,?_⟩
  have hlim:=(xeG hgap).comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ B:ℕ in atTop,
      (B:ℝ)^D*xbD z H B ≤ 1:=
    hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1))
  have hlarge : ∀ᶠ B:ℕ in atTop,(16:ℝ) ≤ (B:ℝ)^(89/100:ℝ):=
    ((tendsto_rpow_atTop (by norm_num:(0:ℝ) < 89/100)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 16)
  have hP : ∀ᶠ B:ℕ in atTop,2 ≤ xab B:=
    xbJ.eventually (eventually_ge_atTop 2)
  have hlog : ∀ᶠ B:ℕ in atTop,1 ≤ Real.log (xab B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xbJ)).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hsmall,hlarge,hP,hlog,eventually_gt_atTop 1] with B hs hl hp hlogP hB
  intro Y hY hY9
  have hB0:(0:ℝ) < B:=by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have henv:xbD z H B ≤ (B:ℝ)^(-D):=by
    rw [Real.rpow_neg hB0.le,← one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hB0 D)).mpr (by simpa [mul_comm] using hs)
  calc
    _ ≤ Y*K*((Real.log Y)^(z - 2 - H) *
          (Real.log (xab B))^(Real.exp 1+(H+1:ℕ)) +
        (Real.log (xab B))^(Real.exp 1+H) *
          Real.exp (-(Real.log Y/(8*Real.log (xab B))))):=
      hbound (xab B) Y hp hlogP hY9 (hl.trans hY)
    _ ≤ Y*K*xbD z H B:=
      mul_le_mul_of_nonneg_left (xeH hB hz1 hY)
        (mul_nonneg (by linarith) hK)
    _ ≤ Y*K*(B:ℝ)^(-D):=mul_le_mul_of_nonneg_left henv (by positivity)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xeF (c:ℕ → ℝ) (E:Finset ℕ)
    (z:ℝ) (H:ℕ) {L:ℝ} (hL:0 < L) :
    ContinuousAt (xbs c E z H) L:=by
  apply tendsto_finsetSum
  intro j _
  apply continuousAt_const.mul
  apply ContinuousAt.add
  · exact continuousAt_id.rpow_const (Or.inl hL.ne')
  · exact continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hL.ne'))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xkv (c:ℕ → ℝ) (z:ℝ) (H B:ℕ)
    (hB:0 < B) {a b:ℝ} (ha:0 < a) (hab:a ≤ b) :
    (∫ s in a..b,xbj c z H B s) =
      xam (xaa B) z *
        ∫ t in Real.exp (B*a)..Real.exp (B*b),
          xbs c (Nat.primesLE (xab B)) z H (Real.log t)/t:=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  let D:=xbs c (Nat.primesLE (xab B)) z H
  let f:=fun s:ℝ => Real.exp (B*s)
  let f':=fun s:ℝ => (B:ℝ)*Real.exp (B*s)
  let g:=fun t:ℝ => D (Real.log t)/t
  have hd : ∀ s ∈ Set.uIcc a b,HasDerivAt f (f' s) s:=by
    intro s _
    convert! ((hasDerivAt_id s).const_mul (B:ℝ)).exp using 1 <;> simp [f,f',mul_comm]
  have hc:ContinuousOn f' (Set.uIcc a b):=by dsimp [f']; fun_prop
  have hg:ContinuousOn g (f '' Set.uIcc a b):=by
    rintro t ⟨s,hs,rfl⟩
    rw [Set.uIcc_of_le hab] at hs
    have hs0:0 < s:=ha.trans_le hs.1
    have hpos:0 < f s:=Real.exp_pos _
    have hlog:0 < Real.log (f s):=by dsimp [f]; rw [Real.log_exp]; positivity
    exact (((xeF c _ z H hlog).comp
      (Real.continuousAt_log hpos.ne')).div continuousAt_id hpos.ne').continuousWithinAt
  have hchange:=intervalIntegral.integral_comp_mul_deriv' hd hc hg
  calc
    _ = ∫ s in a..b,xam (xaa B) z*((g ∘ f) s*f' s):=by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le hab] at hs
      have hs0:0 < s:=ha.trans_le hs.1
      rw [xeL c z H B hB hs0]
      dsimp [g,f,f',D]
      rw [Real.log_exp]
      field_simp
    _ = xam (xaa B) z * ∫ s in a..b,(g ∘ f) s*f' s:=
      intervalIntegral.integral_const_mul _ _
    _ = _:=by rw [hchange]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xfo {B:ℕ} {a:ℝ}
    (hB:1 ≤ B) (ha:(B:ℝ)^(-(1/10:ℝ)) ≤ a)
    (hlarge:9 ≤ (B:ℝ)^(9/10:ℝ)) :
    0 < a ∧ 9 ≤ Real.exp (B*a) ∧ (B:ℝ)^(89/100:ℝ) ≤ B*a:=by
  have hB1:(1:ℝ) ≤ B:=by exact_mod_cast hB
  have hB0:(0:ℝ) < B:=lt_of_lt_of_le zero_lt_one hB1
  have hpow:(B:ℝ)*(B:ℝ)^(-(1/10:ℝ)) = (B:ℝ)^(9/10:ℝ):=by
    rw [show (9/10:ℝ) = 1 + -(1/10:ℝ) by norm_num,Real.rpow_add hB0,Real.rpow_one]
  have hBa:(B:ℝ)^(9/10:ℝ) ≤ B*a:=by
    rw [← hpow]
    exact mul_le_mul_of_nonneg_left ha hB0.le
  refine ⟨(Real.rpow_pos_of_pos hB0 _).trans_le ha,?_,?_⟩
  · have h:=Real.add_one_le_exp ((B:ℝ)*a)
    linarith
  · exact (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num:(89/100:ℝ) ≤ 9/10)).trans hBa
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def xbv (hit retained:Bool):ℝ:=
  if hit then xaW (1/2) retained else if retained then 0 else 1
theorem xgW (hit retained:Bool) :
    0 ≤ xbv hit retained:=by
  cases hit <;> cases retained <;> norm_num [xbv,xaW]
theorem xgX (hit:Bool) : ∑ retained,xbv hit retained = 1:=by
  cases hit <;> norm_num [xbv,xaW,Fintype.sum_bool]
theorem xgV (q:ℝ) (b:Bool) :
    (∑ hit,xaW q hit*xbv hit b) = xaW (q/2) b:=by
  cases b <;> simp [xbv,xaW] <;> ring
noncomputable def xaH {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι → ℝ) (x:ι → Bool):ℝ:=xaZ (fun i => xaW (q i)) x
noncomputable def xbB {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x y:ι → Bool):ℝ:=xaZ (fun i => xbv (x i)) y
theorem xdn {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x y:ι → Bool):0 ≤ xbB x y:=
  xdY _ (fun i => xgW (x i)) y
theorem xdV {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x:ι → Bool) : ∑ y,xbB x y = 1:=
  xdZ _ (fun i => xgX (x i))
theorem xfy {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι → ℝ) : ∑ x,xaH q x = 1:=
  xdZ _ (fun i => xfv (q i))
theorem xdI {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι → ℝ) (hq : ∀ i,0 ≤ q i ∧ q i ≤ 1) (x:ι → Bool) :
    0 ≤ xaH q x:=
  xdY _ (fun i => xfu (hq i)) x
theorem xgY {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι → ℝ) (y:ι → Bool) :
    (∑ x,xaH q x*xbB x y) =
      xaH (fun i => q i/2) y:=by
  classical
  simp only [xaH,xbB,xaZ,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i hit => xaW (q i) hit *
    xbv hit (y i))]
  simp_rw [xgV]
noncomputable def xaQ {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x:ι → Bool) (f:(ι → Bool) → ℝ):ℝ:=∑ y,xbB x y*f y
theorem xhb {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι → ℝ) (f:(ι → Bool) → ℝ) :
    (∑ x,xaH q x*xaQ x f) =
      ∑ y,xaH (fun i => q i/2) y*f y:=by
  classical
  unfold xaQ
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [← mul_assoc]
  rw [← Finset.sum_mul,xgY]
noncomputable def xap (Q:Finset ℕ) (y:Q → Bool):ℕ:=
  ∏ p,if y p then p.val else 1
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
section
variable {C E A:Type*} [Fintype C] [Fintype E] [Fintype A] [DecidableEq A]
noncomputable def xcA (v:E → ℝ) (cell:E → Option A) (a:A):ℝ:=
  ∑ e,if cell e = some a then v e else 0
omit [Fintype A] in
theorem xiy (v:E → ℝ) (cell:E → Option A)
    (hv : ∀ e,0 ≤ v e) (a:A):0 ≤ xcA v cell a:=by
  apply Finset.sum_nonneg
  intro e _
  split_ifs <;> [exact hv e; exact le_rfl]
theorem xiz (v:E → ℝ) (cell:E → Option A)
    (hv : ∀ e,0 ≤ v e):(∑ a,xcA v cell a) ≤ ∑ e,v e:=by
  unfold xcA
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e _
  cases h:cell e with
  | none => simpa [h] using hv e
  | some a => simp
end
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def xbq (Q:Finset ℕ):(Q → Bool) → ℝ:=
  xaH (fun p:Q => 1/(p.val:ℝ))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xaK (Q:Finset ℕ) (x:Q → Bool):Finset ℕ:=
  Q.filter (fun p => if hp:p ∈ Q then x ⟨p,hp⟩ = true else False)
@[simp] theorem xcX (Q:Finset ℕ) (x:Q → Bool) (p:Q) :
    p.val ∈ xaK Q x ↔ x p = true:=by
  simp [xaK,p.property]
theorem xcY (Q:Finset ℕ) (x:Q → Bool) :
    xaK Q x ⊆ Q:=filter_subset _ _
theorem xkA (Q:Finset ℕ):Function.Injective (xaK Q):=by
  intro x y hxy
  funext p
  have h:x p = true ↔ y p = true:=by
    rw [← xcX Q x p,← xcX Q y p,hxy]
  cases hx:x p <;> cases hy:y p <;> simp_all
open Classical in
theorem xkB (Q S:Finset ℕ) (hS:S ⊆ Q) :
    ∃ x:Q → Bool,xaK Q x = S:=by
  refine ⟨fun p => decide (p.val ∈ S),?_⟩
  ext p
  by_cases hp:p ∈ Q
  · simp [xaK,hp]
  · have hpS:p ∉ S:=fun h => hp (hS h)
    simp [xaK,hp,hpS]
theorem xeE (Q:Finset ℕ) (x:Q → Bool) :
    xap Q x = ∏ p ∈ xaK Q x,p:=by
  have hfilter:Q.filter (fun p => p ∈ xaK Q x) = xaK Q x:=by
    ext p
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun h => xcY Q x h
  calc
    _ = ∏ p:Q,if p.val ∈ xaK Q x then p.val else 1:=by
      apply prod_congr rfl
      intro p _
      simp only [xcX]
    _ = ∏ p ∈ Q,if p ∈ xaK Q x then p else 1:=
      prod_coe_sort Q (fun p:ℕ => if p ∈ xaK Q x then p else 1)
    _ = _:=by rw [prod_ite,hfilter]; simp
theorem xfx (Q:Finset ℕ) (q:ℕ → ℝ) (x:Q → Bool) :
    xaH (fun p:Q => q p.val) x = xaD Q q (xaK Q x):=by
  have hfilter:Q.filter (fun p => p ∈ xaK Q x) = xaK Q x:=by
    ext p
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun h => xcY Q x h
  have hfilter' : Q.filter (fun p => p ∉ xaK Q x) = Q \ xaK Q x:=by
    ext p
    simp
  calc
    _ = ∏ p:Q,if p.val ∈ xaK Q x then q p.val else 1 - q p.val:=by
      apply prod_congr rfl
      intro p _
      simp only [xcX]
      cases x p <;> rfl
    _ = ∏ p ∈ Q,if p ∈ xaK Q x then q p else 1 - q p:=
      prod_coe_sort Q (fun p:ℕ => if p ∈ xaK Q x then q p else 1 - q p)
    _ = _:=by rw [prod_ite,hfilter,hfilter']; rfl
open Classical in
theorem xfw (Q:Finset ℕ) (q:ℕ → ℝ) (A:ℕ → Prop) :
    (∑ x:Q → Bool,if A (xap Q x) then
      xaH (fun p:Q => q p.val) x else 0) =
      ∑ S ∈ Q.powerset,if A (∏ p ∈ S,p) then xaD Q q S else 0:=by
  apply sum_bij (fun x _ => xaK Q x)
  · intro x _
    exact mem_powerset.mpr (xcY Q x)
  · intro x _ y _ h
    exact xkA Q h
  · intro S hS
    obtain ⟨x,hx⟩:=xkB Q S (mem_powerset.mp hS)
    exact ⟨x,mem_univ _,hx⟩
  · intro x _
    rw [xeE,xfx]
open Classical in
theorem xjj (Q:Finset ℕ) (z:ℝ) (K:Finset ℕ) :
    (∑ x:Q → Bool,if xap Q x ∈ K then
      xaH (fun p:Q => z/p.val) x else 0) =
      ∑ n ∈ K,xbM Q z n:=by
  rw [xey]
  have h:=xfw Q (fun p:ℕ => z/p) (fun n => n ∈ K)
  convert! h using 1 <;> apply sum_congr rfl <;> intro n _ <;> split_ifs <;> rfl
theorem xeD (Q:Finset ℕ) (hQ : ∀ p ∈ Q,p.Prime) (x:Q → Bool) :
    0 < xap Q x:=by
  rw [xeE]
  exact prod_pos (fun p hp => (hQ p (xcY Q x hp)).pos)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbR {q:ℕ}
    (χ:DirichletCharacter ℂ q) (z Y:ℝ):ℂ:=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊,(xaG z n:ℂ)*χ (n:ZMod q)
namespace PublishedInputs
def xaC:Prop:=
  ∀ z:ℝ,z = 1/4 ∨ z = 1/2 →
    ∀ C D:ℝ,0 < C → 0 ≤ D → ∃ K:ℝ,0 ≤ K ∧
      ∀ Y:ℝ,3 ≤ Y → ∀ q:ℕ,∀ [NeZero q],
        (q:ℝ) ≤ (Real.log Y)^C →
        ∀ χ:DirichletCharacter ℂ q,χ ≠ 1 →
          ‖xbR χ z Y‖ ≤ K*Y*(Real.log Y)^(-D)
end PublishedInputs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset ArithmeticFunction
noncomputable def Zac {q:ℕ} (χ:DirichletCharacter ℂ q)
    (f:ArithmeticFunction ℝ):ArithmeticFunction ℂ:=
  ⟨fun n => (f n:ℂ)*χ (n:ZMod q),by simp⟩
@[simp] theorem xdh {q:ℕ} (χ:DirichletCharacter ℂ q)
    (f:ArithmeticFunction ℝ) (n:ℕ) :
    Zac χ f n = (f n:ℂ)*χ (n:ZMod q):=rfl
theorem xfN {q:ℕ} (χ:DirichletCharacter ℂ q)
    (f g:ArithmeticFunction ℝ) :
    Zac χ (f*g) = Zac χ f*Zac χ g:=by
  ext n
  simp only [xdh,mul_apply,Complex.ofReal_sum]
  rw [sum_mul]
  apply sum_congr rfl
  intro ab hab
  have hmul:ab.1*ab.2 = n:=(Nat.mem_divisorsAntidiagonal.mp hab).1
  rw [← hmul,Nat.cast_mul,map_mul,Complex.ofReal_mul]
  ring
noncomputable def xcU {q:ℕ} (χ:DirichletCharacter ℂ q)
    (E:Finset ℕ) (z Y:ℝ):ℂ:=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊,(xaz E z n:ℂ)*χ (n:ZMod q)
noncomputable def xcl {q:ℕ} (χ:DirichletCharacter ℂ q)
    (E:Finset ℕ) (z:ℝ) (N V:ℕ):ℂ:=
  ∑ v ∈ Ioc V N,(xad E z v:ℂ)*χ (v:ZMod q) *
    xbR χ z ((N/v:ℕ):ℝ)
theorem xjO {q:ℕ} (χ:DirichletCharacter ℂ q)
    (E:Finset ℕ) (z Y:ℝ) (V:ℕ) (hV:V ≤ ⌊Y⌋₊) :
    xcU χ E z Y =
      (∑ v ∈ Ioc 0 V,(xad E z v:ℂ)*χ (v:ZMod q) *
        xbR χ z (Y/v)) +
      xcl χ E z ⌊Y⌋₊ V:=by
  have hconv:=congrArg (Zac χ) (xeX E z)
  rw [xfN,mul_comm] at hconv
  change (∑ n ∈ Ioc 0 ⌊Y⌋₊,Zac χ (xaz E z) n) = _
  rw [← hconv,sum_Ioc_mul_eq_sum_sum,
    ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le V) hV,sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  congr 1
  · apply sum_congr rfl
    intro v _
    simp only [xdh,xbR,Nat.floor_div_natCast]
  · simp only [xcl,xbR,Nat.floor_natCast,
      xdh]
theorem xle {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) (N:ℕ) :
    ‖xbR χ z N‖ ≤ N:=by
  unfold xbR
  rw [Nat.floor_natCast]
  calc
    _ ≤ ∑ n ∈ Ioc 0 N,‖(xaG z n:ℂ)*χ (n:ZMod q)‖:=norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc 0 N,(1:ℝ):=by
      apply sum_le_sum
      intro n _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc
        _ ≤ (1:ℝ)*1:=mul_le_mul (Zad hz hz1 n)
          (χ.norm_le_one _) (norm_nonneg _) zero_le_one
        _ = _:=by ring
    _ = _:=by simp
theorem xfM {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (E:Finset ℕ) {z ε:ℝ}
    (hz:0 ≤ z) (hz1:z ≤ 1) (hε:0 ≤ ε) (N V:ℕ) (hV:0 < V) :
    ‖xcl χ E z N V‖ ≤
      ((N:ℝ)/(V:ℝ)^ε) *
        ∑ v ∈ Ioc V N,|xad E z v| / (v:ℝ)^(1 - ε):=by
  have hV' : (0:ℝ) < V:=by exact_mod_cast hV
  have htail:=xeg (Ioc V N) (fun v:ℕ => (v:ℝ))
    (fun v => |xad E z v|) hV' hε
    (fun v hv => by exact_mod_cast (mem_Ioc.mp hv).1.le)
    (fun _ _ => abs_nonneg _)
  calc
    _ ≤ (N:ℝ) * ∑ v ∈ Ioc V N,|xad E z v| / (v:ℝ):=by
      unfold xcl
      rw [mul_sum]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro v hv
      have hvpos:(0:ℝ) < v:=by exact_mod_cast
        ((mem_Ioc.mp hv).1.trans_le' (Nat.zero_le V))
      have hfloor:((N/v:ℕ):ℝ) ≤ (N:ℝ)/v:=by
        apply (le_div_iff₀ hvpos).mpr
        exact_mod_cast Nat.div_mul_le_self N v
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc
        _ ≤ |xad E z v| * ((N/v:ℕ):ℝ):=
          mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _))
            (xle χ hz hz1 _) (norm_nonneg _) (abs_nonneg _)
        _ ≤ |xad E z v| * ((N:ℝ)/v):=
          mul_le_mul_of_nonneg_left hfloor (abs_nonneg _)
        _ = _:=by ring
    _ ≤ (N:ℝ)*((∑ v ∈ Ioc V N,|xad E z v| /
        (v:ℝ)^(1 - ε))/(V:ℝ)^ε):=
      mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xkV {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (E:Finset ℕ) (z Y D:ℝ) (V:ℕ)
    {K:ℝ} (hK:0 ≤ K) (hY:1 < Y) (hD:0 ≤ D)
    (hbound : ∀ v ∈ Ioc 0 V,
      ‖xbR χ z (Y/v)‖ ≤
        K*(Y/v)*(Real.log (Y/v))^(-D))
    (hlog : ∀ v ∈ Ioc 0 V,Real.log Y/2 ≤ Real.log (Y/v)) :
    ‖∑ v ∈ Ioc 0 V,(xad E z v:ℂ)*χ (v:ZMod q) *
      xbR χ z (Y/v)‖ ≤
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
theorem xjP
    (hSW:PublishedInputs.xaC) {z:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) {C D:ℝ} (hC:0 < C) (hD:0 ≤ D) :
    ∃ K:ℝ,0 ≤ K ∧ ∀ (E:Finset ℕ) (Y:ℝ) (V:ℕ),
      9 ≤ Y → (V:ℝ)^2 ≤ Y → ∀ (q:ℕ) [NeZero q],
      (q:ℝ) ≤ (Real.log Y/2)^C → ∀ χ:DirichletCharacter ℂ q,χ ≠ 1 →
      ‖xcU χ E z Y‖ ≤
        K*Y*(Real.log Y/2)^(-D) *
          (∑ v ∈ Ioc 0 V,|xad E z v| / (v:ℝ)) +
        ‖xcl χ E z ⌊Y⌋₊ V‖:=by
  obtain ⟨K,hK,hbound⟩:=hSW z hz C D hC hD
  refine ⟨K,hK,fun E Y V hY hV q _ hq χ hχ => ?_⟩
  obtain ⟨hVN,hsize⟩:=xeU hY hV
  have hY1:1 < Y:=by linarith
  have hsmall:=xkV χ E z Y D V hK hY1 hD
    (fun v hv => hbound (Y/v) (hsize v hv).1 q
      (hq.trans (Real.rpow_le_rpow (by positivity [Real.log_pos hY1])
        (hsize v hv).2 hC.le)) χ hχ)
    (fun v hv => (hsize v hv).2)
  rw [xjO χ E z Y V hVN]
  exact (norm_add_le _ _).trans (add_le_add hsmall (le_refl _))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xkl {Y:ℝ} {P:ℕ}
    (hY:0 < Y) (hL:16 ≤ Real.log Y) (hP:0 < Real.log P) :
    1/(xaJ Y:ℝ)^(1/Real.log P) ≤
      Real.exp (-(Real.log Y/(8*Real.log P))):=by
  obtain ⟨hV,_,hlogV⟩:=xcW hY hL
  have hV0:(0:ℝ) < xaJ Y:=by exact_mod_cast hV
  rw [Real.rpow_def_of_pos hV0,one_div,← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have h:=mul_le_mul_of_nonneg_right hlogV
    (show 0 ≤ 1/Real.log P by positivity)
  have hpos:0 ≤ Real.log Y/(8*Real.log P):=by positivity
  have heq:(Real.log Y/4)*(1/Real.log P) =
      2*(Real.log Y/(8*Real.log P)):=by ring
  rw [heq] at h
  linarith
theorem xjN
    (hSW:PublishedInputs.xaC)
    (hM:PublishedInputs.xaf) {z:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) {D:ℝ} (hD:0 ≤ D) :
    ∃ K:ℝ,0 ≤ K ∧ ∀ (P:ℕ) (Y:ℝ),
      2 ≤ P → 1 ≤ Real.log P → 9 ≤ Y → 16 ≤ Real.log Y →
      ∀ (q:ℕ) [NeZero q],(q:ℝ) ≤ (Real.log Y/2)^(200:ℝ) →
      ∀ χ:DirichletCharacter ℂ q,χ ≠ 1 →
      ‖xcU χ (Nat.primesLE P) z Y‖ ≤
        Y*K*((Real.log Y)^(-D)*(Real.log P)^(Real.exp 1+1) +
          (Real.log P)^(Real.exp 1)*Real.exp (-(Real.log Y/(8*Real.log P)))):=by
  obtain ⟨C,hC,hbound⟩:=xjP hSW hz (by norm_num:(0:ℝ) < 200) hD
  obtain ⟨A,hA,hmom⟩:=xcZ hM
  obtain ⟨A',hA',hshift⟩:=xdb hM
  let K:=C*A*(2:ℝ)^D+A'
  have hz0:0 ≤ z:=by rcases hz with rfl | rfl <;> norm_num
  have hzh:z ≤ 1/2:=by rcases hz with rfl | rfl <;> norm_num
  have hK:0 ≤ K:=by dsimp [K]; positivity
  refine ⟨K,hK,fun P Y hP hlogP hY hL q _ hq χ hχ => ?_⟩
  have hY0:0 < Y:=by linarith
  have hLP:0 < Real.log P:=by linarith
  have hLY:0 < Real.log Y:=by linarith
  obtain ⟨hV,hV2,_⟩:=xcW hY0 hL
  have hmain:=hbound (Nat.primesLE P) Y (xaJ Y) hY hV2 q hq χ hχ
  have habs:(∑ v ∈ Ioc 0 (xaJ Y),
      |xad (Nat.primesLE P) z v| / (v:ℝ)) ≤ A*(Real.log P)^(Real.exp 1):=by
    simpa using hmom P (Ioc 0 (xaJ Y)) z 0 hP hlogP hz0 hzh
  have htail : ‖xcl χ (Nat.primesLE P) z ⌊Y⌋₊ (xaJ Y)‖ ≤
      Y*A' * (Real.log P)^(Real.exp 1)*Real.exp (-(Real.log Y/(8*Real.log P))):=by
    have ht:=xfM χ (Nat.primesLE P) hz0 (by linarith)
      (by positivity:0 ≤ 1/Real.log P) ⌊Y⌋₊ (xaJ Y) hV
    calc
      _ ≤ ((⌊Y⌋₊ : ℝ)/(xaJ Y:ℝ)^(1/Real.log P)) *
          (A' * (Real.log P)^(Real.exp 1)):=
        ht.trans (mul_le_mul_of_nonneg_left
          (hshift P (Ioc (xaJ Y) ⌊Y⌋₊) z hP hlogP hz0 hzh) (by positivity))
      _ ≤ (Y/(xaJ Y:ℝ)^(1/Real.log P)) *
          (A' * (Real.log P)^(Real.exp 1)):=by
        gcongr
        exact Nat.floor_le hY0.le
      _ = Y*(A' * (Real.log P)^(Real.exp 1)) *
          (1/(xaJ Y:ℝ)^(1/Real.log P)):=by ring
      _ ≤ Y*(A' * (Real.log P)^(Real.exp 1)) *
          Real.exp (-(Real.log Y/(8*Real.log P))):=
        mul_le_mul_of_nonneg_left (xkl hY0 hL hLP) (by positivity)
      _ = _:=by ring
  have hfactor:(Real.log Y/2)^(-D) = (2:ℝ)^D*(Real.log Y)^(-D):=by
    rw [Real.div_rpow hLY.le (by norm_num:(0:ℝ) ≤ 2),Real.rpow_neg (by norm_num:(0:ℝ) ≤ 2),div_inv_eq_mul]
    ring
  have hlogpow:(Real.log P)^(Real.exp 1) ≤ (Real.log P)^(Real.exp 1+1):=
    Real.rpow_le_rpow_of_exponent_le hlogP (by linarith)
  have hK1:C*A*(2:ℝ)^D ≤ K:=by dsimp [K]; linarith
  have hK2:A' ≤ K:=by
    dsimp [K]
    have hpos:0 ≤ C*A*(2:ℝ)^D:=by positivity
    linarith
  calc
    _ ≤ C*Y*(Real.log Y/2)^(-D)*(A*(Real.log P)^(Real.exp 1)) +
        Y*A' * (Real.log P)^(Real.exp 1)*Real.exp (-(Real.log Y/(8*Real.log P))):=
      hmain.trans (add_le_add (mul_le_mul_of_nonneg_left habs (by positivity)) htail)
    _ = Y*(C*A*(2:ℝ)^D)*(Real.log Y)^(-D)*(Real.log P)^(Real.exp 1) +
        Y*A' * (Real.log P)^(Real.exp 1)*Real.exp (-(Real.log Y/(8*Real.log P))):=by
      rw [hfactor]
      ring
    _ ≤ Y*K*(Real.log Y)^(-D)*(Real.log P)^(Real.exp 1+1) +
        Y*K*(Real.log P)^(Real.exp 1)*Real.exp (-(Real.log Y/(8*Real.log P))):=by
      apply add_le_add
      · exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hK1 hY0.le) (by positivity)) hlogpow (by positivity) (by positivity)
      · gcongr
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xfq : ∀ᶠ B:ℕ in atTop,
    ∀ L:ℝ,(B:ℝ)^(89/100:ℝ) ≤ L →
      (B:ℝ)^(100:ℝ) ≤ (L/2)^(200:ℝ):=by
  have hlarge : ∀ᶠ B:ℕ in atTop,(2:ℝ) ≤ (B:ℝ)^(39/100:ℝ):=
    ((tendsto_rpow_atTop (by norm_num:(0:ℝ) < 39/100)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  filter_upwards [hlarge,eventually_gt_atTop 0] with B hlargeB hB
  intro L hL
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hpow:(B:ℝ)^(1/2:ℝ) ≤ L/2:=by
    have heq:(B:ℝ)^(89/100:ℝ) =
        (B:ℝ)^(1/2:ℝ)*(B:ℝ)^(39/100:ℝ):=by
      rw [← Real.rpow_add hB0]
      norm_num
    rw [heq] at hL
    nlinarith [Real.rpow_pos_of_pos hB0 (1/2:ℝ)]
  calc
    _ = ((B:ℝ)^(1/2:ℝ))^(200:ℝ):=by
      rw [← Real.rpow_mul hB0.le]
      norm_num
    _ ≤ _:=Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hpow (by norm_num)
theorem xik
    (hSW:PublishedInputs.xaC)
    (hM:PublishedInputs.xaf) {z D:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) (hD:0 ≤ D) :
    ∃ K:ℝ,0 ≤ K ∧ ∀ᶠ B:ℕ in atTop,∀ Y:ℝ,
      (B:ℝ)^(89/100:ℝ) ≤ Real.log Y → 9 ≤ Y →
      ∀ (q:ℕ) [NeZero q],(q:ℝ) ≤ (B:ℝ)^(100:ℝ) →
      ∀ χ:DirichletCharacter ℂ q,χ ≠ 1 →
      ‖xcU χ (Nat.primesLE (xab B)) z Y‖ ≤
        K*Y*(B:ℝ)^(-D):=by
  let E:ℝ:=2*(D+1)
  have hE:0 ≤ E:=by dsimp [E]; linarith
  obtain ⟨K,hK,hbound⟩:=xjN hSW hM hz hE
  refine ⟨K,hK,?_⟩
  have hgap:D+(89/100:ℝ)*((2 - E) - 2 - (0:ℕ)) < 0:=by
    dsimp [E]
    norm_num
    linarith
  have hlim:=(xeG hgap).comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ B:ℕ in atTop,
      (B:ℝ)^D*xbD (2 - E) 0 B ≤ 1:=
    hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1))
  have hlarge : ∀ᶠ B:ℕ in atTop,(16:ℝ) ≤ (B:ℝ)^(89/100:ℝ):=
    ((tendsto_rpow_atTop (by norm_num:(0:ℝ) < 89/100)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 16)
  have hP : ∀ᶠ B:ℕ in atTop,2 ≤ xab B:=
    xbJ.eventually (eventually_ge_atTop 2)
  have hlog : ∀ᶠ B:ℕ in atTop,1 ≤ Real.log (xab B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xbJ)).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hsmall,hlarge,hP,hlog,xfq,
    eventually_gt_atTop 1] with B hs hl hp hlogP hmod hB
  intro Y hY hY9 q _ hq χ hχ
  have hB0:(0:ℝ) < B:=by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have henv:xbD (2 - E) 0 B ≤ (B:ℝ)^(-D):=by
    rw [Real.rpow_neg hB0.le,← one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hB0 D)).mpr (by simpa [mul_comm] using hs)
  have hpoint:(Real.log Y)^(-E) *
      (Real.log (xab B))^(Real.exp 1+1) +
      (Real.log (xab B))^(Real.exp 1) *
        Real.exp (-(Real.log Y/(8*Real.log (xab B)))) ≤
      xbD (2 - E) 0 B:=by
    have h:=xeH (H:=0) (z:=2 - E) hB
      (by dsimp [E]; linarith) hY
    simp only [Nat.cast_zero,sub_zero,Nat.reduceAdd,Nat.cast_one,add_zero] at h
    rw [show 2 - E - 2 = -E by ring] at h
    exact h
  calc
    _ ≤ Y*K*((Real.log Y)^(-E) *
        (Real.log (xab B))^(Real.exp 1+1) +
        (Real.log (xab B))^(Real.exp 1) *
          Real.exp (-(Real.log Y/(8*Real.log (xab B))))):=
      hbound (xab B) Y hp hlogP hY9 (hl.trans hY) q
        (hq.trans (hmod (Real.log Y) hY)) χ hχ
    _ ≤ Y*K*xbD (2 - E) 0 B:=
      mul_le_mul_of_nonneg_left hpoint (by positivity)
    _ ≤ Y*K*(B:ℝ)^(-D):=mul_le_mul_of_nonneg_left henv (by positivity)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def Zab {q:ℕ} (S:Finset ℕ) (w:ℕ → ℝ)
    (r:ZMod q):ℝ:=∑ n ∈ S,if (n:ZMod q) = r then w n else 0
open Classical in
theorem xjx {q:ℕ} [NeZero q]
    (S:Finset ℕ) (w:ℕ → ℝ) (r:(ZMod q)ˣ) :
    (q.totient:ℂ)*(Zab S w (r:ZMod q):ℂ) =
      ∑ χ:DirichletCharacter ℂ q,χ (r⁻¹:(ZMod q)ˣ) *
        ∑ n ∈ S,(w n:ℂ)*χ (n:ZMod q):=by
  rw [Zab,Complex.ofReal_sum,mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  calc
    _ = (w n:ℂ)*(if (r:ZMod q) = (n:ZMod q) then (q.totient:ℂ) else 0):=by
      split_ifs <;> simp_all
      ring
    _ = (w n:ℂ) * ∑ χ:DirichletCharacter ℂ q,
        χ (r⁻¹:(ZMod q)ˣ)*χ (n:ZMod q):=by
      rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ r.isUnit,ZMod.inv_coe_unit]
    _ = _:=by rw [mul_sum]; apply sum_congr rfl; intro χ _; ring
open Classical in
theorem xjy {q:ℕ} [NeZero q]
    (S:Finset ℕ) (w:ℕ → ℝ) (r:(ZMod q)ˣ) {E:ℝ} (hE:0 ≤ E)
    (hunit : ∀ n ∈ S,w n ≠ 0 → IsUnit (n:ZMod q))
    (hbound : ∀ χ:DirichletCharacter ℂ q,χ ≠ 1 →
      ‖∑ n ∈ S,(w n:ℂ)*χ (n:ZMod q)‖ ≤ E) :
    |Zab S w (r:ZMod q) - (∑ n ∈ S,w n)/(q.totient:ℝ)| ≤ E:=by
  have hφ:(0:ℝ) < q.totient:=by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q))
  have hprincipal:(∑ n ∈ S,(w n:ℂ)*(1:DirichletCharacter ℂ q) (n:ZMod q)) =
      (∑ n ∈ S,w n:ℝ):=by
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro n hn
    by_cases hw:w n = 0
    · simp [hw]
    · rw [MulChar.one_apply (hunit n hn hw),mul_one]
  have hid:(q.totient:ℂ) *
      ((Zab S w (r:ZMod q):ℂ) - (∑ n ∈ S,w n:ℝ)/(q.totient:ℂ)) =
      ∑ χ ∈ (univ:Finset (DirichletCharacter ℂ q)).erase 1,
        χ (r⁻¹:(ZMod q)ˣ) * ∑ n ∈ S,(w n:ℂ)*χ (n:ZMod q):=by
    have hφ0:(q.totient:ℂ) ≠ 0:=by exact_mod_cast hφ.ne'
    rw [mul_sub,mul_div_cancel₀ _ hφ0,xjx]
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
  have heq : ‖(Zab S w (r:ZMod q):ℂ) - (∑ n ∈ S,w n:ℝ)/(q.totient:ℂ)‖ =
      |Zab S w (r:ZMod q) - (∑ n ∈ S,w n)/(q.totient:ℝ)|:=by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_div,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
  rw [heq] at hsum
  exact (mul_le_mul_iff_right₀ hφ).mp hsum
theorem xkf {P q n:ℕ} (hq:q ≠ 0) (hqP:q ≤ P)
    (z:ℝ) (hn:xaz (Nat.primesLE P) z n ≠ 0):n.Coprime q:=by
  have hn0:n ≠ 0:=by intro h; subst n; simp at hn
  have hd:Disjoint n.primeFactors (Nat.primesLE P):=by
    by_contra h
    simp [xaz,h] at hn
  by_contra h
  obtain ⟨p,hp,hpn,hpq⟩:=Nat.Prime.not_coprime_iff_dvd.mp h
  exact disjoint_left.mp hd (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn0⟩)
    (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hpq).trans hqP,hp⟩)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def xcE {q:ℕ} (r:ZMod q)
    (E:Finset ℕ) (z Y:ℝ):ℝ:=
  Zab (Ioc 0 ⌊Y⌋₊) (xaz E z) r
theorem xfr {B q:ℕ} (hB:1 ≤ B)
    (hq:(q:ℝ) ≤ (B:ℝ)^(100:ℝ)):q ≤ xab B:=by
  have hB1:(1:ℝ) ≤ B:=by exact_mod_cast hB
  have hcut:(xab B:ℝ) = (B:ℝ)^(1000:ℝ):=by
    norm_num [xab]
  have hle:=hq.trans (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num:(100:ℝ) ≤ 1000))
  rw [← hcut] at hle
  exact_mod_cast hle
theorem xkb
    (hSW:PublishedInputs.xaC)
    (hM:PublishedInputs.xaf) {z D:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) (hD:0 ≤ D) :
    ∃ K:ℝ,0 ≤ K ∧ ∀ᶠ B:ℕ in atTop,∀ Y:ℝ,
      (B:ℝ)^(89/100:ℝ) ≤ Real.log Y → 9 ≤ Y →
      ∀ (q:ℕ) [NeZero q],(q:ℝ) ≤ (B:ℝ)^(100:ℝ) →
      ∀ r:(ZMod q)ˣ,
      |xcE (r:ZMod q) (Nat.primesLE (xab B)) z Y -
        xbd (Nat.primesLE (xab B)) z Y/q.totient| ≤
        K*Y*(B:ℝ)^(-D):=by
  obtain ⟨K,hK,hbound⟩:=xik hSW hM hz hD
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 1] with B hboundB hB
  intro Y hY hY9 q _ hq r
  have hqP:=xfr hB hq
  exact xjy (Ioc 0 ⌊Y⌋₊)
    (xaz (Nat.primesLE (xab B)) z) r (by positivity)
    (fun n _ hn => (ZMod.isUnit_iff_coprime n q).mpr
      (xkf (NeZero.ne q) hqP z hn))
    (fun χ hχ => hboundB Y hY hY9 q hq χ hχ)
theorem xkc
    (hSD:PublishedInputs.xaA)
    (hSW:PublishedInputs.xaC)
    (hM:PublishedInputs.xaf) {z D:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) (hD:0 ≤ D) :
    ∃ c:ℕ → ℝ,c 0 = xaj z ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K:ℝ,0 ≤ K ∧ ∀ᶠ B:ℕ in atTop,∀ Y:ℝ,
        (B:ℝ)^(89/100:ℝ) ≤ Real.log Y → 9 ≤ Y →
        ∀ (q:ℕ) [NeZero q],(q:ℝ) ≤ (B:ℝ)^(100:ℝ) →
        ∀ r:(ZMod q)ˣ,
        |xcE (r:ZMod q) (Nat.primesLE (xab B)) z Y -
          (Y * ∑ ν ∈ range (H+1),
            xaN c (Nat.primesLE (xab B)) z ν *
              (Real.log Y)^(z - 1 - ν))/q.totient| ≤
          K*Y*(B:ℝ)^(-D):=by
  obtain ⟨c,hc0,hcpos,H,K,hK,hbound⟩:=xij hSD hM hz D
  obtain ⟨K',hK',hres⟩:=xkb hSW hM hz hD
  refine ⟨c,hc0,hcpos,H,K+K',add_nonneg hK hK',?_⟩
  filter_upwards [hbound,hres] with B hboundB hresB
  intro Y hY hY9 q _ hq r
  have hφ:(1:ℝ) ≤ q.totient:=by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q))
  have hφ0:(0:ℝ) < q.totient:=by linarith
  have hu:=hboundB Y hY hY9
  have hr:=hresB Y hY hY9 q hq r
  let T:=Y * ∑ ν ∈ range (H+1),
    xaN c (Nat.primesLE (xab B)) z ν*(Real.log Y)^(z - 1 - ν)
  have hdiv : |xbd (Nat.primesLE (xab B)) z Y/q.totient -
      T/q.totient| ≤ K*Y*(B:ℝ)^(-D):=by
    rw [← sub_div,abs_div,abs_of_pos hφ0]
    exact (div_le_self (abs_nonneg _) hφ).trans hu
  calc
    _ ≤ |xcE (r:ZMod q) (Nat.primesLE (xab B)) z Y -
        xbd (Nat.primesLE (xab B)) z Y/q.totient| +
        |xbd (Nat.primesLE (xab B)) z Y/q.totient -
          T/q.totient|:=abs_sub_le _ _ _
    _ ≤ K' * Y*(B:ℝ)^(-D)+K*Y*(B:ℝ)^(-D):=add_le_add hr hdiv
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xbI {q:ℕ} (r:ZMod q)
    (E:Finset ℕ) (z:ℝ) (n:ℕ):ℝ:=
  if (n:ZMod q) = r then xaz E z n else 0
theorem xhk {q:ℕ} (r:ZMod q)
    (E:Finset ℕ) (z t:ℝ) :
    xav (xbI r E z) t = xcE r E z t:=by
  unfold xav xcE Zab xbI
  rw [← Ioc_insert_left (Nat.zero_le ⌊t⌋₊),sum_insert left_notMem_Ioc]
  simp
theorem xkn
    (hSD:PublishedInputs.xaA)
    (hSW:PublishedInputs.xaC)
    (hM:PublishedInputs.xaf) {z D:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) (hD:0 ≤ D) :
    ∃ c:ℕ → ℝ,c 0 = xaj z ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K:ℝ,0 ≤ K ∧ ∀ᶠ B:ℕ in atTop,∀ a b:ℝ,
        9 ≤ a → a ≤ b → (B:ℝ)^(89/100:ℝ) ≤ Real.log a →
        ∀ (q:ℕ) [NeZero q],(q:ℝ) ≤ (B:ℝ)^(100:ℝ) →
        ∀ r:(ZMod q)ˣ,
        |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,
            xbI (r:ZMod q) (Nat.primesLE (xab B)) z n/(n:ℝ)) -
          (∫ t in a..b,xbs c (Nat.primesLE (xab B)) z H
            (Real.log t)/t)/q.totient| ≤
          K*(B:ℝ)^(-D)*(2+Real.log (b/a)):=by
  obtain ⟨c,hc0,hcpos,H,K,hK,hbound⟩:=xkc hSD hSW hM hz hD
  refine ⟨c,hc0,hcpos,H,K,hK,?_⟩
  filter_upwards [hbound] with B hB
  intro a b ha hab hlog q _ hq r
  have ha0:0 < a:=by linarith
  let E:=Nat.primesLE (xab B)
  let F:=fun t:ℝ => (t * ∑ j ∈ range (H+1),
    xaN c E z j*(Real.log t)^(z - 1 - j))/(q.totient:ℝ)
  let M:=fun t:ℝ => xbs c E z H (Real.log t)/(q.totient:ℝ)
  have hd (t:ℝ) (ht:t ∈ Set.Icc a b):HasDerivAt F (M t) t:=
    (xhL c E z H (by linarith [ht.1])).div_const _
  have hFc:ContinuousOn F (Set.Icc a b):=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hMc:ContinuousOn M (Set.Icc a b):=by
    intro t ht
    have ht1:1 < t:=by linarith [ht.1]
    exact (((xeF c E z H (Real.log_pos ht1)).comp
      (Real.continuousAt_log (by linarith:t ≠ 0))).div_const _).continuousWithinAt
  have herr : ∀ t ∈ Set.Icc a b,
      |xav (xbI (r:ZMod q) E z) t - F t| ≤
        (K*(B:ℝ)^(-D))*t:=by
    intro t ht
    have hlogt:(B:ℝ)^(89/100:ℝ) ≤ Real.log t:=
      hlog.trans (Real.log_le_log ha0 ht.1)
    simpa only [xhk,F,E,mul_assoc,mul_left_comm,mul_comm] using
      hB t hlogt (ha.trans ht.1) q hq r
  have h:=xhJ (xbI (r:ZMod q) E z) F ha0 hab hFc herr
  rw [← xhK F M ha0 hab hd hMc] at h
  have hint:(∫ t in a..b,M t/t) =
      (∫ t in a..b,xbs c E z H (Real.log t)/t)/q.totient:=by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [M]
    ring
  rw [hint] at h
  exact h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
open Classical in
theorem xlt {q:ℕ} (S:Finset ℕ) (r:ZMod q)
    (E:Finset ℕ) (z:ℝ) :
    (∑ n ∈ S.filter (fun (n:ℕ) => (n:ZMod q) = r),xaz E z n/(n:ℝ)) =
      ∑ n ∈ S,xbI r E z n/(n:ℝ):=by
  rw [sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases h:(n:ZMod q) = r <;> simp [xbI,h]
open Classical in
theorem xjf
    (hSD:PublishedInputs.xaA)
    (hSW:PublishedInputs.xaC)
    (hM:PublishedInputs.xaf) {z D:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) (hD:0 ≤ D) :
    ∃ c:ℕ → ℝ,c 0 = xaj z ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K:ℝ,0 ≤ K ∧ ∀ᶠ B:ℕ in atTop,∀ a b:ℝ,
        9 ≤ a → a ≤ b → b ≤ xbt B →
        (B:ℝ)^(89/100:ℝ) ≤ Real.log a →
        ∀ (q:ℕ) [NeZero q],(q:ℝ) ≤ (B:ℝ)^(100:ℝ) →
        ∀ r:(ZMod q)ˣ,
        |(∑ n ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun (n:ℕ) => (n:ZMod q) = (r:ZMod q)),
            xbM (xaa B) z n) -
          xam (xaa B) z *
            (∫ t in a..b,xbs c (Nat.primesLE (xab B)) z H
              (Real.log t)/t)/q.totient| ≤
          z^2/(xab B:ℝ) +
            K*(B:ℝ)^(-D)*(2+Real.log (b/a)):=by
  obtain ⟨c,hc0,hcpos,H,K,hK,hrough⟩:=xkn hSD hSW hM hz hD
  have hz0:0 ≤ z:=by rcases hz with rfl | rfl <;> norm_num
  have hz1:z ≤ 1:=by rcases hz with rfl | rfl <;> norm_num
  refine ⟨c,hc0,hcpos,H,K,hK,?_⟩
  filter_upwards [hrough,eventually_gt_atTop 0] with B hB hB0
  intro a b ha hab hb hlog q _ hq r
  have hb0:0 ≤ b:=by linarith
  have hcut:xab B ≠ 0:=pow_ne_zero 1000 (Nat.ne_of_gt hB0)
  have hmass:=xjc (U:=xbt B) hcut hz0 hz1
    ((Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun n => (n:ZMod q) = (r:ZMod q))) (fun n hn =>
      ((by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hn).1).2:(n:ℝ) ≤ ⌊b⌋₊).trans
        (Nat.floor_le hb0)).trans hb)
  rw [xlt] at hmass
  have hQ:=xex (xaa B) (xbz B) hz0 hz1
  have hweighted : |xam (xaa B) z *
      ((∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,
          xbI (r:ZMod q) (Nat.primesLE (xab B)) z n/(n:ℝ)) -
        (∫ t in a..b,xbs c (Nat.primesLE (xab B)) z H
          (Real.log t)/t)/q.totient)| ≤
      K*(B:ℝ)^(-D)*(2+Real.log (b/a)):=by
    rw [abs_mul,abs_of_nonneg hQ.1]
    simpa only [one_mul] using mul_le_mul hQ.2 (hB a b ha hab hlog q hq r)
      (abs_nonneg _) (by norm_num:(0:ℝ) ≤ 1)
  calc
    _ = |((∑ n ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun (n:ℕ) => (n:ZMod q) = (r:ZMod q)),
          xbM (xaa B) z n) - xam (xaa B) z *
            ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,
              xbI (r:ZMod q) (Nat.primesLE (xab B)) z n/(n:ℝ)) +
        xam (xaa B) z *
          ((∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,
              xbI (r:ZMod q) (Nat.primesLE (xab B)) z n/(n:ℝ)) -
            (∫ t in a..b,xbs c (Nat.primesLE (xab B)) z H
              (Real.log t)/t)/q.totient)|:=by congr 1; ring
    _ ≤ _:=(abs_add_le _ _).trans (add_le_add hmass hweighted)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
open Classical in
theorem xjh
    (hSD:PublishedInputs.xaA)
    (hSW:PublishedInputs.xaC)
    (hM:PublishedInputs.xaf) {z:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) {D:ℝ} (hD:0 ≤ D) :
    ∃ c:ℕ → ℝ,c 0 = xaj z ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K:ℝ,0 ≤ K ∧ ∀ᶠ B:ℕ in atTop,∀ a b:ℝ,
        0 < a → a ≤ b → b ≤ 4 →
        9 ≤ Real.exp (B*a) → (B:ℝ)^(89/100:ℝ) ≤ B*a →
        ∀ (q:ℕ) [NeZero q],(q:ℝ) ≤ (B:ℝ)^(100:ℝ) →
        ∀ r:(ZMod q)ˣ,
        |(∑ n ∈ (Ioc ⌊Real.exp (B*a)⌋₊ ⌊Real.exp (B*b)⌋₊).filter (fun (n:ℕ) => (n:ZMod q) = (r:ZMod q)),
            xbM (xaa B) z n) -
          (∫ s in a..b,xbj c z H B s)/q.totient| ≤
          z^2/(xab B:ℝ)+K*(B:ℝ)^(-D)*(2+B*(b - a)):=by
  obtain ⟨c,hc0,hcpos,H,K,hK,hbound⟩:=xjf hSD hSW hM hz hD
  refine ⟨c,hc0,hcpos,H,K,hK,?_⟩
  filter_upwards [hbound,eventually_gt_atTop 0] with B hB hB0
  intro a b ha hab hb hsize hscale q _ hq r
  have hBreal:(0:ℝ) < B:=by exact_mod_cast hB0
  have hexp:Real.exp (B*a) ≤ Real.exp (B*b):=Real.exp_le_exp.mpr (by nlinarith)
  have hupper:Real.exp (B*b) ≤ xbt B:=by
    apply Real.exp_le_exp.mpr
    nlinarith
  have h:=hB (Real.exp (B*a)) (Real.exp (B*b)) hsize hexp hupper
    (by simpa only [Real.log_exp] using hscale) q hq r
  rw [← xkv c z H B hB0 ha hab] at h
  have hlog:Real.log (Real.exp (B*b)/Real.exp (B*a)) = B*(b - a):=by
    rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
    ring
  simpa only [hlog] using h
open Classical in
theorem xjg
    (hSD:PublishedInputs.xaA)
    (hSW:PublishedInputs.xaC)
    (hM:PublishedInputs.xaf) {z:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) :
    ∃ c:ℕ → ℝ,c 0 = xaj z ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,∀ a b:ℝ,
        (B:ℝ)^(-(1/10:ℝ)) ≤ a → a ≤ b → b ≤ 16/5 →
        ∀ (q:ℕ) [NeZero q],(q:ℝ) ≤ (B:ℝ)^(100:ℝ) →
        ∀ r:(ZMod q)ˣ,
        |(∑ n ∈ (Ioc ⌊Real.exp (B*a)⌋₊ ⌊Real.exp (B*b)⌋₊).filter (fun (n:ℕ) => (n:ZMod q) = (r:ZMod q)),
            xbM (xaa B) z n) -
          (∫ s in a..b,xbj c z H B s)/q.totient| ≤ C*(B:ℝ)^(-(80:ℝ)):=by
  obtain ⟨c,hc0,hcpos,H,K,hK,hbound⟩:=xjh hSD hSW hM hz (by norm_num:(0:ℝ) ≤ 81)
  refine ⟨c,hc0,hcpos,H,1+6*K,by positivity,?_⟩
  have hlarge : ∀ᶠ B:ℕ in atTop,(9:ℝ) ≤ (B:ℝ)^(9/10:ℝ):=
    ((tendsto_rpow_atTop (by norm_num:(0:ℝ) < 9/10)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 9)
  filter_upwards [hbound,hlarge,eventually_ge_atTop 1] with B hB hlargeB hB1
  intro a b ha hab hb q _ hq r
  have hBreal:(1:ℝ) ≤ B:=by exact_mod_cast hB1
  have hB0:(0:ℝ) < B:=by linarith
  obtain ⟨ha0,hsize,hscale⟩:=xfo hB1 ha hlargeB
  have h:=hB a b ha0 hab (by linarith) hsize hscale q hq r
  have hzsq:z^2 ≤ 1:=by rcases hz with rfl | rfl <;> norm_num
  have htail:z^2/(xab B:ℝ) ≤ (B:ℝ)^(-(80:ℝ)):=by
    calc
      _ ≤ 1/(xab B:ℝ):=
        div_le_div_of_nonneg_right hzsq (by positivity)
      _ = (B:ℝ)^(-(1000:ℝ)):=by
        rw [Real.rpow_neg hB0.le]
        norm_num [xab]
      _ ≤ _:=Real.rpow_le_rpow_of_exponent_le hBreal (by norm_num)
  have hlen:2+(B:ℝ)*(b - a) ≤ 6*B:=by nlinarith
  have hpoly:K*(B:ℝ)^(-(81:ℝ))*(2+(B:ℝ)*(b - a)) ≤
      6*K*(B:ℝ)^(-(80:ℝ)):=by
    calc
      _ ≤ K*(B:ℝ)^(-(81:ℝ))*(6*B):=
        mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = _:=by
        have heq:(B:ℝ)^(-(81:ℝ))*B = (B:ℝ)^(-(80:ℝ)):=by
          rw [show (-(80:ℝ)) = -81+1 by norm_num,Real.rpow_add hB0,Real.rpow_one]
        nlinarith [heq]
  calc
    _ ≤ z^2/(xab B:ℝ) +
        K*(B:ℝ)^(-(81:ℝ))*(2+B*(b - a)):=h
    _ ≤ (B:ℝ)^(-(80:ℝ))+6*K*(B:ℝ)^(-(80:ℝ)):=add_le_add htail hpoly
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
open Classical in
theorem xjn
    (hSD:PublishedInputs.xaA)
    (hSW:PublishedInputs.xaC)
    (hM:PublishedInputs.xaf) {z:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) :
    ∃ c:ℕ → ℝ,c 0 = xaj z ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,∀ a b:ℝ,
        (B:ℝ)^(-(1/10:ℝ)) ≤ a → a ≤ b → b ≤ 16/5 →
        ∀ (q:ℕ) [NeZero q],(q:ℝ) ≤ (B:ℝ)^(100:ℝ) →
        ∀ r:(ZMod q)ˣ,
        |(∑ x:xaa B → Bool,
          if Real.log (xap (xaa B) x)/B ∈ Set.Ioc a b ∧
              (xap (xaa B) x:ZMod q) = r then
            xaH (fun p:xaa B => z/p.val) x else 0) -
          (∫ s in a..b,xbj c z H B s)/q.totient| ≤
          C*(B:ℝ)^(-(80:ℝ)):=by
  obtain ⟨c,hc,hcpos,H,C,hC,hbound⟩:=xjg hSD hSW hM hz
  refine ⟨c,hc,hcpos,H,C,hC,?_⟩
  filter_upwards [hbound,eventually_gt_atTop 0] with B hboundB hB
  intro a b ha hab hb q _ hq r
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  let K:=(Ioc ⌊Real.exp (B*a)⌋₊ ⌊Real.exp (B*b)⌋₊).filter
    (fun (n:ℕ) => (n:ZMod q) = (r:ZMod q))
  have hevent (x:xaa B → Bool) :
      (Real.log (xap (xaa B) x)/B ∈ Set.Ioc a b ∧
        (xap (xaa B) x:ZMod q) = r) ↔
      xap (xaa B) x ∈ K:=by
    have hnpos:(0:ℝ) < xap (xaa B) x:=by
      exact_mod_cast xeD (xaa B) (xbz B) x
    simp only [K,mem_filter,mem_Ioc,Set.mem_Ioc]
    rw [Nat.floor_lt (by positivity:0 ≤ Real.exp (B*a)),Nat.le_floor_iff (by positivity:0 ≤ Real.exp (B*b))]
    rw [lt_div_iff₀ hB0,div_le_iff₀ hB0]
    rw [Real.lt_log_iff_exp_lt hnpos,Real.log_le_iff_le_exp hnpos]
    ring_nf
  have hsum:(∑ x:xaa B → Bool,
      if Real.log (xap (xaa B) x)/B ∈ Set.Ioc a b ∧
          (xap (xaa B) x:ZMod q) = r then
        xaH (fun p:xaa B => z/p.val) x else 0) =
        ∑ n ∈ K,xbM (xaa B) z n:=by
    simp_rw [hevent]
    exact xjj (xaa B) z K
  rw [hsum]
  exact hboundB a b ha hab hb q hq r
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def xcO {D:Type*} (B q:ℕ) (lower upper:D → ℝ)
    (n:ℕ):Option (D × (ZMod q)ˣ):=
  if hn:n.Coprime q then
    if hi : ∃ d,Real.log n/B ∈ Set.Ioc (lower d) (upper d) then
      some (hi.choose,ZMod.unitOfCoprime n hn)
    else none
  else none
open Classical in
theorem xep {D:Type*} (B q:ℕ) (lower upper:D → ℝ)
    (hdisjoint : ∀ d e s,s ∈ Set.Ioc (lower d) (upper d) →
      s ∈ Set.Ioc (lower e) (upper e) → d = e)
    (n:ℕ) (d:D) (r:(ZMod q)ˣ) :
    xcO B q lower upper n = some (d,r) ↔
      Real.log n/B ∈ Set.Ioc (lower d) (upper d) ∧ (n:ZMod q) = r:=by
  unfold xcO
  by_cases hn:n.Coprime q
  · rw [dif_pos hn]
    by_cases hi : ∃ e,Real.log n/B ∈ Set.Ioc (lower e) (upper e)
    · rw [dif_pos hi,Option.some.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨hd,hr⟩
        subst d
        exact ⟨hi.choose_spec,by rw [← hr]; rfl⟩
      · rintro ⟨hd,hr⟩
        exact ⟨hdisjoint hi.choose d _ hi.choose_spec hd,Units.ext hr⟩
    · rw [dif_neg hi]
      simp only [reduceCtorEq,false_iff,not_and]
      exact fun hd => False.elim (hi ⟨d,hd⟩)
  · rw [dif_neg hn]
    simp only [reduceCtorEq,false_iff,not_and]
    intro _ hr
    have hu:IsUnit (n:ZMod q):=hr ▸ r.isUnit
    exact hn ((ZMod.isUnit_iff_coprime n q).mp hu)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open MeasureTheory
open scoped NNReal
noncomputable def xbf (a b x:ℝ):ℝ:=
  (min b (max a x) - a)/(b - a)
theorem xdG {a b:ℝ} (hab:a < b) (x:ℝ) :
    0 ≤ xbf a b x ∧ xbf a b x ≤ 1:=by
  have hlo:a ≤ min b (max a x):=le_min hab.le (le_max_left _ _)
  have hhi:min b (max a x) ≤ b:=min_le_left _ _
  unfold xbf
  constructor
  · exact div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hab).le
  · apply (div_le_one (sub_pos.mpr hab)).mpr
    linarith
theorem xdg {a b x:ℝ} (hab:a < b) (hx:x ≤ a) :
    xbf a b x = 0:=by simp [xbf,max_eq_left hx,min_eq_right hab.le]
theorem xdf {a b x:ℝ} (hab:a < b) (hx:b ≤ x) :
    xbf a b x = 1:=by
  rw [xbf,min_eq_left (hx.trans (le_max_right _ _))]
  exact div_self (sub_pos.mpr hab).ne'
theorem xdH {a b:ℝ} (hab:a < b) :
    LipschitzWith ⟨1/(b - a),by positivity⟩ (xbf a b):=by
  have hclip:=(LipschitzWith.id.const_max a).const_min b
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hc:=hclip.dist_le_mul x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hc
  change |xbf a b x - xbf a b y| ≤ (1/(b - a)) * |x - y|
  have heq:xbf a b x - xbf a b y =
      (min b (max a x) - min b (max a y))/(b - a):=by unfold xbf; ring
  rw [heq,abs_div,abs_of_pos (sub_pos.mpr hab),one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hc (sub_pos.mpr hab).le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xcv (B:ℕ):ℝ:=
  Real.log (xab B)*xax B^(1/2:ℝ)
noncomputable def xaP (c:ℕ → ℝ) (H B:ℕ) (s:ℝ):ℝ:=
  xcv B*xbs c (Nat.primesLE (xab B)) (1/2) H (B*s)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology BigOperators
noncomputable def xcp {q:ℕ} (f:ZMod q → ℂ) (N:ℕ):ℂ:=
  (∑ n ∈ Finset.range N,f (n:ZMod q))/N
noncomputable def xcs {q:ℕ} [NeZero q] (f:ZMod q → ℂ):ℂ:=
  (∑ a:ZMod q,f a)/q
private def xjJ (q:ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun i:=(i.val:ZMod q)
  invFun a:=⟨a.val,ZMod.val_lt a⟩
  left_inv i:=by ext; exact ZMod.val_natCast_of_lt i.isLt
  right_inv a:=ZMod.natCast_zmod_val a
theorem xdt {q:ℕ} [NeZero q] (f:ZMod q → ℂ) :
    (∑ a:ZMod q,f a) = ∑ n ∈ Finset.range q,f (n:ZMod q):=by
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  exact Fintype.sum_equiv (xjJ q) _ _ (fun _ => rfl)
theorem xiG {q:ℕ} (f:ZMod q → ℂ) (k r:ℕ) :
    (∑ n ∈ Finset.range (k*q+r),f (n:ZMod q)) =
      (k:ℂ)*(∑ n ∈ Finset.range q,f (n:ZMod q)) +
        ∑ n ∈ Finset.range r,f (n:ZMod q):=by
  have hshift (k n:ℕ):f ((k*q+n:ℕ):ZMod q) = f (n:ZMod q):=by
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
theorem xiH {q:ℕ} (f:ZMod q → ℂ) (N:ℕ) :
    (∑ n ∈ Finset.range N,f (n:ZMod q)) =
      (N/q:ℕ)*(∑ n ∈ Finset.range q,f (n:ZMod q)) +
        ∑ n ∈ Finset.range (N % q),f (n:ZMod q):=by
  have hsplit:N/q*q+N % q = N:=by
    simpa only [Nat.mul_comm] using Nat.div_add_mod N q
  simpa only [hsplit] using xiG f (N/q) (N % q)
private theorem xiM {q r:ℕ} (hq:0 < q) (hr:r ≤ q)
    (F:ℕ → ℂ) {M:ℝ} (hF : ∀ i < q,‖F i‖ ≤ M) :
    ‖(∑ i ∈ Finset.range r,F i) -
      ((r:ℂ)/q) * ∑ i ∈ Finset.range q,F i‖ ≤ q*M:=by
  classical
  have hprefix:(∑ i ∈ Finset.range r,F i) =
      ∑ i ∈ Finset.range q,if i < r then F i else 0:=by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_range,Finset.mem_filter]
    omega
  have hid:(∑ i ∈ Finset.range r,F i) -
      ((r:ℂ)/q) * ∑ i ∈ Finset.range q,F i =
      ∑ i ∈ Finset.range q,((if i < r then (1:ℂ) else 0) - (r:ℂ)/q)*F i:=by
    rw [hprefix,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> ring
  rw [hid]
  refine (norm_sum_le _ _).trans ?_
  have hqR:(0:ℝ) < q:=by exact_mod_cast hq
  have hquot0:0 ≤ (r:ℝ)/q:=div_nonneg (Nat.cast_nonneg _) hqR.le
  have hquot1:(r:ℝ)/q ≤ 1:=(div_le_one hqR).mpr (by exact_mod_cast hr)
  calc
    _ ≤ ∑ i ∈ Finset.range q,M:=by
      apply Finset.sum_le_sum
      intro i hi
      have hcoef : ‖(if i < r then (1:ℂ) else 0) - (r:ℂ)/q‖ ≤ 1:=by
        have hcast:(r:ℂ)/q = (((r:ℝ)/q:ℝ):ℂ):=by push_cast; rfl
        rw [hcast]
        split_ifs
        · rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
            Real.norm_eq_abs,abs_of_nonneg (by linarith)]
          linarith
        · simp only [zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs,
            abs_of_nonneg hquot0]
          exact hquot1
      rw [norm_mul]
      exact (mul_le_mul hcoef (hF i (Finset.mem_range.mp hi)) (norm_nonneg _) (by norm_num)).trans
        (by simp)
    _ = q*M:=by simp
theorem xiC {q:ℕ} [NeZero q] (f:ZMod q → ℂ)
    {N:ℕ} (hN:0 < N) :
    ‖xcp f N - xcs f‖ ≤ (q:ℝ) * ‖f‖ / N:=by
  have hq:0 < q:=NeZero.pos q
  have hqC:(q:ℂ) ≠ 0:=by exact_mod_cast (NeZero.ne q)
  have hNC:(N:ℂ) ≠ 0:=by exact_mod_cast hN.ne'
  have hid:xcp f N - xcs f =
      ((∑ i ∈ Finset.range (N % q),f (i:ZMod q)) -
        ((N % q:ℕ):ℂ)/q * ∑ i ∈ Finset.range q,f (i:ZMod q))/N:=by
    unfold xcp xcs
    rw [xdt,xiH]
    have hdecomp:(N:ℂ) = ((N/q:ℕ):ℂ)*q+(N % q:ℕ):=by
      exact_mod_cast (by simpa only [Nat.mul_comm] using (Nat.div_add_mod N q).symm :
        N = N/q*q+N % q)
    field_simp
    linear_combination -(∑ i ∈ Finset.range q,f (i:ZMod q))*hdecomp
  rw [hid,norm_div]
  have hprefix:=xiM hq (Nat.mod_lt N hq).le
    (fun i => f (i:ZMod q)) (fun i _ => norm_le_pi_norm f _)
  have hnormN : ‖(N:ℂ)‖ = (N:ℝ):=by simp
  rw [hnormN]
  exact div_le_div_of_nonneg_right hprefix (Nat.cast_nonneg _)
theorem xiD {q:ℕ} [NeZero q] (f:ZMod q → ℂ) :
    Tendsto (xcp f) atTop (𝓝 (xcs f)):=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim:Tendsto (fun N:ℕ => (q:ℝ) * ‖f‖ / N) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    ((eventually_gt_atTop 0).mono (fun N hN => xiC f hN)) hlim
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xhn {ι:Type*} [Fintype ι] [DecidableEq ι]
    {Ω:ι → Type*} [∀ i,Fintype (Ω i)] (μ F : ∀ i,Ω i → ℝ) :
    (∑ ω,xaZ μ ω * ∏ i,F i (ω i)) =
      ∏ i,∑ x,μ i x*F i x:=by
  simp_rw [xaZ,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => μ i x*F i x)).symm
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem Zae (D:Finset ℕ) (hD : ∀ p ∈ D,p.Prime) (n:ℕ) :
    (∏ p ∈ D,p) ∣ n ↔ ∀ p ∈ D,p ∣ n:=by
  refine ⟨fun h p hp => (dvd_prod_of_mem id hp).trans h,?_⟩
  intro h
  by_cases hn:n = 0
  · simp [hn]
  have hsub:D ⊆ n.primeFactors:=fun p hp => (hD p hp).mem_primeFactors (h p hp) hn
  exact (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)
open Classical in
theorem xdl (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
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
  simp only [Zae D (fun p hp => hP p (mem_powerset.mp hD hp))]
open Classical in
theorem xgR (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (b:ℕ → ℝ) (hb : ∀ p ∈ P,0 ≤ b p) (U:ℕ) :
    (∑ n ∈ Ioc 0 U,∏ p ∈ P,if p ∣ n then 1+b p else 1) ≤
      (U:ℝ) * ∏ p ∈ P,(1+b p/p):=by
  simp_rw [xdl P hP b]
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
    _ = (U:ℝ) * ∑ D ∈ P.powerset,∏ p ∈ D,(b p/p):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro D _
      rw [prod_div_distrib,Nat.cast_prod]
      ring
    _ = _:=by rw [← prod_one_add]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xau (C:ℝ) (j:ℕ):ℝ:=
  ∏ p ∈ j.primeFactors,(1+C/p)
theorem xcF {C:ℝ} (hC:0 ≤ C) (j:ℕ) :
    1 ≤ xau C j:=by
  exact Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (div_nonneg hC (Nat.cast_nonneg p)))
theorem xeo {C:ℝ} (hC:0 ≤ C) (r:ℕ)
    {p:ℕ} (hp:1 ≤ p) :
    0 ≤ (1+C/p)^r - 1 ∧
      (1+C/p)^r - 1 ≤ ((r:ℝ)*C*(1+C)^(r - 1))/p:=by
  have hp1:(1:ℝ) ≤ p:=by exact_mod_cast hp
  have hx:1 ≤ 1+C/p:=le_add_of_nonneg_right (div_nonneg hC (Nat.cast_nonneg p))
  have hupper:1+C/p ≤ 1+C:=by
    linarith [div_le_self hC hp1]
  have hn:0 ≤ (1+C/p)^r - 1:=by
    exact sub_nonneg.mpr (one_le_pow₀ hx)
  refine ⟨hn,?_⟩
  have h:=abs_pow_sub_pow_le (1+C/(p:ℝ)) 1 r
  simp only [one_pow,abs_of_nonneg hn,abs_of_nonneg (by positivity:0 ≤ 1+C/(p:ℝ)),
    abs_one,max_eq_left hx,add_sub_cancel_left,abs_of_nonneg (by positivity:0 ≤ C/(p:ℝ))] at h
  calc
    _ ≤ C/(p:ℝ)*r*(1+C/p)^(r - 1):=h
    _ ≤ C/(p:ℝ)*r*(1+C)^(r - 1):=by gcongr
    _ = _:=by ring
open Classical in
theorem xdv {C:ℝ} (hC:0 ≤ C) (r U:ℕ) :
    (∑ j ∈ Ioc 0 U,xau C j^r) ≤
      Real.exp ((r:ℝ)*C*(1+C)^(r - 1))*U:=by
  let P:=Nat.primesLE U
  let b:=fun p:ℕ => (1+C/(p:ℝ))^r - 1
  let K:=(r:ℝ)*C*(1+C)^(r - 1)
  have hK:0 ≤ K:=by dsimp [K]; positivity
  have hP (p:ℕ) (hp:p ∈ P):p.Prime:=(Nat.mem_primesLE.mp hp).2
  have hb (p:ℕ) (hp:p ∈ P):0 ≤ b p:=
    (xeo hC r (hP p hp).one_le).1
  have hbBound (p:ℕ) (hp:p ∈ P):b p/p ≤ K/(p:ℝ)^2:=by
    have h:=div_le_div_of_nonneg_right
      (xeo hC r (hP p hp).one_le).2 (Nat.cast_nonneg p)
    simpa [b,K,div_div,pow_two] using h
  have hsum:(∑ p ∈ P,b p/p) ≤ K:=by
    calc
      _ ≤ ∑ p ∈ P,K/(p:ℝ)^2:=sum_le_sum hbBound
      _ = K * ∑ p ∈ P,1/(p:ℝ)^2:=by simp_rw [div_eq_mul_inv]; rw [mul_sum]; simp
      _ ≤ K*1:=mul_le_mul_of_nonneg_left
        (by
          simpa using xcH P (by norm_num:(1:ℕ) ≠ 0)
            (fun p hp => (hP p hp).one_lt)) hK
      _ = K:=mul_one _
  have hprod:(∏ p ∈ P,(1+b p/p)) ≤ Real.exp K:=by
    calc
      _ ≤ ∏ p ∈ P,Real.exp (b p/p):=Finset.prod_le_prod
        (fun p hp => by have:=hb p hp; positivity)
        (fun p _ => by simpa [add_comm] using Real.add_one_le_exp (b p/p))
      _ = Real.exp (∑ p ∈ P,b p/p):=(Real.exp_sum _ _).symm
      _ ≤ _:=Real.exp_le_exp.mpr hsum
  have heq (j:ℕ) (hj:j ∈ Ioc 0 U):xau C j^r =
      ∏ p ∈ P,if p ∣ j then 1+b p else 1:=by
    have hj0:j ≠ 0:=Nat.ne_of_gt (mem_Ioc.mp hj).1
    have hfac:j.primeFactors = P.filter (fun p => p ∣ j):=by
      ext p
      simp only [P,mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp,hd,_⟩
        exact ⟨⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hd).trans (mem_Ioc.mp hj).2,hp⟩,hd⟩
      · rintro ⟨⟨_,hp⟩,hd⟩
        exact ⟨hp,hd,hj0⟩
    rw [xau,hfac,← prod_pow,prod_filter]
    apply prod_congr rfl
    intro p _
    simp [b]
  calc
    _ = ∑ j ∈ Ioc 0 U,∏ p ∈ P,if p ∣ j then 1+b p else 1:=sum_congr rfl heq
    _ ≤ (U:ℝ) * ∏ p ∈ P,(1+b p/p):=xgR P hP b hb U
    _ ≤ (U:ℝ)*Real.exp K:=mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg U)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xdE (B:ℕ):ℝ:=Real.log (xax B)
noncomputable def primePrefix (B:ℕ) (g:ℝ) (S:Finset ℕ):Finset ℕ:=
  if g < 1 then S.filter (fun p:ℕ => Real.log p ≤ (B:ℝ)^g) else S
noncomputable def xez (B i:ℕ):ℝ:=
  (2:ℝ)^i*Real.log (xab B)
def xfg (B L:ℕ) (τ C:ℝ) (S:Finset ℕ):Prop:=
  (∀ i ∈ Icc 1 L,(((i:ℝ)/L)/2 - τ)*xdE B ≤
      (primePrefix B ((i:ℝ)/L) S).card ∧
    ((primePrefix B ((i:ℝ)/L) S).card:ℝ) ≤
      (((i:ℝ)/L)/2+τ)*xdE B) ∧
  (∀ i:ℕ,(2/5:ℝ)*Real.log ((B:ℝ)/xez B i) - C ≤
    ((S.filter (fun p:ℕ => xez B i < Real.log p)).card:ℝ))
noncomputable def xaS (B n:ℕ):Finset ℕ:=
  (xaa B).filter (fun p => p ∣ n)
noncomputable def xbN (B:ℕ) (S:Finset ℕ):ℝ:=
  xax B^(1/2:ℝ)*(1/2:ℝ)^S.card
open Classical in
noncomputable def xcD (B L:ℕ) (τ C:ℝ) (S:Finset ℕ):ℝ:=
  if xfg B L τ C S then xbN B S else 0
theorem xjC (B L:ℕ) (τ C:ℝ) (S:Finset ℕ) :
    0 ≤ xcD B L τ C S:=by
  unfold xcD xbN
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (by unfold xax; positivity) _) (by positivity)
  · rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology NNReal
theorem xff {u:ℕ → ℝ → ℝ} {k a δ:ℝ}
    (hδ:0 < δ) (ha:a ≤ 0)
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
theorem xeK
    (hM:PublishedInputs.xaf)
    (hMP:PublishedInputs.xag)
    (c:ℕ → ℝ) {z δ:ℝ} (hc:c 0 = xaj z)
    (hz:0 < z) (hzhalf:z ≤ 1/2) (hδ:0 < δ) (H:ℕ) :
    ∃ M:ℝ,0 ≤ M ∧ ∃ L:ℝ≥0,∀ᶠ B:ℕ in atTop,
      (∀ s ∈ Set.Ici δ,|xbj c z H B s| ≤ M) ∧
      LipschitzOnWith L (xbj c z H B) (Set.Ici δ):=by
  let k:=(4:ℝ)^(-z)*(Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)
  let M:=|k| * δ^(z - 1)+1
  let L:ℝ≥0:=⟨|k*(z - 1)| * δ^(z - 2)+1,by positivity⟩
  have hfun:=xff hδ (by linarith:z - 1 ≤ 0)
    (xkx hM hMP c hc hz hzhalf hδ H)
  have hder:=xff hδ (by linarith:z - 2 ≤ 0)
    (xku hM hMP c hc hz hzhalf hδ H)
  refine ⟨M,by dsimp [M]; positivity,L,?_⟩
  filter_upwards [hfun,hder] with B hf hd
  refine ⟨hf,?_⟩
  apply (convex_Ici δ).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun s hs => (xeh c z H B (hδ.trans_le hs)).hasDerivWithinAt)
  intro s hs
  change ‖xdu c z H B s‖₊ ≤ L
  exact_mod_cast hd s hs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgM {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι → ℕ) [∀ i,NeZero (m i)]
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (F:(∀ i,ZMod (m i)) → ℝ) :
    (∑ n ∈ range (∏ i,m i),F (fun i => (n:ZMod (m i))))/(∏ i,(m i:ℝ)) =
      ∑ x,xaZ (fun i (_:ZMod (m i)) => 1/(m i:ℝ)) x*F x:=by
  classical
  let:NeZero (∏ i,m i):=⟨prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (m i))⟩
  let e:=ZMod.prodEquivPi m hcop
  have heval (n:ℕ):e (n:ZMod (∏ i,m i)) = (n : ∀ i,ZMod (m i)):=map_natCast e n
  have hr:=xdt (fun a:ZMod (∏ i,m i) => (F (e a):ℂ))
  simp only [heval] at hr
  have hr' : (∑ a:ZMod (∏ i,m i),F (e a)) =
      ∑ n ∈ range (∏ i,m i),F (fun i => (n:ZMod (m i))):=by exact_mod_cast hr
  have hs:(∑ a:ZMod (∏ i,m i),F (e a)) = ∑ x,F x:=
    e.toEquiv.sum_comp F
  rw [← hr',hs,sum_div]
  apply sum_congr rfl
  intro x _
  simp only [xaZ,prod_div_distrib,prod_const_one]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbS:ContDiffBump (11/8:ℝ) where
  rIn:=1/8
  rOut:=1/4
  rIn_pos:=by norm_num
  rIn_lt_rOut:=by norm_num
theorem xcj (x:ℝ):0 ≤ xbS x ∧ xbS x ≤ 1:=
  ⟨xbS.nonneg,xbS.le_one⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman.PublishedInputs
open Filter MeasureTheory
open scoped Topology
noncomputable def xaR (f:ArithmeticFunction ℂ) (H z:ℝ):ℂ:=
  (∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊z+H⌋₊,f n)/(H:ℂ)
noncomputable def xiV (f:ArithmeticFunction ℂ) (X t:ℝ):ℝ:=
  ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
    (1 - (f p*Complex.exp (-((t*Real.log (p:ℝ):ℝ):ℂ)*Complex.I)).re) /
      (p:ℝ)
end JointDickman.PublishedInputs
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def primeBin (x:ℝ) (J k:ℕ):Finset ℕ:=by
  classical
  exact (Finset.Ioc ⌊x^((k:ℝ)/J)⌋₊ ⌊x^(((k:ℝ)+1)/J)⌋₊).filter Nat.Prime
def binCount (E:Finset ℕ) (n:ℕ):ℕ:=∑ p ∈ E,n.factorization p
theorem xfB (E:Finset ℕ) {m n:ℕ} (hm:m ≠ 0) (hn:n ≠ 0) :
    binCount E (m*n) = binCount E m+binCount E n:=by
  simp [binCount,Nat.factorization_mul hm hn,Finset.sum_add_distrib]
theorem xfA (E:Finset ℕ) (n:ℕ)
    (h : ∀ p ∈ E,¬p ∣ n):binCount E n = 0:=by
  exact Finset.sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd (h p hp)
section Labels
variable {ι R:Type*} [Fintype ι] [CommMonoidWithZero R]
noncomputable def binLabel (E:ι → Finset ℕ) (z:ι → R):ArithmeticFunction R:=
  ⟨fun n => if n = 0 then 0 else ∏ i,z i^binCount (E i) n,by simp⟩
theorem xcu {n:ℕ} (hn:n ≠ 0) (E:ι → Finset ℕ) (z:ι → R) :
    binLabel E z n = ∏ i,z i^binCount (E i) n:=by simp [binLabel,hn]
theorem xfE (E:ι → Finset ℕ) (z:ι → R) (m n:ℕ) :
    binLabel E z (m*n) = binLabel E z m*binLabel E z n:=by
  by_cases hm:m = 0
  · simp [hm]
  by_cases hn:n = 0
  · simp [hn]
  simp only [xcu (mul_ne_zero hm hn),xcu hm,
    xcu hn,xfB _ hm hn,pow_add,Finset.prod_mul_distrib]
theorem xfC (E:ι → Finset ℕ) (z:ι → R)
    {u:ℕ} (hu:u ≠ 0) (h : ∀ i p,p ∈ E i → ¬p ∣ u) :
    binLabel E z u = 1:=by
  simp only [xcu hu]
  apply Finset.prod_eq_one
  intro i _
  rw [xfA _ _ (h i),pow_zero]
theorem xfF (E:ι → Finset ℕ) (z:ι → R)
    {u:ℕ} (hu:u ≠ 0) (h : ∀ i p,p ∈ E i → ¬p ∣ u) (n:ℕ) :
    binLabel E z (u*n) = binLabel E z n:=by
  rw [xfE,xfC E z hu h,one_mul]
end Labels
section Bounds
variable {ι:Type*} [Fintype ι] (E:ι → Finset ℕ)
theorem xip (z:ι → ℂ) (hz : ∀ i,‖z i‖ = 1)
    {n:ℕ} (hn:n ≠ 0) : ‖binLabel E z n‖ = 1:=by
  simp [xcu hn,norm_prod,norm_pow,hz]
theorem xiq (z:ι → ℂ) (hz : ∀ i,‖z i‖ = 1) (n:ℕ) :
    ‖binLabel E z n‖ ≤ 1:=by
  by_cases hn:n = 0
  · simp [hn]
  exact (xip E z hz hn).le
theorem xcP (z:ι → ℂ) (hz : ∀ i,‖z i‖ = 1)
    (μ:ℂ) (hμ : ‖μ‖ ≤ 1) (n:ℕ) : ‖binLabel E z n - μ‖ ≤ 2:=by
  calc
    _ ≤ ‖binLabel E z n‖ + ‖μ‖:=norm_sub_le _ _
    _ ≤ 1+1:=add_le_add (xiq E z hz n) hμ
    _ = 2:=by norm_num
end Bounds
theorem xiP {ι:Type*} (J:ℕ) (hJ:0 < J)
    (k:ι → ℕ) (hk : ∀ i,1 ≤ k i) {u:ℕ} (hu:u ≠ 0) :
    ∀ᶠ x:ℝ in Filter.atTop,∀ i p,p ∈ primeBin x J (k i) → ¬p ∣ u:=by
  have hJreal:(0:ℝ) < J:=by exact_mod_cast hJ
  have hlarge:=(tendsto_rpow_atTop (div_pos zero_lt_one hJreal)).eventually
    (Filter.eventually_ge_atTop (u:ℝ))
  filter_upwards [hlarge,Filter.eventually_ge_atTop (1:ℝ)] with x hx hxone
  intro i p hp hpdiv
  have hplower:x^((k i:ℝ)/J) < (p:ℝ):=
    Nat.lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hexp:(1:ℝ)/J ≤ (k i:ℝ)/J:=
    div_le_div_of_nonneg_right (by exact_mod_cast hk i) hJreal.le
  have hpower:=Real.rpow_le_rpow_of_exponent_le hxone hexp
  have hpupper:(p:ℝ) ≤ u:=by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hu) hpdiv
  linarith
theorem xfD {ι R:Type*} [Fintype ι] [CommMonoidWithZero R]
    (J:ℕ) (hJ:0 < J) (k:ι → ℕ) (hk : ∀ i,1 ≤ k i)
    (z:ι → R) {u:ℕ} (hu:u ≠ 0) :
    ∀ᶠ x:ℝ in Filter.atTop,∀ n:ℕ,
      binLabel (fun i => primeBin x J (k i)) z (u*n) =
        binLabel (fun i => primeBin x J (k i)) z n:=by
  filter_upwards [xiP J hJ k hk hu] with x hx n
  exact xfF _ z hu hx n
section Interpolation
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
end Interpolation
end JointDickman
end OAI

namespace OAI
open scoped BigOperators ComplexConjugate
namespace JointDickman
def cutSign (b:Bool):ℝ:=if b then 1 else -1
theorem xfh (b:Bool) : |cutSign b| = 1:=by
  cases b <;> norm_num [cutSign]
theorem xen {ι:Type*} [Fintype ι] (a:ι → ℝ) (C:ℝ)
    (hsign : ∀ s:ι → Bool,|∑ i,a i*cutSign (s i)| ≤ C)
    (f:ι → ℝ) (hf : ∀ i,|f i| ≤ 1) : |∑ i,a i*f i| ≤ C:=by
  classical
  let s:ι → Bool:=fun i => decide (0 ≤ a i)
  have heq:(∑ i,a i*cutSign (s i)) = ∑ i,|a i|:=by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi:0 ≤ a i
    · simp [s,cutSign,hi,abs_of_nonneg hi]
    · simp [s,cutSign,hi,abs_of_neg (lt_of_not_ge hi)]
  have hsum:(∑ i,|a i|) ≤ C:=by
    have h:=hsign s
    rw [heq,abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h
    exact h
  calc
    |∑ i,a i*f i| ≤ ∑ i,|a i*f i|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,|a i|:=by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)).trans_eq (mul_one _)
    _ ≤ C:=hsum
noncomputable def xaw {ι:Type*} [Fintype ι]
    (K:ι → ι → ℝ) (f g:ι → ℝ):ℝ:=
  ∑ i,∑ j,K i j*f i*g j
noncomputable def xal {ι:Type*} [Fintype ι]
    (K:ι → ι → ℝ) (z:ι → ℂ):ℂ:=
  ∑ i,∑ j,(K i j:ℂ)*conj (z i)*z j
theorem xjz {ι:Type*} [Fintype ι]
    (K:ι → ι → ℝ) (C:ℝ)
    (hcut : ∀ s t:ι → Bool,
      |xaw K (fun i => cutSign (s i)) (fun j => cutSign (t j))| ≤ C)
    (f g:ι → ℝ) (hf : ∀ i,|f i| ≤ 1) (hg : ∀ i,|g i| ≤ 1) :
    |xaw K f g| ≤ C:=by
  have hrow (u v:ι → ℝ) :
      xaw K u v = ∑ i,(∑ j,K i j*v j)*u i:=by
    simp only [xaw,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hcol (u v:ι → ℝ) :
      xaw K u v = ∑ j,(∑ i,K i j*u i)*v j:=by
    simp only [xaw,Finset.sum_mul]
    rw [Finset.sum_comm]
  have hs (s:ι → Bool) : |xaw K (fun i => cutSign (s i)) g| ≤ C:=by
    rw [hcol]
    apply xen _ C _ g hg
    intro t
    rw [← hcol]
    exact hcut s t
  rw [hrow]
  apply xen _ C _ f hf
  intro s
  rw [← hrow]
  exact hs s
theorem xjA {ι:Type*} [Fintype ι]
    (K:ι → ι → ℝ) (f g:ι → ℝ) :
    xaw K f g =
      4*xaw K (fun i => f i/2) (fun i => g i/2):=by
  simp only [xaw,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem xcT {ι:Type*} [Fintype ι]
    (K:ι → ι → ℝ) (C:ℝ)
    (hcut : ∀ f g:ι → ℝ,(∀ i,|f i| ≤ 1) → (∀ i,|g i| ≤ 1) →
      |xaw K f g| ≤ C)
    (f g:ι → ℝ) (hf : ∀ i,|f i| ≤ 2) (hg : ∀ i,|g i| ≤ 2) :
    |xaw K f g| ≤ 4*C:=by
  rw [xjA,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 4)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply hcut
  · intro i
    rw [abs_div,abs_of_pos (by norm_num:(0:ℝ) < 2)]
    linarith [hf i]
  · intro i
    rw [abs_div,abs_of_pos (by norm_num:(0:ℝ) < 2)]
    linarith [hg i]
theorem xfW {ι:Type*} [Fintype ι]
    (K:ι → ι → ℝ) (z:ι → ℂ) :
    (xal K z).re =
      xaw K (fun i => (z i).re) (fun i => (z i).re) +
      xaw K (fun i => (z i).im) (fun i => (z i).im):=by
  simp [xal,xaw,Complex.mul_re,Complex.mul_im,
    Finset.sum_add_distrib]
theorem xfU {ι:Type*} [Fintype ι]
    (K:ι → ι → ℝ) (z:ι → ℂ) :
    (xal K z).im =
      xaw K (fun i => (z i).re) (fun i => (z i).im) -
      xaw K (fun i => (z i).im) (fun i => (z i).re):=by
  simp [xal,xaw,Complex.mul_re,Complex.mul_im,
    Finset.sum_add_distrib,sub_eq_add_neg]
theorem xfV {ι:Type*} [Fintype ι]
    (K:ι → ι → ℝ) (C:ℝ)
    (hcut : ∀ f g:ι → ℝ,(∀ i,|f i| ≤ 1) → (∀ i,|g i| ≤ 1) →
      |xaw K f g| ≤ C)
    (z:ι → ℂ) (hz : ∀ i,‖z i‖ ≤ 2) :
    ‖xal K z‖ ≤ 16*C:=by
  have hre (i:ι) : |(z i).re| ≤ 2:=(Complex.abs_re_le_norm _).trans (hz i)
  have him (i:ι) : |(z i).im| ≤ 2:=(Complex.abs_im_le_norm _).trans (hz i)
  have hrr:=xcT K C hcut _ _ hre hre
  have hii:=xcT K C hcut _ _ him him
  have hri:=xcT K C hcut _ _ hre him
  have hir:=xcT K C hcut _ _ him hre
  calc
    ‖xal K z‖ ≤ |(xal K z).re| + |(xal K z).im|:=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 16*C:=by
      rw [xfW,xfU]
      have ha:=abs_add_le
        (xaw K (fun i => (z i).re) (fun i => (z i).re))
        (xaw K (fun i => (z i).im) (fun i => (z i).im))
      have hb:=abs_sub
        (xaw K (fun i => (z i).re) (fun i => (z i).im))
        (xaw K (fun i => (z i).im) (fun i => (z i).re))
      linarith
end JointDickman
end OAI

namespace OAI
open Finset
open scoped BigOperators
namespace JointDickman
section Extension
variable {ι A:Type*} [Fintype ι] [DecidableEq A]
end Extension
section FiniteProbability
variable {Ω:Type*} [Fintype Ω]
noncomputable def xcc (w:Ω → ℝ) (f:Ω → ℝ):ℝ:=
  ∑ x,w x*f x
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
end FiniteProbability
namespace PublishedInputs
end PublishedInputs
section TailBound
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
end TailBound
section SparseKernel
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {A:Type*} [DecidableEq A]
end SparseKernel
end JointDickman
end OAI

namespace OAI
open Finset
open scoped BigOperators
open JointDickman.PublishedInputs
namespace JointDickman
section Expectation
variable {Ω:Type*} [Fintype Ω]
theorem xhl (w:Ω → ℝ) (hw : ∀ x,0 ≤ w x)
    {f g:Ω → ℝ} (hfg : ∀ x,f x ≤ g x):xcc w f ≤ xcc w g:=by
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x) (hw x)
end Expectation
section IndependentSites
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
end IndependentSites
section ConditionalSite
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
end ConditionalSite
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xfa {α:Type*} [DecidableEq α] (S T:Finset α)
    (f:α → ℝ) (hf : ∀ x,0 ≤ f x) :
    (∑ x ∈ S ∪ T,f x) ≤ (∑ x ∈ S,f x)+(∑ x ∈ T,f x):=by
  have h:=sum_union_inter (s₁:=S) (s₂:=T) (f:=f)
  have hi:0 ≤ ∑ x ∈ S ∩ T,f x:=sum_nonneg (fun x _ => hf x)
  linarith only [h,hi]
theorem xln {α ι:Type*} [DecidableEq α] [DecidableEq ι]
    (I:Finset ι) (S:ι → Finset α) (f:α → ℝ) (hf : ∀ x,0 ≤ f x) :
    (∑ x ∈ I.biUnion S,f x) ≤ ∑ i ∈ I,∑ x ∈ S i,f x:=by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (xfa _ _ f hf).trans (add_le_add le_rfl ih)
end JointDickman
end OAI

namespace OAI
open Finset
open scoped BigOperators
open JointDickman.PublishedInputs
namespace JointDickman
section ProbabilityTransfer
variable {Ω:Type*} [Fintype Ω]
theorem xhm (w f:Ω → ℝ) (hw : ∀ x,0 ≤ w x)
    (hf : ∀ x,0 ≤ f x):0 ≤ xcc w f:=
  sum_nonneg fun x _ => mul_nonneg (hw x) (hf x)
end ProbabilityTransfer
section CutFamily
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
noncomputable def xco (K:ι → ι → ℝ):ℝ:=
  (univ:Finset ((ι → Bool) × (ι → Bool))).sup' univ_nonempty
    (fun st => |xaw K (fun i => cutSign (st.1 i)) (fun j => cutSign (st.2 j))|)
theorem xhT (K:ι → ι → ℝ) (C:ℝ)
    (hC : ∀ s t:ι → Bool,
      |xaw K (fun i => cutSign (s i)) (fun j => cutSign (t j))| ≤ C) :
    xco K ≤ C:=by
  apply Finset.sup'_le
  intro st _
  exact hC st.1 st.2
theorem xhU (K:ι → ι → ℝ) :
    xco K ≤ ∑ i,∑ j,|K i j|:=by
  apply xhT
  intro s t
  unfold xaw
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp [abs_mul,xfh]
noncomputable def xbK (K:ι → ι → ℝ):ℝ:=
  xco K/Fintype.card ι
noncomputable def xdo (K:ι → ι → ℝ):ℝ:=
  (∑ i,∑ j,|K i j|)/Fintype.card ι
theorem xem (K:ι → ι → ℝ) :
    xbK K ≤ xdo K:=
  div_le_div_of_nonneg_right (xhU K) (Nat.cast_nonneg _)
end CutFamily
section RandomMatrix
variable {Ω ι:Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
end RandomMatrix
section KernelMoments
variable {Ω ι:Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
end KernelMoments
section SiteKernel
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype A]
def xds (E:ι → ι → A → A → ℝ) (x:ι → A) (i j:ι):ℝ:=
  E i j (x i) (x j)
end SiteKernel
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open PublishedInputs
open scoped Topology
noncomputable def xcz (B:ℕ) (R:(xaa B).powerset):ℝ:=
  xaD (xaa B) (fun p => 1/(p:ℝ)) R.val
theorem xej (B:ℕ) (R:(xaa B).powerset) :
    0 ≤ xcz B R:=by
  apply xdJ (mem_powerset.mp R.property)
  intro p hp
  have hp1:(1:ℝ) ≤ p:=by exact_mod_cast (xbz B p hp).one_le
  exact ⟨by positivity,(div_le_one (by linarith:(0:ℝ) < p)).mpr hp1⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open PublishedInputs
open scoped Topology
noncomputable def xar (B L:ℕ) (τ C:ℝ):ℝ:=
  xcc (xcz B)
    (fun R => xcD B L τ C R.val)
theorem xjB (B L:ℕ) (τ C:ℝ) (S:Finset ℕ) :
    xcD B L τ C S ≤ xbN B S:=by
  unfold xcD
  split_ifs
  · exact le_rfl
  · unfold xbN
    exact mul_nonneg (Real.rpow_nonneg (by unfold xax; positivity) _) (by positivity)
theorem xhO (B:ℕ) :
    xcc (xcz B) (fun R => xbN B R.val) =
      xax B^(1/2:ℝ)*xam (xaa B) (1/2):=by
  have he:=xdK (xaa B)
    (fun p => 1/(p:ℝ)) (fun _ => (1/2:ℝ))
  simp only [prod_const] at he
  have hlocal (p:ℕ):1-1/(p:ℝ)+1/(p:ℝ)*(1/2) = 1-(1/2)/(p:ℝ):=by ring
  simp_rw [hlocal] at he
  unfold xcc xcz
  change (∑ x:(xaa B).powerset,
    (fun R:Finset ℕ => xaD (xaa B) (fun p => 1/(p:ℝ)) R *
      xbN B R) x.val) = _
  calc
    _ = ∑ R ∈ (xaa B).powerset,
        xaD (xaa B) (fun p => 1/(p:ℝ)) R*xbN B R:=
      Finset.sum_coe_sort _ _
    _ = xax B^(1/2:ℝ)*
        ∑ R ∈ (xaa B).powerset,
          xaD (xaa B) (fun p => 1/(p:ℝ)) R*(1/2:ℝ)^R.card:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro R _
      unfold xbN
      ring
    _ = _:=by rw [he]; rfl
theorem xbX (B L:ℕ) (τ C:ℝ) :
    0 ≤ xar B L τ C:=
  xhm _ _ (xej B)
    (fun R => xjC B L τ C R.val)
theorem xek (hM:xaf) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (L:ℕ) (τ C:ℝ),
      xar B L τ C ≤ K:=by
  let K:ℝ:=(4:ℝ)^(-(1/2:ℝ))+1
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  have ht:=xde hM (z:=1/2) (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (Iio_mem_nhds (show (4:ℝ)^(-(1/2:ℝ)) < K by
    dsimp [K]; linarith))] with B hB
  intro L τ C
  calc
    _ ≤ xcc (xcz B) (fun R => xbN B R.val):=
      xhl _ (xej B)
        (fun R => xjB B L τ C R.val)
    _ = xax B^(1/2:ℝ)*xam (xaa B) (1/2):=
      xhO B
    _ ≤ K:=by simpa only [mul_comm] using hB.le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem xhx {M:ℕ} (i:Fin M) (T:ℕ) :
    (∑ k:Fin M,if i < k ∧ k.val-i.val < T then xau 24 (k.val-i.val) else 0) ≤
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
    _ = ∑ k ∈ I,xau 24 (k.val-i.val):=(sum_filter _ _).symm
    _ = ∑ j ∈ I.image (fun k => k.val-i.val),xau 24 j:=(sum_image hinj).symm
    _ ≤ ∑ j ∈ Ioc 0 T,xau 24 j:=sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => zero_le_one.trans (xcF (by norm_num) j))
    _ ≤ _:=by
      simpa only [pow_one,Nat.cast_one,Nat.sub_self,pow_zero,one_mul,mul_one] using
        xdv (by norm_num:(0:ℝ) ≤ 24) 1 T
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xct (B:ℕ) (z:ℝ):ℝ:=
  Real.log (xab B)*xax B^(1 - z)
theorem xka {B:ℕ} (hB:1 < B) (z:ℝ) :
    xct B z/(B:ℝ) = 1/xax B^z:=by
  have hR:=xdd hB
  have hmul:=xdF hB
  have hB0:(B:ℝ) ≠ 0:=by exact_mod_cast (Nat.ne_zero_of_lt hB)
  have hrpow:xax B^(1 - z)*xax B^z = xax B:=by
    rw [← Real.rpow_add hR]
    simp
  unfold xct
  apply (div_eq_div_iff hB0 (Real.rpow_pos_of_pos hR z).ne').mpr
  calc
    _ = Real.log (xab B) *
        (xax B^(1 - z)*xax B^z):=by ring
    _ = B:=by rw [hrpow,mul_comm,hmul]
    _ = _:=by ring
theorem xjZ
    (hM:PublishedInputs.xaf) {z:ℝ}
    (hz:0 ≤ z) (hz1:z ≤ 1) :
    Tendsto (fun B => xct B z /
      (xam (xaa B) z*B)) atTop (𝓝 ((4:ℝ)^z)):=by
  have hlim:=(xde hM hz hz1).inv₀
    (Real.rpow_pos_of_pos (by norm_num:(0:ℝ) < 4) (-z)).ne'
  have heq:(fun B => (xam (xaa B) z*xax B^z)⁻¹) =ᶠ[atTop]
      (fun B => xct B z/(xam (xaa B) z*B)):=by
    filter_upwards [eventually_gt_atTop 1] with B hB
    conv_rhs => rw [mul_comm (xam (xaa B) z)]
    rw [div_mul_eq_div_div,xka hB]
    ring
  rw [Real.rpow_neg (by norm_num:(0:ℝ) ≤ 4)] at hlim
  simpa only [inv_inv] using hlim.congr' heq
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xfR (B:ℕ) :
    xcv B = xct B (1/2):=by
  norm_num [xcv,xct]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xfn (B:ℕ) :
    0 < xam (xaa B) (1/2):=by
  unfold xam
  apply prod_pos
  intro p hp
  have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (xbz B p hp).two_le
  exact sub_pos.mpr ((div_lt_one (by linarith:(0:ℝ) < p)).mpr (by norm_num; linarith))
theorem xdi (c:ℕ → ℝ) (H B:ℕ) {s:ℝ}
    (hB:0 < B) (hs:0 < s) :
    xaP c H B s =
      (xcv B/(xam (xaa B) (1/2)*B))*
        xbj c (1/2) H B s:=by
  rw [xeL c (1/2) H B hB hs]
  unfold xaP
  have hQ:=(xfn B).ne'
  have hB0:(B:ℝ) ≠ 0:=by exact_mod_cast hB.ne'
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem xcL
    (hM:PublishedInputs.xaf)
    (hMP:PublishedInputs.xag)
    (c:ℕ → ℝ) (hc:c 0 = xaj (1/2))
    {δ:ℝ} (hδ:0 < δ) (H:ℕ) :
    ∃ M L:ℝ,0 ≤ M ∧ 0 ≤ L ∧ ∀ᶠ B:ℕ in atTop,
      (∀ s:ℝ,δ ≤ s → |xaP c H B s| ≤ M) ∧
      (∀ s t:ℝ,δ ≤ s → δ ≤ t →
        |xaP c H B s-xaP c H B t| ≤ L*|s-t|):=by
  obtain ⟨M,hM0,L,hbound⟩:=xeK hM hMP c hc
    (by norm_num:(0:ℝ) < 1/2) (by norm_num:(1/2:ℝ) ≤ 1/2) hδ H
  let J:ℝ:=(4:ℝ)^(1/2:ℝ)+1
  have hJ:0 ≤ J:=by dsimp [J]; positivity
  have hquot : ∀ᶠ B:ℕ in atTop,
      |xcv B/(xam (xaa B) (1/2)*B)| ≤ J:=by
    have hh:=(xjZ hM
      (by norm_num:(0:ℝ) ≤ 1/2) (by norm_num:(1/2:ℝ) ≤ 1)).abs
    have hpos:=Real.rpow_pos_of_pos (by norm_num:(0:ℝ) < 4) (1/2:ℝ)
    have he:=hh.eventually (eventually_le_nhds (lt_add_one |(4:ℝ)^(1/2:ℝ)|))
    simpa only [← xfR,abs_of_pos hpos] using he
  refine ⟨J*M,J*(L:ℝ),mul_nonneg hJ hM0,mul_nonneg hJ L.coe_nonneg,?_⟩
  filter_upwards [hbound,hquot,eventually_gt_atTop 0] with B hboundB hquotB hB
  constructor
  · intro s hs
    rw [xdi c H B hB (hδ.trans_le hs),abs_mul]
    exact mul_le_mul hquotB (hboundB.1 s hs) (abs_nonneg _) hJ
  · intro s t hs ht
    rw [xdi c H B hB (hδ.trans_le hs),
      xdi c H B hB (hδ.trans_le ht),← mul_sub,abs_mul]
    have hh:=hboundB.2.dist_le_mul s hs t ht
    rw [Real.dist_eq,Real.dist_eq] at hh
    calc
      _ ≤ J*((L:ℝ)*|s-t|):=mul_le_mul hquotB hh (abs_nonneg _) hJ
      _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xkw (c:ℕ → ℝ) (z:ℝ) (H B:ℕ)
    {a b M:ℝ} (ha:0 < a) (hab:a ≤ b)
    (hbound : ∀ s ∈ Set.Icc a b,xbj c z H B s ≤ M) :
    (∫ s in a..b,xbj c z H B s) ≤ M*(b - a):=by
  have hc:ContinuousOn (xbj c z H B) (Set.Icc a b):=by
    intro s hs
    exact (xeh c z H B (ha.trans_le hs.1)).continuousAt.continuousWithinAt
  have hi:IntervalIntegrable (xbj c z H B) MeasureTheory.volume a b:=
    hc.intervalIntegrable_of_Icc hab
  have h:=intervalIntegral.integral_mono_on hab hi intervalIntegrable_const hbound
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using h
open Classical in
theorem xjm
    (hSD:PublishedInputs.xaA)
    (hSW:PublishedInputs.xaC)
    (hM:PublishedInputs.xaf)
    (hMP:PublishedInputs.xag) {z:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) :
    ∃ M C:ℝ,0 ≤ M ∧ 0 < C ∧ ∀ᶠ B:ℕ in atTop,
      ∀ a b:ℝ,1/4 ≤ a → a ≤ b → b ≤ 16/5 →
      ∀ (q:ℕ) [NeZero q],(q:ℝ) ≤ (B:ℝ)^(100:ℝ) →
      ∀ r:(ZMod q)ˣ,
      (∑ x:xaa B → Bool,
        if Real.log (xap (xaa B) x)/B ∈ Set.Ioc a b ∧
          (xap (xaa B) x:ZMod q) = r then
          xaH (fun p:xaa B => z/p.val) x else 0) ≤
        M*(b - a)/q.totient+C*(B:ℝ)^(-(80:ℝ)):=by
  obtain ⟨c,hc,_,H,C,hC,hlocal⟩:=xjn hSD hSW hM hz
  have hzpos:0 < z:=by rcases hz with rfl | rfl <;> norm_num
  have hzhalf:z ≤ 1/2:=by rcases hz with rfl | rfl <;> norm_num
  obtain ⟨M,hMpos,L,hbounded⟩:=xeK
    hM hMP c hc hzpos hzhalf (by norm_num:(0:ℝ) < 1/4) H
  have hsmall : ∀ᶠ B:ℕ in atTop,(B:ℝ)^(-(1/10:ℝ)) ≤ 1/4:=by
    have ht:=(tendsto_rpow_neg_atTop (by norm_num:(0:ℝ) < 1/10)).comp
      tendsto_natCast_atTop_atTop
    exact (ht.eventually (eventually_lt_nhds (by norm_num:(0:ℝ) < 1/4))).mono
      (fun _ h => h.le)
  refine ⟨M,C,hMpos,hC,?_⟩
  filter_upwards [hlocal,hbounded,hsmall] with B hlocalB hboundedB hsmallB
  intro a b ha hab hb q _ hq r
  have he:=hlocalB a b (hsmallB.trans ha) hab hb q hq r
  have hi:=xkw c z H B (by linarith:0 < a) hab
    (fun s hs => (le_abs_self _).trans (hboundedB.1 s (ha.trans hs.1)))
  have hφ:(0:ℝ) ≤ q.totient:=Nat.cast_nonneg _
  have hi':=div_le_div_of_nonneg_right hi hφ
  have he':=(abs_le.mp he).2
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def xcB {A:Type*} [DecidableEq A]
    (Q:Finset ℕ) (cell:ℕ → Option A) (x:Q → Bool) (a:A):ℝ:=
  xcA (xbB x) (fun y => cell (xap Q y)) a
theorem xiA {A:Type*} [DecidableEq A]
    (Q:Finset ℕ) (cell:ℕ → Option A) (x:Q → Bool) (a:A) :
    0 ≤ xcB Q cell x a:=
  xiy _ _ (xdn x) a
theorem xiB {A:Type*} [Fintype A] [DecidableEq A]
    (Q:Finset ℕ) (cell:ℕ → Option A) (x:Q → Bool) :
    (∑ a,xcB Q cell x a) ≤ 1:=by
  have h:=xiz (xbB x) (fun y => cell (xap Q y))
    (xdn x)
  simpa only [xcB,xdV] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xae (m₁ B:ℕ):ℕ:=
  m₁ * ⌈((5/2:ℝ)*(B:ℝ)^(11/10:ℝ))/m₁⌉₊
noncomputable def xac (n:ℕ):ℝ:=(5/2:ℝ)/n
noncomputable def xah (n:ℕ) (i:Fin n):ℝ:=
  1/2+(i.val:ℝ)*xac n
noncomputable def xaI (n:ℕ) (i:Fin n):ℝ:=
  1/2+((i.val:ℝ)+1)*xac n
theorem xck {m₁ B:ℕ} (hm:0 < m₁) (hB:0 < B) :
    0 < xae m₁ B:=by
  apply Nat.mul_pos hm
  apply Nat.ceil_pos.mpr
  exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by exact_mod_cast hB) _))
    (by exact_mod_cast hm)
theorem xaM {n:ℕ} (hn:0 < n):0 < xac n:=
  div_pos (by norm_num) (by exact_mod_cast hn)
theorem xcb (n:ℕ) (i:Fin n):xaI n i - xah n i = xac n:=by
  unfold xaI xah
  ring
theorem xfI (n:ℕ) (i:Fin n):1/2 ≤ xah n i:=by
  unfold xah xac
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by positivity))
theorem xfK {n:ℕ} (hn:0 < n) (i:Fin n):xaI n i ≤ 3:=by
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn
  have hi:(i.val:ℝ)+1 ≤ n:=by exact_mod_cast i.isLt
  have h:=mul_le_mul_of_nonneg_right hi (xaM hn).le
  have heq:(n:ℝ)*xac n = 5/2:=by
    unfold xac
    field_simp
  unfold xaI
  linarith
theorem xfG {n:ℕ} (hn:0 < n) (i j:Fin n) (s:ℝ)
    (hi:s ∈ Set.Ioc (xah n i) (xaI n i))
    (hj:s ∈ Set.Ioc (xah n j) (xaI n j)):i = j:=by
  apply Fin.ext
  have hmesh:=xaM hn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hij:(i.val:ℝ)+1 ≤ j.val:=by exact_mod_cast hlt
    have hle:xaI n i ≤ xah n j:=by
      unfold xaI xah
      nlinarith
    exact (not_lt_of_ge (hi.2.trans hle)) hj.1
  · have hji:(j.val:ℝ)+1 ≤ i.val:=by exact_mod_cast hgt
    have hle:xaI n j ≤ xah n i:=by
      unfold xaI xah
      nlinarith
    exact (not_lt_of_ge (hj.2.trans hle)) hi.1
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xaX (m B:ℕ):ℕ:=
  ⌈((5/2:ℝ)*(B:ℝ)^(11/10:ℝ))/m⌉₊
theorem xdM (m B:ℕ):xae m B = m*xaX m B:=rfl
noncomputable def xbV (m k:ℕ) (a:Fin m × Fin k):ℝ:=
  xah (m*k) (finProdFinEquiv a)
noncomputable def xbW (m k:ℕ) (a:Fin m × Fin k):ℝ:=
  xaI (m*k) (finProdFinEquiv a)
theorem xhI (m k:ℕ) (a:Fin m × Fin k) :
    xbW m k a - xbV m k a = xac (m*k):=xcb _ _
theorem xhF {m k:ℕ} (hm:0 < m) (hk:0 < k)
    (a b:Fin m × Fin k) (s:ℝ)
    (ha:s ∈ Set.Ioc (xbV m k a) (xbW m k a))
    (hb:s ∈ Set.Ioc (xbV m k b) (xbW m k b)):a = b:=
  finProdFinEquiv.injective (xfG (Nat.mul_pos hm hk) _ _ s ha hb)
theorem xfH {m B:ℕ} (hm:0 < m) :
    (5/2:ℝ)*(B:ℝ)^(11/10:ℝ) ≤ xae m B:=by
  have hm0:(0:ℝ) < m:=by exact_mod_cast hm
  have h:=mul_le_mul_of_nonneg_left
    (Nat.le_ceil (((5/2:ℝ)*(B:ℝ)^(11/10:ℝ))/m)) hm0.le
  simpa only [xae,Nat.cast_mul,mul_div_cancel₀ _ hm0.ne'] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xdA (q:ℕ) :
    (q.totient:ℝ) = q*∏ p ∈ q.primeFactors,(1-1/(p:ℝ)):=by
  have h:=congrArg (fun x:ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors q)
  simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,
    Rat.cast_one,Rat.cast_inv,one_div] using h
theorem xlA (hMP:PublishedInputs.xag) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ q:ℕ,
      0 < q → q ≤ B^15 → (q:ℝ) ≤ K*Real.log B*q.totient:=by
  let κ:=Real.exp (-Real.eulerMascheroniConstant)/2
  have hκ:0 < κ:=half_pos (Real.exp_pos _)
  have hlim:=hMP.comp ((tendsto_pow_atTop (by decide:(15:ℕ) ≠ 0)).comp
    tendsto_natCast_atTop_atTop)
  have hsmall:=hlim.eventually (eventually_ge_nhds (show κ < Real.exp (-Real.eulerMascheroniConstant) by
    dsimp [κ]; linarith [Real.exp_pos (-Real.eulerMascheroniConstant)]))
  refine ⟨15/κ,by positivity,?_⟩
  filter_upwards [hsmall,eventually_ge_atTop 2] with B hproduct hB
  intro q hq hqB
  have hB1:(1:ℝ) ≤ B:=by exact_mod_cast (by omega:1 ≤ B)
  have hlog:0 ≤ Real.log ((B:ℝ)^15):=Real.log_nonneg (one_le_pow₀ hB1)
  have hset:q.primeFactors ⊆ Nat.primesLE (B^15):=by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hqB,Nat.prime_of_mem_primeFactors hp⟩
  have hprod:(∏ p ∈ Nat.primesLE (B^15),(1-1/(p:ℝ))) ≤
      ∏ p ∈ q.primeFactors,(1-1/(p:ℝ)):=by
    apply prod_le_prod_of_subset_of_le_one hset
    · intro p hp
      have hp1:(1:ℝ) ≤ p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp1)
    · intro p _ _
      exact sub_le_self _ (by positivity)
  have hprod' : κ ≤ Real.log ((B:ℝ)^15)*
      ∏ p ∈ Nat.primesLE (B^15),(1-1/(p:ℝ)):=by
    simpa only [Function.comp_def,← Nat.cast_pow,Nat.floor_natCast,← xcC] using hproduct
  have hh:=hprod'.trans (mul_le_mul_of_nonneg_left hprod hlog)
  have hh':=mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg q:(0:ℝ) ≤ q)
  have hh'' : (q:ℝ)*κ ≤ (15*Real.log B)*q.totient:=by
    refine hh'.trans_eq ?_
    rw [xdA,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    ring
  calc
    _ ≤ ((15*Real.log B)*q.totient)/κ:=(le_div_iff₀ hκ).mpr hh''
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xcJ {m B:ℕ} (hm:0 < m) (hB:0 < B) :
    (B:ℝ)*xac (xae m B) ≤ (B:ℝ)^(-(1/10:ℝ)):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hn:=xck hm hB
  have hn0:(0:ℝ) < xae m B:=by exact_mod_cast hn
  have hp:=Real.rpow_pos_of_pos hB0 (11/10:ℝ)
  have hmesh:xac (xae m B) ≤ 1/(B:ℝ)^(11/10:ℝ):=by
    unfold xac
    apply (div_le_div_iff₀ hn0 hp).mpr
    simpa only [one_mul] using xfH (B:=B) hm
  calc
    _ ≤ (B:ℝ)*(1/(B:ℝ)^(11/10:ℝ)):=mul_le_mul_of_nonneg_left hmesh hB0.le
    _ = _:=by
      rw [mul_one_div]
      calc
        (B:ℝ)/(B:ℝ)^(11/10:ℝ) = (B:ℝ)^(1:ℝ)/(B:ℝ)^(11/10:ℝ):=by rw [Real.rpow_one]
        _ = _:=by rw [← Real.rpow_sub hB0]; norm_num
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def xcd (n:ℕ) (l u:ℝ):Finset (Fin n):=
  univ.filter (fun i => xah n i ≤ u ∧ l ≤ xaI n i)
theorem xhM {n:ℕ} (hn:0 < n) {l u:ℝ} (hlu:l ≤ u) :
    ((xcd n l u).card:ℝ)*xac n ≤ u-l+2*xac n:=by
  classical
  let J:=xcd n l u
  have hδ:=xaM hn
  by_cases hJ:J.Nonempty
  · let a:=J.min' hJ
    let b:=J.max' hJ
    have ha:a ∈ J:=min'_mem J hJ
    have hb:b ∈ J:=max'_mem J hJ
    have hab:a ≤ b:=min'_le J b hb
    have hcard:J.card ≤ b.val+1-a.val:=by
      have hsubset:J.image Fin.val ⊆ Icc a.val b.val:=by
        intro k hk
        obtain ⟨i,hi,rfl⟩:=mem_image.mp hk
        exact mem_Icc.mpr ⟨min'_le J i hi,le_max' J i hi⟩
      have hc:=card_le_card hsubset
      rwa [card_image_of_injective J Fin.val_injective,Nat.card_Icc] at hc
    have hcR:(J.card:ℝ) ≤ (b.val:ℝ)+1-a.val:=by
      calc
        (J.card:ℝ) ≤ ((b.val+1-a.val:ℕ):ℝ):=by exact_mod_cast hcard
        _ = _:=by rw [Nat.cast_sub (show a.val ≤ b.val+1 by omega),Nat.cast_add,Nat.cast_one]
    have ha' : l ≤ xaI n a:=(mem_filter.mp ha).2.2
    have hb' : xah n b ≤ u:=(mem_filter.mp hb).2.1
    have hlen:=mul_le_mul_of_nonneg_right hcR hδ.le
    dsimp [xah,xaI] at ha' hb'
    dsimp [J] at hlen
    nlinarith
  · have he:J = ∅:=not_nonempty_iff_eq_empty.mp hJ
    change (J.card:ℝ)*xac n ≤ _
    rw [he,card_empty,Nat.cast_zero,zero_mul]
    linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xhP (S:Finset ℤ) {a b:ℝ} (hab:a ≤ b)
    (hS : ∀ m ∈ S,a ≤ (m:ℝ) ∧ (m:ℝ) ≤ b) :
    (S.card:ℝ) ≤ b-a+1:=by
  classical
  by_cases hne:S.Nonempty
  · let lo:=S.min' hne
    let hi:=S.max' hne
    have hlo:lo ∈ S:=min'_mem S hne
    have hhi:hi ∈ S:=max'_mem S hne
    have hord:lo ≤ hi:=min'_le S hi hhi
    have hc:S.card ≤ (hi-lo+1).toNat:=by
      have hs:S ⊆ Icc lo hi:=fun m hm => mem_Icc.mpr ⟨min'_le S m hm,le_max' S m hm⟩
      have he:hi+1-lo = hi-lo+1:=by ring
      simpa only [Int.card_Icc,he] using card_le_card hs
    have hz:0 ≤ hi-lo+1:=by omega
    have hcast:(S.card:ℝ) ≤ (hi:ℝ)-(lo:ℝ)+1:=by
      have hh:(S.card:ℤ) ≤ hi-lo+1:=by
        have hh:=Int.ofNat_le.mpr hc
        simpa only [Int.toNat_of_nonneg hz] using hh
      exact_mod_cast hh
    exact hcast.trans (by linarith [(hS lo hlo).1,(hS hi hhi).2])
  · have he:=not_nonempty_iff_eq_empty.mp hne
    simp only [he,card_empty,Nat.cast_zero]
    linarith
theorem xhN {B t L U:ℝ} (hB:0 < B) (ht:0 < t)
    (hLU:L ≤ U) {n:ℕ} (hn:0 < n) (S:Finset ℤ) (i:Fin n) :
    ((S.filter (fun (m:ℤ) => i ∈ xcd n
      (((m:ℝ)*t+L)/B) (((m:ℝ)*t+U)/B))).card:ℝ) ≤
        (B*xac n+U-L)/t+1:=by
  classical
  let a:=(B*xah n i-U)/t
  let b:=(B*xaI n i-L)/t
  have hab:a ≤ b:=by
    apply (div_le_div_iff_of_pos_right ht).mpr
    have hwidth:=xcb n i
    nlinarith [xaM hn]
  have hbnd:=xhP
    (S.filter (fun (m:ℤ) => i ∈ xcd n (((m:ℝ)*t+L)/B) (((m:ℝ)*t+U)/B))) hab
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
  have hw:=xcb n i
  field_simp
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
def xfd (A:Type*):A × (ZMod 1)ˣ ≃ A where
  toFun:=Prod.fst
  invFun a:=(a,1)
  left_inv a:=by cases a with | mk a r => exact Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _:=rfl
noncomputable def xdr {A:Type*} [DecidableEq A]
    (B:ℕ) (lower upper:A → ℝ) (n:ℕ):Option A:=
  (xcO B 1 lower upper n).map (xfd A)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open Classical in
theorem xih {D:Type*} [DecidableEq D]
    (B:ℕ) (lower upper:D → ℝ)
    (hdisjoint : ∀ d e s,s ∈ Set.Ioc (lower d) (upper d) →
      s ∈ Set.Ioc (lower e) (upper e) → d = e)
    (n:ℕ) (i:D) :
    xdr B lower upper n = some i ↔
      Real.log n/B ∈ Set.Ioc (lower i) (upper i):=by
  unfold xdr
  constructor
  · intro he
    obtain ⟨⟨d,r⟩,hc,hi⟩:=Option.map_eq_some_iff.mp he
    change d = i at hi
    subst d
    exact ((xep B 1 lower upper hdisjoint n i r).mp hc).1
  · intro hi
    have hc:xcO B 1 lower upper n = some (i,1):=
      (xep B 1 lower upper hdisjoint n i 1).mpr
        ⟨hi,Subsingleton.elim _ _⟩
    simp [hc,xfd]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def xay (m B:ℕ) (t L U:ℝ) (k:ℤ) :
    Finset (Fin (xae m B)):=
  xcd (xae m B) (((k:ℝ)*t+L)/B) (((k:ℝ)*t+U)/B)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem xlC
    (hMP:PublishedInputs.xag) {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ q:ℕ in atTop,1/(q.totient:ℝ) ≤ (q:ℝ)^(-1+ε):=by
  obtain ⟨K,hK,hbound⟩:=xlA hMP
  have hlim:=((xdq 1 hε).const_mul K).comp
    tendsto_natCast_atTop_atTop
  simp only [mul_zero] at hlim
  filter_upwards [hbound,hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_ge_atTop 1] with q hboundq hsmall hq
  have hq0:(0:ℝ) < q:=by exact_mod_cast (show 0 < q by omega)
  have hφ0:(0:ℝ) < q.totient:=by
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < q by omega))
  have hlogpower:K*Real.log q ≤ (q:ℝ)^ε:=by
    apply (div_le_one (Real.rpow_pos_of_pos hq0 ε)).mp
    simpa only [Function.comp_def,Real.rpow_one,mul_div_assoc] using hsmall
  have hφ:1/(q.totient:ℝ) ≤ K*Real.log q/q:=by
    apply (div_le_div_iff₀ hφ0 hq0).mpr
    simpa only [one_mul] using hboundq q (by omega)
      (Nat.le_self_pow (by norm_num:15 ≠ 0) q)
  calc
    _ ≤ K*Real.log q/q:=hφ
    _ ≤ (q:ℝ)^ε/(q:ℝ):=div_le_div_of_nonneg_right hlogpower hq0.le
    _ = (q:ℝ)^ε/(q:ℝ)^(1:ℝ):=by rw [Real.rpow_one]
    _ = _:=by rw [← Real.rpow_sub hq0]; congr 1; ring
theorem xdz
    (hMP:PublishedInputs.xag) :
    Summable (fun q:ℕ => 1/(q.totient:ℝ)^2):=by
  have hbound:=xlC hMP (by norm_num:(0:ℝ) < 1/4)
  have hmaj:Summable (fun q:ℕ => (q:ℝ)^(-3/2:ℝ)):=
    Real.summable_nat_rpow.mpr (by norm_num)
  apply Summable.of_norm_bounded_eventually_nat hmaj
  filter_upwards [hbound,eventually_ge_atTop 1] with q hq hq1
  have hq0:(0:ℝ) < q:=by exact_mod_cast (show 0 < q by omega)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity:0 ≤ 1/(q.totient:ℝ)^2)]
  calc
    _ = (1/(q.totient:ℝ))^2:=by ring
    _ ≤ ((q:ℝ)^(-1+(1/4:ℝ)))^2:=pow_le_pow_left₀ (by positivity) hq 2
    _ = _:=by rw [← Real.rpow_mul_natCast hq0.le]; norm_num
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology ArithmeticFunction.Moebius
noncomputable def xaq (j q:ℕ):ℝ:=
  if q.Coprime j then (μ q:ℝ)/(q.totient:ℝ)^2 else 0
noncomputable def Zaa (j:ℕ):ℝ:=
  (j:ℝ)/j.totient * ∑' q,xaq j q
theorem xeM (j:ℕ):xaq j 1 = 1:=by
  simp [xaq]
theorem xkJ (j:ℕ) {a b:ℕ} (hab:a.Coprime b) :
    xaq j (a*b) =
      xaq j a*xaq j b:=by
  have hm:=ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab
  simp only [xaq,Nat.coprime_mul_iff_left,Nat.totient_mul hab,hm,
    Int.cast_mul,Nat.cast_mul]
  split_ifs <;> simp_all [div_mul_div_comm,mul_pow]
theorem xdw (j q:ℕ) :
    ‖xaq j q‖ ≤ 1/(q.totient:ℝ)^2:=by
  unfold xaq
  split_ifs
  · rw [norm_div,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q))
  · simp only [norm_zero]
    positivity
theorem xeN
    (hMP:PublishedInputs.xag) (j:ℕ) :
    Summable (fun q => ‖xaq j q‖):=by
  exact (xdz hMP).of_nonneg_of_le (fun _ => norm_nonneg _)
    (xdw j)
theorem xkK (j:ℕ) {p e:ℕ}
    (hp:p.Prime) (he:2 ≤ e):xaq j (p^e) = 0:=by
  have hm:μ (p^e) = 0:=by
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (show e ≠ 0 by omega),
      if_neg (show e ≠ 1 by omega)]
  simp [xaq,hm]
theorem xkP (j:ℕ) {p:ℕ} (hp:p.Prime) :
    (∑' e:ℕ,xaq j (p^e)) =
      if p ∣ j then 1 else 1-1/((p:ℝ)-1)^2:=by
  classical
  have hs:(∑' e:ℕ,xaq j (p^e)) =
      ∑ e ∈ ({0,1} : Finset ℕ),xaq j (p^e):=by
    apply tsum_eq_sum
    intro e he
    apply xkK j hp
    simp only [mem_insert,mem_singleton,not_or] at he
    omega
  rw [hs]
  simp only [sum_insert,mem_singleton,zero_ne_one,not_false_eq_true,sum_singleton,pow_zero,
    xeM,pow_one]
  rw [xaq,ArithmeticFunction.moebius_apply_prime hp,Nat.totient_prime hp]
  have hp1:1 ≤ p:=hp.one_le
  rw [Nat.cast_sub hp1]
  simp only [Nat.cast_one,Int.cast_neg,Int.cast_one,hp.coprime_iff_not_dvd]
  by_cases hd:p ∣ j <;> simp [hd,sub_eq_add_neg,neg_div]
theorem xkN (hMP:PublishedInputs.xag) (j:ℕ) :
    HasProd (fun p:Nat.Primes =>
      if (p:ℕ) ∣ j then (1:ℝ) else 1-1/((p:ℝ)-1)^2)
      (∑' q,xaq j q):=by
  have hz:xaq j 0 = 0:=by simp [xaq]
  have h:=EulerProduct.eulerProduct_hasProd (xeM j)
    (fun {_ _} hab => xkJ j hab)
    (xeN hMP j) hz
  have he:(fun p:Nat.Primes => ∑' e,xaq j ((p:ℕ)^e)) =
      (fun p:Nat.Primes => if (p:ℕ) ∣ j then (1:ℝ) else 1-1/((p:ℝ)-1)^2):=by
    funext p
    exact xkP j p.property
  rwa [he] at h
theorem xdx (j:ℕ) (p:Nat.Primes) :
    0 ≤ (if (p:ℕ) ∣ j then (1:ℝ) else 1-1/((p:ℝ)-1)^2) ∧
    (if (p:ℕ) ∣ j then (1:ℝ) else 1-1/((p:ℝ)-1)^2) ≤ 1:=by
  have hp:(2:ℝ) ≤ p:=by exact_mod_cast p.property.two_le
  split_ifs
  · exact ⟨zero_le_one,le_rfl⟩
  · have hs:1 ≤ ((p:ℝ)-1)^2:=by nlinarith
    have hd:1/((p:ℝ)-1)^2 ≤ 1:=(div_le_one (by positivity)).mpr hs
    constructor
    · linarith
    · exact sub_le_self _ (by positivity)
theorem xeO (hMP:PublishedInputs.xag) (j:ℕ) :
    0 ≤ Zaa j ∧ Zaa j ≤ (j:ℝ)/j.totient:=by
  have h:=xkN hMP j
  have hlo:0 ≤ ∑' q,xaq j q:=
    h.nonneg (fun p => (xdx j p).1)
  have hhi:(∑' q,xaq j q) ≤ 1:=by
    apply le_of_tendsto' h
    intro s
    exact prod_le_one (fun p _ => (xdx j p).1)
      (fun p _ => (xdx j p).2)
  constructor
  · exact mul_nonneg (by positivity) hlo
  · simpa only [Zaa,mul_one] using
      mul_le_mul_of_nonneg_left hhi (show 0 ≤ (j:ℝ)/j.totient by positivity)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def xbE (Q:ℕ):ℝ:=
  ∑' k:ℕ,1/((k+Q).totient:ℝ)^2
theorem xkL (Q:ℕ):0 ≤ xbE Q:=
  tsum_nonneg (fun _ => by positivity)
theorem xkM :
    Tendsto xbE atTop (𝓝 0):=
  tendsto_sum_nat_add (fun q:ℕ => 1/(q.totient:ℝ)^2)
theorem xkU (hMP:PublishedInputs.xag)
    (j Q:ℕ) :
    ‖(∑' q,xaq j q) - ∑ q ∈ range Q,xaq j q‖ ≤
      xbE Q:=by
  have hnorm:=xeN hMP j
  have hsum:=hnorm.of_norm
  have hnQ:Summable (fun k => ‖xaq j (k+Q)‖):=
    hnorm.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have hmQ:Summable (fun k:ℕ => 1/((k+Q).totient:ℝ)^2):=
    (xdz hMP).comp_injective (fun _ _ h => Nat.add_right_cancel h)
  rw [← hsum.sum_add_tsum_nat_add Q,add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hnQ).trans
    (hnQ.tsum_le_tsum (fun k => xdw j (k+Q)) hmQ)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xdW {n:ℕ} (hn:0 < n)
    (K:Fin n → Fin n → ℝ) {B C M:ℝ}
    (hB:0 < B) (hC:0 ≤ C) (hM:0 ≤ M)
    (hmesh:B*xac n ≤ 1)
    (hK : ∀ i j,|K i j| ≤ M*B)
    (hsupp : ∀ i j,K i j ≠ 0 →
      |xah n i-xah n j| ≤ C/B) (i:Fin n) :
    (∑ j,xac n*|K i j|) ≤ 2*M*(C+1):=by
  classical
  let J:=xcd n (xah n i-C/B) (xah n i+C/B)
  have hr:0 ≤ C/B:=div_nonneg hC hB.le
  have hlen:=xhM hn (show xah n i-C/B ≤
    xah n i+C/B by linarith)
  have he:(∑ j,xac n*|K i j|) = ∑ j ∈ J,xac n*|K i j|:=by
    apply Eq.symm
    apply sum_subset (subset_univ J)
    intro j _ hj
    have hk:K i j = 0:=by
      by_contra hk
      have hb:=abs_le.mp (hsupp i j hk)
      have hw:=xcb n j
      apply hj
      simp only [J,xcd,mem_filter,mem_univ,true_and]
      constructor <;> linarith [xaM hn]
    simp [hk]
  rw [he]
  calc
    _ ≤ ∑ _j ∈ J,xac n*(M*B):=
      sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hK i j) (xaM hn).le)
    _ = ((J.card:ℝ)*xac n)*(M*B):=by
      rw [sum_const,nsmul_eq_mul]
      ring
    _ ≤ (2*(C/B)+2*xac n)*(M*B):=by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hM hB.le)
      exact hlen.trans_eq (by ring)
    _ = 2*M*(C+B*xac n):=by field_simp
    _ ≤ 2*M*(C+1):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
theorem xdX {n:ℕ} (hn:0 < n)
    (K:Fin n → Fin n → ℝ) {B C M:ℝ}
    (hB:0 < B) (hC:0 ≤ C) (hM:0 ≤ M)
    (hmesh:B*xac n ≤ 1)
    (hK : ∀ i j,|K i j| ≤ M*B)
    (hsupp : ∀ i j,K i j ≠ 0 →
      |xah n i-xah n j| ≤ C/B) :
    (∀ i,(∑ j,xac n*|K i j|) ≤ 2*M*(C+1)) ∧
    (∀ j,(∑ i,xac n*|K i j|) ≤ 2*M*(C+1)):=by
  refine ⟨xdW hn K hB hC hM hmesh hK hsupp,?_⟩
  apply xdW hn (fun i j => K j i) hB hC hM hmesh (fun i j => hK j i)
  intro i j hij
  simpa only [abs_sub_comm] using hsupp j i hij
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
noncomputable def xbT (m B:ℕ) :
    Fin m × Fin (xaX m B) ≃ Fin (xae m B):=finProdFinEquiv
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
noncomputable def xaF (m B:ℕ) (t L U:ℝ) (S:Finset ℤ)
    (V:ℤ → Fin (xae m B) → Fin (xae m B) → ℝ)
    (i j:Fin (xae m B)):ℝ:=
  (B:ℝ)*∑ k ∈ S,if i ∈ xay m B t L U k ∧
    j ∈ xay m B t L U k then V k i j else 0
theorem xhA {m B:ℕ} (hm:0 < m) (hB:1 ≤ B)
    {t L U:ℝ} {k:ℤ} {i j:Fin (xae m B)}
    (hi:i ∈ xay m B t L U k)
    (hj:j ∈ xay m B t L U k) :
    |xah (xae m B) i-xah (xae m B) j| ≤
      (U-L+1)/B:=by
  have hBpos:0 < B:=by omega
  have hBr:(0:ℝ) < B:=by exact_mod_cast hBpos
  have hmesh:(B:ℝ)*xac (xae m B) ≤ 1:=
    (xcJ hm hBpos).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le
        (show (1:ℝ) ≤ B by exact_mod_cast hB) (by norm_num:(-(1/10:ℝ)) ≤ 0))
  have hi':=(mem_filter.mp hi).2
  have hj':=(mem_filter.mp hj).2
  have hwi:=xcb (xae m B) i
  have hwj:=xcb (xae m B) j
  have hilo:=(div_le_iff₀ hBr).mp hi'.2
  have hihi:=(le_div_iff₀ hBr).mp hi'.1
  have hjlo:=(div_le_iff₀ hBr).mp hj'.2
  have hjhi:=(le_div_iff₀ hBr).mp hj'.1
  apply abs_le.mpr
  constructor
  · have hh:xah (xae m B) j-
        xah (xae m B) i ≤ (U-L+1)/B:=by
      apply (le_div_iff₀ hBr).mpr
      nlinarith
    linarith
  · apply (le_div_iff₀ hBr).mpr
    nlinarith
theorem xec {m B:ℕ} (hm:0 < m) (hB:1 ≤ B)
    {t L U M:ℝ} (ht:0 < t) (hLU:L ≤ U) (hM:0 ≤ M)
    (S:Finset ℤ)
    (V:ℤ → Fin (xae m B) → Fin (xae m B) → ℝ)
    (hV : ∀ k ∈ S,∀ i j,|V k i j| ≤ M) :
    (∀ i j,|xaF m B t L U S V i j| ≤ (((1+U-L)/t+1)*M)*B) ∧
    (∀ i j,xaF m B t L U S V i j ≠ 0 →
      |xah (xae m B) i-xah (xae m B) j| ≤
        (U-L+1)/B):=by
  classical
  have hBpos:0 < B:=by omega
  have hBr:(0:ℝ) < B:=by exact_mod_cast hBpos
  have hmesh:(B:ℝ)*xac (xae m B) ≤ 1:=
    (xcJ hm hBpos).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le
        (show (1:ℝ) ≤ B by exact_mod_cast hB) (by norm_num:(-(1/10:ℝ)) ≤ 0))
  constructor
  · intro i j
    let A:=S.filter (fun k => i ∈ xay m B t L U k)
    have hcard:(A.card:ℝ) ≤ (1+U-L)/t+1:=
      (xhN hBr ht hLU (xck hm hBpos) S i).trans
        (by gcongr)
    have hterm (k:ℤ) (hk:k ∈ S) :
        |(if i ∈ xay m B t L U k ∧
          j ∈ xay m B t L U k then V k i j else 0)| ≤
          if i ∈ xay m B t L U k then M else 0:=by
      by_cases hi:i ∈ xay m B t L U k
      · by_cases hj:j ∈ xay m B t L U k
        · simpa only [hi,hj,and_self,ite_true] using hV k hk i j
        · simpa [hi,hj] using hM
      · simp [hi]
    unfold xaF
    rw [abs_mul,abs_of_pos hBr]
    calc
      _ ≤ (B:ℝ)*∑ k ∈ S,|(if i ∈ xay m B t L U k ∧
          j ∈ xay m B t L U k then V k i j else 0)|:=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hBr.le
      _ ≤ (B:ℝ)*∑ k ∈ S,if i ∈ xay m B t L U k then M else 0:=
        mul_le_mul_of_nonneg_left (sum_le_sum hterm) hBr.le
      _ = (B:ℝ)*((A.card:ℝ)*M):=by rw [← sum_filter,sum_const,nsmul_eq_mul]
      _ ≤ (B:ℝ)*(((1+U-L)/t+1)*M):=by gcongr
      _ = _:=by ring
  · intro i j hne
    have hs:(∑ k ∈ S,if i ∈ xay m B t L U k ∧
        j ∈ xay m B t L U k then V k i j else 0) ≠ 0:=by
      intro hs
      exact hne (by simp [xaF,hs])
    obtain ⟨k,_hk,hkv⟩:=exists_ne_zero_of_sum_ne_zero hs
    have hij:i ∈ xay m B t L U k ∧
        j ∈ xay m B t L U k:=by
      by_contra h
      exact hkv (if_neg h)
    exact xhA hm hB hij.1 hij.2
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology SchwartzMap
noncomputable def xaY (m B:ℕ) (t β:ℝ) (d:ℤ → ℝ)
    (w₁ w₂ w:ℝ → ℝ) (k:ℤ) (i j:Fin (xae m B)):ℝ:=
  let zi:=Real.exp ((B:ℝ)*xah (xae m B) i)/Real.exp ((k:ℝ)*t)
  let zj:=Real.exp ((B:ℝ)*xah (xae m B) j)/Real.exp ((k:ℝ)*t)
  d k*w₁ zi*w₂ zj*w (β*zi-β*zj)
theorem xdT (m B:ℕ) (t β:ℝ) (S:Finset ℤ)
    (d:ℤ → ℝ) (w₁ w₂ w:ℝ → ℝ) {D M₁ M₂ M:ℝ}
    (hD:0 ≤ D) (hM₁:0 ≤ M₁) (hM₂:0 ≤ M₂)
    (hd : ∀ k ∈ S,|d k| ≤ D) (hw₁ : ∀ x,|w₁ x| ≤ M₁)
    (hw₂ : ∀ x,|w₂ x| ≤ M₂) (hw : ∀ x,|w x| ≤ M) :
    ∀ k ∈ S,∀ i j,|xaY m B t β d w₁ w₂ w k i j| ≤ D*M₁*M₂*M:=by
  intro k hk i j
  unfold xaY
  simp only [abs_mul]
  exact mul_le_mul (mul_le_mul (mul_le_mul (hd k hk) (hw₁ _) (abs_nonneg _) hD)
    (hw₂ _) (abs_nonneg _) (mul_nonneg hD hM₁)) (hw _) (abs_nonneg _)
      (mul_nonneg (mul_nonneg hD hM₁) hM₂)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xcr (m B:ℕ) (x:xaa B → Bool)
    (a:Fin m × Fin (xaX m B)):ℝ:=
  xcB (xaa B)
    (xdr B (xbV m (xaX m B))
      (xbW m (xaX m B))) x a
noncomputable def xai (m B:ℕ) (d:Fin m)
    (x:xaa B → Bool):ℝ:=
  (∑ r:Fin (xaX m B),xcr m B x (d,r))/xac m
theorem xdL {m B:ℕ} (hm:0 < m) (hB:0 < B) :
    0 < xaX m B:=by
  have h:=xck hm hB
  rw [xdM] at h
  exact Nat.pos_of_ne_zero (by intro he; simp [he] at h)
theorem xfJ {m B:ℕ} (hm:0 < m) (hB:0 < B) :
    xac (xae m B)*(xaX m B:ℝ) = xac m:=by
  have hm0:(m:ℝ) ≠ 0:=by exact_mod_cast hm.ne'
  have hk0:(xaX m B:ℝ) ≠ 0:=by
    exact_mod_cast (xdL hm hB).ne'
  unfold xac
  rw [xdM,Nat.cast_mul]
  field_simp
theorem xbL {m B:ℕ} (hm:0 < m)
    (d:Fin m) (x:xaa B → Bool) :
    0 ≤ xai m B d x ∧ xai m B d x ≤ 1/xac m:=by
  have hp (a:Fin m × Fin (xaX m B)) :
      0 ≤ xcr m B x a:=xiA _ _ _ _
  have hsum:(∑ r,xcr m B x (d,r)) ≤ 1:=by
    have hh:=single_le_sum (s:=univ) (f:=fun e:Fin m =>
      ∑ r,xcr m B x (e,r))
      (fun e _ => sum_nonneg (fun r _ => hp (e,r))) (mem_univ d)
    have htotal:(∑ e:Fin m,∑ r,xcr m B x (e,r)) ≤ 1:=by
      rw [← Fintype.sum_prod_type]
      exact xiB _ _ _
    exact hh.trans htotal
  unfold xai
  exact ⟨div_nonneg (sum_nonneg (fun r _ => hp (d,r))) (xaM hm).le,
    div_le_div_of_nonneg_right hsum (xaM hm).le⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xcN {D R:Type*} [Fintype R]
    (δ:ℝ) (K:D × R → D × R → ℝ) (d e:D):ℝ:=
  δ^2*∑ r,∑ s,K (d,r) (e,s)
noncomputable def xbb (m B:ℕ)
    (K:Fin (xae m B) → Fin (xae m B) → ℝ) :
    Fin m → Fin m → ℝ:=
  xcN (xac (xae m B))
    (fun a b => K (xbT m B a) (xbT m B b))
noncomputable def xcR (m B:ℕ)
    (K:Fin (xae m B) → Fin (xae m B) → ℝ)
    (x y:xaa B → Bool):ℝ:=
  ∑ d,∑ e,xbb m B K d e*
    xai m B d x*xai m B e y
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open scoped SchwartzMap
noncomputable def xfb:ContDiffBump (9/4:ℝ) where
  rIn:=7/4
  rOut:=2
  rIn_pos:=by norm_num
  rIn_lt_rOut:=by norm_num
noncomputable def xaB (n:ℕ):𝓢(ℝ,ℝ):=
  (xfb.hasCompactSupport.mul_left (f:=fun x:ℝ => x^n)).toSchwartzMap
    ((contDiff_id.pow n).mul xfb.contDiff)
theorem xby (w:𝓢(ℝ,ℝ)) :
    ∃ M D:ℝ,0 ≤ M ∧ 0 ≤ D ∧ (∀ x,|w x| ≤ M) ∧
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
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology SchwartzMap
noncomputable def xdC (P:MvPolynomial (Fin 4) ℝ)
    (d:Fin 4 →₀ ℕ) (m B j:ℕ) (c:ℕ → ℝ) (H:ℕ)
    (T t:ℝ) (S:Finset ℤ) (s r:ℤ → ℝ) :
    (xaa B → Bool) → (xaa B → Bool) → ℝ:=
  xcR m B
    (xaF m B t (Real.log (1/4)) (Real.log (17/4)) S
      (xaY m B t (T/j)
        (fun k => (r k*(P.coeff d*(s k)^(d 3)))*
          xaP c H B (Real.log (Real.exp ((k:ℝ)*t)/T)/B))
        (xaB (d 0)) (xaB (d 1)) (xaB (d 2))))
noncomputable def xdB (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B j:ℕ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (H:(Fin 4 →₀ ℕ) → ℕ) (T t:ℝ) (S:Finset ℤ) (s r:ℤ → ℝ)
    (x y:xaa B → Bool):ℝ:=
  ∑ d ∈ P.support,xdC P d (m d) B j (c d) (H d) T t S s r x y
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xhG {D R:Type*} [Fintype D] [Fintype R]
    (δ:ℝ) (K:D × R → D × R → ℝ) {C:ℝ} (hδ:0 ≤ δ)
    (hrow : ∀ a,(∑ b,δ*|K a b|) ≤ C) (d e:D) :
    |xcN δ K d e| ≤ δ*(Fintype.card R:ℝ)*C:=by
  have hpart (r:R):(∑ s,δ*|K (d,r) (e,s)|) ≤ C:=by
    have hh:=single_le_sum (s:=univ) (f:=fun b:D => ∑ s,δ*|K (d,r) (b,s)|)
      (fun b _ => sum_nonneg (fun s _ => mul_nonneg hδ (abs_nonneg _))) (mem_univ e)
    exact hh.trans (by simpa only [Fintype.sum_prod_type] using hrow (d,r))
  calc
    _ = δ^2*|∑ r,∑ s,K (d,r) (e,s)|:=by
      rw [xcN,abs_mul,abs_of_nonneg (sq_nonneg δ)]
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
theorem xeu {m B:ℕ} (hm:0 < m) (hB:0 < B)
    (K:Fin (xae m B) → Fin (xae m B) → ℝ)
    {C:ℝ} (hrow : ∀ i,(∑ j,xac (xae m B)*|K i j|) ≤ C)
    (d e:Fin m) : |xbb m B K d e| ≤ xac m*C:=by
  have hr (a:Fin m × Fin (xaX m B)) :
      (∑ b,xac (xae m B)*
        |K (xbT m B a) (xbT m B b)|) ≤ C:=by
    rw [(xbT m B).sum_comp
      (fun j => xac (xae m B)*|K (xbT m B a) j|)]
    exact hrow _
  have hh:=xhG (xac (xae m B))
    (fun a b => K (xbT m B a) (xbT m B b))
    (xaM (xck hm hB)).le hr d e
  simpa only [xbb,Fintype.card_fin,xfJ hm hB] using hh
theorem xiU {m B:ℕ} (hm:0 < m) (hB:0 < B)
    (K:Fin (xae m B) → Fin (xae m B) → ℝ)
    {C:ℝ} (hC:0 ≤ C)
    (hrow : ∀ i,(∑ j,xac (xae m B)*|K i j|) ≤ C)
    (x y:xaa B → Bool) :
    |xcR m B K x y| ≤ (m:ℝ)^2*C/xac m:=by
  have hμ:=xaM hm
  have hterm (d e:Fin m) :
      |xbb m B K d e*xai m B d x*xai m B e y| ≤
        C/xac m:=by
    rw [abs_mul,abs_mul,
      abs_of_nonneg (xbL hm d x).1,
      abs_of_nonneg (xbL hm e y).1]
    have hh:=mul_le_mul
      (mul_le_mul (xeu hm hB K hrow d e)
        (xbL hm d x).2 (xbL hm d x).1
        (mul_nonneg hμ.le hC))
      (xbL hm e y).2 (xbL hm e y).1
      (by positivity:0 ≤ xac m*C*(1/xac m))
    exact hh.trans_eq (by field_simp)
  unfold xcR
  calc
    _ ≤ ∑ d:Fin m,∑ e:Fin m,
        |xbb m B K d e*xai m B d x*xai m B e y|:=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun d _ => abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _d:Fin m,∑ _e:Fin m,C/xac m:=
      sum_le_sum (fun d _ => sum_le_sum (fun e _ => hterm d e))
    _ = _:=by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xhD {m B:ℕ} (hm:0 < m) (hB:1 ≤ B)
    {t β a b D M₁ M₂ M₀:ℝ} (ht:0 < t) (ha:0 < a) (hab:a ≤ b)
    (hD:0 ≤ D) (hM₁:0 ≤ M₁) (hM₂:0 ≤ M₂) (hM₀:0 ≤ M₀)
    (S:Finset ℤ) (d:ℤ → ℝ) (w₁ w₂ w:ℝ → ℝ)
    (hd : ∀ k ∈ S,|d k| ≤ D)
    (hw₁ : ∀ z,|w₁ z| ≤ M₁) (hw₂ : ∀ z,|w₂ z| ≤ M₂) (hw : ∀ z,|w z| ≤ M₀)
    (x y:xaa B → Bool) :
    |xcR m B
      (xaF m B t (Real.log a) (Real.log b) S
        (xaY m B t β d w₁ w₂ w)) x y| ≤
      (m:ℝ)^2*(2*((((1+Real.log b-Real.log a)/t+1)*(D*M₁*M₂*M₀)))*
        (Real.log b-Real.log a+2))/xac m:=by
  have hBpos:0 < B:=by omega
  have hBr:(0:ℝ) < B:=by exact_mod_cast hBpos
  have hB1:(1:ℝ) ≤ B:=by exact_mod_cast hB
  have hlogs:=Real.log_le_log ha hab
  let M:=((1+Real.log b-Real.log a)/t+1)*(D*M₁*M₂*M₀)
  have hoverlap:0 ≤ (1+Real.log b-Real.log a)/t+1:=
    add_nonneg (div_nonneg (by linarith) ht.le) zero_le_one
  have hM:0 ≤ M:=mul_nonneg hoverlap (by positivity)
  have hwidth:0 ≤ Real.log b-Real.log a+1:=by linarith
  have hwidth' : 0 ≤ Real.log b-Real.log a+2:=by linarith
  have hmesh:(B:ℝ)*xac (xae m B) ≤ 1:=
    (xcJ hm hBpos).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num : -(1/10:ℝ) ≤ 0))
  obtain ⟨hheight,hsupp⟩:=xec hm hB ht hlogs
    (by positivity:0 ≤ D*M₁*M₂*M₀) S (xaY m B t β d w₁ w₂ w)
    (xdT m B t β S d w₁ w₂ w hD hM₁ hM₂ hd hw₁ hw₂ hw)
  have hr:=(xdX (xck hm hBpos) _ hBr hwidth hM hmesh hheight hsupp).1
  have hh:=xiU hm hBpos
    (xaF m B t (Real.log a) (Real.log b) S
      (xaY m B t β d w₁ w₂ w)) (by positivity:0 ≤ 2*M*(Real.log b-Real.log a+2))
    (by intro i; convert! hr i using 1; ring) x y
  simpa only [M,sub_add_eq_add_sub,add_assoc] using hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xmb
    (hM:PublishedInputs.xaf)
    (hMP:PublishedInputs.xag)
    (P:MvPolynomial (Fin 4) ℝ) (d:Fin 4 →₀ ℕ)
    {m:ℕ} (hm:0 < m) (c:ℕ → ℝ) (hc:c 0 = xaj (1/2))
    (H:ℕ) {t:ℝ} (ht:0 < t) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ᶠ B:ℕ in atTop,∀ (j:ℕ) (T:ℝ) (S:Finset ℤ),
      (∀ k ∈ S,(9/10:ℝ)*B ≤ Real.log (Real.exp ((k:ℝ)*t)/T)) →
      ∀ s:ℤ → ℝ,(∀ k ∈ S,|s k| ≤ 3) →
      ∀ r:ℤ → ℝ,(∀ k ∈ S,|r k| ≤ 1) → ∀ x y,
        |xdC P d m B j c H T t S s r x y| ≤ C:=by
  obtain ⟨D,L,hD,_,hden⟩:=xcL hM hMP c hc
    (by norm_num:(0:ℝ) < 1/2) H
  obtain ⟨M₀,_,hM₀,_,hw₀,_,_⟩:=xby (xaB (d 0))
  obtain ⟨M₁,_,hM₁,_,hw₁,_,_⟩:=xby (xaB (d 1))
  obtain ⟨M₂,_,hM₂,_,hw₂,_,_⟩:=xby (xaB (d 2))
  let R:=|P.coeff d| *(3:ℝ)^(d 3)*D
  let C:=(m:ℝ)^2*(2*((((1+Real.log (17/4)-Real.log (1/4))/t+1)*(R*M₀*M₁*M₂)))*
    (Real.log (17/4)-Real.log (1/4)+2))/xac m
  have hR:0 ≤ R:=by positivity
  have hlogs:Real.log (1/4) ≤ Real.log (17/4):=Real.log_le_log (by norm_num) (by norm_num)
  have hw:0 ≤ 1+Real.log (17/4)-Real.log (1/4):=by linarith
  have hw' : 0 ≤ Real.log (17/4)-Real.log (1/4)+2:=by linarith
  have hmesh:=xaM hm
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [hden,eventually_ge_atTop 1] with B hd hB
  intro j T S hlog s hs r hr x y
  have hcoeff : ∀ k ∈ S,|(r k*(P.coeff d*(s k)^(d 3)))*
      xaP c H B (Real.log (Real.exp ((k:ℝ)*t)/T)/B)| ≤ R:=by
    intro k hk
    have hden' : |xaP c H B (Real.log (Real.exp ((k:ℝ)*t)/T)/B)| ≤ D:=by
      apply hd.1
      apply (le_div_iff₀ (show (0:ℝ) < B by exact_mod_cast (Nat.zero_lt_of_lt hB))).mpr
      nlinarith [hlog k hk]
    rw [abs_mul,abs_mul,abs_mul,abs_pow]
    apply mul_le_mul _ hden' (abs_nonneg _) (by positivity)
    have hp:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hs k hk) (d 3)) (abs_nonneg (P.coeff d))
    exact (mul_le_mul (hr k hk) hp (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)) zero_le_one).trans_eq (one_mul _)
  exact xhD hm hB ht (by norm_num) (by norm_num)
    hR hM₀ hM₁ hM₂ S _ _ _ _ hcoeff hw₀ hw₁ hw₂ x y
theorem xma
    (hM:PublishedInputs.xaf)
    (hMP:PublishedInputs.xag)
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d,0 < m d)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (hc : ∀ d,c d 0 = xaj (1/2))
    (H:(Fin 4 →₀ ℕ) → ℕ) {t:ℝ} (ht:0 < t) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ᶠ B:ℕ in atTop,∀ (j:ℕ) (T:ℝ) (S:Finset ℤ),
      (∀ k ∈ S,(9/10:ℝ)*B ≤ Real.log (Real.exp ((k:ℝ)*t)/T)) →
      ∀ s:ℤ → ℝ,(∀ k ∈ S,|s k| ≤ 3) →
      ∀ r:ℤ → ℝ,(∀ k ∈ S,|r k| ≤ 1) → ∀ x y,
        |xdB P m B j c H T t S s r x y| ≤ C:=by
  choose C hC hbound using fun d => xmb hM hMP P d (hm d) (c d) (hc d) (H d) ht
  refine ⟨∑ d ∈ P.support,C d,sum_nonneg (fun d _ => hC d),?_⟩
  filter_upwards [(eventually_all_finset P.support).mpr (fun d _ => hbound d)] with B hb
  intro j T S hlog s hs r hr x y
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun d hd => hb d hd j T S hlog s hs r hr x y))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xcy (L U:ℕ):Finset ℤ:=
  (Ico L U).image (fun k => ((k+1:ℕ):ℤ))
theorem xdU (k:ℕ):Real.exp ((k:ℝ)*Real.log 2) = (2:ℝ)^k:=by
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num:(0:ℝ) < 2)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbA (B:ℕ) (T:ℝ):ℕ:=
  ⌊((B:ℝ)+Real.log T)/Real.log 2⌋₊-1
noncomputable def xbn (B:ℕ) (T:ℝ):ℕ:=
  ⌈(2*(B:ℝ)+Real.log T)/Real.log 2⌉₊+1
theorem xdm {B:ℕ} (hB:30 ≤ B) {T:ℝ} (hT:1 ≤ T)
    (hlogT:Real.log T ≤ (B:ℝ)/10) :
    xbA B T ≤ xbn B T ∧
    (∀ k ∈ xcy (xbA B T) (xbn B T),
      (k:ℝ)*Real.log 2 ∈ Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B) ∧
      Real.log (Real.exp ((k:ℝ)*Real.log 2)/T) ∈
        Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B)) ∧
    (∀ c:ℝ,0 < c → (B:ℝ) ≤ Real.log c → Real.log c ≤ 2*B →
      2 ≤ (c*T)/(2:ℝ)^(xbA B T) ∧
      (c*T)/(2:ℝ)^(xbn B T) ≤ 1):=by
  have hBr:(30:ℝ) ≤ B:=by exact_mod_cast hB
  have hTpos:0 < T:=lt_of_lt_of_le zero_lt_one hT
  have hlT:0 ≤ Real.log T:=Real.log_nonneg hT
  have hl2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1:=by
    simpa only [show (2:ℝ)-1 = 1 by norm_num] using Real.log_lt_sub_one_of_pos (by norm_num:(0:ℝ) < 2) (by norm_num:(2:ℝ) ≠ 1)
  let v:=((B:ℝ)+Real.log T)/Real.log 2
  let w:=(2*(B:ℝ)+Real.log T)/Real.log 2
  have hv:(1:ℝ) ≤ v:=by
    apply (le_div_iff₀ hl2).mpr
    nlinarith
  have hw:0 ≤ w:=by dsimp [w]; positivity
  have hvw:v ≤ w:=by dsimp [v,w]; gcongr; linarith
  have hf1:1 ≤ ⌊v⌋₊:=(Nat.le_floor_iff (by linarith:0 ≤ v)).mpr (by simpa only [Nat.cast_one] using hv)
  have hL:xbA B T+1 = ⌊v⌋₊:=Nat.sub_add_cancel hf1
  have hU:xbn B T = ⌈w⌉₊+1:=rfl
  have hfloor:=Nat.floor_le (show 0 ≤ v by linarith)
  have hfloor':=Nat.lt_floor_add_one v
  have hceil:=Nat.le_ceil w
  have hceil':=Nat.ceil_lt_add_one hw
  have hfv:(⌊v⌋₊ : ℝ)*Real.log 2 ≤ (B:ℝ)+Real.log T:=by
    have hm:=mul_le_mul_of_nonneg_right hfloor hl2.le
    simpa only [v,div_mul_cancel₀ _ hl2.ne'] using hm
  have hfv' : (B:ℝ)+Real.log T-Real.log 2 < (⌊v⌋₊ : ℝ)*Real.log 2:=by
    have hm:=mul_lt_mul_of_pos_right hfloor' hl2
    dsimp only [v] at hm
    rw [div_mul_cancel₀ _ hl2.ne'] at hm
    nlinarith
  have hcw:2*(B:ℝ)+Real.log T ≤ (xbn B T:ℝ)*Real.log 2:=by
    have hm:=mul_le_mul_of_nonneg_right hceil hl2.le
    dsimp only [w] at hm
    rw [div_mul_cancel₀ _ hl2.ne'] at hm
    rw [hU,Nat.cast_add,Nat.cast_one]
    nlinarith
  have hcw' : (xbn B T:ℝ)*Real.log 2 < 2*(B:ℝ)+Real.log T+2*Real.log 2:=by
    have hm:=mul_lt_mul_of_pos_right hceil' hl2
    dsimp only [w] at hm
    rw [add_mul,div_mul_cancel₀ _ hl2.ne',one_mul] at hm
    rw [hU,Nat.cast_add,Nat.cast_one]
    nlinarith
  have hLU:xbA B T ≤ xbn B T:=by
    have hh:=(Nat.floor_mono hvw).trans (Nat.floor_le_ceil w)
    dsimp only [xbA,xbn]
    exact (Nat.sub_le _ _).trans (hh.trans (Nat.le_succ _))
  refine ⟨hLU,?_,?_⟩
  · intro k hk
    obtain ⟨n,hn,rfl⟩:=mem_image.mp hk
    obtain ⟨hnL,hnU⟩:=mem_Ico.mp hn
    have hlo : ⌊v⌋₊ ≤ n+1:=by rw [← hL]; omega
    have hhi:n+1 ≤ xbn B T:=by omega
    have hlo' : (⌊v⌋₊ : ℝ) ≤ (n+1:ℕ):=by exact_mod_cast hlo
    have hhi' : ((n+1:ℕ):ℝ) ≤ xbn B T:=by exact_mod_cast hhi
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
    have hlogct:Real.log (c*T) = Real.log c+Real.log T:=Real.log_mul hc.ne' hTpos.ne'
    constructor
    · apply (le_div_iff₀ (pow_pos (by norm_num:(0:ℝ) < 2) _)).mpr
      have hh:(2:ℝ)^(xbA B T+1) ≤ c*T:=by
        rw [← xdU,← Real.exp_log hct]
        apply Real.exp_le_exp.mpr
        rw [hlogct,hL]
        exact hfv.trans (by linarith)
      simpa only [pow_succ,mul_comm] using hh
    · apply (div_le_one (pow_pos (by norm_num:(0:ℝ) < 2) _)).mpr
      rw [← xdU,← Real.exp_log hct]
      apply Real.exp_le_exp.mpr
      rw [hlogct]
      exact (show Real.log c+Real.log T ≤ 2*(B:ℝ)+Real.log T by linarith).trans hcw
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def xbm (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B j:ℕ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (H:(Fin 4 →₀ ℕ) → ℕ) (T σ:ℝ) :
    (xaa B → Bool) → (xaa B → Bool) → ℝ:=
  xdB P m B j c H T (Real.log 2)
    (xcy (xbA B T) (xbn B T))
    (fun _ => σ)
    (fun k => xbS (Real.log (Real.exp ((k:ℝ)*Real.log 2)/T)/B))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xcG (B:ℕ)
    (K:(xaa B → Bool) → (xaa B → Bool) → ℝ)
    (S R:Finset ℕ):ℝ:=
  K (fun p => decide (p.val ∈ S)) (fun p => decide (p.val ∈ R))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xcw (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B L j:ℕ) (τ C:ℝ)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (H:(Fin 4 →₀ ℕ) → ℕ) (T σ:ℝ)
    (S R:Finset ℕ):ℝ:=
  (xar B L τ C*(Zaa j/(j:ℝ)))*
    xcG B (fun x y => xbm P m B j c H T σ y x) S R
theorem xgn (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B L j:ℕ) (τ C:ℝ)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (H:(Fin 4 →₀ ℕ) → ℕ) (T σ K:ℝ)
    (hseries:0 ≤ Zaa j)
    (hK : ∀ x y,|xbm P m B j c H T σ x y| ≤ K)
    (S R:Finset ℕ) :
    |xcw P m B L j τ C c H T σ S R| ≤
      (xar B L τ C*(Zaa j/(j:ℝ)))*K:=by
  unfold xcw xcG
  rw [abs_mul,abs_of_nonneg (mul_nonneg (xbX ..)
    (div_nonneg hseries (Nat.cast_nonneg _)))]
  exact mul_le_mul_of_nonneg_left (hK _ _) (mul_nonneg (xbX ..)
    (div_nonneg hseries (Nat.cast_nonneg _)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xfs {M:ℕ} (i:Fin M) (T:ℕ) :
    (∑ k:Fin M,if k < i ∧ i.val-k.val < T then xau 24 (i.val-k.val) else 0) ≤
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
    _ = ∑ k ∈ I,xau 24 (i.val-k.val):=(sum_filter _ _).symm
    _ = ∑ j ∈ I.image (fun k => i.val-k.val),xau 24 j:=(sum_image hinj).symm
    _ ≤ ∑ j ∈ Ioc 0 T,xau 24 j:=sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => zero_le_one.trans (xcF (by norm_num) j))
    _ ≤ _:=by
      simpa only [pow_one,Nat.cast_one,Nat.sub_self,pow_zero,one_mul,mul_one] using
        xdv (by norm_num:(0:ℝ) ≤ 24) 1 T
theorem xgO {M:ℕ} (i:Fin M) (T:ℕ) :
    (∑ k:Fin M,if i ≠ k ∧ Nat.dist i.val k.val < T then
      xau 24 (Nat.dist i.val k.val) else 0) ≤ 2*Real.exp 24*(T:ℝ):=by
  have he (k:Fin M) :
      (if i ≠ k ∧ Nat.dist i.val k.val < T then xau 24 (Nat.dist i.val k.val) else 0) =
      (if i < k ∧ k.val-i.val < T then xau 24 (k.val-i.val) else 0) +
      (if k < i ∧ i.val-k.val < T then xau 24 (i.val-k.val) else 0):=by
    rcases lt_trichotomy i k with h | rfl | h
    · simp [h,ne_of_lt h,not_lt_of_ge h.le,Nat.dist_eq_sub_of_le h.le]
    · simp
    · simp [h,Ne.symm (ne_of_lt h),not_lt_of_ge h.le,Nat.dist_eq_sub_of_le_right h.le]
  simp_rw [he]
  rw [sum_add_distrib]
  have hf:=xhx i T
  have hb:=xfs i T
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xfc {j:ℕ} (hj:0 < j) :
    (j:ℝ)/j.totient ≤ xau 24 j:=by
  have hjr:(0:ℝ) < j:=by exact_mod_cast hj
  have hp (p:ℕ) (h:p ∈ j.primeFactors):(2:ℝ) ≤ p:=by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
  have hfactor (p:ℕ) (h:p ∈ j.primeFactors):0 < 1-1/(p:ℝ):=by
    have hpp:=hp p h
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hprod:(0:ℝ) < ∏ p ∈ j.primeFactors,(1-1/(p:ℝ)):=prod_pos hfactor
  have he:(j:ℝ)/j.totient = ∏ p ∈ j.primeFactors,(1-1/(p:ℝ))⁻¹:=by
    rw [xdA,prod_inv_distrib]
    field_simp
  rw [he]
  apply Finset.prod_le_prod
  · intro p h
    exact inv_nonneg.mpr (hfactor p h).le
  · intro p h
    have hpp:=hp p h
    have hp0:(p:ℝ) ≠ 0:=by linarith
    have hp1:(0:ℝ) < p-1:=by linarith
    have heq:(1-1/(p:ℝ))⁻¹ = p/(p-1):=by field_simp
    rw [heq]
    apply (div_le_iff₀ hp1).mpr
    have hh:(1+24/(p:ℝ))*(p-1)-(p:ℝ) = (23*p-24)/p:=by field_simp; ring
    have hnonneg:0 ≤ (23*(p:ℝ)-24)/p:=div_nonneg (by linarith) (by linarith)
    linarith
theorem xkO
    (hMP:PublishedInputs.xag) {j:ℕ} (hj:0 < j) :
    Zaa j ≤ xau 24 j:=
  (xeO hMP j).2.trans (xfc hj)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xbu (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B L T H M:ℕ) (τ C:ℝ)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (D:(Fin 4 →₀ ℕ) → ℕ) (σ:ℝ)
    (i k:Fin M) (a b:(xaa B).powerset):ℝ:=
  if i < k then
    if H < k.val-i.val ∧ k.val-i.val < T then
      xcw P m B L (k.val-i.val) τ C c D T σ a.val b.val else 0
  else if k < i then
    if H < i.val-k.val ∧ i.val-k.val < T then
      xcw P m B L (i.val-k.val) τ C c D T σ b.val a.val else 0
  else 0
theorem xdk (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B L T H M:ℕ) (τ C:ℝ)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (D:(Fin 4 →₀ ℕ) → ℕ) (σ:ℝ)
    (i:Fin M) (a b:(xaa B).powerset) :
    xbu P m B L T H M τ C c D σ i i a b = 0:=by
  simp only [xbu,lt_self_iff_false,ite_false]
theorem xgx (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B L T H M:ℕ) (τ C:ℝ)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (D:(Fin 4 →₀ ℕ) → ℕ) (σ:ℝ)
    (i k:Fin M) (a b:(xaa B).powerset) :
    xbu P m B L T H M τ C c D σ i k a b =
      xbu P m B L T H M τ C c D σ k i b a:=by
  rcases lt_trichotomy i k with h | rfl | h
  · simp only [xbu,h,not_lt_of_ge h.le,ite_true,ite_false]
  · rw [xdk,xdk]
  · simp only [xbu,h,not_lt_of_ge h.le,ite_true,ite_false]
theorem xgo
    (hMP:PublishedInputs.xag)
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ)
    (B L j:ℕ) (τ C:ℝ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D:(Fin 4 →₀ ℕ) → ℕ) {T η C₀ σ:ℝ}
    (hT:0 < T) (hη:0 < η) (hC₀:0 ≤ C₀) (hlag:η*T ≤ j)
    (hbound : ∀ x y,|xbm P m B j c D T σ x y| ≤ C₀)
    (a b:Finset ℕ) :
    |xcw P m B L j τ C c D T σ a b| ≤
      (xar B L τ C*C₀/(η*T))*xau 24 j:=by
  have hjr:(0:ℝ) < j:=(mul_pos hη hT).trans_le hlag
  have hj:0 < j:=by exact_mod_cast hjr
  have hsf:0 ≤ xau 24 j:=zero_le_one.trans (xcF (by norm_num) j)
  have he:Zaa j/(j:ℝ) ≤ xau 24 j/(η*T):=
    (div_le_div_of_nonneg_right (xkO hMP hj) hjr.le).trans
      (div_le_div_of_nonneg_left hsf (mul_pos hη hT) hlag)
  calc
    _ ≤ (xar B L τ C*(Zaa j/(j:ℝ)))*C₀:=
      xgn P m B L j τ C c D T σ C₀ (xeO hMP j).1 hbound a b
    _ ≤ (xar B L τ C*(xau 24 j/(η*T)))*C₀:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (xbX ..)) hC₀
    _ = _:=by ring
theorem xgv
    (hMP:PublishedInputs.xag)
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ)
    (B L T H M:ℕ) (τ C:ℝ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D:(Fin 4 →₀ ℕ) → ℕ) {η C₀ σ:ℝ}
    (hT:0 < T) (hη:0 < η) (hC₀:0 ≤ C₀) (hH:η*T ≤ H)
    (hbound : ∀ j:ℕ,H < j → j < T →
      ∀ x y,|xbm P m B j c D T σ x y| ≤ C₀)
    (i k:Fin M) (a b:(xaa B).powerset) :
    |xbu P m B L T H M τ C c D σ i k a b| ≤
      if i ≠ k ∧ Nat.dist i.val k.val < T then
        (xar B L τ C*C₀/(η*T))*xau 24 (Nat.dist i.val k.val) else 0:=by
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hf (i k:Fin M) (hik:i < k) (a b:(xaa B).powerset) :
      |xbu P m B L T H M τ C c D σ i k a b| ≤
      if i ≠ k ∧ Nat.dist i.val k.val < T then
        (xar B L τ C*C₀/(η*T))*xau 24 (Nat.dist i.val k.val) else 0:=by
    rw [xbu,if_pos hik,Nat.dist_eq_sub_of_le hik.le]
    by_cases ha:H < k.val-i.val ∧ k.val-i.val < T
    · rw [if_pos ha,if_pos ⟨ne_of_lt hik,ha.2⟩]
      apply xgo hMP P m B L _ τ C c D hTr hη hC₀ _ (hbound _ ha.1 ha.2)
      exact hH.trans (by exact_mod_cast ha.1.le)
    · rw [if_neg ha,abs_zero]
      split_ifs
      · exact mul_nonneg (div_nonneg (mul_nonneg (xbX ..) hC₀)
          (mul_pos hη hTr).le) (zero_le_one.trans (xcF (by norm_num) _))
      · exact le_rfl
  rcases lt_trichotomy i k with h | rfl | h
  · exact hf i k h a b
  · simp only [xdk,ne_eq,not_true_eq_false,false_and,ite_false,abs_zero,le_refl]
  · rw [xgx,Nat.dist_comm i.val k.val]
    have hh:=hf k i h b a
    simpa only [ne_comm] using hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical PublishedInputs
noncomputable def xce {M:ℕ} (T:ℕ) (D:ℝ) (i k:Fin M):ℝ:=
  if i ≠ k ∧ Nat.dist i.val k.val < T then D/(T:ℝ)*xau 24 (Nat.dist i.val k.val) else 0
theorem xhW {M T:ℕ} (hT:0 < T) {D:ℝ} (hD:0 ≤ D) (i:Fin M) :
    (∑ k,xce T D i k) ≤ 2*D*Real.exp 24:=by
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have he (k:Fin M):xce T D i k = D/(T:ℝ)*
      (if i ≠ k ∧ Nat.dist i.val k.val < T then xau 24 (Nat.dist i.val k.val) else 0):=by
    unfold xce
    split_ifs <;> simp only [mul_zero]
  simp_rw [he]
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (xgO i T) (div_nonneg hD hTr.le)).trans_eq
    (by field_simp)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xgy
    (hMP:PublishedInputs.xag)
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ)
    (B L T H M:ℕ) (τ C:ℝ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D:(Fin 4 →₀ ℕ) → ℕ) {η C₀ R σ:ℝ}
    (hT:0 < T) (hη:0 < η) (hC₀:0 ≤ C₀)
    (hroot:xar B L τ C ≤ R) (hH:η*T ≤ H)
    (hbound : ∀ j:ℕ,H < j → j < T →
      ∀ x y,|xbm P m B j c D T σ x y| ≤ C₀)
    (i k:Fin M) (a b:(xaa B).powerset) :
    |xbu P m B L T H M τ C c D σ i k a b| ≤
      xce T (R*C₀/η) i k:=by
  apply (xgv hMP P m B L T H M τ C c D
    hT hη hC₀ hH hbound i k a b).trans
  unfold xce
  split_ifs
  · have hden:0 ≤ η*(T:ℝ):=mul_nonneg hη.le (Nat.cast_nonneg _)
    have hs:0 ≤ xau 24 (Nat.dist i.val k.val):=
      zero_le_one.trans (xcF (by norm_num) _)
    calc
      _ ≤ (R*C₀/(η*T))*xau 24 (Nat.dist i.val k.val):=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hroot hC₀) hden) hs
      _ = _:=by ring
  · exact le_rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xiQ (m B:ℕ)
    (K L:Fin (xae m B) → Fin (xae m B) → ℝ)
    (a b:Fin m) :
    xbb m B K a b-xbb m B L a b =
      xbb m B (fun i j => K i j-L i j) a b:=by
  simp only [xbb,xcN,sum_sub_distrib,mul_sub]
theorem xhz (m B:ℕ) (t L U:ℝ) (S:Finset ℤ)
    (V W:ℤ → Fin (xae m B) → Fin (xae m B) → ℝ)
    (i j:Fin (xae m B)) :
    xaF m B t L U S V i j-xaF m B t L U S W i j =
      xaF m B t L U S (fun k i j => V k i j-W k i j) i j:=by
  unfold xaF
  rw [← mul_sub,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  split_ifs <;> ring
theorem xed {m B:ℕ} (hm:0 < m) (hB:1 ≤ B)
    {t L U D:ℝ} (ht:0 < t) (hLU:L ≤ U) (hD:0 ≤ D)
    (S:Finset ℤ)
    (V:ℤ → Fin (xae m B) → Fin (xae m B) → ℝ)
    (hV : ∀ k ∈ S,∀ i j,|V k i j| ≤ D) (a b:Fin m) :
    |xbb m B (xaF m B t L U S V) a b| ≤
      xac m*(2*(((1+U-L)/t+1)*D)*(U-L+2)):=by
  have hBpos:0 < B:=by omega
  have hBr:(0:ℝ) < B:=by exact_mod_cast hBpos
  have hB1:(1:ℝ) ≤ B:=by exact_mod_cast hB
  have hwidth:0 ≤ U-L+1:=by linarith
  have hoverlap:0 ≤ (1+U-L)/t+1:=by
    apply add_nonneg _ zero_le_one
    exact div_nonneg (by linarith) ht.le
  have hM:0 ≤ ((1+U-L)/t+1)*D:=mul_nonneg hoverlap hD
  have hmesh:(B:ℝ)*xac (xae m B) ≤ 1:=
    (xcJ hm hBpos).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num : -(1/10:ℝ) ≤ 0))
  obtain ⟨hheight,hsupp⟩:=xec hm hB ht hLU hD S V hV
  have hr:=(xdX (xck hm hBpos) _ hBr hwidth hM hmesh hheight hsupp).1
  apply xeu hm hBpos _ _ a b
  intro i
  convert! hr i using 1
  ring
theorem xee {m B:ℕ} (hm:0 < m) (hB:1 ≤ B)
    {t L U D:ℝ} (ht:0 < t) (hLU:L ≤ U) (hD:0 ≤ D)
    (S:Finset ℤ)
    (V W:ℤ → Fin (xae m B) → Fin (xae m B) → ℝ)
    (hV : ∀ k ∈ S,∀ i j,i ∈ xay m B t L U k →
      j ∈ xay m B t L U k → |V k i j-W k i j| ≤ D)
    (a b:Fin m) :
    |xbb m B (xaF m B t L U S V) a b-
      xbb m B (xaF m B t L U S W) a b| ≤
      xac m*(2*(((1+U-L)/t+1)*D)*(U-L+2)):=by
  let Z:=fun k i j => if i ∈ xay m B t L U k ∧
    j ∈ xay m B t L U k then V k i j-W k i j else 0
  have hZ : ∀ k ∈ S,∀ i j,|Z k i j| ≤ D:=by
    intro k hk i j
    by_cases hh:i ∈ xay m B t L U k ∧ j ∈ xay m B t L U k
    · simpa [Z,hh] using hV k hk i j hh.1 hh.2
    · simpa [Z,hh] using hD
  rw [xiQ]
  have he:(fun i j => xaF m B t L U S V i j-
      xaF m B t L U S W i j) = xaF m B t L U S Z:=by
    funext i j
    rw [xhz]
    unfold xaF
    congr 1
    apply sum_congr rfl
    intro k _
    simp only [Z]
    split_ifs <;> rfl
  rw [he]
  exact xed hm hB ht hLU hD S Z hZ a b
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xei {m B:ℕ} (hB:0 < B)
    {t L U:ℝ} {k:ℤ} {i:Fin (xae m B)}
    (hi:i ∈ xay m B t L U k) :
    Real.exp ((B:ℝ)*xah (xae m B) i)/Real.exp ((k:ℝ)*t) ≤ Real.exp U:=by
  have hBr:(0:ℝ) < B:=by exact_mod_cast hB
  have hh:=(le_div_iff₀ hBr).mp (mem_filter.mp hi).2.1
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  nlinarith
theorem xgT {m B:ℕ} (hB:0 < B)
    {t L U D M₁ M₂ β γ:ℝ} (hD:0 ≤ D) (hM₁:0 ≤ M₁) (hM₂:0 ≤ M₂)
    (d:ℤ → ℝ) (w₁ w₂ w:ℝ → ℝ) {K:NNReal} (hw:LipschitzWith K w)
    (k:ℤ) (hd : |d k| ≤ D) (hw₁ : ∀ z,|w₁ z| ≤ M₁) (hw₂ : ∀ z,|w₂ z| ≤ M₂)
    (i j:Fin (xae m B))
    (hi:i ∈ xay m B t L U k)
    (hj:j ∈ xay m B t L U k) :
    |xaY m B t β d w₁ w₂ w k i j-
      xaY m B t γ d w₁ w₂ w k i j| ≤
      D*M₁*M₂*(K:ℝ)*Real.exp U*|β-γ|:=by
  let x:=Real.exp ((B:ℝ)*xah (xae m B) i)/Real.exp ((k:ℝ)*t)
  let y:=Real.exp ((B:ℝ)*xah (xae m B) j)/Real.exp ((k:ℝ)*t)
  have hx0:0 < x:=div_pos (Real.exp_pos _) (Real.exp_pos _)
  have hy0:0 < y:=div_pos (Real.exp_pos _) (Real.exp_pos _)
  have hx:x ≤ Real.exp U:=xei hB hi
  have hy:y ≤ Real.exp U:=xei hB hj
  have hxy : |x-y| ≤ Real.exp U:=abs_le.mpr ⟨by linarith,by linarith⟩
  have hl:=hw.dist_le_mul (β*x-β*y) (γ*x-γ*y)
  rw [Real.dist_eq,Real.dist_eq,show β*x-β*y-(γ*x-γ*y) = (β-γ)*(x-y) by ring,abs_mul] at hl
  have hl' : |w (β*x-β*y)-w (γ*x-γ*y)| ≤ (K:ℝ)*|β-γ| *Real.exp U:=
    by
      have hh:=hl.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy (abs_nonneg _)) K.coe_nonneg)
      simpa only [mul_assoc] using hh
  have hc : |d k*w₁ x*w₂ y| ≤ D*M₁*M₂:=by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hd (hw₁ x) (abs_nonneg _) hD) (hw₂ y) (abs_nonneg _) (mul_nonneg hD hM₁)
  change |d k*w₁ x*w₂ y*w (β*x-β*y)-d k*w₁ x*w₂ y*w (γ*x-γ*y)| ≤ _
  rw [← mul_sub,abs_mul]
  have hh:=mul_le_mul hc hl' (abs_nonneg _) (by positivity:0 ≤ D*M₁*M₂)
  convert! hh using 1
  ring
theorem xhC {m B:ℕ}
    (hm:0 < m) (hB:1 ≤ B)
    {t L U D M₁ M₂ β γ:ℝ} (ht:0 < t) (hLU:L ≤ U)
    (hD:0 ≤ D) (hM₁:0 ≤ M₁) (hM₂:0 ≤ M₂)
    (S:Finset ℤ) (d:ℤ → ℝ) (w₁ w₂ w:ℝ → ℝ)
    {K:NNReal} (hw:LipschitzWith K w)
    (hd : ∀ k ∈ S,|d k| ≤ D) (hw₁ : ∀ z,|w₁ z| ≤ M₁) (hw₂ : ∀ z,|w₂ z| ≤ M₂)
    (a b:Fin m) :
    |xbb m B
        (xaF m B t L U S (xaY m B t β d w₁ w₂ w)) a b-
      xbb m B
        (xaF m B t L U S (xaY m B t γ d w₁ w₂ w)) a b| ≤
      (xac m*(2*(((1+U-L)/t+1)*(D*M₁*M₂*(K:ℝ)*Real.exp U))*(U-L+2)))*|β-γ|:=by
  have hh:=xee hm hB ht hLU
    (show 0 ≤ D*M₁*M₂*(K:ℝ)*Real.exp U*|β-γ| by positivity) S
    (xaY m B t β d w₁ w₂ w)
    (xaY m B t γ d w₁ w₂ w)
    (fun k hk i j hi hj => xgT (by omega)
      hD hM₁ hM₂ d w₁ w₂ w hw k (hd k hk) hw₁ hw₂ i j hi hj) a b
  convert! hh using 1
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
theorem xeB {T η x y:ℝ} (hT:0 < T) (hη:0 < η)
    (hx:η*T ≤ x) (hy:η*T ≤ y) :
    |T/x-T/y| ≤ |x-y|/(η^2*T):=by
  have hx0:0 < x:=(mul_pos hη hT).trans_le hx
  have hy0:0 < y:=(mul_pos hη hT).trans_le hy
  have hxy:η^2*T^2 ≤ x*y:=by
    have hh:=mul_le_mul hx hy (mul_pos hη hT).le hx0.le
    nlinarith
  have he:T/x-T/y = T*(y-x)/(x*y):=by field_simp
  rw [he,abs_div,abs_mul,abs_of_pos hT,abs_of_pos (mul_pos hx0 hy0),abs_sub_comm y x]
  have hb:=div_le_div_of_nonneg_left (mul_nonneg hT.le (abs_nonneg (x-y)))
    (by positivity:0 < η^2*T^2) hxy
  refine hb.trans_eq ?_
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def xbG (P:MvPolynomial (Fin 4) ℝ)
    (d:Fin 4 →₀ ℕ) (m B j:ℕ) (c:ℕ → ℝ) (H:ℕ)
    (T t:ℝ) (S:Finset ℤ) (s r:ℤ → ℝ) (a b:Fin m):ℝ:=
  xbb m B
    (xaF m B t (Real.log (1/4)) (Real.log (17/4)) S
      (xaY m B t (T/j)
        (fun k => (r k*(P.coeff d*(s k)^(d 3)))*
          xaP c H B (Real.log (Real.exp ((k:ℝ)*t)/T)/B))
        (xaB (d 0)) (xaB (d 1)) (xaB (d 2)))) a b
theorem xmc (P:MvPolynomial (Fin 4) ℝ)
    (d:Fin 4 →₀ ℕ) (m B j:ℕ) (c:ℕ → ℝ) (H:ℕ)
    (T t:ℝ) (S:Finset ℤ) (s r:ℤ → ℝ) (x y:xaa B → Bool) :
    xdC P d m B j c H T t S s r x y =
      ∑ a,∑ b,xbG P d m B j c H T t S s r a b*
        xai m B a x*xai m B b y:=rfl
theorem xme
    (hM:PublishedInputs.xaf)
    (hMP:PublishedInputs.xag)
    (P:MvPolynomial (Fin 4) ℝ) (d:Fin 4 →₀ ℕ)
    {m:ℕ} (hm:0 < m) (c:ℕ → ℝ) (hc:c 0 = xaj (1/2))
    (H:ℕ) {t η:ℝ} (ht:0 < t) (hη:0 < η) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ᶠ B:ℕ in atTop,∀ (j k:ℕ) (T:ℝ),
      0 < T → η*T ≤ j → η*T ≤ k → ∀ S:Finset ℤ,
      (∀ u ∈ S,(9/10:ℝ)*B ≤ Real.log (Real.exp ((u:ℝ)*t)/T)) →
      ∀ s:ℤ → ℝ,(∀ u ∈ S,|s u| ≤ 3) →
      ∀ r:ℤ → ℝ,(∀ u ∈ S,|r u| ≤ 1) → ∀ a b:Fin m,
      |xbG P d m B j c H T t S s r a b-
        xbG P d m B k c H T t S s r a b| ≤
        C*|(j:ℝ)-k|/T:=by
  obtain ⟨D,L,hD,_,hden⟩:=xcL hM hMP c hc
    (by norm_num:(0:ℝ) < 1/2) H
  obtain ⟨M₀,D₀,hM₀,_,hw₀,_,_⟩:=xby (xaB (d 0))
  obtain ⟨M₁,D₁,hM₁,_,hw₁,_,_⟩:=xby (xaB (d 1))
  obtain ⟨M₂,D₂,_,hD₂,_,hd₂,_⟩:=xby (xaB (d 2))
  let K:NNReal:=⟨D₂,hD₂⟩
  have hLip:LipschitzWith K (xaB (d 2)):=by
    apply lipschitzWith_of_nnnorm_deriv_le (xaB (d 2)).differentiable
    intro x
    change ‖deriv (xaB (d 2)) x‖₊ ≤ K
    exact_mod_cast hd₂ x
  let R:=|P.coeff d| *(3:ℝ)^(d 3)*D
  let C₀:=xac m*(2*(((1+Real.log (17/4)-Real.log (1/4))/t+1)*
    (R*M₀*M₁*(K:ℝ)*Real.exp (Real.log (17/4))))*(Real.log (17/4)-Real.log (1/4)+2))
  have hlogs:Real.log (1/4) ≤ Real.log (17/4):=Real.log_le_log (by norm_num) (by norm_num)
  have hR:0 ≤ R:=by positivity
  have hC₀:0 ≤ C₀:=by
    have hh:0 ≤ (1+Real.log (17/4)-Real.log (1/4))/t+1:=by
      apply add_nonneg _ zero_le_one
      exact div_nonneg (by linarith) ht.le
    have hw:0 ≤ Real.log (17/4)-Real.log (1/4)+2:=by linarith
    dsimp only [C₀]
    exact mul_nonneg (xaM hm).le
      (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hh (by positivity))) hw)
  refine ⟨C₀/η^2,by positivity,?_⟩
  filter_upwards [hden,eventually_ge_atTop 1] with B hd hB
  intro j k T hT hj hk S hlog s hs r hr a b
  have hcoeff : ∀ u ∈ S,|(r u*(P.coeff d*(s u)^(d 3)))*
      xaP c H B (Real.log (Real.exp ((u:ℝ)*t)/T)/B)| ≤ R:=by
    intro u hu
    have hden' : |xaP c H B (Real.log (Real.exp ((u:ℝ)*t)/T)/B)| ≤ D:=by
      apply hd.1
      apply (le_div_iff₀ (show (0:ℝ) < B by exact_mod_cast (Nat.zero_lt_of_lt hB))).mpr
      nlinarith [hlog u hu]
    rw [abs_mul,abs_mul,abs_mul,abs_pow]
    apply mul_le_mul _ hden' (abs_nonneg _) (by positivity)
    have hp:=mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (hs u hu) (d 3)) (abs_nonneg (P.coeff d))
    exact (mul_le_mul (hr u hu) hp (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))
      zero_le_one).trans_eq (one_mul _)
  have he:=xhC hm hB ht hlogs hR hM₀ hM₁
    S (fun u => (r u*(P.coeff d*(s u)^(d 3)))*
      xaP c H B (Real.log (Real.exp ((u:ℝ)*t)/T)/B))
    (xaB (d 0)) (xaB (d 1)) (xaB (d 2))
    (β:=T/j) (γ:=T/k) hLip hcoeff hw₀ hw₁ a b
  change |xbG P d m B j c H T t S s r a b-
    xbG P d m B k c H T t S s r a b| ≤ C₀*|T/j-T/k| at he
  have hb:=he.trans (mul_le_mul_of_nonneg_left (xeB hT hη hj hk) hC₀)
  convert! hb using 1
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xgS (m B:ℕ) (t β:ℝ)
    (d e:ℤ → ℝ) (w₁ w₂ w:ℝ → ℝ) {D M₁ M₂ M₀:ℝ}
    (hD:0 ≤ D) (hM₁:0 ≤ M₁) (hM₂:0 ≤ M₂)
    (k:ℤ) (hd : |d k-e k| ≤ D) (hw₁ : ∀ z,|w₁ z| ≤ M₁)
    (hw₂ : ∀ z,|w₂ z| ≤ M₂) (hw : ∀ z,|w z| ≤ M₀)
    (i j:Fin (xae m B)) :
    |xaY m B t β d w₁ w₂ w k i j-
      xaY m B t β e w₁ w₂ w k i j| ≤ D*M₁*M₂*M₀:=by
  let x:=Real.exp ((B:ℝ)*xah (xae m B) i)/Real.exp ((k:ℝ)*t)
  let y:=Real.exp ((B:ℝ)*xah (xae m B) j)/Real.exp ((k:ℝ)*t)
  change |d k*w₁ x*w₂ y*w (β*x-β*y)-e k*w₁ x*w₂ y*w (β*x-β*y)| ≤ _
  rw [show d k*w₁ x*w₂ y*w (β*x-β*y)-e k*w₁ x*w₂ y*w (β*x-β*y) =
    (d k-e k)*w₁ x*w₂ y*w (β*x-β*y) by ring]
  simp only [abs_mul]
  exact mul_le_mul (mul_le_mul (mul_le_mul hd (hw₁ x) (abs_nonneg _) hD)
    (hw₂ y) (abs_nonneg _) (mul_nonneg hD hM₁)) (hw _) (abs_nonneg _)
    (mul_nonneg (mul_nonneg hD hM₁) hM₂)
theorem xhB {m B:ℕ}
    (hm:0 < m) (hB:1 ≤ B) {t L U β D M₁ M₂ M₀:ℝ}
    (ht:0 < t) (hLU:L ≤ U) (hD:0 ≤ D) (hM₁:0 ≤ M₁)
    (hM₂:0 ≤ M₂) (hM₀:0 ≤ M₀)
    (S:Finset ℤ) (d e:ℤ → ℝ) (w₁ w₂ w:ℝ → ℝ)
    (hd : ∀ k ∈ S,|d k-e k| ≤ D) (hw₁ : ∀ z,|w₁ z| ≤ M₁)
    (hw₂ : ∀ z,|w₂ z| ≤ M₂) (hw : ∀ z,|w z| ≤ M₀) (a b:Fin m) :
    |xbb m B
        (xaF m B t L U S (xaY m B t β d w₁ w₂ w)) a b-
      xbb m B
        (xaF m B t L U S (xaY m B t β e w₁ w₂ w)) a b| ≤
      xac m*(2*(((1+U-L)/t+1)*(D*M₁*M₂*M₀))*(U-L+2)):=by
  exact xee hm hB ht hLU (by positivity) S _ _
    (fun k hk i j _ _ => xgS m B t β d e w₁ w₂ w
      hD hM₁ hM₂ k (hd k hk) hw₁ hw₂ hw i j) a b
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xmf
    (hM:PublishedInputs.xaf)
    (hMP:PublishedInputs.xag)
    (P:MvPolynomial (Fin 4) ℝ) (d:Fin 4 →₀ ℕ)
    {m:ℕ} (hm:0 < m) (c:ℕ → ℝ) (hc:c 0 = xaj (1/2))
    (H:ℕ) {t:ℝ} (ht:0 < t) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ᶠ B:ℕ in atTop,∀ (j:ℕ) (T:ℝ) (S:Finset ℤ),
      (∀ u ∈ S,(9/10:ℝ)*B ≤ Real.log (Real.exp ((u:ℝ)*t)/T)) →
      ∀ s₁ s₂:ℤ → ℝ,(∀ u ∈ S,|s₁ u| ≤ 3) → (∀ u ∈ S,|s₂ u| ≤ 3) →
      ∀ r:ℤ → ℝ,(∀ u ∈ S,|r u| ≤ 1) → ∀ δ:ℝ,0 ≤ δ →
      (∀ u ∈ S,|s₁ u-s₂ u| ≤ δ) → ∀ a b:Fin m,
      |xbG P d m B j c H T t S s₁ r a b-
        xbG P d m B j c H T t S s₂ r a b| ≤ C*δ:=by
  obtain ⟨D,L,hD,_,hden⟩:=xcL hM hMP c hc
    (by norm_num:(0:ℝ) < 1/2) H
  obtain ⟨M₀,D₀,hM₀,_,hw₀,_,_⟩:=xby (xaB (d 0))
  obtain ⟨M₁,D₁,hM₁,_,hw₁,_,_⟩:=xby (xaB (d 1))
  obtain ⟨M₂,D₂,hM₂,_,hw₂,_,_⟩:=xby (xaB (d 2))
  let R:=|P.coeff d| *(d 3:ℝ)*(3:ℝ)^(d 3-1)*D
  let C:=xac m*(2*(((1+Real.log (17/4)-Real.log (1/4))/t+1)*
    (R*M₀*M₁*M₂))*(Real.log (17/4)-Real.log (1/4)+2))
  have hR:0 ≤ R:=by positivity
  have hlogs:Real.log (1/4) ≤ Real.log (17/4):=Real.log_le_log (by norm_num) (by norm_num)
  have hC:0 ≤ C:=by
    have hh:0 ≤ (1+Real.log (17/4)-Real.log (1/4))/t+1:=by
      apply add_nonneg _ zero_le_one
      exact div_nonneg (by linarith) ht.le
    have hw:0 ≤ Real.log (17/4)-Real.log (1/4)+2:=by linarith
    dsimp only [C]
    exact mul_nonneg (xaM hm).le
      (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hh (by positivity))) hw)
  refine ⟨C,hC,?_⟩
  filter_upwards [hden,eventually_ge_atTop 1] with B hd hB
  intro j T S hlog s₁ s₂ hs₁ hs₂ r hr δ hδ hdist a b
  have hcoeff : ∀ u ∈ S,
      |(r u*(P.coeff d*(s₁ u)^(d 3)))*xaP c H B (Real.log (Real.exp ((u:ℝ)*t)/T)/B)-
        (r u*(P.coeff d*(s₂ u)^(d 3)))*xaP c H B (Real.log (Real.exp ((u:ℝ)*t)/T)/B)| ≤ R*δ:=by
    intro u hu
    have hden' : |xaP c H B (Real.log (Real.exp ((u:ℝ)*t)/T)/B)| ≤ D:=by
      apply hd.1
      apply (le_div_iff₀ (show (0:ℝ) < B by exact_mod_cast (Nat.zero_lt_of_lt hB))).mpr
      nlinarith [hlog u hu]
    have hp : |(s₁ u)^(d 3)-(s₂ u)^(d 3)| ≤ δ*(d 3:ℝ)*(3:ℝ)^(d 3-1):=by
      refine (abs_pow_sub_pow_le (s₁ u) (s₂ u) (d 3)).trans ?_
      gcongr
      · exact hdist u hu
      · exact max_le (hs₁ u hu) (hs₂ u hu)
    rw [show (r u*(P.coeff d*(s₁ u)^(d 3)))*xaP c H B (Real.log (Real.exp ((u:ℝ)*t)/T)/B)-
        (r u*(P.coeff d*(s₂ u)^(d 3)))*xaP c H B (Real.log (Real.exp ((u:ℝ)*t)/T)/B) =
        r u*P.coeff d*((s₁ u)^(d 3)-(s₂ u)^(d 3))*
          xaP c H B (Real.log (Real.exp ((u:ℝ)*t)/T)/B) by ring]
    simp only [abs_mul]
    have hh:=mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_right (hr u hu) (abs_nonneg (P.coeff d))) hp
        (abs_nonneg _) (by positivity:0 ≤ 1*|P.coeff d|)) hden'
      (abs_nonneg _) (by positivity:0 ≤ (1*|P.coeff d|)*(δ*(d 3:ℝ)*(3:ℝ)^(d 3-1)))
    convert! hh using 1
    dsimp [R]
    ring
  have hh:=xhB (β:=T/j) hm hB ht hlogs
    (mul_nonneg hR hδ) hM₀ hM₁ hM₂ S _ _ _ _ _ hcoeff hw₀ hw₁ hw₂ a b
  change |xbG P d m B j c H T t S s₁ r a b-
    xbG P d m B j c H T t S s₂ r a b| ≤ _ at hh
  convert! hh using 1
  dsimp [C]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def xaE (P:MvPolynomial (Fin 4) ℝ)
    (d:Fin 4 →₀ ℕ) (m B j:ℕ) (c:ℕ → ℝ) (H:ℕ)
    (T σ:ℝ) (a b:Fin m):ℝ:=
  xbG P d m B j c H T (Real.log 2)
    (xcy (xbA B T) (xbn B T))
    (fun _ => σ) (fun k => xbS (Real.log (Real.exp ((k:ℝ)*Real.log 2)/T)/B)) a b
theorem xgu (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B j:ℕ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (H:(Fin 4 →₀ ℕ) → ℕ) (T σ:ℝ) (x y:xaa B → Bool) :
    xbm P m B j c H T σ x y =
      ∑ d ∈ P.support,∑ a,∑ b,xaE P d (m d) B j (c d) (H d) T σ a b*
        xai (m d) B a x*xai (m d) B b y:=by
  unfold xbm xdB
  apply sum_congr rfl
  intro d _
  rw [xmc]
  rfl
theorem xgC
    (hM:PublishedInputs.xaf)
    (hMP:PublishedInputs.xag)
    (P:MvPolynomial (Fin 4) ℝ) (d:Fin 4 →₀ ℕ)
    {m:ℕ} (hm:0 < m) (c:ℕ → ℝ) (hc:c 0 = xaj (1/2))
    (H:ℕ) {η:ℝ} (hη:0 < η) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ᶠ B:ℕ in atTop,∀ (j k:ℕ) (T σ σ' : ℝ),
      1 ≤ T → Real.log T ≤ (B:ℝ)/10 → η*T ≤ j → η*T ≤ k →
      |σ| ≤ 3 → |σ'| ≤ 3 → ∀ a b:Fin m,
      |xaE P d m B j c H T σ a b-
        xaE P d m B k c H T σ' a b| ≤ C*(|(j:ℝ)-k|/T+|σ-σ'|):=by
  obtain ⟨C₁,hC₁,hLag⟩:=xme hM hMP P d hm c hc H
    (Real.log_pos (by norm_num:(1:ℝ) < 2)) hη
  obtain ⟨C₂,hC₂,hAmp⟩:=xmf hM hMP P d hm c hc H
    (Real.log_pos (by norm_num:(1:ℝ) < 2))
  refine ⟨C₁+C₂,add_nonneg hC₁ hC₂,?_⟩
  filter_upwards [hLag,hAmp,eventually_ge_atTop 30] with B hLag hAmp hB
  intro j k T σ σ' hT hlog hj hk hσ hσ' a b
  let S:=xcy (xbA B T) (xbn B T)
  let r:=fun u:ℤ => xbS (Real.log (Real.exp ((u:ℝ)*Real.log 2)/T)/B)
  have hS : ∀ u ∈ S,(9/10:ℝ)*B ≤ Real.log (Real.exp ((u:ℝ)*Real.log 2)/T):=by
    intro u hu
    exact (((xdm hB hT hlog).2.1 u hu).2).1
  have hr : ∀ u ∈ S,|r u| ≤ 1:=by
    intro u _
    rw [abs_of_nonneg (xcj _).1]
    exact (xcj _).2
  have hl:=hLag j k T (lt_of_lt_of_le zero_lt_one hT) hj hk S hS (fun _ => σ)
    (fun _ _ => hσ) r hr a b
  have ha:=hAmp k T S hS (fun _ => σ) (fun _ => σ') (fun _ _ => hσ) (fun _ _ => hσ')
    r hr |σ-σ'| (abs_nonneg _) (fun _ _ => le_rfl) a b
  change |xaE P d m B j c H T σ a b-
    xaE P d m B k c H T σ a b| ≤ _ at hl
  change |xaE P d m B k c H T σ a b-
    xaE P d m B k c H T σ' a b| ≤ _ at ha
  have ht:=(abs_sub_le (xaE P d m B j c H T σ a b)
    (xaE P d m B k c H T σ a b)
    (xaE P d m B k c H T σ' a b)).trans (add_le_add hl ha)
  apply ht.trans
  rw [mul_div_assoc]
  have hnn:0 ≤ |(j:ℝ)-k|/T:=div_nonneg (abs_nonneg _) (by linarith)
  nlinarith [mul_nonneg hC₁ (abs_nonneg (σ-σ')),mul_nonneg hC₂ hnn]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xdR
    (hM:PublishedInputs.xaf)
    (hMP:PublishedInputs.xag)
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d,0 < m d)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (hc : ∀ d,c d 0 = xaj (1/2))
    (D:(Fin 4 →₀ ℕ) → ℕ) :
    ∃ K:ℝ,0 ≤ K ∧ ∀ᶠ B:ℕ in atTop,∀ (j:ℕ) (T σ:ℝ),
      1 ≤ T → Real.log T ≤ (B:ℝ)/10 → |σ| ≤ 3 →
      ∀ x y,|xbm P m B j c D T σ x y| ≤ K:=by
  obtain ⟨K,hK,hbound⟩:=xma hM hMP P m hm c hc D
    (Real.log_pos (by norm_num:(1:ℝ) < 2))
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 30] with B hb hB
  intro j T σ hT hlog hσ x y
  let S:=xcy (xbA B T) (xbn B T)
  have hS : ∀ k ∈ S,(9/10:ℝ)*B ≤ Real.log (Real.exp ((k:ℝ)*Real.log 2)/T):=by
    intro k hk
    exact (((xdm hB hT hlog).2.1 k hk).2).1
  let r:=fun k:ℤ => xbS (Real.log (Real.exp ((k:ℝ)*Real.log 2)/T)/B)
  have hr : ∀ k ∈ S,|r k| ≤ 1:=by
    intro k _
    rw [abs_of_nonneg (xcj _).1]
    exact (xcj _).2
  exact hb j T S hS (fun _ => σ) (fun _ _ => hσ) r hr x y
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
private theorem xhy {M:ℕ} (i:Fin M) (T:ℕ) (E:ℕ → ℝ)
    (hE : ∀ j,0 ≤ E j) :
    (∑ k:Fin M,if i < k ∧ k.val-i.val < T then E (k.val-i.val) else 0) ≤
      ∑ j ∈ Ioc 0 T,E j:=by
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
    _ = ∑ k ∈ I,E (k.val-i.val):=(sum_filter _ _).symm
    _ = ∑ j ∈ I.image (fun k => k.val-i.val),E j:=(sum_image (f:=E) hinj).symm
    _ ≤ _:=sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hE j)
private theorem xft {M:ℕ} (i:Fin M) (T:ℕ) (E:ℕ → ℝ)
    (hE : ∀ j,0 ≤ E j) :
    (∑ k:Fin M,if k < i ∧ i.val-k.val < T then E (i.val-k.val) else 0) ≤
      ∑ j ∈ Ioc 0 T,E j:=by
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
    _ = ∑ k ∈ I,E (i.val-k.val):=(sum_filter _ _).symm
    _ = ∑ j ∈ I.image (fun k => i.val-k.val),E j:=(sum_image (f:=E) hinj).symm
    _ ≤ _:=sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hE j)
theorem xgP {M:ℕ} (i:Fin M) (T:ℕ) (E:ℕ → ℝ)
    (hE : ∀ j,0 ≤ E j) :
    (∑ k:Fin M,if i ≠ k ∧ Nat.dist i.val k.val < T then
      E (Nat.dist i.val k.val) else 0) ≤ 2*∑ j ∈ Ioc 0 T,E j:=by
  have he (k:Fin M) :
      (if i ≠ k ∧ Nat.dist i.val k.val < T then E (Nat.dist i.val k.val) else 0) =
      (if i < k ∧ k.val-i.val < T then E (k.val-i.val) else 0) +
      (if k < i ∧ i.val-k.val < T then E (i.val-k.val) else 0):=by
    rcases lt_trichotomy i k with h | rfl | h
    · simp [h,ne_of_lt h,not_lt_of_ge h.le,Nat.dist_eq_sub_of_le h.le]
    · simp
    · simp [h,Ne.symm (ne_of_lt h),not_lt_of_ge h.le,Nat.dist_eq_sub_of_le_right h.le]
  simp_rw [he]
  rw [sum_add_distrib]
  linarith [xhy i T E hE,xft i T E hE]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xgQ {P Q:Finset ℕ} (hQP:Q ⊆ P)
    (hP : ∀ p ∈ P,p.Prime) (b:ℕ → ℝ) (hb : ∀ p ∈ P,0 ≤ b p) (U:ℕ) :
    (∑ n ∈ Ioc 0 U,((∏ p ∈ P,if p ∣ n then 1+b p else 1)-
      ∏ p ∈ Q,if p ∣ n then 1+b p else 1)) ≤
      (U:ℝ)*((∏ p ∈ P,(1+b p/p))-(∏ p ∈ Q,(1+b p/p))):=by
  have hsets:Q.powerset ⊆ P.powerset:=powerset_mono.mpr hQP
  simp_rw [xdl P hP b,
    xdl Q (fun p hp => hP p (hQP hp)) b,← sum_sdiff hsets,add_sub_cancel_right]
  rw [sum_comm]
  calc
    _ = ∑ D ∈ P.powerset \ Q.powerset,
        ((U/(∏ p ∈ D,p):ℕ):ℝ)*∏ p ∈ D,b p:=by
      apply sum_congr rfl
      intro D _
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ D ∈ P.powerset \ Q.powerset,
        ((U:ℝ)/(∏ p ∈ D,p))*∏ p ∈ D,b p:=by
      apply sum_le_sum
      intro D hD
      apply mul_le_mul_of_nonneg_right Nat.cast_div_le
      exact prod_nonneg (fun p hp => hb p (mem_powerset.mp (Finset.mem_sdiff.mp hD).1 hp))
    _ = (U:ℝ)*∑ D ∈ P.powerset \ Q.powerset,∏ p ∈ D,b p/p:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro D _
      rw [prod_div_distrib,Nat.cast_prod]
      ring
    _ = _:=by
      have hs:=sum_sdiff hsets (f:=fun D:Finset ℕ => ∏ p ∈ D,b p/p)
      rw [← prod_one_add,← prod_one_add] at hs
      congr 1
      linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xeA {ι:Type*} (S:Finset ι) (b:ι → ℝ)
    (hb : ∀ i ∈ S,0 ≤ b i) :
    (∏ i ∈ S,(1+b i)) ≤ Real.exp (∑ i ∈ S,b i):=by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i hi
    linarith [hb i hi]
  · intro i _
    simpa only [add_comm] using Real.add_one_le_exp (b i)
theorem xgU (x:ℝ):Real.exp x-1 ≤ Real.exp x*x:=by
  have hh:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
  nlinarith
theorem xjw {ι:Type*} [DecidableEq ι]
    {P Q:Finset ι} (hQP:Q ⊆ P) (b:ι → ℝ) (hb : ∀ i ∈ P,0 ≤ b i) :
    0 ≤ (∏ i ∈ P,(1+b i))-(∏ i ∈ Q,(1+b i)) ∧
    (∏ i ∈ P,(1+b i))-(∏ i ∈ Q,(1+b i)) ≤
      Real.exp (∑ i ∈ P,b i)*(∑ i ∈ P \ Q,b i):=by
  let R:=P \ Q
  have hbQ i hi:=hb i (hQP hi)
  have hbR i (hi:i ∈ R):=hb i (Finset.mem_sdiff.mp hi).1
  have hP0:0 ≤ ∏ i ∈ Q,(1+b i):=prod_nonneg (fun i hi => by linarith [hbQ i hi])
  have hR1:1 ≤ ∏ i ∈ R,(1+b i):=Finset.one_le_prod (fun i hi => by linarith [hbR i hi])
  have hid:(∏ i ∈ P,(1+b i))-(∏ i ∈ Q,(1+b i)) =
      (∏ i ∈ Q,(1+b i))*((∏ i ∈ R,(1+b i))-1):=by
    rw [← prod_sdiff hQP]
    dsimp only [R]
    ring
  rw [hid]
  refine ⟨mul_nonneg hP0 (sub_nonneg.mpr hR1),?_⟩
  have hprodQ:=xeA Q b hbQ
  have htail:(∏ i ∈ R,(1+b i))-1 ≤ Real.exp (∑ i ∈ R,b i)*(∑ i ∈ R,b i):=
    (sub_le_sub_right (xeA R b hbR) 1).trans (xgU _)
  have hh:=mul_le_mul hprodQ htail (sub_nonneg.mpr hR1) (Real.exp_pos _).le
  refine hh.trans_eq ?_
  rw [← mul_assoc,← Real.exp_add]
  congr 1
  have hs:(∑ i ∈ Q,b i)+(∑ i ∈ R,b i) = ∑ i ∈ P,b i:=by
    dsimp only [R]
    rw [add_comm,sum_sdiff hQP]
  rw [hs]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xaV (Y n:ℕ):ℝ:=
  ∏ p ∈ Nat.primesLE Y,if p ∣ n then 1+1/((p:ℝ)-1) else 1
theorem xcS {p:ℕ} (hp:p.Prime) :
    0 ≤ 1/((p:ℝ)-1)/p ∧ 1/((p:ℝ)-1)/p ≤ 2/(p:ℝ)^2:=by
  have hp2:(2:ℝ) ≤ p:=by exact_mod_cast hp.two_le
  have hp0:(0:ℝ) < p:=by linarith
  have hp1:0 < (p:ℝ)-1:=by linarith
  constructor
  · positivity
  · rw [div_le_iff₀ hp0,div_le_iff₀ hp1]
    field_simp
    nlinarith
theorem xju (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime) :
    (∑ p ∈ P,1/((p:ℝ)-1)/p) ≤ 2:=by
  calc
    _ ≤ ∑ p ∈ P,2/(p:ℝ)^2:=
      sum_le_sum (fun p hp => (xcS (hP p hp)).2)
    _ = 2*∑ p ∈ P,1/(p:ℝ)^2:=by rw [mul_sum]; congr 1; ext; ring
    _ ≤ 2*1:=mul_le_mul_of_nonneg_left
      (by
        simpa using (xcH P (show (1:ℕ) ≠ 0 by omega)
          (fun p hp => (hP p hp).one_lt))) (by norm_num)
    _ = 2:=by ring
theorem xjv {P:Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    {Y:ℕ} (hY:0 < Y) (hPY : ∀ p ∈ P,Y < p) :
    (∑ p ∈ P,1/((p:ℝ)-1)/p) ≤ 2/(Y:ℝ):=by
  calc
    _ ≤ ∑ p ∈ P,2/(p:ℝ)^2:=
      sum_le_sum (fun p hp => (xcS (hP p hp)).2)
    _ = 2*∑ p ∈ P,1/(p:ℝ)^2:=by rw [mul_sum]; congr 1; ext; ring
    _ ≤ 2*(1/(Y:ℝ)):=mul_le_mul_of_nonneg_left
      (xcH P (Nat.ne_of_gt hY) hPY) (by norm_num)
    _ = _:=by ring
theorem xlv {n Y:ℕ} (hn:0 < n) (hnY:n ≤ Y) :
    xaV Y n = (n:ℝ)/n.totient:=by
  have hfac:n.primeFactors = (Nat.primesLE Y).filter (fun p => p ∣ n):=by
    ext p
    simp only [mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp,hd,_⟩
      exact ⟨⟨(Nat.le_of_dvd hn hd).trans hnY,hp⟩,hd⟩
    · rintro ⟨⟨_,hp⟩,hd⟩
      exact ⟨hp,hd,Nat.ne_of_gt hn⟩
  have he:(n:ℝ)/n.totient = ∏ p ∈ n.primeFactors,(1-1/(p:ℝ))⁻¹:=by
    rw [xdA,prod_inv_distrib]
    have hn0:(n:ℝ) ≠ 0:=by exact_mod_cast Nat.ne_of_gt hn
    field_simp
  rw [he,xaV,← prod_filter,← hfac]
  apply prod_congr rfl
  intro p hp
  have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hp0:(p:ℝ) ≠ 0:=by linarith
  have hp1:(p:ℝ)-1 ≠ 0:=by linarith
  field_simp
  ring
theorem xly {Y Z:ℕ} (hYZ:Y ≤ Z) (n:ℕ) :
    xaV Y n ≤ xaV Z n:=by
  unfold xaV
  apply prod_le_prod_of_subset_of_one_le
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hYZ,
      (Nat.mem_primesLE.mp hp).2⟩
  · intro p hp
    split_ifs
    · have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      exact add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith))
    · norm_num
  · intro p hp _
    split_ifs
    · have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      have:0 ≤ 1/((p:ℝ)-1):=div_nonneg zero_le_one (by linarith)
      linarith
    · exact le_rfl
theorem xlw (Y U:ℕ) (hY:0 < Y) :
    (∑ n ∈ Ioc 0 U,|(n:ℝ)/n.totient-xaV Y n|) ≤
      (2*Real.exp 2)*(U:ℝ)/Y:=by
  let P:=Nat.primesLE (max U Y)
  let Q:=Nat.primesLE Y
  have hQP:Q ⊆ P:=by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (le_max_right _ _),
      (Nat.mem_primesLE.mp hp).2⟩
  have hP p (hp:p ∈ P):=(Nat.mem_primesLE.mp hp).2
  have hb p (hp:p ∈ P):0 ≤ 1/((p:ℝ)-1):=by
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hP p hp).two_le
    exact div_nonneg zero_le_one (by linarith)
  have hs:(∑ n ∈ Ioc 0 U,|(n:ℝ)/n.totient-xaV Y n|) =
      ∑ n ∈ Ioc 0 U,((∏ p ∈ P,if p ∣ n then 1+1/((p:ℝ)-1) else 1)-
        ∏ p ∈ Q,if p ∣ n then 1+1/((p:ℝ)-1) else 1):=by
    apply sum_congr rfl
    intro n hn
    have he:=xlv (mem_Ioc.mp hn).1
      ((mem_Ioc.mp hn).2.trans (le_max_left U Y))
    rw [← he,abs_of_nonneg (sub_nonneg.mpr (xly (le_max_right U Y) n))]
    rfl
  rw [hs]
  have hdiff:=(xjw hQP
    (fun p:ℕ => 1/((p:ℝ)-1)/p)
    (fun p hp => (xcS (hP p hp)).1)).2
  have htail:=xjv
    (fun p (hp:p ∈ P \ Q) => hP p (Finset.mem_sdiff.mp hp).1) hY (by
      intro p hp
      have hpp:=hP p (Finset.mem_sdiff.mp hp).1
      have hn:=(Finset.mem_sdiff.mp hp).2
      simp only [Q,Nat.mem_primesLE,not_and] at hn
      exact Nat.lt_of_not_ge (fun h => hn h hpp))
  have hsum:=xju P hP
  calc
    _ ≤ (U:ℝ)*((∏ p ∈ P,(1+(1/((p:ℝ)-1))/p))-
        ∏ p ∈ Q,(1+(1/((p:ℝ)-1))/p)):=
      xgQ hQP hP (fun p => 1/((p:ℝ)-1)) hb U
    _ ≤ (U:ℝ)*(Real.exp 2*(2/(Y:ℝ))):=by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg U)
      exact hdiff.trans (mul_le_mul (Real.exp_le_exp.mpr hsum) htail
        (sum_nonneg (fun p hp => (xcS (hP p (Finset.mem_sdiff.mp hp).1)).1))
        (Real.exp_pos 2).le)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xbY (Y Q n:ℕ):ℝ:=
  xaV Y n * ∑ q ∈ range Q,xaq n q
theorem xlx {Y m n:ℕ}
    (h:m ≡ n [MOD Y.factorial]):xaV Y m = xaV Y n:=by
  apply prod_congr rfl
  intro p hp
  have hpY:=Nat.mem_primesLE.mp hp
  have hd:=h.dvd_iff (Nat.dvd_factorial hpY.2.pos hpY.1)
  simp only [hd]
theorem xkI {Q m n:ℕ}
    (h:m ≡ n [MOD Q.factorial]) {q:ℕ} (hq:q < Q) :
    xaq m q = xaq n q:=by
  by_cases hq0:q = 0
  · simp [hq0,xaq]
  have hqP:q ∣ Q.factorial:=Nat.dvd_factorial (Nat.pos_of_ne_zero hq0) hq.le
  have hh:=(h.of_dvd hqP).gcd_eq
  have hc:q.Coprime m ↔ q.Coprime n:=by
    change Nat.gcd q m = 1 ↔ Nat.gcd q n = 1
    rw [Nat.gcd_comm q m,Nat.gcd_comm q n,hh]
  simp only [xaq,hc]
theorem xiF (Y Q:ℕ) {m n:ℕ}
    (h:m ≡ n [MOD (max Y Q).factorial]) :
    xbY Y Q m = xbY Y Q n:=by
  have hY:=h.of_dvd (Nat.factorial_dvd_factorial (le_max_left Y Q))
  have hQ:=h.of_dvd (Nat.factorial_dvd_factorial (le_max_right Y Q))
  unfold xbY
  rw [xlx hY]
  congr 1
  exact sum_congr rfl (fun q hq => xkI hQ (mem_range.mp hq))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def xbF:ℝ:=∑' q:ℕ,1/(q.totient:ℝ)^2
theorem xlz:0 ≤ xbF:=
  tsum_nonneg (fun _ => by positivity)
theorem xkQ
    (hMP:PublishedInputs.xag) (n Q:ℕ) :
    |∑ q ∈ range Q,xaq n q| ≤ xbF:=by
  calc
    _ ≤ ∑ q ∈ range Q,|xaq n q|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ range Q,1/(q.totient:ℝ)^2:=sum_le_sum (fun q _ => by
      simpa only [Real.norm_eq_abs] using xdw n q)
    _ ≤ xbF:=(xdz hMP).sum_le_tsum _
      (fun _ _ => by positivity)
theorem xkS (hMP:PublishedInputs.xag)
    (Y Q n:ℕ) :
    |Zaa n-xbY Y Q n| ≤
      ((n:ℝ)/n.totient)*xbE Q +
        |(n:ℝ)/n.totient-xaV Y n| *xbF:=by
  let r:ℝ:=(n:ℝ)/n.totient
  let a:ℝ:=∑' q,xaq n q
  let b:ℝ:=∑ q ∈ range Q,xaq n q
  have hr:0 ≤ r:=by dsimp [r]; positivity
  have ht : |a-b| ≤ xbE Q:=by
    simpa only [Real.norm_eq_abs] using xkU hMP n Q
  change |r*a-xaV Y n*b| ≤ _
  calc
    _ = |r*(a-b)+(r-xaV Y n)*b|:=by congr 1; ring
    _ ≤ |r*(a-b)|+|(r-xaV Y n)*b|:=abs_add_le _ _
    _ = r*|a-b|+|r-xaV Y n| *|b|:=by rw [abs_mul,abs_mul,abs_of_nonneg hr]
    _ ≤ r*xbE Q+|r-xaV Y n| *xbF:=
      add_le_add (mul_le_mul_of_nonneg_left ht hr)
        (mul_le_mul_of_nonneg_left (xkQ hMP n Q) (abs_nonneg _))
theorem xlB (U:ℕ) :
    (∑ n ∈ Ioc 0 U,(n:ℝ)/n.totient) ≤ Real.exp 24*U:=by
  calc
    _ ≤ ∑ n ∈ Ioc 0 U,xau 24 n:=sum_le_sum (fun n hn =>
      xfc (mem_Ioc.mp hn).1)
    _ ≤ Real.exp 24*U:=by
      simpa using xdv (by norm_num:(0:ℝ) ≤ 24) 1 U
theorem xkT
    (hMP:PublishedInputs.xag) (Y Q U:ℕ) (hY:0 < Y) :
    (∑ n ∈ Ioc 0 U,|Zaa n-xbY Y Q n|) ≤
      (Real.exp 24*xbE Q+(2*Real.exp 2*xbF)/(Y:ℝ))*U:=by
  calc
    _ ≤ ∑ n ∈ Ioc 0 U,(((n:ℝ)/n.totient)*xbE Q+
        |(n:ℝ)/n.totient-xaV Y n| *xbF):=
      sum_le_sum (fun n _ => xkS hMP Y Q n)
    _ = (∑ n ∈ Ioc 0 U,(n:ℝ)/n.totient)*xbE Q+
        (∑ n ∈ Ioc 0 U,|(n:ℝ)/n.totient-xaV Y n|)*xbF:=by
      rw [sum_add_distrib,sum_mul,sum_mul]
    _ ≤ (Real.exp 24*U)*xbE Q+
        ((2*Real.exp 2)*(U:ℝ)/Y)*xbF:=
      add_le_add (mul_le_mul_of_nonneg_right (xlB U)
        (xkL Q))
        (mul_le_mul_of_nonneg_right (xlw Y U hY) xlz)
    _ = _:=by ring
theorem xkR
    (hMP:PublishedInputs.xag) {ε:ℝ} (hε:0 < ε) :
    ∃ (q:ℕ) (_:NeZero q) (F:ZMod q → ℝ),
      ∀ U:ℕ,(∑ n ∈ Ioc 0 U,|Zaa n-F (n:ZMod q)|) ≤ ε*U:=by
  have hlim:Tendsto (fun N:ℕ => Real.exp 24*xbE N+
      (2*Real.exp 2*xbF)/(N:ℝ)) atTop (𝓝 0):=by
    simpa using (xkM.const_mul (Real.exp 24)).add
      (tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) (2*Real.exp 2*xbF))
  obtain ⟨N,hN,hsmall⟩:=(eventually_ge_atTop 1 |>.and
    (hlim.eventually (eventually_lt_nhds hε))).exists
  let q:=N.factorial
  have hq:NeZero q:=⟨Nat.factorial_ne_zero N⟩
  let:=hq
  refine ⟨q,hq,fun r => xbY N N r.val,?_⟩
  intro U
  have he (n:ℕ):xbY N N (n:ZMod q).val =
      xbY N N n:=by
    apply xiF
    simpa only [max_self,ZMod.val_natCast] using Nat.mod_modEq n q
  simp_rw [he]
  exact (xkT hMP N N U (by omega)).trans
    (mul_le_mul_of_nonneg_right hsmall.le (Nat.cast_nonneg U))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xbp (F:ℕ → ℝ)
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ)
    (B L j:ℕ) (τ C:ℝ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D:(Fin 4 →₀ ℕ) → ℕ) (T σ:ℝ) (S R:Finset ℕ):ℝ:=
  (xar B L τ C*(F j/(j:ℝ)))*
    xcG B (fun x y => xbm P m B j c D T σ y x) S R
noncomputable def xbh (F:ℕ → ℝ)
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ)
    (B L T H M:ℕ) (τ C:ℝ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D:(Fin 4 →₀ ℕ) → ℕ) (σ:ℝ)
    (i k:Fin M) (a b:(xaa B).powerset):ℝ:=
  if i < k then
    if H < k.val-i.val ∧ k.val-i.val < T then
      xbp F P m B L (k.val-i.val) τ C c D T σ a.val b.val else 0
  else if k < i then
    if H < i.val-k.val ∧ i.val-k.val < T then
      xbp F P m B L (i.val-k.val) τ C c D T σ b.val a.val else 0
  else 0
theorem xgB
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ)
    (B L T H M:ℕ) (τ C:ℝ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D:(Fin 4 →₀ ℕ) → ℕ) (σ:ℝ) :
    xbh Zaa P m B L T H M τ C c D σ =
      xbu P m B L T H M τ C c D σ:=rfl
theorem xgq
    (F G:ℕ → ℝ) (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ)
    (B L j:ℕ) (τ C:ℝ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D:(Fin 4 →₀ ℕ) → ℕ) {T σ K:ℝ}
    (hK : ∀ x y,|xbm P m B j c D T σ x y| ≤ K)
    (S R:Finset ℕ) :
    |xbp F P m B L j τ C c D T σ S R-
      xbp G P m B L j τ C c D T σ S R| ≤
      (xar B L τ C/(j:ℝ))*|F j-G j| *K:=by
  have hr:=xbX B L τ C
  have he:xbp F P m B L j τ C c D T σ S R-
      xbp G P m B L j τ C c D T σ S R =
      (xar B L τ C/(j:ℝ))*(F j-G j)*
        xcG B (fun x y => xbm P m B j c D T σ y x) S R:=by
    unfold xbp
    ring
  rw [he,abs_mul,abs_mul,abs_of_nonneg (div_nonneg hr (Nat.cast_nonneg j))]
  exact mul_le_mul_of_nonneg_left (hK _ _) (mul_nonneg (by positivity) (abs_nonneg _))
theorem xgA
    (F G:ℕ → ℝ) (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ)
    (B L T H M:ℕ) (τ C:ℝ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D:(Fin 4 →₀ ℕ) → ℕ) {σ η K:ℝ}
    (hT:0 < T) (hη:0 < η) (hK:0 ≤ K) (hH:η*T ≤ H)
    (hbound : ∀ j:ℕ,H < j → j < T →
      ∀ x y,|xbm P m B j c D T σ x y| ≤ K)
    (i k:Fin M) (a b:(xaa B).powerset) :
    |xbh F P m B L T H M τ C c D σ i k a b-
      xbh G P m B L T H M τ C c D σ i k a b| ≤
      if i ≠ k ∧ Nat.dist i.val k.val < T then
        (xar B L τ C*K/(η*T))*|F (Nat.dist i.val k.val)-G (Nat.dist i.val k.val)|
      else 0:=by
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hr:=xbX B L τ C
  have hc (j:ℕ) (hj:H < j) (hjt:j < T) (a b:Finset ℕ) :
      |xbp F P m B L j τ C c D T σ a b-
        xbp G P m B L j τ C c D T σ a b| ≤
        (xar B L τ C*K/(η*T))*|F j-G j|:=by
    have hjr:η*(T:ℝ) ≤ j:=hH.trans (by exact_mod_cast hj.le)
    have hj0:(0:ℝ) < j:=(mul_pos hη hTr).trans_le hjr
    have hdiv:=one_div_le_one_div_of_le (mul_pos hη hTr) hjr
    have hmul:=mul_le_mul_of_nonneg_left hdiv (mul_nonneg (mul_nonneg hr hK) (abs_nonneg (F j-G j)))
    calc
      _ ≤ (xar B L τ C/(j:ℝ))*|F j-G j| *K:=
        xgq F G P m B L j τ C c D (hbound j hj hjt) a b
      _ ≤ _:=by convert! hmul using 1 <;> ring
  unfold xbh
  rcases lt_trichotomy i k with hik | rfl | hki
  · rw [if_pos hik,if_pos hik,Nat.dist_eq_sub_of_le hik.le]
    by_cases h:H < k.val-i.val ∧ k.val-i.val < T
    · rw [if_pos h,if_pos h,if_pos ⟨ne_of_lt hik,h.2⟩]
      exact hc _ h.1 h.2 _ _
    · rw [if_neg h,if_neg h,sub_self,abs_zero]
      split_ifs <;> positivity
  · simp
  · rw [if_neg (not_lt_of_ge hki.le),if_neg (not_lt_of_ge hki.le),if_pos hki,if_pos hki,
      Nat.dist_eq_sub_of_le_right hki.le]
    by_cases h:H < i.val-k.val ∧ i.val-k.val < T
    · rw [if_pos h,if_pos h,if_pos ⟨Ne.symm (ne_of_lt hki),h.2⟩]
      exact hc _ h.1 h.2 _ _
    · rw [if_neg h,if_neg h,sub_self,abs_zero]
      split_ifs <;> positivity
theorem xgz
    (F G:ℕ → ℝ) (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ)
    (B L T H M:ℕ) (τ C:ℝ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D:(Fin 4 →₀ ℕ) → ℕ) {σ η K R δ:ℝ}
    (hT:0 < T) (hM:0 < M) (hη:0 < η) (hK:0 ≤ K)
    (hroot:xar B L τ C ≤ R) (hH:η*T ≤ H)
    (hbound : ∀ j:ℕ,H < j → j < T →
      ∀ x y,|xbm P m B j c D T σ x y| ≤ K)
    (hmean : ∑ j ∈ Ioc 0 T,|F j-G j| ≤ δ*T)
    (x:Fin M → (xaa B).powerset) :
    xbK (xds
      (fun i k a b => xbh F P m B L T H M τ C c D σ i k a b-
        xbh G P m B L T H M τ C c D σ i k a b) x) ≤ 2*R*K*δ/η:=by
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hMr:(0:ℝ) < M:=by exact_mod_cast hM
  have hr:=xbX B L τ C
  have hrow (i:Fin M) :
      (∑ k,|xbh F P m B L T H M τ C c D σ i k (x i) (x k)-
        xbh G P m B L T H M τ C c D σ i k (x i) (x k)|) ≤
        2*R*K*δ/η:=by
    calc
      _ ≤ ∑ k,if i ≠ k ∧ Nat.dist i.val k.val < T then
          (xar B L τ C*K/(η*T))*|F (Nat.dist i.val k.val)-G (Nat.dist i.val k.val)| else 0:=
        sum_le_sum (fun k _ => xgA F G P m B L T H M τ C c D
          hT hη hK hH hbound i k (x i) (x k))
      _ = (xar B L τ C*K/(η*T))*
          (∑ k:Fin M,if i ≠ k ∧ Nat.dist i.val k.val < T then
            |F (Nat.dist i.val k.val)-G (Nat.dist i.val k.val)| else 0):=by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        split_ifs <;> simp
      _ ≤ (xar B L τ C*K/(η*T))*(2*(δ*T)):=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (xgP i T (fun j => |F j-G j|) (fun _ => abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hmean (by norm_num))
      _ ≤ (R*K/(η*T))*(2*(δ*T)):=by
        have hδT:0 ≤ δ*(T:ℝ):=(sum_nonneg (fun j _ => abs_nonneg (F j-G j))).trans hmean
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hroot hK) (by positivity)
      _ = _:=by field_simp
  apply (xem _).trans
  unfold xdo xds
  simp only [Fintype.card_fin]
  apply (div_le_iff₀ hMr).mpr
  calc
    _ ≤ ∑ _i:Fin M,2*R*K*δ/η:=sum_le_sum (fun i _ => hrow i)
    _ = _:=by simp; ring
theorem xgw
    (hMP:PublishedInputs.xag) {R K η ε:ℝ}
    (hR:0 ≤ R) (hK:0 ≤ K) (hη:0 < η) (hε:0 < ε) :
    ∃ (q:ℕ) (_:NeZero q) (F:ZMod q → ℝ),
      ∀ (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ)
        (B L T H M:ℕ) (τ C:ℝ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
        (D:(Fin 4 →₀ ℕ) → ℕ) (σ:ℝ),
        0 < T → 0 < M → xar B L τ C ≤ R → η*T ≤ H →
        (∀ j:ℕ,H < j → j < T →
          ∀ x y,|xbm P m B j c D T σ x y| ≤ K) →
        ∀ x:Fin M → (xaa B).powerset,
        xbK (xds
          (fun i k a b => xbu P m B L T H M τ C c D σ i k a b-
            xbh (fun j => F (j:ZMod q)) P m B L T H M τ C c D σ i k a b) x) ≤ ε:=by
  let δ:=ε*η/(2*(R+1)*(K+1))
  have hδ:0 < δ:=by dsimp [δ]; positivity
  obtain ⟨q,hq,F,hF⟩:=xkR hMP hδ
  refine ⟨q,hq,F,?_⟩
  intro P m B L T H M τ C c D σ hT hM hroot hH hbound x
  rw [← xgB]
  apply (xgz Zaa (fun j => F (j:ZMod q))
    P m B L T H M τ C c D hT hM hη hK hroot hH hbound (hF T) x).trans
  have hprod:R*K ≤ (R+1)*(K+1):=by nlinarith
  calc
    2*R*K*δ/η = ε*(R*K/((R+1)*(K+1))):=by dsimp [δ]; field_simp
    _ ≤ ε*1:=mul_le_mul_of_nonneg_left
      ((div_le_one (by positivity:0 < (R+1)*(K+1))).mpr hprod) hε.le
    _ = ε:=mul_one _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xlP (p:ℕ) [NeZero p] (b:Bool) :
    xbH (fun _:ZMod p => (1:ℝ)/p) (fun a => decide (a = 0)) b =
      xaW (1/(p:ℝ)) b:=by
  have hp:(p:ℝ) ≠ 0:=by exact_mod_cast NeZero.ne p
  cases b
  · simp [xbH,xaW]
    have he (x:ZMod p):(if x = 0 then 0 else (p:ℝ)⁻¹) =
        (p:ℝ)⁻¹ - (if x = 0 then (p:ℝ)⁻¹ else 0):=by split_ifs <;> simp
    simp_rw [he]
    rw [sum_sub_distrib]
    simp [hp]
  · simp [xbH,xaW]
theorem xlO (Q:Finset ℕ) (hQ : ∀ p ∈ Q,p.Prime)
    (F:(Q → Bool) → ℝ) :
    (∑ n ∈ range (∏ p:Q,p.val),F (fun p => decide (p.val ∣ n))) /
      (∏ p:Q,(p.val:ℝ)) = ∑ x,xbq Q x*F x:=by
  let : ∀ p:Q,NeZero p.val:=fun p => ⟨(hQ p p.property).ne_zero⟩
  have hcop:Pairwise (fun p q:Q => p.val.Coprime q.val):=by
    intro p q hpq
    exact (Nat.coprime_primes (hQ p p.property) (hQ q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  have hcrt:=xgM (fun p:Q => p.val) hcop
    (fun x => F (fun p => decide (x p = 0)))
  have hpush:=xhp
    (fun p:Q => fun _:ZMod p.val => (1:ℝ)/p.val)
    (fun p:Q => fun a:ZMod p.val => decide (a = 0)) (fun x => (F x:ℂ))
  have hlocal:(fun p:Q => xbH
      (fun _:ZMod p.val => (1:ℝ)/p.val) (fun a => decide (a = 0))) =
      (fun p:Q => xaW (1/(p.val:ℝ))):=by
    funext p b
    exact xlP p.val b
  rw [hlocal] at hpush
  have hpushR:(∑ x,xbq Q x*F x) =
      ∑ x,xaZ (fun p:Q => fun _:ZMod p.val => (1:ℝ)/p.val) x *
        F (fun p => decide (x p = 0)):=by
    exact_mod_cast hpush
  rw [hpushR]
  simpa only [ZMod.natCast_eq_zero_iff] using hcrt
theorem xjr (Q:Finset ℕ) (hQ : ∀ p ∈ Q,p.Prime)
    (F:(Q → Bool) → ℝ) :
    Tendsto (fun N:ℕ => (∑ n ∈ range N,F (fun p => decide (p.val ∣ n)))/(N:ℝ))
      atTop (𝓝 (∑ x,xbq Q x*F x)):=by
  let : ∀ p:Q,NeZero p.val:=fun p => ⟨(hQ p p.property).ne_zero⟩
  let:NeZero (∏ p:Q,p.val):=⟨prod_ne_zero_iff.mpr (fun p _ => NeZero.ne p.val)⟩
  have hcop:Pairwise (fun p q:Q => p.val.Coprime q.val):=by
    intro p q hpq
    exact (Nat.coprime_primes (hQ p p.property) (hQ q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  let e:=ZMod.prodEquivPi (fun p:Q => p.val) hcop
  let f:ZMod (∏ p:Q,p.val) → ℂ:=fun a => (F (fun p => decide (e a p = 0)):ℂ)
  have he (n:ℕ):e (n:ZMod (∏ p:Q,p.val)) = (n : ∀ p:Q,ZMod p.val):=map_natCast e n
  have hm:xcs f = (∑ x,xbq Q x*F x:ℝ):=by
    rw [xcs,xdt]
    dsimp only [f]
    simp only [he,Pi.natCast_apply,ZMod.natCast_eq_zero_iff]
    have hh:=xlO Q hQ F
    have hc:=congrArg (fun r:ℝ => (r:ℂ)) hh
    push_cast at hc
    simpa only [Nat.cast_prod,Complex.ofReal_sum,Complex.ofReal_mul] using hc
  have ht:=(Complex.continuous_re.tendsto _).comp (xiD f)
  rw [hm] at ht
  change Tendsto (fun N => (xcp f N).re) atTop _ at ht
  simpa only [xcp,f,he,Pi.natCast_apply,ZMod.natCast_eq_zero_iff,
    ← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re,
    Function.comp_apply] using ht
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xiO (f:ℕ → ℝ) {L A:ℝ} (hA:0 < A)
    (hf:Tendsto (fun N:ℕ => (∑ n ∈ range N,f n)/(N:ℝ)) atTop (𝓝 L)) :
    Tendsto (fun x:ℝ => (∑ n ∈ range (⌊A*x⌋₊+1),f n)/x) atTop (𝓝 (A*L)):=by
  have hAx:Tendsto (fun x:ℝ => A*x) atTop atTop:=tendsto_id.const_mul_atTop hA
  have hN:Tendsto (fun x:ℝ => ⌊A*x⌋₊+1) atTop atTop:=
    tendsto_atTop_mono (fun x => Nat.le_add_right ⌊A*x⌋₊ 1) (tendsto_nat_floor_atTop.comp hAx)
  have hfloor:=(tendsto_nat_floor_div_atTop (R:=ℝ)).comp hAx
  have hsmall:Tendsto (fun x:ℝ => 1/x) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have hratio:Tendsto (fun x:ℝ => ((⌊A*x⌋₊+1:ℕ):ℝ)/x) atTop (𝓝 A):=by
    have hh:=(hfloor.mul_const A).add hsmall
    simp only [one_mul,add_zero,Function.comp_def] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hAx0:A*x ≠ 0:=(mul_pos hA hx).ne'
    push_cast
    field_simp
  have hh:=hratio.mul (hf.comp hN)
  apply hh.congr'
  filter_upwards [] with x
  have hN0:((⌊A*x⌋₊+1:ℕ):ℝ) ≠ 0:=by positivity
  dsimp only [Function.comp_def]
  field_simp
theorem xjs (Q:Finset ℕ) (hQ : ∀ p ∈ Q,p.Prime)
    (F:(Q → Bool) → ℝ) {A:ℝ} (hA:0 < A) :
    Tendsto (fun x:ℝ =>
      (∑ n ∈ range (⌊A*x⌋₊+1),F (fun p => decide (p.val ∣ n)))/x)
      atTop (𝓝 (A*∑ y,xbq Q y*F y)):=
  xiO _ hA (xjr Q hQ F)
end JointDickman
end OAI

namespace OAI
namespace JointDickman.PublishedInputs
open Finset Filter MeasureTheory
open scoped Topology
theorem xer (f:ArithmeticFunction ℂ) (H:ℝ) :
    Measurable (xaR f H):=by
  have hm:Measurable (fun p:ℕ × ℕ => ∑ n ∈ Ioc p.1 p.2,f n):=measurable_of_countable _
  exact (hm.comp (Nat.measurable_floor.prodMk
    (measurable_id.add_const H).nat_floor)).div_const (H:ℂ)
end JointDickman.PublishedInputs
end OAI

namespace OAI
namespace JointDickman.PublishedInputs
open Finset Filter MeasureTheory Classical
theorem xcm (f:ArithmeticFunction ℂ)
    {H:ℝ} (hH:0 < H) (a b:ℝ) :
    IntervalIntegrable (fun z => ‖xaR f H z‖^2) volume a b:=by
  let S:=range (⌊max a b+H⌋₊+1)
  let K:=(∑ n ∈ S,‖f n‖)/H
  have hK:0 ≤ K:=div_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)) hH.le
  refine (intervalIntegrable_const (c:=K^2)).mono_fun'
    (((xer f H).norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with z hz
  have hbnd : ‖xaR f H z‖ ≤ K:=by
    rw [xaR,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hH]
    apply div_le_div_of_nonneg_right _ hH.le
    refine (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _))
    intro n hn
    apply mem_range.mpr
    exact Nat.lt_succ_of_le ((mem_Ioc.mp hn).2.trans (Nat.floor_mono (by linarith [hz.2])))
  simpa only [Real.norm_eq_abs,abs_pow,abs_norm,abs_of_nonneg hK] using
    pow_le_pow_left₀ (norm_nonneg _) hbnd 2
end JointDickman.PublishedInputs
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical
noncomputable def xcg (E:ℕ → ℝ) (H:ℝ) (N:ℕ) (z:ℝ):ℝ:=
  ∑ n ∈ range N,(Set.Ico ((n:ℝ)-H) n).indicator (fun _ => E n) z
theorem xkF (E:ℕ → ℝ) (H:ℝ) (N:ℕ) (a b:ℝ) :
    IntervalIntegrable (xcg E H N) volume a b:=by
  have hi (n:ℕ):IntervalIntegrable
      ((Set.Ico ((n:ℝ)-H) n).indicator (fun _ => E n)) volume a b:=
    intervalIntegrable_iff.mpr ((intervalIntegrable_const (c:=E n)).def'.indicator measurableSet_Ico)
  convert! (IntervalIntegrable.sum (range N) (fun n _ => hi n)) using 1
  ext z
  simp only [xcg,Finset.sum_apply]
theorem xkG (E:ℕ → ℝ) (hE : ∀ n,0 ≤ E n)
    {H a b:ℝ} (hH:0 ≤ H) (hab:a ≤ b) (N:ℕ) :
    (∫ z in a..b,xcg E H N z) ≤ H*∑ n ∈ range N,E n:=by
  unfold xcg
  rw [intervalIntegral.integral_finsetSum]
  · rw [mul_sum]
    apply sum_le_sum
    intro n _
    rw [intervalIntegral.integral_of_le hab,integral_indicator measurableSet_Ico,
      Measure.restrict_restrict measurableSet_Ico,setIntegral_const,smul_eq_mul]
    have hm:=measureReal_mono (μ:=volume)
      (show Set.Ico ((n:ℝ)-H) n ∩ Set.Ioc a b ⊆ Set.Ico ((n:ℝ)-H) n from Set.inter_subset_left)
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    rw [Real.volume_real_Ico_of_le (by linarith)] at hm
    convert! mul_le_mul_of_nonneg_right hm (hE n) using 1
    ring
  · intro n _
    apply intervalIntegrable_iff.mpr
    exact (intervalIntegrable_const (c:=E n)).def'.indicator measurableSet_Ico
theorem xkE (E:ℕ → ℝ) {H z:ℝ} (hH:0 ≤ H) (hz:0 ≤ z)
    {N:ℕ} (hN : ⌊z+H⌋₊ < N) :
    xcg E H N z = ∑ n ∈ Ioc ⌊z⌋₊ ⌊z+H⌋₊,E n:=by
  have he (n:ℕ):z ∈ Set.Ico ((n:ℝ)-H) n ↔ n ∈ Ioc ⌊z⌋₊ ⌊z+H⌋₊:=by
    rw [Set.mem_Ico,mem_Ioc,Nat.floor_lt hz,Nat.le_floor_iff (by linarith:0 ≤ z+H)]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  unfold xcg
  simp only [Set.indicator_apply,he]
  rw [← sum_filter]
  congr 1
  ext n
  simp only [mem_filter,mem_range,mem_Ioc]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨lt_of_le_of_lt h.2 hN,h⟩
theorem xkH {H z:ℝ} (hH:0 ≤ H) (hz:0 ≤ z) :
    ((Ioc ⌊z⌋₊ ⌊z+H⌋₊).card:ℝ) ≤ H+1:=by
  rw [Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono (by linarith:z ≤ z+H))]
  have hu:=Nat.floor_le (by linarith:0 ≤ z+H)
  have hl:=Nat.lt_floor_add_one z
  linarith
theorem xgc (f:ArithmeticFunction ℂ) (E:ℕ → ℝ)
    (hE : ∀ n,‖f n‖^2 ≤ E n) {H z:ℝ} (hH:1 ≤ H) (hz:0 ≤ z)
    {N:ℕ} (hN : ⌊z+H⌋₊ < N) :
    ‖PublishedInputs.xaR f H z‖^2 ≤ (2/H)*xcg E H N z:=by
  have hH0:0 < H:=by linarith
  rw [xkE E hH0.le hz hN]
  let S:=Ioc ⌊z⌋₊ ⌊z+H⌋₊
  have hn:=norm_sum_le S (fun n => f n)
  have hc:=sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun n => ‖f n‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  have hs:=(pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hc
  have he:=sum_le_sum (s:=S) (fun n _ => hE n)
  have hEn:0 ≤ ∑ n ∈ S,E n:=sum_nonneg (fun n _ => (sq_nonneg ‖f n‖).trans (hE n))
  have hcard:(S.card:ℝ) ≤ 2*H:=(xkH hH0.le hz).trans (by linarith)
  have hb : ‖∑ n ∈ S,f n‖^2 ≤ 2*H*∑ n ∈ S,E n:=
    hs.trans ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hcard hEn))
  rw [PublishedInputs.xaR,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hH0,div_pow]
  change ‖∑ n ∈ S,f n‖^2/H^2 ≤ (2/H)*∑ n ∈ S,E n
  apply (div_le_iff₀ (sq_pos_of_pos hH0)).mpr
  convert! hb using 1
  field_simp
theorem xga (f:ArithmeticFunction ℂ) (E:ℕ → ℝ)
    (hE : ∀ n,‖f n‖^2 ≤ E n) {H X:ℝ} (hH:1 ≤ H) (hX:0 < X) (hHX:H ≤ X) :
    (1/X)*(∫ z in X..2*X,‖PublishedInputs.xaR f H z‖^2) ≤
      2*(∑ n ∈ range (⌊3*X⌋₊+1),E n)/X:=by
  have hH0:0 < H:=by linarith
  have hE0 n:0 ≤ E n:=(sq_nonneg ‖f n‖).trans (hE n)
  have hi:=intervalIntegral.integral_mono_on (by linarith:X ≤ 2*X)
    (PublishedInputs.xcm f hH0 X (2*X))
    ((xkF E H (⌊3*X⌋₊+1) X (2*X)).const_mul (2/H))
    (fun z hz => xgc f E hE hH (by linarith [hz.1])
      (show ⌊z+H⌋₊ < ⌊3*X⌋₊+1 from Nat.lt_succ_of_le (Nat.floor_mono (by linarith [hz.2]))))
  rw [intervalIntegral.integral_const_mul] at hi
  have he:=xkG E hE0 hH0.le (by linarith:X ≤ 2*X) (⌊3*X⌋₊+1)
  have h:=hi.trans (mul_le_mul_of_nonneg_left he (by positivity:0 ≤ 2/H))
  have hh:=mul_le_mul_of_nonneg_left h (by positivity:0 ≤ 1/X)
  convert! hh using 1
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical
open scoped Topology
theorem xjt (Q:Finset ℕ) (hQ : ∀ p ∈ Q,p.Prime)
    (E:(Q → Bool) → ℝ) {H:ℝ} (hH:1 ≤ H) {A:ℝ} (hA:0 < A)
    (scale:ℕ → ℝ) (hscale:Tendsto scale atTop atTop) {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ n in atTop,∀ f:ArithmeticFunction ℂ,
      (∀ k,‖f k‖^2 ≤ E (fun p => decide (p.val ∣ k))) →
      (1/(A*scale n))*(∫ z in (A*scale n)..2*(A*scale n),
        ‖PublishedInputs.xaR f H z‖^2) <
          6*(∑ x,xbq Q x*E x)+ε:=by
  have hX:Tendsto (fun n => A*scale n) atTop atTop:=hscale.const_mul_atTop hA
  have ht:=((xjs Q hQ E (by norm_num:(0:ℝ) < 3)).const_mul 2).comp hX
  have ht' : Tendsto (fun n =>
      2*(∑ k ∈ range (⌊3*(A*scale n)⌋₊+1),E (fun p => decide (p.val ∣ k)))/(A*scale n))
      atTop (𝓝 (6*∑ x,xbq Q x*E x)):=by
    convert! ht using 1
    · ext n
      dsimp only [Function.comp_apply]
      ring
    · congr 1
      ring
  filter_upwards [hX.eventually_gt_atTop 0,hX.eventually_ge_atTop H,
    ht'.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hε))] with n hn hHn he
  intro f hf
  exact (xga f _ hf hH hn hHn).trans_lt he
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Classical
noncomputable def xfL {q:ℕ} (χ:DirichletCharacter ℂ q) :
    ArithmeticFunction ℂ:=
  ⟨fun n => if n = 0 then 0 else χ (n:ZMod q),by simp⟩
namespace PublishedInputs
end PublishedInputs
open Filter PublishedInputs
open scoped Topology
def xmg:Prop:=
  ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ ≠ 1 →
    ∀ R:ℝ,∀ᶠ X:ℝ in atTop,∀ t:ℝ,|t| ≤ X →
      R ≤ xiV (xfL χ) X t
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xbU (P:Finset ℕ) (t:ℕ → ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if n = 0 then 0 else ∏ p ∈ P,if p ∣ n then t p else 1,by simp⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
noncomputable def xca {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (w:ArithmeticFunction ℝ)
    {q:ℕ} (χ:DirichletCharacter ℂ q) (H z:ℝ):ℂ:=
  (∑ n ∈ Ioc ⌊z⌋₊ ⌊z+H⌋₊,(binLabel E ζ n-μ)*(w n:ℂ)*χ (n:ZMod q))/(H:ℂ)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def xbo (J:ℕ) (ζ:Fin (J-1) → ℂ) (μ:ℂ)
    (A x:ℝ):ℂ:=
  (∑ n ∈ Ioc 0 ⌊A*x⌋₊,
    (binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ n-μ))/(A*x:ℂ)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem xgd {q:ℕ} [NeZero q]
    (S:Finset ℕ) (g:ℕ → ℂ) (r:(ZMod q)ˣ) :
    (q.totient:ℂ)*(∑ n ∈ S,if (n:ZMod q) = r then g n else 0) =
      ∑ χ:DirichletCharacter ℂ q,χ (r⁻¹:(ZMod q)ˣ)*∑ n ∈ S,g n*χ (n:ZMod q):=by
  rw [mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  calc
    _ = g n*(if (r:ZMod q) = (n:ZMod q) then (q.totient:ℂ) else 0):=by
      split_ifs <;> simp_all
      ring
    _ = g n*∑ χ:DirichletCharacter ℂ q,χ (r⁻¹:(ZMod q)ˣ)*χ (n:ZMod q):=by
      rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ r.isUnit,ZMod.inv_coe_unit]
    _ = _:=by rw [mul_sum]; apply sum_congr rfl; intro χ _; ring
noncomputable def xao {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (w:ArithmeticFunction ℝ)
    {q:ℕ} (r:(ZMod q)ˣ) (H z:ℝ):ℂ:=
  (∑ n ∈ Ioc ⌊z⌋₊ ⌊z+H⌋₊,if (n:ZMod q) = r then
    (binLabel E ζ n-μ)*(w n:ℂ) else 0)/(H:ℂ)
theorem xlQ {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (w:ArithmeticFunction ℝ)
    {q:ℕ} [NeZero q] (r:(ZMod q)ˣ) (H z:ℝ) :
    xao E ζ μ w r H z =
      (∑ χ:DirichletCharacter ℂ q,χ (r⁻¹:(ZMod q)ˣ)*
        xca E ζ μ w χ H z)/(q.totient:ℂ):=by
  have hφ:(q.totient:ℂ) ≠ 0:=by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply (eq_div_iff hφ).mpr
  rw [mul_comm]
  have he:=congrArg (fun x:ℂ => x/(H:ℂ))
    (xgd (Ioc ⌊z⌋₊ ⌊z+H⌋₊)
      (fun n => (binLabel E ζ n-μ)*(w n:ℂ)) r)
  simpa only [xao,xca,mul_div_assoc,sum_div] using he
theorem xlT {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (w:ArithmeticFunction ℝ)
    {q:ℕ} [NeZero q] (r:(ZMod q)ˣ) (H z:ℝ) :
    ‖xao E ζ μ w r H z‖^2 ≤
      (∑ χ:DirichletCharacter ℂ q,‖xca E ζ μ w χ H z‖^2)/(q.totient:ℝ):=by
  let F:=fun χ:DirichletCharacter ℂ q => xca E ζ μ w χ H z
  have hc:(Fintype.card (DirichletCharacter ℂ q):ℝ) = q.totient:=by
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  have hn : ‖∑ χ:DirichletCharacter ℂ q,χ (r⁻¹:(ZMod q)ˣ)*F χ‖ ≤ ∑ χ,‖F χ‖:=by
    simpa only [norm_mul,DirichletCharacter.unit_norm_eq_one,one_mul] using
      norm_sum_le univ (fun χ:DirichletCharacter ℂ q => χ (r⁻¹:(ZMod q)ˣ)*F χ)
  have hs:=sum_mul_sq_le_sq_mul_sq univ (fun _:DirichletCharacter ℂ q => (1:ℝ)) (fun χ => ‖F χ‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,hc] at hs
  have he:=(pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hs
  have hφ:(0:ℝ) < q.totient:=by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [xlQ,norm_div,Complex.norm_natCast,div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hφ)).mpr
  change _ ≤ ((∑ χ,‖F χ‖^2)/(q.totient:ℝ))*(q.totient:ℝ)^2
  convert! he using 1
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem xlE {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (w:ArithmeticFunction ℝ)
    {q:ℕ} (χ:DirichletCharacter ℂ q) {H:ℝ} (hH:0 < H) (a b:ℝ) :
    IntervalIntegrable (fun z => ‖xca E ζ μ w χ H z‖^2) volume a b:=by
  let f:ArithmeticFunction ℂ:=⟨fun n => (binLabel E ζ n-μ)*(w n:ℂ)*χ (n:ZMod q),by simp⟩
  exact xcm f hH a b
theorem xcI {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (w:ArithmeticFunction ℝ)
    {q:ℕ} (r:(ZMod q)ˣ) {H:ℝ} (hH:0 < H) (a b:ℝ) :
    IntervalIntegrable (fun z => ‖xao E ζ μ w r H z‖^2) volume a b:=by
  let f:ArithmeticFunction ℂ:=⟨fun n => if (n:ZMod q) = r then
    (binLabel E ζ n-μ)*(w n:ℂ) else 0,by split_ifs <;> simp⟩
  exact xcm f hH a b
theorem xlR {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (w:ArithmeticFunction ℝ)
    {q:ℕ} [NeZero q] (r:(ZMod q)ˣ) {H X:ℝ} (hH:0 < H) (hX:0 < X) :
    (1/X)*(∫ z in X..2*X,‖xao E ζ μ w r H z‖^2) ≤
      (1/(q.totient:ℝ))*∑ χ:DirichletCharacter ℂ q,
        (1/X)*(∫ z in X..2*X,‖xca E ζ μ w χ H z‖^2):=by
  have hφ:(0:ℝ) < q.totient:=by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hfi (χ:DirichletCharacter ℂ q):=xlE E ζ μ w χ hH X (2*X)
  have hsum:IntervalIntegrable (fun z =>
      (∑ χ:DirichletCharacter ℂ q,‖xca E ζ μ w χ H z‖^2)/(q.totient:ℝ))
      volume X (2*X):=by
    simpa only [Finset.sum_apply] using (IntervalIntegrable.sum univ (fun χ _ => hfi χ)).div_const (q.totient:ℝ)
  have he:=intervalIntegral.integral_mono (by linarith:X ≤ 2*X)
    (xcI E ζ μ w r hH X (2*X)) hsum
    (xlT E ζ μ w r H)
  have hh:=mul_le_mul_of_nonneg_left he (by positivity:0 ≤ 1/X)
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum (fun χ _ => hfi χ)] at hh
  convert! hh using 1
  rw [← mul_sum]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xbr (Q:Finset ℕ) (B v:ℝ) (x:Q → Bool):ℝ:=
  ∏ p:Q,if x p then (1+(p.val:ℝ)^(-v/B))/2 else 1
theorem xjM (Q:Finset ℕ)
    (r:ℝ) (y:Q → Bool) :
    (xap Q y:ℝ)^r = ∏ p:Q,if y p then (p.val:ℝ)^r else 1:=by
  unfold xap
  push_cast
  rw [← Real.finsetProd_rpow]
  · apply prod_congr rfl
    intro p _
    cases y p <;> simp
  · intro p _
    cases y p <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · norm_num
    · exact Nat.cast_nonneg _
theorem xgZ (Q:Finset ℕ)
    (B v:ℝ) (x:Q → Bool) :
    xaQ x (fun y => (xap Q y:ℝ)^(-v/B)) =
      xbr Q B v x:=by
  unfold xaQ
  simp_rw [xjM Q]
  rw [show xbB x = xaZ (fun p => xbv (x p)) from rfl,
    xhn (fun p => xbv (x p))
      (fun p b => if b then (p.val:ℝ)^(-v/B) else 1)]
  unfold xbr
  apply prod_congr rfl
  intro p _
  cases x p
  · simp [xbv]
  · simp [xbv,xaW]
    ring
theorem xiY (Q:Finset ℕ) (B v:ℝ) {n:ℕ} (hn:n ≠ 0) :
    xbr Q B v (fun p => decide (p.val ∣ n)) =
      xbU Q (fun p => (1+(p:ℝ)^(-v/B))/2) n:=by
  simp only [xbU,ArithmeticFunction.coe_mk,hn,ite_false,xbr,
    decide_eq_true_eq]
  exact prod_coe_sort Q (fun p => if p ∣ n then (1+(p:ℝ)^(-v/B))/2 else 1)
theorem xiZ {Q:Finset ℕ} (hQ : ∀ p ∈ Q,p.Prime)
    {B v:ℝ} (hB:0 ≤ B) (hv:0 ≤ v) (p:ℕ) (hp:p ∈ Q) :
    0 ≤ (1+(p:ℝ)^(-v/B))/2 ∧ (1+(p:ℝ)^(-v/B))/2 ≤ 1:=by
  have hpow:(p:ℝ)^(-v/B) ≤ 1:=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (hQ p hp).one_lt.le)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) hB)
  exact ⟨by positivity,by linarith⟩
theorem xha (Q:Finset ℕ)
    (B:ℝ) (V:Finset ℕ) (a:ℕ → ℝ) (x:Q → Bool) :
    xaQ x (fun y => ∑ v ∈ V,a v*(xap Q y:ℝ)^(-(v:ℝ)/B)) =
      ∑ v ∈ V,a v*xbr Q B v x:=by
  unfold xaQ
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← xgZ Q B v x]
  unfold xaQ
  simp only [mul_sum]
  apply sum_congr rfl
  intro y _
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
noncomputable def xak (Q:Finset ℕ) (F:(Q → Bool) → ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if n = 0 then 0 else F (fun p => decide (p.val ∣ n)),by simp⟩
@[simp] theorem xcf (Q:Finset ℕ) (F:(Q → Bool) → ℝ)
    {n:ℕ} (hn:n ≠ 0):xak Q F n = F (fun p => decide (p.val ∣ n)):=by
  simp [xak,hn]
theorem xjk (Q:Finset ℕ) (B:ℝ) (V:Finset ℕ) (a:ℕ → ℝ) (n:ℕ) :
    xak Q (fun x => ∑ v ∈ V,a v*xbr Q B v x) n =
      ∑ v ∈ V,a v*xbU Q (fun p => (1+(p:ℝ)^(-(v:ℝ)/B))/2) n:=by
  by_cases hn:n = 0
  · subst n
    simp
  · rw [xcf Q _ hn]
    apply sum_congr rfl
    intro v _
    rw [xiY Q B v hn]
theorem xlY
    {ι:Type*} [Fintype ι] (ζ:ι → ℂ) (hζ : ∀ i,‖ζ i‖ = 1)
    (μ:ℂ) (hμ : ‖μ‖ ≤ 1) (Q:Finset ℕ) (hQ : ∀ p ∈ Q,p.Prime)
    (F G:(Q → Bool) → ℝ) {H A:ℝ} (hH:1 ≤ H) (hA:0 < A)
    (scale:ℕ → ℝ) (hscale:Tendsto scale atTop atTop)
    {q:ℕ} [NeZero q] {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ n in atTop,∀ (E:ι → Finset ℕ) (r:(ZMod q)ˣ),
      (1/(A*scale n))*(∫ z in (A*scale n)..2*(A*scale n),
        ‖xao E ζ μ (xak Q F) r H z-
          xao E ζ μ (xak Q G) r H z‖^2) <
      24*(∑ x,xbq Q x*(F x-G x)^2)+ε:=by
  have hh:=xjt Q hQ (fun x => 4*(F x-G x)^2)
    hH hA scale hscale hε
  filter_upwards [hh] with n hn
  intro E r
  let f:ArithmeticFunction ℂ:=⟨fun k => if (k:ZMod q) = r then
    (binLabel E ζ k-μ)*((xak Q F k:ℂ)-(xak Q G k:ℂ)) else 0,
    by split_ifs <;> simp⟩
  have hf k : ‖f k‖^2 ≤ 4*(F (fun p => decide (p.val ∣ k))-G (fun p => decide (p.val ∣ k)))^2:=by
    by_cases hk:k = 0
    · subst k
      rw [ArithmeticFunction.map_zero,norm_zero,zero_pow (by decide:2 ≠ 0)]
      positivity
    by_cases hr:(k:ZMod q) = r
    · simp only [f,ArithmeticFunction.coe_mk,hr,ite_true,xcf Q _ hk,
        ← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
      have hc:=pow_le_pow_left₀ (norm_nonneg _) (xcP E ζ hζ μ hμ k) 2
      exact mul_le_mul_of_nonneg_right (by norm_num at hc ⊢; exact hc) (sq_nonneg _)
    · have hz:f k = 0:=by simp [f,hr]
      rw [hz,norm_zero,zero_pow (by decide:2 ≠ 0)]
      positivity
  have hshort z:xaR f H z =
      xao E ζ μ (xak Q F) r H z-
        xao E ζ μ (xak Q G) r H z:=by
    unfold xaR xao
    rw [← sub_div,← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro k _
    simp only [f,ArithmeticFunction.coe_mk]
    split_ifs <;> ring
  have he:=hn f hf
  simp only [hshort] at he
  have hid:(∑ x,xbq Q x*(4*(F x-G x)^2)) =
      4*∑ x,xbq Q x*(F x-G x)^2:=by rw [mul_sum]; congr 1; ext x; ring
  rw [hid] at he
  convert! he using 1
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem xii {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (w:ArithmeticFunction ℝ)
    {q:ℕ} (r:(ZMod q)ˣ) (H:ℝ) :
    Measurable (xao E ζ μ w r H):=by
  let f:ArithmeticFunction ℂ:=⟨fun n => if (n:ZMod q) = r then
    (binLabel E ζ n-μ)*(w n:ℂ) else 0,by split_ifs <;> simp⟩
  exact xer f H
theorem xlW {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (Q:Finset ℕ)
    (B:ℝ) (V:Finset ℕ) (a:ℕ → ℝ) {q:ℕ} (r:(ZMod q)ˣ) (H z:ℝ) :
    xao E ζ μ
      (xak Q (fun x => ∑ v ∈ V,a v*xbr Q B v x)) r H z =
    ∑ v ∈ V,(a v:ℂ)*xao E ζ μ
      (xbU Q (fun p => (1+(p:ℝ)^(-(v:ℝ)/B))/2)) r H z:=by
  unfold xao
  simp only [xjk,Complex.ofReal_sum,Complex.ofReal_mul,← mul_div_assoc]
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  by_cases hk:(k:ZMod q) = r
  · simp only [hk,ite_true]
    apply sum_congr rfl
    intro v _
    ring
  · simp [hk]
theorem xhs {ι:Type*} (V:Finset ι) (a:ι → ℂ)
    (g:ι → ℝ → ℂ) {X:ℝ} (hX:0 < X)
    (hg : ∀ v ∈ V,IntervalIntegrable (fun z => ‖g v z‖^2) volume X (2*X))
    (hgm : ∀ v ∈ V,AEStronglyMeasurable (g v) (volume.restrict (Set.uIoc X (2*X)))) :
    (1/X)*(∫ z in X..2*X,‖∑ v ∈ V,a v*g v z‖^2) ≤
      (∑ v ∈ V,‖a v‖^2)*∑ v ∈ V,(1/X)*(∫ z in X..2*X,‖g v z‖^2):=by
  have hK:0 ≤ ∑ v ∈ V,‖a v‖^2:=sum_nonneg (fun _ _ => sq_nonneg _)
  have hb z : ‖∑ v ∈ V,a v*g v z‖^2 ≤
      (∑ v ∈ V,‖a v‖^2)*(∑ v ∈ V,‖g v z‖^2):=by
    have hn : ‖∑ v ∈ V,a v*g v z‖ ≤ ∑ v ∈ V,‖a v‖*‖g v z‖:=by
      simpa only [norm_mul] using norm_sum_le V (fun v => a v*g v z)
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
      (sum_mul_sq_le_sq_mul_sq V (fun v => ‖a v‖) (fun v => ‖g v z‖))
  have hi:IntervalIntegrable (fun z => (∑ v ∈ V,‖a v‖^2)*∑ v ∈ V,‖g v z‖^2)
      volume X (2*X):=by
    simpa only [Finset.sum_apply] using (IntervalIntegrable.sum V hg).const_mul (∑ v ∈ V,‖a v‖^2)
  have hs:IntervalIntegrable (fun z => ‖∑ v ∈ V,a v*g v z‖^2) volume X (2*X):=by
    apply hi.mono_fun'
    · convert! ((Finset.aestronglyMeasurable_sum V (fun v hv => (hgm v hv).const_mul (a v))).norm.pow 2) using 1
      ext z
      simp only [Pi.pow_apply,Finset.sum_apply]
    · exact Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs,abs_pow,abs_norm] using hb z)
  have he:=intervalIntegral.integral_mono (by linarith:X ≤ 2*X) hs hi hb
  have hh:=mul_le_mul_of_nonneg_left he (by positivity:0 ≤ 1/X)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum hg] at hh
  simpa only [mul_sum,mul_assoc,mul_left_comm (1/X)] using hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical
theorem xlU {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (u v:ArithmeticFunction ℝ)
    {q:ℕ} (r:(ZMod q)ˣ) (H z:ℝ) :
    xao E ζ μ u r H z-xao E ζ μ v r H z =
      xao E ζ μ (u-v) r H z:=by
  unfold xao
  rw [← sub_div,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro n _
  simp only [sub_eq_add_neg,ArithmeticFunction.add_apply,ArithmeticFunction.neg_apply,Complex.ofReal_add,Complex.ofReal_neg]
  split_ifs <;> ring
theorem xlS {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (u v:ArithmeticFunction ℝ)
    {q:ℕ} (r:(ZMod q)ˣ) {H X:ℝ} (hH:0 < H) (hX:0 < X) :
    (1/X)*(∫ z in X..2*X,‖xao E ζ μ u r H z‖^2) ≤
      2*((1/X)*(∫ z in X..2*X,
        ‖xao E ζ μ u r H z-xao E ζ μ v r H z‖^2))+
      2*((1/X)*(∫ z in X..2*X,‖xao E ζ μ v r H z‖^2)):=by
  have hdiff:IntervalIntegrable (fun z =>
      ‖xao E ζ μ u r H z-xao E ζ μ v r H z‖^2)
      volume X (2*X):=by
    simp_rw [xlU]
    exact xcI E ζ μ (u-v) r hH _ _
  have hv:=xcI E ζ μ v r hH X (2*X)
  have hu:=xcI E ζ μ u r hH X (2*X)
  have hp z : ‖xao E ζ μ u r H z‖^2 ≤
      2*‖xao E ζ μ u r H z-xao E ζ μ v r H z‖^2+
      2*‖xao E ζ μ v r H z‖^2:=by
    let a:=xao E ζ μ u r H z
    let b:=xao E ζ μ v r H z
    have hh : ‖a‖ ≤ ‖a-b‖+‖b‖:=by simpa only [sub_add_cancel] using norm_add_le (a-b) b
    have hs:=pow_le_pow_left₀ (norm_nonneg _) hh 2
    nlinarith [sq_nonneg (‖a-b‖-‖b‖)]
  have he:=intervalIntegral.integral_mono (by linarith:X ≤ 2*X) hu
    ((hdiff.const_mul 2).add (hv.const_mul 2)) hp
  rw [intervalIntegral.integral_add (hdiff.const_mul 2) (hv.const_mul 2),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  convert! mul_le_mul_of_nonneg_left he (by positivity:0 ≤ 1/X) using 1
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xel {a b:ℝ} (hab:a ≤ b) (x:ℝ) :
    (if x ∈ Set.Ioc a b then (1:ℝ) else 0) =
      (if x ≤ b then 1 else 0)-(if x ≤ a then 1 else 0):=by
  by_cases ha:x ≤ a
  · have hb:x ≤ b:=ha.trans hab
    simp [Set.mem_Ioc,ha,hb,not_lt_of_ge ha]
  · have ha' : a < x:=lt_of_not_ge ha
    by_cases hb:x ≤ b <;> simp [Set.mem_Ioc,ha,ha',hb]
theorem xlN (a δ x:ℝ) (hδ:0 ≤ δ) (k:ℕ) :
    (∑ r ∈ range k,if x ∈ Set.Ioc (a+r*δ) (a+(r+1)*δ) then (1:ℝ) else 0) =
      if x ∈ Set.Ioc a (a+k*δ) then 1 else 0:=by
  have he (r:ℕ):(if x ∈ Set.Ioc (a+r*δ) (a+(r+1)*δ) then (1:ℝ) else 0) =
      (if x ≤ a+(r+1)*δ then 1 else 0)-(if x ≤ a+r*δ then 1 else 0):=
    xel (by linarith) x
  simp_rw [he]
  have hs:=sum_range_sub (fun r:ℕ => if x ≤ a+(r:ℝ)*δ then (1:ℝ) else 0) k
  simp only [Nat.cast_add,Nat.cast_one] at hs
  rw [hs]
  simp only [Nat.cast_zero,zero_mul,add_zero]
  exact (xel (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg k) hδ)) x).symm
theorem xdN {m k:ℕ} (hm:0 < m) (hk:0 < k) :
    (k:ℝ)*xac (m*k) = xac m:=by
  unfold xac
  rw [Nat.cast_mul]
  have hm0:(m:ℝ) ≠ 0:=by exact_mod_cast hm.ne'
  have hk0:(k:ℝ) ≠ 0:=by exact_mod_cast hk.ne'
  field_simp
theorem xef {m k:ℕ} (hm:0 < m) (hk:0 < k)
    (d:Fin m) (r:Fin k) :
    xbV m k (d,r) = xah m d+(r.val:ℝ)*xac (m*k):=by
  have he:=xdN hm hk
  change 1/2+((r.val+k*d.val:ℕ):ℝ)*xac (m*k) =
    1/2+(d.val:ℝ)*xac m+(r.val:ℝ)*xac (m*k)
  push_cast
  rw [← he]
  ring
theorem xhH {m k:ℕ} (hm:0 < m) (hk:0 < k)
    (d:Fin m) (r:Fin k) :
    xbW m k (d,r) = xah m d+((r.val:ℝ)+1)*xac (m*k):=by
  have hw:=xhI m k (d,r)
  rw [xef hm hk] at hw
  linarith
theorem xhE {m k:ℕ} (hm:0 < m) (hk:0 < k)
    (d:Fin m) (x:ℝ) :
    (∑ r:Fin k,if x ∈ Set.Ioc (xbV m k (d,r)) (xbW m k (d,r))
      then (1:ℝ) else 0) =
      if x ∈ Set.Ioc (xah m d) (xaI m d) then 1 else 0:=by
  simp_rw [xef hm hk,xhH hm hk]
  rw [Fin.sum_univ_eq_sum_range (fun r:ℕ =>
    if x ∈ Set.Ioc (xah m d+(r:ℝ)*xac (m*k))
      (xah m d+((r:ℝ)+1)*xac (m*k)) then (1:ℝ) else 0)]
  have he:=xlN (xah m d) (xac (m*k)) x
    (xaM (Nat.mul_pos hm hk)).le k
  rw [xdN hm hk] at he
  have hu:xah m d+xac m = xaI m d:=by
    unfold xaI xah
    ring
  rw [hu] at he
  exact he
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xhv {A:Type*} [Fintype A]
    (w f:A → ℝ) (hw : ∀ a,0 ≤ w a) (hs : ∑ a,w a = 1) :
    (∑ a,w a*f a)^2 ≤ ∑ a,w a*(f a)^2:=by
  have hh:=sum_sq_le_sum_mul_sum_of_sq_le_mul (univ:Finset A)
    (f:=w) (g:=fun a => w a*(f a)^2) (r:=fun a => w a*f a)
    (fun a _ => hw a) (fun a _ => mul_nonneg (hw a) (sq_nonneg (f a)))
    (fun a _ => by ring_nf; exact le_rfl)
  simpa only [hs,one_mul] using hh
theorem xhe {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x:ι → Bool) (f:(ι → Bool) → ℝ) :
    (xaQ x f)^2 ≤ xaQ x (fun y => (f y)^2):=
  xhv (xbB x) f
    (xdn x) (xdV x)
theorem xhf {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x:ι → Bool) (f g:(ι → Bool) → ℝ) :
    xaQ x f-xaQ x g = xaQ x (fun y => f y-g y):=by
  simp only [xaQ,mul_sub,sum_sub_distrib]
theorem xhd {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι → ℝ) (hq : ∀ i,0 ≤ q i ∧ q i ≤ 1) (f g:(ι → Bool) → ℝ) :
    (∑ x,xaH q x*(xaQ x f-xaQ x g)^2) ≤
      ∑ y,xaH (fun i => q i/2) y*(f y-g y)^2:=by
  simp_rw [xhf]
  calc
    _ ≤ ∑ x,xaH q x*xaQ x (fun y => (f y-g y)^2):=
      sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
        (xhe x _) (xdI q hq x))
    _ = _:=xhb q _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xcK {m:ℕ} (d:Fin m) (s:ℝ):ℝ:=
  if s ∈ Set.Ioc (xah m d) (xaI m d) then 1/xac m else 0
theorem xiS {m B:ℕ} (hm:0 < m) (hB:0 < B)
    (d:Fin m) (x:xaa B → Bool) :
    xai m B d x = xaQ x (fun y =>
      xcK d (Real.log (xap (xaa B) y)/B)):=by
  have hk:=xdL hm hB
  unfold xai xcr xcB xcA
  simp_rw [xih B _ _ (xhF hm hk)]
  rw [sum_comm]
  unfold xaQ
  rw [sum_div]
  apply sum_congr rfl
  intro y _
  have he:=xhE hm hk d
    (Real.log (xap (xaa B) y)/B)
  have hs:(∑ r:Fin (xaX m B),
      if Real.log (xap (xaa B) y)/B ∈
        Set.Ioc (xbV m (xaX m B) (d,r))
          (xbW m (xaX m B) (d,r))
      then xbB x y else 0) = xbB x y*
      (∑ r:Fin (xaX m B),
        if Real.log (xap (xaa B) y)/B ∈
          Set.Ioc (xbV m (xaX m B) (d,r))
            (xbW m (xaX m B) (d,r)) then (1:ℝ) else 0):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    split_ifs <;> simp
  rw [hs,he]
  unfold xcK
  split_ifs <;> simp_all only [ite_true,ite_false,mul_one,mul_zero,zero_mul,div_eq_mul_inv,one_mul]
theorem xiR {m B:ℕ} (hm:0 < m) (hB:0 < B)
    (d:Fin m) (q:ℝ → ℝ) :
    (∑ x,xbq (xaa B) x*
      (xai m B d x-xaQ x (fun y =>
        q (Real.log (xap (xaa B) y)/B)))^2) ≤
      ∑ y,xaH (fun p:xaa B => 1/(2*(p.val:ℝ))) y*
        (xcK d (Real.log (xap (xaa B) y)/B)-
          q (Real.log (xap (xaa B) y)/B))^2:=by
  simp_rw [xiS hm hB]
  have hq : ∀ p:xaa B,0 ≤ 1/(p.val:ℝ) ∧ 1/(p.val:ℝ) ≤ 1:=by
    intro p
    have hp:=(xbz B p.val p.property).two_le
    constructor
    · positivity
    · exact (div_le_one (by exact_mod_cast (show 0 < p.val by omega))).mpr (by exact_mod_cast (show 1 ≤ p.val by omega))
  convert! xhd (fun p:xaa B => 1/(p.val:ℝ)) hq
    (fun y => xcK d (Real.log (xap (xaa B) y)/B))
    (fun y => q (Real.log (xap (xaa B) y)/B)) using 1
  · congr 1
    funext y
    congr 1
    unfold xaH
    congr 1
    funext p
    congr 1
    ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
open scoped Topology
noncomputable def xba (a b δ t:ℝ):ℝ:=
  xbf (Real.exp (-(b+δ))) (Real.exp (-b)) t -
    xbf (Real.exp (-a)) (Real.exp (-(a-δ))) t
theorem xia (a b:ℝ) {δ:ℝ} (hδ:0 < δ) :
    Continuous (xba a b δ):=by
  exact ((xdH (Real.exp_lt_exp.mpr (by linarith : -(b+δ) < -b))).continuous).sub
    ((xdH (Real.exp_lt_exp.mpr (by linarith : -a < -(a-δ)))).continuous)
theorem xib {a b δ s:ℝ} (hδ:0 < δ)
    (hs:s ∈ Set.Ioc a b):xba a b δ (Real.exp (-s)) = 1:=by
  unfold xba
  rw [xdf (Real.exp_lt_exp.mpr (by linarith : -(b+δ) < -b))
    (Real.exp_le_exp.mpr (by linarith [hs.2])),
    xdg (Real.exp_lt_exp.mpr (by linarith : -a < -(a-δ)))
    (Real.exp_le_exp.mpr (by linarith [hs.1]))]
  ring
theorem xic {a b δ s:ℝ} (hab:a ≤ b) (hδ:0 < δ)
    (hs:s ≤ a-δ):xba a b δ (Real.exp (-s)) = 0:=by
  unfold xba
  rw [xdf (Real.exp_lt_exp.mpr (by linarith : -(b+δ) < -b))
    (Real.exp_le_exp.mpr (by linarith)),
    xdf (Real.exp_lt_exp.mpr (by linarith : -a < -(a-δ)))
    (Real.exp_le_exp.mpr (by linarith))]
  ring
theorem xid {a b δ s:ℝ} (hab:a ≤ b) (hδ:0 < δ)
    (hs:b+δ ≤ s):xba a b δ (Real.exp (-s)) = 0:=by
  unfold xba
  rw [xdg (Real.exp_lt_exp.mpr (by linarith : -(b+δ) < -b))
    (Real.exp_le_exp.mpr (by linarith)),
    xdg (Real.exp_lt_exp.mpr (by linarith : -a < -(a-δ)))
    (Real.exp_le_exp.mpr (by linarith))]
  ring
theorem xhZ (a b t:ℝ) {δ:ℝ} (hδ:0 < δ) :
    |xba a b δ t| ≤ 1:=by
  have h₁:=xdG (Real.exp_lt_exp.mpr (by linarith : -(b+δ) < -b)) t
  have h₂:=xdG (Real.exp_lt_exp.mpr (by linarith : -a < -(a-δ))) t
  exact abs_le.mpr ⟨by dsimp [xba]; linarith,
    by dsimp [xba]; linarith⟩
theorem xie {a b δ:ℝ} (hab:a ≤ b) (hδ:0 < δ) (s:ℝ) :
    ((if s ∈ Set.Ioc a b then (1:ℝ) else 0)-xba a b δ (Real.exp (-s)))^2 ≤
      (if s ∈ Set.Ioc (a-δ) a then (1:ℝ) else 0) +
        (if s ∈ Set.Ioc b (b+δ) then (1:ℝ) else 0):=by
  have ha:=xhZ a b (Real.exp (-s)) hδ
  have hsq:(xba a b δ (Real.exp (-s)))^2 ≤ 1:=by
    rcases abs_le.mp ha with ⟨hl,hu⟩
    nlinarith [sq_nonneg (xba a b δ (Real.exp (-s)))]
  by_cases hi:s ∈ Set.Ioc a b
  · rw [if_pos hi,xib hδ hi]
    simp only [sub_self,zero_pow (by decide:(2:ℕ) ≠ 0)]
    positivity
  · rw [if_neg hi]
    by_cases hl:s ≤ a-δ
    · rw [xic hab hδ hl]
      simp only [sub_self,zero_pow (by decide:(2:ℕ) ≠ 0)]
      positivity
    · by_cases hr:b+δ ≤ s
      · rw [xid hab hδ hr]
        simp only [sub_self,zero_pow (by decide:(2:ℕ) ≠ 0)]
        positivity
      · have hb:s ∈ Set.Ioc (a-δ) a ∨ s ∈ Set.Ioc b (b+δ):=by
          simp only [Set.mem_Ioc] at *
          by_cases hs:s ≤ a
          · exact Or.inl ⟨lt_of_not_ge hl,hs⟩
          · exact Or.inr ⟨lt_of_not_ge (fun h => hi ⟨lt_of_not_ge hs,h⟩),le_of_lt (lt_of_not_ge hr)⟩
        rcases hb with hb | hb
        · rw [if_pos hb]
          split_ifs <;> nlinarith
        · rw [if_pos hb]
          split_ifs <;> nlinarith
theorem xhR (f:ℝ → ℝ) (hf:ContinuousOn f (Set.Icc 0 1))
    {ε:ℝ} (hε:0 < ε) :
    ∃ P:Polynomial ℝ,∀ t ∈ Set.Icc (0:ℝ) 1,|P.eval t-f t| < ε:=by
  let K:=Set.Icc (0:ℝ) 1
  have:CompactSpace K:=isCompact_iff_compactSpace.mp (isCompact_Icc:IsCompact K)
  let F:C(K,ℝ):=⟨fun x => f x,hf.domRestrict⟩
  obtain ⟨g,hg⟩:=ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (polynomialFunctions K) (polynomialFunctions_separatesPoints K) F F.continuous ε hε
  have hp:(g:C(K,ℝ)) ∈ Set.range (Polynomial.toContinuousMapOnAlgHom K):=by
    rw [← polynomialFunctions_coe]
    exact g.property
  obtain ⟨P,hP⟩:=hp
  refine ⟨P,fun t ht => ?_⟩
  have hh:=hg ⟨t,ht⟩
  rw [← hP] at hh
  change ‖P.eval t-f t‖ < ε at hh
  simpa only [Real.norm_eq_abs] using hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xiI (P:Polynomial ℝ) {r:ℝ} (hr:0 < r) (B:ℝ) :
    P.eval (Real.exp (-(Real.log r/B))) =
      ∑ v ∈ range (P.natDegree+1),P.coeff v*r^(-(v:ℝ)/B):=by
  rw [Polynomial.eval_eq_sum_range]
  apply sum_congr rfl
  intro v _
  rw [← Real.exp_nat_mul,Real.rpow_def_of_pos hr]
  congr 2
  ring
theorem xhc (Q:Finset ℕ) (hQ : ∀ p ∈ Q,p.Prime)
    (P:Polynomial ℝ) (B:ℝ) (x:Q → Bool) :
    xaQ x (fun y =>
      P.eval (Real.exp (-(Real.log (xap Q y)/B)))) =
      ∑ v ∈ range (P.natDegree+1),P.coeff v*xbr Q B v x:=by
  have he (y:Q → Bool):=xiI P
    (by exact_mod_cast xeD Q hQ y:(0:ℝ) < (xap Q y:ℝ)) B
  simp_rw [he]
  exact xha Q B _ _ x
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xiJ {a b δ η D:ℝ}
    (hab:a ≤ b) (hδ:0 < δ)
    (P:Polynomial ℝ)
    (hP : ∀ t ∈ Set.Icc (0:ℝ) 1,|P.eval t-xba a b δ t/D| ≤ η)
    {s:ℝ} (hs:0 ≤ s) :
    ((if s ∈ Set.Ioc a b then (1:ℝ)/D else 0)-P.eval (Real.exp (-s)))^2 ≤
      2/D^2*((if s ∈ Set.Ioc (a-δ) a then (1:ℝ) else 0)+
        (if s ∈ Set.Ioc b (b+δ) then (1:ℝ) else 0))+2*η^2:=by
  let r:=xba a b δ (Real.exp (-s))
  let t:=if s ∈ Set.Ioc a b then (1:ℝ) else 0
  have he:=xie hab hδ s
  change (t-r)^2 ≤ _ at he
  have hp:=hP (Real.exp (-s)) ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩
  have hp' : (r/D-P.eval (Real.exp (-s)))^2 ≤ η^2:=by
    rcases abs_le.mp hp with ⟨hl,hu⟩
    change -η ≤ P.eval (Real.exp (-s))-r/D at hl
    change P.eval (Real.exp (-s))-r/D ≤ η at hu
    nlinarith [sq_nonneg (P.eval (Real.exp (-s))-r/D)]
  have he':=div_le_div_of_nonneg_right he (sq_nonneg D)
  have hsplit:(t/D-P.eval (Real.exp (-s)))^2 ≤
      2*((t-r)/D)^2+2*(r/D-P.eval (Real.exp (-s)))^2:=by
    rw [sub_div]
    nlinarith [sq_nonneg ((t/D-r/D)-(r/D-P.eval (Real.exp (-s))))]
  have ht:(if s ∈ Set.Ioc a b then (1:ℝ)/D else 0) = t/D:=by
    dsimp [t]
    split_ifs <;> simp
  rw [ht]
  rw [div_pow] at hsplit
  calc
    _ ≤ 2*(((if s ∈ Set.Ioc (a-δ) a then (1:ℝ) else 0)+
        (if s ∈ Set.Ioc b (b+δ) then (1:ℝ) else 0))/D^2)+2*η^2:=
      hsplit.trans (add_le_add (mul_le_mul_of_nonneg_left he' (by norm_num))
        (mul_le_mul_of_nonneg_left hp' (by norm_num)))
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xiX
    (hSD:PublishedInputs.xaA)
    (hSW:PublishedInputs.xaC)
    (hM:PublishedInputs.xaf)
    (hMP:PublishedInputs.xag) :
    ∃ M C:ℝ,0 ≤ M ∧ 0 < C ∧ ∀ᶠ B:ℕ in atTop,
      ∀ a b:ℝ,1/4 ≤ a → a ≤ b → b ≤ 16/5 →
      (∑ y:xaa B → Bool,
        if Real.log (xap (xaa B) y)/B ∈ Set.Ioc a b then
          xaH (fun p:xaa B => 1/(2*(p.val:ℝ))) y else 0) ≤
        M*(b-a)+C*(B:ℝ)^(-(80:ℝ)):=by
  obtain ⟨M,C,hM0,hC,hb⟩:=xjm hSD hSW hM hMP (Or.inr rfl)
  refine ⟨M,C,hM0,hC,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with B hb hB
  intro a b ha hab hb'
  have hq:((1:ℕ):ℝ) ≤ (B:ℝ)^(100:ℝ):=by
    simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast hB:(1:ℝ) ≤ (B:ℝ)) (by norm_num:(0:ℝ) ≤ 100)
  have hh:=hb a b ha hab hb' 1 hq 1
  have hr (n:ℕ):(n:ZMod 1) = ((1:(ZMod 1)ˣ):ZMod 1):=Subsingleton.elim _ _
  simpa only [hr,and_true,Nat.totient_one,Nat.cast_one,div_one,div_div] using hh
theorem xfO {m B:ℕ} (hm:0 < m) (hB:0 < B)
    (d:Fin m) {δ η M C:ℝ} (hδ:0 < δ) (hδsmall:δ ≤ 1/8)
    (P:Polynomial ℝ)
    (hP : ∀ t ∈ Set.Icc (0:ℝ) 1,
      |P.eval t-xba (xah m d) (xaI m d) δ t/xac m| ≤ η)
    (hbound : ∀ a b:ℝ,1/4 ≤ a → a ≤ b → b ≤ 16/5 →
      (∑ y:xaa B → Bool,
        if Real.log (xap (xaa B) y)/B ∈ Set.Ioc a b then
          xaH (fun p:xaa B => 1/(2*(p.val:ℝ))) y else 0) ≤
        M*(b-a)+C*(B:ℝ)^(-(80:ℝ))) :
    (∑ x,xbq (xaa B) x*
      (xai m B d x-
        ∑ v ∈ range (P.natDegree+1),P.coeff v*xbr (xaa B) B v x)^2) ≤
      4*M*δ/(xac m)^2+4*C/(xac m)^2*(B:ℝ)^(-(80:ℝ))+2*η^2:=by
  let a:=xah m d
  let b:=xaI m d
  let D:=xac m
  let w:=xaH (fun p:xaa B => 1/(2*(p.val:ℝ)))
  let s:=fun y:xaa B → Bool => Real.log (xap (xaa B) y)/B
  have hD:0 < D:=xaM hm
  have hab:a ≤ b:=by have he:=xcb m d; dsimp [a,b]; linarith
  have ha:1/2 ≤ a:=xfI m d
  have hb:b ≤ 3:=xfK hm d
  have hw (y:xaa B → Bool):0 ≤ w y:=by
    apply xdI
    intro p
    have hp:(1:ℝ) ≤ p.val:=by exact_mod_cast (xbz B p.val p.property).one_lt.le
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  have he₁:=hbound (a-δ) a (by linarith) (by linarith) (by linarith)
  have he₂:=hbound b (b+δ) (by linarith) (by linarith) (by linarith)
  have hi:=xiR hm hB d (fun s => P.eval (Real.exp (-s)))
  simp_rw [xhc (xaa B) (xbz B)] at hi
  refine hi.trans ?_
  calc
    _ ≤ ∑ y,w y*(2/D^2*((if s y ∈ Set.Ioc (a-δ) a then (1:ℝ) else 0)+
        (if s y ∈ Set.Ioc b (b+δ) then (1:ℝ) else 0))+2*η^2):=by
      apply sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (hw y)
      exact xiJ hab hδ P hP
        (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    _ = 2/D^2*((∑ y,if s y ∈ Set.Ioc (a-δ) a then w y else 0)+
        (∑ y,if s y ∈ Set.Ioc b (b+δ) then w y else 0))+2*η^2:=by
      simp only [mul_add,sum_add_distrib,← sum_mul,
        show ∑ y,w y = 1 from xfy _,one_mul]
      congr 1
      congr 1 <;> {rw [mul_sum]; apply sum_congr rfl; intro y _; split_ifs <;> ring}
    _ ≤ 2/D^2*((M*δ+C*(B:ℝ)^(-(80:ℝ)))+
        (M*δ+C*(B:ℝ)^(-(80:ℝ))))+2*η^2:=by
      apply add_le_add _ le_rfl
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add
      · simpa only [sub_sub_cancel] using he₁
      · simpa only [add_sub_cancel_left] using he₂
    _ = _:=by dsimp [D]; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xiT
    (hSD:PublishedInputs.xaA)
    (hSW:PublishedInputs.xaC)
    (hM:PublishedInputs.xaf)
    (hMP:PublishedInputs.xag)
    {m:ℕ} (hm:0 < m) (d:Fin m) {ε:ℝ} (hε:0 < ε) :
    ∃ P:Polynomial ℝ,∀ᶠ B:ℕ in atTop,
      (∑ x,xbq (xaa B) x*
        (xai m B d x-
          ∑ v ∈ range (P.natDegree+1),P.coeff v*xbr (xaa B) B v x)^2) < ε:=by
  obtain ⟨M,C,hM0,hC,hb⟩:=xiX hSD hSW hM hMP
  let D:=xac m
  have hD:0 < D:=xaM hm
  let δ:=min (1/8:ℝ) (ε*D^2/(16*(M+1)))
  let η:=min (1:ℝ) (ε/8)
  have hδ:0 < δ:=lt_min (by norm_num) (by positivity)
  have hδsmall:δ ≤ 1/8:=min_le_left _ _
  have hη:0 < η:=lt_min (by norm_num) (by positivity)
  have hηsmall:2*η^2 ≤ ε/4:=by
    have h₁:η ≤ 1:=min_le_left _ _
    have h₂:η ≤ ε/8:=min_le_right _ _
    nlinarith
  have hδsmall' : 4*M*δ/D^2 ≤ ε/4:=by
    have h₁:δ ≤ ε*D^2/(16*(M+1)):=min_le_right _ _
    have h₂:=(le_div_iff₀ (by positivity:0 < 16*(M+1))).mp h₁
    apply (div_le_iff₀ (by positivity:0 < D^2)).mpr
    nlinarith
  obtain ⟨P,hP⟩:=xhR
    (fun t => xba (xah m d) (xaI m d) δ t/D)
    (((xia _ _ hδ).div_const D).continuousOn) hη
  have ht:Tendsto (fun B:ℕ => 4*C/D^2*(B:ℝ)^(-(80:ℝ))) atTop (𝓝 0):=by
    simpa only [mul_zero,Function.comp_def] using
      (((tendsto_rpow_neg_atTop (by norm_num:(0:ℝ) < 80)).comp
        tendsto_natCast_atTop_atTop).const_mul (4*C/D^2))
  refine ⟨P,?_⟩
  filter_upwards [hb,ht.eventually (eventually_lt_nhds (by positivity:(0:ℝ) < ε/4)),
    eventually_gt_atTop 0] with B hb htail hB
  have he:=xfO hm hB d hδ hδsmall P
    (fun t ht => (hP t ht).le) hb
  change _ ≤ 4*M*δ/D^2+4*C/D^2*(B:ℝ)^(-(80:ℝ))+2*η^2 at he
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xlp {R:Type*} [AddCommMonoid R]
    (f:ℕ → R) (a b d:ℕ) (hd:0 < d) :
    (∑ n ∈ Ioc a b,if d ∣ n then f n else 0) =
      ∑ k ∈ Ioc (a/d) (b/d),f (d*k):=by
  rw [← sum_filter]
  have hsets:(Ioc (a/d) (b/d)).image (fun k => d*k) = (Ioc a b).filter (fun n => d ∣ n):=by
    ext n
    simp only [mem_image,mem_Ioc,mem_filter]
    constructor
    · rintro ⟨k,⟨hk,hkb⟩,rfl⟩
      constructor
      · constructor
        · have h:=(Nat.div_lt_iff_lt_mul hd).mp hk
          simpa only [Nat.mul_comm] using h
        · exact (Nat.mul_le_mul_left d hkb).trans (Nat.mul_div_le b d)
      · exact dvd_mul_right d k
    · rintro ⟨⟨han,hnb⟩,hdn⟩
      refine ⟨n/d,⟨?_,Nat.div_le_div_right hnb⟩,Nat.mul_div_cancel' hdn⟩
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      simpa only [Nat.mul_comm,Nat.mul_div_cancel' hdn] using han
  rw [← hsets,sum_image]
  intro a _ b _ hab
  exact Nat.eq_of_mul_eq_mul_left hd hab
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xat {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (w:ArithmeticFunction ℝ)
    {q:ℕ} (r:ZMod q) (H z:ℝ):ℂ:=
  (∑ n ∈ Ioc ⌊z⌋₊ ⌊z+H⌋₊,if (n:ZMod q) = r then
    (binLabel E ζ n-μ)*(w n:ℂ) else 0)/(H:ℂ)
theorem xjI {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (w:ArithmeticFunction ℝ)
    {q:ℕ} (r:(ZMod q)ˣ) (H z:ℝ) :
    xat E ζ μ w (r:ZMod q) H z = xao E ζ μ w r H z:=rfl
theorem xio {d e a n:ℕ} (hd:d ≠ 0) :
    (n:ZMod (d*e)) = ((d*a:ℕ):ZMod (d*e)) ↔
      d ∣ n ∧ (n/d:ℕ) ≡ a [MOD e]:=by
  rw [ZMod.natCast_eq_natCast_iff]
  constructor
  · intro h
    have hm:=h.of_dvd (dvd_mul_right d e)
    have hdn:d ∣ n:=(hm.dvd_iff (dvd_refl d)).mpr (dvd_mul_right d a)
    refine ⟨hdn,?_⟩
    have hh:d*(n/d) ≡ d*a [MOD d*e]:=by simpa only [Nat.mul_div_cancel' hdn] using h
    exact hh.mul_left_cancel' hd
  · rintro ⟨hdn,h⟩
    have hh:=h.mul_left' d
    simpa only [Nat.mul_div_cancel' hdn] using hh
theorem xlr {R:Type*} [AddCommMonoid R]
    (f:ℕ → R) (l u d e a:ℕ) (hd:0 < d) :
    (∑ n ∈ Ioc l u,if (n:ZMod (d*e)) = ((d*a:ℕ):ZMod (d*e)) then f n else 0) =
      ∑ k ∈ Ioc (l/d) (u/d),if (k:ZMod e) = (a:ZMod e) then f (d*k) else 0:=by
  have he (n:ℕ):(if (n:ZMod (d*e)) = ((d*a:ℕ):ZMod (d*e)) then f n else 0) =
      if d ∣ n then (if (n/d:ℕ) ≡ a [MOD e] then f n else 0) else 0:=by
    simp only [xio hd.ne']
    split_ifs <;> simp_all
  simp_rw [he]
  rw [xlp (fun n => if (n/d:ℕ) ≡ a [MOD e] then f n else 0) l u d hd]
  apply sum_congr rfl
  intro k _
  simp only [Nat.mul_div_cancel_left k hd,ZMod.natCast_eq_natCast_iff]
theorem xjD {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ)
    (w v:ArithmeticFunction ℝ) (c:ℝ)
    {d:ℕ} (hd:0 < d) (e a:ℕ)
    (hweight : ∀ k,w (d*k) = c*v k)
    (hbin : ∀ k,binLabel E ζ (d*k) = binLabel E ζ k)
    {H:ℝ} (hH:0 < H) (z:ℝ) :
    xat E ζ μ w ((d*a:ℕ):ZMod (d*e)) H z =
      (c:ℂ)/(d:ℂ)*
        xat E ζ μ v
          (a:ZMod e) (H/d) (z/d):=by
  have hdC:(d:ℂ) ≠ 0:=by exact_mod_cast hd.ne'
  have hHC:(H:ℂ) ≠ 0:=by exact_mod_cast hH.ne'
  unfold xat
  rw [xlr _ _ _ _ _ _ hd]
  simp_rw [hweight,hbin,Complex.ofReal_mul]
  rw [show z/(d:ℝ)+H/d = (z+H)/d by ring,Nat.floor_div_natCast,Nat.floor_div_natCast]
  simp only [Complex.ofReal_div,Complex.ofReal_natCast]
  have he (k:ℕ):(if (k:ZMod e) = a then
      (binLabel E ζ k-μ)*((c:ℂ)*
        (v k:ℂ)) else 0) =
      (c:ℂ)*
        (if (k:ZMod e) = a then (binLabel E ζ k-μ)*
          (v k:ℂ) else 0):=by
    split_ifs <;> ring
  simp_rw [he]
  rw [← mul_sum]
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open MeasureTheory
theorem xiv (f:ℝ → ℂ) (c:ℝ) {D X:ℝ} (hD:0 < D) (hX:0 < X) :
    (1/X)*(∫ z in X..2*X,‖(c:ℂ)*f (z/D)‖^2) =
      c^2*((1/(X/D))*(∫ z in (X/D)..2*(X/D),‖f z‖^2)):=by
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div (fun y => ‖f y‖^2) hD.ne']
  simp only [smul_eq_mul]
  rw [show 2*X/D = 2*(X/D) by ring]
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory Classical
theorem xjE {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ)
    (w v:ArithmeticFunction ℝ) (c:ℝ)
    {d:ℕ} (hd:0 < d) (e a:ℕ) (hc:0 ≤ c ∧ c ≤ d)
    (hweight : ∀ k,w (d*k) = c*v k)
    (hbin : ∀ k,binLabel E ζ (d*k) = binLabel E ζ k)
    {H X:ℝ} (hH:0 < H) (hX:0 < X) :
    (1/X)*(∫ z in X..2*X,‖xat E ζ μ w ((d*a:ℕ):ZMod (d*e)) H z‖^2) ≤
    (1/(X/d))*(∫ z in (X/d)..2*(X/d),‖xat E ζ μ v (a:ZMod e) (H/d) z‖^2):=by
  have hdR:(0:ℝ) < d:=by exact_mod_cast hd
  let C:ℝ:=c/(d:ℝ)
  let f:ℝ → ℂ:=xat E ζ μ v (a:ZMod e) (H/d)
  have he z:xat E ζ μ w ((d*a:ℕ):ZMod (d*e)) H z = (C:ℂ)*f (z/d):=by
    simpa only [C,f,Complex.ofReal_div,Complex.ofReal_natCast] using
      xjD E ζ μ w v c hd e a hweight hbin hH z
  simp_rw [he]
  rw [xiv f C hdR hX]
  have hC0:0 ≤ C:=div_nonneg hc.1 hdR.le
  have hC1:C ≤ 1:=(div_le_one hdR).mpr hc.2
  have hC2:C^2 ≤ 1:=by nlinarith
  apply mul_le_of_le_one_left _ hC2
  apply mul_nonneg (by positivity)
  exact intervalIntegral.integral_nonneg
    (by have hh:=div_pos hX hdR; linarith:X/(d:ℝ) ≤ 2*(X/d)) (fun _ _ => sq_nonneg _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
theorem xjl (Q:Finset ℕ) (hQ : ∀ p ∈ Q,p.Prime)
    (F:(Q → Bool) → ℝ) {d:ℕ} (hd:d ≠ 0)
    (hno : ∀ p ∈ Q,¬p ∣ d) (k:ℕ) :
    xak Q F (d*k) = xak Q F k:=by
  by_cases hk:k = 0
  · simp [hk]
  rw [xcf Q F (mul_ne_zero hd hk),xcf Q F hk]
  congr 1
  funext p
  simp only [(hQ p p.property).dvd_mul,hno p p.property,false_or]
theorem xfl {d:ℕ} (hd:d ≠ 0) :
    ∀ᶠ B in atTop,∀ p ∈ xaa B,¬p ∣ d:=by
  filter_upwards [xbJ.eventually_ge_atTop d] with B hB
  intro p hp hpd
  have hlarge:(xab B:ℝ) < p:=(mem_filter.mp hp).2
  have hle:p ≤ d:=Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hpd
  have hh:(p:ℝ) ≤ xab B:=by exact_mod_cast hle.trans hB
  exact (not_lt_of_ge hh) hlarge
theorem xfk {d:ℕ} (hd:d ≠ 0)
    (F : ∀ B,(xaa B → Bool) → ℝ) :
    ∀ᶠ B in atTop,∀ k,xak (xaa B) (F B) (d*k) =
      xak (xaa B) (F B) k:=by
  filter_upwards [xfl hd] with B hB
  exact xjl _ (xbz B) _ hd hB
end JointDickman
end OAI

namespace OAI
namespace JointDickman
theorem xjL {q:ℕ} [NeZero q] (r:ZMod q) :
    ∃ d e a:ℕ,0 < d ∧ 0 < e ∧ q = d*e ∧
      r = ((d*a:ℕ):ZMod q) ∧ a.Coprime e:=by
  let d:=r.val.gcd q
  let e:=q/d
  let a:=r.val/d
  have hd:0 < d:=Nat.gcd_pos_of_pos_right r.val (NeZero.pos q)
  have he:0 < e:=Nat.div_gcd_pos_of_pos_right r.val (NeZero.pos q)
  have hq:d*e = q:=Nat.mul_div_cancel' (Nat.gcd_dvd_right r.val q)
  have ha:d*a = r.val:=Nat.mul_div_cancel' (Nat.gcd_dvd_left r.val q)
  refine ⟨d,e,a,hd,he,hq.symm,?_,?_⟩
  · rw [ha]
    exact (ZMod.natCast_zmod_val r).symm
  · exact Nat.gcd_div_gcd_div_gcd_of_pos_right (NeZero.pos q)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem xgb (f:ArithmeticFunction ℂ) (H u:ℕ)
    {z:ℝ} (hz:(u:ℝ) < z ∧ z < (u:ℝ)+1) :
    xaR f H z = xaR f H u:=by
  have hz0:0 ≤ z:=(Nat.cast_nonneg u).trans hz.1.le
  have hf : ⌊z⌋₊ = u:=(Nat.floor_eq_iff hz0).mpr ⟨hz.1.le,hz.2⟩
  have hfH : ⌊z+(H:ℝ)⌋₊ = u+H:=by rw [Nat.floor_add_natCast hz0,hf]
  simp only [xaR,hf,hfH,Nat.floor_natCast,← Nat.cast_add]
theorem xfY (f:ArithmeticFunction ℂ) (H u:ℕ) :
    (∫ z in (u:ℝ)..(u+1:ℕ),‖xaR f H z‖^2) =
      ‖xaR f H u‖^2:=by
  calc
    _ = ∫ _z in (u:ℝ)..(u+1:ℕ),‖xaR f H u‖^2:=by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_cast; omega)
      intro z hz
      exact congrArg (fun w:ℂ => ‖w‖^2)
        (xgb f H u (z:=z) (by simpa using hz))
    _ = _:=by simp
theorem xfZ (f:ArithmeticFunction ℂ) {H:ℕ}
    (hH:0 < H) (a b:ℕ) (hab:a ≤ b) :
    (∑ u ∈ Ico a b,‖xaR f H u‖^2) =
      ∫ z in (a:ℝ)..(b:ℝ),‖xaR f H z‖^2:=by
  have h:=intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a:=fun u:ℕ => (u:ℝ))
    (f:=fun z => ‖xaR f (H:ℝ) z‖^2) (μ:=volume) hab
    (fun u _ => by
      simpa only [Nat.cast_add,Nat.cast_one] using
        xcm f (H:=(H:ℝ)) (by exact_mod_cast hH) u (u+1))
  simpa only [xfY] using h
theorem xjF {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (w:ArithmeticFunction ℝ)
    {q:ℕ} (r:ZMod q) {H:ℕ} (hH:0 < H) (a b:ℕ) (hab:a ≤ b) :
    (∑ u ∈ Ico a b,‖xat E ζ μ w r H u‖^2) =
      ∫ z in (a:ℝ)..(b:ℝ),‖xat E ζ μ w r H z‖^2:=by
  let f:ArithmeticFunction ℂ:=⟨fun n => if (n:ZMod q) = r then
    (binLabel E ζ n-μ)*(w n:ℂ) else 0,by split_ifs <;> simp⟩
  exact xfZ f hH a b hab
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem xjG {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (w:ArithmeticFunction ℝ)
    {q:ℕ} (r:ZMod q) {H:ℕ} (hH:0 < H) (a b:ℕ) {X Y:ℝ}
    (hXY:X ≤ Y) (hXa:X ≤ a) (hbY:(b:ℝ) ≤ Y) :
    (∑ u ∈ Ico a b,‖xat E ζ μ w r H u‖^2) ≤
      ∫ z in X..Y,‖xat E ζ μ w r H z‖^2:=by
  let f:ArithmeticFunction ℂ:=⟨fun n => if (n:ZMod q) = r then
    (binLabel E ζ n-μ)*(w n:ℂ) else 0,by split_ifs <;> simp⟩
  by_cases hab:a ≤ b
  · rw [xjF E ζ μ w r hH a b hab]
    exact intervalIntegral.integral_mono_interval hXa (by exact_mod_cast hab) hbY
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (xcm f (by exact_mod_cast hH) X Y)
  · rw [Ico_eq_empty_of_le (by omega:b ≤ a),sum_empty]
    exact intervalIntegral.integral_nonneg hXY (fun _ _ => sq_nonneg _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem xeC {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (w:ArithmeticFunction ℝ)
    {q:ℕ} (r:ZMod q) {H:ℝ} (hH:0 < H) (a b:ℝ) :
    IntervalIntegrable (fun z => ‖xat E ζ μ w r H z‖^2) volume a b:=by
  let f:ArithmeticFunction ℂ:=⟨fun n => if (n:ZMod q) = r then
    (binLabel E ζ n-μ)*(w n:ℂ) else 0,by split_ifs <;> simp⟩
  exact xcm f hH a b
theorem xjH {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (w:ArithmeticFunction ℝ)
    {q:ℕ} (r:ZMod q) {H:ℕ} (hH:0 < H) {X:ℝ} (hX:0 < X)
    (j:ℕ) (hj:(j:ℝ) ≤ X) :
    (∑ u ∈ Ico ⌈X⌉₊ ⌊2*X⌋₊,‖xat E ζ μ w r H (u+j)‖^2) ≤
      ∫ z in X..4*X,‖xat E ζ μ w r H z‖^2:=by
  have hs:=sum_Ico_add' (fun u:ℕ => ‖xat E ζ μ w r H u‖^2)
    ⌈X⌉₊ ⌊2*X⌋₊ j
  simp only [Nat.cast_add] at hs
  rw [hs]
  apply xjG E ζ μ w r hH
  · linarith
  · push_cast
    exact (Nat.le_ceil X).trans (le_add_of_nonneg_right (Nat.cast_nonneg j))
  · push_cast
    have hf:=Nat.floor_le (show 0 ≤ 2*X by positivity)
    linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xaU (K:ℕ → ℝ) (g:ℕ → ℂ) (N v:ℕ):ℂ:=
  ∑ j ∈ range N,(K j:ℂ)*g (v+j)
noncomputable def xbw (K:ℕ → ℝ) (N:ℕ):ℝ:=
  |K 0|+|K N|+∑ j ∈ range N,|K j-K (j+1)|
theorem xhh (K:ℕ → ℝ) (g:ℕ → ℂ) (N v:ℕ) :
    xaU K g (N+1) (v+1)-xaU K g (N+1) v =
      (K N:ℂ)*g (v+N+1)-(K 0:ℂ)*g v+
        ∑ j ∈ range N,((K j-K (j+1):ℝ):ℂ)*g (v+j+1):=by
  have h₁:xaU K g (N+1) (v+1) =
      (∑ j ∈ range N,(K j:ℂ)*g (v+j+1))+(K N:ℂ)*g (v+N+1):=by
    simp [xaU,sum_range_succ,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  have h₂:xaU K g (N+1) v =
      (∑ j ∈ range N,(K (j+1):ℂ)*g (v+j+1))+(K 0:ℂ)*g v:=by
    rw [xaU,sum_range_succ']
    simp only [Nat.add_assoc,add_zero]
  rw [h₁,h₂]
  simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  ring
theorem xhi (K:ℕ → ℝ) (g:ℕ → ℂ) (N v:ℕ)
    {G:ℝ} (hG : ∀ n,‖g n‖ ≤ G) :
    ‖xaU K g (N+1) (v+1)-xaU K g (N+1) v‖ ≤
      G*xbw K N:=by
  rw [xhh]
  have hb (a:ℝ) (n:ℕ) : ‖(a:ℂ)*g n‖ ≤ |a| *G:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hG n) (abs_nonneg a)
  calc
    _ ≤ ‖(K N:ℂ)*g (v+N+1)-(K 0:ℂ)*g v‖+
        ‖∑ j ∈ range N,((K j-K (j+1):ℝ):ℂ)*g (v+j+1)‖:=norm_add_le _ _
    _ ≤ (|K N| *G+|K 0| *G)+∑ j ∈ range N,|K j-K (j+1)| *G:=by
      apply add_le_add
      · exact (norm_sub_le _ _).trans (add_le_add (hb _ _) (hb _ _))
      · exact (norm_sum_le _ _).trans (sum_le_sum (fun j _ => hb _ _))
    _ = _:=by rw [← sum_mul]; unfold xbw; ring
theorem xhg (K:ℕ → ℝ) (g:ℕ → ℂ) (N v h:ℕ)
    {G:ℝ} (hG : ∀ n,‖g n‖ ≤ G) :
    ‖xaU K g (N+1) (v+h)-xaU K g (N+1) v‖ ≤
      G*xbw K N*h:=by
  induction h with
  | zero => simp
  | succ h ih =>
    have hs:=xhi K g N (v+h) hG
    calc
      _ ≤ ‖xaU K g (N+1) (v+h+1)-xaU K g (N+1) (v+h)‖+
          ‖xaU K g (N+1) (v+h)-xaU K g (N+1) v‖:=by
        convert! norm_sub_le_norm_sub_add_norm_sub
          (xaU K g (N+1) (v+h+1))
          (xaU K g (N+1) (v+h)) (xaU K g (N+1) v) using 1
      _ ≤ G*xbw K N+G*xbw K N*h:=add_le_add hs ih
      _ = _:=by push_cast; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xbO (g:ℕ → ℂ) (q R n:ℕ):ℂ:=
  (∑ h ∈ range R,g (n+q*(h+1)))/(R:ℂ)
theorem xis (A:ℂ) (B:ℕ → ℂ) {R:ℕ} (hR:0 < R)
    {E:ℝ} (hE : ∀ h < R,‖A-B h‖ ≤ E) :
    ‖A-(∑ h ∈ range R,B h)/(R:ℂ)‖ ≤ E:=by
  have hRc:(R:ℂ) ≠ 0:=by exact_mod_cast hR.ne'
  have hRr:(0:ℝ) < R:=by exact_mod_cast hR
  have he:A-(∑ h ∈ range R,B h)/(R:ℂ) =
      (∑ h ∈ range R,(A-B h))/(R:ℂ):=by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    field_simp
  rw [he,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ hRr).mpr
  calc
    _ ≤ ∑ h ∈ range R,‖A-B h‖:=norm_sum_le _ _
    _ ≤ ∑ _h ∈ range R,E:=sum_le_sum (fun h hh => hE h (mem_range.mp hh))
    _ = _:=by simp; ring
theorem xiE (K:ℕ → ℝ) (g:ℕ → ℂ)
    {q R:ℕ} (F:ZMod q → ℝ) (hR:0 < R) (N v:ℕ)
    {G W:ℝ} (hG : ∀ n,‖g n‖ ≤ G) (hF : ∀ r,|F r| ≤ W) :
    ‖(∑ j ∈ range (N+1),(K j:ℂ)*(F (j:ZMod q):ℂ)*g (v+j))-
      ∑ j ∈ range (N+1),(K j:ℂ)*(F (j:ZMod q):ℂ)*xbO g q R (v+j)‖ ≤
        W*G*xbw K N*(q*R:ℕ):=by
  let g' : ℕ → ℂ:=fun n => (F ((n:ZMod q)-(v:ZMod q)):ℂ)*g n
  have hG0:0 ≤ G:=(norm_nonneg (g 0)).trans (hG 0)
  have hW0:0 ≤ W:=(abs_nonneg (F 0)).trans (hF 0)
  have hg' n : ‖g' n‖ ≤ W*G:=by
    dsimp only [g']
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hF _) (hG n) (norm_nonneg _) hW0
  have hphase (j h:ℕ) :
      F (((v+q*(h+1)+j:ℕ):ZMod q)-(v:ZMod q)) = F (j:ZMod q):=by
    congr 1
    push_cast
    simp
  have hbase (j:ℕ):F (((v+j:ℕ):ZMod q)-(v:ZMod q)) = F (j:ZMod q):=by
    congr 1
    push_cast
    ring
  let A:ℂ:=∑ j ∈ range (N+1),(K j:ℂ)*(F (j:ZMod q):ℂ)*g (v+j)
  let V:ℕ → ℂ:=fun h => ∑ j ∈ range (N+1),
    (K j:ℂ)*(F (j:ZMod q):ℂ)*g (v+j+q*(h+1))
  have hshift (h:ℕ) (hh:h < R) :
      ‖A-V h‖ ≤ W*G*xbw K N*(q*R:ℕ):=by
    have hshiftBound:=xhg K g' N v (q*(h+1)) hg'
    simp only [xaU,g',hphase,hbase] at hshiftBound
    have hV:(∑ j ∈ range (N+1),(K j:ℂ)*((F (j:ZMod q):ℂ)*g (v+q*(h+1)+j))) = V h:=by
      apply sum_congr rfl
      intro j _
      rw [show v+q*(h+1)+j = v+j+q*(h+1) by omega]
      ring
    simp only [hV] at hshiftBound
    have hA:(∑ j ∈ range (N+1),(K j:ℂ)*((F (j:ZMod q):ℂ)*g (v+j))) = A:=by
      dsimp only [A]
      apply sum_congr rfl
      intro j _
      ring
    rw [hA,norm_sub_rev] at hshiftBound
    apply hshiftBound.trans
    have hvar:0 ≤ xbw K N:=by
      unfold xbw
      positivity
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul_left q (show h+1 ≤ R by omega))
      (by positivity)
  have he:(∑ j ∈ range (N+1),(K j:ℂ)*(F (j:ZMod q):ℂ)*xbO g q R (v+j)) =
      (∑ h ∈ range R,V h)/(R:ℂ):=by
    unfold xbO V
    simp only [← mul_div_assoc,mul_sum]
    rw [← sum_div,sum_comm]
  rw [he]
  exact xis A V hR hshift
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xls {q:ℕ} (hq:0 < q) (R v:ℕ) (f:ℕ → ℂ) :
    (∑ n ∈ Ioc v (v+q*R),if (n:ZMod q) = (v:ZMod q) then f n else 0) =
      ∑ h ∈ range R,f (v+q*(h+1)):=by
  have hs:(range R).image (fun h => v+q*(h+1)) =
      (Ioc v (v+q*R)).filter (fun n:ℕ => (n:ZMod q) = (v:ZMod q)):=by
    ext n
    simp only [mem_image,mem_filter,mem_Ioc,mem_range]
    constructor
    · rintro ⟨h,hh,rfl⟩
      refine ⟨⟨by nlinarith,by nlinarith⟩,?_⟩
      simp
    · rintro ⟨⟨hvn,hupper⟩,hr⟩
      have hm:n ≡ v [MOD q]:=by rwa [ZMod.natCast_eq_natCast_iff] at hr
      have hd:q ∣ n-v:=hm.symm.dvd'
      let k:=(n-v)/q
      have hk:q*k = n-v:=Nat.mul_div_cancel' hd
      have hnv:0 < n-v:=Nat.sub_pos_of_lt hvn
      have hk0:0 < k:=by nlinarith
      have hnsub:n-v ≤ q*R:=by omega
      have hkR:k ≤ R:=by nlinarith
      refine ⟨k-1,by omega,?_⟩
      have hk1:k-1+1=k:=by omega
      rw [hk1,hk]
      omega
  rw [← sum_filter,← hs,sum_image]
  intro a _ b _ hab
  nlinarith
theorem xjK {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (w:ArithmeticFunction ℝ)
    {q R:ℕ} (hq:0 < q) (hR:0 < R) (v:ℕ) :
    xbO (fun n => (binLabel E ζ n-μ)*(w n:ℂ)) q R v =
      (q:ℂ)*xat E ζ μ w (v:ZMod q) (q*R:ℕ) v:=by
  have hqC:(q:ℂ) ≠ 0:=by exact_mod_cast hq.ne'
  have hRC:(R:ℂ) ≠ 0:=by exact_mod_cast hR.ne'
  unfold xbO xat
  rw [← Nat.cast_add,Nat.floor_natCast,Nat.floor_natCast,xls hq]
  push_cast
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xes {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (hζ : ∀ i,‖ζ i‖ = 1)
    (μ:ℂ) (hμ : ‖μ‖ ≤ 1) {m:ℕ} (hm:0 < m)
    (B:ℕ) (b:Fin m) (n:ℕ) :
    ‖(binLabel E ζ n-μ)*(xak (xaa B) (xai m B b) n:ℂ)‖ ≤
      2/xac m:=by
  by_cases hn:n = 0
  · subst n
    simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,mul_zero,norm_zero]
    exact div_nonneg (by norm_num) (xaM hm).le
  · rw [norm_mul,xcf _ _ hn,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (xbL hm b _).1]
    exact (mul_le_mul (xcP E ζ hζ μ hμ n)
      (xbL hm b _).2 (xbL hm b _).1
      (by norm_num)).trans_eq (by ring)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xdO (B n:ℕ) :
    (fun p:xaa B => decide (p.val ∈ xaS B n)) =
      (fun p:xaa B => decide (p.val ∣ n)):=by
  funext p
  simp only [xaS,mem_filter,p.property,true_and]
theorem xgp (F:ℕ → ℝ)
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ)
    (B L j:ℕ) (τ C:ℝ) (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (D:(Fin 4 →₀ ℕ) → ℕ) (T σ:ℝ) {n v:ℕ} (hn:n ≠ 0) (hv:v ≠ 0) :
    xbp F P m B L j τ C c D T σ
      (xaS B n) (xaS B v) =
    (xar B L τ C*(F j/(j:ℝ)))*
      ∑ d ∈ P.support,∑ a,∑ b,xaE P d (m d) B j (c d) (D d) T σ a b*
        xak (xaa B) (xai (m d) B a) v*
        xak (xaa B) (xai (m d) B b) n:=by
  unfold xbp xcG
  rw [xdO,xdO]
  dsimp only
  rw [xgu]
  simp only [xcf _ _ hn,xcf _ _ hv]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xlq {M:ℕ} (i:Fin M) (H T:ℕ) (f:ℕ → ℂ) :
    (∑ k:Fin M,if i < k ∧ H < k.val-i.val ∧ k.val-i.val < T then f (k.val-i.val) else 0) =
      ∑ j ∈ range (T+1),if H < j ∧ j < min T (M-i.val) then f j else 0:=by
  rw [← sum_filter,← sum_filter]
  apply sum_bij (fun k _ => k.val-i.val)
  · intro k hk
    have hh:=(mem_filter.mp hk).2
    have hik:i.val < k.val:=hh.1
    simp only [mem_filter,mem_range,lt_min_iff]
    exact ⟨by omega,hh.2.1,hh.2.2,by omega⟩
  · intro k hk l hl hkl
    have hk' : i.val < k.val:=(mem_filter.mp hk).2.1
    have hl' : i.val < l.val:=(mem_filter.mp hl).2.1
    apply Fin.ext
    omega
  · intro j hj
    have hh:=mem_filter.mp hj
    have hb:=lt_min_iff.mp hh.2.2
    have hij:i.val+j < M:=by omega
    refine ⟨⟨i.val+j,hij⟩,?_,?_⟩
    · simp only [mem_filter,mem_univ,true_and,Fin.lt_def]
      exact ⟨by omega,by simpa using hh.2.1,by simpa using hb.1⟩
    · simp
  · intro k _
    rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xmd
    (hM:PublishedInputs.xaf)
    (hMP:PublishedInputs.xag)
    (P:MvPolynomial (Fin 4) ℝ) (d:Fin 4 →₀ ℕ)
    {m:ℕ} (hm:0 < m) (c:ℕ → ℝ) (hc:c 0 = xaj (1/2))
    (H:ℕ) {t:ℝ} (ht:0 < t) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ᶠ B:ℕ in atTop,∀ (j:ℕ) (T:ℝ) (S:Finset ℤ),
      (∀ k ∈ S,(9/10:ℝ)*B ≤ Real.log (Real.exp ((k:ℝ)*t)/T)) →
      ∀ s:ℤ → ℝ,(∀ k ∈ S,|s k| ≤ 3) →
      ∀ r:ℤ → ℝ,(∀ k ∈ S,|r k| ≤ 1) → ∀ a b:Fin m,
        |xbG P d m B j c H T t S s r a b| ≤ C:=by
  obtain ⟨D,L,hD,_,hden⟩:=xcL hM hMP c hc
    (by norm_num:(0:ℝ) < 1/2) H
  obtain ⟨M₀,_,hM₀,_,hw₀,_,_⟩:=xby (xaB (d 0))
  obtain ⟨M₁,_,hM₁,_,hw₁,_,_⟩:=xby (xaB (d 1))
  obtain ⟨M₂,_,hM₂,_,hw₂,_,_⟩:=xby (xaB (d 2))
  let R:=|P.coeff d| *(3:ℝ)^(d 3)*D
  let C:=xac m*(2*((((1+Real.log (17/4)-Real.log (1/4))/t+1)*(R*M₀*M₁*M₂)))*
    (Real.log (17/4)-Real.log (1/4)+2))
  have hR:0 ≤ R:=by positivity
  have hlogs:Real.log (1/4) ≤ Real.log (17/4):=Real.log_le_log (by norm_num) (by norm_num)
  have hw:0 ≤ 1+Real.log (17/4)-Real.log (1/4):=by linarith
  have hw' : 0 ≤ Real.log (17/4)-Real.log (1/4)+2:=by linarith
  have hmesh:=xaM hm
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [hden,eventually_ge_atTop 1] with B hd hB
  intro j T S hlog s hs r hr a b
  have hcoeff : ∀ k ∈ S,|(r k*(P.coeff d*(s k)^(d 3)))*
      xaP c H B (Real.log (Real.exp ((k:ℝ)*t)/T)/B)| ≤ R:=by
    intro k hk
    have hden' : |xaP c H B (Real.log (Real.exp ((k:ℝ)*t)/T)/B)| ≤ D:=by
      apply hd.1
      apply (le_div_iff₀ (show (0:ℝ) < B by exact_mod_cast (Nat.zero_lt_of_lt hB))).mpr
      nlinarith [hlog k hk]
    rw [abs_mul,abs_mul,abs_mul,abs_pow]
    apply mul_le_mul _ hden' (abs_nonneg _) (by positivity)
    have hp:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hs k hk) (d 3)) (abs_nonneg (P.coeff d))
    exact (mul_le_mul (hr k hk) hp (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)) zero_le_one).trans_eq (one_mul _)
  apply xed hm hB ht hlogs (by positivity) S _ _ a b
  exact xdT m B t (T/j) S _ _ _ _ hR hM₀ hM₁ hcoeff hw₀ hw₁ hw₂
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xit {T η x y a b A L:ℝ}
    (hT:0 < T) (hη:0 < η) (hx:η*T ≤ x) (hy:η*T ≤ y)
    (hb : |b| ≤ A)
    (hab : |a-b| ≤ L*|x-y|/T) :
    |(T/x)*a-(T/y)*b| ≤ (L/η+A/η^2)*|x-y|/T:=by
  have hx0:0 < x:=(mul_pos hη hT).trans_le hx
  have ht : |T/x| ≤ 1/η:=by
    rw [abs_of_pos (div_pos hT hx0)]
    convert! div_le_div_of_nonneg_left hT.le (mul_pos hη hT) hx using 1; field_simp
  have hh:=xeB hT hη hx hy
  calc
    _ = |(T/x)*(a-b)+(T/x-T/y)*b|:=by congr 1; ring
    _ ≤ |(T/x)*(a-b)|+|(T/x-T/y)*b|:=abs_add_le _ _
    _ = |T/x| *|a-b|+|T/x-T/y| *|b|:=by rw [abs_mul,abs_mul]
    _ ≤ (1/η)*(L*|x-y|/T)+(|x-y|/(η^2*T))*A:=by
      exact add_le_add (mul_le_mul ht hab (abs_nonneg _) (by positivity))
        (mul_le_mul hh hb (abs_nonneg _) (by positivity))
    _ = _:=by ring
theorem xdS
    (hM:PublishedInputs.xaf)
    (hMP:PublishedInputs.xag)
    (P:MvPolynomial (Fin 4) ℝ) (d:Fin 4 →₀ ℕ)
    {m:ℕ} (hm:0 < m) (c:ℕ → ℝ) (hc:c 0 = xaj (1/2))
    (H:ℕ) :
    ∃ A:ℝ,0 ≤ A ∧ ∀ᶠ B:ℕ in atTop,∀ (j:ℕ) (T σ:ℝ),
      1 ≤ T → Real.log T ≤ (B:ℝ)/10 → |σ| ≤ 3 → ∀ a b:Fin m,
      |xaE P d m B j c H T σ a b| ≤ A:=by
  obtain ⟨A,hA,hbound⟩:=xmd hM hMP P d hm c hc H
    (Real.log_pos (by norm_num:(1:ℝ) < 2))
  refine ⟨A,hA,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 30] with B hbound hB
  intro j T σ hT hlog hσ a b
  apply hbound j T _
  · intro k hk
    exact (((xdm hB hT hlog).2.1 k hk).2).1
  · exact fun _ _ => hσ
  · intro k _
    rw [abs_of_nonneg (xcj _).1]
    exact (xcj _).2
theorem xgK
    (hM:PublishedInputs.xaf)
    (hMP:PublishedInputs.xag)
    (P:MvPolynomial (Fin 4) ℝ) (d:Fin 4 →₀ ℕ)
    {m:ℕ} (hm:0 < m) (c:ℕ → ℝ) (hc:c 0 = xaj (1/2))
    (H:ℕ) {η:ℝ} (hη:0 < η) :
    ∃ A L:ℝ,0 ≤ A ∧ 0 ≤ L ∧ ∀ᶠ B:ℕ in atTop,∀ (j k:ℕ) (T σ:ℝ),
      1 ≤ T → Real.log T ≤ (B:ℝ)/10 → η*T ≤ j → η*T ≤ k → |σ| ≤ 3 →
      ∀ a b:Fin m,
        |(T/j)*xaE P d m B j c H T σ a b| ≤ A ∧
        |(T/j)*xaE P d m B j c H T σ a b-
          (T/k)*xaE P d m B k c H T σ a b| ≤ L*|(j:ℝ)-k|/T:=by
  obtain ⟨A,hA,hbound⟩:=xdS hM hMP P d hm c hc H
  obtain ⟨L,hL,hreg⟩:=xgC hM hMP P d hm c hc H hη
  refine ⟨A/η,L/η+A/η^2,by positivity,by positivity,?_⟩
  filter_upwards [hbound,hreg] with B hbound hreg
  intro j k T σ hT hlog hj hk hσ a b
  have hT0:0 < T:=by linarith
  have hj0:(0:ℝ) < j:=(mul_pos hη hT0).trans_le hj
  have hratio:T/(j:ℝ) ≤ 1/η:=by
    convert! div_le_div_of_nonneg_left hT0.le (mul_pos hη hT0) hj using 1; field_simp
  constructor
  · rw [abs_mul,abs_of_pos (div_pos hT0 hj0)]
    exact (mul_le_mul hratio (hbound j T σ hT hlog hσ a b) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · apply xit hT0 hη hj hk (hbound k T σ hT hlog hσ a b)
    simpa [mul_div_assoc] using hreg j k T σ σ hT hlog hj hk hσ hσ a b
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xaT (H T:ℕ) (w:ℕ → ℝ) (j:ℕ):ℝ:=
  if H < j ∧ j < T then w j else 0
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xgN (H U T:ℕ) (w:ℕ → ℝ) {A L:ℝ}
    (hT:0 < T) (hU:0 < U) (hUT:U ≤ T) (hA:0 ≤ A) (hL:0 ≤ L)
    (hw : ∀ j,H < j → j < U → |w j| ≤ A/(T:ℝ))
    (hd : ∀ j,H < j → j+1 < U → |w j-w (j+1)| ≤ L/(T:ℝ)^2) :
    xbw (xaT H U w) T ≤ (2*A+L)/T:=by
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hstep (j:ℕ) :
      |xaT H U w j-xaT H U w (j+1)| ≤
        L/(T:ℝ)^2+(if j=H then A/(T:ℝ) else 0)+
          (if j+1=U then A/(T:ℝ) else 0):=by
    have hleft:0 ≤ (if j=H then A/(T:ℝ) else 0):=by positivity
    have hright:0 ≤ (if j+1=U then A/(T:ℝ) else 0):=by positivity
    have hder:0 ≤ L/(T:ℝ)^2:=by positivity
    unfold xaT
    by_cases hj:H < j ∧ j < U <;> by_cases hj' : H < j+1 ∧ j+1 < U
    · rw [if_pos hj,if_pos hj']
      exact (hd j hj.1 hj'.2).trans (by linarith)
    · rw [if_pos hj,if_neg hj',sub_zero]
      have he:j+1=U:=by omega
      rw [if_pos he]
      exact (hw j hj.1 hj.2).trans (by linarith)
    · rw [if_neg hj,if_pos hj',zero_sub,abs_neg]
      have he:j=H:=by omega
      rw [if_pos he]
      exact (hw (j+1) hj'.1 hj'.2).trans (by linarith)
    · rw [if_neg hj,if_neg hj',sub_self,abs_zero]
      positivity
  have hsumH:(∑ j ∈ range T,if j=H then A/(T:ℝ) else 0) ≤ A/T:=by
    rw [sum_ite_eq']
    split_ifs
    · exact le_rfl
    · positivity
  have hsumT:(∑ j ∈ range T,if j+1=U then A/(T:ℝ) else 0) ≤ A/T:=by
    have he (j:ℕ):j+1=U ↔ j=U-1:=by omega
    simp only [he,sum_ite_eq']
    split_ifs
    · exact le_rfl
    · positivity
  have hsum:=(sum_le_sum (fun j (_:j ∈ range T) => hstep j)).trans
    (show (∑ j ∈ range T,(L/(T:ℝ)^2+(if j=H then A/(T:ℝ) else 0)+
      (if j+1=U then A/(T:ℝ) else 0))) ≤ (T:ℝ)*(L/(T:ℝ)^2)+A/T+A/T by
        rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
        exact add_le_add (add_le_add le_rfl hsumH) hsumT)
  have h0:xaT H U w 0 = 0:=by simp [xaT]
  have hTT:xaT H U w T = 0:=by simp [xaT,not_lt_of_ge hUT]
  rw [xbw,h0,hTT,abs_zero,zero_add,zero_add]
  apply hsum.trans_eq
  field_simp
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xgF
    (hM:PublishedInputs.xaf)
    (hMP:PublishedInputs.xag)
    (P:MvPolynomial (Fin 4) ℝ) (d:Fin 4 →₀ ℕ)
    {m:ℕ} (hm:0 < m) (c:ℕ → ℝ) (hc:c 0 = xaj (1/2))
    (D:ℕ) {η:ℝ} (hη:0 < η) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ᶠ B:ℕ in atTop,∀ (T H U:ℕ) (σ:ℝ),
      0 < T → 0 < U → U ≤ T → Real.log T ≤ (B:ℝ)/10 → η*T ≤ H → |σ| ≤ 3 → ∀ a b:Fin m,
      xbw (xaT H U
        (fun j => xaE P d m B j c D T σ a b/(j:ℝ))) T ≤ C/T:=by
  obtain ⟨A,L,hA,hL,hreg⟩:=xgK hM hMP P d hm c hc D hη
  refine ⟨2*A+L,by positivity,?_⟩
  filter_upwards [hreg] with B hB
  intro T H U σ hT hU hUT hlog hH hσ a b
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hT1:(1:ℝ) ≤ T:=by exact_mod_cast hT
  let f:=fun j => xaE P d m B j c D T σ a b
  have he (j:ℕ):f j/(j:ℝ) = ((T:ℝ)/j*f j)/T:=by field_simp
  have hj (j:ℕ) (hh:H < j):η*(T:ℝ) ≤ j:=hH.trans (by exact_mod_cast hh.le)
  apply xgN H U T _ hT hU hUT hA hL
  · intro j hh _
    rw [he,abs_div,abs_of_pos hTr]
    exact div_le_div_of_nonneg_right (hB j j T σ hT1 hlog (hj j hh) (hj j hh) hσ a b).1 hTr.le
  · intro j hh _
    rw [he,he,← sub_div,abs_div,abs_of_pos hTr]
    have hj' : η*(T:ℝ) ≤ (j+1:ℕ):=(hj j hh).trans (by norm_cast; omega)
    have hv:=(hB j (j+1) T σ hT1 hlog (hj j hh) hj' hσ a b).2
    have habs : |(j:ℝ)-(j+1:ℕ)| = 1:=by push_cast; ring_nf; norm_num
    rw [habs,mul_one] at hv
    exact (div_le_div_of_nonneg_right hv hTr.le).trans_eq (by ring)
theorem xgG
    (hM:PublishedInputs.xaf)
    (hMP:PublishedInputs.xag)
    (P:MvPolynomial (Fin 4) ℝ) (d:Fin 4 →₀ ℕ)
    {m:ℕ} (hm:0 < m) (c:ℕ → ℝ) (hc:c 0 = xaj (1/2))
    (D:ℕ) {η:ℝ} (hη:0 < η) :
    ∃ A:ℝ,0 ≤ A ∧ ∀ᶠ B:ℕ in atTop,∀ (T H U:ℕ) (σ:ℝ),
      0 < T → Real.log T ≤ (B:ℝ)/10 → η*T ≤ H → |σ| ≤ 3 → ∀ (a b:Fin m) (j:ℕ),
      |xaT H U (fun k => xaE P d m B k c D T σ a b/(k:ℝ)) j| ≤ A/T:=by
  obtain ⟨A,hA,hbound⟩:=xdS hM hMP P d hm c hc D
  refine ⟨A/η,by positivity,?_⟩
  filter_upwards [hbound] with B hB
  intro T H U σ hT hlog hH hσ a b j
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hT1:(1:ℝ) ≤ T:=by exact_mod_cast hT
  unfold xaT
  split_ifs with hj
  · have hjr:η*(T:ℝ) ≤ j:=hH.trans (by exact_mod_cast hj.1.le)
    have hj0:(0:ℝ) < j:=(mul_pos hη hTr).trans_le hjr
    rw [abs_div,abs_of_pos hj0]
    calc
      _ ≤ A/(j:ℝ):=div_le_div_of_nonneg_right (hB j T σ hT1 hlog hσ a b) hj0.le
      _ ≤ A/(η*T):=div_le_div_of_nonneg_left hA (mul_pos hη hTr) hjr
      _ = _:=by ring
  · rw [abs_zero]
    positivity
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xgE
    (hM:PublishedInputs.xaf)
    (hMP:PublishedInputs.xag)
    (P:MvPolynomial (Fin 4) ℝ) (d:Fin 4 →₀ ℕ)
    {m:ℕ} (hm:0 < m) (c:ℕ → ℝ) (hc:c 0 = xaj (1/2))
    (D:ℕ) {η:ℝ} (hη:0 < η) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ᶠ B:ℕ in atTop,∀ (T H U:ℕ) (σ:ℝ),
      0 < T → 0 < U → U ≤ T → Real.log T ≤ (B:ℝ)/10 → η*T ≤ H → |σ| ≤ 3 →
      ∀ (a b:Fin m) (q R v:ℕ) (F:ZMod q → ℝ) (g:ℕ → ℂ) (G W:ℝ),
        0 < R → (∀ n,‖g n‖ ≤ G) → (∀ r,|F r| ≤ W) →
      let K:=xaT H U (fun j => xaE P d m B j c D T σ a b/(j:ℝ))
      ‖(∑ j ∈ range (T+1),(K j:ℂ)*(F (j:ZMod q):ℂ)*g (v+j))-
        ∑ j ∈ range (T+1),(K j:ℂ)*(F (j:ZMod q):ℂ)*xbO g q R (v+j)‖ ≤
          (W*G*C)*(q*R:ℕ)/T:=by
  obtain ⟨C,hC,hvar⟩:=xgF hM hMP P d hm c hc D hη
  refine ⟨C,hC,?_⟩
  filter_upwards [hvar] with B hB
  intro T H U σ hT hU hUT hlog hH hσ a b q R v F g G W hR hG hF K
  have hG0:0 ≤ G:=(norm_nonneg (g 0)).trans (hG 0)
  have hW0:0 ≤ W:=(abs_nonneg (F 0)).trans (hF 0)
  apply (xiE K g F hR T v hG hF).trans
  have hv:=hB T H U σ hT hU hUT hlog hH hσ a b
  calc
    _ ≤ W*G*(C/(T:ℝ))*(q*R:ℕ):=by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv (mul_nonneg hW0 hG0)) (Nat.cast_nonneg _)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xea {ι:Type*} (S:Finset ι) (a b:ι → ℂ)
    {C:ℝ} (ha : ∀ i ∈ S,‖a i‖ ≤ C) :
    ‖∑ i ∈ S,a i*b i‖^2 ≤ (S.card:ℝ)*C^2*∑ i ∈ S,‖b i‖^2:=by
  have hs:=norm_sum_le S (fun i => a i*b i)
  have hc:=sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖a i*b i‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  apply ((pow_le_pow_left₀ (norm_nonneg _) hs 2).trans hc).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha i hi) 2) (sq_nonneg _)
theorem xeb {ι κ:Type*} (I:Finset ι) (S:Finset κ)
    (a b:ι → κ → ℂ) {C X ε:ℝ} (hX:0 < X)
    (ha : ∀ u ∈ I,∀ j ∈ S,‖a u j‖ ≤ C)
    (hb : ∀ j ∈ S,(1/X)*(∑ u ∈ I,‖b u j‖^2) ≤ ε) :
    (1/X)*(∑ u ∈ I,‖∑ j ∈ S,a u j*b u j‖^2) ≤ (S.card:ℝ)^2*C^2*ε:=by
  calc
    _ ≤ (1/X)*(∑ u ∈ I,(S.card:ℝ)*C^2*∑ j ∈ S,‖b u j‖^2):=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun u hu =>
        xea S (a u) (b u) (ha u hu))) (by positivity)
    _ = (S.card:ℝ)*C^2*∑ j ∈ S,(1/X)*(∑ u ∈ I,‖b u j‖^2):=by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro u _
      ring
    _ ≤ (S.card:ℝ)*C^2*∑ _j ∈ S,ε:=
      mul_le_mul_of_nonneg_left (sum_le_sum hb) (by positivity)
    _ = _:=by simp; ring
theorem xir (a b:ℂ) :
    ‖a‖^2 ≤ 2*‖a-b‖^2+2*‖b‖^2:=by
  have ht : ‖a‖ ≤ ‖a-b‖+‖b‖:=by
    simpa only [sub_add_cancel] using norm_add_le (a-b) b
  nlinarith [norm_nonneg a,norm_nonneg (a-b),norm_nonneg b,sq_nonneg (‖a-b‖-‖b‖)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xhr {ι κ:Type*} (I:Finset ι) (S:Finset κ)
    (f:ι → ℂ) (a b:ι → κ → ℂ) {X E C ε:ℝ}
    (hX:0 < X) (hI:(I.card:ℝ) ≤ 2*X)
    (hf : ∀ u ∈ I,‖f u-∑ j ∈ S,a u j*b u j‖ ≤ E)
    (ha : ∀ u ∈ I,∀ j ∈ S,‖a u j‖ ≤ C)
    (hb : ∀ j ∈ S,(1/X)*(∑ u ∈ I,‖b u j‖^2) ≤ ε) :
    (1/X)*(∑ u ∈ I,‖f u‖^2) ≤ 4*E^2+2*(S.card:ℝ)^2*C^2*ε:=by
  have hpoint (u) (hu:u ∈ I) : ‖f u‖^2 ≤ 2*E^2+2*‖∑ j ∈ S,a u j*b u j‖^2:=by
    have ht:=xir (f u) (∑ j ∈ S,a u j*b u j)
    have hp : ‖f u-∑ j ∈ S,a u j*b u j‖^2 ≤ E^2:=
      pow_le_pow_left₀ (norm_nonneg _) (hf u hu) 2
    have hp2:=mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ 2 by norm_num)
    exact ht.trans (add_le_add hp2 le_rfl)
  have hmean:=xeb I S a b hX ha hb
  calc
    _ ≤ (1/X)*(∑ u ∈ I,(2*E^2+2*‖∑ j ∈ S,a u j*b u j‖^2)):=
      mul_le_mul_of_nonneg_left (sum_le_sum hpoint) (by positivity)
    _ = (2*(I.card:ℝ)/X)*E^2+2*((1/X)*(∑ u ∈ I,‖∑ j ∈ S,a u j*b u j‖^2)):=by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      ring
    _ ≤ 4*E^2+2*((S.card:ℝ)^2*C^2*ε):=by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_right _ (sq_nonneg E)
        apply (div_le_iff₀ hX).mpr
        linarith
      · exact mul_le_mul_of_nonneg_left hmean (by norm_num)
    _ = _:=by ring
theorem xlm {T:ℕ} (hT:0 < T) (C:ℝ) :
    ((T:ℝ)+1)^2*(C/(T:ℝ))^2 ≤ 4*C^2:=by
  have hT0:(0:ℝ) < T:=by exact_mod_cast hT
  have hT1:(1:ℝ) ≤ T:=by exact_mod_cast hT
  have hr:((T:ℝ)+1)/(T:ℝ) ≤ 2:=(div_le_iff₀ hT0).mpr (by linarith)
  have hp:=mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hr 2) (sq_nonneg C)
  convert! hp using 1 <;> ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xcn (F:ℕ → ℝ) (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B L T H M u:ℕ) (τ C:ℝ)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (D:(Fin 4 →₀ ℕ) → ℕ) (σ:ℝ)
    (z:ℕ → ℂ) (i:Fin M):ℂ:=
  ∑ k:Fin M,if i < k then
    (xbh F P m B L T H M τ C c D σ i k
      ⟨xaS B (u+(i.val+1)),by simp [xaS]⟩
      ⟨xaS B (u+(k.val+1)),by simp [xaS]⟩ : ℂ)*
      star (z (u+(i.val+1)))*z (u+(k.val+1)) else 0
noncomputable def xcx (F:ℕ → ℝ) (P:MvPolynomial (Fin 4) ℝ)
    (d:Fin 4 →₀ ℕ) (m B T H M u:ℕ) (c:ℕ → ℝ) (D:ℕ) (σ:ℝ)
    (z:ℕ → ℂ) (i:Fin M) (a b:Fin m):ℂ:=
  ∑ j ∈ range (T+1),
    ((xaT H (min T (M-i.val)) (fun k =>
      xaE P d m B k c D T σ a b/(k:ℝ)) j:ℝ):ℂ)*(F j:ℂ)*
    (z (u+(i.val+1)+j)*
      (xak (xaa B) (xai m B a) (u+(i.val+1)+j):ℂ))
theorem xgt (F:ℕ → ℝ) (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B L T H M u:ℕ) (τ C:ℝ)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (D:(Fin 4 →₀ ℕ) → ℕ) (σ:ℝ)
    (z:ℕ → ℂ) (i:Fin M) :
    xcn F P m B L T H M u τ C c D σ z i =
      ∑ j ∈ range (T+1),if H < j ∧ j < min T (M-i.val) then
        (xbp F P m B L j τ C c D T σ
          (xaS B (u+(i.val+1)))
          (xaS B (u+(i.val+1)+j)):ℂ)*
          star (z (u+(i.val+1)))*z (u+(i.val+1)+j) else 0:=by
  rw [← xlq i H T]
  unfold xcn
  apply sum_congr rfl
  intro k _
  by_cases hik:i < k
  · have hn:u+(i.val+1)+(k.val-i.val) = u+(k.val+1):=by
      have hh:i.val < k.val:=hik
      omega
    simp only [if_pos hik,xbh,hn]
    by_cases hj:H < k.val-i.val ∧ k.val-i.val < T
    · simp [hik,hj.1,hj.2]
    · simp [hj]
  · simp [hik]
theorem xgr (F:ℕ → ℝ) (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B L T H M u:ℕ) (τ C:ℝ)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (D:(Fin 4 →₀ ℕ) → ℕ) (σ:ℝ)
    (z:ℕ → ℂ) (i:Fin M) :
    xcn F P m B L T H M u τ C c D σ z i =
      (xar B L τ C:ℂ)*
        ∑ d ∈ P.support,∑ a,∑ b,
          ((xak (xaa B) (xai (m d) B b)
            (u+(i.val+1)):ℝ):ℂ)*star (z (u+(i.val+1)))*
            xcx F P d (m d) B T H M u (c d) (D d) σ z i a b:=by
  rw [xgt]
  have hpoint (j:ℕ) :
      (if H < j ∧ j < min T (M-i.val) then
        (xbp F P m B L j τ C c D T σ
          (xaS B (u+(i.val+1)))
          (xaS B (u+(i.val+1)+j)):ℂ)*
          star (z (u+(i.val+1)))*z (u+(i.val+1)+j) else 0) =
      (xar B L τ C:ℂ)*
        ∑ d ∈ P.support,∑ a,∑ b,
          ((xak (xaa B) (xai (m d) B b)
            (u+(i.val+1)):ℝ):ℂ)*star (z (u+(i.val+1)))*
          (((xaT H (min T (M-i.val)) (fun k =>
            xaE P d (m d) B k (c d) (D d) T σ a b/(k:ℝ)) j:ℝ):ℂ)*
            (F j:ℂ)*(z (u+(i.val+1)+j)*
              (xak (xaa B) (xai (m d) B a)
                (u+(i.val+1)+j):ℂ))):=by
    by_cases hj:H < j ∧ j < min T (M-i.val)
    · rw [if_pos hj,xgp F P m B L j τ C c D T σ
        (by omega) (by omega)]
      simp only [xaT,if_pos hj]
      push_cast
      simp only [mul_sum,sum_mul]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      ring
    · simp only [xaT,if_neg hj,Complex.ofReal_zero,zero_mul,mul_zero,sum_const_zero]
  simp_rw [hpoint]
  rw [← mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← mul_sum]
  rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
abbrev xdc (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ):=
  Σ d:P.support,Fin (m d.val) × Fin (m d.val)
theorem xgs (F:ℕ → ℝ) (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B L T H M u:ℕ) (τ C:ℝ)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (D:(Fin 4 →₀ ℕ) → ℕ) (σ:ℝ)
    (z:ℕ → ℂ) (i:Fin M) :
    xcn F P m B L T H M u τ C c D σ z i =
      ∑ e:xdc P m,
        ((xar B L τ C:ℂ)*
          (xak (xaa B) (xai (m e.1.val) B e.2.2)
            (u+(i.val+1)):ℂ)*star (z (u+(i.val+1))))*
          xcx F P e.1.val (m e.1.val) B T H M u
            (c e.1.val) (D e.1.val) σ z i e.2.1 e.2.2:=by
  rw [xgr]
  simp only [xdc,Fintype.sum_sigma,Fintype.sum_prod_type]
  rw [sum_coe_sort P.support (fun d => ∑ a:Fin (m d),∑ b:Fin (m d),
    ((xar B L τ C:ℂ)*
      (xak (xaa B) (xai (m d) B b)
        (u+(i.val+1)):ℂ)*star (z (u+(i.val+1))))*
      xcx F P d (m d) B T H M u (c d) (D d) σ z i a b)]
  simp only [mul_sum]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xbC {M:ℕ} (K:Fin M → Fin M → ℝ)
    (z:Fin M → ℂ) (i:Fin M):ℂ:=
  ∑ k,if i < k then (K i k:ℂ)*star (z i)*z k else 0
theorem xfT {M:ℕ} (K:Fin M → Fin M → ℝ)
    (hK : ∀ i k,K i k = K k i) (hdiag : ∀ i,K i i = 0) (z:Fin M → ℂ) :
    xal K z = (∑ i,xbC K z i)+star (∑ i,xbC K z i):=by
  have hback:star (∑ i,xbC K z i) =
      ∑ i,∑ k,if k < i then (K i k:ℂ)*star (z i)*z k else 0:=by
    simp only [xbC,star_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    by_cases h:k < i
    · simp only [if_pos h,star_mul,Complex.star_def,Complex.conj_ofReal,starRingEnd_self_apply]
      rw [hK k i]
      ring
    · simp only [if_neg h,star_zero]
  rw [hback]
  simp only [xal,xbC,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  rcases lt_trichotomy i k with h | rfl | h
  · simp [h,not_lt_of_ge h.le]
  · simp [hdiag]
  · simp [h,not_lt_of_ge h.le]
theorem xiu {M:ℕ} (hM:0 < M)
    (K:Fin M → Fin M → ℝ) (hK : ∀ i k,K i k = K k i)
    (hdiag : ∀ i,K i i = 0) (z:Fin M → ℂ) :
    (‖xal K z‖/(M:ℝ))^2 ≤
      (4/(M:ℝ))*(∑ i,‖xbC K z i‖^2):=by
  have hMr:(0:ℝ) < M:=by exact_mod_cast hM
  have hn : ‖xal K z‖ ≤ 2*‖∑ i,xbC K z i‖:=by
    rw [xfT K hK hdiag]
    exact (norm_add_le _ _).trans_eq (by rw [norm_star]; ring)
  have hs:=xea (univ:Finset (Fin M))
    (fun _ => (1:ℂ)) (xbC K z) (C:=1) (by simp)
  simp only [one_mul,card_univ,Fintype.card_fin,one_pow,mul_one] at hs
  have hsq:=pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hMr)).mpr
  field_simp
  nlinarith
theorem xlu {M:ℕ} (hM:0 < M) (S:Finset ℕ)
    (K:ℕ → Fin M → Fin M → ℝ) (z:ℕ → Fin M → ℂ)
    (hK : ∀ u i k,K u i k = K u k i) (hdiag : ∀ u i,K u i i = 0)
    {X δ:ℝ} (hX:0 < X)
    (hrow : ∀ i,(1/X)*(∑ u ∈ S,‖xbC (K u) (z u) i‖^2) ≤ δ) :
    (1/X)*(∑ u ∈ S,(‖xal (K u) (z u)‖/(M:ℝ))^2) ≤ 4*δ:=by
  have hMr:(0:ℝ) < M:=by exact_mod_cast hM
  calc
    _ ≤ (1/X)*(∑ u ∈ S,(4/(M:ℝ))*∑ i,‖xbC (K u) (z u) i‖^2):=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun u _ =>
        xiu hM (K u) (hK u) (hdiag u) (z u))) (by positivity)
    _ = (4/(M:ℝ))*∑ i,(1/X)*(∑ u ∈ S,‖xbC (K u) (z u) i‖^2):=by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro u _
      ring
    _ ≤ (4/(M:ℝ))*∑ _i:Fin M,δ:=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hrow i)) (by positivity)
    _ = _:=by simp; field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology
noncomputable def xbc (F:ℕ → ℝ) (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B L T H M u:ℕ) (τ C:ℝ)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (D:(Fin 4 →₀ ℕ) → ℕ) (σ:ℝ)
    (i k:Fin M):ℝ:=
  xbh F P m B L T H M τ C c D σ i k
    ⟨xaS B (u+(i.val+1)),by simp [xaS]⟩
    ⟨xaS B (u+(k.val+1)),by simp [xaS]⟩
theorem xgl (F:ℕ → ℝ) (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B L T H M u:ℕ) (τ C:ℝ)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (D:(Fin 4 →₀ ℕ) → ℕ) (σ:ℝ) (i:Fin M) :
    xbc F P m B L T H M u τ C c D σ i i = 0:=by
  simp only [xbc,xbh,lt_self_iff_false,ite_false]
theorem xgm (F:ℕ → ℝ) (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4 →₀ ℕ) → ℕ) (B L T H M u:ℕ) (τ C:ℝ)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (D:(Fin 4 →₀ ℕ) → ℕ) (σ:ℝ) (i k:Fin M) :
    xbc F P m B L T H M u τ C c D σ i k =
      xbc F P m B L T H M u τ C c D σ k i:=by
  rcases lt_trichotomy i k with h | rfl | h
  · simp only [xbc,xbh,h,not_lt_of_ge h.le,ite_true,ite_false]
  · rfl
  · simp only [xbc,xbh,h,not_lt_of_ge h.le,ite_true,ite_false]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xfS {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K:ι → ι → ℝ) (z:ι → ℂ) (hz : ∀ i,‖z i‖ ≤ 2) :
    ‖xal K z‖ ≤ 16*xco K:=by
  classical
  apply xfV K (xco K) _ z hz
  intro f g hf hg
  apply xjz K (xco K) _ f g hf hg
  intro s t
  exact le_sup' (fun st:(ι → Bool) × (ι → Bool) =>
    |xaw K (fun i => cutSign (st.1 i)) (fun j => cutSign (st.2 j))|)
    (mem_univ (s,t))
theorem xdP (M:ℕ) (K:Fin M → Fin M → ℝ)
    (z:Fin M → ℂ) (hz : ∀ i,‖z i‖ ≤ 2) :
    |(xal K z).re|/(M:ℝ) ≤ 16*xbK K:=by
  have h:=(Complex.abs_re_le_norm (xal K z)).trans
    (xfS K z hz)
  have hd:=div_le_div_of_nonneg_right h (Nat.cast_nonneg M:(0:ℝ) ≤ M)
  simpa only [xbK,Fintype.card_fin,mul_div_assoc] using hd
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xfX {ι:Type*} [Fintype ι]
    (K J:ι → ι → ℝ) (z:ι → ℂ) :
    xal (fun i k => K i k-J i k) z = xal K z-xal J z:=by
  simp only [xal,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
theorem xiw {M:ℕ} (hM:0 < M)
    (K J:Fin M → Fin M → ℝ) (z:Fin M → ℂ) (hz : ∀ i,‖z i‖ ≤ 2) :
    |(xal K z).re|/(M:ℝ) ≤ |(xal J z).re|/(M:ℝ)+
      16*xbK (fun i k => K i k-J i k):=by
  have h:=xdP M (fun i k => K i k-J i k) z hz
  rw [xfX,Complex.sub_re] at h
  have ht : |(xal K z).re| ≤
      |(xal K z).re-(xal J z).re|+|(xal J z).re|:=by
    simpa only [sub_add_cancel] using abs_add_le
      ((xal K z).re-(xal J z).re) (xal J z).re
  apply (div_le_div_of_nonneg_right ht (by positivity:(0:ℝ) ≤ M)).trans
  rw [add_div]
  linarith
theorem xhu {ι:Type*} (S:Finset ι) (f:ι → ℂ)
    {X t δ:ℝ} (hX:0 < X) (ht:0 < t) (hcard:(S.card:ℝ) ≤ 2*X)
    (hsquare:(1/X)*(∑ i ∈ S,‖f i‖^2) ≤ δ) :
    (1/X)*(∑ i ∈ S,‖f i‖) ≤ 2*t+δ/(4*t):=by
  have hp (i:ι) : ‖f i‖ ≤ t+‖f i‖^2/(4*t):=by
    have hh : ‖f i‖*(4*t) ≤ t*(4*t)+‖f i‖^2:=by
      nlinarith [sq_nonneg (‖f i‖-2*t)]
    have hd:=(le_div_iff₀ (by positivity:0 < 4*t)).mpr hh
    exact hd.trans_eq (by field_simp)
  calc
    _ ≤ (1/X)*(∑ i ∈ S,(t+‖f i‖^2/(4*t))):=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hp i)) (by positivity)
    _ = ((S.card:ℝ)/X)*t+((1/X)*(∑ i ∈ S,‖f i‖^2))/(4*t):=by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div]
      ring
    _ ≤ 2*t+δ/(4*t):=by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_right _ ht.le
        exact (div_le_iff₀ hX).mpr hcard
      · exact div_le_div_of_nonneg_right hsquare (by positivity)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xhV {M T:ℕ} (hM:0 < M) (hT:0 < T)
    {D:ℝ} (hD:0 ≤ D) (K:Fin M → Fin M → ℝ)
    (hK : ∀ i k,|K i k| ≤ xce T D i k) :
    xbK K ≤ 2*D*Real.exp 24:=by
  apply (xem K).trans
  have hMr:(0:ℝ) < M:=by exact_mod_cast hM
  unfold xdo
  simp only [Fintype.card_fin]
  apply (div_le_iff₀ hMr).mpr
  calc
    _ ≤ ∑ i:Fin M,∑ k:Fin M,xce T D i k:=
      sum_le_sum (fun i _ => sum_le_sum (fun k _ => hK i k))
    _ ≤ ∑ _i:Fin M,2*D*Real.exp 24:=sum_le_sum (fun i _ => xhW hT hD i)
    _ = _:=by simp; ring
theorem xgJ
    (hM:PublishedInputs.xaf)
    (hMP:PublishedInputs.xag)
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d,0 < m d)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ) (hc : ∀ d,c d 0 = xaj (1/2))
    (D:(Fin 4 →₀ ℕ) → ℕ) {η:ℝ} (hη:0 < η) :
    ∃ K:ℝ,0 ≤ K ∧ ∀ᶠ B:ℕ in atTop,∀ (L T H M u:ℕ) (τ C σ:ℝ),
      0 < T → 0 < M → Real.log (T:ℝ) ≤ (B:ℝ)/10 → η*T ≤ H → |σ| ≤ 3 →
      ∀ z:Fin M → ℂ,(∀ i,‖z i‖ ≤ 2) →
      |(xal (xbc Zaa P m B L T H M u τ C c D σ) z).re|/(M:ℝ) ≤ K:=by
  obtain ⟨V,hV,hbound⟩:=xdR hM hMP P m hm c hc D
  obtain ⟨R,hR,hroot⟩:=xek hM
  let E:=R*V/η
  have hE:0 ≤ E:=by dsimp [E]; positivity
  refine ⟨32*E*Real.exp 24,by positivity,?_⟩
  filter_upwards [hbound,hroot] with B hb hr
  intro L T H M u τ C σ hT hMp hlog hH hσ z hz
  apply (xdP M _ z hz).trans
  have hcut:xbK (xbc Zaa P m B L T H M u τ C c D σ) ≤
      2*E*Real.exp 24:=by
    apply xhV hMp hT hE
    intro i k
    exact xgy hMP P m B L T H M τ C c D hT hη hV
      (hr L τ C) hH (fun j _ _ => hb j T σ (by exact_mod_cast hT) hlog hσ) i k _ _
  exact (mul_le_mul_of_nonneg_left hcut (by norm_num:(0:ℝ) ≤ 16)).trans_eq (by ring)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xky {X:ℝ} (hX:1 ≤ X) (K U:ℕ)
    (hU:(U:ℝ) ≤ ((K:ℝ)+1)*X) :
    range U ⊆ range ⌈2*X⌉₊ ∪ (Icc 2 K).biUnion (fun k:ℕ => Ico ⌈(k:ℝ)*X⌉₊ ⌊2*((k:ℝ)*X)⌋₊):=by
  have hXp:0 < X:=by linarith
  intro u hu
  by_cases hsmall:u < ⌈2*X⌉₊
  · exact mem_union_left _ (mem_range.mpr hsmall)
  apply mem_union_right
  let k:=⌊(u:ℝ)/X⌋₊
  have h2u:2*X ≤ (u:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast le_of_not_gt hsmall)
  have hk2:2 ≤ k:=by
    apply Nat.le_floor
    change (2:ℝ) ≤ (u:ℝ)/X
    exact (le_div_iff₀ hXp).mpr h2u
  have hu' : (u:ℝ) < ((K:ℝ)+1)*X:=(by exact_mod_cast mem_range.mp hu:(u:ℝ) < U).trans_le hU
  have hkK:k ≤ K:=by
    have hh:k < K+1:=(Nat.floor_lt (by positivity:0 ≤ (u:ℝ)/X)).mpr (by
      rw [Nat.cast_add,Nat.cast_one]
      exact (div_lt_iff₀ hXp).mpr hu')
    omega
  have hku:(k:ℝ)*X ≤ u:=(le_div_iff₀ hXp).mp (Nat.floor_le (by positivity))
  have huk:(u:ℝ) < ((k:ℝ)+1)*X:=(div_lt_iff₀ hXp).mp (Nat.lt_floor_add_one ((u:ℝ)/X))
  have hk2r:(2:ℝ) ≤ k:=by exact_mod_cast hk2
  have hupper:(u:ℝ)+1 ≤ 2*((k:ℝ)*X):=by nlinarith
  have huupper:u+1 ≤ ⌊2*((k:ℝ)*X)⌋₊:=Nat.le_floor (by simpa only [Nat.cast_add,Nat.cast_one] using hupper)
  exact mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨hk2,hkK⟩,
    mem_Ico.mpr ⟨Nat.ceil_le.mpr hku,by omega⟩⟩
theorem xkz {X D:ℝ} (hX:1 ≤ X) (hD:0 ≤ D)
    (K U:ℕ) (hU:(U:ℝ) ≤ ((K:ℝ)+1)*X)
    (f:ℕ → ℝ) (hf : ∀ u,0 ≤ f u) (hcap : ∀ u,f u ≤ D) :
    (∑ u ∈ range U,f u) ≤ (2*X+1)*D+
      ∑ k ∈ Icc 2 K,∑ u ∈ Ico ⌈(k:ℝ)*X⌉₊ ⌊2*((k:ℝ)*X)⌋₊,f u:=by
  calc
    _ ≤ ∑ u ∈ range ⌈2*X⌉₊ ∪ (Icc 2 K).biUnion
        (fun k:ℕ => Ico ⌈(k:ℝ)*X⌉₊ ⌊2*((k:ℝ)*X)⌋₊),f u:=
      sum_le_sum_of_subset_of_nonneg (xky hX K U hU) (fun u _ _ => hf u)
    _ ≤ (∑ u ∈ range ⌈2*X⌉₊,f u)+
        ∑ u ∈ (Icc 2 K).biUnion (fun k:ℕ => Ico ⌈(k:ℝ)*X⌉₊ ⌊2*((k:ℝ)*X)⌋₊),f u:=
      xfa _ _ f hf
    _ ≤ (2*X+1)*D+∑ k ∈ Icc 2 K,∑ u ∈ Ico ⌈(k:ℝ)*X⌉₊ ⌊2*((k:ℝ)*X)⌋₊,f u:=by
      apply add_le_add
      · have hh:(∑ u ∈ range ⌈2*X⌉₊,f u) ≤ (⌈2*X⌉₊ : ℝ)*D:=
          (sum_le_sum (fun u _ => hcap u)).trans_eq (by simp)
        exact hh.trans (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by linarith:0 ≤ 2*X)).le hD)
      · exact xln _ _ f hf
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xiN
    (T:ℕ → ℕ) (scale:ℕ → ℝ) (hT : ∀ᶠ B in atTop,0 < T B)
    (hscale:Tendsto scale atTop atTop)
    (f:ℕ → ℕ → (ℕ → ℝ) → ℕ → ℝ) {C D:ℝ} (hC:0 < C) (hD:0 ≤ D)
    (hpos : ∀ B n σ,(∀ u,|σ u| ≤ 3) → ∀ u,0 ≤ f B n σ u)
    (hcap : ∀ᶠ B in atTop,∀ n σ,(∀ u,|σ u| ≤ 3) → ∀ u,f B n σ u ≤ D)
    (hlocal : ∀ a:ℝ,0 < a → ∀ ε:ℝ,0 < ε → ∀ᶠ B in atTop,∀ᶠ n in atTop,
      ∀ σ,(∀ u,|σ u| ≤ 3) →
      (1/(a*(T B+1)*scale n))*(∑ u ∈ Ico ⌈a*(T B+1)*scale n⌉₊ ⌊2*(a*(T B+1)*scale n)⌋₊,
        f B n σ u) < ε) :
    ∀ ε:ℝ,0 < ε → ∀ᶠ B in atTop,∀ᶠ n in atTop,
      ∀ σ,(∀ u,|σ u| ≤ 3) →
      (∑ u ∈ range ⌊C*T B*scale n⌋₊,f B n σ u)/(T B*scale n) < ε:=by
  intro ε hε
  let a:=ε/(16*(D+1))
  have ha:0 < a:=by dsimp [a]; positivity
  let K:=⌈C/a⌉₊
  let S:=Icc 2 K
  let V:ℝ:=∑ k ∈ S,(k:ℝ)
  have hV:0 ≤ V:=sum_nonneg (fun k _ => Nat.cast_nonneg k)
  let ν:=ε/(16*a*(V+1))
  have hν:0 < ν:=by dsimp [ν]; positivity
  have haD:4*a*D ≤ ε/4:=by
    have hh:D/(D+1) ≤ 1:=(div_le_one (by linarith:0 < D+1)).mpr (by linarith)
    calc
      4*a*D = (ε/4)*(D/(D+1)):=by dsimp [a]; field_simp; ring
      _ ≤ (ε/4)*1:=mul_le_mul_of_nonneg_left hh (by positivity)
      _ = ε/4:=mul_one _
  have hνV:2*a*V*ν < ε/4:=by
    have hh:V/(V+1) < 1:=(div_lt_one (by linarith:0 < V+1)).mpr (by linarith)
    calc
      2*a*V*ν = (ε/8)*(V/(V+1)):=by dsimp [ν]; field_simp; ring
      _ < (ε/8)*1:=mul_lt_mul_of_pos_left hh (by positivity)
      _ < ε/4:=by linarith
  have hlocals (k:ℕ) (hk:k ∈ S):=hlocal (k*a)
    (mul_pos (by exact_mod_cast (show 0 < k by have:=(mem_Icc.mp hk).1; omega)) ha) ν hν
  filter_upwards [hT,hcap,(eventually_all_finset S).mpr hlocals] with B hTB hcapB hlocalB
  have hTr:(1:ℝ) ≤ T B:=by exact_mod_cast hTB
  filter_upwards [(eventually_all_finset S).mpr hlocalB,
    hscale.eventually_gt_atTop (max (1/a) (4*D/ε))] with n hn hsc
  have hsc0:0 < scale n:=(lt_of_lt_of_le (by positivity:0 < 1/a) (le_max_left _ _)).trans hsc
  let Y:=(T B:ℝ)*scale n
  let X:=a*((T B:ℝ)+1)*scale n
  have hY:0 < Y:=by dsimp [Y]; positivity
  have hX:1 ≤ X:=by
    have hs:1/a < scale n:=(le_max_left _ _).trans_lt hsc
    have hs' : 1 < a*scale n:=(div_lt_iff₀ ha).mp hs |>.trans_eq (mul_comm _ _)
    dsimp [X]
    nlinarith [mul_nonneg ha.le hsc0.le]
  have hXY:X/Y ≤ 2*a:=by
    apply (div_le_iff₀ hY).mpr
    dsimp [X,Y]
    nlinarith [mul_nonneg ha.le hsc0.le]
  have hround:D/Y < ε/4:=by
    have hs:4*D/ε < scale n:=(le_max_right _ _).trans_lt hsc
    have hs' : 4*D < scale n*ε:=(div_lt_iff₀ hε).mp hs
    apply (div_lt_iff₀ hY).mpr
    dsimp [Y]
    nlinarith [mul_nonneg (show 0 ≤ (T B:ℝ)-1 by linarith) hsc0.le]
  intro σ hσ
  have hU:(⌊C*T B*scale n⌋₊ : ℝ) ≤ ((K:ℝ)+1)*X:=by
    have hK:C ≤ (K:ℝ)*a:=(div_le_iff₀ ha).mp (Nat.le_ceil (C/a))
    calc
      (⌊C*T B*scale n⌋₊ : ℝ) ≤ C*T B*scale n:=Nat.floor_le (by positivity)
      _ ≤ ((K:ℝ)*a)*((T B:ℝ)+1)*scale n:=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hK (le_add_of_nonneg_right zero_le_one)
            (Nat.cast_nonneg _) (by positivity)) hsc0.le
      _ = (K:ℝ)*X:=by dsimp [X]; ring
      _ ≤ ((K:ℝ)+1)*X:=mul_le_mul_of_nonneg_right (by linarith) (by linarith [hX])
  have hcover:=xkz hX hD K ⌊C*T B*scale n⌋₊ hU
    (f B n σ) (hpos B n σ hσ) (hcapB n σ hσ)
  have hsum:(∑ k ∈ S,∑ u ∈ Ico ⌈(k:ℝ)*X⌉₊ ⌊2*((k:ℝ)*X)⌋₊,f B n σ u) ≤ V*X*ν:=by
    calc
      _ ≤ ∑ k ∈ S,((k:ℝ)*X)*ν:=by
        apply sum_le_sum
        intro k hk
        have hk0:(0:ℝ) < k:=by exact_mod_cast (show 0 < k by have:=(mem_Icc.mp hk).1; omega)
        have hh:=(hn k hk σ hσ).le
        have heq:(k:ℝ)*a*(T B+1)*scale n = (k:ℝ)*X:=by dsimp [X]; ring
        rw [heq] at hh
        exact (div_le_iff₀ (mul_pos hk0 (by linarith:0 < X))).mp (by simpa only [one_div_mul_eq_div] using hh) |>.trans_eq (mul_comm _ _)
      _ = V*X*ν:=by dsimp [V]; rw [sum_mul,sum_mul]
  apply (div_le_div_of_nonneg_right (hcover.trans (add_le_add le_rfl hsum)) hY.le).trans_lt
  calc
    ((2*X+1)*D+V*X*ν)/Y = 2*D*(X/Y)+D/Y+(V*ν)*(X/Y):=by ring
    _ ≤ 4*a*D+D/Y+2*a*V*ν:=by
      have hh₁:=mul_le_mul_of_nonneg_left hXY (mul_nonneg (by norm_num:(0:ℝ) ≤ 2) hD)
      have hh₂:=mul_le_mul_of_nonneg_left hXY (mul_nonneg hV hν.le)
      nlinarith
    _ < ε:=by linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
def ShortBound:Prop:=
  ∀ {J:ℕ} (hJ:0 < J) (ζ:Fin (J-1) → ℂ) (hζ : ∀ i,‖ζ i‖≤1) (μ:ℂ) (hμ : ‖μ‖≤1)
    (hmean : ∀ D:ℝ,0 < D → Tendsto (xbo J ζ μ D) atTop (𝓝 0))
    (P:ℕ → Finset ℕ) (hP : ∀ B p,p ∈ P B → p.Prime)
    (t:ℕ → ℕ → ℝ) (ht : ∀ B p,p ∈ P B → 0 ≤ t B p ∧ t B p ≤ 1)
    {q:ℕ} [NeZero q] (A scale H:ℕ → ℝ) (hA : ∀ B,0 < A B)
    (hscale:Tendsto scale atTop atTop) (hH:Tendsto H atTop atTop),
    ∀ ε:ℝ,0 < ε → ∀ᶠ B in atTop,∀ᶠ n in atTop,
      ∀ χ:DirichletCharacter ℂ q,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖xca (fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (xbU (P B) (t B)) χ (H B) z‖^2) < ε
theorem xlZ
    (hKMT:ShortBound) (hM:xaf)
    {J:ℕ} (hJ:0 < J) (ζ:Fin (J-1) → ℂ) (hζ : ∀ i,‖ζ i‖≤1) (μ:ℂ) (hμ : ‖μ‖≤1)
    (hmean : ∀ D:ℝ,0 < D → Tendsto (xbo J ζ μ D) atTop (𝓝 0))
    (P:ℕ → Finset ℕ) (hP : ∀ B p,p ∈ P B → p.Prime)
    (t:ℕ → ℕ → ℝ) (ht : ∀ B p,p ∈ P B → 0 ≤ t B p ∧ t B p ≤ 1)
    {q:ℕ} [NeZero q] (A scale H:ℕ → ℝ) (hA : ∀ B,0 < A B)
    (hscale:Tendsto scale atTop atTop) (hH:Tendsto H atTop atTop) :
    ∀ ε:ℝ,0 < ε → ∀ᶠ B in atTop,∀ᶠ n in atTop,
      ∀ r:(ZMod q)ˣ,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖xao (fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (xbU (P B) (t B)) r (H B) z‖^2) < ε:=by
  have hb:=hKMT hJ ζ hζ μ hμ hmean
    P hP t ht (q:=q) A scale H hA hscale hH
  intro ε hε
  filter_upwards [hb (ε/2) (half_pos hε),hH.eventually_gt_atTop 0] with B hb hHB
  have hX:Tendsto (fun n => A B*scale n) atTop atTop:=hscale.const_mul_atTop (hA B)
  filter_upwards [hb,hX.eventually_gt_atTop 0] with n hb hXn
  intro r
  have he:=xlR
    (fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
    (xbU (P B) (t B)) r hHB hXn
  have hφ:(0:ℝ) < q.totient:=by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hc:(Fintype.card (DirichletCharacter ℂ q):ℝ) = q.totient:=by
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  have hs:=sum_le_sum (s:=univ) (fun χ _ => (hb χ).le)
  have hh:=he.trans (mul_le_mul_of_nonneg_left hs (by positivity:(0:ℝ) ≤ 1/(q.totient:ℝ)))
  simp only [sum_const,card_univ,nsmul_eq_mul,hc] at hh
  have hid:(1/(q.totient:ℝ))*((q.totient:ℝ)*(ε/2)) = ε/2:=by field_simp
  rw [hid] at hh
  exact hh.trans_lt (by linarith)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem xlX
    (hKMT:ShortBound) (hM:xaf)
    {J:ℕ} (hJ:0 < J) (ζ:Fin (J-1) → ℂ) (hζ : ∀ i,‖ζ i‖≤1) (μ:ℂ) (hμ : ‖μ‖≤1)
    (hmean : ∀ D:ℝ,0 < D → Tendsto (xbo J ζ μ D) atTop (𝓝 0))
    (Q:ℕ → Finset ℕ) (hQ : ∀ B p,p ∈ Q B → p.Prime)
    (V:Finset ℕ) (a:ℕ → ℝ)
    {q:ℕ} [NeZero q] (A scale H:ℕ → ℝ) (hA : ∀ B,0 < A B)
    (hscale:Tendsto scale atTop atTop) (hH:Tendsto H atTop atTop) :
    ∀ ε:ℝ,0 < ε → ∀ᶠ B in atTop,∀ᶠ n in atTop,∀ r:(ZMod q)ˣ,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖xao (fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (xak (Q B) (fun x => ∑ v ∈ V,a v*xbr (Q B) B v x))
          r (H B) z‖^2) < ε:=by
  intro ε hε
  let K:=∑ v ∈ V,|a v|^2
  have hK:0 ≤ K:=sum_nonneg (fun _ _ => sq_nonneg _)
  let δ:=ε/(K*(V.card:ℝ)+1)
  have hδ:0 < δ:=div_pos hε (by positivity)
  have hsmall v (_:v ∈ V):=xlZ hKMT hM hJ ζ hζ μ hμ hmean
    Q hQ (fun B p => (1+(p:ℝ)^(-(v:ℝ)/(B:ℝ)))/2)
    (fun B p hp => xiZ (hQ B) (Nat.cast_nonneg B) (Nat.cast_nonneg v) p hp)
    (q:=q) A scale H hA hscale hH δ hδ
  filter_upwards [(eventually_all_finset V).mpr hsmall,hH.eventually_gt_atTop 0] with B hB hHB
  have hX:=hscale.const_mul_atTop (hA B)
  filter_upwards [(eventually_all_finset V).mpr hB,hX.eventually_gt_atTop 0] with n hn hXn
  intro r
  let E:=fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)
  let w:=fun v => xbU (Q B) (fun p => (1+(p:ℝ)^(-(v:ℝ)/(B:ℝ)))/2)
  have he:=xhs V (fun v => (a v:ℂ))
    (fun v z => xao E ζ μ (w v) r (H B) z) hXn
    (fun v _ => xcI E ζ μ (w v) r hHB _ _)
    (fun v _ => (xii E ζ μ (w v) r (H B)).aestronglyMeasurable)
  simp only [Complex.norm_real,Real.norm_eq_abs] at he
  have hs:=sum_le_sum (s:=V) (fun v hv => (hn v hv r).le)
  have hb:=he.trans (mul_le_mul_of_nonneg_left hs hK)
  simp only [sum_const,nsmul_eq_mul] at hb
  have hδid:(K*(V.card:ℝ)+1)*δ = ε:=by dsimp [δ]; field_simp
  have hfinal:K*((V.card:ℝ)*δ) < ε:=by nlinarith
  simp_rw [xlW]
  exact hb.trans_lt hfinal
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem xlV
    (hKMT:ShortBound) (hM:xaf)
    (hSD:xaA) (hSW:xaC)
    (hMP:xag)
    {J:ℕ} (hJ:0 < J) (ζ:Fin (J-1) → ℂ) (hζ : ∀ i,‖ζ i‖ = 1)
    (μ:ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D:ℝ,0 < D → Tendsto (xbo J ζ μ D) atTop (𝓝 0))
    {m:ℕ} (hm:0 < m) (d:Fin m)
    {q:ℕ} [NeZero q] (A scale H:ℕ → ℝ) (hA : ∀ B,0 < A B)
    (hscale:Tendsto scale atTop atTop) (hH:Tendsto H atTop atTop) :
    ∀ ε:ℝ,0 < ε → ∀ᶠ B in atTop,∀ᶠ n in atTop,∀ r:(ZMod q)ˣ,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖xao (fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (xak (xaa B) (xai m B d)) r (H B) z‖^2) < ε:=by
  intro ε hε
  obtain ⟨P,hP⟩:=xiT hSD hSW hM hMP hm d
    (show 0 < ε/384 by positivity)
  have hpoly:=xlX hKMT hM hJ ζ (fun i => (hζ i).le) μ hμ hmean
    xaa xbz (range (P.natDegree+1)) P.coeff
    (q:=q) A scale H hA hscale hH (ε/8) (by positivity)
  filter_upwards [hP,hpoly,hH.eventually_ge_atTop 1] with B hPB hpolyB hHB
  have herr:=xlY ζ hζ μ hμ (xaa B) (xbz B)
    (xai m B d)
    (fun x => ∑ v ∈ range (P.natDegree+1),P.coeff v*xbr (xaa B) B v x)
    hHB (hA B) scale hscale (q:=q) (show 0 < ε/16 by positivity)
  have hX:=hscale.const_mul_atTop (hA B)
  filter_upwards [hpolyB,herr,hX.eventually_gt_atTop 0] with n hpolyN herrN hXn
  intro r
  have he:=xlS
    (fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
    (xak (xaa B) (xai m B d))
    (xak (xaa B)
      (fun x => ∑ v ∈ range (P.natDegree+1),P.coeff v*xbr (xaa B) B v x))
    r (by linarith:0 < H B) hXn
  have hp:=hpolyN r
  have hr:=herrN (fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)) r
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem xhw
    (hKMT:ShortBound) (hM:xaf)
    (hSD:xaA) (hSW:xaC)
    (hMP:xag)
    {J:ℕ} (hJ:0 < J) (ζ:Fin (J-1) → ℂ) (hζ : ∀ i,‖ζ i‖ = 1)
    (μ:ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D:ℝ,0 < D → Tendsto (xbo J ζ μ D) atTop (𝓝 0))
    {m:ℕ} (hm:0 < m) (b:Fin m)
    {d e:ℕ} (hd:0 < d) [NeZero e] (a:ℕ) (ha:a.Coprime e)
    (A scale H:ℕ → ℝ) (hA : ∀ B,0 < A B)
    (hscale:Tendsto scale atTop atTop) (hH:Tendsto H atTop atTop) :
    ∀ ε:ℝ,0 < ε → ∀ᶠ B in atTop,∀ᶠ n in atTop,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖xat (fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (xak (xaa B) (xai m B b))
          ((d*a:ℕ):ZMod (d*e)) (H B) z‖^2) < ε:=by
  have hdR:(0:ℝ) < d:=by exact_mod_cast hd
  have hH' : Tendsto (fun B => H B/(d:ℝ)) atTop atTop:=by
    simpa only [div_eq_mul_inv,mul_comm] using hH.const_mul_atTop (inv_pos.mpr hdR)
  have hu:=xlV hKMT hM hSD hSW hMP hJ ζ hζ μ hμ hmean hm b
    (q:=e) (fun B => A B/d) scale (fun B => H B/d)
    (fun B => div_pos (hA B) hdR) hscale hH'
  have hbin:=hscale.eventually (xfD J hJ
    (fun i:Fin (J-1) => i.val+1) (fun _ => by omega) ζ hd.ne')
  have hw:=xfk hd.ne' (fun B => xai m B b)
  intro ε hε
  filter_upwards [hu ε hε,hH.eventually_gt_atTop 0,hw] with B hB hHB hwB
  have hX:=hscale.const_mul_atTop (hA B)
  filter_upwards [hB,hbin,hX.eventually_gt_atTop 0] with n hn hbn hXn
  have he:=xjE
    (fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
    (xak (xaa B) (xai m B b))
    (xak (xaa B) (xai m B b)) 1 hd e a
    ⟨by norm_num,by exact_mod_cast hd⟩ (fun k => by simpa only [one_mul] using hwB k) hbn hHB hXn
  have hh:=hn (ZMod.unitOfCoprime a ha)
  have hxd:A B*scale n/(d:ℝ) = (A B/d)*scale n:=by ring
  simp only [hxd] at he
  have hu' : (1/((A B/d)*scale n))*(∫ z in ((A B/d)*scale n)..2*((A B/d)*scale n),
      ‖xat (fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
        (xak (xaa B) (xai m B b))
        (a:ZMod e) (H B/d) z‖^2) < ε:=by
    simpa only [← xjI,ZMod.coe_unitOfCoprime] using hh
  exact he.trans_lt hu'
theorem xdD
    (hKMT:ShortBound) (hM:xaf)
    (hSD:xaA) (hSW:xaC)
    (hMP:xag)
    {J:ℕ} (hJ:0 < J) (ζ:Fin (J-1) → ℂ) (hζ : ∀ i,‖ζ i‖ = 1)
    (μ:ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D:ℝ,0 < D → Tendsto (xbo J ζ μ D) atTop (𝓝 0))
    {m:ℕ} (hm:0 < m) (b:Fin m)
    {q:ℕ} [NeZero q] (A scale H:ℕ → ℝ) (hA : ∀ B,0 < A B)
    (hscale:Tendsto scale atTop atTop) (hH:Tendsto H atTop atTop) :
    ∀ ε:ℝ,0 < ε → ∀ᶠ B in atTop,∀ᶠ n in atTop,∀ r:ZMod q,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖xat (fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (xak (xaa B) (xai m B b)) r (H B) z‖^2) < ε:=by
  intro ε hε
  have hr (r:ZMod q) : ∀ᶠ B in atTop,∀ᶠ n in atTop,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖xat (fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (xak (xaa B) (xai m B b)) r (H B) z‖^2) < ε:=by
    obtain ⟨d,e,a,hd,he,hq,hr,ha⟩:=xjL r
    subst q
    let:NeZero e:=⟨he.ne'⟩
    rw [hr]
    exact xhw hKMT hM hSD hSW hMP hJ ζ hζ μ hμ hmean
      hm b hd a ha A scale H hA hscale hH ε hε
  filter_upwards [eventually_all.mpr hr] with B hB
  exact eventually_all.mpr hB
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem xfi
    (hKMT:ShortBound) (hM:xaf)
    (hSD:xaA) (hSW:xaC)
    (hMP:xag)
    {J:ℕ} (hJ:0 < J) (ζ:Fin (J-1) → ℂ) (hζ : ∀ i,‖ζ i‖ = 1)
    (μ:ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D:ℝ,0 < D → Tendsto (xbo J ζ μ D) atTop (𝓝 0))
    {m:ℕ} (hm:0 < m) (b:Fin m)
    {q:ℕ} [NeZero q] (A scale:ℕ → ℝ) (H M:ℕ → ℕ) (hA : ∀ B,0 < A B)
    (hscale:Tendsto scale atTop atTop) (hH:Tendsto H atTop atTop) :
    ∀ ε:ℝ,0 < ε → ∀ᶠ B in atTop,∀ᶠ n in atTop,∀ (j:ℕ),j ≤ M B → ∀ r:ZMod q,
      (1/(A B*scale n))*(∑ u ∈ Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊,
        ‖xat (fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (xak (xaa B) (xai m B b)) r (H B) (u+j)‖^2) < ε:=by
  have hs₁:=xdD hKMT hM hSD hSW hMP
    hJ ζ hζ μ hμ hmean hm b (q:=q) A scale (fun B => (H B:ℝ)) hA hscale
    (tendsto_natCast_atTop_atTop.comp hH)
  have hs₂:=xdD hKMT hM hSD hSW hMP
    hJ ζ hζ μ hμ hmean hm b (q:=q) (fun B => 2*A B) scale (fun B => (H B:ℝ))
    (fun B => mul_pos (by norm_num) (hA B)) hscale (tendsto_natCast_atTop_atTop.comp hH)
  intro ε hε
  filter_upwards [hs₁ (ε/4) (by positivity),hs₂ (ε/4) (by positivity),hH.eventually_gt_atTop 0]
    with B h₁ h₂ hHB
  filter_upwards [h₁,h₂,(hscale.const_mul_atTop (hA B)).eventually_gt_atTop (M B)]
    with n h₁ h₂ hX
  intro j hj r
  have hX0:0 < A B*scale n:=(Nat.cast_nonneg (M B)).trans_lt hX
  let E:=fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)
  let w:=xak (xaa B) (xai m B b)
  let f:=fun z => ‖xat E ζ μ w r (H B) z‖^2
  have hi₁:=xeC E ζ μ w r (by exact_mod_cast hHB:(0:ℝ) < H B)
    (A B*scale n) (2*(A B*scale n))
  have hi₂:=xeC E ζ μ w r (by exact_mod_cast hHB:(0:ℝ) < H B)
    (2*(A B*scale n)) (4*(A B*scale n))
  have hadd:=intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
  have hh₂:(1/(2*(A B*scale n)))*(∫ z in 2*(A B*scale n)..4*(A B*scale n),f z) < ε/4:=by
    have hb:=h₂ r
    have heA:(2*A B)*scale n = 2*(A B*scale n):=by ring
    have heU:2*((2*A B)*scale n) = 4*(A B*scale n):=by ring
    rw [heU,heA] at hb
    exact hb
  have hratio:(1/(A B*scale n))*(∫ z in (A B*scale n)..4*(A B*scale n),f z) =
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),f z)+
        2*((1/(2*(A B*scale n)))*(∫ z in 2*(A B*scale n)..4*(A B*scale n),f z)):=by
    rw [← hadd]
    ring
  have hsmall:(1/(A B*scale n))*(∫ z in (A B*scale n)..4*(A B*scale n),f z) < ε:=by
    rw [hratio]
    have hh₁:=h₁ r
    change (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),f z) < ε/4 at hh₁
    linarith
  apply lt_of_le_of_lt _ hsmall
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact xjH E ζ μ w r hHB hX0 j
    ((by exact_mod_cast hj:(j:ℝ) ≤ M B).trans hX.le)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem xfQ
    (hKMT:ShortBound) (hM:xaf)
    (hSD:xaA) (hSW:xaC)
    (hMP:xag)
    {J:ℕ} (hJ:0 < J) (ζ:Fin (J-1) → ℂ) (hζ : ∀ i,‖ζ i‖ = 1)
    (μ:ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D:ℝ,0 < D → Tendsto (xbo J ζ μ D) atTop (𝓝 0))
    {m:ℕ} (hm:0 < m) (b:Fin m)
    {q:ℕ} [NeZero q] (A scale:ℕ → ℝ) (R M:ℕ → ℕ) (hA : ∀ B,0 < A B)
    (hscale:Tendsto scale atTop atTop) (hR:Tendsto R atTop atTop) :
    ∀ ε:ℝ,0 < ε → ∀ᶠ B in atTop,∀ᶠ n in atTop,∀ (j:ℕ),j ≤ M B →
      (1/(A B*scale n))*(∑ u ∈ Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊,
        ‖xbO (fun k =>
          (binLabel (fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ k-μ)*
            (xak (xaa B) (xai m B b) k:ℂ))
            q (R B) (u+j)‖^2) < ε:=by
  have hq:0 < q:=NeZero.pos q
  have hqR:Tendsto (fun B => q*R B) atTop atTop:=tendsto_atTop_mono (fun B => by nlinarith : ∀ B,R B ≤ q*R B) hR
  have hs:=xfi hKMT hM hSD hSW hMP
    hJ ζ hζ μ hμ hmean hm b (q:=q) A scale (fun B => q*R B) M hA hscale hqR
  intro ε hε
  let δ:=ε/((q:ℝ)^3+1)
  have hδ:0 < δ:=by dsimp [δ]; positivity
  filter_upwards [hs δ hδ,hR.eventually_gt_atTop 0] with B hB hRB
  filter_upwards [hB,(hscale.const_mul_atTop (hA B)).eventually_gt_atTop 0] with n hn hX
  intro j hj
  let E:=fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)
  let w:=xak (xaa B) (xai m B b)
  let g:=fun k => (binLabel E ζ k-μ)*(w k:ℂ)
  let I:=Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊
  have hpoint (u:ℕ) : ‖xbO g q (R B) (u+j)‖^2 ≤
      (q:ℝ)^2*∑ r:ZMod q,‖xat E ζ μ w r (q*R B:ℕ) (u+j)‖^2:=by
    rw [xjK E ζ μ w hq hRB,norm_mul,Complex.norm_natCast,mul_pow]
    simp only [Nat.cast_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact single_le_sum
      (f:=fun r:ZMod q => ‖xat E ζ μ w r (q*R B:ℕ) ((u:ℝ)+j)‖^2)
      (fun r _ => sq_nonneg _) (mem_univ ((u:ZMod q)+(j:ZMod q)))
  have hsum:=sum_le_sum (fun r (_:r ∈ (univ:Finset (ZMod q))) => (hn j hj r).le)
  change (∑ r:ZMod q,(1/(A B*scale n))*(∑ u ∈ I,
    ‖xat E ζ μ w r (q*R B:ℕ) (u+j)‖^2)) ≤ _ at hsum
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hsum
  calc
    _ ≤ (1/(A B*scale n))*(∑ u ∈ I,(q:ℝ)^2*
        ∑ r:ZMod q,‖xat E ζ μ w r (q*R B:ℕ) (u+j)‖^2):=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun u _ => hpoint u)) (by positivity)
    _ = (q:ℝ)^2*∑ r:ZMod q,(1/(A B*scale n))*(∑ u ∈ I,
        ‖xat E ζ μ w r (q*R B:ℕ) (u+j)‖^2):=by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro u _
      ring
    _ ≤ (q:ℝ)^2*((q:ℝ)*δ):=mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ < ε:=by
      dsimp [δ]
      have hden:0 < (q:ℝ)^3+1:=by positivity
      have he:(q:ℝ)^2*((q:ℝ)*(ε/((q:ℝ)^3+1))) =
          (q:ℝ)^3*ε/((q:ℝ)^3+1):=by ring
      rw [he]
      apply (div_lt_iff₀ hden).mpr
      nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem xfP
    (hKMT:ShortBound) (hM:xaf)
    (hSD:xaA) (hSW:xaC)
    (hMP:xag)
    {J:ℕ} (hJ:0 < J) (ζ:Fin (J-1) → ℂ) (hζ : ∀ i,‖ζ i‖ = 1)
    (μ:ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D:ℝ,0 < D → Tendsto (xbo J ζ μ D) atTop (𝓝 0))
    (P:MvPolynomial (Fin 4) ℝ) (d:Fin 4 →₀ ℕ)
    {m:ℕ} (hm:0 < m) (c:ℕ → ℝ) (hc:c 0 = xaj (1/2))
    (D:ℕ) (b₀:Fin m) {η:ℝ} (hη:0 < η)
    {q:ℕ} [NeZero q] (F:ZMod q → ℝ) (W:ℝ) (hF : ∀ r,|F r| ≤ W)
    (A scale:ℕ → ℝ) (T H R M:ℕ → ℕ) (hA : ∀ B,0 < A B)
    (hscale:Tendsto scale atTop atTop) (hR:Tendsto R atTop atTop)
    (hRT:Tendsto (fun B => (R B:ℝ)/(T B:ℝ)) atTop (𝓝 0))
    (hvalid : ∀ᶠ B in atTop,0 < T B ∧ Real.log (T B) ≤ (B:ℝ)/10 ∧ η*T B ≤ H B) :
    ∀ ε:ℝ,0 < ε → ∀ᶠ B in atTop,∀ᶠ n in atTop,
      ∀ (a b:Fin m) (σ:ℕ → ℝ) (U:ℕ → ℕ),(∀ u,|σ u| ≤ 3) →
      (∀ u,0 < U u ∧ U u ≤ T B) → ∀ v:ℕ,v ≤ M B →
      let g:=fun k =>
        (binLabel (fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ k-μ)*
          (xak (xaa B) (xai m B b₀) k:ℂ)
      (1/(A B*scale n))*(∑ u ∈ Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊,
        ‖∑ j ∈ range (T B+1),
          ((xaT (H B) (U u) (fun k =>
            xaE P d m B k c D (T B) (σ u) a b/(k:ℝ)) j:ℝ):ℂ)*
              (F (j:ZMod q):ℂ)*g (u+v+j)‖^2) < ε:=by
  obtain ⟨C,hC,hsmooth⟩:=xgE hM hMP P d hm c hc D hη
  obtain ⟨V,hV,hweight⟩:=xgG hM hMP P d hm c hc D hη
  let G:ℝ:=2/xac m
  have hG:0 < G:=div_pos (by norm_num) (xaM hm)
  have hW:0 ≤ W:=(abs_nonneg (F 0)).trans (hF 0)
  let err:=fun B => (W*G*C*(q:ℝ))*((R B:ℝ)/(T B:ℝ))
  have herr:Tendsto err atTop (𝓝 0):=by simpa only [mul_zero] using hRT.const_mul (W*G*C*(q:ℝ))
  have herrsq:Tendsto (fun B => 4*(err B)^2) atTop (𝓝 0):=by
    simpa using (herr.pow 2).const_mul 4
  intro ε hε
  let ν:=ε/(16*(V*W)^2+1)
  have hν:0 < ν:=by dsimp [ν]; positivity
  have hνsmall:8*(V*W)^2*ν < ε/2:=by
    dsimp [ν]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity:0 < 16*(V*W)^2+1)).mpr
    nlinarith
  have hshort:=xfQ hKMT hM hSD hSW hMP
    hJ ζ hζ μ hμ hmean hm b₀ (q:=q) A scale R (fun B => M B+T B) hA hscale hR ν hν
  filter_upwards [hsmooth,hweight,hshort,hvalid,hR.eventually_gt_atTop 0,
    herrsq.eventually (eventually_lt_nhds (half_pos hε))]
    with B hsm hwt hshort hvalidB hRB herrB
  filter_upwards [hshort,(hscale.const_mul_atTop (hA B)).eventually_gt_atTop 0] with n hn hX
  intro a b σ U hσ hU v hv g
  let X:=A B*scale n
  let I:=Ico ⌈X⌉₊ ⌊2*X⌋₊
  let S:=range (T B+1)
  let K:=fun u => xaT (H B) (U u) (fun k =>
    xaE P d m B k c D (T B) (σ u) a b/(k:ℝ))
  let α:=fun u j => (K u j:ℂ)*(F (j:ZMod q):ℂ)
  let β:=fun u j => xbO g q (R B) (u+v+j)
  let f:=fun u => ∑ j ∈ S,α u j*g (u+v+j)
  have hg : ∀ k,‖g k‖ ≤ G:=fun k => xes _ ζ hζ μ hμ hm B b₀ k
  have happrox (u:ℕ) (_:u ∈ I) : ‖f u-∑ j ∈ S,α u j*β u j‖ ≤ err B:=by
    have hh:=hsm (T B) (H B) (U u) (σ u) hvalidB.1 (hU u).1 (hU u).2 hvalidB.2.1 hvalidB.2.2 (hσ u) a b q (R B) (u+v) F g G W hRB hg hF
    change ‖f u-∑ j ∈ S,α u j*β u j‖ ≤ _ at hh
    exact hh.trans_eq (by dsimp [err]; push_cast; ring)
  have hα (u:ℕ) (_:u ∈ I) (j:ℕ) (_:j ∈ S) : ‖α u j‖ ≤ V*W/(T B:ℝ):=by
    dsimp only [α]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    have hh:=mul_le_mul (hwt (T B) (H B) (U u) (σ u) hvalidB.1 hvalidB.2.1 hvalidB.2.2 (hσ u) a b j)
      (hF (j:ZMod q)) (abs_nonneg _) (by positivity:0 ≤ V/(T B:ℝ))
    exact hh.trans_eq (by ring)
  have hβ (j:ℕ) (hj:j ∈ S):(1/X)*(∑ u ∈ I,‖β u j‖^2) ≤ ν:=by
    simpa only [β,I,X,Nat.add_assoc] using
      (hn (v+j) (by have hh:=mem_range.mp hj; omega)).le
  have hcard:(I.card:ℝ) ≤ 2*X:=by
    dsimp only [I]
    rw [Nat.card_Ico]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  have hh:=xhr I S f α β hX hcard happrox hα hβ
  change (1/X)*(∑ u ∈ I,‖f u‖^2) < ε
  apply hh.trans_lt
  have hfac:(S.card:ℝ)^2*(V*W/(T B:ℝ))^2 ≤ 4*(V*W)^2:=by
    simpa only [S,card_range,Nat.cast_add,Nat.cast_one] using xlm hvalidB.1 (V*W)
  have hmul:=mul_le_mul_of_nonneg_right hfac hν.le
  have hbound:4*(err B)^2+2*(S.card:ℝ)^2*(V*W/(T B:ℝ))^2*ν ≤
      4*(err B)^2+8*(V*W)^2*ν:=by nlinarith
  exact hbound.trans_lt (by linarith)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem xgD
    (hKMT:ShortBound) (hM:xaf)
    (hSD:xaA) (hSW:xaC)
    (hMP:xag)
    {J:ℕ} (hJ:0 < J) (ζ:Fin (J-1) → ℂ) (hζ : ∀ i,‖ζ i‖ = 1)
    (μ:ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D:ℝ,0 < D → Tendsto (xbo J ζ μ D) atTop (𝓝 0))
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d,0 < m d)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (hc : ∀ d,c d 0 = xaj (1/2)) (D:(Fin 4 →₀ ℕ) → ℕ)
    {η:ℝ} (hη:0 < η) {q:ℕ} [NeZero q]
    (F:ZMod q → ℝ) (W:ℝ) (hF : ∀ r,|F r| ≤ W)
    (A scale:ℕ → ℝ) (T H R M:ℕ → ℕ) (L:ℕ) (τ C:ℝ)
    (hA : ∀ B,0 < A B) (hscale:Tendsto scale atTop atTop)
    (hR:Tendsto R atTop atTop)
    (hRT:Tendsto (fun B => (R B:ℝ)/(T B:ℝ)) atTop (𝓝 0))
    (hvalid : ∀ᶠ B in atTop,0 < T B ∧ Real.log (T B) ≤ (B:ℝ)/10 ∧ η*T B ≤ H B)
    {V:ℝ} (hV:0 ≤ V) (hroot : ∀ᶠ B in atTop,xar B L τ C ≤ V) :
    ∀ ε:ℝ,0 < ε → ∀ᶠ B in atTop,∀ᶠ n in atTop,
      ∀ (σ:ℕ → ℝ),(∀ u,|σ u| ≤ 3) → ∀ i:Fin (M B),
      let z:=fun k => binLabel (fun j:Fin (J-1) => primeBin (scale n) J (j.val+1)) ζ k-μ
      (1/(A B*scale n))*(∑ u ∈ Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊,
        ‖xcn (fun j => F (j:ZMod q)) P m B L (T B) (H B) (M B) u
          τ C c D (σ u) z i‖^2) < ε:=by
  let I:=xdc P m
  let K:ℝ:=∑ e:I,V*(2/xac (m e.1.val))
  have hK:0 ≤ K:=sum_nonneg (fun e _ => mul_nonneg hV (by
    exact div_nonneg (by norm_num) (xaM (hm e.1.val)).le))
  intro ε hε
  let ν:=ε/((Fintype.card I:ℝ)^2*K^2+1)
  have hν:0 < ν:=by dsimp [ν]; positivity
  have hsmall:(Fintype.card I:ℝ)^2*K^2*ν < ε:=by
    dsimp [ν]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity:0 < (Fintype.card I:ℝ)^2*K^2+1)).mpr
    nlinarith
  have hshort (e:I):=xfP hKMT hM hSD hSW hMP
    hJ ζ hζ μ hμ hmean P e.1.val (hm e.1.val) (c e.1.val) (hc e.1.val)
    (D e.1.val) e.2.1 hη (q:=q) F W hF A scale T H R M hA hscale hR hRT hvalid ν hν
  filter_upwards [eventually_all.mpr hshort,hroot,hvalid] with B hshort hrootB hvalidB
  filter_upwards [eventually_all.mpr hshort,(hscale.const_mul_atTop (hA B)).eventually_gt_atTop 0]
    with n hn hX
  intro σ hσ i z
  let X:=A B*scale n
  let S:=Ico ⌈X⌉₊ ⌊2*X⌋₊
  let α:=fun u (e:I) => (xar B L τ C:ℂ)*
    (xak (xaa B) (xai (m e.1.val) B e.2.2)
      (u+(i.val+1)):ℂ)*star (z (u+(i.val+1)))
  let β:=fun u (e:I) => xcx (fun j => F (j:ZMod q)) P e.1.val
    (m e.1.val) B (T B) (H B) (M B) u (c e.1.val) (D e.1.val) (σ u) z i e.2.1 e.2.2
  have hα (u:ℕ) (_:u ∈ S) (e:I) (_:e ∈ univ) : ‖α u e‖ ≤ K:=by
    have hb:=xes
      (fun j:Fin (J-1) => primeBin (scale n) J (j.val+1)) ζ hζ μ hμ
      (hm e.1.val) B e.2.2 (u+(i.val+1))
    change ‖z (u+(i.val+1))*
      (xak (xaa B) (xai (m e.1.val) B e.2.2)
        (u+(i.val+1)):ℂ)‖ ≤ _ at hb
    rw [norm_mul] at hb
    have hn : ‖α u e‖ ≤ V*(2/xac (m e.1.val)):=by
      dsimp only [α]
      rw [mul_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (xbX B L τ C),norm_mul,norm_star,mul_comm _ ‖z _‖]
      exact mul_le_mul hrootB hb (by positivity) hV
    exact hn.trans (single_le_sum (fun f _ => mul_nonneg hV
      (div_nonneg (by norm_num) (xaM (hm f.1.val)).le)) (mem_univ e))
  have hβ (e:I) (_:e ∈ univ):(1/X)*(∑ u ∈ S,‖β u e‖^2) ≤ ν:=by
    have hU:0 < min (T B) (M B-i.val) ∧ min (T B) (M B-i.val) ≤ T B:=
      ⟨lt_min hvalidB.1 (by omega),min_le_left _ _⟩
    simpa only [X,S,β,xcx,Nat.add_assoc] using
      (hn e e.2.1 e.2.2 σ (fun _ => min (T B) (M B-i.val)) hσ (fun _ => hU)
        (i.val+1) (by omega)).le
  have hh:=xeb S (univ:Finset I) α β hX hα hβ
  simp only [card_univ] at hh
  have heq (u:ℕ):xcn (fun j => F (j:ZMod q)) P m B L
      (T B) (H B) (M B) u τ C c D (σ u) z i = ∑ e:I,α u e*β u e:=
    xgs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  simp_rw [heq]
  exact hh.trans_lt hsmall
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem xgL
    (hKMT:ShortBound) (hM:xaf)
    (hSD:xaA) (hSW:xaC)
    (hMP:xag)
    {J:ℕ} (hJ:0 < J) (ζ:Fin (J-1) → ℂ) (hζ : ∀ i,‖ζ i‖ = 1)
    (μ:ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D:ℝ,0 < D → Tendsto (xbo J ζ μ D) atTop (𝓝 0))
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d,0 < m d)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (hc : ∀ d,c d 0 = xaj (1/2)) (D:(Fin 4 →₀ ℕ) → ℕ)
    {η:ℝ} (hη:0 < η) {q:ℕ} [NeZero q]
    (F:ZMod q → ℝ) (W:ℝ) (hF : ∀ r,|F r| ≤ W)
    (A scale:ℕ → ℝ) (T H R M:ℕ → ℕ) (L:ℕ) (τ C:ℝ)
    (hA : ∀ B,0 < A B) (hscale:Tendsto scale atTop atTop)
    (hR:Tendsto R atTop atTop)
    (hRT:Tendsto (fun B => (R B:ℝ)/(T B:ℝ)) atTop (𝓝 0))
    (hvalid : ∀ᶠ B in atTop,0 < T B ∧ Real.log (T B) ≤ (B:ℝ)/10 ∧ η*T B ≤ H B)
    (hMpos : ∀ᶠ B in atTop,0 < M B)
    {V:ℝ} (hV:0 ≤ V) (hroot : ∀ᶠ B in atTop,xar B L τ C ≤ V) :
    ∀ ε:ℝ,0 < ε → ∀ᶠ B in atTop,∀ᶠ n in atTop,
      ∀ (σ:ℕ → ℝ),(∀ u,|σ u| ≤ 3) →
      let z:=fun k => binLabel (fun j:Fin (J-1) => primeBin (scale n) J (j.val+1)) ζ k-μ
      (1/(A B*scale n))*(∑ u ∈ Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊,
        (‖xal (xbc (fun j => F (j:ZMod q)) P m B L
          (T B) (H B) (M B) u τ C c D (σ u))
          (fun i => z (u+(i.val+1)))‖/(M B:ℝ))^2) < ε:=by
  intro ε hε
  have hrows:=xgD hKMT hM hSD hSW hMP hJ ζ hζ μ hμ
    hmean P m hm c hc D hη F W hF A scale T H R M L τ C hA hscale hR hRT hvalid hV hroot
    (ε/8) (by positivity)
  filter_upwards [hrows,hMpos] with B hB hMB
  filter_upwards [hB,(hscale.const_mul_atTop (hA B)).eventually_gt_atTop 0] with n hn hX
  intro σ hσ z
  let S:=Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊
  apply (xlu hMB S
    (fun u => xbc (fun j => F (j:ZMod q)) P m B L
      (T B) (H B) (M B) u τ C c D (σ u))
    (fun u i => z (u+(i.val+1)))
    (fun u i k => xgm ..)
    (fun u i => xgl ..) hX
    (fun i => (hn σ hσ i).le)).trans_lt
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem xgH
    (hKMT:ShortBound) (hM:xaf)
    (hSD:xaA) (hSW:xaC)
    (hMP:xag)
    {J:ℕ} (hJ:0 < J) (ζ:Fin (J-1) → ℂ) (hζ : ∀ i,‖ζ i‖ = 1)
    (μ:ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D:ℝ,0 < D → Tendsto (xbo J ζ μ D) atTop (𝓝 0))
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d,0 < m d)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (hc : ∀ d,c d 0 = xaj (1/2)) (D:(Fin 4 →₀ ℕ) → ℕ)
    {η:ℝ} (hη:0 < η)
    (A scale:ℕ → ℝ) (T H R M:ℕ → ℕ) (L:ℕ) (τ C:ℝ)
    (hA : ∀ B,0 < A B) (hscale:Tendsto scale atTop atTop)
    (hR:Tendsto R atTop atTop)
    (hRT:Tendsto (fun B => (R B:ℝ)/(T B:ℝ)) atTop (𝓝 0))
    (hvalid : ∀ᶠ B in atTop,0 < T B ∧ Real.log (T B) ≤ (B:ℝ)/10 ∧ η*T B ≤ H B)
    (hMpos : ∀ᶠ B in atTop,0 < M B)
    {V:ℝ} (hV:0 ≤ V) (hroot : ∀ᶠ B in atTop,xar B L τ C ≤ V) :
    ∀ ε:ℝ,0 < ε → ∀ᶠ B in atTop,∀ᶠ n in atTop,
      ∀ (σ:ℕ → ℝ),(∀ u,|σ u| ≤ 3) →
      let z:=fun k => binLabel (fun j:Fin (J-1) => primeBin (scale n) J (j.val+1)) ζ k-μ
      (1/(A B*scale n))*(∑ u ∈ Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊,
        (|(xal (xbc Zaa P m B L
          (T B) (H B) (M B) u τ C c D (σ u))
          (fun i => z (u+(i.val+1)))).re|/(M B:ℝ))) < ε:=by
  obtain ⟨K,hK,hbound⟩:=xdR hM hMP P m hm c hc D
  intro ε hε
  let δ:=ε/128
  have hδ:0 < δ:=by dsimp [δ]; positivity
  obtain ⟨q,hq,F,happrox⟩:=xgw hMP hV hK hη hδ
  let:NeZero q:=hq
  let W:=∑ r:ZMod q,|F r|
  have hF (r:ZMod q) : |F r| ≤ W:=single_le_sum (fun s _ => abs_nonneg (F s)) (mem_univ r)
  let t:=ε/8
  have ht:0 < t:=by dsimp [t]; positivity
  have henergy:=xgL hKMT hM hSD hSW hMP hJ ζ hζ μ hμ hmean
    P m hm c hc D hη F W hF A scale T H R M L τ C hA hscale hR hRT hvalid hMpos hV hroot
    (t^2) (sq_pos_of_pos ht)
  filter_upwards [henergy,hbound,hvalid,hMpos,hroot] with B henergy hbound hvalidB hMB hrootB
  filter_upwards [henergy,(hscale.const_mul_atTop (hA B)).eventually_gt_atTop 0] with n hn hX
  intro σ hσ z
  let X:=A B*scale n
  let S:=Ico ⌈X⌉₊ ⌊2*X⌋₊
  let K₁:=fun u => xbc Zaa P m B L (T B) (H B) (M B) u τ C c D (σ u)
  let K₂:=fun u => xbc (fun j => F (j:ZMod q)) P m B L (T B) (H B) (M B) u τ C c D (σ u)
  let zs:=fun u (i:Fin (M B)) => z (u+(i.val+1))
  let f:=fun u => xal (K₂ u) (zs u)/(M B:ℂ)
  have hcard:(S.card:ℝ) ≤ 2*X:=by
    dsimp only [S]
    rw [Nat.card_Ico]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  have hf:(1/X)*(∑ u ∈ S,‖f u‖^2) ≤ t^2:=by
    simpa only [f,K₂,zs,norm_div,Complex.norm_natCast] using (hn σ hσ).le
  have hfmean:=xhu S f hX ht hcard hf
  have hcut (u:ℕ):xbK (fun i k => K₁ u i k-K₂ u i k) ≤ δ:=by
    have hh:=happrox P m B L (T B) (H B) (M B) τ C c D (σ u) hvalidB.1 hMB hrootB
      hvalidB.2.2 (fun j _ _ => hbound j (T B) (σ u) (by exact_mod_cast hvalidB.1)
        hvalidB.2.1 (hσ u))
      (fun i => ⟨xaS B (u+(i.val+1)),by simp [xaS]⟩)
    exact hh
  have hpoint (u:ℕ) : |(xal (K₁ u) (zs u)).re|/(M B:ℝ) ≤ ‖f u‖+16*δ:=by
    apply (xiw hMB (K₁ u) (K₂ u) (zs u)
      (fun i => xcP _ ζ hζ μ hμ _)).trans
    apply add_le_add
    · simpa only [f,norm_div,Complex.norm_natCast] using
        div_le_div_of_nonneg_right (Complex.abs_re_le_norm (xal (K₂ u) (zs u))) (Nat.cast_nonneg (M B))
    · exact mul_le_mul_of_nonneg_left (hcut u) (by norm_num)
  change (1/X)*(∑ u ∈ S,|(xal (K₁ u) (zs u)).re|/(M B:ℝ)) < ε
  calc
    _ ≤ (1/X)*(∑ u ∈ S,(‖f u‖+16*δ)):=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun u _ => hpoint u)) (by positivity)
    _ = (1/X)*(∑ u ∈ S,‖f u‖)+(S.card:ℝ)/X*(16*δ):=by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      ring
    _ ≤ 2*t+(t^2)/(4*t)+2*(16*δ):=by
      apply add_le_add hfmean
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hX).mpr hcard) (by positivity)
    _ < ε:=by
      have hdiv:t^2/(4*t) = t/4:=by field_simp
      rw [hdiv]
      dsimp [t,δ]
      linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem xgI
    (hKMT:ShortBound) (hM:xaf)
    (hSD:xaA) (hSW:xaC)
    (hMP:xag)
    {J:ℕ} (hJ:0 < J) (ζ:Fin (J-1) → ℂ) (hζ : ∀ i,‖ζ i‖ = 1)
    (μ:ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D:ℝ,0 < D → Tendsto (xbo J ζ μ D) atTop (𝓝 0))
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4 →₀ ℕ) → ℕ) (hm : ∀ d,0 < m d)
    (c:(Fin 4 →₀ ℕ) → ℕ → ℝ)
    (hc : ∀ d,c d 0 = xaj (1/2)) (D:(Fin 4 →₀ ℕ) → ℕ)
    {η K:ℝ} (hη:0 < η) (hK:0 < K)
    (scale:ℕ → ℝ) (T H R M:ℕ → ℕ) (L:ℕ) (τ C:ℝ)
    (hscale:Tendsto scale atTop atTop)
    (hR:Tendsto R atTop atTop)
    (hRT:Tendsto (fun B => (R B:ℝ)/(T B:ℝ)) atTop (𝓝 0))
    (hvalid : ∀ᶠ B in atTop,0 < T B ∧ Real.log (T B) ≤ (B:ℝ)/10 ∧ η*T B ≤ H B)
    (hMpos : ∀ᶠ B in atTop,0 < M B) :
    ∀ ε:ℝ,0 < ε → ∀ᶠ B in atTop,∀ᶠ n in atTop,
      ∀ (σ:ℕ → ℝ),(∀ u,|σ u| ≤ 3) →
      let z:=fun k => binLabel (fun j:Fin (J-1) => primeBin (scale n) J (j.val+1)) ζ k-μ
      (∑ u ∈ range ⌊K*T B*scale n⌋₊,
        |(xal (xbc Zaa P m B L
          (T B) (H B) (M B) u τ C c D (σ u))
          (fun i => z (u+(i.val+1)))).re|/(M B:ℝ))/(T B*scale n) < ε:=by
  let f:=fun (B n:ℕ) (σ:ℕ → ℝ) (u:ℕ) =>
    |(xal (xbc Zaa P m B L
      (T B) (H B) (M B) u τ C c D (σ u))
      (fun i => binLabel (fun j:Fin (J-1) => primeBin (scale n) J (j.val+1)) ζ
        (u+(i.val+1))-μ)).re|/(M B:ℝ)
  obtain ⟨V,hV,hbound⟩:=xgJ hM hMP P m hm c hc D hη
  obtain ⟨W,hW,hroot⟩:=xek hM
  have hcap : ∀ᶠ B in atTop,∀ n σ,(∀ u,|σ u| ≤ 3) → ∀ u,f B n σ u ≤ V:=by
    filter_upwards [hbound,hvalid,hMpos] with B hb hv hp
    intro n σ hσ u
    exact hb L (T B) (H B) (M B) u τ C (σ u) hv.1 hp hv.2.1 hv.2.2 (hσ u) _
      (fun i => xcP _ ζ hζ μ hμ _)
  have hlocal (a:ℝ) (ha:0 < a):=xgH hKMT hM hSD hSW hMP
    hJ ζ hζ μ hμ hmean P m hm c hc D hη (fun B => a*((T B:ℝ)+1)) scale T H R M L τ C
    (fun B => by positivity) hscale hR hRT hvalid hMpos hW.le (hroot.mono fun _ h => h L τ C)
  exact xiN T scale (hvalid.mono fun _ h => h.1) hscale f hK hV
    (fun _ _ _ _ _ => by dsimp [f]; positivity) hcap hlocal
end JointDickman
end OAI

open Filter Topology Finset OAI.JointDickman OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1 OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H2_R1
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem kernel_ident:arithmeticModel.choose = xbc:=
  arithmeticModel.choose_spec

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem OMA.solution:OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2:=by
  intro hsd hsw hmp hmr hs
  rw [twist.choose_spec,center.choose_spec,bin.choose_spec] at hs
  have sh:ShortBound:=fun {j} hj z hz u hu hm P hp t ht {q} _ =>
    hs j hj z hz u hu hm P hp t ht q
  rw [kernel_ident,leading.choose_spec,center.choose_spec,energy.choose_spec,
      series.choose_spec,bin.choose_spec]
  intro D0 j hj z hz u hu hm P m hm' c hc D a b
  exact xgI sh hmr hsd hsw hmp hj z hz u hu hm P m hm' c hc D
    (η:=a) (K:=b)
