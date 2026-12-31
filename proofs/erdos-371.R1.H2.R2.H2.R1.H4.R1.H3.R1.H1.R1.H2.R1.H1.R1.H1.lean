import OMAReductions.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
/-!
改编自 OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15 的 JointDickman。有界区间上的主弧比较。
-/
open OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1 OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1 OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1 OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
namespace OAI.JD
section
open ArithmeticFunction Finset
noncomputable def xbd (z:ℝ):ArithmeticFunction ℝ:=
⟨fun n => if Squarefree n then z^cardFactors n else 0,by simp⟩
@[simp] theorem xhd (z:ℝ):xbd z 1=1:=by
  simp [xbd]
theorem xhb (z:ℝ) :
    (xbd z).IsMultiplicative:=by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨xhd z,fun {m n} hm hn hmn => ?_⟩
  simp only [xbd,coe_mk,Nat.squarefree_mul hmn,
    ite_zero_mul_ite_zero,cardFactors_mul hm hn,pow_add]
noncomputable def xaj (E:Finset ℕ) (z:ℝ):ArithmeticFunction ℝ:=
⟨fun n => if n=0 then 0 else
    if n.primeFactors ⊆ E then (-z)^cardFactors n else 0,by simp⟩
@[simp] theorem xor (E:Finset ℕ) (z:ℝ) :
    xaj E z 1=1:=by simp [xaj]
theorem xgU (E:Finset ℕ) (z:ℝ) :
    (xaj E z).IsMultiplicative:=by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨xor E z,fun {m n} hm hn _ => ?_⟩
  simp only [xaj,coe_mk,hm,hn,mul_ne_zero hm hn,
    ↓reduceIte,Nat.primeFactors_mul hm hn,union_subset_iff,
    cardFactors_mul hm hn,pow_add,ite_zero_mul_ite_zero]
noncomputable def xaY (E:Finset ℕ) (z:ℝ):ArithmeticFunction ℝ:=
⟨fun n => if Disjoint n.primeFactors E then xbd z n else 0,by simp⟩
@[simp] theorem xno (E:Finset ℕ) (z:ℝ) :
    xaY E z 1=1:=by simp [xaY]
theorem xnn (E:Finset ℕ) (z:ℝ) :
    (xaY E z).IsMultiplicative:=by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨xno E z,fun {m n} hm hn hmn => ?_⟩
  simp only [xaY,coe_mk,Nat.primeFactors_mul hm hn,
    disjoint_union_left,(xhb z).2 hmn,
    ite_zero_mul_ite_zero]
theorem xhe (z:ℝ) {p k:ℕ} (hp:p.Prime) (hk:k ≠ 0) :
    xbd z (p^k)=if k=1 then z else 0:=by
  by_cases hk1:k=1
  · simp [hk1,xbd,hp.squarefree,cardFactors_apply_prime hp]
  · have hsq : ¬Squarefree (p^k):=by
      rw [Nat.squarefree_pow_iff hp.ne_one hk]
      simp [hk1]
    simp [xbd,hsq,hk1]
theorem xdY (E:Finset ℕ) (z:ℝ) {p k:ℕ}
    (hp:p.Prime) (hk:k ≠ 0) :
    xaj E z (p^k)=if p∈E then (-z)^k else 0:=by
  rw [xaj,coe_mk,if_neg (pow_ne_zero k hp.ne_zero),
    Nat.primeFactors_pow p hk,hp.primeFactors]
  simp [cardFactors_apply_prime_pow hp]
theorem xnp (E:Finset ℕ) (z:ℝ) {p k:ℕ}
    (hp:p.Prime) (hk:k ≠ 0) :
    xaY E z (p^k) =
      if p∈E then 0 else if k=1 then z else 0:=by
  simp [xaY,Nat.primeFactors_pow p hk,hp.primeFactors,
    xhe z hp hk]
theorem xoF (z:ℝ) (h:ArithmeticFunction ℝ)
    {p k:ℕ} (hp:p.Prime) (hk:k ≠ 0) :
    (xbd z*h) (p^k)=h (p^k)+z*h (p^(k - 1)):=by
  rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => xbd z a*h b),
    Nat.sum_divisors_prime_pow hp,
    Finset.sum_range_succ']
  simp only [pow_zero,xhd,one_mul,Nat.div_one]
  have es:p^k/p=p^(k - 1):=by
    have hh:=Nat.pow_div (m:=k) (n:=1) (by omega:1≤k) hp.pos
    simpa only [pow_one] using hh
  simp_rw [xhe z hp (Nat.succ_ne_zero _)]
  simp [hk,es,add_comm]
theorem xhc (E:Finset ℕ) (z:ℝ) :
    xbd z*xaj E z=xaY E z:=by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((xhb z).mul (xgU E z))
    _ (xnn E z)).mpr
  intro p k hp
  by_cases hk:k=0
  · simp [hk]
  rw [xoF z _ hp hk,
    xdY E z hp hk,xnp E z hp hk]
  by_cases hpE:p∈E
  · simp only [hpE,if_pos]
    by_cases hk1:k=1
    · simp [hk1]
    · rw [xdY E z hp (by omega)]
      simp only [hpE,if_pos]
      have hpow:k=(k - 1)+1:=by omega
      nth_rw 1 [hpow]
      rw [pow_succ]
      ring
  · simp only [hpE,↓reduceIte,zero_add]
    by_cases hk1:k=1
    · simp [hk1]
    · rw [xdY E z hp (by omega)]
      simp [hpE,hk1]
theorem xnq (E:Finset ℕ) (z:ℝ) (N:ℕ) :
    (∑ n∈ Ioc 0 N,xaY E z n) =
      ∑ v∈ Ioc 0 N,xaj E z v *
        ∑ m∈ Ioc 0 (N/v),xbd z m:=by
  rw [← xhc,mul_comm]
  exact sum_Ioc_mul_eq_sum_sum _ _ _
end
section
open Filter Finset
open scoped Topology
noncomputable def xcM (z Y:ℝ):ℝ:=
  ∑ n∈ Ioc 0 ⌊Y⌋₊,xbd z n
noncomputable def xaS (z:ℝ):ℝ:=
  (∏' p : {p:ℕ // p.Prime},
    (1+z/(p.val:ℝ))*(1 - 1/(p.val:ℝ))^z)/Real.Gamma z
namespace PI
def xaB:Prop:=
  ∀ z:ℝ,z=1/4∨z=1/2→
    ∃ c:ℕ→ℝ,c 0=xaS z∧0 < c 0∧
      ∀ H:ℕ,∃ C:ℝ,0≤C∧∀ Y:ℝ,3≤Y→
        |xcM z Y -
          Y * ∑ j∈range (H+1),c j*(Real.log Y)^(z - 1 - j)| ≤
            C*Y*(Real.log Y)^(z - 2 - H)
def xan:Prop:=
  ∃ M C:ℝ,0≤C∧∀ x:ℝ,2≤x→
    |(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ)) -
      Real.log (Real.log x) - M| ≤ C/Real.log x
def xay:Prop:=
  Tendsto (fun x:ℝ => Real.log x *
    ∏ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,(1 - 1/(p:ℝ)))
    atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant)))
end PI
end
section
open Filter Asymptotics
open scoped Topology
theorem xlK {a b:ℝ} (hab:a < b) :
    Tendsto (fun B:ℝ => B^a/B^b) atTop (𝓝 0):=by
  have h:=tendsto_rpow_neg_atTop (sub_pos.mpr hab)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
  rw [← Real.rpow_sub hB]
  congr 1
  ring
theorem xdc (r:ℝ) {s:ℝ} (hs:0 < s) :
    Tendsto (fun B:ℝ => (Real.log B)^r/B^s) atTop (𝓝 0):=
  (isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero
end
section
open Filter
open scoped Topology BigOperators
noncomputable def xaD (N y:ℝ):Finset ℕ:=
  (Nat.primesLE ⌊N⌋₊).filter (fun p => y < (p:ℝ))
end
section
open Filter Finset
open scoped Topology
noncomputable def xbP (x:ℝ):ℝ:=
  ∑ p∈Nat.primesLE ⌊x⌋₊,1/(p:ℝ)
theorem xds (N:ℕ) :
    Nat.primesLE N=(Icc 2 N).filter Nat.Prime:=by
  apply Finset.ext
  intro p
  simp only [Nat.mem_primesLE,mem_filter,mem_Icc]
  constructor
  · rintro ⟨hle,hp⟩
    exact ⟨⟨hp.two_le,hle⟩,hp⟩
  · rintro ⟨⟨_,hle⟩,hp⟩
    exact ⟨hle,hp⟩
theorem xkx {N y:ℝ} (hy:0≤y) :
    xaD N y=Nat.primesLE ⌊N⌋₊ \ Nat.primesLE ⌊y⌋₊:=by
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff]
  simp only [xaD,Finset.mem_filter,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpN,hp⟩,hpy⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    rintro ⟨hpy',_⟩
    exact (not_le_of_gt hpy) ((Nat.le_floor_iff hy).mp hpy')
  · rintro ⟨⟨hpN,hp⟩,hnot⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    by_contra h
    exact hnot ⟨Nat.le_floor (le_of_not_gt h),hp⟩
theorem xky {N y:ℝ} (hy:0≤y) (hyN:y≤N) :
    (∑ p∈xaD N y,1/(p:ℝ))=xbP N - xbP y:=by
  have hsub:Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊N⌋₊:=by
    intro p hp
    obtain ⟨hpy,hp⟩ :=Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpy.trans (Nat.floor_mono hyN),hp⟩
  rw [xkx hy]
  exact eq_sub_of_add_eq (sum_sdiff hsub)
namespace PI
end PI
end
section
open scoped BigOperators
noncomputable def xaq {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α→ℝ) (S:Finset α):ℝ:=
  (∏ p∈S,q p) * ∏ p∈P \ S,(1 - q p)
theorem xdl {α:Type*} [DecidableEq α]
    {P S:Finset α} {q:α→ℝ} (hS:S ⊆ P)
    (hq : ∀ p∈P,0≤q p∧q p≤1) :
    0≤xaq P q S:=by
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun p hp => (hq p (hS hp)).1)
  · exact Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hq p
      (Finset.mem_sdiff.mp hp).1).2)
theorem xeh {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α→ℝ) :
    ∑ S∈P.powerset,xaq P q S=1:=by
  simp only [xaq]
  rw [← Finset.prod_add]
  simp
theorem xfb {α:Type*} [DecidableEq α]
    (P:Finset α) (q v:α→ℝ) :
    ∑ S∈P.powerset,xaq P q S*(∏ p∈S,v p) =
      ∏ p∈P,(1 - q p+q p*v p):=by
  calc
    _ = ∑ S∈P.powerset,
        (∏ p∈S,q p*v p) * ∏ p∈P \ S,(1 - q p):=by
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.prod_mul_distrib]
      unfold xaq
      ring
    _ = _:=by rw [← Finset.prod_add]; congr 1; ext p; ring
theorem xlT {P:Finset ℕ} (hP : ∀ p∈P,p.Prime)
    {S T:Finset ℕ} (hS:S ⊆ P) (hT:T ⊆ P)
    (heq:(∏ p∈S,p) = ∏ p∈T,p):S=T:=by
  have hSF:=Nat.primeFactors_prod (fun p hp => hP p (hS hp))
  have hTF:=Nat.primeFactors_prod (fun p hp => hP p (hT hp))
  rw [← hSF,← hTF,heq]
noncomputable def xbW (P:Finset ℕ) (z:ℝ) (n:ℕ):ℝ:=
  ∑ S∈P.powerset,if (∏ p∈S,p)=n then
    xaq P (fun p => z/p) S else 0
end
section
open scoped BigOperators
noncomputable def xbl {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α→ℝ) (S:Finset α):ℝ:=
  (if S = ∅ then 1 - ∑ i∈P,q i else 0) +
    ∑ i∈P,if S = {i} then q i else 0
private theorem xhh {α:Type*} [DecidableEq α]
    (P:Finset α) (w:α→ℝ) :
    (∑ S∈P.powerset,∑ i∈P,if S = {i} then w i else 0) = ∑ i∈P,w i:=by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_powerset,Finset.singleton_subset_iff,hi]
@[simp] theorem xhL {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α→ℝ) :
    xbl P q ∅ = 1 - ∑ i∈P,q i:=by
  simp [xbl]
theorem xhN {α:Type*} [DecidableEq α]
    {P:Finset α} (q:α→ℝ) {i:α} (hi:i∈P) :
    xbl P q {i} = q i:=by
  classical
  simp [xbl,Finset.singleton_inj,hi]
theorem xfd {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α→ℝ) :
    ∑ S∈P.powerset,xbl P q S=1:=by
  classical
  unfold xbl
  rw [Finset.sum_add_distrib,xhh]
  simp
theorem xhM {α:Type*} [DecidableEq α]
    {P S:Finset α} {q:α→ℝ} (hq : ∀ i∈P,0≤q i)
    (hsum : ∑ i∈P,q i≤1):0≤xbl P q S:=by
  unfold xbl
  apply add_nonneg
  · split_ifs <;> linarith
  · exact Finset.sum_nonneg (fun i hi => by split_ifs <;> simp_all)
private theorem xfk {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α→ℝ) (hq : ∀ i∈P,0≤q i∧q i≤1) :
    1 - ∑ i∈P,q i ≤ ∏ i∈P,(1 - q i):=by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert i P hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have hqi:=hq i (Finset.mem_insert_self _ _)
    have hqP : ∀ j∈P,0≤q j∧q j≤1:=fun j hj => hq j (Finset.mem_insert_of_mem hj)
    have hmul:=mul_le_mul_of_nonneg_left (ih hqP) (sub_nonneg.mpr hqi.2)
    have fA:0 ≤ ∑ j∈P,q j:=Finset.sum_nonneg (fun j hj => (hqP j hj).1)
    nlinarith
private theorem xhG {α:Type*} [DecidableEq α]
    {P:Finset α} {q:α→ℝ} (hq : ∀ i∈P,0≤q i∧q i≤1)
    {i:α} (hi:i∈P):xaq P q {i} ≤ q i:=by
  have hp:(∏ j∈P \ {i},(1 - q j))≤1:=by
    apply Finset.prod_le_one
    · intro j hj
      exact sub_nonneg.mpr (hq j (Finset.mem_sdiff.mp hj).1).2
    · intro j hj
      linarith [(hq j (Finset.mem_sdiff.mp hj).1).1]
  simpa [xaq] using mul_le_mul_of_nonneg_left hp (hq i hi).1
private theorem xof {α:Type*} [DecidableEq α]
    {P:Finset α} {q:α→ℝ} (hq : ∀ i∈P,0≤q i∧q i≤1)
    {i:α} (hi:i∈P) :
    q i - xaq P q {i} ≤ q i*(∑ j∈P,q j):=by
  have eH : ∀ j∈P \ {i},0≤q j∧q j≤1:=
    fun j hj => hq j (Finset.mem_sdiff.mp hj).1
  have aC:=xfk (P \ {i}) q eH
  have hsum:(∑ j∈P \ {i},q j) ≤ ∑ j∈P,q j:=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun j hj _ => (hq j hj).1)
  have hmul:=mul_le_mul_of_nonneg_left aC (hq i hi).1
  have fz:=mul_le_mul_of_nonneg_left hsum (hq i hi).1
  simp only [xaq,Finset.prod_singleton] at *
  nlinarith
theorem xhO {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α→ℝ) (hq : ∀ i∈P,0≤q i∧q i≤1) :
    (∑ S∈P.powerset,|xbl P q S - xaq P q S|) =
      2 * ∑ i∈P,(q i - xaq P q {i}):=by
  classical
  have bi (S:Finset α) (hS:S∈P.powerset) :
      |xbl P q S - xaq P q S| =
      2*(∑ i∈P,if S = {i} then q i - xaq P q {i} else 0) -
        (xbl P q S - xaq P q S):=by
    by_cases hS0:S = ∅
    · subst S
      have he:=xfk P q hq
      simp only [xhL,xaq,Finset.prod_empty,
        Finset.sdiff_empty,one_mul] at *
      rw [abs_of_nonpos (by linarith)]
      simp
    · by_cases hs : ∃ i∈P,S = {i}
      · obtain ⟨i,hi,rfl⟩ :=hs
        rw [xhN q hi,
          abs_of_nonneg (sub_nonneg.mpr (xhG hq hi))]
        simp only [Finset.singleton_inj]
        simp [hi]
        ring
      · have hne (i:α) (hi:i∈P):S ≠ {i}:=fun heq => hs ⟨i,hi,heq⟩
        have hcat:xbl P q S=0:=by
          simp only [xbl,if_neg hS0,zero_add]
          exact Finset.sum_eq_zero (fun i hi => by simp [hne i hi])
        have hd:(∑ i∈P,if S = {i} then q i - xaq P q {i} else 0)=0:=
          Finset.sum_eq_zero (fun i hi => by simp [hne i hi])
        rw [hcat,hd,zero_sub,abs_neg,
          abs_of_nonneg (xdl (Finset.mem_powerset.mp hS) hq)]
        ring
  calc
    _ = ∑ S∈P.powerset,
        (2*(∑ i∈P,if S = {i} then q i - xaq P q {i} else 0) -
          (xbl P q S - xaq P q S)):=
      Finset.sum_congr rfl bi
    _ = _:=by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,xhh]
      simp only [Finset.sum_sub_distrib,xfd,xeh]
      ring
theorem xhP {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α→ℝ) (hq : ∀ i∈P,0≤q i∧q i≤1) :
    (∑ S∈P.powerset,|xbl P q S - xaq P q S|) ≤
      2*(∑ i∈P,q i)^2:=by
  rw [xhO P q hq]
  have h:=Finset.sum_le_sum (s:=P) (fun i hi => xof hq hi)
  rw [← Finset.sum_mul] at h
  nlinarith
end
section
open scoped BigOperators
noncomputable def xat {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι→ Type*}
    (a : ∀ i,Ω i→ℝ) (x : ∀ i,Ω i):ℝ:=∏ i,a i (x i)
theorem xfy {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι→ Type*}
    (a : ∀ i,Ω i→ℝ) (ha : ∀ i x,0≤a i x) (x : ∀ i,Ω i) :
    0≤xat a x:=
  Finset.prod_nonneg (fun i _ => ha i (x i))
theorem xfz {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι→ Type*}
    [∀ i,Fintype (Ω i)] (a : ∀ i,Ω i→ℝ)
    (ha : ∀ i,∑ x,a i x=1) : ∑ x,xat a x=1:=by
  classical
  unfold xat
  rw [← Fintype.prod_sum]
  simp only [ha,Finset.prod_const_one]
private theorem xjh {ι:Type*} [Fintype ι] [DecidableEq ι]
    {Ω:ι→ Type*} [∀ i,Fintype (Ω i)]
    (a b : ∀ i,Ω i→ℝ) (i:ι)
    (ha : ∀ j x,0≤a j x) (ha1 : ∀ j,∑ x,a j x=1)
    (hab : ∀ j,j ≠ i→∀ x,a j x=b j x) :
    (∑ x,|xat a x - xat b x|) =
      ∑ y,|a i y - b i y|:=by
  classical
  let c : ∀ j,Ω j→ℝ:=fun j y => if j=i then |a j y - b j y| else a j y
  have hp (x : ∀ j,Ω j) :
      |xat a x - xat b x| = xat c x:=by
    have hr:(∏ j∈Finset.univ.erase i,a j (x j)) =
        ∏ j∈Finset.univ.erase i,b j (x j):=by
      apply Finset.prod_congr rfl
      intro j hj
      exact hab j (Finset.ne_of_mem_erase hj) (x j)
    have hcr:(∏ j∈Finset.univ.erase i,c j (x j)) =
        ∏ j∈Finset.univ.erase i,a j (x j):=by
      apply Finset.prod_congr rfl
      intro j hj
      simp [c,Finset.ne_of_mem_erase hj]
    unfold xat
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => b j (x j)) (Finset.mem_univ i),← hr,
      ← sub_mul,abs_mul,abs_of_nonneg (Finset.prod_nonneg (fun j _ => ha j (x j))),
      ← Finset.mul_prod_erase _ (fun j => c j (x j)) (Finset.mem_univ i),hcr]
    simp [c]
  simp_rw [hp]
  unfold xat
  rw [← Fintype.prod_sum]
  have hc (j:ι):(∑ y,c j y)=if j=i then (∑ y,|a j y - b j y|) else 1:=by
    by_cases hj:j=i
    · simp [c,hj]
    · simp [c,hj,ha1]
  simp_rw [hc]
  exact Fintype.prod_ite_eq' i (fun j => ∑ y,|a j y - b j y|)
theorem xji {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι→ Type*}
    [∀ i,Fintype (Ω i)] (a b : ∀ i,Ω i→ℝ)
    (ha : ∀ i x,0≤a i x) (hb : ∀ i x,0≤b i x)
    (ha1 : ∀ i,∑ x,a i x=1) (hb1 : ∀ i,∑ x,b i x=1) :
    (∑ x,|xat a x - xat b x|) ≤
      ∑ i,∑ y,|a i y - b i y|:=by
  classical
  let mix (s:Finset ι) : ∀ i,Ω i→ℝ:=fun i y => if i∈s then a i y else b i y
  have hm (s:Finset ι) (i:ι) (y:Ω i):0 ≤ mix s i y:=by
    dsimp [mix]
    split_ifs <;> [exact ha i y; exact hb i y]
  have hm1 (s:Finset ι) (i:ι) : ∑ y,mix s i y=1:=by
    by_cases hi:i∈s <;> simp [mix,hi,ha1,hb1]
  have h (s:Finset ι) :
      (∑ x,|xat (mix s) x - xat b x|) ≤
        ∑ i∈s,∑ y,|a i y - b i y|:=by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s hi ih =>
      have heq:=xjh (mix (insert i s)) (mix s) i
        (hm _) (hm1 _) (by
          intro j hji y
          simp [mix,hji])
      have ht:(∑ x,|xat (mix (insert i s)) x - xat b x|) ≤
          (∑ x,|xat (mix (insert i s)) x - xat (mix s) x|) +
            ∑ x,|xat (mix s) x - xat b x|:=by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro x _
        exact abs_sub_le _ _ _
      rw [heq] at ht
      simp only [mix,Finset.mem_insert_self,↓reduceIte,hi] at ht
      rw [Finset.sum_insert hi]
      linarith
  simpa [mix] using h Finset.univ
theorem xjl {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι→ Type*}
    [∀ i,Fintype (Ω i)] (a b : ∀ i,Ω i→ℝ)
    (ha : ∀ i x,0≤a i x) (hb : ∀ i x,0≤b i x)
    (ha1 : ∀ i,∑ x,a i x=1) (hb1 : ∀ i,∑ x,b i x=1)
    (F:(∀ i,Ω i)→ℂ) {L:ℝ} (hL:0≤L) (hF : ∀ x,‖F x‖ ≤ L) :
    ‖(∑ x,(xat a x:ℂ)*F x) -
      (∑ x,(xat b x:ℂ)*F x)‖ ≤
      L * ∑ i,∑ y,|a i y - b i y|:=by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x,‖(xat a x:ℂ)*F x -
        (xat b x:ℂ)*F x‖:=norm_sum_le _ _
    _ ≤ ∑ x,|xat a x - xat b x| * L:=by
      apply Finset.sum_le_sum
      intro x _
      rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hF x) (abs_nonneg _)
    _=L * ∑ x,|xat a x - xat b x|:=by
      rw [← Finset.sum_mul,mul_comm]
    _ ≤ _:=mul_le_mul_of_nonneg_left (xji a b ha hb ha1 hb1) hL
noncomputable def xfc {ι α:Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P:Finset α) (q:ι→α→ℝ) (x:ι→ P.powerset):ℝ:=
  xat (fun i S => xbl P (q i) S.val) x
noncomputable def xbz {ι α:Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P:Finset α) (q:ι→α→ℝ) (x:ι→ P.powerset):ℝ:=
  xat (fun i S => xaq P (q i) S.val) x
theorem xhK {ι α:Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P:Finset α) (q:ι→α→ℝ)
    (hq : ∀ i j,j∈P→0≤q i j∧q i j≤1)
    (hsum : ∀ i,∑ j∈P,q i j≤1)
    (F:(ι→ P.powerset)→ℂ) {L:ℝ} (hL:0≤L) (hF : ∀ x,‖F x‖ ≤ L) :
    ‖(∑ x,(xfc P q x:ℂ)*F x) -
      (∑ x,(xbz P q x:ℂ)*F x)‖ ≤
      2*L * ∑ i,(∑ j∈P,q i j)^2:=by
  classical
  have h:=xjl
    (fun i (S:P.powerset) => xbl P (q i) S.val)
    (fun i (S:P.powerset) => xaq P (q i) S.val)
    (fun i _ => xhM (fun j hj => (hq i j hj).1) (hsum i))
    (fun i S => xdl (Finset.mem_powerset.mp S.property) (hq i))
    (fun i => by simpa only [Finset.sum_coe_sort] using xfd P (q i))
    (fun i => by simpa only [Finset.sum_coe_sort] using xeh P (q i))
    F hL hF
  refine h.trans ?_
  calc
    _≤L * ∑ i,2*(∑ j∈P,q i j)^2:=by
      apply mul_le_mul_of_nonneg_left _ hL
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = ∑ S∈P.powerset,|xbl P (q i) S -
            xaq P (q i) S|:=Finset.sum_coe_sort _ _
        _ ≤ _:=xhP P (q i) (hq i)
    _ = _:=by rw [← Finset.mul_sum]; ring
noncomputable def xaG (q:ℝ) (b:Bool):ℝ:=if b then q else 1 - q
theorem xhD (q:ℝ) : ∑ b,xaG q b=1:=by
  simp [xaG]
theorem xhC {q:ℝ} (hq:0≤q∧q≤1) (b:Bool) :
    0≤xaG q b:=by
  cases b <;> simp only [xaG,Bool.false_eq_true,↓reduceIte]
  · exact sub_nonneg.mpr hq.2
  · exact hq.1
noncomputable def xbx {α:Type*} [DecidableEq α] (P:Finset α) :
    P.powerset ≃ (P→ Bool) where
  toFun S i:=decide (i.val∈S.val)
  invFun f:=⟨P.filter (fun i => ∃ hi:i∈P,f ⟨i,hi⟩= true),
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
    change decide (i.val∈P.filter (fun j => ∃ hj:j∈P,f ⟨j,hj⟩= true))=f i
    cases hf:f i <;> simp [Finset.mem_filter,i.property,hf]
theorem xdA {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α→ℝ) (S:P.powerset) :
    xat (fun (i:P) => xaG (q i.val)) (xbx P S) =
      xaq P q S.val:=by
  classical
  have hp:xat (fun (i:P) => xaG (q i.val))
      (xbx P S) = ∏ i:P,if i.val∈S.val then q i.val else 1 - q i.val:=by
    unfold xat
    apply Finset.prod_congr rfl
    intro i _
    simp [xaG,xbx]
  rw [hp,show (∏ i:P,if i.val∈S.val then q i.val else 1 - q i.val) =
    ∏ i∈P,if i∈S.val then q i else 1 - q i from
      Finset.prod_coe_sort P (fun i => if i∈S.val then q i else 1 - q i),Finset.prod_ite]
  have hs:P.filter (fun i => i∈S.val)=S.val:=by
    ext i
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hi => Finset.mem_powerset.mp S.property hi)
  have hc:P.filter (fun i => i ∉ S.val)=P \ S.val:=by
    ext i
    simp
  rw [hs,hc]
  rfl
end
section
open scoped BigOperators
noncomputable def xcJ {A B:Type*} [Fintype A]
    (a:A→ℝ) (f:A→ B) (y:B):ℝ:=by
  classical
  exact ∑ x,if f x=y then a x else 0
theorem xjm {A B:Type*} [Fintype A] [Fintype B]
    (a:A→ℝ) (f:A→ B) (F:B→ℂ) :
    (∑ y,(xcJ a f y:ℂ)*F y) = ∑ x,(a x:ℂ)*F (f x):=by
  classical
  calc
    _ = ∑ y,∑ x,if f x=y then (a x:ℂ)*F y else 0:=by
      apply Finset.sum_congr rfl
      intro y _
      rw [xcJ,Complex.ofReal_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp
    _ = ∑ x,∑ y,if f x=y then (a x:ℂ)*F y else 0:=Finset.sum_comm
    _ = _:=by
      apply Finset.sum_congr rfl
      intro x _
      simp
theorem xjj {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A B:ι→ Type*} [∀ i,Fintype (A i)] [∀ i,Fintype (B i)]
    (a : ∀ i,A i→ℝ) (f : ∀ i,A i→ B i) (y : ∀ i,B i) :
    xat (fun i => xcJ (a i) (f i)) y =
      xcJ (xat a) (fun x i => f i (x i)) y:=by
  classical
  unfold xat xcJ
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
    obtain ⟨i,hi⟩ :=hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
theorem xjk {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A B:ι→ Type*} [∀ i,Fintype (A i)] [∀ i,Fintype (B i)]
    (a : ∀ i,A i→ℝ) (f : ∀ i,A i→ B i) (F:(∀ i,B i)→ℂ) :
    (∑ y,(xat (fun i => xcJ (a i) (f i)) y:ℂ)*F y) =
      ∑ x,(xat a x:ℂ)*F (fun i => f i (x i)):=by
  simp_rw [xjj]
  exact xjm _ _ _
noncomputable def xdC (hit:Bool) (b:Bool × Bool):ℝ:=
  if hit then xaG (1/2) b.1*xaG (1/2) b.2
  else if b=(false,false) then 1 else 0
noncomputable def xdj (q:ℝ) (b:Bool × Bool):ℝ:=
  ∑ hit,xaG q hit*xdC hit b
theorem xnB (q:ℝ) (b:Bool × Bool) :
    xdj q b=if b=(false,false) then 1 - 3*q/4 else q/4:=by
  rcases b with ⟨b₁,b₂⟩
  cases b₁ <;> cases b₂ <;>
    simp [xdj,xdC,xaG] <;> ring
abbrev xbK:=((Finset.univ:Finset (Fin 3)).powerset:Type)
def xbZ (b:Bool × Bool):xbK:=
⟨match b with
    | (true,true) => {0}
    | (true,false) => {1}
    | (false,true) => {2}
    | (false,false) => ∅,
    Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
theorem xnA (q:ℝ) (S:xbK) :
    xcJ (xdj q) xbZ S =
      xbl Finset.univ (fun _:Fin 3 => q/4) S.val:=by
  simp [xcJ,xnB,xbZ,
    xbl,Fintype.sum_prod_type,Fin.sum_univ_succ,Subtype.ext_iff,eq_comm]
  ring_nf
theorem xoW (q:ℝ) (S:xbK) :
    xaq Finset.univ (fun _:Fin 3 => q) S.val =
      xaG q (decide ((0:Fin 3)∈S.val)) *
      xaG q (decide ((1:Fin 3)∈S.val)) *
      xaG q (decide ((2:Fin 3)∈S.val)):=by
  have h:=xdA (Finset.univ:Finset (Fin 3)) (fun _ => q) S
  change (∏ i:(Finset.univ:Finset (Fin 3)),
    xaG q (decide (i.val∈S.val))) = _ at h
  rw [show (∏ i:(Finset.univ:Finset (Fin 3)),
      xaG q (decide (i.val∈S.val))) =
        ∏ i:Fin 3,xaG q (decide (i∈S.val)) from
          Finset.prod_coe_sort (Finset.univ:Finset (Fin 3))
            (fun i => xaG q (decide (i∈S.val))),Fin.prod_univ_three] at h
  exact h.symm
theorem xki {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι→ℝ) (y:ι→ xbK) :
    xbz Finset.univ (fun i (_:Fin 3) => q i) y =
      xat (fun i => xaG (q i)) (fun i => decide ((0:Fin 3)∈(y i).val)) *
      xat (fun i => xaG (q i)) (fun i => decide ((1:Fin 3)∈(y i).val)) *
      xat (fun i => xaG (q i)) (fun i => decide ((2:Fin 3)∈(y i).val)):=by
  unfold xbz xat
  simp_rw [xoW]
  simp only [Finset.prod_mul_distrib]
noncomputable def xbr {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι→ℝ) (x:ι→ Bool × Bool):ℝ:=
  xat (fun i => xdj (q i)) x
theorem xnD {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι→ℝ) (F:(ι→ xbK)→ℂ) :
    (∑ x,(xbr q x:ℂ)*F (fun i => xbZ (x i))) =
      ∑ y,(xfc Finset.univ (fun i (_:Fin 3) => q i/4) y:ℂ)*F y:=by
  have h:=xjk (fun i => xdj (q i))
    (fun _ => xbZ) F
  unfold xat at h
  simp_rw [xnA] at h
  exact h.symm
theorem xnE {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι→ℝ) (hq : ∀ i,0≤q i∧q i≤1)
    (F:(ι→ xbK)→ℂ) {L:ℝ} (hL:0≤L) (hF : ∀ y,‖F y‖ ≤ L) :
    ‖(∑ x,(xbr q x:ℂ)*F (fun i => xbZ (x i))) -
      (∑ y,(xbz Finset.univ (fun i (_:Fin 3) => q i/4) y:ℂ)*F y)‖ ≤
      (9/8:ℝ)*L * ∑ i,(q i)^2:=by
  rw [xnD]
  have hq' (i:ι) (j:Fin 3) (_hj:j∈(Finset.univ:Finset (Fin 3))) :
      0≤q i/4∧q i/4≤1:=by
    constructor <;> linarith [(hq i).1,(hq i).2]
  have hs (i:ι):(∑ _j∈(Finset.univ:Finset (Fin 3)),q i/4)≤1:=by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    linarith [(hq i).2]
  have h:=xhK Finset.univ (fun i (_:Fin 3) => q i/4)
    hq' hs F hL hF
  have he (i:ι):(∑ _j∈(Finset.univ:Finset (Fin 3)),q i/4)^2 =
      (9/16:ℝ)*(q i)^2:=by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    ring
  simp_rw [he] at h
  rw [← Finset.mul_sum] at h
  convert! h using 1
  ring
theorem xnC (Q:Finset ℕ)
    (hQ : ∀ p∈Q,p.Prime) (F:(Q→ xbK)→ℂ)
    {L:ℝ} (hL:0≤L) (hF : ∀ y,‖F y‖ ≤ L) :
    ‖(∑ x,(xbr (fun p:Q => 1/(p.val:ℝ)) x:ℂ) *
        F (fun p => xbZ (x p))) -
      (∑ y,(xbz Finset.univ
        (fun (p:Q) (_:Fin 3) => 1/(4*(p.val:ℝ))) y:ℂ)*F y)‖ ≤
      (9/8:ℝ)*L * ∑ p∈Q,1/(p:ℝ)^2:=by
  have hq (p:Q):0≤1/(p.val:ℝ)∧1/(p.val:ℝ)≤1:=by
    have hp:=hQ p.val p.property
    have hp0:(0:ℝ) < p.val:=by exact_mod_cast hp.pos
    have hp1:(1:ℝ)≤p.val:=by exact_mod_cast hp.one_le
    exact ⟨by positivity,(div_le_one hp0).mpr hp1⟩
  have h:=xnE (fun p:Q => 1/(p.val:ℝ)) hq F hL hF
  have hs:(∑ p:Q,(1/(p.val:ℝ))^2) = ∑ p∈Q,1/(p:ℝ)^2:=by
    simp only [div_pow,one_pow]
    exact Finset.sum_coe_sort Q (fun p => 1/(p:ℝ)^2)
  rw [hs] at h
  simpa only [div_div,mul_comm _ (4:ℝ)] using h
noncomputable def xdm (Q:Finset ℕ) (k:Fin 3)
    (y:Q→ xbK):ℕ:=
  ∏ p,if k∈(y p).val then p.val else 1
noncomputable def xbA (Q:Finset ℕ) (y:Q→ xbK):ℕ × ℕ:=
  (xdm Q 0 y*xdm Q 1 y,
    xdm Q 0 y*xdm Q 2 y)
noncomputable def xbL (Q:Finset ℕ) (x:Q→ Bool × Bool):ℕ × ℕ:=
  (∏ p,if (x p).1 then p.val else 1,∏ p,if (x p).2 then p.val else 1)
theorem xkq (Q:Finset ℕ) (x:Q→ Bool × Bool) :
    xbA Q (fun p => xbZ (x p))=xbL Q x:=by
  apply Prod.ext
  · change (∏ p:Q,if (0:Fin 3)∈(xbZ (x p)).val then p.val else 1) *
        (∏ p:Q,if (1:Fin 3)∈(xbZ (x p)).val then p.val else 1) = _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rcases x p with ⟨a,b⟩
    cases a <;> cases b <;> simp [xbZ]
  · change (∏ p:Q,if (0:Fin 3)∈(xbZ (x p)).val then p.val else 1) *
        (∏ p:Q,if (2:Fin 3)∈(xbZ (x p)).val then p.val else 1) = _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rcases x p with ⟨a,b⟩
    cases a <;> cases b <;> simp [xbZ]
theorem xpc (Q:Finset ℕ) (hQ : ∀ p∈Q,p.Prime)
    (F:ℕ × ℕ→ℂ) {L:ℝ} (hL:0≤L) (hF : ∀ z,‖F z‖ ≤ L) :
    ‖(∑ x,(xbr (fun p:Q => 1/(p.val:ℝ)) x:ℂ) *
        F (xbL Q x)) -
      (∑ y,(xbz Finset.univ
        (fun (p:Q) (_:Fin 3) => 1/(4*(p.val:ℝ))) y:ℂ) *
          F (xbA Q y))‖ ≤
      (9/8:ℝ)*L * ∑ p∈Q,1/(p:ℝ)^2:=by
  have h:=xnC Q hQ (fun y => F (xbA Q y))
    hL (fun y => hF _)
  simpa only [xkq] using h
open Classical in
theorem xpb (Q:Finset ℕ) (hQ : ∀ p∈Q,p.Prime)
    (A B:Set ℕ) :
    |(∑ x,if (xbL Q x).1∈A∧(xbL Q x).2∈B then
        xbr (fun p:Q => 1/(p.val:ℝ)) x else 0) -
      (∑ y,if (xbA Q y).1∈A∧(xbA Q y).2∈B then
        xbz Finset.univ
          (fun (p:Q) (_:Fin 3) => 1/(4*(p.val:ℝ))) y else 0)| ≤
      (9/8:ℝ) * ∑ p∈Q,1/(p:ℝ)^2:=by
  classical
  let F:ℕ × ℕ→ℂ:=fun z => if z.1∈A∧z.2∈B then 1 else 0
  have hF (z:ℕ × ℕ) : ‖F z‖ ≤ (1:ℝ):=by
    dsimp [F]
    split_ifs <;> norm_num
  have h:=xpc Q hQ F (by norm_num:(0:ℝ)≤1) hF
  simp only [F,mul_ite,mul_one,mul_zero] at h
  have hc (P:Prop) [Decidable P] (a:ℝ) :
      (if P then (a:ℂ) else 0)=((if P then a else 0:ℝ):ℂ):=by
    split_ifs <;> rfl
  simp_rw [hc] at h
  rw [← Complex.ofReal_sum,← Complex.ofReal_sum,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at h
  simpa only [mul_one] using h
end
section
open Finset
theorem xeS (Q:Finset ℕ) {N:ℕ} (hN:N ≠ 0)
    (hQ : ∀ q∈Q,N < q):(∑ q∈Q,1/(q:ℝ)^2)≤1/(N:ℝ):=by
  let M:=max N (Q.sup id)
  have hsub:Q ⊆ Ioc N M:=by
    intro q hq
    exact mem_Ioc.mpr ⟨hQ q hq,(le_sup (f:=id) hq).trans (le_max_right _ _)⟩
  calc
    _ ≤ ∑ q∈ Ioc N M,1/(q:ℝ)^2:=
      sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
    _≤1/(N:ℝ) - 1/(M:ℝ):=by
      simpa only [one_div] using (sum_Ioc_inv_sq_le_sub (α:=ℝ) hN (le_max_left _ _))
    _ ≤ _:=sub_le_self _ (by positivity)
open Classical in
theorem xhl (Q:Finset ℕ)
    (hQ : ∀ p∈Q,p.Prime) {N:ℕ} (hN:N ≠ 0)
    (hcut : ∀ p∈Q,N < p) (A B:Set ℕ) :
    |(∑ x,if (xbL Q x).1∈A∧(xbL Q x).2∈B then
        xbr (fun p:Q => 1/(p.val:ℝ)) x else 0) -
      (∑ y,if (xbA Q y).1∈A∧(xbA Q y).2∈B then
        xbz univ
          (fun (p:Q) (_:Fin 3) => 1/(4*(p.val:ℝ))) y else 0)| ≤
      9/(8*N:ℝ):=by
  calc
    _≤(9/8:ℝ) * ∑ p∈Q,1/(p:ℝ)^2:=
      xpb Q hQ A B
    _≤(9/8:ℝ)*(1/N):=
      mul_le_mul_of_nonneg_left (xeS Q hN hcut) (by norm_num)
    _ = _:=by ring
end
section
open Finset
theorem xey {x:ℝ} (hx:0≤x) (fj:x≤1/2) :
    |Real.log (1 - x)+x| ≤ 2*x^2:=by
  have habs : |x| < 1:=by rw [abs_of_nonneg hx]; linarith
  have h:=Real.abs_log_sub_add_sum_range_le habs 1
  have aH : |Real.log (1 - x)+x| ≤ x^2/(1 - x):=by
    simpa [abs_of_nonneg hx,add_comm] using h
  have hden:0 < 1 - x:=by linarith
  apply aH.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith [sq_nonneg x,mul_nonneg (sq_nonneg x) (show 0≤1 - 2*x by linarith)]
theorem xjv {ι:Type*} (P:Finset ι) (x:ι→ℝ)
    (hx : ∀ i∈P,0≤x i∧x i≤1/2) :
    |Real.log (∏ i∈P,(1 - x i)) + ∑ i∈P,x i| ≤ 2 * ∑ i∈P,(x i)^2:=by
  rw [Real.log_prod (fun i hi => by linarith [(hx i hi).2]),← sum_add_distrib]
  calc
    _ ≤ ∑ i∈P,|Real.log (1 - x i)+x i|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ i∈P,2*(x i)^2:=sum_le_sum fun i hi =>
      xey (hx i hi).1 (hx i hi).2
    _ = _:=(mul_sum _ _ _).symm
theorem xgr (P:Finset ℕ) (hP : ∀ p∈P,p.Prime)
    {z:ℝ} (hz:0≤z) (hz1:z≤1) {N:ℕ} (hN:N ≠ 0)
    (hcut : ∀ p∈P,N < p) :
    |Real.log (∏ p∈P,(1 - z/(p:ℝ)))+z * ∑ p∈P,1/(p:ℝ)| ≤
      2*z^2/(N:ℝ):=by
  have hx (p:ℕ) (hp:p∈P):0≤z/(p:ℝ)∧z/(p:ℝ)≤1/2:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).pos
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (hP p hp).two_le
    exact ⟨div_nonneg hz hp0.le,(div_le_iff₀ hp0).mpr (by linarith)⟩
  have h:=xjv P (fun p => z/(p:ℝ)) hx
  have heq:(∑ p∈P,(z/(p:ℝ))^2)=z^2 * ∑ p∈P,1/(p:ℝ)^2:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    simp only [div_pow,mul_one_div]
  rw [heq] at h
  have hlin:(∑ p∈P,z/(p:ℝ))=z * ∑ p∈P,1/(p:ℝ):=by
    simp only [mul_sum,mul_one_div]
  rw [hlin] at h
  calc
    _≤2*(z^2 * ∑ p∈P,1/(p:ℝ)^2):=h
    _≤2*(z^2*(1/(N:ℝ))):=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (xeS P hN hcut) (sq_nonneg z))
        (by norm_num)
    _ = _:=by ring
theorem xku {ι:Type*} (P:Finset ι) (x:ι→ℝ)
    (hx : ∀ i∈P,0≤x i∧x i≤1/2) :
    (∏ i∈P,(1 - x i)⁻¹)≤Real.exp (2 * ∑ i∈P,x i):=by
  have bi (i:ι) (hi:i∈P):(1 - x i)⁻¹≤Real.exp (2*x i):=by
    have hpos:0 < 1 - x i:=by linarith [(hx i hi).2]
    have herr:=xey (hx i hi).1 (hx i hi).2
    have hlog:Real.log ((1 - x i)⁻¹)≤2*x i:=by
      rw [Real.log_inv]
      have hmul:=mul_nonneg (hx i hi).1 (show 0≤1 - 2*x i by linarith [(hx i hi).2])
      nlinarith [(abs_le.mp herr).1]
    calc
      _=Real.exp (Real.log ((1 - x i)⁻¹)):=(Real.exp_log (inv_pos.mpr hpos)).symm
      _ ≤ _:=Real.exp_le_exp.mpr hlog
  calc
    _ ≤ ∏ i∈P,Real.exp (2*x i):=Finset.prod_le_prod
      (fun i hi => inv_nonneg.mpr (by linarith [(hx i hi).2])) bi
    _=Real.exp (∑ i∈P,2*x i):=(Real.exp_sum P (fun i => 2*x i)).symm
    _ = _:=by rw [← mul_sum]
end
section
open Filter Finset
open scoped Topology
noncomputable def xaH (P:Finset ℕ) (z:ℝ):ℝ:=
  ∏ p∈P,(1 - z/(p:ℝ))
theorem xgq
    (hM:PI.xan) :
    ∃ C:ℝ,0≤C∧∀ X Y:ℝ,2≤X→ X≤Y→
      |(∑ p∈xaD Y X,1/(p:ℝ)) -
        (Real.log (Real.log Y) - Real.log (Real.log X))| ≤
        C/Real.log Y+C/Real.log X:=by
  obtain ⟨M,C,hC,aa⟩ :=hM
  refine ⟨C,hC,fun X Y hX hXY => ?_⟩
  have hY:2≤Y:=hX.trans hXY
  have h₁ : |xbP X - Real.log (Real.log X) - M| ≤ C/Real.log X:=by
    simpa [xbP,xds] using aa X hX
  have h₂ : |xbP Y - Real.log (Real.log Y) - M| ≤ C/Real.log Y:=by
    simpa [xbP,xds] using aa Y hY
  rw [xky (by linarith) hXY]
  calc
    _ = |(xbP Y - Real.log (Real.log Y) - M) -
        (xbP X - Real.log (Real.log X) - M)|:=by congr 1; ring
    _ ≤ |xbP Y - Real.log (Real.log Y) - M| +
        |xbP X - Real.log (Real.log X) - M|:=abs_sub _ _
    _ ≤ _:=add_le_add h₂ h₁
theorem xlN
    (hM:PI.xan) :
    ∃ C:ℝ,0≤C∧∀ (N:ℕ) (Y z:ℝ),2≤N→(N:ℝ)≤Y→
      0≤z→ z≤1→
      |Real.log (xaH (xaD Y N) z) +
        z*Real.log (Real.log Y/Real.log N)| ≤
        2*z^2/(N:ℝ)+z*(C/Real.log Y+C/Real.log N):=by
  obtain ⟨C,hC,hinterval⟩ :=xgq hM
  refine ⟨C,hC,fun N Y z hN hNY hz hz1 => ?_⟩
  have bx:(2:ℝ)≤N:=by exact_mod_cast hN
  have cq:0 < Real.log N:=Real.log_pos (by linarith)
  have bq:0 < Real.log Y:=Real.log_pos (by linarith)
  have hP : ∀ p∈xaD Y (N:ℝ),p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hcut : ∀ p∈xaD Y (N:ℝ),N < p:=by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2
  have h₁:=xgr (xaD Y N) hP hz hz1
    (show N ≠ 0 by omega) hcut
  have h₂:=hinterval (N:ℝ) Y bx hNY
  have hlog:Real.log (Real.log Y/Real.log N) =
      Real.log (Real.log Y) - Real.log (Real.log N):=
    Real.log_div bq.ne' cq.ne'
  let S:=∑ p∈xaD Y (N:ℝ),1/(p:ℝ)
  change |Real.log (xaH (xaD Y N) z)+z*Real.log (Real.log Y/Real.log N)| ≤ _
  calc
    _ = |(Real.log (xaH (xaD Y N) z)+z*S) +
        z*(Real.log (Real.log Y/Real.log N) - S)|:=by congr 1; ring
    _ ≤ |Real.log (xaH (xaD Y N) z)+z*S| +
        |z*(Real.log (Real.log Y/Real.log N) - S)|:=abs_add_le _ _
    _≤2*z^2/(N:ℝ)+z*(C/Real.log Y+C/Real.log N):=by
      apply add_le_add h₁
      rw [abs_mul,abs_of_nonneg hz,abs_sub_comm,hlog]
      exact mul_le_mul_of_nonneg_left h₂ hz
theorem xlO
    (hM:PI.xan)
    (N:ℕ→ℕ) (Y:ℕ→ℝ) (hN:Tendsto N atTop atTop)
    (hY:Tendsto Y atTop atTop) (hNY : ∀ᶠ B in atTop,(N B:ℝ)≤Y B)
    {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    Tendsto (fun B => xaH (xaD (Y B) (N B)) z *
      (Real.log (Y B)/Real.log (N B))^z) atTop (𝓝 1):=by
  obtain ⟨C,_,aa⟩ :=xlN hM
  have bx:Tendsto (fun B => (N B:ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp hN
  have hlim:Tendsto (fun B => 2*z^2/(N B:ℝ) +
      z*(C/Real.log (Y B)+C/Real.log (N B))) atTop (𝓝 0):=by
    have h₁:=(tendsto_const_nhds:Tendsto (fun _:ℕ => 2*z^2) atTop (𝓝 (2*z^2))).div_atTop bx
    have h₂:=(tendsto_const_nhds:Tendsto (fun _:ℕ => C) atTop (𝓝 C)).div_atTop
      (Real.tendsto_log_atTop.comp hY)
    have h₃:=(tendsto_const_nhds:Tendsto (fun _:ℕ => C) atTop (𝓝 C)).div_atTop
      (Real.tendsto_log_atTop.comp bx)
    simpa using h₁.add ((h₂.add h₃).const_mul z)
  let E:=fun B => Real.log (xaH (xaD (Y B) (N B)) z) +
    z*Real.log (Real.log (Y B)/Real.log (N B))
  have hE:Tendsto E atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
    filter_upwards [hN.eventually (eventually_ge_atTop 2),hNY] with B hNB hNYB
    simpa [E,Real.norm_eq_abs] using aa (N B) (Y B) z hNB hNYB hz hz1
  have hexp:=Real.continuous_exp.continuousAt.tendsto.comp hE
  have heq:(fun B => Real.exp (E B)) =ᶠ[atTop]
      (fun B => xaH (xaD (Y B) (N B)) z *
        (Real.log (Y B)/Real.log (N B))^z):=by
    filter_upwards [hN.eventually (eventually_ge_atTop 2),hNY] with B hNB hNYB
    have hN2:(2:ℝ)≤N B:=by exact_mod_cast hNB
    have cq:0 < Real.log (N B):=Real.log_pos (by linarith)
    have bq:0 < Real.log (Y B):=Real.log_pos (by linarith)
    have aC:0 < xaH (xaD (Y B) (N B)) z:=by
      apply prod_pos
      intro p hp
      have aM:=(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
      have hp0:(0:ℝ) < p:=by exact_mod_cast aM.pos
      have hp2:(2:ℝ)≤p:=by exact_mod_cast aM.two_le
      have ck:z/(p:ℝ) < 1:=(div_lt_one hp0).mpr (by linarith)
      linarith
    dsimp [E]
    rw [Real.exp_add,Real.exp_log aC,
      Real.rpow_def_of_pos (div_pos bq cq)]
    congr 1
    congr 1
    ring
  simpa using hexp.congr' heq
end
section
open Finset
noncomputable def xbQ (P:Finset ℕ) (q:ℕ→ℝ) (S:Finset ℕ):ℝ:=
  (∏ p∈P,(1 - q p)) * ∏ p∈S,q p
theorem xhm {P S:Finset ℕ} (q:ℕ→ℝ) (hS:S ⊆ P) :
    xbQ P q S=xaq P q S * ∏ p∈S,(1 - q p):=by
  unfold xbQ xaq
  rw [← prod_sdiff hS (f:=fun p => 1 - q p)]
  ring
theorem xpj {P S:Finset ℕ} {q:ℕ→ℝ} (hS:S ⊆ P)
    (hq : ∀ p∈P,0≤q p∧q p≤1) :
    xbQ P q S≤xaq P q S:=by
  rw [xhm q hS]
  have hp:(∏ p∈S,(1 - q p))≤1:=prod_le_one
    (fun p hp => sub_nonneg.mpr (hq p (hS hp)).2)
    (fun p hp => by linarith [(hq p (hS hp)).1])
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (xdl hS hq)
theorem xpk (P:Finset ℕ) (q:ℕ→ℝ) :
    (∑ S∈P.powerset,xbQ P q S) = ∏ p∈P,(1 - (q p)^2):=by
  calc
    _ = ∑ S∈P.powerset,xaq P q S * ∏ p∈S,(1 - q p):=by
      apply sum_congr rfl
      intro S hS
      exact xhm q (mem_powerset.mp hS)
    _ = ∏ p∈P,(1 - q p+q p*(1 - q p)):=xfb P q _
    _ = _:=prod_congr rfl (fun p _ => by ring)
theorem xlx (P:Finset ℕ) {f:ℕ→ℝ}
    (hf : ∀ p∈P,0≤f p∧f p≤1) :
    1 - ∏ p∈P,(1 - f p) ≤ ∑ p∈P,f p:=by
  rw [prod_one_sub_ordered,sub_sub_cancel]
  apply sum_le_sum
  intro p hp
  have aC:(∏ q∈P with q < p,(1 - f q))≤1:=prod_le_one
    (fun q hq => sub_nonneg.mpr (hf q (mem_filter.mp hq).1).2)
    (fun q hq => by linarith [(hf q (mem_filter.mp hq).1).1])
  simpa only [mul_one] using mul_le_mul_of_nonneg_left aC (hf p hp).1
open Classical in
theorem xph (P:Finset ℕ) (q:ℕ→ℝ)
    (hq : ∀ p∈P,0≤q p∧q p≤1) (E:Finset ℕ→ Prop) :
    |(∑ S∈P.powerset,if E S then xaq P q S else 0) -
      (∑ S∈P.powerset,if E S then xbQ P q S else 0)| ≤
      ∑ p∈P,(q p)^2:=by
  have hδ (S:Finset ℕ) (hS:S∈P.powerset) :
      0≤xaq P q S - xbQ P q S:=
    sub_nonneg.mpr (xpj (mem_powerset.mp hS) hq)
  calc
    _ = |∑ S∈P.powerset,if E S then
        xaq P q S - xbQ P q S else 0|:=by
      congr 1
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro S _
      split_ifs <;> ring
    _ = ∑ S∈P.powerset,if E S then
        xaq P q S - xbQ P q S else 0:=
      abs_of_nonneg (sum_nonneg (fun S hS => by split_ifs <;> first | exact hδ S hS | rfl))
    _ ≤ ∑ S∈P.powerset,(xaq P q S - xbQ P q S):=by
      apply sum_le_sum
      intro S hS
      split_ifs <;> first | exact le_refl _ | exact hδ S hS
    _=1 - ∏ p∈P,(1 - (q p)^2):=by
      rw [sum_sub_distrib,xeh,xpk]
    _ ≤ _:=xlx P (fun p hp =>⟨sq_nonneg _,by nlinarith [(hq p hp).1,(hq p hp).2]⟩)
open Classical in
theorem xmg (P:Finset ℕ) (hP : ∀ p∈P,p.Prime)
    {N:ℕ} (hN:N ≠ 0) (hcut : ∀ p∈P,N < p)
    {z:ℝ} (hz:0≤z) (hz1:z≤1) (E:Finset ℕ→ Prop) :
    |(∑ S∈P.powerset,if E S then xaq P (fun p => z/p) S else 0) -
      (∑ S∈P.powerset,if E S then xbQ P (fun p => z/p) S else 0)| ≤
      z^2/(N:ℝ):=by
  have hq : ∀ p∈P,0≤z/(p:ℝ)∧z/(p:ℝ)≤1:=by
    intro p hp
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).pos
    have hp1:(1:ℝ)≤p:=by exact_mod_cast (hP p hp).one_le
    exact ⟨div_nonneg hz hp0.le,(div_le_one hp0).mpr (hz1.trans hp1)⟩
  calc
    _ ≤ ∑ p∈P,(z/(p:ℝ))^2:=xph P _ hq E
    _=z^2 * ∑ p∈P,1/(p:ℝ)^2:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    _≤z^2*(1/(N:ℝ)):=
      mul_le_mul_of_nonneg_left (xeS P hN hcut) (sq_nonneg z)
    _ = _:=by ring
end
section
open Finset ArithmeticFunction
theorem xlZ (S:Finset ℕ) (hS : ∀ p∈S,p.Prime) :
    Squarefree (∏ p∈S,p):=by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
  · exact fun p hp => (hS p hp).squarefree
theorem xlS (S:Finset ℕ) (hS : ∀ p∈S,p.Prime) :
    cardFactors (∏ p∈S,p)=S.card:=by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
      have bN:=hS p (mem_insert_self p S)
      have bW : ∀ q∈S,q.Prime:=fun q hq => hS q (mem_insert_of_mem hq)
      rw [prod_insert hp,cardFactors_mul bN.ne_zero
        (prod_ne_zero_iff.mpr (fun q hq => (bW q hq).ne_zero)),
        cardFactors_apply_prime bN,ih bW,card_insert_of_notMem hp]
      omega
theorem xpi {P S E:Finset ℕ} (z:ℝ)
    (hP : ∀ p∈P,p.Prime) (hS:S ⊆ P) (hE:Disjoint S E) :
    xbQ P (fun p => z/p) S =
      xaH P z*xaY E z (∏ p∈S,p)/(∏ p∈S,p:ℕ):=by
  have hSP : ∀ p∈S,p.Prime:=fun p hp => hP p (hS hp)
  have cz:xaY E z (∏ p∈S,p)=z^S.card:=by
    simp only [xaY,ArithmeticFunction.coe_mk,Nat.primeFactors_prod hSP,
      hE,if_pos,xbd,xlZ S hSP,
      xlS S hSP]
  rw [cz]
  simp only [xbQ,xaH,prod_div_distrib,prod_const,Nat.cast_prod]
  ring
noncomputable def xcW (P:Finset ℕ) (z:ℝ) (n:ℕ):ℝ:=
  ∑ S∈P.powerset,if (∏ p∈S,p)=n then
    xbQ P (fun p => z/p) S else 0
theorem xpd {P S:Finset ℕ} (z:ℝ)
    (hP : ∀ p∈P,p.Prime) (hS:S ⊆ P) :
    xcW P z (∏ p∈S,p)=xbQ P (fun p => z/p) S:=by
  classical
  unfold xcW
  rw [sum_eq_single S]
  · simp
  · intro T hT hTS
    have hne:(∏ p∈T,p) ≠ ∏ p∈S,p:=
      fun heq => hTS (xlT hP (mem_powerset.mp hT) hS heq)
    simp [hne]
  · intro hn
    exact False.elim (hn (mem_powerset.mpr hS))
theorem xpe {P:Finset ℕ} (z:ℝ) (n:ℕ)
    (hn:n ∉ P.powerset.image (fun S => ∏ p∈S,p)) :
    xcW P z n=0:=by
  classical
  apply sum_eq_zero
  intro S hS
  have hne:(∏ p∈S,p) ≠ n:=fun heq => hn (mem_image.mpr ⟨S,hS,heq⟩)
  simp [hne]
theorem xpf {U:ℝ} {N n:ℕ}
    (hnU:(n:ℝ)≤U) (z:ℝ) :
    xcW (xaD U N) z n =
      xaH (xaD U N) z*xaY (Nat.primesLE N) z n/n:=by
  classical
  let P:=xaD U N
  have hP : ∀ p∈P,p.Prime:=fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  by_cases hn:n∈P.powerset.image (fun S => ∏ p∈S,p)
  · obtain ⟨S,hSP,hSn⟩ :=mem_image.mp hn
    have hS:S ⊆ P:=mem_powerset.mp hSP
    have hd:Disjoint S (Nat.primesLE N):=by
      apply disjoint_left.mpr
      intro p hp ag
      have hgt:(N:ℝ) < p:=(mem_filter.mp (hS hp)).2
      have hle:p≤N:=(Nat.mem_primesLE.mp ag).1
      exact (not_lt_of_ge (by exact_mod_cast hle)) hgt
    rw [← hSn,xpd z hP hS]
    exact xpi z hP hS hd
  · rw [xpe z n hn]
    by_cases hd:Disjoint n.primeFactors (Nat.primesLE N)
    · by_cases hsq:Squarefree n
      · have hsub:n.primeFactors ⊆ P:=by
          intro p hp
          have bN:=Nat.prime_of_mem_primeFactors hp
          have hpn:p≤n:=Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)
          have hpU:(p:ℝ)≤U:=(by exact_mod_cast hpn:(p:ℝ)≤n).trans hnU
          have hpN:N < p:=by
            by_contra hnot
            exact disjoint_left.mp hd hp (Nat.mem_primesLE.mpr ⟨by omega,bN⟩)
          exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpU,bN⟩,by exact_mod_cast hpN⟩
        exact False.elim (hn (mem_image.mpr ⟨n.primeFactors,mem_powerset.mpr hsub,
          Nat.prod_primeFactors_of_squarefree hsq⟩))
      · simp [xaY,hd,xbd,hsq]
    · simp [xaY,hd]
open Classical in
theorem xgn (P:Finset ℕ) (z:ℝ) (K:Finset ℕ) :
    (∑ n∈K,xbW P z n) =
      ∑ S∈P.powerset,if (∏ p∈S,p)∈K then xaq P (fun p => z/p) S else 0:=by
  unfold xbW
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  simp only [eq_comm (a:=∏ p∈S,p)]
  simp
open Classical in
theorem xpg (P:Finset ℕ) (z:ℝ) (K:Finset ℕ) :
    (∑ n∈K,xcW P z n) =
      ∑ S∈P.powerset,if (∏ p∈S,p)∈K then xbQ P (fun p => z/p) S else 0:=by
  unfold xcW
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  simp only [eq_comm (a:=∏ p∈S,p)]
  simp
theorem xlR {U:ℝ} {N:ℕ} (hN:N ≠ 0)
    {z:ℝ} (hz:0≤z) (hz1:z≤1) (K:Finset ℕ)
    (hK : ∀ n∈K,(n:ℝ)≤U) :
    |(∑ n∈K,xbW (xaD U N) z n) -
      xaH (xaD U N) z *
        ∑ n∈K,xaY (Nat.primesLE N) z n/n| ≤ z^2/(N:ℝ):=by
  have heq:xaH (xaD U N) z *
      (∑ n∈K,xaY (Nat.primesLE N) z n/n) =
      ∑ n∈K,xcW (xaD U N) z n:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    rw [xpf (hK n hn) z]
    ring
  classical
  have hP : ∀ p∈xaD U (N:ℝ),p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hcut : ∀ p∈xaD U (N:ℝ),N < p:=by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2
  have h:=xmg (xaD U (N:ℝ)) hP hN hcut hz hz1
    (fun S:Finset ℕ => (∏ p∈S,p)∈K)
  rw [heq,xgn,xpg]
  convert! h using 1
  congr 1
  congr 1 <;> apply sum_congr rfl <;> intro S _ <;> split_ifs <;> rfl
end
section
open Filter Finset
open scoped Topology
noncomputable def xbJ (z:ℝ) (p:ℕ):ℝ:=
  (1+z/(p:ℝ))*(1 - 1/(p:ℝ))^z
noncomputable def xcf (z:ℝ) (n:ℕ):ℝ:=
  if n.Prime then xbJ z n else 1
theorem xkK {x:ℝ} (hx:0≤x) (fj:x≤1/2) :
    |Real.log (1+x) - x| ≤ 2*x^2:=by
  have h:=Real.abs_log_sub_add_sum_range_le
    (show |-x| < 1 by rw [abs_neg,abs_of_nonneg hx]; linarith) 1
  have aH : |Real.log (1+x) - x| ≤ x^2/(1 - x):=by
    simpa [abs_neg,abs_of_nonneg hx,sub_neg_eq_add,sub_eq_add_neg,add_comm] using h
  apply aH.trans
  apply (div_le_iff₀ (show 0 < 1 - x by linarith)).mpr
  nlinarith [mul_nonneg (sq_nonneg x) (show 0≤1 - 2*x by linarith)]
theorem xoB {z:ℝ} (hz:0≤z) {p:ℕ} (hp:p.Prime) :
    0 < xbJ z p:=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
  have hp1:(1:ℝ) < p:=by exact_mod_cast hp.one_lt
  apply mul_pos
  · have h:=div_nonneg hz hp0.le
    linarith
  · apply Real.rpow_pos_of_pos
    have h:=(div_lt_one hp0).mpr hp1
    linarith
theorem xoA {z:ℝ} (hz:0≤z) (hz1:z≤1)
    {p:ℕ} (hp:p.Prime) :
    |Real.log (xbJ z p)| ≤ 4/(p:ℝ)^2:=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
  have hp1:(1:ℝ) < p:=by exact_mod_cast hp.one_lt
  have hp2:(2:ℝ)≤p:=by exact_mod_cast hp.two_le
  have hsub:0 < 1 - 1/(p:ℝ):=by
    have h:=(div_lt_one hp0).mpr hp1
    linarith
  have hadd:0 < 1+z/(p:ℝ):=by positivity
  have ck:z/(p:ℝ)≤1/2:=(div_le_iff₀ hp0).mpr (by linarith)
  have hrec:1/(p:ℝ)≤1/2:=(div_le_iff₀ hp0).mpr (by linarith)
  have h₁:=xkK (div_nonneg hz hp0.le) ck
  have h₂:=xey (by positivity:(0:ℝ)≤1/p) hrec
  have heq:Real.log (xbJ z p) =
      (Real.log (1+z/(p:ℝ)) - z/p)+z *
        (Real.log (1 - 1/(p:ℝ))+1/p):=by
    rw [xbJ,Real.log_mul hadd.ne' (Real.rpow_pos_of_pos hsub z).ne',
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
theorem xgk {z:ℝ} (hz:0≤z) (n:ℕ) :
    0 < xcf z n:=by
  by_cases hn:n.Prime
  · simpa only [xcf,if_pos hn] using xoB hz hn
  · simp [xcf,hn]
theorem xgj {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    Summable (fun n => Real.log (xcf z n)):=by
  have hsum:=(Real.summable_one_div_nat_pow.mpr (by norm_num:1 < (2:ℕ))).mul_left 4
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hsum
  intro n
  rw [Real.norm_eq_abs]
  by_cases hn:n.Prime
  · simpa only [xcf,if_pos hn,mul_one_div] using xoA hz hz1 hn
  · simp [xcf,hn]
theorem xlL {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    Multipliable (xcf z):=
  Real.multipliable_of_summable_log (xgk hz) (xgj hz hz1)
theorem xoE {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    0 < ∏' n:ℕ,xcf z n:=by
  rw [← Real.rexp_tsum_eq_tprod (xgk hz) (xgj hz hz1)]
  exact Real.exp_pos _
theorem xha (z:ℝ) :
    (∏' n:ℕ,xcf z n) =
      ∏' p : {p:ℕ // p.Prime},xbJ z p:=by
  calc
    _ = ∏' n:ℕ,({p:ℕ | p.Prime}.mulIndicator (xbJ z)) n:=by
      apply tprod_congr
      intro n
      by_cases hn:n.Prime <;> simp [xcf,Set.mulIndicator,hn]
    _ = _:=(tprod_subtype {p:ℕ | p.Prime} (xbJ z)).symm
theorem xoC (z:ℝ) (N:ℕ) :
    (∏ n∈range (N+1),xcf z n) =
      ∏ p∈Nat.primesLE N,xbJ z p:=by
  have hset:(range (N+1)).filter Nat.Prime=Nat.primesLE N:=by
    ext p
    simp only [mem_filter,mem_range,Nat.mem_primesLE]
    constructor
    · rintro ⟨hpN,hp⟩
      exact ⟨by omega,hp⟩
    · rintro ⟨hpN,hp⟩
      exact ⟨by omega,hp⟩
  simp only [xcf]
  rw [← prod_filter,hset]
theorem xoD {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    Tendsto (fun N => ∏ p∈Nat.primesLE N,xbJ z p)
      atTop (𝓝 (∏' p : {p:ℕ // p.Prime},xbJ z p)):=by
  have h:=(xlL hz hz1).tendsto_prod_tprod_nat.comp
    (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,xoC,xha] using h
end
section
open Finset
theorem squarefreeWeight_abs_le_one {z:ℝ} (hz:0≤z) (hz1:z≤1) (n:ℕ) :
    |xbd z n| ≤ 1:=by
  unfold xbd
  simp only [ArithmeticFunction.coe_mk]
  split_ifs
  · rw [abs_of_nonneg (pow_nonneg hz _)]
    exact pow_le_one₀ hz hz1
  · norm_num
theorem xoG {z:ℝ} (hz:0≤z) (hz1:z≤1) (N:ℕ) :
    |∑ n∈ Ioc 0 N,xbd z n| ≤ N:=by
  calc
    _ ≤ ∑ n∈ Ioc 0 N,|xbd z n|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n∈ Ioc 0 N,(1:ℝ):=sum_le_sum fun n _ => squarefreeWeight_abs_le_one hz hz1 n
    _ = _:=by simp
noncomputable def xcE (E:Finset ℕ) (z:ℝ) (N V:ℕ):ℝ:=
  ∑ v∈ Ioc V N,xaj E z v *
    ∑ m∈ Ioc 0 (N/v),xbd z m
theorem xnd (E:Finset ℕ) {z:ℝ}
    (hz:0≤z) (hz1:z≤1) (N V:ℕ) :
    |xcE E z N V| ≤
      (N:ℝ) * ∑ v∈ Ioc V N,|xaj E z v| / (v:ℝ):=by
  unfold xcE
  calc
    _ ≤ ∑ v∈ Ioc V N,|xaj E z v *
        ∑ m∈ Ioc 0 (N/v),xbd z m|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ v∈ Ioc V N,(N:ℝ)*(|xaj E z v| / v):=by
      apply sum_le_sum
      intro v hv
      have bj:0 < v:=(mem_Ioc.mp hv).1.trans_le' (Nat.zero_le V)
      have fd : (0:ℝ) < v:=by exact_mod_cast bj
      have cj:((N/v:ℕ):ℝ)≤(N:ℝ)/v:=by
        apply (le_div_iff₀ fd).mpr
        exact_mod_cast Nat.div_mul_le_self N v
      rw [abs_mul]
      calc
        _ ≤ |xaj E z v| * ((N/v:ℕ):ℝ):=
          mul_le_mul_of_nonneg_left (xoG hz hz1 _) (abs_nonneg _)
        _ ≤ |xaj E z v| * ((N:ℝ)/v):=
          mul_le_mul_of_nonneg_left cj (abs_nonneg _)
        _ = _:=by ring
    _ = _:=(mul_sum _ _ _).symm
theorem xfG {ι:Type*} (s:Finset ι) (v a:ι→ℝ)
    {V ε:ℝ} (hV:0 < V) (hε:0 ≤ ε)
    (hv : ∀ i∈s,V≤v i) (ha : ∀ i∈s,0≤a i) :
    (∑ i∈s,a i/v i) ≤
      (∑ i∈s,a i/(v i)^(1 - ε))/V^ε:=by
  have bZ:0 < V^ε:=Real.rpow_pos_of_pos hV _
  apply (le_div_iff₀ bZ).mpr
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have hvi:0 < v i:=hV.trans_le (hv i hi)
  have hpow:V^ε≤(v i)^ε:=Real.rpow_le_rpow hV.le (hv i hi) hε
  calc
    a i/v i*V^ε≤a i/v i*(v i)^ε:=
      mul_le_mul_of_nonneg_left hpow (div_nonneg (ha i hi) hvi.le)
    _=a i/(v i)^(1 - ε):=by
      rw [Real.rpow_sub hvi,Real.rpow_one]
      field_simp
theorem xne (E:Finset ℕ) {z ε:ℝ}
    (hz:0≤z) (hz1:z≤1) (hε:0 ≤ ε) (N V:ℕ) (hV:0 < V) :
    |xcE E z N V| ≤
      ((N:ℝ)/(V:ℝ)^ε) *
        ∑ v∈ Ioc V N,|xaj E z v| / (v:ℝ)^(1 - ε):=by
  have hV' : (0:ℝ) < V:=by exact_mod_cast hV
  have h:=xfG (Ioc V N) (fun v:ℕ => (v:ℝ))
    (fun v => |xaj E z v|) hV' hε
    (fun v hv => by exact_mod_cast (mem_Ioc.mp hv).1.le)
    (fun _ _ => abs_nonneg _)
  calc
    _≤(N:ℝ) * ∑ v∈ Ioc V N,|xaj E z v| / (v:ℝ):=
      xnd E hz hz1 N V
    _≤(N:ℝ)*((∑ v∈ Ioc V N,|xaj E z v| /
        (v:ℝ)^(1 - ε))/(V:ℝ)^ε):=
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _:=by ring
end
section
open Finset
noncomputable def xbg (E:Finset ℕ) (z s:ℝ) (n:ℕ):ℝ:=
  xaj E z n/(n:ℝ)^s
@[simp] theorem xov (E:Finset ℕ) (z s:ℝ) :
    xbg E z s 1=1:=by
  simp [xbg]
theorem xou (E:Finset ℕ) (z s:ℝ) {m n:ℕ}
    (hmn:m.Coprime n) :
    xbg E z s (m*n) =
      xbg E z s m*xbg E z s n:=by
  simp only [xbg,(xgU E z).map_mul_of_coprime hmn,
    Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring
theorem xgW (E:Finset ℕ) (z s:ℝ) {p:ℕ}
    (hp:p.Prime) (k:ℕ) :
    xbg E z s (p^k) =
      (if p∈E then -z/(p:ℝ)^s else 0)^k:=by
  by_cases hk:k=0
  · simp [hk]
  simp only [xbg,xdY E z hp hk,Nat.cast_pow,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg p),mul_comm (k:ℝ) s,
    Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  split_ifs <;> simp [div_pow,hk]
theorem xgX (E:Finset ℕ) {z s:ℝ}
    (hz : |z| < 1) (hs:0≤ s) {p:ℕ} (hp:p.Prime) :
    ‖(if p∈E then -z/(p:ℝ)^s else 0)‖ < 1:=by
  by_cases hpE:p∈E
  · have hp1:(1:ℝ)≤p:=by exact_mod_cast hp.one_lt.le
    have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
    have hpow:(1:ℝ)≤(p:ℝ)^s:=Real.one_le_rpow hp1 hs
    simp only [hpE,if_pos,Real.norm_eq_abs,abs_div,abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos hp0 s)]
    exact (div_lt_one (Real.rpow_pos_of_pos hp0 s)).mpr (hz.trans_le hpow)
  · simp [hpE]
theorem xow (E:Finset ℕ) (z s:ℝ) :
    Function.support (xbg E z s) ⊆ Nat.factoredNumbers E:=by
  intro n hn
  rw [Function.mem_support] at hn
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
  have hn0:n ≠ 0:=by
    intro h
    subst n
    simp [xbg] at hn
  refine ⟨hn0,?_⟩
  by_contra h
  simp [xbg,xaj,hn0,h] at hn
theorem xgT (E:Finset ℕ) {z s:ℝ}
    (hz : |z| < 1) (hs:0≤ s) :
    Summable (fun n => ‖xbg E z s n‖)∧
      HasSum (xbg E z s)
        (∏ p∈E with p.Prime,(1+z/(p:ℝ)^s)⁻¹):=by
  have af : ∀ {p:ℕ},p.Prime→
      Summable (fun k => ‖xbg E z s (p^k)‖):=by
    intro p hp
    simp_rw [xgW E z s hp]
    exact summable_norm_geometric_of_norm_lt_one
      (xgX E hz hs hp)
  obtain ⟨aX,hsum⟩ :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      (xov E z s) (xou E z s) af E
  have bA:=xow E z s
  have dj:Function.support (fun n => ‖xbg E z s n‖) ⊆
      Nat.factoredNumbers E:=by
    intro n hn
    apply bA
    simpa only [Function.mem_support,norm_ne_zero_iff] using hn
  refine ⟨((hasSum_subtype_iff_of_support_subset dj).mp aX.hasSum).summable,?_⟩
  apply (hasSum_subtype_iff_of_support_subset bA).mp
  convert! hsum using 1
  apply prod_congr rfl
  intro p hp
  obtain ⟨_,aM⟩ :=mem_filter.mp hp
  simp_rw [xgW E z s aM]
  rw [(hasSum_geometric_of_norm_lt_one
    (xgX E hz hs aM)).tsum_eq]
  simp [mem_of_mem_filter p hp,sub_eq_add_neg,neg_div]
theorem xos (E:Finset ℕ) {z:ℝ} (hz : |z| < 1) :
    HasSum (fun n => xaj E z n/(n:ℝ))
      (∏ p∈E with p.Prime,(1+z/(p:ℝ))⁻¹):=by
  have h:=(xgT E hz (by norm_num:(0:ℝ)≤1)).2
  have hf:xbg E z 1=fun n => xaj E z n/(n:ℝ):=by
    funext n
    simp [xbg]
  rw [hf] at h
  simpa using h
theorem xot (E:Finset ℕ) {z:ℝ} (hz:0≤z)
    (s:ℝ) (n:ℕ) :
    |xbg E z s n| = xbg E (-z) s n:=by
  simp only [xbg,abs_div,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s),
    xaj,ArithmeticFunction.coe_mk]
  split_ifs <;> simp [abs_pow,abs_neg,abs_of_nonneg hz]
theorem xeQ (E:Finset ℕ) {z s:ℝ}
    (hz:0≤z) (hz1:z < 1) (hs:0≤ s) :
    HasSum (fun n => |xaj E z n| / (n:ℝ)^s)
      (∏ p∈E with p.Prime,(1 - z/(p:ℝ)^s)⁻¹):=by
  have hz' : |-z| < 1:=by simpa [abs_of_nonneg hz] using hz1
  have h:=(xgT E hz' hs).2
  have hf:xbg E (-z) s =
      fun n => |xaj E z n| / (n:ℝ)^s:=by
    funext n
    rw [← xot E hz]
    simp [xbg,abs_div,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s)]
  rw [hf] at h
  simpa [neg_div,sub_eq_add_neg] using h
theorem xoq (E S:Finset ℕ) {z s:ℝ}
    (hz:0≤z) (aj:z≤1/2) (hs:0≤ s) :
    (∑ n∈S,|xaj E z n| / (n:ℝ)^s) ≤
      Real.exp (2*z * ∑ p∈E with p.Prime,1/(p:ℝ)^s):=by
  have hsum:=xeQ E hz (by linarith) hs
  calc
    _ ≤ ∏ p∈E with p.Prime,(1 - z/(p:ℝ)^s)⁻¹:=by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum S (fun n _ =>
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) s))
    _≤Real.exp (2 * ∑ p∈E with p.Prime,z/(p:ℝ)^s):=by
      apply xku
      intro p hp
      have hp1:(1:ℝ)≤p:=by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
      have hpow:=Real.one_le_rpow hp1 hs
      refine ⟨div_nonneg hz (by positivity),?_⟩
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    _ = _:=by
      congr 1
      simp only [div_eq_mul_inv,one_mul,← mul_sum]
      ring
end
section
open Filter Asymptotics
open scoped Topology
def xae (B:ℕ):ℕ:=B^1000
noncomputable def xbs (B:ℕ):ℝ:=Real.exp (4*(B:ℝ))
noncomputable def xaN (B:ℕ):ℝ:=
  (B:ℝ)/(1000*Real.log B)
noncomputable def xab (B:ℕ):Finset ℕ:=
  xaD (xbs B) (xae B)
theorem xcx:Tendsto xae atTop atTop:=
  tendsto_pow_atTop (by norm_num:(1000:ℕ) ≠ 0)
theorem xhs:Tendsto xbs atTop atTop:=
  Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:(0:ℝ) < 4))
theorem xeX :
    ∀ᶠ B in atTop,(xae B:ℝ)≤xbs B:=by
  have h:=(isLittleO_pow_exp_pos_mul_atTop 1000 (by norm_num:(0:ℝ) < 4)).def
    (by norm_num:(0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with B hB
  have hpow:(0:ℝ)≤(B:ℝ)^1000:=pow_nonneg (Nat.cast_nonneg B) _
  simpa only [Real.norm_eq_abs,abs_of_nonneg hpow,
    abs_of_pos (Real.exp_pos _),one_mul,xae,xbs,
    Nat.cast_pow] using hB
theorem xef {B:ℕ} (hB:1 < B):0 < xaN B:=by
  have aF:(1:ℝ) < B:=by exact_mod_cast hB
  exact div_pos (by linarith) (mul_pos (by norm_num) (Real.log_pos aF))
theorem xhr:Tendsto xaN atTop atTop:=by
  have hlim:Tendsto (fun B:ℕ => 1000*(Real.log B/(B:ℝ)))
      atTop (𝓝 0):=by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul 1000
  have hpos : ∀ᶠ B:ℕ in atTop,0 < 1000*(Real.log B/(B:ℝ)):=by
    filter_upwards [eventually_gt_atTop 1] with B hB
    have aF:(1:ℝ) < B:=by exact_mod_cast hB
    exact mul_pos (by norm_num) (div_pos (Real.log_pos aF) (by linarith))
  have hgt:Tendsto (fun B:ℕ => 1000*(Real.log B/(B:ℝ)))
      atTop (𝓝[>] 0):=tendsto_nhdsWithin_iff.mpr ⟨hlim,hpos⟩
  convert! hgt.inv_tendsto_nhdsGT_zero using 1
  ext B
  simp only [xaN,Pi.inv_apply,mul_inv_rev,inv_div]
  ring
theorem xhv (B:ℕ) :
    Real.log (xbs B)/Real.log (xae B) =
      4*xaN B:=by
  simp only [xbs,Real.log_exp,xae,Nat.cast_pow,
    Real.log_pow,xaN]
  ring
theorem xhx
    (hM:PI.xan)
    {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    Tendsto (fun B => xaH (xab B) z *
      xaN B^z) atTop (𝓝 ((4:ℝ)^(-z))):=by
  have h:=xlO hM xae xbs
    xcx xhs xeX hz hz1
  simp_rw [xhv] at h
  have hdiv:=h.div_const ((4:ℝ)^z)
  have heq:(fun B => xaH (xaD (xbs B)
      (xae B)) z*(4*xaN B)^z/(4:ℝ)^z)
      =ᶠ[atTop] (fun B => xaH (xab B) z*xaN B^z):=by
    filter_upwards [eventually_gt_atTop 1] with B hB
    rw [Real.mul_rpow (by norm_num:(0:ℝ)≤4) (xef hB).le]
    change _=xaH (xaD (xbs B) (xae B)) z*_
    have fw:(4:ℝ)^z ≠ 0:=(Real.rpow_pos_of_pos (by norm_num) z).ne'
    field_simp
  simpa [Real.rpow_neg (by norm_num:(0:ℝ)≤4)] using hdiv.congr' heq
end
section
open Filter Finset
open scoped Topology
theorem xob {p P:ℝ} (hp:0 < p) (hpP:p≤P)
    (hlog:0 < Real.log P) :
    1/p^(1 - 1/Real.log P)≤Real.exp 1/p:=by
  have hpow:p^(1/Real.log P)≤Real.exp 1:=by
    rw [Real.rpow_def_of_pos hp]
    apply Real.exp_le_exp.mpr
    have hle:Real.log p≤Real.log P:=Real.log_le_log hp hpP
    simpa only [mul_one_div] using (div_le_one hlog).mpr hle
  rw [Real.rpow_sub hp,Real.rpow_one]
  simpa only [one_div_div] using div_le_div_of_nonneg_right hpow hp.le
theorem xoa (P:ℕ) (hlog:0 < Real.log P) :
    (∑ p∈Nat.primesLE P,1/(p:ℝ)^(1 - 1/Real.log P)) ≤
      Real.exp 1*xbP P:=by
  simp only [xbP,Nat.floor_natCast,mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpP,aM⟩ :=Nat.mem_primesLE.mp hp
  simpa only [mul_one_div] using xob
    (by exact_mod_cast aM.pos) (by exact_mod_cast hpP) hlog
theorem xdZ
    (hM:PI.xan) :
    ∃ A:ℝ,0 < A∧∀ (P:ℕ) (S:Finset ℕ) (z:ℝ),
      2≤P→1≤Real.log P→0≤z→ z≤1/2→
      (∑ n∈S,|xaj (Nat.primesLE P) z n| /
        (n:ℝ)^(1 - 1/Real.log P)) ≤
        A*(Real.log P)^(Real.exp 1):=by
  obtain ⟨M,C,hC,aa⟩ :=hM
  refine ⟨Real.exp (Real.exp 1*(|M| + C)),Real.exp_pos _,?_⟩
  intro P S z hP hlog hz aj
  have aV:0 < Real.log P:=by linarith
  have cB:0≤1 - 1/Real.log P:=by
    have h:=(div_le_one aV).mpr hlog
    linarith
  have de:xbP P≤Real.log (Real.log P) + |M| + C:=by
    have h:=(abs_le.mp (aa P (by exact_mod_cast hP))).2
    have fo:C/Real.log P≤C:=(div_le_iff₀ aV).mpr (by nlinarith)
    have fp:=le_abs_self M
    simp only [← xds] at h
    change xbP P - Real.log (Real.log P) - M≤C/Real.log P at h
    linarith
  have aM:(Nat.primesLE P).filter Nat.Prime=Nat.primesLE P:=
    filter_true_of_mem (fun p hp => (Nat.mem_primesLE.mp hp).2)
  calc
    _≤Real.exp (2*z * ∑ p∈Nat.primesLE P,
        1/(p:ℝ)^(1 - 1/Real.log P)):=by
      simpa only [aM] using xoq
        (Nat.primesLE P) S hz aj cB
    _≤Real.exp (∑ p∈Nat.primesLE P,1/(p:ℝ)^(1 - 1/Real.log P)):=by
      apply Real.exp_le_exp.mpr
      have hsum:0 ≤ ∑ p∈Nat.primesLE P,1/(p:ℝ)^(1 - 1/Real.log P):=
        sum_nonneg (fun p _ => by positivity)
      nlinarith
    _≤Real.exp (Real.exp 1*xbP P):=
      Real.exp_le_exp.mpr (xoa P aV)
    _≤Real.exp (Real.exp 1*(Real.log (Real.log P) + |M| + C)):=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left de (Real.exp_pos _).le)
    _ = _:=by
      rw [show Real.exp 1*(Real.log (Real.log P) + |M| + C) =
        Real.exp 1*(|M| + C)+Real.log (Real.log P)*Real.exp 1 by ring,
        Real.exp_add,← Real.rpow_def_of_pos aV]
theorem xnf
    (hM:PI.xan) :
    ∃ A:ℝ,0 < A∧∀ (P N V:ℕ) (z:ℝ),
      2≤P→1≤Real.log P→0 < V→0≤z→ z≤1/2→
      |xcE (Nat.primesLE P) z N V| ≤
        (N:ℝ)/(V:ℝ)^(1/Real.log P) *
          (A*(Real.log P)^(Real.exp 1)):=by
  obtain ⟨A,hA,el⟩ :=xdZ hM
  refine ⟨A,hA,fun P N V z hP hlog hV hz aj => ?_⟩
  have aV:0 < Real.log P:=by linarith
  exact (xne (Nat.primesLE P) hz (by linarith)
    (by positivity) N V hV).trans
      (mul_le_mul_of_nonneg_left (el P (Ioc V N) z hP hlog hz aj)
        (by positivity))
theorem xfR (k:ℕ) {v ε:ℝ} (hv:1≤v) (hε:0 < ε) :
    (Real.log v)^k≤((k.factorial:ℝ)/ε^k)*v^ε:=by
  have hv0:0 < v:=lt_of_lt_of_le zero_lt_one hv
  have ch:(0:ℝ) < k.factorial:=by exact_mod_cast k.factorial_pos
  have h:=(div_le_iff₀ ch).mp
    (Real.pow_div_factorial_le_exp (ε*Real.log v) (mul_nonneg hε.le (Real.log_nonneg hv)) k)
  have hexp:Real.exp (ε*Real.log v)=v^ε:=by
    rw [Real.rpow_def_of_pos hv0,mul_comm]
  rw [mul_pow,hexp] at h
  calc
    (Real.log v)^k≤(v^ε*(k.factorial:ℝ))/ε^k:=
      (le_div_iff₀ (pow_pos hε k)).mpr (by nlinarith [h])
    _ = _:=by ring
theorem xgV (E S:Finset ℕ) (k:ℕ)
    (z:ℝ) {ε:ℝ} (hε:0 < ε) :
    (∑ n∈S,|xaj E z n| / (n:ℝ)*(Real.log n)^k) ≤
      ((k.factorial:ℝ)/ε^k) *
        ∑ n∈S,|xaj E z n| / (n:ℝ)^(1 - ε):=by
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  by_cases hn0:n=0
  · simp [hn0]
  have bT:(0:ℝ) < n:=by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hn1:(1:ℝ)≤n:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  calc
    _≤(|xaj E z n| / (n:ℝ)) *
        (((k.factorial:ℝ)/ε^k)*(n:ℝ)^ε):=
      mul_le_mul_of_nonneg_left (xfR k hn1 hε) (by positivity)
    _ = _:=by
      rw [Real.rpow_sub bT,Real.rpow_one]
      field_simp
theorem xdX
    (hM:PI.xan) :
    ∃ A:ℝ,0 < A∧∀ (P:ℕ) (S:Finset ℕ) (z:ℝ) (k:ℕ),
      2≤P→1≤Real.log P→0≤z→ z≤1/2→
      (∑ n∈S,|xaj (Nat.primesLE P) z n| / (n:ℝ) *
        (Real.log n)^k) ≤
        A*(k.factorial:ℝ)*(Real.log P)^(Real.exp 1+k):=by
  obtain ⟨A,hA,aa⟩ :=xdZ hM
  refine ⟨A,hA,fun P S z k hP hlog hz aj => ?_⟩
  have aV:0 < Real.log P:=by linarith
  calc
    _≤((k.factorial:ℝ)/(1/Real.log P)^k) *
        ∑ n∈S,|xaj (Nat.primesLE P) z n| /
          (n:ℝ)^(1 - 1/Real.log P):=
      xgV _ _ k z (by positivity)
    _≤((k.factorial:ℝ)/(1/Real.log P)^k) *
        (A*(Real.log P)^(Real.exp 1)):=
      mul_le_mul_of_nonneg_left (aa P S z hP hlog hz aj) (by positivity)
    _ = _:=by
      rw [Real.rpow_add aV,Real.rpow_natCast]
      simp only [one_div,inv_pow,div_inv_eq_mul]
      ring
end
section
open Finset
noncomputable def xbS (E:Finset ℕ) (z:ℝ) (k n:ℕ):ℝ:=
  xaj E z n/(n:ℝ)*(Real.log n)^k
noncomputable def xbN (E:Finset ℕ) (z:ℝ) (k:ℕ):ℝ:=
  ∑' n,xbS E z k n
theorem xep (E:Finset ℕ) (z:ℝ) (k n:ℕ) :
    ‖xbS E z k n‖ =
      |xaj E z n| / (n:ℝ)*(Real.log n)^k:=by
  rw [xbS,Real.norm_eq_abs,abs_mul,abs_div,
    abs_of_nonneg (Nat.cast_nonneg n:(0:ℝ)≤n),
    abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) k)]
theorem xfo (E:Finset ℕ) {z:ℝ}
    (hz:0≤z) (hz1:z < 1) (k:ℕ) :
    Summable (fun n => ‖xbS E z k n‖):=by
  have aH:=(xeQ E hz hz1 (by norm_num:(0:ℝ)≤1/2)).summable
  have hdom:Summable (fun n => ((k.factorial:ℝ)/(1/2:ℝ)^k) *
      (|xaj E z n| / (n:ℝ)^(1 - (1/2:ℝ)))):=by
    simpa only [show (1:ℝ) - 1/2=1/2 by norm_num] using
      aH.mul_left ((k.factorial:ℝ)/(1/2:ℝ)^k)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hdom
  intro n
  rw [xep]
  simpa using xgV E {n} k z (by norm_num:(0:ℝ) < 1/2)
theorem xin (E:Finset ℕ) {z:ℝ} (hz : |z| < 1) :
    xbN E z 0 =
      ∏ p∈E with p.Prime,(1+z/(p:ℝ))⁻¹:=by
  simpa [xbN,xbS] using
    (xos E hz).tsum_eq
theorem xil
    (hM:PI.xan) :
    ∃ A:ℝ,0 < A∧∀ (P:ℕ) (z:ℝ) (k:ℕ),
      2≤P→1≤Real.log P→0≤z→ z≤1/2→
      |xbN (Nat.primesLE P) z k| ≤
        A*(k.factorial:ℝ)*(Real.log P)^(Real.exp 1+k):=by
  obtain ⟨A,hA,aa⟩ :=xdX hM
  refine ⟨A,hA,fun P z k hP hlog hz aj => ?_⟩
  have hsum:=xfo (Nat.primesLE P) hz (by linarith) k
  have aX:=hsum.tsum_le_of_sum_le (fun S => by
    simpa only [xep] using aa P S z k hP hlog hz aj)
  calc
    _ = ‖∑' n,xbS (Nat.primesLE P) z k n‖:=by
      rw [Real.norm_eq_abs,xbN]
    _ ≤ ∑' n,‖xbS (Nat.primesLE P) z k n‖:=norm_tsum_le_tsum_norm hsum
    _ ≤ _:=aX
end
section
open Finset Set
noncomputable def xaK (a:ℝ) (k:ℕ):ℝ:=
  (k.factorial:ℝ)⁻¹ *
    iteratedDerivWithin k (fun t:ℝ => (1 - t)^a) (Icc 0 (1/2)) 0
theorem xnv (a:ℝ) (n:ℕ) :
    ContDiffOn ℝ n (fun t:ℝ => (1 - t)^a) (Icc 0 (1/2)):=by
  apply ContDiffOn.rpow_const_of_ne
  · exact contDiffOn_const.sub contDiffOn_id
  · intro t ht
    linarith [ht.2]
theorem xny (a t:ℝ) (H:ℕ) :
    taylorWithinEval (fun u:ℝ => (1 - u)^a) H (Icc 0 (1/2)) 0 t =
      ∑ k∈range (H+1),xaK a k*t^k:=by
  rw [taylor_within_apply]
  apply sum_congr rfl
  intro k _
  simp only [sub_zero,smul_eq_mul,xaK]
  ring
theorem xnw (a:ℝ) (H:ℕ) :
    ∃ C:ℝ,0≤C∧∀ t:ℝ,0≤t→ t≤1/2→
      |(1 - t)^a - ∑ k∈range (H+1),xaK a k*t^k| ≤
        C*t^(H+1):=by
  obtain ⟨C,hC⟩ :=exists_taylor_mean_remainder_bound
    (by norm_num:(0:ℝ)≤1/2) (xnv a (H+1))
  refine ⟨max C 0,le_max_right _ _,fun t ht ht1 => ?_⟩
  have h:=hC t ⟨ht,ht1⟩
  rw [Real.norm_eq_abs,xny,sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht _))
theorem xnx (a L v:ℝ) (k:ℕ) (hL:0 < L) :
    L^a*(xaK a k*(v/L)^k) =
      xaK a k*v^k*L^(a - k):=by
  rw [Real.rpow_sub hL,Real.rpow_natCast,div_pow]
  ring
theorem xnz (a:ℝ) (H:ℕ) :
    ∃ C:ℝ,0≤C∧∀ L v:ℝ,0 < L→0≤v→ v≤L/2→
      |(L - v)^a - ∑ k∈range (H+1),
        xaK a k*v^k*L^(a - k)| ≤
          C*L^(a - (H+1))*v^(H+1):=by
  obtain ⟨C,hC,aa⟩ :=xnw a H
  refine ⟨C,hC,fun L v hL hv hvL => ?_⟩
  have ht:0≤v/L:=div_nonneg hv hL.le
  have ht1:v/L≤1/2:=(div_le_iff₀ hL).mpr (by linarith)
  have ci:(L - v)^a=L^a*(1 - v/L)^a:=by
    rw [← Real.mul_rpow hL.le (by linarith:0≤1 - v/L)]
    congr 1
    field_simp
  have hsum:(∑ k∈range (H+1),xaK a k*v^k*L^(a - k)) =
      L^a * ∑ k∈range (H+1),xaK a k*(v/L)^k:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    exact (xnx a L v k hL).symm
  rw [ci,hsum,← mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg hL.le a)]
  calc
    _≤L^a*(C*(v/L)^(H+1)):=
      mul_le_mul_of_nonneg_left (aa _ ht ht1) (Real.rpow_nonneg hL.le a)
    _ = _:=by
      rw [Real.rpow_sub hL,
        show (H:ℝ)+1=((H+1:ℕ):ℝ) by norm_cast,
        Real.rpow_natCast,div_pow]
      ring
@[simp] theorem shiftCoeffZero (a:ℝ):xaK a 0=1:=by simp [xaK]
end
section
open Finset
noncomputable def xbj (c:ℕ→ℝ) (E:Finset ℕ) (z:ℝ) (ν:ℕ):ℝ:=
  ∑ j∈range (ν+1),c j*xaK (z - 1 - j) (ν - j) *
    xbN E z (ν - j)
theorem xnb (c:ℕ→ℝ) (E:Finset ℕ) {z:ℝ} (hz : |z| < 1) :
    xbj c E z 0=c 0 *
      ∏ p∈E with p.Prime,(1+z/(p:ℝ))⁻¹:=by
  simp [xbj,xin E hz]
theorem xna (c:ℕ→ℝ) (E:Finset ℕ)
    (z L:ℝ) (H:ℕ) :
    (∑ ν∈range (H+1),xbj c E z ν*L^(z - 1 - ν)) =
      ∑ j∈range (H+1),c j *
        ∑ k∈range (H - j+1),xaK (z - 1 - j) k *
          xbN E z k*L^(z - 1 - j - k):=by
  let f:=fun j k:ℕ => c j*xaK (z - 1 - j) k *
    xbN E z k*L^(z - 1 - j - k)
  calc
    _ = ∑ ν∈range (H+1),∑ j∈range (ν+1),f j (ν - j):=by
      apply sum_congr rfl
      intro ν _
      rw [xbj,sum_mul]
      apply sum_congr rfl
      intro j hj
      have hjν:j ≤ ν:=by simpa only [mem_range,Nat.lt_succ_iff] using hj
      dsimp [f]
      rw [Nat.cast_sub hjν]
      congr 1
      congr 1
      ring
    _ = ∑ j∈range (H+1),∑ k∈range (H+1 - j),f j k:=
      sum_range_diag_flip (H+1) f
    _ = _:=by
      apply sum_congr rfl
      intro j hj
      have hjH:j≤H:=by simpa only [mem_range,Nat.lt_succ_iff] using hj
      rw [show H+1 - j=H - j+1 by omega,mul_sum]
      apply sum_congr rfl
      intro k _
      dsimp [f]
      ring
theorem xmZ
    (hM:PI.xan) (c:ℕ→ℝ)
    {z:ℝ} (hz:0≤z) (aj:z≤1/2) (ν:ℕ) :
    ∃ C:ℝ,0≤C∧∀ P:ℕ,2≤P→1≤Real.log P→
      |xbj c (Nat.primesLE P) z ν| ≤
        C*(Real.log P)^(Real.exp 1+ν):=by
  obtain ⟨A,hA,hmom⟩ :=xil hM
  let C:=∑ j∈range (ν+1),
    |c j*xaK (z - 1 - j) (ν - j)| * A*((ν - j).factorial:ℝ)
  have hC:0≤C:=sum_nonneg (fun _ _ => by positivity)
  refine ⟨C,hC,fun P hP hlog => ?_⟩
  unfold xbj
  calc
    _ ≤ ∑ j∈range (ν+1),
        |c j*xaK (z - 1 - j) (ν - j) *
          xbN (Nat.primesLE P) z (ν - j)|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ j∈range (ν+1),
        (|c j*xaK (z - 1 - j) (ν - j)| * A*((ν - j).factorial:ℝ)) *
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
        _ ≤ |c j*xaK (z - 1 - j) (ν - j)| *
            (A*((ν - j).factorial:ℝ)*(Real.log P)^(Real.exp 1+(ν - j:ℕ))):=
          mul_le_mul_of_nonneg_left (hmom P z (ν - j) hP hlog hz aj) (abs_nonneg _)
        _ ≤ |c j*xaK (z - 1 - j) (ν - j)| *
            (A*((ν - j).factorial:ℝ)*(Real.log P)^(Real.exp 1+ν)):=by
          gcongr
        _ = _:=by ring
    _ = _:=by rw [← sum_mul]
end
section
open Filter Finset
open scoped Topology
noncomputable def xdU (z:ℝ) (P:ℕ):ℝ:=
  xaS z * ∏ p∈Nat.primesLE P,(1+z/(p:ℝ))⁻¹
theorem xng {z:ℝ} (hz:0≤z) (P:ℕ) :
    xdU z P*(Real.log P)^z =
      (xaS z / ∏ p∈Nat.primesLE P,xbJ z p) *
        (Real.log P * ∏ p∈Nat.primesLE P,(1 - 1/(p:ℝ)))^z:=by
  let S:=Nat.primesLE P
  have af (p:ℕ) (hp:p∈S):0 < 1 - 1/(p:ℝ):=by
    have aM:=(Nat.mem_primesLE.mp hp).2
    have hp0:(0:ℝ) < p:=by exact_mod_cast aM.pos
    have hp1:(1:ℝ) < p:=by exact_mod_cast aM.one_lt
    have hh:=(div_lt_one hp0).mpr hp1
    linarith
  have hU:0 < ∏ p∈S,(1 - 1/(p:ℝ)):=prod_pos af
  have hA:0 < ∏ p∈S,(1+z/(p:ℝ)):=by
    apply prod_pos
    intro p hp
    have hp0:(0:ℝ) < p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
    have hh:=div_nonneg hz hp0.le
    linarith
  have hF:(∏ p∈S,xbJ z p) =
      (∏ p∈S,(1+z/(p:ℝ)))*(∏ p∈S,(1 - 1/(p:ℝ)))^z:=by
    simp only [xbJ,prod_mul_distrib]
    rw [Real.finsetProd_rpow S _ (fun p hp => (af p hp).le)]
  change (xaS z * ∏ p∈S,(1+z/(p:ℝ))⁻¹) *
    (Real.log P)^z=(xaS z / ∏ p∈S,xbJ z p) *
      (Real.log P * ∏ p∈S,(1 - 1/(p:ℝ)))^z
  rw [hF,Real.mul_rpow (Real.log_natCast_nonneg P) hU.le,prod_inv_distrib]
  have hUz:=(Real.rpow_pos_of_pos hU z).ne'
  field_simp [hA.ne',hUz]
theorem xnh
    (hM:PI.xay) {z:ℝ}
    (hz:0 < z) (hz1:z≤1) :
    Tendsto (fun P => xdU z P*(Real.log P)^z) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)):=by
  let G:=∏' p : {p:ℕ // p.Prime},xbJ z p
  have hG:0 < G:=by
    dsimp only [G]
    rw [← xha]
    exact xoE hz.le hz1
  have aC:Tendsto (fun P:ℕ => Real.log P *
      ∏ p∈Nat.primesLE P,(1 - 1/(p:ℝ))) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))):=by
    simpa only [← xds,Function.comp_def,Nat.floor_natCast] using
      hM.comp tendsto_natCast_atTop_atTop
  have h:=((tendsto_const_nhds:Tendsto (fun _:ℕ => xaS z) atTop
      (𝓝 (xaS z))).div
        (xoD hz.le hz1) hG.ne').mul
          (aC.rpow_const (Or.inr hz.le))
  have dA:xaS z/G *
      Real.exp (-Real.eulerMascheroniConstant)^z =
        Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z:=by
    change (G/Real.Gamma z)/G*_ = _
    rw [← Real.exp_mul]
    field_simp [hG.ne',(Real.Gamma_pos_of_pos hz).ne']
  rw [dA] at h
  exact h.congr' (Eventually.of_forall (fun P => (xng hz.le P).symm))
end
section
open Filter Finset
open scoped Topology
noncomputable def xbk (c:ℕ→ℝ) (z:ℝ) (j B:ℕ):ℝ:=
  xaH (xab B) z *
    xbj c (Nat.primesLE (xae B)) z j*(B:ℝ)^(z - j)
theorem xgm (E:Finset ℕ) (hE : ∀ p∈E,p.Prime)
    {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    0≤xaH E z∧xaH E z≤1:=by
  have af (p:ℕ) (hp:p∈E):0≤1 - z/(p:ℝ)∧1 - z/(p:ℝ)≤1:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hE p hp).pos
    have hp1:(1:ℝ)≤p:=by exact_mod_cast (hE p hp).one_le
    have hdiv:z/(p:ℝ)≤1:=(div_le_one hp0).mpr (hz1.trans hp1)
    constructor
    · linarith
    · linarith [div_nonneg hz hp0.le]
  exact ⟨prod_nonneg (fun p hp => (af p hp).1),
    prod_le_one (fun p hp => (af p hp).1) (fun p hp => (af p hp).2)⟩
theorem xaW (B:ℕ) : ∀ p∈xab B,p.Prime:=by
  intro p hp
  exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
theorem xnc (c:ℕ→ℝ) {z:ℝ}
    (hc:c 0=xaS z) (hz : |z| < 1) (P:ℕ) :
    xbj c (Nat.primesLE P) z 0=xdU z P:=by
  rw [xnb c _ hz,hc]
  have hp:(Nat.primesLE P).filter Nat.Prime=Nat.primesLE P:=
    filter_true_of_mem (fun p hp => (Nat.mem_primesLE.mp hp).2)
  simp only [xdU,hp]
theorem xeY {B:ℕ} (hB:1 < B) :
    xaN B*Real.log (xae B)=B:=by
  have aF:(1:ℝ) < B:=by exact_mod_cast hB
  have hlog:Real.log B ≠ 0:=(Real.log_pos aF).ne'
  simp only [xaN,xae,Nat.cast_pow,Real.log_pow]
  norm_num
  field_simp
theorem xgJ
    (hM:PI.xan)
    (hMP:PI.xay)
    (c:ℕ→ℝ) {z:ℝ} (hc:c 0=xaS z)
    (hz:0 < z) (hz1:z < 1) :
    Tendsto (fun B => xbk c z 0 B) atTop
      (𝓝 ((4:ℝ)^(-z) *
        (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z))):=by
  have dU:=(xnh hMP hz hz1.le).comp xcx
  have h:=(xhx hM hz.le hz1.le).mul dU
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with B hB
  have hR:0≤xaN B:=(xef hB).le
  have hlog:0≤Real.log (xae B):=Real.log_natCast_nonneg _
  have hpow:(xaN B)^z*(Real.log (xae B))^z=(B:ℝ)^z:=by
    rw [← Real.mul_rpow hR hlog,xeY hB]
  unfold xbk
  rw [Nat.cast_zero,sub_zero,
    xnc c hc (by rwa [abs_of_pos hz])]
  dsimp only [Function.comp_def]
  rw [mul_mul_mul_comm,hpow]
theorem xgI
    (hM:PI.xan)
    (c:ℕ→ℝ) {z:ℝ} (hz:0≤z) (aj:z≤1/2) (j:ℕ) :
    Tendsto (fun B => xbk c z (j+1) B) atTop (𝓝 0):=by
  obtain ⟨C,hC,aa⟩ :=xmZ hM c hz aj (j+1)
  let a:ℝ:=(j+1:ℕ) - z
  let r:ℝ:=Real.exp 1+(j+1:ℕ)
  have ha:0 < a:=by dsimp [a]; push_cast; linarith [Nat.cast_nonneg j (α:=ℝ)]
  have bQ:=((xdc r ha).const_mul
    (C*(1000:ℝ)^r)).comp tendsto_natCast_atTop_atTop
  simp only [mul_zero] at bQ
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ bQ
  have hP : ∀ᶠ B:ℕ in atTop,2≤xae B:=
    xcx.eventually (eventually_ge_atTop 2)
  have aU : ∀ᶠ B:ℕ in atTop,1≤Real.log (xae B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xcx)).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hP,aU,eventually_gt_atTop 1] with B hp hlog hB
  have aF:(1:ℝ) < B:=by exact_mod_cast hB
  have hB0:(0:ℝ) < B:=by linarith
  have hQ:=xgm _ (xaW B) hz (by linarith:z≤1)
  have hb:=aa (xae B) hp hlog
  rw [Real.norm_eq_abs,xbk,abs_mul,abs_mul,
    abs_of_nonneg hQ.1,abs_of_pos (Real.rpow_pos_of_pos hB0 _)]
  calc
    _≤1*(C*(Real.log (xae B))^(Real.exp 1+(j+1:ℕ))) *
        (B:ℝ)^(z - (j+1:ℕ)):=by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hQ.2 hb (abs_nonneg _) (by norm_num)) (Real.rpow_nonneg hB0.le _)
    _=C*(1000:ℝ)^r*((Real.log B)^r/(B:ℝ)^a):=by
      have hcut:Real.log (xae B)=1000*Real.log B:=by
        simp only [xae,Nat.cast_pow,Real.log_pow]; norm_num
      rw [one_mul,hcut,Real.mul_rpow (by norm_num:(0:ℝ)≤1000) (Real.log_pos aF).le]
      have hexp:z - (j+1:ℕ) = -a:=by dsimp [a]; ring
      rw [hexp,Real.rpow_neg hB0.le]
      dsimp [r]
      ring
end
section
open Filter Finset
open scoped Topology
noncomputable def xcg (c:ℕ→ℝ) (E:Finset ℕ)
    (z:ℝ) (H:ℕ) (L:ℝ):ℝ:=
  ∑ j∈range (H+1),xbj c E z j *
    (L^(z - 1 - j)+(z - 1 - j)*L^(z - 2 - j))
noncomputable def xaP (c:ℕ→ℝ) (z:ℝ) (H B:ℕ) (s:ℝ):ℝ:=
  (∑ j∈range (H+1),xbk c z j B*s^(z - 1 - j)) +
    ∑ j∈range (H+1),
      (xbk c z j B/B*(z - 1 - j))*s^(z - 2 - j)
theorem xnQ (c:ℕ→ℝ) (z:ℝ) (H B:ℕ) {s:ℝ}
    (hB:0 < B) (hs:0 < s) :
    xaP c z H B s =
      B*xaH (xab B) z *
        xcg c (Nat.primesLE (xae B)) z H (B*s):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  unfold xaP xcg
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold xbk
  have am:(B:ℝ)^(z - j)=B*(B:ℝ)^(z - 1 - j):=by
    rw [show z - (j:ℝ)=1+(z - 1 - j) by ring,Real.rpow_add hB0,Real.rpow_one]
  have ar:(B:ℝ)^(z - 1 - j)=B*(B:ℝ)^(z - 2 - j):=by
    rw [show z - 1 - (j:ℝ)=1+(z - 2 - j) by ring,Real.rpow_add hB0,Real.rpow_one]
  rw [Real.mul_rpow hB0.le hs.le,Real.mul_rpow hB0.le hs.le,am]
  have hBn:(B:ℝ) ≠ 0:=hB0.ne'
  field_simp
  rw [ar]
  ring
theorem xnN {a δ c:ℝ} {u:ℕ→ℝ}
    (ha:a≤0) (hδ:0 < δ) (hu:Tendsto u atTop (𝓝 c)) :
    TendstoUniformlyOn (fun (B:ℕ) (s:ℝ) => u B*s^a)
      (fun s => c*s^a) atTop (Set.Ici δ):=by
  have aX:Tendsto (fun n:ℕ => |u n - c| * δ^a) atTop (𝓝 0):=by
    simpa using ((hu.sub_const c).abs.mul_const (δ^a))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have ag:=aX.eventually (eventually_lt_nhds hε)
  filter_upwards [ag] with B hB
  intro s hs
  have hs0:0 < s:=hδ.trans_le hs
  have hp:=Real.rpow_le_rpow_of_nonpos hδ hs ha
  calc
    dist (c*s^a) (u B*s^a) = |u B - c| * s^a:=by
      rw [Real.dist_eq,← sub_mul,abs_mul,abs_sub_comm,
        abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    _ ≤ |u B - c| * δ^a:=mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    _ < ε:=hB
theorem xdG (S:Finset ℕ) (a c:ℕ→ℝ) (u:ℕ→ℕ→ℝ)
    {δ:ℝ} (hδ:0 < δ) (ha : ∀ j∈S,a j≤0)
    (hu : ∀ j∈S,Tendsto (fun B => u B j) atTop (𝓝 (c j))) :
    TendstoUniformlyOn (fun B s => ∑ j∈S,u B j*s^a j)
      (fun s => ∑ j∈S,c j*s^a j) atTop (Set.Ici δ):=by
  induction S using Finset.induction_on with
  | empty =>
      simpa using (tendsto_const_nhds:Tendsto (fun _:ℕ => (0:ℝ)) atTop (𝓝 0)).tendstoUniformlyOn_const (Set.Ici δ)
  | @insert i S hi ih =>
      have am:=xnN (ha i (mem_insert_self i S)) hδ (hu i (mem_insert_self i S))
      have bW:=ih (fun j hj => ha j (mem_insert_of_mem hj))
        (fun j hj => hu j (mem_insert_of_mem hj))
      convert! am.add bW using 1 <;> ext <;> simp [sum_insert hi]
theorem xnT
    (hM:PI.xan)
    (hMP:PI.xay)
    (c:ℕ→ℝ) {z δ:ℝ} (hc:c 0=xaS z)
    (hz:0 < z) (aj:z≤1/2) (hδ:0 < δ) (H:ℕ) :
    TendstoUniformlyOn (fun B s => xaP c z H B s)
      (fun s => ((4:ℝ)^(-z) *
        (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z))*s^(z - 1))
      atTop (Set.Ici δ):=by
  let k:=(4:ℝ)^(-z)*(Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)
  let b:ℕ→ℝ:=fun j => if j=0 then k else 0
  have bG (j:ℕ):Tendsto (fun B => xbk c z j B) atTop (𝓝 (b j)):=by
    cases j with
    | zero => exact xgJ hM hMP c hc hz (by linarith)
    | succ j => simpa [b] using xgI hM c hz.le aj j
  have am:=xdG (range (H+1)) (fun j => z - 1 - j) b
    (fun B j => xbk c z j B) hδ
    (fun j _ => by linarith [Nat.cast_nonneg j (α:=ℝ)]) (fun j _ => bG j)
  have ar:=xdG (range (H+1)) (fun j => z - 2 - j) (fun _ => 0)
    (fun B j => xbk c z j B/B*(z - 1 - j)) hδ
    (fun j _ => by linarith [Nat.cast_nonneg j (α:=ℝ)]) (fun j _ => by
      simpa using ((bG j).div_atTop tendsto_natCast_atTop_atTop).mul_const (z - 1 - j))
  convert! am.add ar using 1
  · funext s
    simp [b,k]
end
section
open Filter Finset
open scoped Topology
noncomputable def xeM (c:ℕ→ℝ) (z:ℝ) (H B:ℕ) (s:ℝ):ℝ:=
  (∑ j∈range (H+1),(xbk c z j B*(z - 1 - j))*s^(z - 2 - j)) +
    ∑ j∈range (H+1),
      (xbk c z j B/B*(z - 1 - j)*(z - 2 - j))*s^(z - 3 - j)
theorem xet (c:ℕ→ℝ) (z:ℝ) (H B:ℕ)
    {s:ℝ} (hs:0 < s) :
    HasDerivAt (xaP c z H B) (xeM c z H B s) s:=by
  have am : ∀ j∈range (H+1),
      HasDerivAt (fun t => xbk c z j B*t^(z - 1 - j))
        ((xbk c z j B*(z - 1 - j))*s^(z - 2 - j)) s:=by
    intro j _
    convert! (Real.hasDerivAt_rpow_const (p:=z - 1 - j) (Or.inl hs.ne')).const_mul
      (xbk c z j B) using 1
    rw [show z - 1 - (j:ℝ) - 1=z - 2 - j by ring]
    ring
  have ar : ∀ j∈range (H+1),
      HasDerivAt (fun t => (xbk c z j B/B*(z - 1 - j))*t^(z - 2 - j))
        ((xbk c z j B/B*(z - 1 - j)*(z - 2 - j))*s^(z - 3 - j)) s:=by
    intro j _
    convert! (Real.hasDerivAt_rpow_const (p:=z - 2 - j) (Or.inl hs.ne')).const_mul
      (xbk c z j B/B*(z - 1 - j)) using 1
    rw [show z - 2 - (j:ℝ) - 1=z - 3 - j by ring]
    ring
  exact (HasDerivAt.fun_sum am).add (HasDerivAt.fun_sum ar)
theorem xjX (c:ℕ→ℝ) (E:Finset ℕ) (z:ℝ) (H:ℕ)
    {Y:ℝ} (hY:1 < Y) :
    HasDerivAt (fun X => X * ∑ j∈range (H+1),
      xbj c E z j*(Real.log X)^(z - 1 - j))
      (xcg c E z H (Real.log Y)) Y:=by
  have hY0:0 < Y:=by linarith
  have hlog:0 < Real.log Y:=Real.log_pos hY
  have bw : ∀ j∈range (H+1),
      HasDerivAt (fun X => X*(xbj c E z j*(Real.log X)^(z - 1 - j)))
        (xbj c E z j*((Real.log Y)^(z - 1 - j) +
          (z - 1 - j)*(Real.log Y)^(z - 2 - j))) Y:=by
    intro j _
    have hp:=(Real.hasDerivAt_rpow_const (p:=z - 1 - j) (Or.inl hlog.ne')).comp Y
      (Real.hasDerivAt_log hY0.ne')
    convert! (hasDerivAt_id Y).mul (hp.const_mul (xbj c E z j)) using 1
    · dsimp only [Function.comp_def,id_eq]
      rw [show z - 1 - (j:ℝ) - 1=z - 2 - j by ring]
      field_simp
  convert! HasDerivAt.fun_sum bw using 1
  · ext X
    rw [mul_sum]
theorem xnP
    (hM:PI.xan)
    (hMP:PI.xay)
    (c:ℕ→ℝ) {z δ:ℝ} (hc:c 0=xaS z)
    (hz:0 < z) (aj:z≤1/2) (hδ:0 < δ) (H:ℕ) :
    TendstoUniformlyOn (fun B s => xeM c z H B s)
      (fun s => ((4:ℝ)^(-z) *
        (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)) *
          (z - 1)*s^(z - 2)) atTop (Set.Ici δ):=by
  let k:=(4:ℝ)^(-z)*(Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)
  let b:ℕ→ℝ:=fun j => if j=0 then k else 0
  have bG (j:ℕ):Tendsto (fun B => xbk c z j B) atTop (𝓝 (b j)):=by
    cases j with
    | zero => exact xgJ hM hMP c hc hz (by linarith)
    | succ j => simpa [b] using xgI hM c hz.le aj j
  have am:=xdG (range (H+1)) (fun j => z - 2 - j)
    (fun j => b j*(z - 1 - j)) (fun B j => xbk c z j B*(z - 1 - j))
    hδ (fun j _ => by linarith [Nat.cast_nonneg j (α:=ℝ)])
    (fun j _ => (bG j).mul_const _)
  have ar:=xdG (range (H+1)) (fun j => z - 3 - j) (fun _ => 0)
    (fun B j => xbk c z j B/B*(z - 1 - j)*(z - 2 - j)) hδ
    (fun j _ => by linarith [Nat.cast_nonneg j (α:=ℝ)]) (fun j _ => by
      simpa using (((bG j).div_atTop tendsto_natCast_atTop_atTop).mul_const
        (z - 1 - j)).mul_const (z - 2 - j))
  convert! am.add ar using 1
  · funext s
    simp [b,k]
end
section
open Finset MeasureTheory
open scoped Interval
noncomputable def xaV (w:ℕ→ℝ) (t:ℝ):ℝ:=
  ∑ n∈ Icc 0 ⌊t⌋₊,w n
theorem xoK (w:ℕ→ℝ) {a b:ℝ}
    (ha:0 < a) (hab:a≤b) :
    (∑ n∈ Ioc ⌊a⌋₊ ⌊b⌋₊,w n/(n:ℝ)) =
      xaV w b/b - xaV w a/a +
        ∫ t in a..b,xaV w t/t^2:=by
  have hd : ∀ t∈Set.Icc a b,DifferentiableAt ℝ (fun t:ℝ => t⁻¹) t:=by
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
  have heq:(fun t:ℝ => -(t^2)⁻¹ * ∑ n∈ Icc 0 ⌊t⌋₊,w n) =
      (fun t => -(xaV w t/t^2)):=by
    funext t
    unfold xaV
    ring
  rw [heq,intervalIntegral.integral_neg] at h
  simpa only [div_eq_mul_inv,mul_comm,xaV,sub_neg_eq_add] using h
theorem xja (w:ℕ→ℝ) {a b:ℝ}
    (ha:0 < a) (hab:a≤b) :
    IntervalIntegrable (fun t => xaV w t/t^2) volume a b:=by
  have dB:ContinuousOn (fun t:ℝ => (t^2)⁻¹) (Set.Icc a b):=by
    intro t ht
    have ht0:t ≠ 0:=ne_of_gt (ha.trans_le ht.1)
    exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 ht0)).continuousWithinAt
  have hi:=integrableOn_mul_sum_Icc (m:=0) w ha.le dB.integrableOn_Icc
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  simpa only [xaV,div_eq_mul_inv,mul_comm] using hi
theorem xkt (w:ℕ→ℝ) (F:ℝ→ℝ) {a b ε:ℝ}
    (ha:0 < a) (hab:a≤b)
    (herr : ∀ t∈Set.Icc a b,|xaV w t - F t| ≤ ε*t) :
    |∫ t in a..b,(xaV w t - F t)/t^2| ≤ ε*Real.log (b/a):=by
  have hb:0 < b:=ha.trans_le hab
  have cu:IntervalIntegrable (fun t => ε/t) volume a b:=by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht0:t ≠ 0:=ne_of_gt (ha.trans_le (Set.uIcc_of_le hab ▸ ht).1)
    fun_prop
  have h:=intervalIntegral.norm_integral_le_of_norm_le hab
    (f:=fun t => (xaV w t - F t)/t^2)
    (g:=fun t => ε/t) (Filter.Eventually.of_forall (fun t ht => ?_)) cu
  · simpa only [Real.norm_eq_abs,div_eq_mul_inv,intervalIntegral.integral_const_mul,
      integral_inv_of_pos ha hb] using h
  have ht0:0 < t:=ha.trans_le ht.1.le
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos ht0)]
  calc
    _ ≤ ε*t/t^2:=div_le_div_of_nonneg_right (herr t ⟨ht.1.le,ht.2⟩) (sq_nonneg t)
    _ = ε/t:=by field_simp
theorem xjV (w:ℕ→ℝ) (F:ℝ→ℝ) {a b ε:ℝ}
    (ha:0 < a) (hab:a≤b) (hF:ContinuousOn F (Set.Icc a b))
    (herr : ∀ t∈Set.Icc a b,|xaV w t - F t| ≤ ε*t) :
    |(∑ n∈ Ioc ⌊a⌋₊ ⌊b⌋₊,w n/(n:ℝ)) -
      (F b/b - F a/a + ∫ t in a..b,F t/t^2)| ≤
        ε*(2+Real.log (b/a)):=by
  have hb:0 < b:=ha.trans_le hab
  have hFi:IntervalIntegrable (fun t => F t/t^2) volume a b:=by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hF.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero 2 (ne_of_gt (ha.trans_le ht.1)))
  have hGi:=xja w ha hab
  have hint:(∫ t in a..b,xaV w t/t^2) -
      (∫ t in a..b,F t/t^2) =
      ∫ t in a..b,(xaV w t - F t)/t^2:=by
    rw [← intervalIntegral.integral_sub hGi hFi]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have aa (t:ℝ) (ht:t∈Set.Icc a b) :
      |(xaV w t - F t)/t| ≤ ε:=by
    have ht0:0 < t:=ha.trans_le ht.1
    rw [abs_div,abs_of_pos ht0]
    exact (div_le_iff₀ ht0).mpr (herr t ht)
  rw [xoK w ha hab]
  have heq:xaV w b/b - xaV w a/a +
      (∫ t in a..b,xaV w t/t^2) -
      (F b/b - F a/a + ∫ t in a..b,F t/t^2) =
      ((xaV w b - F b)/b - (xaV w a - F a)/a) +
        ((∫ t in a..b,xaV w t/t^2) -
          (∫ t in a..b,F t/t^2)):=by ring
  rw [heq,hint]
  calc
    _ ≤ |(xaV w b - F b)/b| + |(xaV w a - F a)/a| +
        |∫ t in a..b,(xaV w t - F t)/t^2|:=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (le_refl _))
    _ ≤ ε+ε+ε*Real.log (b/a):=
      add_le_add (add_le_add (aa b ⟨hab,le_rfl⟩) (aa a ⟨le_rfl,hab⟩))
        (xkt w F ha hab herr)
    _ = _:=by ring
theorem xjW (F M:ℝ→ℝ) {a b:ℝ}
    (ha:0 < a) (hab:a≤b)
    (hF : ∀ t∈Set.Icc a b,HasDerivAt F (M t) t)
    (hM:ContinuousOn M (Set.Icc a b)) :
    (∫ t in a..b,M t/t)=F b/b - F a/a + ∫ t in a..b,F t/t^2:=by
  have hFc:ContinuousOn F (Set.Icc a b):=fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hMi:IntervalIntegrable (fun t => M t/t) volume a b:=by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hM.div continuousOn_id (fun t ht => ne_of_gt (ha.trans_le ht.1))
  have hFi:IntervalIntegrable (fun t => F t/t^2) volume a b:=by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hFc.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero 2 (ne_of_gt (ha.trans_le ht.1)))
  have hd : ∀ t∈Set.uIcc a b,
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
end
section
open Finset
noncomputable def xcF (c:ℕ→ℝ) (z:ℝ) (H:ℕ) (L:ℝ):ℝ:=
  ∑ j∈range (H+1),c j*L^(z - 1 - j)
noncomputable def xbH (E:Finset ℕ) (z Y:ℝ):ℝ:=
  ∑ n∈ Ioc 0 ⌊Y⌋₊,xaY E z n
theorem xgZ {Y:ℝ} {V:ℕ}
    (hY:9≤Y) (hV:(V:ℝ)^2≤Y) :
    V ≤ ⌊Y⌋₊∧∀ v∈ Ioc 0 V,
      3≤Y/(v:ℝ)∧Real.log Y/2≤Real.log (Y/(v:ℝ)):=by
  have hY0:0 < Y:=by linarith
  have hV0:(0:ℝ)≤V:=Nat.cast_nonneg V
  refine ⟨Nat.le_floor (by nlinarith),fun v hv => ?_⟩
  have hv0:(0:ℝ) < v:=by exact_mod_cast (mem_Ioc.mp hv).1
  have hvV:(v:ℝ)≤V:=by exact_mod_cast (mem_Ioc.mp hv).2
  have hv2:(v:ℝ)^2≤Y:=by nlinarith
  constructor
  · apply (le_div_iff₀ hv0).mpr
    nlinarith
  · have hlog:=Real.log_le_log (sq_pos_of_pos hv0) hv2
    rw [Real.log_pow] at hlog
    rw [Real.log_div hY0.ne' hv0.ne']
    norm_num at hlog
    linarith
theorem xnl (E:Finset ℕ) (z Y:ℝ)
    (V:ℕ) (hV:V ≤ ⌊Y⌋₊) :
    xbH E z Y =
      (∑ v∈ Ioc 0 V,xaj E z v*xcM z (Y/v)) +
        xcE E z ⌊Y⌋₊ V:=by
  unfold xbH
  rw [xnq,
    ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le V) hV,sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  congr 1
  apply sum_congr rfl
  intro v _
  simp only [xcM,Nat.floor_div_natCast]
theorem xop (E:Finset ℕ) (c:ℕ→ℝ)
    (z Y:ℝ) (H V:ℕ) {C:ℝ} (hC:0≤C) (hY:1 < Y)
    (hz:z≤1)
    (hSD : ∀ X:ℝ,3≤X→
      |xcM z X - X*xcF c z H (Real.log X)| ≤
        C*X*(Real.log X)^(z - 2 - H))
    (aY : ∀ v∈ Ioc 0 V,3≤Y/(v:ℝ))
    (hlog : ∀ v∈ Ioc 0 V,Real.log Y/2≤Real.log (Y/(v:ℝ))) :
    |(∑ v∈ Ioc 0 V,xaj E z v*xcM z (Y/v)) -
      Y * ∑ v∈ Ioc 0 V,xaj E z v/(v:ℝ) *
        xcF c z H (Real.log (Y/v))| ≤
      C*Y*(Real.log Y/2)^(z - 2 - H) *
        ∑ v∈ Ioc 0 V,|xaj E z v| / (v:ℝ):=by
  have aV:0 < Real.log Y/2:=div_pos (Real.log_pos hY) (by norm_num)
  have hexp:z - 2 - (H:ℝ)≤0:=by linarith [Nat.cast_nonneg H (α:=ℝ)]
  have heq:(∑ v∈ Ioc 0 V,xaj E z v*xcM z (Y/v)) -
      Y * ∑ v∈ Ioc 0 V,xaj E z v/(v:ℝ) *
        xcF c z H (Real.log (Y/v)) =
      ∑ v∈ Ioc 0 V,xaj E z v *
        (xcM z (Y/v) -
          (Y/v)*xcF c z H (Real.log (Y/v))):=by
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    ring
  rw [heq,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro v hv
  have hv0:(0:ℝ) < v:=by exact_mod_cast (mem_Ioc.mp hv).1
  have hpow:=Real.rpow_le_rpow_of_nonpos aV (hlog v hv) hexp
  rw [abs_mul]
  calc
    _ ≤ |xaj E z v| *
        (C*(Y/v)*(Real.log (Y/v))^(z - 2 - H)):=
      mul_le_mul_of_nonneg_left (hSD _ (aY v hv)) (abs_nonneg _)
    _ ≤ |xaj E z v| *
        (C*(Y/v)*(Real.log Y/2)^(z - 2 - H)):=by
      gcongr
    _ = _:=by ring
theorem xnk
    (hSD:PI.xaB) {z:ℝ}
    (hz:z=1/4∨z=1/2) :
    ∃ c:ℕ→ℝ,c 0=xaS z∧0 < c 0∧
      ∀ H:ℕ,∃ C:ℝ,0≤C∧∀ (E:Finset ℕ) (Y:ℝ) (V:ℕ),
        1 < Y→ V ≤ ⌊Y⌋₊→
        (∀ v∈ Ioc 0 V,3≤Y/(v:ℝ))→
        (∀ v∈ Ioc 0 V,Real.log Y/2≤Real.log (Y/(v:ℝ)))→
        |xbH E z Y -
          Y * ∑ v∈ Ioc 0 V,xaj E z v/(v:ℝ) *
            xcF c z H (Real.log (Y/v))| ≤
          C*Y*(Real.log Y/2)^(z - 2 - H) *
            (∑ v∈ Ioc 0 V,|xaj E z v| / (v:ℝ)) +
              |xcE E z ⌊Y⌋₊ V|:=by
  obtain ⟨c,hc0,au,bM⟩ :=hSD z hz
  refine ⟨c,hc0,au,fun H => ?_⟩
  obtain ⟨C,hC,aa⟩ :=bM H
  refine ⟨C,hC,fun E Y V hY hV aY hlog => ?_⟩
  have hz1:z≤1:=by rcases hz with rfl | rfl <;> norm_num
  have ag:=xop E c z Y H V hC hY hz1 aa aY hlog
  rw [xnl E z Y V hV]
  calc
    _ = |((∑ v∈ Ioc 0 V,xaj E z v*xcM z (Y/v)) -
        Y * ∑ v∈ Ioc 0 V,xaj E z v/(v:ℝ) *
          xcF c z H (Real.log (Y/v))) +
            xcE E z ⌊Y⌋₊ V|:=by congr 1; ring
    _ ≤ _:=(abs_add_le _ _).trans (add_le_add ag (le_refl _))
end
section
open Finset
theorem xkL (k:ℕ) {v V ε:ℝ}
    (hv:1≤v) (hV:0 < V) (hVv:V≤v) (hε:0 < ε) :
    (Real.log v)^k ≤
      ((k.factorial:ℝ)/(ε/2)^k/V^(ε/2))*v^ε:=by
  have cU:0 < ε/2:=by positivity
  have hv0:0 < v:=lt_of_lt_of_le zero_lt_one hv
  have hcut:=Real.rpow_le_rpow hV.le hVv cU.le
  have hlog:=xfR k hv cU
  have ch:0≤(k.factorial:ℝ)/(ε/2)^k:=by positivity
  have hmul:=mul_le_mul hlog hcut (Real.rpow_nonneg hV.le _) (mul_nonneg ch
    (Real.rpow_nonneg hv0.le _))
  have cE:v^(ε/2)*v^(ε/2)=v^ε:=by
    rw [← Real.rpow_add hv0]
    congr 1
    ring
  have cZ:=(le_div_iff₀ (Real.rpow_pos_of_pos hV _)).mpr hmul
  calc
    _≤(((k.factorial:ℝ)/(ε/2)^k*v^(ε/2))*v^(ε/2)) /
        V^(ε/2):=cZ
    _ = _:=by rw [mul_assoc,cE]; ring
theorem xio (E:Finset ℕ) (z:ℝ) (k:ℕ)
    {n:ℕ} {V ε:ℝ} (hV:0 < V) (hn:V≤n) (hε:0 < ε) :
    ‖xbS E z k n‖ ≤
      ((k.factorial:ℝ)/(ε/2)^k/V^(ε/2)) *
        (|xaj E z n| / (n:ℝ)^(1 - ε)):=by
  have hn0:(0:ℝ) < n:=hV.trans_le hn
  have em:0 < n:=by exact_mod_cast hn0
  have hn1:(1:ℝ)≤n:=by exact_mod_cast em
  rw [xep]
  calc
    _≤(|xaj E z n| / (n:ℝ)) *
        (((k.factorial:ℝ)/(ε/2)^k/V^(ε/2))*(n:ℝ)^ε):=
      mul_le_mul_of_nonneg_left (xkL k hn1 hV hn hε) (by positivity)
    _ = _:=by
      rw [Real.rpow_sub hn0,Real.rpow_one]
      field_simp
theorem xim
    (hM:PI.xan) :
    ∃ A:ℝ,0 < A∧∀ (P V:ℕ) (z:ℝ) (k:ℕ),
      2≤P→1≤Real.log P→0 < V→0≤z→ z≤1/2→
      |xbN (Nat.primesLE P) z k -
        ∑ n∈range (V+1),xbS (Nat.primesLE P) z k n| ≤
          ((k.factorial:ℝ)/((1/Real.log P)/2)^k /
            (V:ℝ)^((1/Real.log P)/2)) *
              (A*(Real.log P)^(Real.exp 1)):=by
  obtain ⟨A,hA,aa⟩ :=xdZ hM
  refine ⟨A,hA,fun P V z k hP hlog hV hz aj => ?_⟩
  let E:=Nat.primesLE P
  let ε:=1/Real.log (P:ℝ)
  let D:=(k.factorial:ℝ)/(ε/2)^k/(V:ℝ)^(ε/2)
  let f:=xbS E z k
  let g:=fun n:ℕ => |xaj E z n| / (n:ℝ)^(1 - ε)
  have hε:0 < ε:=by dsimp [ε]; positivity
  have hε1:ε≤1:=by
    dsimp [ε]
    exact (div_le_one (by linarith)).mpr hlog
  have di:(0:ℝ) < V:=by exact_mod_cast hV
  have hD:0≤D:=by dsimp [D]; positivity
  have hg:Summable g:=
    (xeQ E hz (by linarith) (by linarith:0≤1 - ε)).summable
  have hf:=xfo E hz (by linarith) k
  have aX:Summable (fun n : {n // n ∉ range (V+1)} => ‖f n‖):=hf.subtype _
  have hgD:Summable (fun n => D*g n):=hg.mul_left D
  have dy:(∑' n : {n // n ∉ range (V+1)},‖f n‖) ≤
      ∑' n:ℕ,D*g n:=by
    apply Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun n _ => mul_nonneg hD (by dsimp [g]; positivity)) _ aX hgD
    intro n
    have hnV:V < n.val:=by
      have eq:=n.property
      simp only [mem_range] at eq
      omega
    exact xio E z k di (by exact_mod_cast hnV.le) hε
  have fa:(∑' n,g n)≤A*(Real.log P)^(Real.exp 1):=by
    apply hg.tsum_le_of_sum_le
    intro S
    exact aa P S z hP hlog hz aj
  have cC:=hf.of_norm.sum_add_tsum_subtype_compl (range (V+1))
  have heq:xbN E z k - ∑ n∈range (V+1),f n =
      ∑' n : {n // n ∉ range (V+1)},f n:=by
    change (∑' n,f n) - _ = _
    linarith [cC]
  change |xbN E z k - ∑ n∈range (V+1),f n| ≤ D*_
  rw [heq,← Real.norm_eq_abs]
  calc
    _ ≤ ∑' n : {n // n ∉ range (V+1)},‖f n‖:=norm_tsum_le_tsum_norm aX
    _ ≤ ∑' n:ℕ,D*g n:=dy
    _=D * ∑' n,g n:=hg.tsum_mul_left D
    _ ≤ _:=mul_le_mul_of_nonneg_left fa hD
end
section
open Finset
noncomputable def xcV (E:Finset ℕ) (z:ℝ) (V k:ℕ):ℝ:=
  ∑ v∈ Ioc 0 V,xbS E z k v
theorem xpa (E:Finset ℕ) (z:ℝ) (V k:ℕ) :
    xcV E z V k = ∑ v∈range (V+1),xbS E z k v:=by
  have hset:insert 0 (Ioc 0 V)=range (V+1):=by
    ext n
    simp only [mem_insert,mem_Ioc,mem_range]
    omega
  rw [← hset,sum_insert (by simp)]
  simp [xcV,xbS]
theorem xip (E:Finset ℕ) (z a L:ℝ) (V H:ℕ) :
    (∑ k∈range (H+1),xaK a k*xcV E z V k*L^(a - k)) =
      ∑ v∈ Ioc 0 V,xaj E z v/(v:ℝ) *
        ∑ k∈range (H+1),xaK a k*(Real.log v)^k*L^(a - k):=by
  unfold xcV xbS
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro k _
  ring
theorem xiq
    (hM:PI.xan) :
    ∃ A:ℝ,0 < A∧∀ (z a:ℝ) (H:ℕ),0≤z→ z≤1/2→
      ∃ C:ℝ,0≤C∧∀ (P V:ℕ) (L:ℝ),
        2≤P→1≤Real.log P→0 < V→0 < L→
        (∀ v∈ Ioc 0 V,Real.log v≤L/2)→
        |(∑ v∈ Ioc 0 V,xaj (Nat.primesLE P) z v/(v:ℝ) *
            (L - Real.log v)^a) -
          ∑ k∈range (H+1),xaK a k *
            xbN (Nat.primesLE P) z k*L^(a - k)| ≤
          C*L^(a - (H+1))*(Real.log P)^(Real.exp 1+(H+1:ℕ)) +
            A*(Real.log P)^(Real.exp 1) *
              ∑ k∈range (H+1),|xaK a k| * L^(a - k) *
                ((k.factorial:ℝ)/((1/Real.log P)/2)^k /
                  (V:ℝ)^((1/Real.log P)/2)):=by
  obtain ⟨A,hA,av⟩ :=xim hM
  obtain ⟨B,hB,hmom⟩ :=xdX hM
  refine ⟨A,hA,fun z a H hz aj => ?_⟩
  obtain ⟨C₀,bB,bO⟩ :=xnz a H
  refine ⟨C₀*B*((H+1).factorial:ℝ),by positivity,
    fun P V L hP hlog hV hL ag => ?_⟩
  let E:=Nat.primesLE P
  let T:=∑ k∈range (H+1),xaK a k*xcV E z V k*L^(a - k)
  let F:=∑ k∈range (H+1),xaK a k*xbN E z k*L^(a - k)
  have am : |(∑ v∈ Ioc 0 V,xaj E z v/(v:ℝ) *
      (L - Real.log v)^a) - T| ≤
      C₀*L^(a - (H+1)) *
        ∑ v∈ Ioc 0 V,|xaj E z v| / (v:ℝ)*(Real.log v)^(H+1):=by
    dsimp only [T]
    rw [xip,← sum_sub_distrib,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro v hv
    have hv0:(0:ℝ) < v:=by exact_mod_cast (mem_Ioc.mp hv).1
    rw [← mul_sub,abs_mul,abs_div,abs_of_pos hv0]
    exact (mul_le_mul_of_nonneg_left
      (bO L (Real.log v) hL (Real.log_natCast_nonneg v) (ag v hv))
        (by positivity)).trans_eq (by ring)
  have dO : |(∑ v∈ Ioc 0 V,xaj E z v/(v:ℝ) *
      (L - Real.log v)^a) - T| ≤
      (C₀*B*((H+1).factorial:ℝ))*L^(a - (H+1)) *
        (Real.log P)^(Real.exp 1+(H+1:ℕ)):=by
    apply am.trans
    have h:=mul_le_mul_of_nonneg_left
      (hmom P (Ioc 0 V) z (H+1) hP hlog hz aj)
      (mul_nonneg bB (Real.rpow_nonneg hL.le (a - ((H:ℝ)+1))))
    convert! h using 1
    ring
  have ar : |T - F| ≤ A*(Real.log P)^(Real.exp 1) *
      ∑ k∈range (H+1),|xaK a k| * L^(a - k) *
        ((k.factorial:ℝ)/((1/Real.log P)/2)^k /
          (V:ℝ)^((1/Real.log P)/2)):=by
    dsimp [T,F]
    rw [← sum_sub_distrib,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k _
    have hk:=av P V z k hP hlog hV hz aj
    rw [← xpa,abs_sub_comm] at hk
    have heq:xaK a k*xcV E z V k*L^(a - k) -
        xaK a k*xbN E z k*L^(a - k) =
        (xaK a k*L^(a - k)) *
          (xcV E z V k - xbN E z k):=by ring
    rw [heq,abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hL _)]
    exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans_eq (by ring)
  have heq:(∑ v∈ Ioc 0 V,xaj E z v/(v:ℝ) *
      (L - Real.log v)^a) - F =
      ((∑ v∈ Ioc 0 V,xaj E z v/(v:ℝ)*(L - Real.log v)^a) - T) +
        (T - F):=by ring
  change |(∑ v∈ Ioc 0 V,xaj E z v/(v:ℝ)*(L - Real.log v)^a) - F| ≤ _
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add dO ar)
end
section
open Finset
noncomputable def xde (A C a:ℝ) (H P V:ℕ) (L:ℝ):ℝ:=
  C*L^(a - (H+1))*(Real.log P)^(Real.exp 1+(H+1:ℕ)) +
    A*(Real.log P)^(Real.exp 1) *
      ∑ k∈range (H+1),|xaK a k| * L^(a - k) *
        ((k.factorial:ℝ)/((1/Real.log P)/2)^k /
          (V:ℝ)^((1/Real.log P)/2))
theorem xlI {A C a L:ℝ} {H P V:ℕ}
    (hA:0≤A) (ha:a≤0) (hL:1≤L)
    (hlog:1≤Real.log P) (hV:0 < V) :
    xde A C a H P V L ≤
      C*L^(a - (H+1))*(Real.log P)^(Real.exp 1+(H+1:ℕ)) +
        A*(∑ k∈range (H+1),|xaK a k| * (k.factorial:ℝ)*2^k) *
          (Real.log P)^(Real.exp 1+H)/(V:ℝ)^((1/Real.log P)/2):=by
  have hL0:0 < L:=by linarith
  have co:0 < Real.log P:=by linarith
  have hV0:(0:ℝ) < V:=by exact_mod_cast hV
  have bZ:0 < (V:ℝ)^((1/Real.log P)/2):=Real.rpow_pos_of_pos hV0 _
  have hsum:(∑ k∈range (H+1),|xaK a k| * L^(a - k) *
      ((k.factorial:ℝ)/((1/Real.log P)/2)^k /
        (V:ℝ)^((1/Real.log P)/2))) ≤
      (∑ k∈range (H+1),|xaK a k| * (k.factorial:ℝ)*2^k) *
        (Real.log P)^H/(V:ℝ)^((1/Real.log P)/2):=by
    rw [sum_mul,sum_div]
    apply sum_le_sum
    intro k hk
    have hkH:k≤H:=by simpa only [mem_range,Nat.lt_succ_iff] using hk
    have hpow:(Real.log P)^k≤(Real.log P)^H:=pow_le_pow_right₀ hlog hkH
    have bO:L^(a - k)≤1:=
      Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith [Nat.cast_nonneg k (α:=ℝ)])
    have hc:0 ≤ |xaK a k| * (k.factorial:ℝ)*2^k:=by positivity
    calc
      _=(|xaK a k| * (k.factorial:ℝ)*2^k) *
          ((Real.log P)^k*L^(a - k))/(V:ℝ)^((1/Real.log P)/2):=by
        simp only [div_pow,one_pow]
        field_simp
      _ ≤ _:=by
        apply div_le_div_of_nonneg_right _ bZ.le
        apply mul_le_mul_of_nonneg_left _ hc
        simpa using mul_le_mul hpow bO (Real.rpow_nonneg hL0.le _) (by positivity:(0:ℝ)≤(Real.log P)^H)
  unfold xde
  refine add_le_add (le_refl _) ?_
  calc
    _≤A*(Real.log P)^(Real.exp 1) *
        ((∑ k∈range (H+1),|xaK a k| * (k.factorial:ℝ)*2^k) *
          (Real.log P)^H/(V:ℝ)^((1/Real.log P)/2)):=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hA (Real.rpow_nonneg co.le _))
    _ = _:=by
      rw [Real.rpow_add co,Real.rpow_natCast]
      ring
theorem xir (c:ℕ→ℝ) (E:Finset ℕ)
    (z Y:ℝ) (H V:ℕ) (hY:0 < Y) :
    (∑ v∈ Ioc 0 V,xaj E z v/(v:ℝ) *
      xcF c z H (Real.log (Y/v))) =
      ∑ j∈range (H+1),c j * ∑ v∈ Ioc 0 V,
        xaj E z v/(v:ℝ)*(Real.log Y - Real.log v)^(z - 1 - j):=by
  unfold xcF
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro v hv
  have hv0:(0:ℝ) < v:=by exact_mod_cast (mem_Ioc.mp hv).1
  rw [Real.log_div hY.ne' hv0.ne']
  ring
theorem xlq
    (hSD:PI.xaB)
    (hM:PI.xan) {z:ℝ}
    (hz:z=1/4∨z=1/2) :
    ∃ c:ℕ→ℝ,c 0=xaS z∧0 < c 0∧
      ∃ A:ℝ,0 < A∧∀ H:ℕ,∃ Csd:ℝ,∃ C:ℕ→ℝ,
        0≤Csd∧(∀ j,0≤C j)∧∀ (P V:ℕ) (Y:ℝ),
          2≤P→1≤Real.log P→0 < V→9≤Y→(V:ℝ)^2≤Y→
          |xbH (Nat.primesLE P) z Y -
            Y * ∑ ν∈range (H+1),xbj c (Nat.primesLE P) z ν *
              (Real.log Y)^(z - 1 - ν)| ≤
            Csd*Y*(Real.log Y/2)^(z - 2 - H) *
              (∑ v∈ Ioc 0 V,|xaj (Nat.primesLE P) z v| / (v:ℝ)) +
              |xcE (Nat.primesLE P) z ⌊Y⌋₊ V| +
              Y * ∑ j∈range (H+1),|c j| *
                xde A (C j) (z - 1 - j) (H - j) P V (Real.log Y):=by
  obtain ⟨c,hc0,au,cd⟩ :=xnk hSD hz
  obtain ⟨A,hA,hexp⟩ :=xiq hM
  have hz0:0≤z:=by rcases hz with rfl | rfl <;> norm_num
  have aj:z≤1/2:=by rcases hz with rfl | rfl <;> norm_num
  refine ⟨c,hc0,au,A,hA,fun H => ?_⟩
  obtain ⟨Csd,hCsd,hraw⟩ :=cd H
  have dM:=fun j:ℕ => hexp z (z - 1 - j) (H - j) hz0 aj
  choose C hC ey using dM
  refine ⟨Csd,C,hCsd,hC,fun P V Y hP aU hV hY hV2 => ?_⟩
  have hY0:0 < Y:=by linarith
  have hY1:1 < Y:=by linarith
  have hL:0 < Real.log Y:=Real.log_pos hY1
  obtain ⟨dg,hcut⟩ :=xgZ hY hV2
  have ag : ∀ v∈ Ioc 0 V,Real.log v≤Real.log Y/2:=by
    intro v hv
    have hv0:(0:ℝ) < v:=by exact_mod_cast (mem_Ioc.mp hv).1
    have hh:=(hcut v hv).2
    rw [Real.log_div hY0.ne' hv0.ne'] at hh
    linarith
  let W:=∑ v∈ Ioc 0 V,xaj (Nat.primesLE P) z v/(v:ℝ) *
    xcF c z H (Real.log (Y/v))
  let Q:=∑ ν∈range (H+1),xbj c (Nat.primesLE P) z ν *
    (Real.log Y)^(z - 1 - ν)
  have am:=hraw (Nat.primesLE P) Y V hY1 dg
    (fun v hv => (hcut v hv).1) (fun v hv => (hcut v hv).2)
  have ar : |W - Q| ≤ ∑ j∈range (H+1),|c j| *
      xde A (C j) (z - 1 - j) (H - j) P V (Real.log Y):=by
    dsimp [W,Q]
    rw [xir c _ z Y H V hY0,
      xna,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j hj
    rw [← mul_sub,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact ey j P V (Real.log Y) hP aU hV hL ag
  have heq:xbH (Nat.primesLE P) z Y - Y*Q =
      (xbH (Nat.primesLE P) z Y - Y*W)+Y*(W - Q):=by ring
  change |xbH (Nat.primesLE P) z Y - Y*Q| ≤ _
  rw [heq]
  calc
    _ ≤ |xbH (Nat.primesLE P) z Y - Y*W| + |Y*(W - Q)|:=
      abs_add_le _ _
    _ = |xbH (Nat.primesLE P) z Y - Y*W| + Y * |W - Q|:=by
      rw [abs_mul,abs_of_pos hY0]
    _ ≤ _:=add_le_add am (mul_le_mul_of_nonneg_left ar hY0.le)
end
section
open Finset
noncomputable def xdN (a:ℝ) (H:ℕ):ℝ:=
  ∑ k∈range (H+1),|xaK a k| * (k.factorial:ℝ)*2^k
theorem xgg (a:ℝ) (H:ℕ) :
    0≤xdN a H:=sum_nonneg (fun _ _ => by positivity)
theorem xlJ {A C z L:ℝ} {H j P V:ℕ}
    (hA:0≤A) (hC:0≤C) (hz:z≤1) (hj:j≤H)
    (hL:1≤L) (hlog:1≤Real.log P) (hV:0 < V) :
    xde A C (z - 1 - j) (H - j) P V L ≤
      C*L^(z - 2 - H)*(Real.log P)^(Real.exp 1+(H+1:ℕ)) +
        A*xdN (z - 1 - j) (H - j) *
          (Real.log P)^(Real.exp 1+H)/(V:ℝ)^((1/Real.log P)/2):=by
  have hj0:(0:ℝ)≤j:=Nat.cast_nonneg j
  have hsub:((H - j:ℕ):ℝ)=H - j:=Nat.cast_sub hj
  have hexp:z - 1 - j - ((H - j:ℕ)+1)=z - 2 - H:=by
    rw [hsub]
    ring
  have ew:(Real.log P)^(Real.exp 1+(H - j+1:ℕ)) ≤
      (Real.log P)^(Real.exp 1+(H+1:ℕ)):=by
    apply Real.rpow_le_rpow_of_exponent_le hlog
    have cc:((H - j+1:ℕ):ℝ)≤(H+1:ℕ):=by
      exact_mod_cast Nat.add_le_add_right (Nat.sub_le H j) 1
    linarith
  have ex:(Real.log P)^(Real.exp 1+(H - j:ℕ)) ≤
      (Real.log P)^(Real.exp 1+H):=by
    apply Real.rpow_le_rpow_of_exponent_le hlog
    have cc:((H - j:ℕ):ℝ)≤H:=by exact_mod_cast Nat.sub_le H j
    linarith
  have h:=xlI (C:=C) (H:=H - j) hA (by linarith:z - 1 - j≤0) hL hlog hV
  rw [hexp] at h
  refine h.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left ew (by positivity)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left ex
      (mul_nonneg hA (xgg _ _))
theorem xls
    (hSD:PI.xaB)
    (hM:PI.xan) {z:ℝ}
    (hz:z=1/4∨z=1/2) :
    ∃ c:ℕ→ℝ,c 0=xaS z∧0 < c 0∧
      ∀ H:ℕ,∃ K:ℝ,0≤K∧∀ (P V:ℕ) (Y:ℝ),
        2≤P→1≤Real.log P→0 < V→9≤Y→1≤Real.log Y→
        (V:ℝ)^2≤Y→
        |xbH (Nat.primesLE P) z Y -
          Y * ∑ ν∈range (H+1),xbj c (Nat.primesLE P) z ν *
            (Real.log Y)^(z - 1 - ν)| ≤
          Y*K*((Real.log Y)^(z - 2 - H) *
            (Real.log P)^(Real.exp 1+(H+1:ℕ)) +
            (Real.log P)^(Real.exp 1+H)/(V:ℝ)^((1/Real.log P)/2)):=by
  obtain ⟨c,hc0,au,A,hA,hraw⟩ :=xlq hSD hM hz
  obtain ⟨M,cL,hmom⟩ :=xdX hM
  obtain ⟨T,cO,av⟩ :=xnf hM
  have hz0:0≤z:=by rcases hz with rfl | rfl <;> norm_num
  have aj:z≤1/2:=by rcases hz with rfl | rfl <;> norm_num
  refine ⟨c,hc0,au,fun H => ?_⟩
  obtain ⟨Csd,C,hCsd,hC,aa⟩ :=hraw H
  let E:=Csd*M*(2:ℝ)^(-(z - 2 - H))
  let F:=∑ j∈range (H+1),|c j| * C j
  let G:=∑ j∈range (H+1),|c j| * A*xdN (z - 1 - j) (H - j)
  have hE:0≤E:=by dsimp [E]; positivity
  have hF:0≤F:=sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (hC j))
  have hG:0≤G:=sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) hA.le) (xgg _ _))
  refine ⟨E+F+T+G,by positivity,fun P V Y hP hlog hV hY hLY hV2 => ?_⟩
  let L:=Real.log Y
  let U:=L^(z - 2 - H)*(Real.log P)^(Real.exp 1+(H+1:ℕ))
  let W:=(Real.log P)^(Real.exp 1+H)/(V:ℝ)^((1/Real.log P)/2)
  have hL:0 < L:=by dsimp [L]; linarith
  have co:0 < Real.log P:=by linarith
  have hY0:0≤Y:=by linarith
  have hU:0≤U:=by dsimp [U]; positivity
  have hW:0≤W:=by dsimp [W]; positivity
  have hm:=hmom P (Ioc 0 V) z 0 hP hlog hz0 aj
  simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,Nat.cast_zero,add_zero] at hm
  have bR:(Real.log P)^(Real.exp 1) ≤
      (Real.log P)^(Real.exp 1+(H+1:ℕ)):=by
    apply Real.rpow_le_rpow_of_exponent_le hlog
    have hn:(0:ℝ)≤(H+1:ℕ):=Nat.cast_nonneg _
    linarith
  have cd:Csd*Y*(L/2)^(z - 2 - H) *
      (∑ v∈ Ioc 0 V,|xaj (Nat.primesLE P) z v| / (v:ℝ)) ≤
      Y*E*U:=by
    calc
      _≤Csd*Y*(L/2)^(z - 2 - H) *
          (M*(Real.log P)^(Real.exp 1)):=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _≤Csd*Y*(L/2)^(z - 2 - H) *
          (M*(Real.log P)^(Real.exp 1+(H+1:ℕ))):=by gcongr
      _ = _:=by
        dsimp [E,U]
        rw [Real.div_rpow hL.le (by norm_num:(0:ℝ)≤2),
          Real.rpow_neg (by norm_num:(0:ℝ)≤2)]
        ring
  have eZ : |xcE (Nat.primesLE P) z ⌊Y⌋₊ V| ≤ Y*T*W:=by
    have h:=av P ⌊Y⌋₊ V z hP hlog hV hz0 aj
    have hV1:(1:ℝ)≤V:=by exact_mod_cast hV
    have hp:(V:ℝ)^((1/Real.log P)/2)≤(V:ℝ)^(1/Real.log P):=by
      apply Real.rpow_le_rpow_of_exponent_le hV1
      have hpos:0 < 1/Real.log P:=by positivity
      linarith
    have eb : (Real.log P)^(Real.exp 1) ≤
        (Real.log P)^(Real.exp 1+H):=by
      apply Real.rpow_le_rpow_of_exponent_le hlog
      linarith [Nat.cast_nonneg H (α:=ℝ)]
    calc
      _≤(⌊Y⌋₊ : ℝ)/(V:ℝ)^(1/Real.log P) *
          (T*(Real.log P)^(Real.exp 1)):=h
      _≤Y/(V:ℝ)^((1/Real.log P)/2) *
          (T*(Real.log P)^(Real.exp 1+H)):=by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · exact div_le_div₀ (by positivity) (Nat.floor_le hY0) (by positivity) hp
        · exact mul_le_mul_of_nonneg_left eb cO.le
      _ = _:=by dsimp [W]; ring
  have ez:(∑ j∈range (H+1),|c j| *
      xde A (C j) (z - 1 - j) (H - j) P V L)≤F*U+G*W:=by
    calc
      _ ≤ ∑ j∈range (H+1),|c j| * (C j*U +
          A*xdN (z - 1 - j) (H - j)*W):=by
        apply sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hjH:j≤H:=by simpa only [mem_range,Nat.lt_succ_iff] using hj
        simpa only [U,W,mul_div_assoc,mul_assoc] using
          xlJ hA.le (hC j) (by linarith:z≤1) hjH hLY hlog hV
      _ = _:=by
        dsimp [F,G]
        simp only [mul_add,sum_add_distrib,sum_mul]
        apply congrArg₂ (· + ·) <;> apply sum_congr rfl <;> intro j _ <;> ring
  have h:=aa P V Y hP hlog hV hY hV2
  change _≤Y*(E+F+T+G)*(U+W)
  refine h.trans ?_
  change _+_+Y*_ ≤ _
  have hsum:=add_le_add (add_le_add cd eZ)
    (mul_le_mul_of_nonneg_left ez hY0)
  refine hsum.trans ?_
  nlinarith [mul_nonneg hY0 (mul_nonneg (add_nonneg hE hF) hW),
    mul_nonneg hY0 (mul_nonneg (add_nonneg cO.le hG) hU)]
end
section
open Filter Asymptotics
open scoped Topology
theorem xnt {a K C:ℝ}
    (ha:0 < a) (hK:0 < K) (hC:0≤C) (D:ℝ) :
    Tendsto (fun B:ℝ => B^D*(Real.log B)^C *
      Real.exp (-(B^a/(K*Real.log B)))) atTop (𝓝 0):=by
  have ha2:0 < a/2:=by positivity
  have aH:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((D+C)/(a/2)) (1/K) (by positivity)).comp (tendsto_rpow_atTop ha2)
  have hlim:Tendsto (fun B:ℝ => B^(D+C) *
      Real.exp (-(1/K)*B^(a/2))) atTop (𝓝 0):=by
    apply aH.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
    dsimp
    rw [← Real.rpow_mul hB.le]
    congr 2
    field_simp
  have ag:=(isLittleO_log_rpow_atTop ha2).def (by norm_num:(0:ℝ) < 1)
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with B hB
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Real.log_pos hB).le _))
      (Real.exp_pos _).le
  · filter_upwards [eventually_gt_atTop (1:ℝ),ag] with B hB hs
    have hB0:0 < B:=by linarith
    have hlog:0 < Real.log B:=Real.log_pos hB
    have bR:Real.log B≤B^(a/2):=by
      simpa only [Real.norm_eq_abs,abs_of_pos hlog,
        abs_of_pos (Real.rpow_pos_of_pos hB0 _),one_mul] using hs
    have dV:Real.log B≤B:=by linarith [Real.log_le_sub_one_of_pos hB0]
    have dW:(Real.log B)^C≤B^C:=
      Real.rpow_le_rpow hlog.le dV hC
    have hden:K*Real.log B≤K*B^(a/2):=
      mul_le_mul_of_nonneg_left bR hK.le
    have cZ:(1/K)*B^(a/2)≤B^a/(K*Real.log B):=by
      calc
        _=B^a/(K*B^(a/2)):=by
          have cE:B^a=B^(a/2)*B^(a/2):=by
            rw [← Real.rpow_add hB0]
            congr 1
            ring
          rw [cE]
          field_simp
        _ ≤ _:=div_le_div_of_nonneg_left (Real.rpow_nonneg hB0.le _)
          (mul_pos hK hlog) hden
    have hexp:Real.exp (-(B^a/(K*Real.log B))) ≤
        Real.exp (-(1/K)*B^(a/2)):=by
      apply Real.exp_le_exp.mpr
      linarith
    calc
      _≤(B^D*B^C)*Real.exp (-(1/K)*B^(a/2)):=
        mul_le_mul (mul_le_mul_of_nonneg_left dW (Real.rpow_nonneg hB0.le _))
          hexp (Real.exp_pos _).le (by positivity)
      _ = _:=by rw [← Real.rpow_add hB0]
end
section
open Finset Filter
open scoped Topology
noncomputable def xbf (Y:ℝ):ℕ:=⌊Real.exp (Real.log Y/2)⌋₊
theorem xdV {Y:ℝ} (hY:0 < Y) (hL:16≤Real.log Y) :
    0 < xbf Y∧(xbf Y:ℝ)^2≤Y∧
      Real.log Y/4≤Real.log (xbf Y):=by
  let t:=Real.exp (Real.log Y/2)
  have ht0:0 < t:=Real.exp_pos _
  have ht2:2≤t:=by
    have h:=Real.add_one_le_exp (Real.log Y/2)
    dsimp [t]
    linarith
  have ht1:1≤t:=by linarith
  have hV:0 < xbf Y:=Nat.floor_pos.mpr ht1
  have hVle:(xbf Y:ℝ)≤t:=Nat.floor_le ht0.le
  have dh:t/2≤(xbf Y:ℝ):=by
    have h:=Nat.lt_floor_add_one t
    change t < (xbf Y:ℝ)+1 at h
    linarith
  refine ⟨hV,?_,?_⟩
  · have heq:t^2=Y:=by
      dsimp [t]
      rw [sq,← Real.exp_add,add_halves,Real.exp_log hY]
    have hV0:(0:ℝ)≤xbf Y:=Nat.cast_nonneg _
    nlinarith
  · have h:=Real.log_le_log (div_pos ht0 (by norm_num)) dh
    rw [Real.log_div ht0.ne' (by norm_num:(2:ℝ) ≠ 0),Real.log_exp] at h
    have cp:=Real.log_two_lt_d9
    linarith
theorem xnr {Y:ℝ} {P:ℕ}
    (hY:0 < Y) (hL:16≤Real.log Y) (hP:0 < Real.log P) :
    1/(xbf Y:ℝ)^((1/Real.log P)/2) ≤
      Real.exp (-(Real.log Y/(8*Real.log P))):=by
  obtain ⟨hV,_,cr⟩ :=xdV hY hL
  have hV0:(0:ℝ) < xbf Y:=by exact_mod_cast hV
  rw [Real.rpow_def_of_pos hV0,one_div,← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have h:=mul_le_mul_of_nonneg_right cr
    (show 0≤(1/Real.log P)/2 by positivity)
  have heq:(Real.log Y/4)*((1/Real.log P)/2) =
      Real.log Y/(8*Real.log P):=by ring
  rw [heq] at h
  linarith
theorem xlr
    (hSD:PI.xaB)
    (hM:PI.xan) {z:ℝ}
    (hz:z=1/4∨z=1/2) :
    ∃ c:ℕ→ℝ,c 0=xaS z∧0 < c 0∧
      ∀ H:ℕ,∃ K:ℝ,0≤K∧∀ (P:ℕ) (Y:ℝ),
        2≤P→1≤Real.log P→9≤Y→16≤Real.log Y→
        |xbH (Nat.primesLE P) z Y -
          Y * ∑ ν∈range (H+1),xbj c (Nat.primesLE P) z ν *
            (Real.log Y)^(z - 1 - ν)| ≤
          Y*K*((Real.log Y)^(z - 2 - H) *
            (Real.log P)^(Real.exp 1+(H+1:ℕ)) +
            (Real.log P)^(Real.exp 1+H) *
              Real.exp (-(Real.log Y/(8*Real.log P)))):=by
  obtain ⟨c,hc0,au,bM⟩ :=xls hSD hM hz
  refine ⟨c,hc0,au,fun H => ?_⟩
  obtain ⟨K,hK,aa⟩ :=bM H
  refine ⟨K,hK,fun P Y hP hlog hY hL => ?_⟩
  have hY0:0 < Y:=by linarith
  obtain ⟨hV,hV2,_⟩ :=xdV hY0 hL
  refine (aa P (xbf Y) Y hP hlog hV hY (by linarith) hV2).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hY0.le hK)
  apply add_le_add (le_refl _)
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (xnr hY0 hL (by linarith))
    (Real.rpow_nonneg (by linarith) _)
end
section
open Filter Finset
open scoped Topology
noncomputable def xck (z:ℝ) (H:ℕ) (B:ℝ):ℝ:=
  (B^(89/100:ℝ))^(z - 2 - H) *
      (1000*Real.log B)^(Real.exp 1+(H+1:ℕ)) +
    (1000*Real.log B)^(Real.exp 1+H) *
      Real.exp (-(B^(89/100:ℝ)/(8000*Real.log B)))
theorem xgB {z D:ℝ} {H:ℕ}
    (hH:D+(89/100:ℝ)*(z - 2 - H) < 0) :
    Tendsto (fun B:ℝ => B^D*xck z H B) atTop (𝓝 0):=by
  let a:ℝ:=D+(89/100:ℝ)*(z - 2 - H)
  let C:ℝ:=Real.exp 1+(H+1:ℕ)
  have ha:0 < -a:=by dsimp [a]; linarith
  have am:=(xdc C ha).const_mul ((1000:ℝ)^C)
  have ar:=(xnt (by norm_num:(0:ℝ) < 89/100)
    (by norm_num:(0:ℝ) < 8000)
    (by positivity:0≤Real.exp 1+H) D).const_mul
      ((1000:ℝ)^(Real.exp 1+H))
  have hsum:=am.add ar
  simp only [mul_zero,add_zero] at hsum
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with B hB
  have hB0:0 < B:=by linarith
  have hlog:0≤Real.log B:=(Real.log_pos hB).le
  dsimp [xck,a,C]
  rw [Real.mul_rpow (by norm_num:(0:ℝ)≤1000) hlog,
    Real.mul_rpow (by norm_num:(0:ℝ)≤1000) hlog,
    Real.rpow_neg hB0.le,div_inv_eq_mul,← Real.rpow_mul hB0.le]
  rw [mul_add,← mul_assoc (B^D),← Real.rpow_add hB0]
  congr 1 <;> ring
theorem xgC {z Y:ℝ} {B H:ℕ}
    (hB:1 < B) (hz:z≤1) (hY:(B:ℝ)^(89/100:ℝ)≤Real.log Y) :
    (Real.log Y)^(z - 2 - H) *
        (Real.log (xae B))^(Real.exp 1+(H+1:ℕ)) +
      (Real.log (xae B))^(Real.exp 1+H) *
        Real.exp (-(Real.log Y/(8*Real.log (xae B)))) ≤
      xck z H B:=by
  have aF:(1:ℝ) < B:=by exact_mod_cast hB
  have hB0:(0:ℝ) < B:=by linarith
  have hlog:0 < Real.log B:=Real.log_pos aF
  have hcut:Real.log (xae B)=1000*Real.log B:=by
    simp only [xae,Nat.cast_pow,Real.log_pow]
    norm_num
  have hexp:z - 2 - (H:ℝ)≤0:=by linarith [Nat.cast_nonneg H (α:=ℝ)]
  have hpow:=Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hB0 _) hY hexp
  rw [hcut]
  unfold xck
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by positivity) _)
  · apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
    apply Real.exp_le_exp.mpr
    have hdiv:=div_le_div_of_nonneg_right hY (by positivity:0≤8000*Real.log B)
    convert! neg_le_neg hdiv using 1
    congr 1
    ring
theorem xlo
    (hSD:PI.xaB)
    (hM:PI.xan) {z:ℝ}
    (hz:z=1/4∨z=1/2) (D:ℝ) :
    ∃ c:ℕ→ℝ,c 0=xaS z∧0 < c 0∧
      ∃ H:ℕ,∃ K:ℝ,0≤K∧∀ᶠ B:ℕ in atTop,∀ Y:ℝ,
        (B:ℝ)^(89/100:ℝ)≤Real.log Y→9≤Y→
        |xbH (Nat.primesLE (xae B)) z Y -
          Y * ∑ ν∈range (H+1),
            xbj c (Nat.primesLE (xae B)) z ν *
              (Real.log Y)^(z - 1 - ν)| ≤ K*Y*(B:ℝ)^(-D):=by
  obtain ⟨c,hc0,au,bM⟩ :=xlr hSD hM hz
  obtain ⟨H,hH⟩ :=exists_nat_gt (D/(89/100:ℝ))
  have hz1:z≤1:=by rcases hz with rfl | rfl <;> norm_num
  have hgap:D+(89/100:ℝ)*(z - 2 - H) < 0:=by
    have hHD:D < (H:ℝ)*(89/100:ℝ):=
      (div_lt_iff₀ (by norm_num:(0:ℝ) < 89/100)).mp hH
    linarith
  obtain ⟨K,hK,aa⟩ :=bM H
  refine ⟨c,hc0,au,H,K,hK,?_⟩
  have hlim:=(xgB hgap).comp tendsto_natCast_atTop_atTop
  have ag : ∀ᶠ B:ℕ in atTop,
      (B:ℝ)^D*xck z H B≤1:=
    hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1))
  have bp : ∀ᶠ B:ℕ in atTop,(16:ℝ)≤(B:ℝ)^(89/100:ℝ):=
    ((tendsto_rpow_atTop (by norm_num:(0:ℝ) < 89/100)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 16)
  have hP : ∀ᶠ B:ℕ in atTop,2≤xae B:=
    xcx.eventually (eventually_ge_atTop 2)
  have hlog : ∀ᶠ B:ℕ in atTop,1≤Real.log (xae B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xcx)).eventually
      (eventually_ge_atTop 1)
  filter_upwards [ag,bp,hP,hlog,eventually_gt_atTop 1] with B hs hl hp aU hB
  intro Y hY hY9
  have hB0:(0:ℝ) < B:=by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have henv:xck z H B≤(B:ℝ)^(-D):=by
    rw [Real.rpow_neg hB0.le,← one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hB0 D)).mpr (by simpa [mul_comm] using hs)
  calc
    _≤Y*K*((Real.log Y)^(z - 2 - H) *
          (Real.log (xae B))^(Real.exp 1+(H+1:ℕ)) +
        (Real.log (xae B))^(Real.exp 1+H) *
          Real.exp (-(Real.log Y/(8*Real.log (xae B))))):=
      aa (xae B) Y hp aU hY9 (hl.trans hY)
    _≤Y*K*xck z H B:=
      mul_le_mul_of_nonneg_left (xgC hB hz1 hY)
        (mul_nonneg (by linarith) hK)
    _≤Y*K*(B:ℝ)^(-D):=mul_le_mul_of_nonneg_left henv (by positivity)
    _ = _:=by ring
end
section
open Filter Finset
open scoped Topology
theorem xgA (c:ℕ→ℝ) (E:Finset ℕ)
    (z:ℝ) (H:ℕ) {L:ℝ} (hL:0 < L) :
    ContinuousAt (xcg c E z H) L:=by
  apply tendsto_finsetSum
  intro j _
  apply continuousAt_const.mul
  apply ContinuousAt.add
  · exact continuousAt_id.rpow_const (Or.inl hL.ne')
  · exact continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hL.ne'))
end
section
open Filter Finset
open scoped Topology
theorem xnR (c:ℕ→ℝ) (z:ℝ) (H B:ℕ)
    (hB:0 < B) {a b:ℝ} (ha:0 < a) (hab:a≤b) :
    (∫ s in a..b,xaP c z H B s) =
      xaH (xab B) z *
        ∫ t in Real.exp (B*a)..Real.exp (B*b),
          xcg c (Nat.primesLE (xae B)) z H (Real.log t)/t:=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  let D:=xcg c (Nat.primesLE (xae B)) z H
  let f:=fun s:ℝ => Real.exp (B*s)
  let f':=fun s:ℝ => (B:ℝ)*Real.exp (B*s)
  let g:=fun t:ℝ => D (Real.log t)/t
  have hd : ∀ s∈Set.uIcc a b,HasDerivAt f (f' s) s:=by
    intro s _
    convert! ((hasDerivAt_id s).const_mul (B:ℝ)).exp using 1 <;> simp [f,f',mul_comm]
  have hc:ContinuousOn f' (Set.uIcc a b):=by dsimp [f']; fun_prop
  have hg:ContinuousOn g (f '' Set.uIcc a b):=by
    rintro t ⟨s,hs,rfl⟩
    rw [Set.uIcc_of_le hab] at hs
    have hs0:0 < s:=ha.trans_le hs.1
    have hpos:0 < f s:=Real.exp_pos _
    have hlog:0 < Real.log (f s):=by dsimp [f]; rw [Real.log_exp]; positivity
    exact (((xgA c _ z H hlog).comp
      (Real.continuousAt_log hpos.ne')).div continuousAt_id hpos.ne').continuousWithinAt
  have du:=intervalIntegral.integral_comp_mul_deriv' hd hc hg
  calc
    _ = ∫ s in a..b,xaH (xab B) z*((g ∘ f) s*f' s):=by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le hab] at hs
      have hs0:0 < s:=ha.trans_le hs.1
      rw [xnQ c z H B hB hs0]
      dsimp [g,f,f',D]
      rw [Real.log_exp]
      field_simp
    _=xaH (xab B) z * ∫ s in a..b,(g ∘ f) s*f' s:=
      intervalIntegral.integral_const_mul _ _
    _ = _:=by rw [du]
end
section
open Filter Finset
open scoped Topology
theorem xhu {B:ℕ} {a:ℝ}
    (hB:1≤B) (ha:(B:ℝ)^(-(1/10:ℝ))≤a)
    (bp:9≤(B:ℝ)^(9/10:ℝ)) :
    0 < a∧9≤Real.exp (B*a)∧(B:ℝ)^(89/100:ℝ)≤B*a:=by
  have hB1:(1:ℝ)≤B:=by exact_mod_cast hB
  have hB0:(0:ℝ) < B:=lt_of_lt_of_le zero_lt_one hB1
  have hpow:(B:ℝ)*(B:ℝ)^(-(1/10:ℝ))=(B:ℝ)^(9/10:ℝ):=by
    rw [show (9/10:ℝ)=1 + -(1/10:ℝ) by norm_num,Real.rpow_add hB0,Real.rpow_one]
  have hBa:(B:ℝ)^(9/10:ℝ)≤B*a:=by
    rw [← hpow]
    exact mul_le_mul_of_nonneg_left ha hB0.le
  refine ⟨(Real.rpow_pos_of_pos hB0 _).trans_le ha,?_,?_⟩
  · have h:=Real.add_one_le_exp ((B:ℝ)*a)
    linarith
  · exact (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num:(89/100:ℝ)≤9/10)).trans hBa
end
section
open Finset
theorem xlP
    (hM:PI.xan) :
    ∃ A:ℝ,0 < A∧∀ (X Y z:ℝ),2≤X→ X≤Y→0≤z→ z≤1→
      xaH (xaD Y X) z≤A*(Real.log X/Real.log Y)^z:=by
  obtain ⟨C,hC,hinterval⟩ :=xgq hM
  refine ⟨Real.exp (2+2*C/Real.log 2),Real.exp_pos _,?_⟩
  intro X Y z hX hXY hz hz1
  have cp:0 < Real.log 2:=Real.log_pos (by norm_num)
  have bL:0 < Real.log X:=Real.log_pos (by linarith)
  have bq:0 < Real.log Y:=Real.log_pos (by linarith)
  have hQ : ∀ p∈xaD Y X,p.Prime:=
    fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hcut : ∀ p∈xaD Y X,1 < p:=
    fun p hp => (hQ p hp).one_lt
  have af:=xgr (xaD Y X) hQ hz hz1 (by decide:(1:ℕ) ≠ 0) hcut
  have hsum:=hinterval X Y hX hXY
  have ed:Real.log (Real.log Y/Real.log X)=Real.log (Real.log Y) - Real.log (Real.log X):=
    Real.log_div bq.ne' bL.ne'
  have dI:C/Real.log X≤C/Real.log 2:=
    div_le_div_of_nonneg_left hC cp (Real.log_le_log (by norm_num) hX)
  have dJ:C/Real.log Y≤C/Real.log 2:=
    div_le_div_of_nonneg_left hC cp (Real.log_le_log (by norm_num) (hX.trans hXY))
  have eY:=(abs_le.mp hsum).1
  have cW:=(abs_le.mp af).2
  have hzsq:z^2≤1:=by nlinarith
  have eS:=mul_le_mul_of_nonneg_left eY hz
  have fB:z*(C/Real.log Y+C/Real.log X)≤2*C/Real.log 2:=by
    calc
      _≤1*(C/Real.log Y+C/Real.log X):=
        mul_le_mul_of_nonneg_right hz1 (by positivity)
      _=C/Real.log Y+C/Real.log X:=one_mul _
      _≤C/Real.log 2+C/Real.log 2:=add_le_add dJ dI
      _ = _:=by ring
  have dZ:Real.log (xaH (xaD Y X) z) ≤
      2+2*C/Real.log 2 - z*Real.log (Real.log Y/Real.log X):=by
    change Real.log (xaH (xaD Y X) z) +
      z*(∑ p∈xaD Y X,1/(p:ℝ))≤2*z^2/(1:ℕ) at cW
    rw [ed]
    norm_num only [Nat.cast_one,div_one] at cW
    nlinarith
  have ev:0 < xaH (xaD Y X) z:=by
    apply prod_pos
    intro p hp
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hQ p hp).pos
    have hp1:(1:ℝ) < p:=by exact_mod_cast (hQ p hp).one_lt
    have ck:z/(p:ℝ) < 1:=(div_lt_one hp0).mpr (hz1.trans_lt hp1)
    linarith
  calc
    _=Real.exp (Real.log (xaH (xaD Y X) z)):=(Real.exp_log ev).symm
    _≤Real.exp (2+2*C/Real.log 2 - z*Real.log (Real.log Y/Real.log X)):=
      Real.exp_le_exp.mpr dZ
    _ = _:=by
      rw [sub_eq_add_neg,Real.exp_add,Real.rpow_def_of_pos (div_pos bL bq),
        Real.log_div bL.ne' bq.ne',Real.log_div bq.ne' bL.ne']
      congr 2
      ring
end
section
open Finset
open Classical in
theorem xhF (P A:Finset ℕ) (q:ℕ→ℝ) :
    (∑ S∈P.powerset,if S ⊆ A then xaq P q S else 0) =
      ∏ p∈P \ A,(1 - q p):=by
  let v:=fun p:ℕ => if p∈A then (1:ℝ) else 0
  have hv (S:Finset ℕ):(∏ p∈S,v p)=if S ⊆ A then 1 else 0:=by
    by_cases hS:S ⊆ A
    · simp only [if_pos hS]
      exact prod_eq_one (fun p hp => if_pos (hS hp))
    · rw [if_neg hS]
      obtain ⟨p,hpS,hpA⟩ :=not_subset.mp hS
      exact prod_eq_zero hpS (if_neg hpA)
  calc
    _ = ∑ S∈P.powerset,xaq P q S * ∏ p∈S,v p:=by
      apply sum_congr rfl
      intro S _
      rw [hv]
      split_ifs <;> simp
    _ = ∏ p∈P,(1 - q p+q p*v p):=xfb P q v
    _ = ∏ p∈P,if p∈A then 1 else (1 - q p):=by
      apply prod_congr rfl
      intro p _
      dsimp [v]
      split_ifs <;> ring
    _ = _:=by
      rw [prod_ite]
      simp only [prod_const_one,one_mul]
      congr 1
      ext p
      simp
open Classical in
theorem xlX (P:Finset ℕ) (hP : ∀ p∈P,p.Prime)
    {z X:ℝ} (hz:0≤z) (hz1:z≤1) :
    (∑ S∈P.powerset,if (∏ p∈S,p:ℕ)≤X then
      xaq P (fun p => z/p) S else 0) ≤
      xaH (P.filter (fun p => X < (p:ℝ))) z:=by
  let A:Finset ℕ:=P.filter (fun (p:ℕ) => (p:ℝ)≤X)
  have hq : ∀ p∈P,0≤z/(p:ℝ)∧z/(p:ℝ)≤1:=by
    intro p hp
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).pos
    have hp1:(1:ℝ)≤p:=by exact_mod_cast (hP p hp).one_le
    exact ⟨div_nonneg hz hp0.le,(div_le_one hp0).mpr (hz1.trans hp1)⟩
  calc
    _ ≤ ∑ S∈P.powerset,if S ⊆ A then xaq P (fun p => z/p) S else 0:=by
      apply sum_le_sum
      intro S hSP
      have hS:=mem_powerset.mp hSP
      by_cases ag:(∏ p∈S,p:ℕ)≤X
      · have hSA:S ⊆ A:=by
          intro p hp
          have aC:p ≤ ∏ q∈S,q:=Nat.le_of_dvd (Finset.prod_pos (fun q hq => (hP q (hS hq)).pos)) (Finset.dvd_prod_of_mem id hp)
          exact mem_filter.mpr ⟨hS hp,(by exact_mod_cast aC:(p:ℝ) ≤ ∏ q∈S,q).trans ag⟩
        rw [if_pos ag,if_pos hSA]
      · rw [if_neg ag]
        split_ifs
        · exact xdl hS hq
        · rfl
    _ = ∏ p∈P \ A,(1 - z/(p:ℝ)):=xhF P A _
    _ = _:=by
      unfold xaH
      congr 1
      ext p
      simp [A]
      tauto
open Filter
open scoped Topology
open Classical in
theorem xlY
    (hM:PI.xan) {z:ℝ}
    (hz:0≤z) (hz1:z≤1) :
    ∃ C:ℝ,0 < C∧∀ᶠ B:ℕ in atTop,∀ δ:ℝ,0 ≤ δ→δ≤1→
      (∑ S∈(xab B).powerset,
        if Real.log (∏ p∈S,p:ℕ)/B ≤ δ then
          xaq (xab B) (fun p => z/p) S else 0) ≤
        C*(δ+1/xaN B)^z:=by
  obtain ⟨C,hC,ep⟩ :=xlP hM
  refine ⟨C,hC,?_⟩
  have hN : ∀ᶠ B:ℕ in atTop,2≤xae B:=
    xcx.eventually (eventually_ge_atTop 2)
  filter_upwards [hN,xeX,eventually_gt_atTop 1] with B hNB ap hB
  intro δ hδ hδ1
  have aF:(1:ℝ) < B:=by exact_mod_cast hB
  have hB0:(0:ℝ) < B:=by linarith
  have bx:(2:ℝ)≤xae B:=by exact_mod_cast hNB
  let X:=max (xae B:ℝ) (Real.exp (δ*B))
  have hX:2≤X:=bx.trans (le_max_left _ _)
  have hXY:X≤xbs B:=by
    apply max_le ap
    apply Real.exp_le_exp.mpr
    nlinarith
  have bK:(xab B).filter (fun (p:ℕ) => Real.exp (δ*B) < (p:ℝ)) =
      xaD (xbs B) X:=by
    ext p
    simp [xab,xaD,X,max_lt_iff,and_assoc]
  have ag:=xlX (xab B) (xaW B)
    (X:=Real.exp (δ*B)) hz hz1
  rw [bK] at ag
  have cg:(∑ S∈(xab B).powerset,
      if Real.log (∏ p∈S,p:ℕ)/B ≤ δ then
        xaq (xab B) (fun p => z/p) S else 0) =
      ∑ S∈(xab B).powerset,if (∏ p∈S,p:ℕ)≤Real.exp (δ*B) then
        xaq (xab B) (fun p => z/p) S else 0:=by
    apply sum_congr rfl
    intro S hS
    have hpos:(0:ℝ) < (∏ p∈S,p:ℕ):=by
      exact_mod_cast prod_pos (fun p hp => (xaW B p (mem_powerset.mp hS hp)).pos)
    simp only [div_le_iff₀ hB0,Real.log_le_iff_le_exp hpos]
  have ea:Real.log (xae B)/(B:ℝ)=1/xaN B:=by
    have hR:=xeY hB
    have hR0:xaN B ≠ 0:=(xef hB).ne'
    field_simp
    nlinarith [hR]
  have bL:Real.log X≤Real.log (xae B)+δ*B:=by
    by_cases h:(xae B:ℝ)≤Real.exp (δ*B)
    · dsimp only [X]
      rw [max_eq_right h,Real.log_exp]
      linarith [Real.log_natCast_nonneg (xae B)]
    · dsimp only [X]
      rw [max_eq_left (le_of_not_ge h)]
      nlinarith
  have cy:Real.log X/Real.log (xbs B) ≤ δ+1/xaN B:=by
    rw [xbs,Real.log_exp,← ea]
    apply (div_le_iff₀ (by positivity:(0:ℝ) < 4*B)).mpr
    have fq:=Real.log_natCast_nonneg (xae B)
    have fv:(Real.log (xae B)/(B:ℝ))*B=Real.log (xae B):=
      div_mul_cancel₀ _ hB0.ne'
    nlinarith
  have dX:0≤Real.log X:=Real.log_nonneg (by linarith)
  have dY:0≤Real.log (xbs B):=by
    rw [xbs,Real.log_exp]
    positivity
  rw [cg]
  exact ag.trans ((ep X (xbs B) z hX hXY hz hz1).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg dX dY) cy hz) hC.le))
end
section
open Finset
section Channel
variable {Ω A:Type*} [Fintype Ω] [Fintype A]
noncomputable def xaO (w:Ω→ℝ) (μ:A→ℝ) (p:Ω→ A→ℝ)
    (f:Ω→ℝ) (a:A):ℝ:=(∑ s,w s*p s a*f s)/μ a
noncomputable def xdp (p:Ω→ A→ℝ) (g:A→ℝ) (s:Ω):ℝ:=
  ∑ a,p s a*g a
theorem xfw (w:Ω→ℝ) (μ:A→ℝ) (p:Ω→ A→ℝ)
    (hμ : ∀ a,μ a ≠ 0) (f:Ω→ℝ) (g:A→ℝ) :
    (∑ a,μ a*xaO w μ p f a*g a) =
      ∑ s,w s*f s*xdp p g s:=by
  unfold xaO xdp
  simp_rw [mul_div_cancel₀ _ (hμ _),sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro a _
  ring
private theorem xfi (w:Ω→ℝ) (p:Ω→ℝ)
    (hw : ∀ s,0≤w s) (hp : ∀ s,0≤p s) (f:Ω→ℝ) :
    (∑ s,w s*p s*f s)^2 ≤
      (∑ s,w s*p s) * ∑ s,w s*p s*f s^2:=by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro s _
    exact mul_nonneg (hw s) (hp s)
  · intro s _
    exact mul_nonneg (mul_nonneg (hw s) (hp s)) (sq_nonneg _)
  · intro s _
    ring_nf
    exact le_rfl
theorem xiY (w:Ω→ℝ) (μ:A→ℝ) (p:Ω→ A→ℝ)
    (hw : ∀ s,0≤w s) (hμ : ∀ a,0 < μ a) (hp : ∀ s a,0≤p s a)
    {C:ℝ} (hC:0≤C)
    (aW : ∀ a,(∑ s,w s*p s a)≤C*μ a)
    (hrow : ∀ s,(∑ a,p s a)≤1) (f:Ω→ℝ) :
    (∑ a,μ a*xaO w μ p f a^2)≤C * ∑ s,w s*f s^2:=by
  have aS (a:A):μ a*xaO w μ p f a^2 ≤
      C * ∑ s,w s*p s a*f s^2:=by
    have hsq:=xfi w (fun s => p s a) hw (fun s => hp s a) f
    have eo:0 ≤ ∑ s,w s*p s a*f s^2:=
      sum_nonneg fun s _ => mul_nonneg (mul_nonneg (hw s) (hp s a)) (sq_nonneg _)
    have aa:=hsq.trans (mul_le_mul_of_nonneg_right (aW a) eo)
    unfold xaO
    apply (mul_le_mul_iff_right₀ (hμ a)).mp
    convert! aa using 1 <;> field_simp [ne_of_gt (hμ a)]
  calc
    _ ≤ ∑ a,C * ∑ s,w s*p s a*f s^2:=sum_le_sum fun a _ => aS a
    _=C * ∑ s,w s*f s^2 * ∑ a,p s a:=by
      rw [← mul_sum,sum_comm]
      congr 1
      apply sum_congr rfl
      intro s _
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      ring
    _≤C * ∑ s,w s*f s^2:=by
      apply mul_le_mul_of_nonneg_left _ hC
      apply sum_le_sum
      intro s _
      exact (mul_le_mul_of_nonneg_left (hrow s)
        (mul_nonneg (hw s) (sq_nonneg _))).trans_eq (mul_one _)
noncomputable def xaM (w:Ω→ℝ) (μ:A→ℝ)
    (p:Ω→ A→ℝ) (a b:A):ℝ:=
  (∑ s,w s*p s a*p s b)/(μ a*μ b)
omit [Fintype A] in
theorem xjt (w:Ω→ℝ) (μ:A→ℝ)
    (p:Ω→ A→ℝ) (a b:A) :
    xaM w μ p a b=xaM w μ p b a:=by
  unfold xaM
  congr 1
  · apply sum_congr rfl
    intro s _
    ring
  · ring
noncomputable def xbU (μ:A→ℝ) (K:A→ A→ℝ)
    (g:A→ℝ) (a:A):ℝ:=∑ b,μ b*K a b*g b
theorem xjr (w:Ω→ℝ) (μ:A→ℝ)
    (p:Ω→ A→ℝ) (hμ : ∀ a,μ a ≠ 0) (g:A→ℝ) (a:A) :
    xbU μ (xaM w μ p) g a =
      xaO w μ p (xdp p g) a:=by
  unfold xbU xaM xaO xdp
  simp only [sum_div,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro b _
  field_simp [hμ a,hμ b]
omit [Fintype Ω] in
theorem xjd (μ:A→ℝ) (K:A→ A→ℝ)
    (hμ : ∀ a,0 ≤ μ a) {C:ℝ} (hC:0≤C)
    (hrow : ∀ a,(∑ b,μ b * |K a b|)≤C)
    (hcol : ∀ b,(∑ a,μ a * |K a b|)≤C) (g:A→ℝ) :
    (∑ a,μ a*xbU μ K g a^2) ≤
      C^2 * ∑ a,μ a*g a^2:=by
  have aS (a:A):xbU μ K g a^2 ≤
      C * ∑ b,μ b * |K a b| * g b^2:=by
    have habs : |xbU μ K g a| ≤ ∑ b,μ b * |K a b| * |g b|:=by
      unfold xbU
      calc
        _ ≤ ∑ b,|μ b*K a b*g b|:=abs_sum_le_sum_abs _ _
        _ = _:=by simp_rw [abs_mul,abs_of_nonneg (hμ _)]
    have hsum:0 ≤ ∑ b,μ b * |K a b| * |g b|:=
      sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hμ b) (abs_nonneg _)) (abs_nonneg _)
    have hsq:=(sq_le_sq₀ (abs_nonneg _) hsum).2 habs
    rw [sq_abs] at hsq
    have hcs:=xfi μ (fun b => |K a b|) hμ
      (fun b => abs_nonneg _) (fun b => |g b|)
    simp_rw [sq_abs] at hcs
    exact hsq.trans (hcs.trans (mul_le_mul_of_nonneg_right (hrow a)
      (sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hμ b) (abs_nonneg _)) (sq_nonneg _))))
  calc
    _ ≤ ∑ a,μ a*(C * ∑ b,μ b * |K a b| * g b^2):=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (aS a) (hμ a)
    _=C * ∑ b,μ b*g b^2 * ∑ a,μ a * |K a b|:=by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro a _
      ring
    _≤C * ∑ b,μ b*g b^2*C:=by
      apply mul_le_mul_of_nonneg_left _ hC
      exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hcol b)
        (mul_nonneg (hμ b) (sq_nonneg _))
    _ = _:=by rw [← sum_mul]; ring
end Channel
end
section
open scoped BigOperators
noncomputable def xbE (hit retained:Bool):ℝ:=
  if hit then xaG (1/2) retained else if retained then 0 else 1
theorem xiL (hit retained:Bool) :
    0≤xbE hit retained:=by
  cases hit <;> cases retained <;> norm_num [xbE,xaG]
theorem xiM (hit:Bool) : ∑ retained,xbE hit retained=1:=by
  cases hit <;> norm_num [xbE,xaG,Fintype.sum_bool]
theorem xik (hit b c:Bool) :
    xdC hit (b,c) =
      xbE hit b*xbE hit c:=by
  cases hit <;> cases b <;> cases c <;>
    norm_num [xdC,xbE,xaG]
theorem xiK (q:ℝ) (b:Bool) :
    (∑ hit,xaG q hit*xbE hit b)=xaG (q/2) b:=by
  cases b <;> simp [xbE,xaG] <;> ring
noncomputable def xau {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι→ℝ) (x:ι→ Bool):ℝ:=xat (fun i => xaG (q i)) x
noncomputable def xbe {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x y:ι→ Bool):ℝ:=xat (fun i => xbE (x i)) y
theorem xfr {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x y:ι→ Bool):0≤xbe x y:=
  xfy _ (fun i => xiL (x i)) y
theorem xft {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x:ι→ Bool) : ∑ y,xbe x y=1:=
  xfz _ (fun i => xiM (x i))
theorem xdz {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι→ℝ) : ∑ x,xau q x=1:=
  xfz _ (fun i => xhD (q i))
theorem xfa {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι→ℝ) (hq : ∀ i,0≤q i∧q i≤1) (x:ι→ Bool) :
    0≤xau q x:=
  xfy _ (fun i => xhC (hq i)) x
theorem xiN {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι→ℝ) (y z:ι→ Bool) :
    (∑ x,xau q x*xbe x y*xbe x z) =
      xbr q (fun i => (y i,z i)):=by
  classical
  have hp (x:ι→ Bool) :
      xau q x*xbe x y*xbe x z =
        ∏ i,xaG (q i) (x i)*xbE (x i) (y i) *
          xbE (x i) (z i):=by
    simp only [xau,xbe,xat,Finset.prod_mul_distrib]
  simp_rw [hp]
  rw [← Fintype.prod_sum (fun i hit => xaG (q i) hit *
    xbE hit (y i)*xbE hit (z i))]
  unfold xbr xat
  apply Finset.prod_congr rfl
  intro i _
  unfold xdj
  apply Finset.sum_congr rfl
  intro hit _
  rw [xik]
  ring
theorem xeq {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι→ℝ) (y:ι→ Bool) :
    (∑ x,xau q x*xbe x y) =
      xau (fun i => q i/2) y:=by
  classical
  simp only [xau,xbe,xat,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i hit => xaG (q i) hit *
    xbE hit (y i))]
  simp_rw [xiK]
noncomputable def xcA {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x:ι→ Bool) (f:(ι→ Bool)→ℝ):ℝ:=∑ y,xbe x y*f y
theorem xfu {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι→ℝ) (f g:(ι→ Bool)→ℝ) :
    (∑ x,xau q x*xcA x f*xcA x g) =
      ∑ z,xbr q z*f (fun i => (z i).1)*g (fun i => (z i).2):=by
  classical
  calc
    _ = ∑ z,∑ y,(∑ x,xau q x*xbe x y*xbe x z) *
        f y*g z:=by
      unfold xcA
      simp only [mul_assoc]
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ z,∑ y,xbr q (fun i => (y i,z i))*f y*g z:=by
      simp_rw [xiN]
    _ = ∑ y,∑ z,xbr q (fun i => (y i,z i))*f y*g z:=
      Finset.sum_comm
    _ = ∑ yz:(ι→ Bool) × (ι→ Bool),
        xbr q (fun i => (yz.1 i,yz.2 i))*f yz.1*g yz.2:=
      (Fintype.sum_prod_type (fun yz:(ι→ Bool) × (ι→ Bool) =>
        xbr q (fun i => (yz.1 i,yz.2 i))*f yz.1*g yz.2)).symm
    _ = _:=((Equiv.arrowProdEquivProdArrow ι (fun _ => Bool) (fun _ => Bool)).sum_comp
      (fun yz => xbr q (fun i => (yz.1 i,yz.2 i))*f yz.1*g yz.2)).symm
theorem xiO {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι→ℝ) (f:(ι→ Bool)→ℝ) :
    (∑ x,xau q x*xcA x f) =
      ∑ y,xau (fun i => q i/2) y*f y:=by
  classical
  unfold xcA
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [← mul_assoc]
  rw [← Finset.sum_mul,xeq]
noncomputable def xcC {ι A:Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (cell:(ι→ Bool)→ A) (x:ι→ Bool) (a:A):ℝ:=by
  classical
  exact ∑ y,if cell y=a then xbe x y else 0
theorem xiS {ι A:Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (cell:(ι→ Bool)→ A) (x:ι→ Bool) (a:A) :
    xcC cell x a=xcA x (fun y => if cell y=a then 1 else 0):=by
  classical
  unfold xcC xcA
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> simp_all
theorem xiU {ι A:Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (q:ι→ℝ) (cell:(ι→ Bool)→ A) (a b:A) :
    (∑ x,xau q x*xcC cell x a*xcC cell x b) =
      ∑ z,if cell (fun i => (z i).1)=a∧cell (fun i => (z i).2)=b then
        xbr q z else 0:=by
  classical
  simp_rw [xiS]
  rw [xfu]
  apply Finset.sum_congr rfl
  intro z _
  by_cases ha:cell (fun i => (z i).1)=a <;>
    by_cases hb:cell (fun i => (z i).2)=b <;> simp [ha,hb]
theorem xiT {ι A:Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (q:ι→ℝ) (cell:(ι→ Bool)→ A) (μ:A→ℝ) (a b:A) :
    xaM (xau q) μ (xcC cell) a b =
      (∑ z,if cell (fun i => (z i).1)=a∧cell (fun i => (z i).2)=b then
        xbr q z else 0)/(μ a*μ b):=by
  unfold xaM
  rw [xiU]
noncomputable def xah (Q:Finset ℕ) (y:Q→ Bool):ℕ:=
  ∏ p,if y p then p.val else 1
theorem xhq (Q:Finset ℕ) (z:Q→ Bool × Bool) :
    xbL Q z =
      (xah Q (fun p => (z p).1),xah Q (fun p => (z p).2)):=rfl
noncomputable def xcB (Q:Finset ℕ) (A:Set ℕ) (x:Q→ Bool):ℝ:=by
  classical
  exact xcA x (fun y => if xah Q y∈A then 1 else 0)
open Classical in
theorem xiP (Q:Finset ℕ) (A:Set ℕ) (x:Q→ Bool) :
    xcB Q A x =
      ∑ y,if xah Q y∈A then xbe x y else 0:=by
  unfold xcB xcA
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> simp_all
open Classical in
theorem xiQ (Q:Finset ℕ) (q:Q→ℝ) (A B:Set ℕ) :
    (∑ x,xau q x*xcB Q A x*xcB Q B x) =
      ∑ z,if (xbL Q z).1∈A∧(xbL Q z).2∈B then
        xbr q z else 0:=by
  unfold xcB
  rw [xfu]
  apply Finset.sum_congr rfl
  intro z _
  rw [xhq]
  by_cases ha:xah Q (fun p => (z p).1)∈A <;>
    by_cases hb:xah Q (fun p => (z p).2)∈B <;> simp [ha,hb]
open Classical in
theorem xiR (Q:Finset ℕ) (A:Set ℕ) :
    (∑ x,xau (fun p:Q => 1/(p.val:ℝ)) x*xcB Q A x) =
      ∑ y,if xah Q y∈A then
        xau (fun p:Q => 1/(2*(p.val:ℝ))) y else 0:=by
  unfold xcB
  rw [xiO]
  have hq:(fun p:Q => (1/(p.val:ℝ))/2)=(fun p:Q => 1/(2*(p.val:ℝ))):=by
    funext p
    rw [div_div,mul_comm (p.val:ℝ) 2]
  rw [hq]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h:xah Q y∈A <;> simp [h]
open Classical in
theorem xiJ {A:Type*} [DecidableEq A]
    (Q:Finset ℕ) (q:Q→ℝ) (cell:ℕ→ A) (μ:A→ℝ) (a b:A) :
    xaM (xau q) μ
      (xcC (fun y => cell (xah Q y))) a b =
      (∑ z,if cell (xbL Q z).1=a∧cell (xbL Q z).2=b then
        xbr q z else 0)/(μ a*μ b):=by
  rw [xiT]
  rfl
end
section
open scoped BigOperators
section
variable {C E A:Type*} [Fintype C] [Fintype E] [Fintype A] [DecidableEq A]
noncomputable def xam (v:E→ℝ) (cell:E→ Option A) (a:A):ℝ:=
  ∑ e,if cell e=some a then v e else 0
omit [Fintype A] in
theorem xdM (v:E→ℝ) (cell:E→ Option A)
    (hv : ∀ e,0≤v e) (a:A):0≤xam v cell a:=by
  apply Finset.sum_nonneg
  intro e _
  split_ifs <;> [exact hv e; exact le_rfl]
theorem xeD (v:E→ℝ) (cell:E→ Option A)
    (hv : ∀ e,0≤v e):(∑ a,xam v cell a) ≤ ∑ e,v e:=by
  unfold xam
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e _
  cases h:cell e with
  | none => simpa [h] using hv e
  | some a => simp
noncomputable def xbv (v:E→ℝ) (low:E→ Prop)
    [DecidablePred low] : ℝ:=∑ e,if low e then v e else 0
theorem xez (v:E→ℝ) (low:E→ Prop)
    [DecidablePred low] (hv : ∀ e,0≤v e):0≤xbv v low:=by
  apply Finset.sum_nonneg
  intro e _
  split_ifs <;> [exact hv e; exact le_rfl]
noncomputable def xbu (w:C→ℝ) (v:E→ℝ)
    (cell:C→ E→ Option A) (a:A):ℝ:=
  ∑ c,w c*xam v (cell c) a
noncomputable def xcd (w:C→ℝ) (v:E→ℝ)
    (cell:C→ E→ Option A) (low:E→ Prop) [DecidablePred low] (a b:A):ℝ:=
  ∑ c,w c*xam v (cell c) a *
    xam (fun e => if low e then v e else 0) (cell c) b
omit [Fintype A] in
theorem xfU (w:C→ℝ) (v:E→ℝ)
    (cell:C→ E→ Option A) (low:E→ Prop) [DecidablePred low] (a b:A) :
    xcd w v cell low a b =
      ∑ c,∑ e₂,∑ e₁,if low e₂∧cell c e₁=some a∧cell c e₂=some b then
        w c*v e₁*v e₂ else 0:=by
  unfold xcd xam
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro e₂ _
  apply Finset.sum_congr rfl
  intro e₁ _
  by_cases hlow:low e₂ <;> by_cases ha:cell c e₁=some a <;>
    by_cases hb:cell c e₂=some b <;> simp [hlow,ha,hb]
theorem xkR (w:C→ℝ) (v:E→ℝ)
    (cell:C→ E→ Option A) (low:E→ Prop) [DecidablePred low]
    (hw : ∀ c,0≤w c) (hv : ∀ e,0≤v e) (a:A) :
    (∑ b,xcd w v cell low a b) ≤
      xbv v low*xbu w v cell a:=by
  have hlow : ∀ e,0≤ if low e then v e else 0:=by
    intro e
    split_ifs <;> [exact hv e; exact le_rfl]
  calc
    _ = ∑ c,(w c*xam v (cell c) a) *
        (∑ b,xam (fun e => if low e then v e else 0) (cell c) b):=by
      unfold xcd
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ c,(w c*xam v (cell c) a)*xbv v low:=by
      apply Finset.sum_le_sum
      intro c _
      exact mul_le_mul_of_nonneg_left (xeD _ (cell c) hlow)
        (mul_nonneg (hw c) (xdM v (cell c) hv a))
    _ = _:=by rw [← Finset.sum_mul]; exact mul_comm _ _
omit [Fintype A] in
theorem xkQ (w:C→ℝ) (v:E→ℝ)
    (cell:C→ E→ Option A) (low:E→ Prop) [DecidablePred low] (b:A) :
    (∑ c,w c*xam (fun e => if low e then v e else 0) (cell c) b) =
      ∑ e,if low e then v e*xam w (fun c => cell c e) b else 0:=by
  unfold xam
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hl:low e
  · simp only [hl,↓reduceIte]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc:cell c e=some b <;> simp [hc,mul_comm]
  · simp [hl]
theorem xkP (w:C→ℝ) (v:E→ℝ)
    (cell:C→ E→ Option A) (low:E→ Prop) [DecidablePred low]
    (hw : ∀ c,0≤w c) (hv : ∀ e,0≤v e) (hv1 : ∑ e,v e=1)
    {H:ℝ} (aT : ∀ e,low e→∀ b,xam w (fun c => cell c e) b≤H)
    (b:A):(∑ a,xcd w v cell low a b)≤xbv v low*H:=by
  have hlow : ∀ e,0≤ if low e then v e else 0:=by
    intro e
    split_ifs <;> [exact hv e; exact le_rfl]
  calc
    _ = ∑ c,(w c*xam (fun e => if low e then v e else 0) (cell c) b) *
        (∑ a,xam v (cell c) a):=by
      unfold xcd
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ ≤ ∑ c,w c*xam (fun e => if low e then v e else 0) (cell c) b:=by
      apply Finset.sum_le_sum
      intro c _
      have hsum:=xeD v (cell c) hv
      rw [hv1] at hsum
      simpa using mul_le_mul_of_nonneg_left hsum
        (mul_nonneg (hw c) (xdM _ (cell c) hlow b))
    _ = ∑ e,if low e then v e*xam w (fun c => cell c e) b else 0:=
      xkQ w v cell low b
    _ ≤ ∑ e,if low e then v e*H else 0:=by
      apply Finset.sum_le_sum
      intro e _
      split_ifs with he
      · exact mul_le_mul_of_nonneg_left (aT e he b) (hv e)
      · exact le_rfl
    _ = _:=by simp only [xbv,Finset.sum_mul,ite_mul,zero_mul]
end
end
section
open Finset
private theorem xpu {Ω:Type*} [Fintype Ω]
    (w f g:Ω→ℝ) (hw : ∀ s,0≤w s) :
    (∑ s,w s*f s*g s)^2 ≤
      (∑ s,w s*f s^2) * ∑ s,w s*g s^2:=by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro s _
    exact mul_nonneg (hw s) (sq_nonneg _)
  · intro s _
    exact mul_nonneg (hw s) (sq_nonneg _)
  · intro s _
    ring_nf
    exact le_rfl
theorem xjc {A:Type*} [Fintype A]
    (μ:A→ℝ) (K:A→ A→ℝ) (hμ : ∀ a,0 ≤ μ a)
    {C:ℝ} (hrow : ∀ a,(∑ b,μ b * |K a b|)≤C)
    (hcol : ∀ b,(∑ a,μ a * |K a b|)≤C) (g:A→ℝ) :
    (∑ a,μ a*g a*xbU μ K g a) ≤
      C * ∑ a,μ a*g a^2:=by
  have bi (a b:A) :
      2*(μ a*g a*(μ b*K a b*g b)) ≤
        μ a*μ b * |K a b| * (g a^2+g b^2):=by
    have habs:K a b*g a*g b ≤ |K a b| * |g a| * |g b|:=by
      simpa only [abs_mul] using le_abs_self (K a b*g a*g b)
    have hsq:=sq_nonneg (|g a| - |g b|)
    rw [sub_sq,sq_abs,sq_abs] at hsq
    have aH:2*(K a b*g a*g b) ≤ |K a b| * (g a^2+g b^2):=by
      nlinarith [mul_nonneg (abs_nonneg (K a b)) hsq]
    convert! mul_le_mul_of_nonneg_left aH (mul_nonneg (hμ a) (hμ b)) using 1 <;> ring
  have dK :
      2*(∑ a,μ a*g a*xbU μ K g a) ≤
        ∑ a,∑ b,μ a*μ b * |K a b| * (g a^2+g b^2):=by
    simp only [xbU,mul_sum]
    exact sum_le_sum fun a _ => sum_le_sum fun b _ => bi a b
  have cC :
      (∑ a,∑ b,μ a*μ b * |K a b| * (g a^2+g b^2)) =
        (∑ a,μ a*g a^2 * ∑ b,μ b * |K a b|) +
        ∑ b,μ b*g b^2 * ∑ a,μ a * |K a b|:=by
    simp_rw [mul_add,sum_add_distrib]
    congr 1
    · simp_rw [mul_sum]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      ring
    · rw [sum_comm]
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro a _
      ring
  rw [cC] at dK
  have hr:(∑ a,μ a*g a^2 * ∑ b,μ b * |K a b|) ≤
      C * ∑ a,μ a*g a^2:=by
    rw [mul_sum]
    exact sum_le_sum fun a _ => by
      simpa [mul_comm C] using mul_le_mul_of_nonneg_left (hrow a)
        (mul_nonneg (hμ a) (sq_nonneg _))
  have hc:(∑ b,μ b*g b^2 * ∑ a,μ a * |K a b|) ≤
      C * ∑ b,μ b*g b^2:=by
    rw [mul_sum]
    exact sum_le_sum fun b _ => by
      simpa [mul_comm C] using mul_le_mul_of_nonneg_left (hcol b)
        (mul_nonneg (hμ b) (sq_nonneg _))
  linarith
theorem xiZ {Ω A:Type*} [Fintype Ω] [Fintype A]
    (w:Ω→ℝ) (μ:A→ℝ) (p:Ω→ A→ℝ)
    (hw : ∀ s,0≤w s) (hμ : ∀ a,0 < μ a) {C:ℝ} (hC:0≤C)
    (hrow : ∀ a,(∑ b,μ b * |xaM w μ p a b|)≤C)
    (f:Ω→ℝ) :
    (∑ a,μ a*xaO w μ p f a^2)≤C * ∑ s,w s*f s^2:=by
  let g:=xaO w μ p f
  let h:=xdp p g
  let E:=∑ a,μ a*g a^2
  let F:=∑ s,w s*f s^2
  let H:=∑ s,w s*h s^2
  have hμ0 : ∀ a,μ a ≠ 0:=fun a => ne_of_gt (hμ a)
  have hE:0≤E:=sum_nonneg fun a _ => mul_nonneg (hμ a).le (sq_nonneg _)
  have hF:0≤F:=sum_nonneg fun s _ => mul_nonneg (hw s) (sq_nonneg _)
  have er:E = ∑ s,w s*f s*h s:=by
    calc
      E = ∑ a,μ a*xaO w μ p f a*g a:=by
        apply sum_congr rfl
        intro a _
        dsimp [g]
        ring
      _ = _:=xfw w μ p hμ0 f g
  have dt:E^2≤F*H:=by
    rw [er]
    exact xpu w f h hw
  have hcol : ∀ b,(∑ a,μ a * |xaM w μ p a b|)≤C:=by
    intro b
    simpa only [xjt w μ p] using hrow b
  have cY:=xjc μ (xaM w μ p)
    (fun a => (hμ a).le) hrow hcol g
  have dT:H = ∑ a,μ a*g a *
      xbU μ (xaM w μ p) g a:=by
    calc
      H = ∑ a,μ a*xaO w μ p h a*g a:=by
        rw [xfw w μ p hμ0 h g]
        apply sum_congr rfl
        intro s _
        dsimp [h]
        ring
      _ = _:=by
        apply sum_congr rfl
        intro a _
        rw [xjr w μ p hμ0]
        change μ a*xaO w μ p h a*g a =
          μ a*g a*xaO w μ p h a
        ring
  rw [← dT] at cY
  have bS:E^2≤F*(C*E):=
    dt.trans (mul_le_mul_of_nonneg_left cY hF)
  change E≤C*F
  by_cases bX:E=0
  · rw [bX]
    exact mul_nonneg hC hF
  · have hpos:0 < E:=lt_of_le_of_ne hE (Ne.symm bX)
    nlinarith
end
section
open scoped BigOperators
noncomputable def xai {R:Type*} [Fintype R] (f:R→ℝ):ℝ:=
  (∑ r,f r)/Fintype.card R
theorem xjn {R:Type*} [Fintype R] (f g:R→ℝ) :
    xai (fun r => f r+g r) =
      xai f+xai g:=by
  simp [xai,Finset.sum_add_distrib,add_div]
theorem xjq {R:Type*} [Fintype R] (f g:R→ℝ) :
    xai (fun r => f r - g r) =
      xai f - xai g:=by
  simp [xai,Finset.sum_sub_distrib,sub_div]
theorem xfD {R:Type*} [Fintype R] (f:R→ℝ) (c:ℝ) :
    xai (fun r => f r*c)=xai f*c:=by
  simp only [xai,← Finset.sum_mul]
  ring
theorem xcY {R:Type*} [Fintype R] (f:R→ℝ) (c:ℝ) :
    xai (fun r => c*f r)=c*xai f:=by
  simp only [xai,← Finset.mul_sum]
  ring
theorem xfB {R:Type*} [Fintype R] (f:R→ℝ) (c:ℝ) :
    xai (fun r => f r/c)=xai f/c:=by
  simp only [xai,← Finset.sum_div]
  ring
theorem xdF {S R:Type*} [Fintype S] [Fintype R] (f:S→ R→ℝ) :
    xai (fun r => ∑ s,f s r) = ∑ s,xai (f s):=by
  unfold xai
  rw [Finset.sum_comm,Finset.sum_div]
theorem xfA {R:Type*} [Fintype R] [Nonempty R] (c:ℝ) :
    xai (fun _:R => c)=c:=by
  have hn:(Fintype.card R:ℝ) ≠ 0:=by exact_mod_cast Fintype.card_ne_zero
  simp only [xai,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ c hn
theorem xdD {R:Type*} [Fintype R] [Nonempty R]
    (f:R→ℝ) {ε:ℝ} (hf : ∀ r,|f r| ≤ ε) : |xai f| ≤ ε:=by
  have hn:(0:ℝ) < Fintype.card R:=by exact_mod_cast Fintype.card_pos
  calc
    |xai f| = |∑ r,f r| / (Fintype.card R:ℝ):=by
      simp only [xai,abs_div,abs_of_pos hn]
    _≤(∑ r,|f r|)/(Fintype.card R:ℝ):=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn.le
    _≤(∑ _r:R,ε)/(Fintype.card R:ℝ):=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun r _ => hf r)) hn.le
    _ = ε:=by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_div_cancel_left₀ ε hn.ne'
noncomputable def xcs {Ω D R:Type*} [Fintype R]
    (p:Ω→ D × R→ℝ) (s:Ω) (a:D × R):ℝ:=
  p s a - xai (fun t => p s (a.1,t))
theorem xiX {Ω D R:Type*} [Fintype Ω] [Fintype D] [Fintype R]
    (w:Ω→ℝ) (μ:D→ℝ) (p:Ω→ D × R→ℝ) (f:Ω→ℝ) (d:D) (r:R) :
    xaO w (fun a:D × R => μ a.1) (xcs p) f (d,r) =
      xaO w (fun a:D × R => μ a.1) p f (d,r) -
        xai (fun t => xaO w (fun a:D × R => μ a.1) p f (d,t)):=by
  have hp (s:Ω):w s*xcs p s (d,r)*f s =
      w s*p s (d,r)*f s - xai (fun t => w s*p s (d,t)*f s):=by
    rw [xfD,xcY]
    unfold xcs
    ring
  unfold xaO
  simp_rw [hp]
  rw [Finset.sum_sub_distrib,sub_div,xfB,xdF]
noncomputable def xbq {D R:Type*} [Fintype R]
    (K:D × R→ D × R→ℝ) (a b:D × R):ℝ:=
  K a b - xai (fun t => K (a.1,t) b) -
    xai (fun u => K a (b.1,u)) +
      xai (fun t => xai (fun u => K (a.1,t) (b.1,u)))
theorem xjs {Ω D R:Type*}
    [Fintype Ω] [Fintype R] (w:Ω→ℝ) (μ:D→ℝ) (p:Ω→ D × R→ℝ)
    (d e:D) (r s:R) :
    xaM w (fun a:D × R => μ a.1) (xcs p) (d,r) (e,s) =
      xbq (xaM w (fun a:D × R => μ a.1) p) (d,r) (e,s):=by
  have hp (x:Ω):w x*xcs p x (d,r) *
      xcs p x (e,s) =
      w x*p x (d,r)*p x (e,s) -
        xai (fun t => w x*p x (d,t)*p x (e,s)) -
        xai (fun u => w x*p x (d,r)*p x (e,u)) +
        xai (fun t => xai (fun u => w x*p x (d,t)*p x (e,u))):=by
    simp only [xfD,xcY]
    unfold xcs
    ring
  unfold xaM xbq
  simp_rw [hp,xfB,xdF]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,add_div,sub_div]
theorem xmM {D R:Type*} [Fintype R] [Nonempty R]
    (K:D × R→ D × R→ℝ) (G:D→ D→ℝ) (d e:D) (r s:R) :
    xbq K (d,r) (e,s) =
      xbq (fun a b => K a b - G a.1 b.1) (d,r) (e,s):=by
  unfold xbq
  simp_rw [xjq,xfA]
  ring
theorem xmI {D R:Type*} [Fintype R] [Nonempty R]
    (K:D × R→ D × R→ℝ) (G:D→ D→ℝ) {ε:ℝ}
    (hK : ∀ d e r s,|K (d,r) (e,s) - G d e| ≤ ε) (d e:D) (r s:R) :
    |xbq K (d,r) (e,s)| ≤ 4*ε:=by
  rw [xmM K G]
  unfold xbq
  have h₀:=hK d e r s
  have h₁:=xdD (fun t => K (d,t) (e,s) - G d e)
    (fun t => hK d e t s)
  have h₂:=xdD (fun u => K (d,r) (e,u) - G d e)
    (fun u => hK d e r u)
  have h₃:=xdD
    (fun t => xai (fun u => K (d,t) (e,u) - G d e))
    (fun t => xdD _ (fun u => hK d e t u))
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h₀ h₁)) h₂)) h₃).trans
      (by ring_nf; exact le_rfl))
end
section
open scoped BigOperators
theorem xdE {R:Type*} [Fintype R]
    (f:R→ℝ) (hf : ∀ r,0≤f r):0≤xai f:=by
  exact div_nonneg (Finset.sum_nonneg fun r _ => hf r) (Nat.cast_nonneg _)
theorem xjo {R:Type*} [Fintype R]
    (f g:R→ℝ) (hfg : ∀ r,f r≤g r) :
    xai f≤xai g:=by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => hfg r)
    (Nat.cast_nonneg _)
theorem xfC {R:Type*} [Fintype R] [Nonempty R]
    (f:R→ℝ) {C:ℝ} (hf : ∀ r,f r≤C):xai f≤C:=by
  simpa only [xfA] using
    xjo f (fun _ => C) hf
theorem xoL {R:Type*} [Fintype R] [Nonempty R]
    (f:R→ℝ):(∑ _r:R,xai f) = ∑ r,f r:=by
  have hn:(Fintype.card R:ℝ) ≠ 0:=by exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,xai]
  field_simp
theorem xhp {D R:Type*}
    [Fintype D] [Fintype R] [Nonempty R] (μ:D→ℝ) (f:D × R→ℝ) :
    (∑ a:D × R,μ a.1*xai (fun t => f (a.1,t))) =
      ∑ a:D × R,μ a.1*f a:=by
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  simp_rw [← xcY]
  exact xoL (fun t => μ d*f (d,t))
theorem xmJ {D R:Type*} [Fintype R]
    (K L:D × R→ D × R→ℝ) (a b:D × R) :
    xbq (fun a b => K a b+L a b) a b =
      xbq K a b+xbq L a b:=by
  unfold xbq
  simp only [xjn]
  ring
theorem xmK {D R:Type*}
    [Fintype D] [Fintype R] [Nonempty R]
    (μ:D→ℝ) (K:D × R→ D × R→ℝ)
    (hμ : ∀ d,0 ≤ μ d) (hK : ∀ a b,0≤K a b) {C:ℝ}
    (hrow : ∀ a,(∑ b:D × R,μ b.1*K a b)≤C) (a:D × R) :
    (∑ b:D × R,μ b.1 * |xbq K a b|)≤4*C:=by
  have am:(∑ b:D × R,μ b.1 *
      xai (fun t => K (a.1,t) b))≤C:=by
    simp_rw [← xcY]
    rw [← xdF]
    exact xfC _ (fun t => hrow (a.1,t))
  have ar:(∑ b:D × R,μ b.1 *
      xai (fun u => K a (b.1,u)))≤C:=by
    rw [xhp]
    exact hrow a
  have fu:(∑ b:D × R,μ b.1 *
      xai (fun t =>
        xai (fun u => K (a.1,t) (b.1,u))))≤C:=by
    simp_rw [← xcY]
    rw [← xdF]
    apply xfC
    intro t
    simp_rw [xcY]
    rw [xhp]
    exact hrow (a.1,t)
  have hp (b:D × R) : |xbq K a b| ≤
      K a b+xai (fun t => K (a.1,t) b) +
        xai (fun u => K a (b.1,u)) +
          xai (fun t =>
            xai (fun u => K (a.1,t) (b.1,u))):=by
    have h₀:=hK a b
    have h₁:=xdE _ (fun t => hK (a.1,t) b)
    have h₂:=xdE _ (fun u => hK a (b.1,u))
    have h₃:=xdE _ (fun t =>
      xdE _ (fun u => hK (a.1,t) (b.1,u)))
    unfold xbq
    rw [abs_le]
    constructor <;> linarith
  calc
    _ ≤ ∑ b:D × R,μ b.1 *
        (K a b+xai (fun t => K (a.1,t) b) +
          xai (fun u => K a (b.1,u)) +
            xai (fun t =>
              xai (fun u => K (a.1,t) (b.1,u)))):=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hp b) (hμ b.1)
    _≤4*C:=by
      simp only [mul_add,Finset.sum_add_distrib]
      linarith [hrow a]
theorem xmL {D R:Type*}
    [Fintype D] [Fintype R] [Nonempty R]
    (μ:D→ℝ) (K L H:D × R→ D × R→ℝ) (G:D→ D→ℝ)
    (hμ : ∀ d,0 ≤ μ d) (hL : ∀ a b,0≤L a b)
    (bI : ∀ a b,K a b=L a b+H a b) {C ε:ℝ}
    (hrow : ∀ a,(∑ b:D × R,μ b.1*L a b)≤C)
    (bs : ∀ d e r s,|H (d,r) (e,s) - G d e| ≤ ε) (a:D × R) :
    (∑ b:D × R,μ b.1 * |xbq K a b|) ≤
      4*C+4*ε * ∑ b:D × R,μ b.1:=by
  have hKeq:K=fun a b => L a b+H a b:=by
    funext a b
    exact bI a b
  rw [hKeq]
  simp_rw [xmJ]
  calc
    _ ≤ ∑ b:D × R,μ b.1 *
        (|xbq L a b| + |xbq H a b|):=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (abs_add_le _ _) (hμ b.1)
    _=(∑ b:D × R,μ b.1 * |xbq L a b|) +
        ∑ b:D × R,μ b.1 * |xbq H a b|:=by
      simp only [mul_add,Finset.sum_add_distrib]
    _≤4*C + ∑ b:D × R,μ b.1*(4*ε):=by
      apply add_le_add (xmK μ L hμ hL hrow a)
      exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
        (xmI H G bs a.1 b.1 a.2 b.2) (hμ b.1)
    _ = _:=by rw [← Finset.sum_mul]; ring
theorem xgz {Ω D R:Type*}
    [Fintype Ω] [Fintype D] [Fintype R] [Nonempty R]
    (w:Ω→ℝ) (μ:D→ℝ) (p:Ω→ D × R→ℝ)
    (L H:D × R→ D × R→ℝ) (G:D→ D→ℝ)
    (hw : ∀ x,0≤w x) (hμ : ∀ d,0 < μ d) (hL : ∀ a b,0≤L a b)
    (bI : ∀ a b,xaM w (fun a:D × R => μ a.1) p a b =
      L a b+H a b) {C ε:ℝ} (hC:0≤C) (hε:0 ≤ ε)
    (hrow : ∀ a,(∑ b:D × R,μ b.1*L a b)≤C)
    (bs : ∀ d e r s,|H (d,r) (e,s) - G d e| ≤ ε) (f:Ω→ℝ) :
    (∑ a:D × R,μ a.1 *
      (xaO w (fun a:D × R => μ a.1) p f a -
        xai (fun t =>
          xaO w (fun a:D × R => μ a.1) p f (a.1,t)))^2) ≤
      (4*C+4*ε * ∑ a:D × R,μ a.1) * ∑ x,w x*f x^2:=by
  have bv (a:D × R) :
      (∑ b:D × R,μ b.1 * |xaM w (fun a:D × R => μ a.1)
        (xcs p) a b|) ≤
        4*C+4*ε * ∑ b:D × R,μ b.1:=by
    have hk (a b:D × R) :
        xaM w (fun a:D × R => μ a.1)
          (xcs p) a b =
          xbq (xaM w (fun a:D × R => μ a.1) p) a b:=by
      rcases a with ⟨d,r⟩
      rcases b with ⟨e,s⟩
      exact xjs w μ p d e r s
    simp_rw [hk]
    exact xmL μ _ L H G
      (fun d => (hμ d).le) hL bI hrow bs a
  have aa:=xiZ w (fun a:D × R => μ a.1)
    (xcs p) hw (fun a => hμ a.1)
    (add_nonneg (mul_nonneg (by norm_num) hC)
      (mul_nonneg (mul_nonneg (by norm_num) hε)
        (Finset.sum_nonneg fun a _ => (hμ a.1).le))) bv f
  convert! aa using 1
  apply Finset.sum_congr rfl
  intro a _
  rw [xiX]
end
section
open scoped BigOperators
noncomputable def xcb {C D R:Type*} [Fintype C]
    (w:C→ℝ) (μ:D→ℝ) (p:C→ D × R→ℝ) (a b:D × R):ℝ:=
  (∑ c,w c*p c a*p c b)/(μ a.1*μ b.1)
noncomputable def xcZ {C D:Type*} [Fintype C]
    (w:C→ℝ) (μ:D→ℝ) (v:C→ D→ℝ) (d e:D):ℝ:=
  (∑ c,w c*v c d*v c e)/(μ d*μ e)
theorem xkA {a v η:ℝ} (ca:0≤a) (bC:a≤1)
    (af : |a - v| ≤ η) : |v| ≤ 1+η:=by
  calc
    |v| = |a+(v - a)|:=by congr 1; ring
    _ ≤ |a| + |v - a|:=abs_add_le _ _
    _=a + |a - v|:=by rw [abs_of_nonneg ca,abs_sub_comm]
    _≤1+η:=add_le_add bC af
theorem xiG {a b u v η:ℝ}
    (ca:0≤a) (bC:a≤1) (dr:0≤b) (ds:b≤1)
    (hη:0 ≤ η) (ha : |a - u| ≤ η) (hb : |b - v| ≤ η) :
    |a*b - u*v| ≤ 2*η+η^2:=by
  have hu:=xkA ca bC ha
  have cb : |b| ≤ 1:=by simpa only [abs_of_nonneg dr] using ds
  calc
    |a*b - u*v| = |(a - u)*b+u*(b - v)|:=by congr 1; ring
    _ ≤ |(a - u)*b| + |u*(b - v)|:=abs_add_le _ _
    _ = |a - u| * |b| + |u| * |b - v|:=by rw [abs_mul,abs_mul]
    _ ≤ η*1+(1+η)*η:=add_le_add
      (mul_le_mul ha cb (abs_nonneg _) hη)
      (mul_le_mul hu hb (abs_nonneg _) (by linarith))
    _=2*η+η^2:=by ring
theorem xiE {C D R:Type*} [Fintype C]
    (w:C→ℝ) (μ:D→ℝ) (p:C→ D × R→ℝ) (v:C→ D→ℝ)
    (hw : ∀ c,0≤w c) (fi : ∑ c,w c=1)
    (hμ : ∀ d,0 < μ d) (bz : ∀ c a,0≤p c a) (bu : ∀ c a,p c a≤1)
    {η:ℝ} (hη:0 ≤ η)
    (af : ∀ c d r,|p c (d,r) - v c d| ≤ η) (d e:D) (r s:R) :
    |xcb w μ p (d,r) (e,s) - xcZ w μ v d e| ≤
      (2*η+η^2)/(μ d*μ e):=by
  have hnum : |(∑ c,w c*p c (d,r)*p c (e,s)) -
      ∑ c,w c*v c d*v c e| ≤ 2*η+η^2:=by
    calc
      _ = |∑ c,w c*(p c (d,r)*p c (e,s) - v c d*v c e)|:=by
        congr 1
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ ≤ ∑ c,|w c*(p c (d,r)*p c (e,s) - v c d*v c e)|:=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ c,w c * |p c (d,r)*p c (e,s) - v c d*v c e|:=by
        simp_rw [abs_mul,abs_of_nonneg (hw _)]
      _ ≤ ∑ c,w c*(2*η+η^2):=by
        apply Finset.sum_le_sum
        intro c _
        exact mul_le_mul_of_nonneg_left
          (xiG (bz c _) (bu c _) (bz c _) (bu c _)
            hη (af c d r) (af c e s)) (hw c)
      _=2*η+η^2:=by rw [← Finset.sum_mul,fi,one_mul]
  unfold xcb xcZ
  rw [← sub_div,abs_div,abs_of_pos (mul_pos (hμ d) (hμ e))]
  exact div_le_div_of_nonneg_right hnum (mul_nonneg (hμ d).le (hμ e).le)
end
section
open scoped BigOperators
def xcO (S:xbK):Bool × Bool × Bool:=
  (decide ((0:Fin 3)∈S.val),decide ((1:Fin 3)∈S.val),
    decide ((2:Fin 3)∈S.val))
def xeb (b:Bool × Bool × Bool):xbK:=
⟨Finset.univ.filter (fun j:Fin 3 =>
    (if j=0 then b.1 else if j=1 then b.2.1 else b.2.2)=true),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
theorem xoZ (S:xbK) :
    xeb (xcO S)=S:=by
  apply Subtype.ext
  apply Finset.ext
  intro j
  fin_cases j <;> simp [xeb,xcO]
theorem xei (b:Bool × Bool × Bool) :
    xcO (xeb b)=b:=by
  rcases b with ⟨b₀,b₁,b₂⟩
  cases b₀ <;> cases b₁ <;> cases b₂ <;> rfl
def xby (ι:Type*) :
    (ι→ xbK) ≃ (ι→ Bool) × (ι→ Bool) × (ι→ Bool) where
  toFun y:=(fun i => (xcO (y i)).1,
    fun i => (xcO (y i)).2.1,fun i => (xcO (y i)).2.2)
  invFun x i:=xeb (x.1 i,x.2.1 i,x.2.2 i)
  left_inv y:=by
    funext i
    exact xoZ (y i)
  right_inv x:=by
    rcases x with ⟨c,e₁,e₂⟩
    apply Prod.ext
    · funext i
      exact congrArg Prod.fst (xei (c i,e₁ i,e₂ i))
    · apply Prod.ext <;> funext i
      · exact congrArg (fun b => b.2.1) (xei (c i,e₁ i,e₂ i))
      · exact congrArg (fun b => b.2.2) (xei (c i,e₁ i,e₂ i))
theorem xkh {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι→ℝ) (y:ι→ xbK) :
    xbz Finset.univ (fun i (_:Fin 3) => q i) y =
      xau q ((xby ι y).1) *
      xau q ((xby ι y).2.1) *
      xau q ((xby ι y).2.2):=
  xki q y
theorem xfM {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι→ℝ) (F:(ι→ Bool)→(ι→ Bool)→(ι→ Bool)→ℝ) :
    (∑ y,xbz Finset.univ (fun i (_:Fin 3) => q i) y *
      F ((xby ι y).1) ((xby ι y).2.1)
        ((xby ι y).2.2)) =
      ∑ c,∑ e₁,∑ e₂,
        xau q c*xau q e₁*xau q e₂*F c e₁ e₂:=by
  simp_rw [xkh]
  rw [(xby ι).sum_comp
    (fun x => xau q x.1*xau q x.2.1 *
      xau q x.2.2*F x.1 x.2.1 x.2.2)]
  simp only [Fintype.sum_prod_type]
theorem xfe (Q:Finset ℕ) (y:Q→ xbK) :
    xbA Q y =
      (xah Q ((xby Q y).1) *
        xah Q ((xby Q y).2.1),
       xah Q ((xby Q y).1) *
        xah Q ((xby Q y).2.2)):=by
  simp [xbA,xdm,xah,
    xby,xcO]
section Cutoff
variable {C E A:Type*} [Fintype C] [Fintype E] [DecidableEq A]
noncomputable def xbY (w:C→ℝ) (v:E→ℝ)
    (cell:C→ E→ Option A) (a b:A):ℝ:=
  ∑ c,w c*xam v (cell c) a*xam v (cell c) b
theorem xev (w:C→ℝ) (v:E→ℝ)
    (cell:C→ E→ Option A) (a b:A) :
    xbY w v cell a b =
      ∑ c,∑ e₁,∑ e₂,
        if cell c e₁=some a∧cell c e₂=some b then w c*v e₁*v e₂ else 0:=by
  unfold xbY xam
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e₁ _
  apply Finset.sum_congr rfl
  intro e₂ _
  by_cases ha:cell c e₁=some a <;> by_cases hb:cell c e₂=some b <;>
    simp [ha,hb]
noncomputable def xcq (w:C→ℝ) (v:E→ℝ)
    (cell:C→ E→ Option A) (low:E→ Prop) [DecidablePred low] (a b:A):ℝ:=
  ∑ c,∑ e₁,∑ e₂,
    if (low e₁∨low e₂)∧cell c e₁=some a∧cell c e₂=some b
      then w c*v e₁*v e₂ else 0
noncomputable def xbn (v:E→ℝ) (cell:C→ E→ Option A)
    (low:E→ Prop) [DecidablePred low] (c:C) (a:A):ℝ:=
  xam (fun e => if low e then 0 else v e) (cell c) a
omit [Fintype C] in
theorem xdq (v:E→ℝ) (cell:C→ E→ Option A)
    (low:E→ Prop) [DecidablePred low] (c:C) (a:A) :
    xbn v cell low c a =
      ∑ e,if ¬low e∧cell c e=some a then v e else 0:=by
  unfold xbn xam
  apply Finset.sum_congr rfl
  intro e _
  by_cases hl:low e <;> by_cases hc:cell c e=some a <;> simp [hl,hc]
omit [Fintype C] in
theorem xkb (v:E→ℝ) (cell:C→ E→ Option A)
    (low:E→ Prop) [DecidablePred low] (hv : ∀ e,0≤v e) (c:C) (a:A) :
    0≤xbn v cell low c a:=by
  apply xdM
  intro e
  split_ifs <;> [exact le_rfl; exact hv e]
omit [Fintype C] in
theorem xka (v:E→ℝ) (cell:C→ E→ Option A)
    (low:E→ Prop) [DecidablePred low] (hv : ∀ e,0≤v e) (hv1 : ∑ e,v e=1)
    (c:C) (a:A):xbn v cell low c a≤1:=by
  rw [xdq,← hv1]
  apply Finset.sum_le_sum
  intro e _
  split_ifs <;> [exact le_rfl; exact hv e]
theorem xkm (w:C→ℝ) (v:E→ℝ)
    (cell:C→ E→ Option A) (low:E→ Prop) [DecidablePred low] (a b:A) :
    xbY w v cell a b=xcq w v cell low a b +
      ∑ c,w c*xbn v cell low c a*xbn v cell low c b:=by
  rw [xev]
  unfold xcq
  simp_rw [xdq]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm (f:=fun e₂ e₁ =>
    w c*(if ¬low e₁∧cell c e₁=some a then v e₁ else 0) *
      (if ¬low e₂∧cell c e₂=some b then v e₂ else 0))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e₁ _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e₂ _
  by_cases bg:low e₁ <;> by_cases bh:low e₂ <;>
    by_cases ha:cell c e₁=some a <;> by_cases hb:cell c e₂=some b <;>
    simp [bg,bh,ha,hb]
theorem xkU (w:C→ℝ) (v:E→ℝ)
    (cell:C→ E→ Option A) (low:E→ Prop) [DecidablePred low]
    (hw : ∀ c,0≤w c) (hv : ∀ e,0≤v e) (a b:A) :
    0≤xcq w v cell low a b:=by
  apply Finset.sum_nonneg
  intro c _
  apply Finset.sum_nonneg
  intro e₁ _
  apply Finset.sum_nonneg
  intro e₂ _
  split_ifs <;> [exact mul_nonneg (mul_nonneg (hw c) (hv e₁)) (hv e₂); exact le_rfl]
theorem xkT (w:C→ℝ) (v:E→ℝ)
    (cell:C→ E→ Option A) (low:E→ Prop) [DecidablePred low]
    (hw : ∀ c,0≤w c) (hv : ∀ e,0≤v e) (a b:A) :
    xcq w v cell low a b ≤
      xcd w v cell low a b+xcd w v cell low b a:=by
  rw [xfU,xfU]
  unfold xcq
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  rw [Finset.sum_comm (f:=fun e₂ e₁ =>
    if low e₂∧cell c e₁=some a∧cell c e₂=some b then w c*v e₁*v e₂ else 0)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e₁ _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e₂ _
  have h:=mul_nonneg (mul_nonneg (hw c) (hv e₁)) (hv e₂)
  by_cases bg:low e₁ <;> by_cases bh:low e₂ <;>
    by_cases ha:cell c e₁=some a <;> by_cases hb:cell c e₂=some b <;>
    simp [bg,bh,ha,hb] <;> nlinarith
noncomputable def xcj (w:C→ℝ) (v:E→ℝ)
    (cell:C→ E→ Option A) (low:E→ Prop) [DecidablePred low]
    (μ:A→ℝ) (a b:A):ℝ:=xcq w v cell low a b/(μ a*μ b)
theorem xkS (w:C→ℝ) (v:E→ℝ)
    (cell:C→ E→ Option A) (low:E→ Prop) [DecidablePred low] (μ:A→ℝ)
    (hw : ∀ c,0≤w c) (hv : ∀ e,0≤v e) (hμ : ∀ a,0 ≤ μ a) (a b:A) :
    0≤xcj w v cell low μ a b:=
  div_nonneg (xkU w v cell low hw hv a b)
    (mul_nonneg (hμ a) (hμ b))
theorem xfV [Fintype A]
    (w:C→ℝ) (v:E→ℝ) (cell:C→ E→ Option A)
    (low:E→ Prop) [DecidablePred low]
    (hw : ∀ c,0≤w c) (hv : ∀ e,0≤v e) (hv1 : ∑ e,v e=1)
    {m H:ℝ} (hm:0 < m)
    (aW : ∀ a,xbu w v cell a≤H*m)
    (aT : ∀ e,low e→∀ b,xam w (fun c => cell c e) b≤H*m)
    (a:A) :
    (∑ b,m*xcj w v cell low (fun _ => m) a b) ≤
      2*xbv v low*H:=by
  have hσ:=xez v low hv
  have he (b:A):m*xcj w v cell low (fun _ => m) a b =
      xcq w v cell low a b/m:=by
    unfold xcj
    field_simp
  simp_rw [he]
  rw [← Finset.sum_div]
  have hsum:(∑ b,xcq w v cell low a b) ≤
      xbv v low*xbu w v cell a +
        xbv v low*(H*m):=by
    calc
      _ ≤ ∑ b,(xcd w v cell low a b+xcd w v cell low b a):=
        Finset.sum_le_sum fun b _ => xkT w v cell low hw hv a b
      _=(∑ b,xcd w v cell low a b) +
          ∑ b,xcd w v cell low b a:=Finset.sum_add_distrib
      _ ≤ _:=add_le_add (xkR w v cell low hw hv a)
        (xkP w v cell low hw hv hv1 aT a)
  calc
    _≤(xbv v low*xbu w v cell a +
        xbv v low*(H*m))/m:=div_le_div_of_nonneg_right hsum hm.le
    _≤(xbv v low*(H*m) +
        xbv v low*(H*m))/m:=
      div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left (aW a) hσ) le_rfl) hm.le
    _ = _:=by field_simp; ring
end Cutoff
noncomputable def xal {A:Type*} (Q:Finset ℕ) (cell:ℕ→ Option A)
    (c e:Q→ Bool):Option A:=cell (xah Q c*xah Q e)
theorem xko {A:Type*} [DecidableEq A]
    (Q:Finset ℕ) (q:Q→ℝ) (cell:ℕ→ Option A) (a b:A) :
    (∑ y,if cell (xbA Q y).1=some a∧
        cell (xbA Q y).2=some b then
      xbz Finset.univ (fun p (_:Fin 3) => q p) y else 0) =
      xbY (xau q) (xau q)
        (xal Q cell) a b:=by
  have h:=xfM q
    (fun c e₁ e₂ => if xal Q cell c e₁=some a∧
      xal Q cell c e₂=some b then 1 else 0)
  rw [xev]
  convert! h using 1
  · apply Finset.sum_congr rfl
    intro y _
    rw [xfe]
    change (if xal Q cell ((xby Q y).1)
        ((xby Q y).2.1)=some a∧
      xal Q cell ((xby Q y).1)
        ((xby Q y).2.2)=some b then
      xbz Finset.univ (fun p (_:Fin 3) => q p) y else 0) = _
    split_ifs <;> simp_all
  · apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro e₁ _
    apply Finset.sum_congr rfl
    intro e₂ _
    simp only [mul_ite,mul_one,mul_zero]
theorem xkk {C E D R:Type*}
    [Fintype C] [Fintype E] [DecidableEq D] [DecidableEq R]
    (w:C→ℝ) (v:E→ℝ) (cell:C→ E→ Option (D × R))
    (low:E→ Prop) [DecidablePred low] (μ:D→ℝ) (a b:D × R) :
    xbY w v cell a b/(μ a.1*μ b.1) =
      xcj w v cell low (fun a:D × R => μ a.1) a b +
      xcb w μ (xbn v cell low) a b:=by
  rw [xkm w v cell low a b]
  exact add_div _ _ _
end
section
open scoped BigOperators
noncomputable def xar (Q:Finset ℕ):(Q→ Bool)→ℝ:=
  xau (fun p:Q => 1/(p.val:ℝ))
noncomputable def xag (Q:Finset ℕ):(Q→ Bool)→ℝ:=
  xau (fun p:Q => 1/(4*(p.val:ℝ)))
noncomputable def xfq {A:Type*} [DecidableEq A]
    (Q:Finset ℕ) (cell:ℕ→ A):(Q→ Bool)→ A→ℝ:=
  xcC (fun x => cell (xah Q x))
noncomputable def xdP {A:Type*} (Q:Finset ℕ) (cell:ℕ→ A) :
    (Q→ Bool)→(Q→ Bool)→ Option A:=
  xal Q (fun n => some (cell n))
theorem xcD (Q:Finset ℕ) (hQ : ∀ p∈Q,p.Prime) (x:Q→ Bool) :
    0≤xar Q x:=by
  apply xfa
  intro p
  have hp:=hQ p.val p.property
  have bz:(0:ℝ) < p.val:=by exact_mod_cast hp.pos
  have bu:(1:ℝ)≤p.val:=by exact_mod_cast hp.one_le
  exact ⟨by positivity,(div_le_one bz).mpr bu⟩
theorem xdR (Q:Finset ℕ) (hQ : ∀ p∈Q,p.Prime) (x:Q→ Bool) :
    0≤xag Q x:=by
  apply xfa
  intro p
  have hp:=hQ p.val p.property
  have bz:(0:ℝ) < p.val:=by exact_mod_cast hp.pos
  have bu:(1:ℝ)≤p.val:=by exact_mod_cast hp.one_le
  refine ⟨by positivity,(div_le_one (mul_pos (by norm_num) bz)).mpr ?_⟩
  linarith
theorem xdf (Q:Finset ℕ) : ∑ x,xag Q x=1:=
  xdz _
theorem xiI {A:Type*} [DecidableEq A]
    (Q:Finset ℕ) (hQ : ∀ p∈Q,p.Prime) {N:ℕ} (hN:N ≠ 0)
    (hcut : ∀ p∈Q,N < p) (cell:ℕ→ A) {m:ℝ} (hm:0 < m) (a b:A) :
    |xaM (xar Q) (fun _ => m) (xfq Q cell) a b -
      xbY (xag Q) (xag Q)
        (xdP Q cell) a b/(m*m)| ≤ (9/(8*N:ℝ))/(m*m):=by
  classical
  have bU:=xhl Q hQ hN hcut
    {n | cell n=a} {n | cell n=b}
  simp only [Set.mem_ofPred_eq] at bU
  have hi:(∑ y,if cell (xbA Q y).1=a∧
        cell (xbA Q y).2=b then
      xbz Finset.univ
        (fun (p:Q) (_:Fin 3) => 1/(4*(p.val:ℝ))) y else 0) =
      xbY (xag Q) (xag Q)
        (xdP Q cell) a b:=by
    simpa only [Option.some.injEq,xag,xdP] using xko Q
      (fun p:Q => 1/(4*(p.val:ℝ))) (fun n => some (cell n)) a b
  change |xaM
      (xau (fun p:Q => 1/(p.val:ℝ))) (fun _ => m)
      (xcC (fun x => cell (xah Q x))) a b - _| ≤ _
  rw [xiJ,← hi,← sub_div,abs_div,
    abs_of_pos (mul_pos hm hm)]
  apply div_le_div_of_nonneg_right _ (mul_pos hm hm).le
  convert! bU using 1
  apply congrArg abs
  apply congrArg₂ (fun x y:ℝ => x - y)
  · apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp_all
  · apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp_all
end
section
open Finset
noncomputable def xba (Q:Finset ℕ) (x:Q→ Bool):Finset ℕ:=
  Q.filter (fun p => if hp:p∈Q then x ⟨p,hp⟩= true else False)
@[simp] theorem xdW (Q:Finset ℕ) (x:Q→ Bool) (p:Q) :
    p.val∈xba Q x↔x p=true:=by
  simp [xba,p.property]
theorem xdw (Q:Finset ℕ) (x:Q→ Bool) :
    xba Q x ⊆ Q:=filter_subset _ _
theorem xnY (Q:Finset ℕ):Function.Injective (xba Q):=by
  intro x y hxy
  funext p
  have h:x p=true↔y p=true:=by
    rw [← xdW Q x p,← xdW Q y p,hxy]
  cases hx:x p <;> cases hy:y p <;> simp_all
open Classical in
theorem xnZ (Q S:Finset ℕ) (hS:S ⊆ Q) :
    ∃ x:Q→ Bool,xba Q x=S:=by
  refine ⟨fun p => decide (p.val∈S),?_⟩
  ext p
  by_cases hp:p∈Q
  · simp [xba,hp]
  · have hpS:p ∉ S:=fun h => hp (hS h)
    simp [xba,hp,hpS]
theorem xdS (Q:Finset ℕ) (x:Q→ Bool) :
    xah Q x = ∏ p∈xba Q x,p:=by
  have bK:Q.filter (fun p => p∈xba Q x)=xba Q x:=by
    ext p
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun h => xdw Q x h
  calc
    _ = ∏ p:Q,if p.val∈xba Q x then p.val else 1:=by
      apply prod_congr rfl
      intro p _
      simp only [xdW]
    _ = ∏ p∈Q,if p∈xba Q x then p else 1:=
      prod_coe_sort Q (fun p:ℕ => if p∈xba Q x then p else 1)
    _ = _:=by rw [prod_ite,bK]; simp
theorem xhE (Q:Finset ℕ) (q:ℕ→ℝ) (x:Q→ Bool) :
    xau (fun p:Q => q p.val) x=xaq Q q (xba Q x):=by
  have bK:Q.filter (fun p => p∈xba Q x)=xba Q x:=by
    ext p
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun h => xdw Q x h
  have dN : Q.filter (fun p => p ∉ xba Q x)=Q \ xba Q x:=by
    ext p
    simp
  calc
    _ = ∏ p:Q,if p.val∈xba Q x then q p.val else 1 - q p.val:=by
      apply prod_congr rfl
      intro p _
      simp only [xdW]
      cases x p <;> rfl
    _ = ∏ p∈Q,if p∈xba Q x then q p else 1 - q p:=
      prod_coe_sort Q (fun p:ℕ => if p∈xba Q x then q p else 1 - q p)
    _ = _:=by rw [prod_ite,bK,dN]; rfl
open Classical in
theorem xeZ (Q:Finset ℕ) (q:ℕ→ℝ) (A:ℕ→ Prop) :
    (∑ x:Q→ Bool,if A (xah Q x) then
      xau (fun p:Q => q p.val) x else 0) =
      ∑ S∈Q.powerset,if A (∏ p∈S,p) then xaq Q q S else 0:=by
  apply sum_bij (fun x _ => xba Q x)
  · intro x _
    exact mem_powerset.mpr (xdw Q x)
  · intro x _ y _ h
    exact xnY Q h
  · intro S hS
    obtain ⟨x,hx⟩ :=xnZ Q S (mem_powerset.mp hS)
    exact ⟨x,mem_univ _,hx⟩
  · intro x _
    rw [xdS,xhE]
open Classical in
theorem xgv
    (hM:PI.xan) :
    ∃ C:ℝ,0 < C∧∀ᶠ B:ℕ in Filter.atTop,∀ δ:ℝ,0 ≤ δ→δ≤1→
      (∑ x:xab B→ Bool,
        if Real.log (xah (xab B) x)/B ≤ δ then
          xag (xab B) x else 0) ≤
        C*(δ+1/xaN B)^(1/4:ℝ):=by
  obtain ⟨C,hC,aa⟩ :=xlY hM
    (by norm_num:(0:ℝ)≤1/4) (by norm_num:(1/4:ℝ)≤1)
  refine ⟨C,hC,?_⟩
  filter_upwards [aa] with B hB
  intro δ hδ hδ1
  have heq (x:xab B→ Bool) :
      xag (xab B) x =
        xau (fun p:xab B => (1/4:ℝ)/p.val) x:=by
    unfold xag
    congr 1
    funext p
    ring
  simp_rw [heq]
  rw [xeZ (xab B) (fun p:ℕ => (1/4:ℝ)/p)
    (fun n:ℕ => Real.log n/B ≤ δ)]
  exact hB δ hδ hδ1
open Classical in
theorem xme (Q:Finset ℕ) (z:ℝ) (K:Finset ℕ) :
    (∑ x:Q→ Bool,if xah Q x∈K then
      xau (fun p:Q => z/p.val) x else 0) =
      ∑ n∈K,xbW Q z n:=by
  rw [xgn]
  have h:=xeZ Q (fun p:ℕ => z/p) (fun n => n∈K)
  convert! h using 1 <;> apply sum_congr rfl <;> intro n _ <;> split_ifs <;> rfl
theorem xgu (Q:Finset ℕ) (x:Q→ Bool) :
    xag Q x=xau (fun p:Q => (1/4:ℝ)/p.val) x:=by
  unfold xag
  congr 1
  funext p
  ring
theorem xdt (Q:Finset ℕ) (hQ : ∀ p∈Q,p.Prime) (x:Q→ Bool) :
    0 < xah Q x:=by
  rw [xdS]
  exact prod_pos (fun p hp => (hQ p (xdw Q x hp)).pos)
theorem xeJ (Q:Finset ℕ) (hQ : ∀ p∈Q,p.Prime)
    {q:ℕ} (hq:q ≠ 0) (hcut : ∀ p∈Q,q < p) (x:Q→ Bool) :
    (xah Q x).Coprime q:=by
  rw [xdS,Nat.coprime_prod_left_iff]
  intro p hp
  have hpQ:=xdw Q x hp
  apply (hQ p hpQ).coprime_iff_not_dvd.mpr
  intro hdiv
  exact (not_le_of_gt (hcut p hpQ)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hdiv)
end
section
open Finset
noncomputable def xcG {q:ℕ}
    (χ:DirichletCharacter ℂ q) (z Y:ℝ):ℂ:=
  ∑ n∈ Ioc 0 ⌊Y⌋₊,(xbd z n:ℂ)*χ (n:ZMod q)
namespace PI
def xaC:Prop:=
  ∀ z:ℝ,z=1/4∨z=1/2→
    ∀ C D:ℝ,0 < C→0≤D→∃ K:ℝ,0≤K∧
      ∀ Y:ℝ,3≤Y→∀ q:ℕ,∀ [NeZero q],
        (q:ℝ)≤(Real.log Y)^C→
        ∀ χ:DirichletCharacter ℂ q,χ ≠ 1→
          ‖xcG χ z Y‖ ≤ K*Y*(Real.log Y)^(-D)
end PI
end
section
open Finset ArithmeticFunction
noncomputable def characterTwist {q:ℕ} (χ:DirichletCharacter ℂ q)
    (f:ArithmeticFunction ℝ):ArithmeticFunction ℂ:=
⟨fun n => (f n:ℂ)*χ (n:ZMod q),by simp⟩
@[simp] theorem xeo {q:ℕ} (χ:DirichletCharacter ℂ q)
    (f:ArithmeticFunction ℝ) (n:ℕ) :
    characterTwist χ f n=(f n:ℂ)*χ (n:ZMod q):=rfl
theorem xhZ {q:ℕ} (χ:DirichletCharacter ℂ q)
    (f g:ArithmeticFunction ℝ) :
    characterTwist χ (f*g)=characterTwist χ f*characterTwist χ g:=by
  ext n
  simp only [xeo,mul_apply,Complex.ofReal_sum]
  rw [sum_mul]
  apply sum_congr rfl
  intro ab hab
  have hmul:ab.1*ab.2=n:=(Nat.mem_divisorsAntidiagonal.mp hab).1
  rw [← hmul,Nat.cast_mul,map_mul,Complex.ofReal_mul]
  ring
noncomputable def xdT {q:ℕ} (χ:DirichletCharacter ℂ q)
    (E:Finset ℕ) (z Y:ℝ):ℂ:=
  ∑ n∈ Ioc 0 ⌊Y⌋₊,(xaY E z n:ℂ)*χ (n:ZMod q)
noncomputable def xcX {q:ℕ} (χ:DirichletCharacter ℂ q)
    (E:Finset ℕ) (z:ℝ) (N V:ℕ):ℂ:=
  ∑ v∈ Ioc V N,(xaj E z v:ℂ)*χ (v:ZMod q) *
    xcG χ z ((N/v:ℕ):ℝ)
theorem xmX {q:ℕ} (χ:DirichletCharacter ℂ q)
    (E:Finset ℕ) (z Y:ℝ) (V:ℕ) (hV:V ≤ ⌊Y⌋₊) :
    xdT χ E z Y =
      (∑ v∈ Ioc 0 V,(xaj E z v:ℂ)*χ (v:ZMod q) *
        xcG χ z (Y/v)) +
      xcX χ E z ⌊Y⌋₊ V:=by
  have cR:=congrArg (characterTwist χ) (xhc E z)
  rw [xhZ,mul_comm] at cR
  change (∑ n∈ Ioc 0 ⌊Y⌋₊,characterTwist χ (xaY E z) n) = _
  rw [← cR,sum_Ioc_mul_eq_sum_sum,
    ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le V) hV,sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  congr 1
  · apply sum_congr rfl
    intro v _
    simp only [xeo,xcG,Nat.floor_div_natCast]
  · simp only [xcX,xcG,Nat.floor_natCast,
      xeo]
theorem xoz {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) {z:ℝ} (hz:0≤z) (hz1:z≤1) (N:ℕ) :
    ‖xcG χ z N‖ ≤ N:=by
  unfold xcG
  rw [Nat.floor_natCast]
  calc
    _ ≤ ∑ n∈ Ioc 0 N,‖(xbd z n:ℂ)*χ (n:ZMod q)‖:=norm_sum_le _ _
    _ ≤ ∑ _n∈ Ioc 0 N,(1:ℝ):=by
      apply sum_le_sum
      intro n _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc
        _≤(1:ℝ)*1:=mul_le_mul (squarefreeWeight_abs_le_one hz hz1 n)
          (χ.norm_le_one _) (norm_nonneg _) zero_le_one
        _ = _:=by ring
    _ = _:=by simp
theorem xhY {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (E:Finset ℕ) {z ε:ℝ}
    (hz:0≤z) (hz1:z≤1) (hε:0 ≤ ε) (N V:ℕ) (hV:0 < V) :
    ‖xcX χ E z N V‖ ≤
      ((N:ℝ)/(V:ℝ)^ε) *
        ∑ v∈ Ioc V N,|xaj E z v| / (v:ℝ)^(1 - ε):=by
  have hV' : (0:ℝ) < V:=by exact_mod_cast hV
  have av:=xfG (Ioc V N) (fun v:ℕ => (v:ℝ))
    (fun v => |xaj E z v|) hV' hε
    (fun v hv => by exact_mod_cast (mem_Ioc.mp hv).1.le)
    (fun _ _ => abs_nonneg _)
  calc
    _≤(N:ℝ) * ∑ v∈ Ioc V N,|xaj E z v| / (v:ℝ):=by
      unfold xcX
      rw [mul_sum]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro v hv
      have bj:(0:ℝ) < v:=by exact_mod_cast
        ((mem_Ioc.mp hv).1.trans_le' (Nat.zero_le V))
      have cj:((N/v:ℕ):ℝ)≤(N:ℝ)/v:=by
        apply (le_div_iff₀ bj).mpr
        exact_mod_cast Nat.div_mul_le_self N v
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc
        _ ≤ |xaj E z v| * ((N/v:ℕ):ℝ):=
          mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _))
            (xoz χ hz hz1 _) (norm_nonneg _) (abs_nonneg _)
        _ ≤ |xaj E z v| * ((N:ℝ)/v):=
          mul_le_mul_of_nonneg_left cj (abs_nonneg _)
        _ = _:=by ring
    _≤(N:ℝ)*((∑ v∈ Ioc V N,|xaj E z v| /
        (v:ℝ)^(1 - ε))/(V:ℝ)^ε):=
      mul_le_mul_of_nonneg_left av (Nat.cast_nonneg _)
    _ = _:=by ring
end
section
open Finset
theorem xoo {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (E:Finset ℕ) (z Y D:ℝ) (V:ℕ)
    {K:ℝ} (hK:0≤K) (hY:1 < Y) (hD:0≤D)
    (aa : ∀ v∈ Ioc 0 V,
      ‖xcG χ z (Y/v)‖ ≤
        K*(Y/v)*(Real.log (Y/v))^(-D))
    (hlog : ∀ v∈ Ioc 0 V,Real.log Y/2≤Real.log (Y/v)) :
    ‖∑ v∈ Ioc 0 V,(xaj E z v:ℂ)*χ (v:ZMod q) *
      xcG χ z (Y/v)‖ ≤
        K*Y*(Real.log Y/2)^(-D) *
          ∑ v∈ Ioc 0 V,|xaj E z v| / (v:ℝ):=by
  have aV:0 < Real.log Y/2:=div_pos (Real.log_pos hY) (by norm_num)
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro v hv
  have hpow:=Real.rpow_le_rpow_of_nonpos aV (hlog v hv) (neg_nonpos.mpr hD)
  have hv0:(0:ℝ) < v:=by exact_mod_cast (mem_Ioc.mp hv).1
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |xaj E z v| * (K*(Y/v)*(Real.log (Y/v))^(-D)):=
      mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _))
        (aa v hv) (norm_nonneg _) (abs_nonneg _)
    _ ≤ |xaj E z v| * (K*(Y/v)*(Real.log Y/2)^(-D)):=by
      gcongr
    _ = _:=by ring
theorem xmY
    (hSW:PI.xaC) {z:ℝ}
    (hz:z=1/4∨z=1/2) {C D:ℝ} (hC:0 < C) (hD:0≤D) :
    ∃ K:ℝ,0≤K∧∀ (E:Finset ℕ) (Y:ℝ) (V:ℕ),
      9≤Y→(V:ℝ)^2≤Y→∀ (q:ℕ) [NeZero q],
      (q:ℝ)≤(Real.log Y/2)^C→∀ χ:DirichletCharacter ℂ q,χ ≠ 1→
      ‖xdT χ E z Y‖ ≤
        K*Y*(Real.log Y/2)^(-D) *
          (∑ v∈ Ioc 0 V,|xaj E z v| / (v:ℝ)) +
        ‖xcX χ E z ⌊Y⌋₊ V‖:=by
  obtain ⟨K,hK,aa⟩ :=hSW z hz C D hC hD
  refine ⟨K,hK,fun E Y V hY hV q _ hq χ hχ => ?_⟩
  obtain ⟨hVN,aY⟩ :=xgZ hY hV
  have hY1:1 < Y:=by linarith
  have ag:=xoo χ E z Y D V hK hY1 hD
    (fun v hv => aa (Y/v) (aY v hv).1 q
      (hq.trans (Real.rpow_le_rpow (by positivity [Real.log_pos hY1])
        (aY v hv).2 hC.le)) χ hχ)
    (fun v hv => (aY v hv).2)
  rw [xmX χ E z Y V hVN]
  exact (norm_add_le _ _).trans (add_le_add ag (le_refl _))
end
section
open Finset Filter
open scoped Topology
theorem xns {Y:ℝ} {P:ℕ}
    (hY:0 < Y) (hL:16≤Real.log Y) (hP:0 < Real.log P) :
    1/(xbf Y:ℝ)^(1/Real.log P) ≤
      Real.exp (-(Real.log Y/(8*Real.log P))):=by
  obtain ⟨hV,_,cr⟩ :=xdV hY hL
  have hV0:(0:ℝ) < xbf Y:=by exact_mod_cast hV
  rw [Real.rpow_def_of_pos hV0,one_div,← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have h:=mul_le_mul_of_nonneg_right cr
    (show 0≤1/Real.log P by positivity)
  have hpos:0≤Real.log Y/(8*Real.log P):=by positivity
  have heq:(Real.log Y/4)*(1/Real.log P) =
      2*(Real.log Y/(8*Real.log P)):=by ring
  rw [heq] at h
  linarith
theorem xmW
    (hSW:PI.xaC)
    (hM:PI.xan) {z:ℝ}
    (hz:z=1/4∨z=1/2) {D:ℝ} (hD:0≤D) :
    ∃ K:ℝ,0≤K∧∀ (P:ℕ) (Y:ℝ),
      2≤P→1≤Real.log P→9≤Y→16≤Real.log Y→
      ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(Real.log Y/2)^(200:ℝ)→
      ∀ χ:DirichletCharacter ℂ q,χ ≠ 1→
      ‖xdT χ (Nat.primesLE P) z Y‖ ≤
        Y*K*((Real.log Y)^(-D)*(Real.log P)^(Real.exp 1+1) +
          (Real.log P)^(Real.exp 1)*Real.exp (-(Real.log Y/(8*Real.log P)))):=by
  obtain ⟨C,hC,aa⟩ :=xmY hSW hz (by norm_num:(0:ℝ) < 200) hD
  obtain ⟨A,hA,hmom⟩ :=xdX hM
  obtain ⟨A',hA',cB⟩ :=xdZ hM
  let K:=C*A*(2:ℝ)^D+A'
  have hz0:0≤z:=by rcases hz with rfl | rfl <;> norm_num
  have hzh:z≤1/2:=by rcases hz with rfl | rfl <;> norm_num
  have hK:0≤K:=by dsimp [K]; positivity
  refine ⟨K,hK,fun P Y hP aU hY hL q _ hq χ hχ => ?_⟩
  have hY0:0 < Y:=by linarith
  have hLP:0 < Real.log P:=by linarith
  have hLY:0 < Real.log Y:=by linarith
  obtain ⟨hV,hV2,_⟩ :=xdV hY0 hL
  have bS:=aa (Nat.primesLE P) Y (xbf Y) hY hV2 q hq χ hχ
  have habs:(∑ v∈ Ioc 0 (xbf Y),
      |xaj (Nat.primesLE P) z v| / (v:ℝ))≤A*(Real.log P)^(Real.exp 1):=by
    simpa using hmom P (Ioc 0 (xbf Y)) z 0 hP aU hz0 hzh
  have av : ‖xcX χ (Nat.primesLE P) z ⌊Y⌋₊ (xbf Y)‖ ≤
      Y*A' * (Real.log P)^(Real.exp 1)*Real.exp (-(Real.log Y/(8*Real.log P))):=by
    have ht:=xhY χ (Nat.primesLE P) hz0 (by linarith)
      (by positivity:0≤1/Real.log P) ⌊Y⌋₊ (xbf Y) hV
    calc
      _≤((⌊Y⌋₊ : ℝ)/(xbf Y:ℝ)^(1/Real.log P)) *
          (A' * (Real.log P)^(Real.exp 1)):=
        ht.trans (mul_le_mul_of_nonneg_left
          (cB P (Ioc (xbf Y) ⌊Y⌋₊) z hP aU hz0 hzh) (by positivity))
      _≤(Y/(xbf Y:ℝ)^(1/Real.log P)) *
          (A' * (Real.log P)^(Real.exp 1)):=by
        gcongr
        exact Nat.floor_le hY0.le
      _=Y*(A' * (Real.log P)^(Real.exp 1)) *
          (1/(xbf Y:ℝ)^(1/Real.log P)):=by ring
      _≤Y*(A' * (Real.log P)^(Real.exp 1)) *
          Real.exp (-(Real.log Y/(8*Real.log P))):=
        mul_le_mul_of_nonneg_left (xns hY0 hL hLP) (by positivity)
      _ = _:=by ring
  have ci:(Real.log Y/2)^(-D)=(2:ℝ)^D*(Real.log Y)^(-D):=by
    rw [Real.div_rpow hLY.le (by norm_num:(0:ℝ)≤2),Real.rpow_neg (by norm_num:(0:ℝ)≤2),div_inv_eq_mul]
    ring
  have bR:(Real.log P)^(Real.exp 1)≤(Real.log P)^(Real.exp 1+1):=
    Real.rpow_le_rpow_of_exponent_le aU (by linarith)
  have hK1:C*A*(2:ℝ)^D≤K:=by dsimp [K]; linarith
  have hK2:A' ≤ K:=by
    dsimp [K]
    have hpos:0≤C*A*(2:ℝ)^D:=by positivity
    linarith
  calc
    _≤C*Y*(Real.log Y/2)^(-D)*(A*(Real.log P)^(Real.exp 1)) +
        Y*A' * (Real.log P)^(Real.exp 1)*Real.exp (-(Real.log Y/(8*Real.log P))):=
      bS.trans (add_le_add (mul_le_mul_of_nonneg_left habs (by positivity)) av)
    _=Y*(C*A*(2:ℝ)^D)*(Real.log Y)^(-D)*(Real.log P)^(Real.exp 1) +
        Y*A' * (Real.log P)^(Real.exp 1)*Real.exp (-(Real.log Y/(8*Real.log P))):=by
      rw [ci]
      ring
    _≤Y*K*(Real.log Y)^(-D)*(Real.log P)^(Real.exp 1+1) +
        Y*K*(Real.log P)^(Real.exp 1)*Real.exp (-(Real.log Y/(8*Real.log P))):=by
      apply add_le_add
      · exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hK1 hY0.le) (by positivity)) bR (by positivity) (by positivity)
      · gcongr
    _ = _:=by ring
end
section
open Finset Filter
open scoped Topology
theorem xhw : ∀ᶠ B:ℕ in atTop,
    ∀ L:ℝ,(B:ℝ)^(89/100:ℝ)≤L→
      (B:ℝ)^(100:ℝ)≤(L/2)^(200:ℝ):=by
  have bp : ∀ᶠ B:ℕ in atTop,(2:ℝ)≤(B:ℝ)^(39/100:ℝ):=
    ((tendsto_rpow_atTop (by norm_num:(0:ℝ) < 39/100)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  filter_upwards [bp,eventually_gt_atTop 0] with B cV hB
  intro L hL
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hpow:(B:ℝ)^(1/2:ℝ)≤L/2:=by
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
theorem xlp
    (hSW:PI.xaC)
    (hM:PI.xan) {z D:ℝ}
    (hz:z=1/4∨z=1/2) (hD:0≤D) :
    ∃ K:ℝ,0≤K∧∀ᶠ B:ℕ in atTop,∀ Y:ℝ,
      (B:ℝ)^(89/100:ℝ)≤Real.log Y→9≤Y→
      ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ)→
      ∀ χ:DirichletCharacter ℂ q,χ ≠ 1→
      ‖xdT χ (Nat.primesLE (xae B)) z Y‖ ≤
        K*Y*(B:ℝ)^(-D):=by
  let E:ℝ:=2*(D+1)
  have hE:0≤E:=by dsimp [E]; linarith
  obtain ⟨K,hK,aa⟩ :=xmW hSW hM hz hE
  refine ⟨K,hK,?_⟩
  have hgap:D+(89/100:ℝ)*((2 - E) - 2 - (0:ℕ)) < 0:=by
    dsimp [E]
    norm_num
    linarith
  have hlim:=(xgB hgap).comp tendsto_natCast_atTop_atTop
  have ag : ∀ᶠ B:ℕ in atTop,
      (B:ℝ)^D*xck (2 - E) 0 B≤1:=
    hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1))
  have bp : ∀ᶠ B:ℕ in atTop,(16:ℝ)≤(B:ℝ)^(89/100:ℝ):=
    ((tendsto_rpow_atTop (by norm_num:(0:ℝ) < 89/100)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 16)
  have hP : ∀ᶠ B:ℕ in atTop,2≤xae B:=
    xcx.eventually (eventually_ge_atTop 2)
  have hlog : ∀ᶠ B:ℕ in atTop,1≤Real.log (xae B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xcx)).eventually
      (eventually_ge_atTop 1)
  filter_upwards [ag,bp,hP,hlog,xhw,
    eventually_gt_atTop 1] with B hs hl hp aU hmod hB
  intro Y hY hY9 q _ hq χ hχ
  have hB0:(0:ℝ) < B:=by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have henv:xck (2 - E) 0 B≤(B:ℝ)^(-D):=by
    rw [Real.rpow_neg hB0.le,← one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hB0 D)).mpr (by simpa [mul_comm] using hs)
  have bi:(Real.log Y)^(-E) *
      (Real.log (xae B))^(Real.exp 1+1) +
      (Real.log (xae B))^(Real.exp 1) *
        Real.exp (-(Real.log Y/(8*Real.log (xae B)))) ≤
      xck (2 - E) 0 B:=by
    have h:=xgC (H:=0) (z:=2 - E) hB
      (by dsimp [E]; linarith) hY
    simp only [Nat.cast_zero,sub_zero,Nat.reduceAdd,Nat.cast_one,add_zero] at h
    rw [show 2 - E - 2 = -E by ring] at h
    exact h
  calc
    _≤Y*K*((Real.log Y)^(-E) *
        (Real.log (xae B))^(Real.exp 1+1) +
        (Real.log (xae B))^(Real.exp 1) *
          Real.exp (-(Real.log Y/(8*Real.log (xae B))))):=
      aa (xae B) Y hp aU hY9 (hl.trans hY) q
        (hq.trans (hmod (Real.log Y) hY)) χ hχ
    _≤Y*K*xck (2 - E) 0 B:=
      mul_le_mul_of_nonneg_left bi (by positivity)
    _≤Y*K*(B:ℝ)^(-D):=mul_le_mul_of_nonneg_left henv (by positivity)
    _ = _:=by ring
end
section
open Finset
noncomputable def progressionSum {q:ℕ} (S:Finset ℕ) (w:ℕ→ℝ)
    (r:ZMod q):ℝ:=∑ n∈S,if (n:ZMod q)=r then w n else 0
open Classical in
theorem xmj {q:ℕ} [NeZero q]
    (S:Finset ℕ) (w:ℕ→ℝ) (r:(ZMod q)ˣ) :
    (q.totient:ℂ)*(progressionSum S w (r:ZMod q):ℂ) =
      ∑ χ:DirichletCharacter ℂ q,χ (r⁻¹:(ZMod q)ˣ) *
        ∑ n∈S,(w n:ℂ)*χ (n:ZMod q):=by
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
theorem xmk {q:ℕ} [NeZero q]
    (S:Finset ℕ) (w:ℕ→ℝ) (r:(ZMod q)ˣ) {E:ℝ} (hE:0≤E)
    (bO : ∀ n∈S,w n ≠ 0→ IsUnit (n:ZMod q))
    (aa : ∀ χ:DirichletCharacter ℂ q,χ ≠ 1→
      ‖∑ n∈S,(w n:ℂ)*χ (n:ZMod q)‖ ≤ E) :
    |progressionSum S w (r:ZMod q) - (∑ n∈S,w n)/(q.totient:ℝ)| ≤ E:=by
  have hφ:(0:ℝ) < q.totient:=by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q))
  have eB:(∑ n∈S,(w n:ℂ)*(1:DirichletCharacter ℂ q) (n:ZMod q)) =
      (∑ n∈S,w n:ℝ):=by
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro n hn
    by_cases hw:w n=0
    · simp [hw]
    · rw [MulChar.one_apply (bO n hn hw),mul_one]
  have hid:(q.totient:ℂ) *
      ((progressionSum S w (r:ZMod q):ℂ) - (∑ n∈S,w n:ℝ)/(q.totient:ℂ)) =
      ∑ χ∈(univ:Finset (DirichletCharacter ℂ q)).erase 1,
        χ (r⁻¹:(ZMod q)ˣ) * ∑ n∈S,(w n:ℂ)*χ (n:ZMod q):=by
    have hφ0:(q.totient:ℂ) ≠ 0:=by exact_mod_cast hφ.ne'
    rw [mul_sub,mul_div_cancel₀ _ hφ0,xmj]
    rw [← sum_erase_add _ _ (mem_univ (1:DirichletCharacter ℂ q)),eB,
      MulChar.one_apply_coe,one_mul,add_sub_cancel_right]
  have hsum : ‖∑ χ∈(univ:Finset (DirichletCharacter ℂ q)).erase 1,
      χ (r⁻¹:(ZMod q)ˣ) * ∑ n∈S,(w n:ℂ)*χ (n:ZMod q)‖ ≤
      (q.totient:ℝ)*E:=by
    calc
      _ ≤ ∑ χ∈(univ:Finset (DirichletCharacter ℂ q)).erase 1,
          ‖χ (r⁻¹:(ZMod q)ˣ) * ∑ n∈S,(w n:ℂ)*χ (n:ZMod q)‖:=norm_sum_le _ _
      _ ≤ ∑ _χ∈(univ:Finset (DirichletCharacter ℂ q)).erase 1,E:=by
        apply sum_le_sum
        intro χ hχ
        rw [norm_mul,χ.unit_norm_eq_one,one_mul]
        exact aa χ (ne_of_mem_erase hχ)
      _ ≤ ∑ _χ:DirichletCharacter ℂ q,E:=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => hE)
      _ = _:=by
        simp only [sum_const,card_univ,nsmul_eq_mul]
        rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  rw [← hid,norm_mul,Complex.norm_natCast] at hsum
  have heq : ‖(progressionSum S w (r:ZMod q):ℂ) - (∑ n∈S,w n:ℝ)/(q.totient:ℂ)‖ =
      |progressionSum S w (r:ZMod q) - (∑ n∈S,w n)/(q.totient:ℝ)|:=by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_div,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
  rw [heq] at hsum
  exact (mul_le_mul_iff_right₀ hφ).mp hsum
theorem xnm {P q n:ℕ} (hq:q ≠ 0) (hqP:q≤P)
    (z:ℝ) (hn:xaY (Nat.primesLE P) z n ≠ 0):n.Coprime q:=by
  have hn0:n ≠ 0:=by intro h; subst n; simp at hn
  have hd:Disjoint n.primeFactors (Nat.primesLE P):=by
    by_contra h
    simp [xaY,h] at hn
  by_contra h
  obtain ⟨p,hp,hpn,hpq⟩ :=Nat.Prime.not_coprime_iff_dvd.mp h
  exact disjoint_left.mp hd (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn0⟩)
    (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hpq).trans hqP,hp⟩)
end
section
open Finset Filter
open scoped Topology
noncomputable def xdu {q:ℕ} (r:ZMod q)
    (E:Finset ℕ) (z Y:ℝ):ℝ:=
  progressionSum (Ioc 0 ⌊Y⌋₊) (xaY E z) r
theorem xdy {B q:ℕ} (hB:1≤B)
    (hq:(q:ℝ)≤(B:ℝ)^(100:ℝ)):q≤xae B:=by
  have hB1:(1:ℝ)≤B:=by exact_mod_cast hB
  have hcut:(xae B:ℝ)=(B:ℝ)^(1000:ℝ):=by
    norm_num [xae]
  have hle:=hq.trans (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num:(100:ℝ)≤1000))
  rw [← hcut] at hle
  exact_mod_cast hle
theorem xni
    (hSW:PI.xaC)
    (hM:PI.xan) {z D:ℝ}
    (hz:z=1/4∨z=1/2) (hD:0≤D) :
    ∃ K:ℝ,0≤K∧∀ᶠ B:ℕ in atTop,∀ Y:ℝ,
      (B:ℝ)^(89/100:ℝ)≤Real.log Y→9≤Y→
      ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ)→
      ∀ r:(ZMod q)ˣ,
      |xdu (r:ZMod q) (Nat.primesLE (xae B)) z Y -
        xbH (Nat.primesLE (xae B)) z Y/q.totient| ≤
        K*Y*(B:ℝ)^(-D):=by
  obtain ⟨K,hK,aa⟩ :=xlp hSW hM hz hD
  refine ⟨K,hK,?_⟩
  filter_upwards [aa,eventually_ge_atTop 1] with B ah hB
  intro Y hY hY9 q _ hq r
  have hqP:=xdy hB hq
  exact xmk (Ioc 0 ⌊Y⌋₊)
    (xaY (Nat.primesLE (xae B)) z) r (by positivity)
    (fun n _ hn => (ZMod.isUnit_iff_coprime n q).mpr
      (xnm (NeZero.ne q) hqP z hn))
    (fun χ hχ => ah Y hY hY9 q hq χ hχ)
theorem xnj
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan) {z D:ℝ}
    (hz:z=1/4∨z=1/2) (hD:0≤D) :
    ∃ c:ℕ→ℝ,c 0=xaS z∧0 < c 0∧
      ∃ H:ℕ,∃ K:ℝ,0≤K∧∀ᶠ B:ℕ in atTop,∀ Y:ℝ,
        (B:ℝ)^(89/100:ℝ)≤Real.log Y→9≤Y→
        ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ)→
        ∀ r:(ZMod q)ˣ,
        |xdu (r:ZMod q) (Nat.primesLE (xae B)) z Y -
          (Y * ∑ ν∈range (H+1),
            xbj c (Nat.primesLE (xae B)) z ν *
              (Real.log Y)^(z - 1 - ν))/q.totient| ≤
          K*Y*(B:ℝ)^(-D):=by
  obtain ⟨c,hc0,au,H,K,hK,aa⟩ :=xlo hSD hM hz D
  obtain ⟨K',hK',hres⟩ :=xni hSW hM hz hD
  refine ⟨c,hc0,au,H,K+K',add_nonneg hK hK',?_⟩
  filter_upwards [aa,hres] with B ah eL
  intro Y hY hY9 q _ hq r
  have hφ:(1:ℝ)≤q.totient:=by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q))
  have hφ0:(0:ℝ) < q.totient:=by linarith
  have hu:=ah Y hY hY9
  have hr:=eL Y hY hY9 q hq r
  let T:=Y * ∑ ν∈range (H+1),
    xbj c (Nat.primesLE (xae B)) z ν*(Real.log Y)^(z - 1 - ν)
  have hdiv : |xbH (Nat.primesLE (xae B)) z Y/q.totient -
      T/q.totient| ≤ K*Y*(B:ℝ)^(-D):=by
    rw [← sub_div,abs_div,abs_of_pos hφ0]
    exact (div_le_self (abs_nonneg _) hφ).trans hu
  calc
    _ ≤ |xdu (r:ZMod q) (Nat.primesLE (xae B)) z Y -
        xbH (Nat.primesLE (xae B)) z Y/q.totient| +
        |xbH (Nat.primesLE (xae B)) z Y/q.totient -
          T/q.totient|:=abs_sub_le _ _ _
    _≤K' * Y*(B:ℝ)^(-D)+K*Y*(B:ℝ)^(-D):=add_le_add hr hdiv
    _ = _:=by ring
end
section
open Filter Finset
open scoped Topology
noncomputable def xct {q:ℕ} (r:ZMod q)
    (E:Finset ℕ) (z:ℝ) (n:ℕ):ℝ:=
  if (n:ZMod q)=r then xaY E z n else 0
theorem xjb {q:ℕ} (r:ZMod q)
    (E:Finset ℕ) (z t:ℝ) :
    xaV (xct r E z) t=xdu r E z t:=by
  unfold xaV xdu progressionSum xct
  rw [← Ioc_insert_left (Nat.zero_le ⌊t⌋₊),sum_insert left_notMem_Ioc]
  simp
theorem xnu
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan) {z D:ℝ}
    (hz:z=1/4∨z=1/2) (hD:0≤D) :
    ∃ c:ℕ→ℝ,c 0=xaS z∧0 < c 0∧
      ∃ H:ℕ,∃ K:ℝ,0≤K∧∀ᶠ B:ℕ in atTop,∀ a b:ℝ,
        9≤a→ a≤b→(B:ℝ)^(89/100:ℝ)≤Real.log a→
        ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ)→
        ∀ r:(ZMod q)ˣ,
        |(∑ n∈ Ioc ⌊a⌋₊ ⌊b⌋₊,
            xct (r:ZMod q) (Nat.primesLE (xae B)) z n/(n:ℝ)) -
          (∫ t in a..b,xcg c (Nat.primesLE (xae B)) z H
            (Real.log t)/t)/q.totient| ≤
          K*(B:ℝ)^(-D)*(2+Real.log (b/a)):=by
  obtain ⟨c,hc0,au,H,K,hK,aa⟩ :=xnj hSD hSW hM hz hD
  refine ⟨c,hc0,au,H,K,hK,?_⟩
  filter_upwards [aa] with B hB
  intro a b ha hab hlog q _ hq r
  have ha0:0 < a:=by linarith
  let E:=Nat.primesLE (xae B)
  let F:=fun t:ℝ => (t * ∑ j∈range (H+1),
    xbj c E z j*(Real.log t)^(z - 1 - j))/(q.totient:ℝ)
  let M:=fun t:ℝ => xcg c E z H (Real.log t)/(q.totient:ℝ)
  have hd (t:ℝ) (ht:t∈Set.Icc a b):HasDerivAt F (M t) t:=
    (xjX c E z H (by linarith [ht.1])).div_const _
  have hFc:ContinuousOn F (Set.Icc a b):=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hMc:ContinuousOn M (Set.Icc a b):=by
    intro t ht
    have ht1:1 < t:=by linarith [ht.1]
    exact (((xgA c E z H (Real.log_pos ht1)).comp
      (Real.continuousAt_log (by linarith:t ≠ 0))).div_const _).continuousWithinAt
  have herr : ∀ t∈Set.Icc a b,
      |xaV (xct (r:ZMod q) E z) t - F t| ≤
        (K*(B:ℝ)^(-D))*t:=by
    intro t ht
    have ee:(B:ℝ)^(89/100:ℝ)≤Real.log t:=
      hlog.trans (Real.log_le_log ha0 ht.1)
    simpa only [xjb,F,E,mul_assoc,mul_left_comm,mul_comm] using
      hB t ee (ha.trans ht.1) q hq r
  have h:=xjV (xct (r:ZMod q) E z) F ha0 hab hFc herr
  rw [← xjW F M ha0 hab hd hMc] at h
  have hint:(∫ t in a..b,M t/t) =
      (∫ t in a..b,xcg c E z H (Real.log t)/t)/q.totient:=by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [M]
    ring
  rw [hint] at h
  exact h
end
section
open Filter Finset
open scoped Topology
open Classical in
theorem xoS {q:ℕ} (S:Finset ℕ) (r:ZMod q)
    (E:Finset ℕ) (z:ℝ) :
    (∑ n∈S.filter (fun (n:ℕ) => (n:ZMod q)=r),xaY E z n/(n:ℝ)) =
      ∑ n∈S,xct r E z n/(n:ℝ):=by
  rw [sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases h:(n:ZMod q)=r <;> simp [xct,h]
open Classical in
theorem xlU
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan) {z D:ℝ}
    (hz:z=1/4∨z=1/2) (hD:0≤D) :
    ∃ c:ℕ→ℝ,c 0=xaS z∧0 < c 0∧
      ∃ H:ℕ,∃ K:ℝ,0≤K∧∀ᶠ B:ℕ in atTop,∀ a b:ℝ,
        9≤a→ a≤b→ b≤xbs B→
        (B:ℝ)^(89/100:ℝ)≤Real.log a→
        ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ)→
        ∀ r:(ZMod q)ˣ,
        |(∑ n∈(Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun (n:ℕ) => (n:ZMod q)=(r:ZMod q)),
            xbW (xab B) z n) -
          xaH (xab B) z *
            (∫ t in a..b,xcg c (Nat.primesLE (xae B)) z H
              (Real.log t)/t)/q.totient| ≤
          z^2/(xae B:ℝ) +
            K*(B:ℝ)^(-D)*(2+Real.log (b/a)):=by
  obtain ⟨c,hc0,au,H,K,hK,cz⟩ :=xnu hSD hSW hM hz hD
  have hz0:0≤z:=by rcases hz with rfl | rfl <;> norm_num
  have hz1:z≤1:=by rcases hz with rfl | rfl <;> norm_num
  refine ⟨c,hc0,au,H,K,hK,?_⟩
  filter_upwards [cz,eventually_gt_atTop 0] with B hB hB0
  intro a b ha hab hb hlog q _ hq r
  have hb0:0≤b:=by linarith
  have hcut:xae B ≠ 0:=pow_ne_zero 1000 (Nat.ne_of_gt hB0)
  have bb:=xlR (U:=xbs B) hcut hz0 hz1
    ((Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun n => (n:ZMod q)=(r:ZMod q))) (fun n hn =>
      ((by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hn).1).2:(n:ℝ) ≤ ⌊b⌋₊).trans
        (Nat.floor_le hb0)).trans hb)
  rw [xoS] at bb
  have hQ:=xgm (xab B) (xaW B) hz0 hz1
  have cG : |xaH (xab B) z *
      ((∑ n∈ Ioc ⌊a⌋₊ ⌊b⌋₊,
          xct (r:ZMod q) (Nat.primesLE (xae B)) z n/(n:ℝ)) -
        (∫ t in a..b,xcg c (Nat.primesLE (xae B)) z H
          (Real.log t)/t)/q.totient)| ≤
      K*(B:ℝ)^(-D)*(2+Real.log (b/a)):=by
    rw [abs_mul,abs_of_nonneg hQ.1]
    simpa only [one_mul] using mul_le_mul hQ.2 (hB a b ha hab hlog q hq r)
      (abs_nonneg _) (by norm_num:(0:ℝ)≤1)
  calc
    _ = |((∑ n∈(Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun (n:ℕ) => (n:ZMod q)=(r:ZMod q)),
          xbW (xab B) z n) - xaH (xab B) z *
            ∑ n∈ Ioc ⌊a⌋₊ ⌊b⌋₊,
              xct (r:ZMod q) (Nat.primesLE (xae B)) z n/(n:ℝ)) +
        xaH (xab B) z *
          ((∑ n∈ Ioc ⌊a⌋₊ ⌊b⌋₊,
              xct (r:ZMod q) (Nat.primesLE (xae B)) z n/(n:ℝ)) -
            (∫ t in a..b,xcg c (Nat.primesLE (xae B)) z H
              (Real.log t)/t)/q.totient)|:=by congr 1; ring
    _ ≤ _:=(abs_add_le _ _).trans (add_le_add bb cG)
end
section
open Filter Finset
open scoped Topology
open Classical in
theorem xlW
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan) {z:ℝ}
    (hz:z=1/4∨z=1/2) {D:ℝ} (hD:0≤D) :
    ∃ c:ℕ→ℝ,c 0=xaS z∧0 < c 0∧
      ∃ H:ℕ,∃ K:ℝ,0≤K∧∀ᶠ B:ℕ in atTop,∀ a b:ℝ,
        0 < a→ a≤b→ b≤4→
        9≤Real.exp (B*a)→(B:ℝ)^(89/100:ℝ)≤B*a→
        ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ)→
        ∀ r:(ZMod q)ˣ,
        |(∑ n∈(Ioc ⌊Real.exp (B*a)⌋₊ ⌊Real.exp (B*b)⌋₊).filter (fun (n:ℕ) => (n:ZMod q)=(r:ZMod q)),
            xbW (xab B) z n) -
          (∫ s in a..b,xaP c z H B s)/q.totient| ≤
          z^2/(xae B:ℝ)+K*(B:ℝ)^(-D)*(2+B*(b - a)):=by
  obtain ⟨c,hc0,au,H,K,hK,aa⟩ :=xlU hSD hSW hM hz hD
  refine ⟨c,hc0,au,H,K,hK,?_⟩
  filter_upwards [aa,eventually_gt_atTop 0] with B hB hB0
  intro a b ha hab hb aY aq q _ hq r
  have aF:(0:ℝ) < B:=by exact_mod_cast hB0
  have hexp:Real.exp (B*a)≤Real.exp (B*b):=Real.exp_le_exp.mpr (by nlinarith)
  have ap:Real.exp (B*b)≤xbs B:=by
    apply Real.exp_le_exp.mpr
    nlinarith
  have h:=hB (Real.exp (B*a)) (Real.exp (B*b)) aY hexp ap
    (by simpa only [Real.log_exp] using aq) q hq r
  rw [← xnR c z H B hB0 ha hab] at h
  have hlog:Real.log (Real.exp (B*b)/Real.exp (B*a))=B*(b - a):=by
    rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
    ring
  simpa only [hlog] using h
open Classical in
theorem xlV
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan) {z:ℝ}
    (hz:z=1/4∨z=1/2) :
    ∃ c:ℕ→ℝ,c 0=xaS z∧0 < c 0∧
      ∃ H:ℕ,∃ C:ℝ,0 < C∧∀ᶠ B:ℕ in atTop,∀ a b:ℝ,
        (B:ℝ)^(-(1/10:ℝ))≤a→ a≤b→ b≤16/5→
        ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ)→
        ∀ r:(ZMod q)ˣ,
        |(∑ n∈(Ioc ⌊Real.exp (B*a)⌋₊ ⌊Real.exp (B*b)⌋₊).filter (fun (n:ℕ) => (n:ZMod q)=(r:ZMod q)),
            xbW (xab B) z n) -
          (∫ s in a..b,xaP c z H B s)/q.totient| ≤ C*(B:ℝ)^(-(80:ℝ)):=by
  obtain ⟨c,hc0,au,H,K,hK,aa⟩ :=xlW hSD hSW hM hz (by norm_num:(0:ℝ)≤81)
  refine ⟨c,hc0,au,H,1+6*K,by positivity,?_⟩
  have bp : ∀ᶠ B:ℕ in atTop,(9:ℝ)≤(B:ℝ)^(9/10:ℝ):=
    ((tendsto_rpow_atTop (by norm_num:(0:ℝ) < 9/10)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 9)
  filter_upwards [aa,bp,eventually_ge_atTop 1] with B hB cV hB1
  intro a b ha hab hb q _ hq r
  have aF:(1:ℝ)≤B:=by exact_mod_cast hB1
  have hB0:(0:ℝ) < B:=by linarith
  obtain ⟨ha0,aY,aq⟩ :=xhu hB1 ha cV
  have h:=hB a b ha0 hab (by linarith) aY aq q hq r
  have hzsq:z^2≤1:=by rcases hz with rfl | rfl <;> norm_num
  have av:z^2/(xae B:ℝ)≤(B:ℝ)^(-(80:ℝ)):=by
    calc
      _≤1/(xae B:ℝ):=
        div_le_div_of_nonneg_right hzsq (by positivity)
      _=(B:ℝ)^(-(1000:ℝ)):=by
        rw [Real.rpow_neg hB0.le]
        norm_num [xae]
      _ ≤ _:=Real.rpow_le_rpow_of_exponent_le aF (by norm_num)
  have hlen:2+(B:ℝ)*(b - a)≤6*B:=by nlinarith
  have eu:K*(B:ℝ)^(-(81:ℝ))*(2+(B:ℝ)*(b - a)) ≤
      6*K*(B:ℝ)^(-(80:ℝ)):=by
    calc
      _≤K*(B:ℝ)^(-(81:ℝ))*(6*B):=
        mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = _:=by
        have heq:(B:ℝ)^(-(81:ℝ))*B=(B:ℝ)^(-(80:ℝ)):=by
          rw [show (-(80:ℝ)) = -81+1 by norm_num,Real.rpow_add hB0,Real.rpow_one]
        nlinarith [heq]
  calc
    _≤z^2/(xae B:ℝ) +
        K*(B:ℝ)^(-(81:ℝ))*(2+B*(b - a)):=h
    _≤(B:ℝ)^(-(80:ℝ))+6*K*(B:ℝ)^(-(80:ℝ)):=add_le_add av eu
    _ = _:=by ring
end
section
open Filter Finset
open scoped Topology
open Classical in
theorem xgo
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan) {z:ℝ}
    (hz:z=1/4∨z=1/2) :
    ∃ c:ℕ→ℝ,c 0=xaS z∧0 < c 0∧
      ∃ H:ℕ,∃ C:ℝ,0 < C∧∀ᶠ B:ℕ in atTop,∀ a b:ℝ,
        (B:ℝ)^(-(1/10:ℝ))≤a→ a≤b→ b≤16/5→
        ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ)→
        ∀ r:(ZMod q)ˣ,
        |(∑ x:xab B→ Bool,
          if Real.log (xah (xab B) x)/B∈Set.Ioc a b∧
              (xah (xab B) x:ZMod q)=r then
            xau (fun p:xab B => z/p.val) x else 0) -
          (∫ s in a..b,xaP c z H B s)/q.totient| ≤
          C*(B:ℝ)^(-(80:ℝ)):=by
  obtain ⟨c,hc,au,H,C,hC,aa⟩ :=xlV hSD hSW hM hz
  refine ⟨c,hc,au,H,C,hC,?_⟩
  filter_upwards [aa,eventually_gt_atTop 0] with B ah hB
  intro a b ha hab hb q _ hq r
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  let K:=(Ioc ⌊Real.exp (B*a)⌋₊ ⌊Real.exp (B*b)⌋₊).filter
    (fun (n:ℕ) => (n:ZMod q)=(r:ZMod q))
  have cg (x:xab B→ Bool) :
      (Real.log (xah (xab B) x)/B∈Set.Ioc a b∧
        (xah (xab B) x:ZMod q)=r)↔
      xah (xab B) x∈K:=by
    have bT:(0:ℝ) < xah (xab B) x:=by
      exact_mod_cast xdt (xab B) (xaW B) x
    simp only [K,mem_filter,mem_Ioc,Set.mem_Ioc]
    rw [Nat.floor_lt (by positivity:0≤Real.exp (B*a)),Nat.le_floor_iff (by positivity:0≤Real.exp (B*b))]
    rw [lt_div_iff₀ hB0,div_le_iff₀ hB0]
    rw [Real.lt_log_iff_exp_lt bT,Real.log_le_iff_le_exp bT]
    ring_nf
  have hsum:(∑ x:xab B→ Bool,
      if Real.log (xah (xab B) x)/B∈Set.Ioc a b∧
          (xah (xab B) x:ZMod q)=r then
        xau (fun p:xab B => z/p.val) x else 0) =
        ∑ n∈K,xbW (xab B) z n:=by
    simp_rw [cg]
    exact xme (xab B) z K
  rw [hsum]
  exact ah a b ha hab hb q hq r
open Classical in
theorem xgw
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan) :
    ∃ c:ℕ→ℝ,c 0=xaS (1/4)∧0 < c 0∧
      ∃ H:ℕ,∃ C:ℝ,0 < C∧∀ᶠ B:ℕ in atTop,∀ a b:ℝ,
        (B:ℝ)^(-(1/10:ℝ))≤a→ a≤b→ b≤16/5→
        ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ)→
        ∀ r:(ZMod q)ˣ,
        |(∑ x:xab B→ Bool,
          if Real.log (xah (xab B) x)/B∈Set.Ioc a b∧
              (xah (xab B) x:ZMod q)=r then
            xag (xab B) x else 0) -
          (∫ s in a..b,xaP c (1/4) H B s)/q.totient| ≤
          C*(B:ℝ)^(-(80:ℝ)):=by
  have h:=xgo hSD hSW hM
    (Or.inl rfl:(1/4:ℝ)=1/4∨(1/4:ℝ)=1/2)
  simpa only [xgu] using h
end
section
open Finset
open Classical in
noncomputable def xaA {D:Type*} (B q:ℕ) (lower upper:D→ℝ)
    (n:ℕ):Option (D × (ZMod q)ˣ):=
  if hn:n.Coprime q then
    if hi : ∃ d,Real.log n/B∈Set.Ioc (lower d) (upper d) then
      some (hi.choose,ZMod.unitOfCoprime n hn)
    else none
  else none
open Classical in
theorem xco {D:Type*} (B q:ℕ) (lower upper:D→ℝ)
    (ai : ∀ d e s,s∈Set.Ioc (lower d) (upper d)→
      s∈Set.Ioc (lower e) (upper e)→ d=e)
    (n:ℕ) (d:D) (r:(ZMod q)ˣ) :
    xaA B q lower upper n=some (d,r)↔
      Real.log n/B∈Set.Ioc (lower d) (upper d)∧(n:ZMod q)=r:=by
  unfold xaA
  by_cases hn:n.Coprime q
  · rw [dif_pos hn]
    by_cases hi : ∃ e,Real.log n/B∈Set.Ioc (lower e) (upper e)
    · rw [dif_pos hi,Option.some.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨hd,hr⟩
        subst d
        exact ⟨hi.choose_spec,by rw [← hr]; rfl⟩
      · rintro ⟨hd,hr⟩
        exact ⟨ai hi.choose d _ hi.choose_spec hd,Units.ext hr⟩
    · rw [dif_neg hi]
      simp only [reduceCtorEq,false_iff,not_and]
      exact fun hd => False.elim (hi ⟨d,hd⟩)
  · rw [dif_neg hn]
    simp only [reduceCtorEq,false_iff,not_and]
    intro _ hr
    have hu:IsUnit (n:ZMod q):=hr ▸ r.isUnit
    exact hn ((ZMod.isUnit_iff_coprime n q).mp hu)
theorem xfK {B c n q:ℕ} (hc:0 < c) (hn:0 < n)
    (u r:(ZMod q)ˣ) (hu:(c:ZMod q)=u) (a b θ:ℝ) :
    (θ < Real.log n/B∧
      Real.log (c*n:ℕ)/B∈Set.Ioc a b∧((c*n:ℕ):ZMod q)=(r:ZMod q))↔
    (Real.log n/B∈Set.Ioc (max θ (a - Real.log c/B)) (b - Real.log c/B)∧
      (n:ZMod q)=(u⁻¹*r:(ZMod q)ˣ)):=by
  have hc0:(0:ℝ) < c:=by exact_mod_cast hc
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn
  have hlog:Real.log (c*n:ℕ)/B=Real.log c/B+Real.log n/B:=by
    rw [Nat.cast_mul,Real.log_mul hc0.ne' hn0.ne',add_div]
  have hmod:((c*n:ℕ):ZMod q)=r↔(n:ZMod q)=(u⁻¹*r:(ZMod q)ˣ):=by
    rw [Nat.cast_mul,hu]
    constructor
    · intro h
      have h':=congrArg (fun t:ZMod q => (u⁻¹:(ZMod q)ˣ)*t) h
      simpa [mul_assoc] using h'
    · intro h
      rw [h]
      simp [← Units.val_mul]
  rw [hlog,hmod]
  simp only [Set.mem_Ioc,max_lt_iff]
  constructor
  · rintro ⟨hθ,hab,hr⟩
    exact ⟨⟨⟨hθ,by linarith [hab.1]⟩,by linarith [hab.2]⟩,hr⟩
  · rintro ⟨⟨⟨hθ,ha⟩,hb⟩,hr⟩
    exact ⟨hθ,⟨by linarith,by linarith⟩,hr⟩
theorem xmh {B c n q:ℕ} (hc:0 < c) (hn:0 < n)
    (u r:(ZMod q)ˣ) (hu:(c:ZMod q)=u) (a b:ℝ) :
    (Real.log (c*n:ℕ)/B∈Set.Ioc a b∧((c*n:ℕ):ZMod q)=(r:ZMod q))↔
    (Real.log n/B∈Set.Ioc (a - Real.log c/B) (b - Real.log c/B)∧
      (n:ZMod q)=(u⁻¹*r:(ZMod q)ˣ)):=by
  let θ:=min (a - Real.log c/B) 0 - 1
  have hθ:θ < Real.log n/B:=by
    have ht:0≤Real.log n/(B:ℝ):=
      div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg B)
    dsimp [θ]
    linarith [min_le_right (a - Real.log c/B) 0]
  have hm:max θ (a - Real.log c/B)=a - Real.log c/B:=by
    apply max_eq_right
    dsimp [θ]
    linarith [min_le_left (a - Real.log c/B) 0]
  have h:=xfK (B:=B) hc hn u r hu a b θ
  simpa only [hθ,true_and,hm] using h
end
section
open Filter Finset
open scoped Topology
def xcp (Q:Finset ℕ) (B:ℕ) (θ:ℝ) (x:Q→ Bool):Prop:=
  Real.log (xah Q x)/B ≤ θ
open Classical in
noncomputable def xbm (f:ℝ→ℝ) (θ a b t:ℝ):ℝ:=
  if max θ (a - t)≤b - t then ∫ s in max θ (a - t)..b - t,f s else 0
open Classical in
theorem xfJ {D:Type*} [DecidableEq D]
    (Q:Finset ℕ) (hQ : ∀ p∈Q,p.Prime) (B q:ℕ) (lower upper:D→ℝ)
    (ai : ∀ d e s,s∈Set.Ioc (lower d) (upper d)→
      s∈Set.Ioc (lower e) (upper e)→ d=e)
    (θ:ℝ) (c:Q→ Bool) (u r:(ZMod q)ˣ)
    (hu:(xah Q c:ZMod q)=u) (d:D) :
    xbn (xag Q)
      (xal Q (xaA B q lower upper)) (xcp Q B θ) c (d,r) =
      ∑ e:Q→ Bool,
        if Real.log (xah Q e)/B∈
            Set.Ioc (max θ (lower d - Real.log (xah Q c)/B))
              (upper d - Real.log (xah Q c)/B)∧
          (xah Q e:ZMod q)=(u⁻¹*r:(ZMod q)ˣ) then
          xag Q e else 0:=by
  rw [xdq]
  apply sum_congr rfl
  intro e _
  have hiff:(¬xcp Q B θ e∧
      xal Q (xaA B q lower upper) c e=some (d,r))↔
      (Real.log (xah Q e)/B∈
        Set.Ioc (max θ (lower d - Real.log (xah Q c)/B))
          (upper d - Real.log (xah Q c)/B)∧
        (xah Q e:ZMod q)=(u⁻¹*r:(ZMod q)ˣ)):=by
    dsimp only [xcp,xal]
    rw [not_le,xco B q lower upper ai]
    exact xfK (xdt Q hQ c)
      (xdt Q hQ e) u r hu (lower d) (upper d) θ
  simp only [hiff]
open Classical in
theorem xkc
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan) :
    ∃ v:ℕ→ℝ,v 0=xaS (1/4)∧0 < v 0∧
      ∃ H:ℕ,∃ C:ℝ,0 < C∧∀ᶠ B:ℕ in atTop,
        ∀ (D:Type*) [DecidableEq D],∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ)→
        ∀ lower upper:D→ℝ,
        (∀ d e s,s∈Set.Ioc (lower d) (upper d)→ s∈Set.Ioc (lower e) (upper e)→ d=e)→
        (∀ d,upper d≤16/5)→∀ c:xab B→ Bool,∀ d:D,∀ r:(ZMod q)ˣ,
        |xbn (xag (xab B))
            (xal (xab B) (xaA B q lower upper))
            (xcp (xab B) B ((B:ℝ)^(-(1/10:ℝ)))) c (d,r) -
          xbm (xaP v (1/4) H B)
            ((B:ℝ)^(-(1/10:ℝ))) (lower d) (upper d)
            (Real.log (xah (xab B) c)/B)/q.totient| ≤
          C*(B:ℝ)^(-(80:ℝ)):=by
  obtain ⟨v,hv,bj,H,C,hC,aa⟩ :=xgw hSD hSW hM
  refine ⟨v,hv,bj,H,C,hC,?_⟩
  filter_upwards [aa,eventually_ge_atTop 1] with B ah hB
  intro D _ q _ hq lower upper ai ap c d r
  have hqP:=xdy hB hq
  have hcut : ∀ p∈xab B,q < p:=by
    intro p hp
    have hP:xae B < p:=by exact_mod_cast (mem_filter.mp hp).2
    exact hqP.trans_lt hP
  let u:=ZMod.unitOfCoprime (xah (xab B) c)
    (xeJ (xab B) (xaW B) (NeZero.ne q) hcut c)
  rw [xfJ (xab B) (xaW B) B q lower upper
    ai _ c u r rfl d]
  let t:=Real.log (xah (xab B) c)/(B:ℝ)
  have ht:0≤t:=div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  let a:=max ((B:ℝ)^(-(1/10:ℝ))) (lower d - t)
  let b:=upper d - t
  by_cases hab:a≤b
  · have ha:(B:ℝ)^(-(1/10:ℝ))≤a:=le_max_left _ _
    have hb:b≤16/5:=by dsimp [b]; linarith [ap d]
    have hh:=ah a b ha hab hb q hq (u⁻¹*r)
    simpa only [xbm,t,a,b,if_pos hab] using hh
  · have bJ : ∀ e:xab B→ Bool,
        ¬(Real.log (xah (xab B) e)/B∈Set.Ioc a b∧
          (xah (xab B) e:ZMod q)=(u⁻¹*r:(ZMod q)ˣ)):=by
      rintro e ⟨he,_⟩
      exact hab (le_trans he.1.le he.2)
    have hsum:(∑ e:xab B→ Bool,
        if Real.log (xah (xab B) e)/B∈Set.Ioc a b∧
          (xah (xab B) e:ZMod q)=(u⁻¹*r:(ZMod q)ˣ)
        then xag (xab B) e else 0)=0:=by
      apply sum_eq_zero
      intro e _
      exact if_neg (bJ e)
    change |(∑ e:xab B→ Bool,
        if Real.log (xah (xab B) e)/B∈Set.Ioc a b∧
          (xah (xab B) e:ZMod q)=(u⁻¹*r:(ZMod q)ˣ)
        then xag (xab B) e else 0) - _| ≤ _
    have bE:xbm (xaP v (1/4) H B)
        ((B:ℝ)^(-(1/10:ℝ))) (lower d) (upper d)
        (Real.log (xah (xab B) c)/B)=0:=by
      change (if a≤b then _ else 0)=0
      exact if_neg hab
    rw [hsum,bE]
    simp only [zero_div,sub_self,abs_zero]
    positivity
end
section
open Filter Finset
open scoped Topology
open Classical in
theorem xkd
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan) :
    ∃ v:ℕ→ℝ,v 0=xaS (1/4)∧0 < v 0∧
      ∃ H:ℕ,∃ C:ℝ,0 < C∧∀ᶠ B:ℕ in atTop,
        ∀ (D:Type*) [DecidableEq D],∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ)→
        ∀ θ:ℝ,(B:ℝ)^(-(1/10:ℝ)) ≤ θ→
        ∀ lower upper:D→ℝ,
        (∀ d e s,s∈Set.Ioc (lower d) (upper d)→ s∈Set.Ioc (lower e) (upper e)→ d=e)→
        (∀ d,upper d≤16/5)→∀ c:xab B→ Bool,∀ d:D,∀ r:(ZMod q)ˣ,
        |xbn (xag (xab B))
            (xal (xab B) (xaA B q lower upper))
            (xcp (xab B) B θ) c (d,r) -
          xbm (xaP v (1/4) H B)
            θ (lower d) (upper d)
            (Real.log (xah (xab B) c)/B)/q.totient| ≤
          C*(B:ℝ)^(-(80:ℝ)):=by
  obtain ⟨v,hv,bj,H,C,hC,aa⟩ :=xgw hSD hSW hM
  refine ⟨v,hv,bj,H,C,hC,?_⟩
  filter_upwards [aa,eventually_ge_atTop 1] with B ah hB
  intro D _ q _ hq θ hθ lower upper ai ap c d r
  have hqP:=xdy hB hq
  have hcut : ∀ p∈xab B,q < p:=by
    intro p hp
    have hP:xae B < p:=by exact_mod_cast (mem_filter.mp hp).2
    exact hqP.trans_lt hP
  let u:=ZMod.unitOfCoprime (xah (xab B) c)
    (xeJ (xab B) (xaW B) (NeZero.ne q) hcut c)
  rw [xfJ (xab B) (xaW B) B q lower upper
    ai _ c u r rfl d]
  let t:=Real.log (xah (xab B) c)/(B:ℝ)
  have ht:0≤t:=div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  let a:=max θ (lower d - t)
  let b:=upper d - t
  by_cases hab:a≤b
  · have ha:(B:ℝ)^(-(1/10:ℝ))≤a:=hθ.trans (le_max_left _ _)
    have hb:b≤16/5:=by dsimp [b]; linarith [ap d]
    have hh:=ah a b ha hab hb q hq (u⁻¹*r)
    simpa only [xbm,t,a,b,if_pos hab] using hh
  · have bJ : ∀ e:xab B→ Bool,
        ¬(Real.log (xah (xab B) e)/B∈Set.Ioc a b∧
          (xah (xab B) e:ZMod q)=(u⁻¹*r:(ZMod q)ˣ)):=by
      rintro e ⟨he,_⟩
      exact hab (le_trans he.1.le he.2)
    have hsum:(∑ e:xab B→ Bool,
        if Real.log (xah (xab B) e)/B∈Set.Ioc a b∧
          (xah (xab B) e:ZMod q)=(u⁻¹*r:(ZMod q)ˣ)
        then xag (xab B) e else 0)=0:=by
      apply sum_eq_zero
      intro e _
      exact if_neg (bJ e)
    change |(∑ e:xab B→ Bool,
        if Real.log (xah (xab B) e)/B∈Set.Ioc a b∧
          (xah (xab B) e:ZMod q)=(u⁻¹*r:(ZMod q)ˣ)
        then xag (xab B) e else 0) - _| ≤ _
    have bE:xbm (xaP v (1/4) H B)
        θ (lower d) (upper d)
        (Real.log (xah (xab B) c)/B)=0:=by
      change (if a≤b then _ else 0)=0
      exact if_neg hab
    rw [hsum,bE]
    simp only [zero_div,sub_self,abs_zero]
    positivity
end
section
open MeasureTheory
open scoped NNReal
noncomputable def xaU (a b x:ℝ):ℝ:=
  (min b (max a x) - a)/(b - a)
theorem xeg {a b:ℝ} (hab:a < b) (x:ℝ) :
    0≤xaU a b x∧xaU a b x≤1:=by
  have hlo:a ≤ min b (max a x):=le_min hab.le (le_max_left _ _)
  have hhi:min b (max a x)≤b:=min_le_left _ _
  unfold xaU
  constructor
  · exact div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hab).le
  · apply (div_le_one (sub_pos.mpr hab)).mpr
    linarith
theorem xhB {a b x:ℝ} (hab:a < b) (hx:b≤x) :
    xaU a b x=1:=by
  rw [xaU,min_eq_left (hx.trans (le_max_right _ _))]
  exact div_self (sub_pos.mpr hab).ne'
open Classical in
theorem xfO {a b:ℝ} (hab:a≤b) (x:ℝ) :
    (∫ t in a..b,if t < x then (1:ℝ) else 0) = min b (max a x) - a:=by
  have hae:(fun t:ℝ => if t < x then (1:ℝ) else 0) =ᵐ[volume]
      (fun t:ℝ => if t≤x then (1:ℝ) else 0):=by
    filter_upwards [volume.ae_ne x] with t ht
    have he:(t < x)↔t≤x:=⟨le_of_lt,fun h => lt_of_le_of_ne h ht⟩
    simp only [he]
  rw [intervalIntegral.integral_congr_ae (hae.mono (fun _ h _ => h))]
  by_cases hxa:x < a
  · have hi:(∫ t in a..b,if t≤x then (1:ℝ) else 0)=0:=by
      calc
        _ = ∫ _t in a..b,(0:ℝ):=by
          apply intervalIntegral.integral_congr_Ioo_of_le hab
          intro t ht
          exact if_neg (by linarith [ht.1])
        _=0:=intervalIntegral.integral_zero
    rw [hi,max_eq_left hxa.le,min_eq_right hab,sub_self]
  · have hax:=le_of_not_gt hxa
    by_cases hbx:b≤x
    · have hi:(∫ t in a..b,if t≤x then (1:ℝ) else 0)=b - a:=by
        calc
          _ = ∫ _t in a..b,(1:ℝ):=by
            apply intervalIntegral.integral_congr
            intro t ht
            have ht' : t≤b:=(Set.uIcc_of_le hab ▸ ht).2
            exact if_pos (ht'.trans hbx)
          _ = _:=by simp
      rw [hi,max_eq_right hax,min_eq_left hbx]
    · have hxb:=le_of_not_ge hbx
      have h:=intervalIntegral.integral_indicator (μ:=volume) (f:=fun _:ℝ => (1:ℝ))
        (show x∈Set.Icc a b from ⟨hax,hxb⟩)
      simpa [Set.indicator,max_eq_right hax,min_eq_right hxb] using h
open Classical in
theorem xhz {a b:ℝ} (hab:a < b) (x:ℝ) :
    xaU a b x=(∫ t in a..b,if t < x then (1:ℝ) else 0)/(b - a):=by
  rw [xfO hab.le]
  rfl
theorem xhA {a b:ℝ} (hab:a < b) :
    LipschitzWith ⟨1/(b - a),by positivity⟩ (xaU a b):=by
  have bE:=(LipschitzWith.id.const_max a).const_min b
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hc:=bE.dist_le_mul x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hc
  change |xaU a b x - xaU a b y| ≤ (1/(b - a)) * |x - y|
  have heq:xaU a b x - xaU a b y =
      (min b (max a x) - min b (max a y))/(b - a):=by unfold xaU; ring
  rw [heq,abs_div,abs_of_pos (sub_pos.mpr hab),one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hc (sub_pos.mpr hab).le
end
section
open Finset
def xee (P:Finset ℕ) (g:ℕ→ℝ) (κ A z:ℝ):Prop:=
  ∀ y v:ℝ,2≤y→ y≤v→ v≤z→
    (∏ p∈P.filter (fun p:ℕ => y≤(p:ℝ)∧(p:ℝ)≤v),(1 - g p)⁻¹) ≤
      (Real.log v/Real.log y)^κ*Real.exp (A/Real.log y)
namespace PI
end PI
theorem xee.subset {P S:Finset ℕ} {g:ℕ→ℝ} {κ A z:ℝ}
    (hd:xee P g κ A z) (hS:S ⊆ P)
    (hg : ∀ p∈P,0≤g p∧g p < 1) :
    xee S g κ A z:=by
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
end
section
open Finset
open Classical in
noncomputable def xcw {α:Type*} [DecidableEq α]
    (S T:Finset α):ℝ:=if T ⊆ S then (1/2:ℝ)^S.card else 0
theorem xfs {α:Type*} [DecidableEq α]
    (P:Finset α) (S T:P.powerset) :
    xbe (xbx P S) (xbx P T) =
      xcw S.val T.val:=by
  classical
  have heq:xbe (xbx P S) (xbx P T) =
      ∏ p∈P,if p∈S.val then (1/2:ℝ) else if p∈T.val then 0 else 1:=by
    unfold xbe xat
    calc
      _ = ∏ p:P,if p.val∈S.val then (1/2:ℝ) else if p.val∈T.val then 0 else 1:=by
        apply prod_congr rfl
        intro p _
        by_cases hs:p.val∈S.val <;> by_cases ht:p.val∈T.val <;>
          norm_num [xbx,xbE,xaG,hs,ht]
      _ = _:=prod_coe_sort P (fun p => if p∈S.val then (1/2:ℝ) else if p∈T.val then 0 else 1)
  rw [heq]
  by_cases ht:T.val ⊆ S.val
  · rw [xcw,if_pos ht]
    have hp (p:α):(if p∈S.val then (1/2:ℝ) else if p∈T.val then 0 else 1) =
        if p∈S.val then (1/2:ℝ) else 1:=by
      by_cases hs:p∈S.val
      · simp [hs]
      · have hn:p ∉ T.val:=fun h => hs (ht h)
        simp [hs,hn]
    simp_rw [hp]
    rw [← prod_filter]
    have hf:P.filter (fun p => p∈S.val)=S.val:=by
      ext p
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hp => (mem_powerset.mp S.property) hp)
    rw [hf,prod_const]
  · rw [xcw,if_neg ht]
    obtain ⟨p,hpT,hpS⟩ :=not_subset.mp ht
    apply prod_eq_zero (mem_powerset.mp T.property hpT)
    simp only [hpT,hpS,ite_false,ite_true]
theorem xoJ {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α→ℝ) {T:Finset α} (hT:T ⊆ P) :
    (∑ S∈P.powerset,xaq P q S*xcw S T) =
      xaq P (fun p => q p/2) T:=by
  classical
  let t:P.powerset:=⟨T,mem_powerset.mpr hT⟩
  have h:=xeq (fun p:P => q p.val) (xbx P t)
  rw [← (xbx P).sum_comp] at h
  change (∑ s:P.powerset,
    xat (fun p:P => xaG (q p.val)) (xbx P s) *
      xbe (xbx P s) (xbx P t)) =
    xat (fun p:P => xaG (q p.val/2)) (xbx P t) at h
  simp_rw [xdA,xfs] at h
  rw [xdA P (fun p => q p/2) t] at h
  exact (sum_coe_sort P.powerset (fun S => xaq P q S*xcw S T)).symm.trans h
theorem xoI {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α→ℝ) (F:Finset α→ℝ) :
    (∑ S∈P.powerset,xaq P q S *
      ∑ T∈P.powerset,xcw S T*F T) =
      ∑ T∈P.powerset,xaq P (fun p => q p/2) T*F T:=by
  classical
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  rw [← sum_mul,xoJ P q (mem_powerset.mp hT)]
end
section
open Filter
open scoped Topology NNReal
theorem xhn {u:ℕ→ℝ→ℝ} {k a δ:ℝ}
    (hδ:0 < δ) (ha:a≤0)
    (hu:TendstoUniformlyOn u (fun s => k*s^a) atTop (Set.Ici δ)) :
    ∀ᶠ B:ℕ in atTop,∀ s∈Set.Ici δ,|u B s| ≤ |k| * δ^a+1:=by
  have h:=(Metric.tendstoUniformlyOn_iff.mp hu) 1 (by norm_num)
  filter_upwards [h] with B hB
  intro s hs
  have hs0:0 < s:=hδ.trans_le hs
  have dH:=hB s hs
  rw [Real.dist_eq] at dH
  have hpow:=Real.rpow_le_rpow_of_nonpos hδ hs ha
  calc
    |u B s| = |(u B s - k*s^a)+k*s^a|:=by congr 1; ring
    _ ≤ |u B s - k*s^a| + |k*s^a|:=abs_add_le _ _
    _ = |k*s^a - u B s| + |k| * s^a:=by
      rw [abs_sub_comm,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    _ ≤ |k| * δ^a+1:=by nlinarith [mul_le_mul_of_nonneg_left hpow (abs_nonneg k)]
theorem xgK
    (hM:PI.xan)
    (hMP:PI.xay)
    (c:ℕ→ℝ) {z δ:ℝ} (hc:c 0=xaS z)
    (hz:0 < z) (aj:z≤1/2) (hδ:0 < δ) (H:ℕ) :
    ∃ M:ℝ,0≤M∧∃ L:ℝ≥0,∀ᶠ B:ℕ in atTop,
      (∀ s∈Set.Ici δ,|xaP c z H B s| ≤ M)∧
      LipschitzOnWith L (xaP c z H B) (Set.Ici δ):=by
  let k:=(4:ℝ)^(-z)*(Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)
  let M:=|k| * δ^(z - 1)+1
  let L:ℝ≥0:=⟨|k*(z - 1)| * δ^(z - 2)+1,by positivity⟩
  have hfun:=xhn hδ (by linarith:z - 1≤0)
    (xnT hM hMP c hc hz aj hδ H)
  have hder:=xhn hδ (by linarith:z - 2≤0)
    (xnP hM hMP c hc hz aj hδ H)
  refine ⟨M,by dsimp [M]; positivity,L,?_⟩
  filter_upwards [hfun,hder] with B hf hd
  refine ⟨hf,?_⟩
  apply (convex_Ici δ).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun s hs => (xet c z H B (hδ.trans_le hs)).hasDerivWithinAt)
  intro s hs
  change ‖xeM c z H B s‖₊ ≤ L
  exact_mod_cast hd s hs
end
section
noncomputable def xap (x:ℝ):ℂ:=
  Complex.exp ((2*Real.pi*x:ℝ)*Complex.I)
theorem xdr (x:ℝ) : ‖xap x‖ = 1:=
  Complex.norm_exp_ofReal_mul_I _
theorem xfH (x:ℝ) :
    HasDerivAt xap (xap x*((2*Real.pi:ℝ)*Complex.I)) x:=by
  have h:=(((hasDerivAt_id x).const_mul (2*Real.pi)).ofReal_comp.mul_const Complex.I).cexp
  simpa only [mul_one,id_eq] using! h
theorem xfn:Continuous xap:=
  continuous_iff_continuousAt.mpr (fun x => (xfH x).continuousAt)
noncomputable def xcr (w:ℝ→ℝ) (ξ:ℝ) (t:ℝ):ℂ:=
  (w t:ℂ)*xap (ξ*t)
noncomputable def xcT (w w' : ℝ→ℝ) (ξ:ℝ) (t:ℝ):ℂ:=
  (w' t:ℂ)*xap (ξ*t) +
    (w t:ℂ)*(xap (ξ*t)*((2*Real.pi:ℝ)*Complex.I)*ξ)
theorem xjY {w:ℝ→ℝ} {w' ξ t:ℝ}
    (hw:HasDerivAt w w' t) :
    HasDerivAt (xcr w ξ) (xcT w (fun _ => w') ξ t) t:=by
  have hp:=(xfH (ξ*t)).scomp t (hasDerivAt_const_mul ξ)
  simpa only [xcr,xcT,Function.comp_def,Complex.real_smul,
    mul_comm (ξ:ℂ)] using! hw.ofReal_comp.mul hp
theorem xlA (w:ℝ→ℝ) (ξ t:ℝ) :
    ‖xcr w ξ t‖ = |w t|:=by
  simp only [xcr,norm_mul,xdr,mul_one,Complex.norm_real,
    Real.norm_eq_abs]
theorem xlz (w w' : ℝ→ℝ) (ξ t:ℝ) :
    ‖xcT w w' ξ t‖ ≤ |w' t| + 2*Real.pi * |ξ| * |w t|:=by
  unfold xcT
  calc
    _ ≤ ‖(w' t:ℂ)*xap (ξ*t)‖ +
        ‖(w t:ℂ)*(xap (ξ*t)*((2*Real.pi:ℝ)*Complex.I)*ξ)‖:=
      norm_add_le _ _
    _ = _:=by
      simp only [norm_mul,xdr,Complex.norm_real,Real.norm_eq_abs,
        Complex.norm_I,mul_one,one_mul,abs_of_pos Real.pi_pos,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
      ring
end
section
open Finset Polynomial
open scoped ArithmeticFunction.Moebius
theorem xea {q:ℕ} [NeZero q] (n:ℕ) :
    ZMod.stdAddChar (n:ZMod q)=Complex.exp (2*Real.pi*Complex.I*n/q):=by
  simpa only [Int.cast_natCast] using
    ZMod.stdAddChar_coe (N:=q) (n:ℤ)
theorem xhf {q:ℕ} [NeZero q] (n:ℕ) :
    ZMod.stdAddChar (n:ZMod q)=Complex.exp (2*Real.pi*Complex.I/q)^n:=by
  rw [xea,← Complex.exp_nat_mul]
  congr 1
  ring
open Classical in
theorem xgd (q:ℕ) [NeZero q] :
    nthRootsFinset q (1:ℂ)=univ.image (ZMod.stdAddChar (N:=q)):=by
  ext z
  rw [mem_nthRootsFinset (NeZero.pos q),mem_image]
  constructor
  · intro hz
    obtain ⟨i,_,hi⟩ :=(Complex.isPrimitiveRoot_exp q (NeZero.ne q)).eq_pow_of_pow_eq_one hz
    exact ⟨(i:ZMod q),mem_univ _,(xhf i).trans hi⟩
  · rintro ⟨r,_,rfl⟩
    rw [← ZMod.natCast_zmod_val r,xhf,← pow_mul,
      mul_comm r.val q,pow_mul,(Complex.isPrimitiveRoot_exp q (NeZero.ne q)).pow_eq_one,
      one_pow]
open Classical in
theorem xoM (q:ℕ) (hq:0 < q) :
    ∑ z∈nthRootsFinset q (1:ℂ),z=if q=1 then 1 else 0:=by
  let:NeZero q:=⟨hq.ne'⟩
  rw [xgd,sum_image]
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
theorem xoQ (q:ℕ) (hq:0 < q) :
    ∑ z∈primitiveRoots q ℂ,z=(μ q:ℂ):=by
  have hdiv : ∀ n > 0,
      ∑ d∈n.divisors,(∑ z∈primitiveRoots d ℂ,z) =
        (if n=1 then (1:ℂ) else 0):=by
    intro n hn
    rw [← xoM n hn,IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,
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
end
section
open Finset
open scoped ArithmeticFunction.Moebius
open Classical in
theorem xgs (q:ℕ) [NeZero q] :
    primitiveRoots q ℂ=univ.image (fun r:(ZMod q)ˣ => ZMod.stdAddChar (r:ZMod q)):=by
  ext z
  rw [mem_primitiveRoots (NeZero.pos q),mem_image]
  constructor
  · intro hz
    obtain ⟨i,_,hic,hi⟩ :=(Complex.isPrimitiveRoot_iff z q (NeZero.ne q)).mp hz
    refine ⟨ZMod.unitOfCoprime i hic,mem_univ _,?_⟩
    rw [ZMod.coe_unitOfCoprime,xea]
    calc
      _=Complex.exp (2*(Real.pi:ℂ)*Complex.I*((i:ℂ)/q)):=by congr 1; ring
      _=z:=hi
  · rintro ⟨r,_,rfl⟩
    have hc:(r:ZMod q).val.Coprime q:=by
      apply (ZMod.isUnit_iff_coprime _ _).mp
      simpa only [ZMod.natCast_zmod_val] using r.isUnit
    rw [← ZMod.natCast_zmod_val (r:ZMod q),xea]
    have he:2*(Real.pi:ℂ)*Complex.I*((r:ZMod q).val:ℂ)/q =
        2*(Real.pi:ℂ)*Complex.I*(((r:ZMod q).val:ℂ)/q):=by ring
    rw [he]
    exact Complex.isPrimitiveRoot_exp_of_coprime _ _ (NeZero.ne q) hc
open Classical in
theorem xoV (q:ℕ) [NeZero q] :
    ∑ r:(ZMod q)ˣ,ZMod.stdAddChar (r:ZMod q)=(μ q:ℂ):=by
  rw [← xoQ q (NeZero.pos q),xgs,
    sum_image]
  exact fun _ _ _ _ h => Units.val_injective (ZMod.injective_stdAddChar h)
open Classical in
theorem xmB {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
    ∑ r:(ZMod q)ˣ,ZMod.stdAddChar ((u:ZMod q)*(r:ZMod q))=(μ q:ℂ):=by
  rw [← xoV q]
  simpa only [Units.val_mul] using
    Fintype.sum_bijective (fun r:(ZMod q)ˣ => u*r) (Equiv.mulLeft u).bijective
      (fun r:(ZMod q)ˣ => ZMod.stdAddChar ((u:ZMod q)*(r:ZMod q)))
      (fun r:(ZMod q)ˣ => ZMod.stdAddChar (r:ZMod q)) (fun _ => rfl)
theorem xlt {q:ℕ} [NeZero q] (r:ZMod q) :
    ‖ZMod.stdAddChar r‖ = 1:=by
  rw [ZMod.stdAddChar_apply]
  exact (ZMod.toCircle r).norm_coe
end
section
theorem xeV (s t:ℝ) :
    xap (s+t)=xap s*xap t:=by
  unfold xap
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem xoH {q:ℕ} [NeZero q] (n:ℕ) :
    ZMod.stdAddChar (n:ZMod q)=xap ((n:ℝ)/q):=by
  rw [xea]
  unfold xap
  congr 1
  push_cast
  ring
end
section
open Finset
open scoped ComplexConjugate
theorem xeR {q:ℕ} [NeZero q] (r:ZMod q) :
    conj (ZMod.stdAddChar r)=ZMod.stdAddChar (-r):=by
  rw [← Complex.inv_eq_conj (xlt r),AddChar.map_neg_eq_inv]
theorem xpo {q:ℕ} [NeZero q]
    (r s:(ZMod q)ˣ) (v w:ℂ) :
    (∑ h:ZMod q,(ZMod.stdAddChar (h*(r:ZMod q))*v)*
      conj (ZMod.stdAddChar (h*(s:ZMod q))*w)) =
      if r=s then (q:ℂ)*v*conj w else 0:=by
  have he (h:ZMod q):(ZMod.stdAddChar (h*(r:ZMod q))*v)*
      conj (ZMod.stdAddChar (h*(s:ZMod q))*w) =
      (v*conj w)*ZMod.stdAddChar (h*((r:ZMod q)-(s:ZMod q))):=by
    rw [map_mul (starRingEnd ℂ),xeR,mul_sub,AddChar.map_sub_eq_div,AddChar.map_neg_eq_inv]
    ring
  simp_rw [he]
  rw [← mul_sum,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
  have hz:(r:ZMod q)-(s:ZMod q)=0↔r=s:=by
    rw [sub_eq_zero]
    exact Units.val_injective.eq_iff
  simp only [hz,ZMod.card]
  by_cases hrs:r=s
  · simp [hrs]
    ring
  · simp [hrs]
noncomputable def xax {q:ℕ} [NeZero q]
    (v:(ZMod q)ˣ→ℂ) (h:ZMod q):ℂ:=
  ∑ r:(ZMod q)ˣ,ZMod.stdAddChar (h*(r:ZMod q))*v r
theorem xed {q:ℕ} [NeZero q]
    (v:(ZMod q)ˣ→ℂ) :
    (∑ h:ZMod q,‖xax v h‖^2) =
      (q:ℝ)*∑ r:(ZMod q)ˣ,‖v r‖^2:=by
  have he:(∑ h:ZMod q,xax v h*conj (xax v h)) =
      ∑ r:(ZMod q)ˣ,∑ s:(ZMod q)ˣ,∑ h:ZMod q,
        (ZMod.stdAddChar (h*(r:ZMod q))*v r)*conj (ZMod.stdAddChar (h*(s:ZMod q))*v s):=by
    simp only [xax,map_sum,mul_sum,sum_mul]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro s _
    rw [sum_comm]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow]
  simp_rw [← Complex.mul_conj']
  rw [he]
  simp_rw [xpo]
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  rw [sum_eq_single r]
  · simp [mul_assoc]
  · intro s _ hsr
    simp [Ne.symm hsr]
  · simp
theorem xlw {q:ℕ} [NeZero q]
    (v:(ZMod q)ˣ→ℂ) :
    (∑ h:ZMod q,‖xax v h/(q.totient:ℂ)‖^2) =
      ((q:ℝ)/(q.totient:ℝ))*((1/(q.totient:ℝ))*∑ r:(ZMod q)ˣ,‖v r‖^2):=by
  simp only [norm_div,Complex.norm_natCast,div_pow,← sum_div,xed]
  ring
end
section
open Finset
open scoped ArithmeticFunction.Moebius
noncomputable def xao (q:ℕ) [NeZero q] (h:ZMod q):ℂ:=
  ∑ r:(ZMod q)ˣ,ZMod.stdAddChar (h*(r:ZMod q))
theorem xmw (q:ℕ) [NeZero q] :
    xao q 0=q.totient:=by
  simp [xao,ZMod.card_units_eq_totient]
theorem xmv {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
    xao q u=(μ q:ℂ):=xmB u
theorem xoN (q:ℕ) (hq:0 < q) (k:ℕ) :
    (∑ z∈Polynomial.nthRootsFinset q (1:ℂ),z^k) =
      if q∣k then (q:ℂ) else 0:=by
  let:NeZero q:=⟨hq.ne'⟩
  rw [xgd,sum_image]
  · simp_rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
    simp_rw [mul_comm (k:ZMod q)]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
    simp only [ZMod.card,ZMod.natCast_eq_zero_iff]
    split_ifs <;> simp
  · exact fun _ _ _ _ h => ZMod.injective_stdAddChar h
theorem xoR (q:ℕ) (hq:0 < q) (k:ℕ) :
    (∑ z∈primitiveRoots q ℂ,z^k) =
      ∑ d∈q.divisorsAntidiagonal,(μ d.1:ℂ)*
        (if d.2∣k then (d.2:ℂ) else 0):=by
  have hdiv : ∀ n > 0,(∑ d∈n.divisors,∑ z∈primitiveRoots d ℂ,z^k) =
      if n∣k then (n:ℂ) else 0:=by
    intro n hn
    rw [← xoN n hn k,IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,sum_biUnion]
    intro i _ j _ hij
    exact IsPrimitiveRoot.disjoint hij
  exact ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hdiv) q hq).symm
theorem xmq (q:ℕ) [NeZero q] (k:ℕ) :
    xao q (k:ZMod q) =
      ∑ d∈q.divisorsAntidiagonal,(μ d.1:ℂ)*
        (if d.2∣k then (d.2:ℂ) else 0):=by
  rw [← xoR q (NeZero.pos q) k,xgs,sum_image]
  · unfold xao
    apply sum_congr rfl
    intro r _
    rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
  · exact fun _ _ _ _ h => Units.val_injective (ZMod.injective_stdAddChar h)
end
section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable def xdn (k:ℕ):ArithmeticFunction ℂ:=
⟨fun n => if n∣k then (n:ℂ) else 0,by simp⟩
theorem xit (k:ℕ) :
    (xdn k).IsMultiplicative:=by
  refine ⟨by simp [xdn],?_⟩
  intro m n hcop
  have hdiv:m*n∣k↔m∣k∧n∣k:=by
    constructor
    · intro h
      exact ⟨dvd_trans (dvd_mul_right m n) h,dvd_trans (dvd_mul_left n m) h⟩
    · rintro ⟨hm,hn⟩
      exact hcop.mul_dvd_of_dvd_of_dvd hm hn
  simp only [xdn,coe_mk,hdiv,Nat.cast_mul]
  by_cases hm:m∣k <;> by_cases hn:n∣k <;> simp [hm,hn]
noncomputable def xeG (k:ℕ):ArithmeticFunction ℂ:=
  (μ:ArithmeticFunction ℂ)*xdn k
theorem xgx (k:ℕ) :
    (xeG k).IsMultiplicative:=
  isMultiplicative_moebius.intCast.mul (xit k)
theorem xeH (q:ℕ) [NeZero q] (k:ℕ) :
    xao q (k:ZMod q)=xeG k q:=by
  rw [xmq]
  unfold xeG
  rw [ArithmeticFunction.mul_apply]
  simp only [intCoe_apply,xdn,coe_mk]
theorem xmr {a b:ℕ} [NeZero a] [NeZero b]
    [NeZero (a*b)] (hab:a.Coprime b) (k:ℕ) :
    xao (a*b) (k:ZMod (a*b)) =
      xao a (k:ZMod a)*xao b (k:ZMod b):=by
  simp_rw [xeH]
  exact (xgx k).map_mul_of_coprime hab
end
section
open scoped ArithmeticFunction.Moebius
theorem xgy {q:ℕ} [NeZero q] {k:ℕ}
    (hk:k.Coprime q):xao q (k:ZMod q)=(μ q:ℂ):=by
  simpa only [ZMod.coe_unitOfCoprime] using
    xmv (ZMod.unitOfCoprime k hk)
theorem xmu {p a k:ℕ} [NeZero (p^a)] (hp:p.Prime)
    (ha:2≤a) (hk : ¬p∣k) :
    xao (p^a) (k:ZMod (p^a))=0:=by
  rw [xgy ((hp.coprime_iff_not_dvd.mpr hk).symm.pow_right a),
    ArithmeticFunction.moebius_apply_prime_pow hp (by omega),if_neg (by omega)]
  simp
theorem xmy {n p k:ℕ} [NeZero n]
    (hp:p.Prime) (hpn:p^2∣n) (hpk : ¬p∣k) :
    xao n (k:ZMod n)=0:=by
  let a:=n.factorization p
  let b:=n/p^a
  have ha:2≤a:=(hp.pow_dvd_iff_le_factorization (NeZero.ne n)).mp hpn
  have hdiv:p^a∣n:=Nat.ordProj_dvd n p
  have he:p^a*b=n:=Nat.mul_div_cancel' hdiv
  have hb:b ≠ 0:=by
    intro hb
    have:n=0:=by rw [← he,hb,mul_zero]
    exact NeZero.ne n this
  let:NeZero (p^a):=⟨pow_ne_zero _ hp.ne_zero⟩
  let:NeZero b:=⟨hb⟩
  have hcop:(p^a).Coprime b:=(Nat.coprime_ordCompl hp (NeZero.ne n)).pow_left a
  rw [xeH,← he,
    (xgx k).map_mul_of_coprime hcop,
    ← xeH,xmu hp ha hpk,zero_mul]
theorem xmx {j q k:ℕ} [NeZero (j*q)]
    (hjq : ¬j.Coprime q) (hk:k.Coprime q) :
    xao (j*q) (k:ZMod (j*q))=0:=by
  obtain ⟨p,hp,hpj,hpq⟩ :=Nat.Prime.not_coprime_iff_dvd.mp hjq
  apply xmy hp
  · simpa only [pow_two] using Nat.mul_dvd_mul hpj hpq
  · intro hpk
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hk hpk hpq)
end
section
open Finset
open scoped ArithmeticFunction.Moebius
theorem xmp {a b:ℕ} [NeZero a] [NeZero b] [NeZero (a*b)]
    (hab:a.Coprime b) (h:ZMod (a*b)) :
    xao (a*b) h =
      xao a ((ZMod.chineseRemainder hab) h).1 *
      xao b ((ZMod.chineseRemainder hab) h).2:=by
  have he:(ZMod.chineseRemainder hab) h =
      ((h.val:ZMod a),(h.val:ZMod b)):=by
    calc
      _=(ZMod.chineseRemainder hab) (h.val:ZMod (a*b)):=by
        rw [ZMod.natCast_zmod_val]
      _ = _:=by rw [map_natCast]; rfl
  rw [he]
  simpa only [ZMod.natCast_zmod_val] using xmr hab h.val
theorem xmt (q:ℕ) [NeZero q] :
    (∑ h:ZMod q,‖xao q h‖^2)=(q:ℝ)*q.totient:=by
  simpa [xao,xax,ZMod.card_units_eq_totient] using
    xed (q:=q) (fun _ => (1:ℂ))
theorem xmo {q:ℕ} [NeZero q] (hq:Squarefree q)
    {h:ZMod q} (hh:h.val.Coprime q) : ‖xao q h‖ = 1:=by
  rw [← ZMod.natCast_zmod_val h,xgy hh,Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hq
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
theorem xis {a b:ℕ} [NeZero a] [NeZero b] [NeZero (a*b)]
    (hab:a.Coprime b) (h:ZMod (a*b)) :
    ((ZMod.chineseRemainder hab h).2).val.Coprime b↔h.val.Coprime b:=by
  have he:(ZMod.chineseRemainder hab h).2=(h.val:ZMod b):=by
    have ht:ZMod.chineseRemainder hab h=((h.val:ZMod a),(h.val:ZMod b)):=by
      calc
        _=(ZMod.chineseRemainder hab) (h.val:ZMod (a*b)):=by
          rw [ZMod.natCast_zmod_val]
        _ = _:=by rw [map_natCast]; rfl
    exact congrArg Prod.snd ht
  rw [he,ZMod.val_natCast,ZMod.coprime_mod_iff_coprime]
theorem xmA {j q:ℕ} [NeZero j] [NeZero q]
    [NeZero (j*q)] (hcop:j.Coprime q) (hq:Squarefree q) :
    (∑ h:ZMod (j*q),if h.val.Coprime q then ‖xao (j*q) h‖^2 else 0) =
      (j:ℝ)*j.totient*q.totient:=by
  classical
  let f:ZMod j × ZMod q→ℝ:=fun h =>
    ‖xao j h.1‖^2*(if h.2.val.Coprime q then 1 else 0)
  calc
    _ = ∑ h:ZMod j × ZMod q,f h:=by
      apply Fintype.sum_equiv (ZMod.chineseRemainder hcop).toEquiv
      intro h
      change (if h.val.Coprime q then ‖xao (j*q) h‖^2 else 0) =
        ‖xao j (ZMod.chineseRemainder hcop h).1‖^2 *
          (if (ZMod.chineseRemainder hcop h).2.val.Coprime q then 1 else 0)
      simp only [← xis hcop h]
      split_ifs with hh
      · rw [xmp hcop,norm_mul,xmo hq hh]
        simp
      · simp
    _=(j:ℝ)*j.totient*q.totient:=by
      simp only [f,Fintype.sum_prod_type,← mul_sum,coprime_residue_count,← sum_mul,
        xmt]
theorem xmz {j q:ℕ} [NeZero j] [NeZero q] [NeZero (j*q)]
    (hq:Squarefree q) :
    (∑ h:ZMod (j*q),if h.val.Coprime q then
      ‖xao (j*q) h‖^2/((j*q).totient:ℝ)^2 else 0) =
      if j.Coprime q then (j:ℝ)/(j.totient*q.totient) else 0:=by
  classical
  by_cases hcop:j.Coprime q
  · rw [if_pos hcop]
    have hj:(j.totient:ℝ) ≠ 0:=by
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos j)).ne'
    have hq' : (q.totient:ℝ) ≠ 0:=by
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    have he (h:ZMod (j*q)) :
        (if h.val.Coprime q then ‖xao (j*q) h‖^2/((j*q).totient:ℝ)^2 else 0) =
        (if h.val.Coprime q then ‖xao (j*q) h‖^2 else 0) /
          ((j*q).totient:ℝ)^2:=by split_ifs <;> simp
    simp_rw [he]
    rw [← sum_div,xmA hcop hq,Nat.totient_mul hcop,Nat.cast_mul]
    field_simp
  · rw [if_neg hcop]
    apply sum_eq_zero
    intro h _
    split_ifs with hh
    · have hz:xao (j*q) h=0:=by
        simpa only [ZMod.natCast_zmod_val] using xmx hcop hh
      simp [hz]
    · rfl
end
section
open Finset MeasureTheory
open scoped ComplexConjugate
theorem xeW (t:ℝ):conj (xap t)=xap (-t):=by
  unfold xap
  rw [← Complex.exp_conj]
  congr 1
  push_cast
  simp only [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
  ring
noncomputable def xdo (s:Finset ℕ) (c:ℕ→ℂ) (θ:ℝ):ℂ:=
  ∑ n∈s,c n*xap ((n:ℝ)*θ)
end
section
open Filter MeasureTheory Set Function Finset
open scoped Topology
def xbp (N:ℕ):Finset ℕ+:=
  (range (N+1)).subtype (fun n => 0 < n)
theorem xdL (N:ℕ) (q:ℕ+) :
    q∈xbp N↔(q:ℕ)≤N:=by
  exact (Finset.mem_subtype (p:=fun n:ℕ => 0 < n) (s:=range (N+1)) (a:=q)).trans
    (by simp only [Finset.mem_range,Nat.lt_succ_iff]; rfl)
end
section
open Finset
open Classical in
noncomputable def xcU (P S:Finset ℕ) (n:ℕ):ℝ:=
  ∑ A∈P.powerset,xcw S A*(if (∏ p∈A,p)=n then 1 else 0)
noncomputable def xaX (P:Finset ℕ) (g:Finset ℕ→ℝ) (n:ℕ):ℝ:=
  ∑ S∈P.powerset,xaq P (fun p => 1/(p:ℝ)) S*g S *
    xcU P S n
theorem xgY (P S:Finset ℕ) (n:ℕ) :
    0≤xcU P S n:=by
  classical
  apply sum_nonneg
  intro A _
  unfold xcw
  split_ifs <;> positivity
theorem xeO (P:Finset ℕ) (n:ℕ) :
    xaX P (fun _ => 1) n=xbW P (1/2) n:=by
  classical
  unfold xaX xcU
  simp only [mul_one]
  rw [xoI]
  unfold xbW
  apply sum_congr rfl
  intro A _
  have hq:(fun p:ℕ => (1/(p:ℝ))/2)=(fun p:ℕ => (1/2:ℝ)/(p:ℝ)):=by
    funext p
    ring
  rw [hq]
  split_ifs <;> simp
theorem xgN {P:Finset ℕ} (hP : ∀ p∈P,p.Prime)
    {g:Finset ℕ→ℝ} (hg : ∀ S ⊆ P,|g S| ≤ 1) (n:ℕ) :
    |xaX P g n| ≤ xbW P (1/2) n:=by
  classical
  rw [← xeO]
  unfold xaX
  calc
    _ ≤ ∑ S∈P.powerset,
        |xaq P (fun p => 1/(p:ℝ)) S*g S*xcU P S n|:=
      abs_sum_le_sum_abs _ _
    _ ≤ _:=by
      apply sum_le_sum
      intro S hS
      have bb:0≤xaq P (fun p => 1/(p:ℝ)) S:=by
        apply xdl (mem_powerset.mp hS)
        intro p hp
        have hp1:(1:ℝ)≤p:=by exact_mod_cast (hP p hp).one_le
        exact ⟨by positivity,(div_le_one (by linarith)).mpr hp1⟩
      rw [abs_mul,abs_mul,abs_of_nonneg bb,abs_of_nonneg (xgY _ _ _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hg S (mem_powerset.mp hS)) bb)
        (xgY _ _ _)
end
section
open Finset MeasureTheory
noncomputable def xbT (B:ℕ) (a b X:ℝ)
    (g:Finset ℕ→ℝ) (w:ℝ→ℝ) (θ:ℝ):ℂ:=
  xdo (Ioc ⌊a*X⌋₊ ⌊b*X⌋₊)
    (fun n => (xaX (xab B) g n*w (n/X):ℝ)) θ
end
section
open MeasureTheory Filter
noncomputable def xaw (w:ℝ→ℝ) (ξ:ℝ):ℂ:=
  ∫ s:ℝ,(w s:ℂ)*xap (-ξ*s)
end
section
open MeasureTheory
open scoped FourierTransform SchwartzMap
theorem xeT (w:ℝ→ℝ) :
    xaw w = 𝓕 (fun s => (w s:ℂ)):=by
  funext ξ
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun s => by
    dsimp [xap]
    have he:((2*Real.pi*(-ξ*s):ℝ):ℂ)*Complex.I =
        ((-2*Real.pi*s*ξ:ℝ):ℂ)*Complex.I:=by push_cast; ring
    rw [he]
    ring)
theorem xgM (w:𝓢(ℝ,ℝ)) (k:ℕ) :
    Integrable (fun ξ:ℝ => |ξ|^k*‖xaw w ξ‖):=by
  let f:𝓢(ℝ,ℂ):=w.postcompCLM Complex.ofRealCLM
  have he:xaw w=(⇑(𝓕 f:𝓢(ℝ,ℂ))):=by
    rw [xeT,SchwartzMap.fourier_coe]
    rfl
  rw [he]
  simpa only [Real.norm_eq_abs] using (𝓕 f:𝓢(ℝ,ℂ)).integrable_pow_mul volume k
theorem xeN (w:𝓢(ℝ,ℝ)) :
    Integrable (xaw w):=by
  let f:𝓢(ℝ,ℂ):=w.postcompCLM Complex.ofRealCLM
  have he:xaw w=(⇑(𝓕 f:𝓢(ℝ,ℂ))):=by
    rw [xeT,SchwartzMap.fourier_coe]
    rfl
  rw [he]
  exact (𝓕 f:𝓢(ℝ,ℂ)).integrable
theorem xnV (w:𝓢(ℝ,ℝ)) (s:ℝ) :
    (∫ ξ:ℝ,xaw w ξ*xap (ξ*s))=(w s:ℂ):=by
  let f:𝓢(ℝ,ℂ):=w.postcompCLM Complex.ofRealCLM
  have he:xaw w=(⇑(𝓕 f:𝓢(ℝ,ℂ))):=by
    rw [xeT,SchwartzMap.fourier_coe]
    rfl
  have hh:=congrFun (f.continuous.fourierInv_fourier_eq f.integrable
    (show Integrable (𝓕 (f:ℝ→ℂ)) from (𝓕 f:𝓢(ℝ,ℂ)).integrable)) s
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at hh
  calc
    _ = ∫ ξ:ℝ,Complex.exp (((-2*Real.pi*ξ*(-s):ℝ):ℂ)*Complex.I)*
        (𝓕 (f:ℝ→ℂ)) ξ:=by
      rw [he]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun ξ => by
        dsimp [xap]
        have harg:((2*Real.pi*(ξ*s):ℝ):ℂ)*Complex.I =
            ((-2*Real.pi*ξ*(-s):ℝ):ℂ)*Complex.I:=by push_cast; ring
        rw [harg]
        have hff:=congrFun (SchwartzMap.fourier_coe f) ξ
        rw [hff]
        ring)
    _ = _:=by simpa only [smul_eq_mul,f,SchwartzMap.postcompCLM_apply,Complex.ofRealCLM_apply] using hh
end
section
open MeasureTheory
open scoped SchwartzMap
theorem xnW (w:𝓢(ℝ,ℝ)) :
    Integrable (fun ξ:ℝ => ‖xaw w ξ‖*(1+|ξ|)):=by
  have h0:=xgM w 0
  have h1:=xgM w 1
  apply (h0.add h1).congr
  exact Filter.Eventually.of_forall (fun ξ => by
    simp only [Pi.add_apply,pow_zero,one_mul,pow_one]
    ring)
end
section
open Finset MeasureTheory
open scoped SchwartzMap
noncomputable def xdb (B j:ℕ) [NeZero j] (X:ℝ) (Q:ℕ)
    (F W:ℝ→ℂ) (a:ℕ+→ℂ):ℂ:=
  (1/(j:ℂ))*∑ q∈xbp (B^12),if (q:ℕ)≤Q then
    ∑ h:ZMod (j*(q:ℕ)),if h.val.Coprime (q:ℕ) then a q*
      ∫ ξ:ℝ,F ((h.val:ℝ)/(j*(q:ℕ):ℕ)+ξ/((j:ℝ)*X))*W ξ
    else 0 else 0
end
section
open Finset
open scoped ComplexConjugate
theorem xiW (s:Finset ℕ) (c:ℕ→ℝ) (θ:ℝ) :
    xdo s (fun n => (c n:ℂ)) (-θ) =
      conj (xdo s (fun n => (c n:ℂ)) θ):=by
  unfold xdo
  rw [map_sum]
  apply sum_congr rfl
  intro n _
  rw [map_mul,Complex.conj_ofReal,xeW]
  congr 2
  ring
end
section
open Filter Finset
open scoped Topology
theorem xnS (c:ℕ→ℝ) (z:ℝ) (H B:ℕ)
    {a b M:ℝ} (ha:0 < a) (hab:a≤b)
    (aa : ∀ s∈Set.Icc a b,xaP c z H B s≤M) :
    (∫ s in a..b,xaP c z H B s)≤M*(b - a):=by
  have hc:ContinuousOn (xaP c z H B) (Set.Icc a b):=by
    intro s hs
    exact (xet c z H B (ha.trans_le hs.1)).continuousAt.continuousWithinAt
  have hi:IntervalIntegrable (xaP c z H B) MeasureTheory.volume a b:=
    hc.intervalIntegrable_of_Icc hab
  have h:=intervalIntegral.integral_mono_on hab hi intervalIntegrable_const aa
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using h
open Classical in
theorem xeF
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay) {z:ℝ}
    (hz:z=1/4∨z=1/2) :
    ∃ M C:ℝ,0≤M∧0 < C∧∀ᶠ B:ℕ in atTop,
      ∀ a b:ℝ,1/4≤a→ a≤b→ b≤16/5→
      ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ)→
      ∀ r:(ZMod q)ˣ,
      (∑ x:xab B→ Bool,
        if Real.log (xah (xab B) x)/B∈Set.Ioc a b∧
          (xah (xab B) x:ZMod q)=r then
          xau (fun p:xab B => z/p.val) x else 0) ≤
        M*(b - a)/q.totient+C*(B:ℝ)^(-(80:ℝ)):=by
  obtain ⟨c,hc,_,H,C,hC,af⟩ :=xgo hSD hSW hM hz
  have fk:0 < z:=by rcases hz with rfl | rfl <;> norm_num
  have aj:z≤1/2:=by rcases hz with rfl | rfl <;> norm_num
  obtain ⟨M,cL,L,dn⟩ :=xgK
    hM hMP c hc fk aj (by norm_num:(0:ℝ) < 1/4) H
  have ag : ∀ᶠ B:ℕ in atTop,(B:ℝ)^(-(1/10:ℝ))≤1/4:=by
    have ht:=(tendsto_rpow_neg_atTop (by norm_num:(0:ℝ) < 1/10)).comp
      tendsto_natCast_atTop_atTop
    exact (ht.eventually (eventually_lt_nhds (by norm_num:(0:ℝ) < 1/4))).mono
      (fun _ h => h.le)
  refine ⟨M,C,cL,hC,?_⟩
  filter_upwards [af,dn,ag] with B cn dp br
  intro a b ha hab hb q _ hq r
  have he:=cn a b (br.trans ha) hab hb q hq r
  have hi:=xnS c z H B (by linarith:0 < a) hab
    (fun s hs => (le_abs_self _).trans (dp.1 s (ha.trans hs.1)))
  have hφ:(0:ℝ)≤q.totient:=Nat.cast_nonneg _
  have hi':=div_le_div_of_nonneg_right hi hφ
  have he':=(abs_le.mp he).2
  linarith
end
section
open Filter Finset
open scoped Topology
open Classical in
theorem xlQ {D:Type*} [DecidableEq D]
    (Q:Finset ℕ) (hQ : ∀ p∈Q,p.Prime) (B q:ℕ) (lower upper:D→ℝ)
    (ai : ∀ d e s,s∈Set.Ioc (lower d) (upper d)→
      s∈Set.Ioc (lower e) (upper e)→ d=e)
    (w:(Q→ Bool)→ℝ) (c:Q→ Bool) (u r:(ZMod q)ˣ)
    (hu:(xah Q c:ZMod q)=u) (d:D) :
    xam w (xal Q (xaA B q lower upper) c) (d,r) =
      ∑ e:Q→ Bool,
        if Real.log (xah Q e)/B∈
            Set.Ioc (lower d - Real.log (xah Q c)/B)
              (upper d - Real.log (xah Q c)/B)∧
          (xah Q e:ZMod q)=(u⁻¹*r:(ZMod q)ˣ) then w e else 0:=by
  unfold xam
  apply sum_congr rfl
  intro e _
  have hi:=xmh (B:=B) (xdt Q hQ c)
    (xdt Q hQ e) u r hu (lower d) (upper d)
  simp only [xal,xco B q lower upper ai,hi]
open Classical in
theorem xgi
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay) :
    ∃ M C:ℝ,0≤M∧0 < C∧∀ᶠ B:ℕ in atTop,
      ∀ (D:Type*) [DecidableEq D],∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ)→
      ∀ lower upper:D→ℝ,
      (∀ d e s,s∈Set.Ioc (lower d) (upper d)→ s∈Set.Ioc (lower e) (upper e)→ d=e)→
      (∀ d,1/2≤lower d)→(∀ d,lower d≤upper d)→(∀ d,upper d≤16/5)→
      ∀ e:xab B→ Bool,
      xcp (xab B) B (1/4) e→∀ d:D,∀ r:(ZMod q)ˣ,
      xam (xag (xab B))
        (fun c => xal (xab B) (xaA B q lower upper) c e) (d,r) ≤
        M*(upper d - lower d)/q.totient+C*(B:ℝ)^(-(80:ℝ)):=by
  obtain ⟨M,C,hM0,hC,aa⟩ :=xeF hSD hSW hM hMP
    (Or.inl rfl:(1/4:ℝ)=1/4∨(1/4:ℝ)=1/2)
  refine ⟨M,C,hM0,hC,?_⟩
  filter_upwards [aa,eventually_ge_atTop 1] with B ah hB
  intro D _ q _ hq lower upper ai bf ax ap e he d r
  have hqP:=xdy hB hq
  have hcut : ∀ p∈xab B,q < p:=by
    intro p hp
    have hP:xae B < p:=by exact_mod_cast (mem_filter.mp hp).2
    exact hqP.trans_lt hP
  let u:=ZMod.unitOfCoprime (xah (xab B) e)
    (xeJ (xab B) (xaW B) (NeZero.ne q) hcut e)
  let t:=Real.log (xah (xab B) e)/(B:ℝ)
  have ht:0≤t:=div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have ht' : t≤1/4:=he
  have ce:(fun c => xal (xab B)
      (xaA B q lower upper) c e) =
      xal (xab B) (xaA B q lower upper) e:=by
    funext c
    simp only [xal,Nat.mul_comm]
  rw [ce,xlQ _ (xaW B) B q lower upper
    ai _ e u r rfl d]
  have hb:=ah (lower d - t) (upper d - t) (by linarith [bf d])
    (by linarith [ax d]) (by linarith [ap d]) q hq (u⁻¹*r)
  simpa only [xgu,t,sub_sub_sub_cancel_right] using hb
end
section
open scoped BigOperators
noncomputable def xaR {A:Type*} [DecidableEq A]
    (Q:Finset ℕ) (cell:ℕ→ Option A) (x:Q→ Bool) (a:A):ℝ:=
  xam (xbe x) (fun y => cell (xah Q y)) a
theorem xlF {A:Type*} [DecidableEq A]
    (Q:Finset ℕ) (cell:ℕ→ Option A) (x:Q→ Bool) (a:A) :
    0≤xaR Q cell x a:=
  xdM _ _ (xfr x) a
theorem xlG {A:Type*} [Fintype A] [DecidableEq A]
    (Q:Finset ℕ) (cell:ℕ→ Option A) (x:Q→ Bool) :
    (∑ a,xaR Q cell x a)≤1:=by
  have h:=xeD (xbe x) (fun y => cell (xah Q y))
    (xfr x)
  simpa only [xaR,xft] using h
theorem xlE {A:Type*} [DecidableEq A]
    (Q:Finset ℕ) (cell:ℕ→ Option A) (a:A) :
    (∑ x,xar Q x*xaR Q cell x a) =
      xam (xau (fun p:Q => (1/(p.val:ℝ))/2))
        (fun y => cell (xah Q y)) a:=by
  classical
  unfold xaR xam xar
  simp only [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy:cell (xah Q y)=some a
  · simp only [hy,ite_true]
    exact xeq _ y
  · simp [hy]
theorem xgf {A:Type*} [DecidableEq A]
    (Q:Finset ℕ) (hQ : ∀ p∈Q,p.Prime) {N:ℕ} (hN:N ≠ 0)
    (hcut : ∀ p∈Q,N < p) (cell:ℕ→ Option A) {m:ℝ} (hm:0 < m) (a b:A) :
    |xaM (xar Q) (fun _ => m) (xaR Q cell) a b -
      xbY (xag Q) (xag Q)
        (xal Q cell) a b/(m*m)| ≤ (9/(8*N:ℝ))/(m*m):=by
  have h:=xiI Q hQ hN hcut cell hm (some a) (some b)
  convert! h using 1
  simp only [xaM,xaR,xfq,
      xcC,xbY,xdP,xal,
      xam,Option.some.injEq]
  congr 6
theorem xlB {D R:Type*} [DecidableEq D] [DecidableEq R]
    (Q:Finset ℕ) (hQ : ∀ p∈Q,p.Prime) {N:ℕ} (hN:N ≠ 0)
    (hcut : ∀ p∈Q,N < p) (cell:ℕ→ Option (D × R))
    (low:(Q→ Bool)→ Prop) [DecidablePred low] (profile:(Q→ Bool)→ D→ℝ)
    {m η:ℝ} (hm:0 < m) (hη:0 ≤ η)
    (af : ∀ c d r,
      |xbn (xag Q) (xal Q cell) low c (d,r) -
        profile c d| ≤ η) (d e:D) (r s:R) :
    |(xaM (xar Q) (fun _ => m) (xaR Q cell)
        (d,r) (e,s) -
      xcj (xag Q) (xag Q)
        (xal Q cell) low (fun _ => m) (d,r) (e,s)) -
      xcZ (xag Q) (fun _ => m) profile d e| ≤
      (2*η+η^2)/(m*m)+(9/(8*N:ℝ))/(m*m):=by
  have hw:=xdR Q hQ
  have hind:=xkk (xag Q) (xag Q)
    (xal Q cell) low (fun _:D => m) (d,r) (e,s)
  have herr:=xgf Q hQ hN hcut cell hm (d,r) (e,s)
  have aB:=xiE (xag Q) (fun _ => m)
    (xbn (xag Q) (xal Q cell) low) profile hw
    (xdf Q) (fun _ => hm)
    (fun c a => xkb _ _ _ hw c a)
    (fun c a => xka _ _ _ hw (xdf Q) c a)
    hη af d e r s
  rw [hind] at herr
  have heq:(xaM (xar Q) (fun _ => m)
      (xaR Q cell) (d,r) (e,s) -
      xcj (xag Q) (xag Q)
        (xal Q cell) low (fun _ => m) (d,r) (e,s)) -
      xcZ (xag Q) (fun _ => m) profile d e =
    (xaM (xar Q) (fun _ => m)
      (xaR Q cell) (d,r) (e,s) -
      (xcj (xag Q) (xag Q)
        (xal Q cell) low (fun _ => m) (d,r) (e,s) +
      xcb (xag Q) (fun _ => m)
        (xbn (xag Q) (xal Q cell) low) (d,r) (e,s))) +
      (xcb (xag Q) (fun _ => m)
        (xbn (xag Q) (xal Q cell) low) (d,r) (e,s) -
      xcZ (xag Q) (fun _ => m) profile d e):=by ring
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add herr aB).trans_eq (add_comm _ _))
theorem xlD {D R:Type*}
    [Fintype D] [Fintype R] [Nonempty R] [DecidableEq D] [DecidableEq R]
    (Q:Finset ℕ) (hQ : ∀ p∈Q,p.Prime) {N:ℕ} (hN:N ≠ 0)
    (hcut : ∀ p∈Q,N < p) (cell:ℕ→ Option (D × R))
    (low:(Q→ Bool)→ Prop) [DecidablePred low] (profile:(Q→ Bool)→ D→ℝ)
    {m H η:ℝ} (hm:0 < m) (hH:0≤H) (hη:0 ≤ η)
    (aW : ∀ a,xbu (xag Q) (xag Q)
      (xal Q cell) a≤H*m)
    (aT : ∀ e,low e→∀ a,
      xam (xag Q) (fun c => xal Q cell c e) a≤H*m)
    (af : ∀ c d r,
      |xbn (xag Q) (xal Q cell) low c (d,r) -
        profile c d| ≤ η)
    (f:(Q→ Bool)→ℝ) :
    (∑ a:D × R,m *
      (xaO (xar Q) (fun _ => m) (xaR Q cell) f a -
        xai (fun r =>
          xaO (xar Q) (fun _ => m) (xaR Q cell)
            f (a.1,r)))^2) ≤
      (8*xbv (xag Q) low*H +
        4*((2*η+η^2+9/(8*N:ℝ))/(m*m)) * ∑ _a:D × R,m) *
          ∑ x,xar Q x*f x^2:=by
  have aD:=xdR Q hQ
  have hσ:=xez (xag Q) low aD
  let K:=xaM (xar Q) (fun _ => m) (xaR Q cell)
  let L:=xcj (xag Q) (xag Q)
    (xal Q cell) low (fun _ => m)
  have hL (a b:D × R):0≤L a b:=
    xkS _ _ _ _ _ aD aD (fun _ => hm.le) a b
  have bv (a:D × R):(∑ b:D × R,m*L a b) ≤
      2*xbv (xag Q) low*H:=
    xfV _ _ _ _ aD aD
      (xdf Q) hm aW aT a
  have bs:=xlB Q hQ hN hcut cell low profile hm hη af
  have hε:0≤(2*η+η^2)/(m*m)+(9/(8*N:ℝ))/(m*m):=by positivity
  have aa:=xgz (xar Q) (fun _:D => m)
    (xaR Q cell) L (fun a b => K a b - L a b)
    (xcZ (xag Q) (fun _ => m) profile)
    (xcD Q hQ) (fun _ => hm) hL
    (fun a b => by dsimp [K]; ring)
    (mul_nonneg (mul_nonneg (by norm_num) hσ) hH) hε bv bs f
  convert! aa using 1
  ring
end
section
open scoped BigOperators
open Classical in
theorem xkn {A:Type*} [DecidableEq A]
    (Q:Finset ℕ) (q:Q→ℝ) (cell:ℕ→ Option A) (a:A) :
    (∑ y,if cell (xbA Q y).1=some a then
      xbz Finset.univ (fun p (_:Fin 3) => q p) y else 0) =
      xbu (xau q) (xau q)
        (xal Q cell) a:=by
  have h:=xfM q
    (fun c e₁ _ => if xal Q cell c e₁=some a then 1 else 0)
  have hl:(∑ y,if cell (xbA Q y).1=some a then
      xbz Finset.univ (fun p (_:Fin 3) => q p) y else 0) =
      ∑ y,xbz Finset.univ (fun p (_:Fin 3) => q p) y *
        (if xal Q cell ((xby Q y).1)
          ((xby Q y).2.1)=some a then 1 else 0):=by
    apply Finset.sum_congr rfl
    intro y _
    rw [xfe]
    dsimp only [xal]
    split_ifs <;> simp_all
  rw [hl,h]
  unfold xbu xam
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he:xal Q cell c e=some a
  · simp only [he,ite_true,mul_one]
    rw [← Finset.mul_sum,xdz,mul_one]
  · simp [he]
open Classical in
theorem xkp {A:Type*} [DecidableEq A]
    (Q:Finset ℕ) (hQ : ∀ p∈Q,p.Prime) {N:ℕ} (hN:N ≠ 0)
    (hcut : ∀ p∈Q,N < p) (cell:ℕ→ Option A) (a:A) :
    |xbu (xag Q) (xag Q)
        (xal Q cell) a -
      xam (xau (fun p:Q => 1/(2*(p.val:ℝ))))
        (fun y => cell (xah Q y)) a| ≤ 9/(8*N:ℝ):=by
  let S:Set ℕ:={n | cell n=some a}
  have h:=xhl Q hQ hN hcut S Set.univ
  have fc (x:Q→ Bool):xcB Q Set.univ x=1:=by
    rw [xiP]
    simp only [Set.mem_univ,ite_true,xft]
  have ha:(∑ x,if (xbL Q x).1∈S∧
      (xbL Q x).2∈Set.univ then
        xbr (fun p:Q => 1/(p.val:ℝ)) x else 0) =
      xam (xau (fun p:Q => 1/(2*(p.val:ℝ))))
        (fun y => cell (xah Q y)) a:=by
    have hj:=xiQ Q (fun p:Q => 1/(p.val:ℝ)) S Set.univ
    have hm:=xiR Q S
    simp_rw [fc,mul_one] at hj
    have heq:(∑ x,if (xbL Q x).1∈S∧
        (xbL Q x).2∈Set.univ then
          xbr (fun p:Q => 1/(p.val:ℝ)) x else 0) =
        ∑ x,xau (fun p:Q => 1/(p.val:ℝ)) x*xcB Q S x:=by
      convert! hj.symm using 1
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> rfl
    calc
      _ = _:=heq
      _ = _:=hm
      _ = _:=by
        unfold xam
        apply Finset.sum_congr rfl
        intro y _
        dsimp only [S,Set.mem_ofPred_eq]
        split_ifs <;> rfl
  have hi:(∑ y,if (xbA Q y).1∈S∧
      (xbA Q y).2∈Set.univ then
        xbz Finset.univ
          (fun (p:Q) (_:Fin 3) => 1/(4*(p.val:ℝ))) y else 0) =
      xbu (xag Q) (xag Q)
        (xal Q cell) a:=by
    simp only [Set.mem_univ,and_true,S,Set.mem_ofPred_eq]
    exact xkn Q _ cell a
  have hh : |xam (xau (fun p:Q => 1/(2*(p.val:ℝ))))
        (fun y => cell (xah Q y)) a -
      xbu (xag Q) (xag Q)
        (xal Q cell) a| ≤ 9/(8*N:ℝ):=by
    convert! h using 1
    convert! congrArg abs (congrArg₂ (fun x y:ℝ => x - y) ha.symm hi.symm) using 1
    congr 4 <;> funext x <;> split_ifs <;> rfl
  rwa [abs_sub_comm] at hh
end
section
open Filter Finset
open scoped Topology
open Classical in
theorem xgl {D:Type*} [DecidableEq D]
    (Q:Finset ℕ) (B q:ℕ) (lower upper:D→ℝ)
    (ai : ∀ d e s,s∈Set.Ioc (lower d) (upper d)→
      s∈Set.Ioc (lower e) (upper e)→ d=e)
    (w:(Q→ Bool)→ℝ) (d:D) (r:(ZMod q)ˣ) :
    xam w (fun x => xaA B q lower upper (xah Q x)) (d,r) =
      ∑ x:Q→ Bool,if Real.log (xah Q x)/B∈Set.Ioc (lower d) (upper d)∧
          (xah Q x:ZMod q)=r then w x else 0:=by
  unfold xam
  apply sum_congr rfl
  intro x _
  simp only [xco B q lower upper ai]
open Classical in
theorem xgh
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay) :
    ∃ M C:ℝ,0≤M∧0 < C∧∀ᶠ B:ℕ in atTop,
      ∀ (D:Type*) [DecidableEq D],∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ)→
      ∀ lower upper:D→ℝ,
      (∀ d e s,s∈Set.Ioc (lower d) (upper d)→ s∈Set.Ioc (lower e) (upper e)→ d=e)→
      (∀ d,1/4≤lower d)→(∀ d,lower d≤upper d)→(∀ d,upper d≤16/5)→
      ∀ d:D,∀ r:(ZMod q)ˣ,
      xbu (xag (xab B))
        (xag (xab B))
        (xal (xab B) (xaA B q lower upper)) (d,r) ≤
        M*(upper d - lower d)/q.totient+C*(B:ℝ)^(-(80:ℝ)) +
          9/(8*(xae B:ℝ)):=by
  obtain ⟨M,C,hM0,hC,aa⟩ :=xeF hSD hSW hM hMP
    (Or.inr rfl:(1/2:ℝ)=1/4∨(1/2:ℝ)=1/2)
  refine ⟨M,C,hM0,hC,?_⟩
  filter_upwards [aa,eventually_ge_atTop 1] with B ah hB
  intro D _ q _ hq lower upper ai bf ax ap d r
  have hcut : ∀ p∈xab B,xae B < p:=by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2
  have hN:xae B ≠ 0:=pow_ne_zero _ (by omega)
  have he:=xkp (xab B) (xaW B)
    hN hcut (xaA B q lower upper) (d,r)
  rw [xgl _ B q lower upper ai] at he
  have hw:(fun p:xab B => 1/(2*(p.val:ℝ))) =
      (fun p:xab B => (1/2:ℝ)/p.val):=by
    funext p
    ring
  rw [hw] at he
  have hb:=ah (lower d) (upper d) (bf d) (ax d) (ap d) q hq r
  have he':=(abs_le.mp he).2
  linarith
end
section
open Filter Finset
open scoped Topology
noncomputable def xdg (M C T:ℝ) (B:ℕ) (m mass:ℝ):ℝ:=
  8*(T*((B:ℝ)^(-(1/10:ℝ))+1/xaN B)^(1/4:ℝ)) *
      (M+(C*(B:ℝ)^(-(80:ℝ))+9/(8*(xae B:ℝ)))/m) +
    4*((2*(C*(B:ℝ)^(-(80:ℝ)))+(C*(B:ℝ)^(-(80:ℝ)))^2 +
      9/(8*(xae B:ℝ)))/(m*m))*mass
open Classical in
theorem xmd
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay) :
    ∃ M C T:ℝ,0≤M∧0 < C∧0 < T∧∀ᶠ B:ℕ in atTop,
      ∀ (D:Type*) [Fintype D] [DecidableEq D],
      ∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ)→
      ∀ lower upper:D→ℝ,
      (∀ d e s,s∈Set.Ioc (lower d) (upper d)→ s∈Set.Ioc (lower e) (upper e)→ d=e)→
      (∀ d,1/2≤lower d)→(∀ d,lower d≤upper d)→(∀ d,upper d≤16/5)→
      ∀ δ:ℝ,0 < δ→(∀ d,upper d - lower d = δ)→
      ∀ f:(xab B→ Bool)→ℝ,
      let m:=δ/(q.totient:ℝ)
      let U:=xaO (xar (xab B)) (fun _ => m)
        (xaR (xab B) (xaA B q lower upper)) f
      (∑ a:D × (ZMod q)ˣ,m*(U a - xai (fun r => U (a.1,r)))^2) ≤
        xdg M C T B m (∑ _a:D × (ZMod q)ˣ,m) *
          ∑ x,xar (xab B) x*f x^2:=by
  obtain ⟨v,_,_,H,C₀,bB,aB⟩ :=xkc hSD hSW hM
  obtain ⟨M₁,C₁,ac,cJ,aT⟩ :=xgi hSD hSW hM hMP
  obtain ⟨M₂,C₂,ad,cK,aW⟩ :=xgh hSD hSW hM hMP
  obtain ⟨T,hT,av⟩ :=xgv hM
  let M:=M₁+M₂
  let C:=C₀+C₁+C₂
  have hM0:0≤M:=add_nonneg ac ad
  have hC:0 < C:=by dsimp [C]; positivity
  have ag : ∀ᶠ B:ℕ in atTop,(B:ℝ)^(-(1/10:ℝ))≤1/4:=by
    have ht:=(tendsto_rpow_neg_atTop (by norm_num:(0:ℝ) < 1/10)).comp
      tendsto_natCast_atTop_atTop
    exact (ht.eventually (eventually_lt_nhds (by norm_num:(0:ℝ) < 1/4))).mono
      (fun _ h => h.le)
  refine ⟨M,C,T,hM0,hC,hT,?_⟩
  filter_upwards [aB,aT,aW,av,ag,eventually_ge_atTop 2]
    with B dR cf cv cF br hB
  intro D _ _ q _ hq lower upper ai bf ax ap δ hδ az f
  let m:=δ/(q.totient:ℝ)
  let E:=C*(B:ℝ)^(-(80:ℝ))
  let κ:=9/(8*(xae B:ℝ))
  let A:=M+(E+κ)/m
  let low:=xcp (xab B) B ((B:ℝ)^(-(1/10:ℝ)))
  let profile (c:xab B→ Bool) (d:D):=
    xbm (xaP v (1/4) H B)
      ((B:ℝ)^(-(1/10:ℝ))) (lower d) (upper d)
      (Real.log (xah (xab B) c)/B)/q.totient
  have hφ:(0:ℝ) < q.totient:=by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hm:0 < m:=div_pos hδ hφ
  have hE:0≤E:=mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg B) _)
  have hκ:0 ≤ κ:=by dsimp [κ]; positivity
  have hA:0≤A:=add_nonneg hM0 (div_nonneg (add_nonneg hE hκ) hm.le)
  have hAM:A*m=M*m+E+κ:=by dsimp [A]; field_simp; ring
  have hN:xae B ≠ 0:=pow_ne_zero _ (by omega)
  have hcut : ∀ p∈xab B,xae B < p:=by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2
  have hmar : ∀ a:D × (ZMod q)ˣ,
      xbu (xag (xab B))
        (xag (xab B))
        (xal (xab B) (xaA B q lower upper)) a≤A*m:=by
    rintro ⟨d,r⟩
    have hb:=cv D q hq lower upper ai (fun d => by linarith [bf d])
      ax ap d r
    rw [az d] at hb
    have hMC:M₂*δ/(q.totient:ℝ)≤M*m:=by
      have hle:M₂≤M:=by dsimp [M]; linarith
      simpa only [m,mul_div_assoc] using
        mul_le_mul_of_nonneg_right hle (div_nonneg hδ.le hφ.le)
    have hEC:C₂*(B:ℝ)^(-(80:ℝ))≤E:=by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg B) _)
      dsimp [C]
      linarith
    rw [hAM]
    linarith
  have hcom : ∀ e,low e→∀ a:D × (ZMod q)ˣ,
      xam (xag (xab B))
        (fun c => xal (xab B) (xaA B q lower upper) c e) a≤A*m:=by
    intro e he
    rintro ⟨d,r⟩
    have he' : xcp (xab B) B (1/4) e:=le_trans he br
    have hb:=cf D q hq lower upper ai bf ax ap e he' d r
    rw [az d] at hb
    have hMC:M₁*δ/(q.totient:ℝ)≤M*m:=by
      have hle:M₁≤M:=by dsimp [M]; linarith
      simpa only [m,mul_div_assoc] using
        mul_le_mul_of_nonneg_right hle (div_nonneg hδ.le hφ.le)
    have hEC:C₁*(B:ℝ)^(-(80:ℝ))≤E:=by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg B) _)
      dsimp [C]
      linarith
    rw [hAM]
    linarith
  have hloc : ∀ c d r,
      |xbn (xag (xab B))
          (xal (xab B) (xaA B q lower upper)) low c (d,r) -
        profile c d| ≤ E:=by
    intro c d r
    refine (dR D q hq lower upper ai ap c d r).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg B) _)
    dsimp [C]
    linarith
  have hout:=xlD (xab B)
    (xaW B) hN hcut (xaA B q lower upper) low profile hm hA hE
    hmar hcom hloc f
  have hσ:xbv (xag (xab B)) low ≤
      T*((B:ℝ)^(-(1/10:ℝ))+1/xaN B)^(1/4:ℝ):=
    cF _ (Real.rpow_nonneg (Nat.cast_nonneg B) _) (br.trans (by norm_num))
  have hin:0 ≤ ∑ x,xar (xab B) x*f x^2:=
    sum_nonneg (fun x _ => mul_nonneg (xcD _ (xaW B) x) (sq_nonneg _))
  refine hout.trans (mul_le_mul_of_nonneg_right ?_ hin)
  change 8*xbv (xag (xab B)) low*A+_ ≤ _
  dsimp only [xdg]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hσ (by norm_num:(0:ℝ)≤8)) hA) le_rfl
end
section
open Filter
open scoped Topology
noncomputable def xdh (M C T:ℝ) (B:ℕ):ℝ:=
  8*(T*((B:ℝ)^(-(1/10:ℝ))+1/xaN B)^(1/4:ℝ)) *
    (M+C*(B:ℝ)^(-(77:ℝ))+(9/8:ℝ)*(B:ℝ)^(-(997:ℝ))) +
  12*(2*C*(B:ℝ)^(-(74:ℝ))+C^2*(B:ℝ)^(-(154:ℝ)) +
    (9/8:ℝ)*(B:ℝ)^(-(994:ℝ)))
theorem xdO {B:ℕ} (hB:0 < B) :
    9/(8*(xae B:ℝ))=(9/8:ℝ)*(B:ℝ)^(-(1000:ℝ)):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  rw [Real.rpow_neg hB0.le]
  norm_num [xae,Real.rpow_natCast]
  ring
theorem xmN (M C T:ℝ) {B:ℕ} (hB:0 < B) :
    xdg M C T B ((B:ℝ)^(-(3:ℝ))) 3 =
      xdh M C T B:=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hdiv (a b:ℝ):(B:ℝ)^a/(B:ℝ)^b=(B:ℝ)^(a - b):=
    (Real.rpow_sub hB0 a b).symm
  have am:(C*(B:ℝ)^(-(80:ℝ))+9/(8*(xae B:ℝ))) /
      (B:ℝ)^(-(3:ℝ))=C*(B:ℝ)^(-(77:ℝ)) +
        (9/8:ℝ)*(B:ℝ)^(-(997:ℝ)):=by
    rw [xdO hB,add_div,mul_div_assoc,mul_div_assoc,hdiv,hdiv]
    norm_num only [show (-(80:ℝ)) - -3 = -77 by norm_num,
      show (-(1000:ℝ)) - -3 = -997 by norm_num]
  have hs:((B:ℝ)^(-(3:ℝ)))*(B:ℝ)^(-(3:ℝ)) =
      (B:ℝ)^(-(6:ℝ)):=by rw [← Real.rpow_add hB0]; congr 1; norm_num
  have hp:(C*(B:ℝ)^(-(80:ℝ)))^2=C^2*(B:ℝ)^(-(160:ℝ)):=by
    rw [mul_pow,← Real.rpow_mul_natCast hB0.le]
    congr 2
    norm_num
  have ar:(2*(C*(B:ℝ)^(-(80:ℝ))) +
      (C*(B:ℝ)^(-(80:ℝ)))^2+9/(8*(xae B:ℝ))) /
      ((B:ℝ)^(-(3:ℝ))*(B:ℝ)^(-(3:ℝ))) =
      2*C*(B:ℝ)^(-(74:ℝ))+C^2*(B:ℝ)^(-(154:ℝ)) +
        (9/8:ℝ)*(B:ℝ)^(-(994:ℝ)):=by
    rw [hs,hp,xdO hB,add_div,add_div,← mul_assoc]
    simp only [mul_div_assoc,hdiv]
    norm_num only [show (-(80:ℝ)) - -6 = -74 by norm_num,
      show (-(160:ℝ)) - -6 = -154 by norm_num,
      show (-(1000:ℝ)) - -6 = -994 by norm_num]
  unfold xdg xdh
  rw [am,ar]
  ring
theorem xmO {M C T m mass:ℝ} {B:ℕ}
    (hC:0≤C) (hT:0≤T) (hB:0 < B)
    (hm:(B:ℝ)^(-(3:ℝ)) ≤ m) (ei:0 ≤ mass) (bb:mass≤3) :
    xdg M C T B m mass≤xdh M C T B:=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hm0:0 < (B:ℝ)^(-(3:ℝ)):=Real.rpow_pos_of_pos hB0 _
  have fy:0 < m:=hm0.trans_le hm
  have hE:0≤C*(B:ℝ)^(-(80:ℝ)):=by positivity
  have hκ:0≤9/(8*(xae B:ℝ)):=by positivity
  have h1:=div_le_div_of_nonneg_left (add_nonneg hE hκ) hm0 hm
  have hnum:0≤2*(C*(B:ℝ)^(-(80:ℝ))) +
      (C*(B:ℝ)^(-(80:ℝ)))^2+9/(8*(xae B:ℝ)):=by positivity
  have h2:=div_le_div_of_nonneg_left hnum
    (mul_pos hm0 hm0) (mul_self_le_mul_self hm0.le hm)
  have hR:0≤1/xaN B:=one_div_nonneg.mpr
    (div_nonneg (Nat.cast_nonneg B) (mul_nonneg (by norm_num) (Real.log_natCast_nonneg B)))
  have aH:0≤(B:ℝ)^(-(1/10:ℝ))+1/xaN B:=
    add_nonneg (Real.rpow_nonneg hB0.le _) hR
  have av:0≤8*(T*((B:ℝ)^(-(1/10:ℝ)) +
      1/xaN B)^(1/4:ℝ)):=
    mul_nonneg (by norm_num) (mul_nonneg hT (Real.rpow_nonneg aH _))
  rw [← xmN M C T hB]
  unfold xdg
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) av
  · exact mul_le_mul
      (mul_le_mul_of_nonneg_left h2 (by norm_num)) bb
      ei
      (mul_nonneg (by norm_num) (div_nonneg hnum (mul_nonneg hm0.le hm0.le)))
end
section
open Filter Finset
open scoped Topology
noncomputable def xaa (m₁ B:ℕ):ℕ:=
  m₁ * ⌈((5/2:ℝ)*(B:ℝ)^(11/10:ℝ))/m₁⌉₊
noncomputable def xac (n:ℕ):ℝ:=(5/2:ℝ)/n
noncomputable def xad (n:ℕ) (i:Fin n):ℝ:=
  1/2+(i.val:ℝ)*xac n
noncomputable def xaf (n:ℕ) (i:Fin n):ℝ:=
  1/2+((i.val:ℝ)+1)*xac n
theorem xaF {m₁ B:ℕ} (hm:0 < m₁) (hB:0 < B) :
    0 < xaa m₁ B:=by
  apply Nat.mul_pos hm
  apply Nat.ceil_pos.mpr
  exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by exact_mod_cast hB) _))
    (by exact_mod_cast hm)
theorem xhT {m₁:ℕ} (hm:0 < m₁) (B:ℕ) :
    (xaa m₁ B:ℝ)≤(5/2:ℝ)*(B:ℝ)^(11/10:ℝ)+m₁:=by
  have hm0:(0:ℝ) < m₁:=by exact_mod_cast hm
  have h:=(Nat.ceil_lt_add_one (show 0≤((5/2:ℝ) *
      (B:ℝ)^(11/10:ℝ))/m₁ by positivity)).le
  have h':=mul_le_mul_of_nonneg_left h hm0.le
  simpa only [xaa,Nat.cast_mul,mul_add,mul_one,
    mul_div_cancel₀ _ hm0.ne'] using h'
theorem xek {m₁:ℕ} (hm:0 < m₁) :
    ∀ᶠ B:ℕ in atTop,(xaa m₁ B:ℝ)≤(B:ℝ)^2:=by
  have ag:Tendsto (fun B:ℕ =>
      ((5/2:ℝ)*(B:ℝ)^(11/10:ℝ)+m₁)/(B:ℝ)^2) atTop (𝓝 0):=by
    have h₁:=((xlK (by norm_num:(11/10:ℝ) < 2)).comp
      tendsto_natCast_atTop_atTop).const_mul (5/2:ℝ)
    have h₂:Tendsto (fun B:ℕ => (m₁:ℝ)/(B:ℝ)^2) atTop (𝓝 0):=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num:(2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def,Real.rpow_two,add_div,mul_div_assoc,add_zero,mul_zero] using h₁.add h₂
  filter_upwards [ag.eventually (eventually_lt_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 0] with B br hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  exact (xhT hm B).trans
    ((div_lt_one (by positivity:(0:ℝ) < (B:ℝ)^2)).mp br).le
theorem xaI {n:ℕ} (hn:0 < n):0 < xac n:=
  div_pos (by norm_num) (by exact_mod_cast hn)
theorem xbD (n:ℕ) (i:Fin n):xaf n i - xad n i=xac n:=by
  unfold xaf xad
  ring
theorem xel (n:ℕ) (i:Fin n):1/2≤xad n i:=by
  unfold xad xac
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by positivity))
theorem xem {n:ℕ} (hn:0 < n) (i:Fin n):xaf n i≤3:=by
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn
  have hi:(i.val:ℝ)+1≤n:=by exact_mod_cast i.isLt
  have h:=mul_le_mul_of_nonneg_right hi (xaI hn).le
  have heq:(n:ℝ)*xac n=5/2:=by
    unfold xac
    field_simp
  unfold xaf
  linarith
theorem xcH {n:ℕ} (hn:0 < n) (i j:Fin n) (s:ℝ)
    (hi:s∈Set.Ioc (xad n i) (xaf n i))
    (hj:s∈Set.Ioc (xad n j) (xaf n j)):i=j:=by
  apply Fin.ext
  have al:=xaI hn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hij:(i.val:ℝ)+1≤j.val:=by exact_mod_cast hlt
    have hle:xaf n i≤xad n j:=by
      unfold xaf xad
      nlinarith
    exact (not_lt_of_ge (hi.2.trans hle)) hj.1
  · have hji:(j.val:ℝ)+1≤ i.val:=by exact_mod_cast hgt
    have hle:xaf n j≤xad n i:=by
      unfold xaf xad
      nlinarith
    exact (not_lt_of_ge (hj.2.trans hle)) hi.1
theorem xhX {n q:ℕ} [NeZero q] (hn:0 < n) :
    (∑ _a:Fin n × (ZMod q)ˣ,xac n/(q.totient:ℝ))=5/2:=by
  have hn0:(n:ℝ) ≠ 0:=by exact_mod_cast hn.ne'
  have hq0:(q.totient:ℝ) ≠ 0:=by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,
    ZMod.card_units_eq_totient,Nat.cast_mul,xac]
  field_simp
theorem xen {n q B:ℕ} [NeZero q] (hB:0 < B)
    (hn:0 < n) (hnB:(n:ℝ)≤(B:ℝ)^2) (hqB:q≤B) :
    (B:ℝ)^(-(3:ℝ))≤xac n/(q.totient:ℝ):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn
  have hq0:(0:ℝ) < q.totient:=by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hφ:(q.totient:ℝ)≤B:=by exact_mod_cast (Nat.totient_le q).trans hqB
  have aC:(n:ℝ)*q.totient≤(B:ℝ)^3:=by
    calc
      _≤(B:ℝ)^2*B:=mul_le_mul hnB hφ hq0.le (by positivity)
      _ = _:=by ring
  rw [Real.rpow_neg hB0.le]
  rw [Real.rpow_ofNat]
  unfold xac
  rw [div_div,← one_div]
  apply (div_le_div_iff₀ (by positivity:(0:ℝ) < (B:ℝ)^3)
    (mul_pos hn0 hq0)).mpr
  nlinarith [pow_pos hB0 3]
end
section
open Filter Finset
open scoped Topology
noncomputable def xas (m₁ B q:ℕ)
    (f:(xab B→ Bool)→ℝ) :
    Fin (xaa m₁ B) × (ZMod q)ˣ→ℝ:=
  xaO (xar (xab B))
    (fun _ => xac (xaa m₁ B)/(q.totient:ℝ))
    (xaR (xab B)
      (xaA B q (xad (xaa m₁ B))
        (xaf (xaa m₁ B)))) f
open Classical in
theorem xkZ
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay) :
    ∃ M C T:ℝ,0≤M∧0 < C∧0 < T∧
      ∀ m₁:ℕ,0 < m₁→∀ᶠ B:ℕ in atTop,
      ∀ q:ℕ,[NeZero q]→ q≤B→
      ∀ f:(xab B→ Bool)→ℝ,
      (∑ a:Fin (xaa m₁ B) × (ZMod q)ˣ,
        (xac (xaa m₁ B)/(q.totient:ℝ)) *
          (xas m₁ B q f a -
            xai (fun r => xas m₁ B q f (a.1,r)))^2) ≤
        xdh M C T B * ∑ x,xar (xab B) x*f x^2:=by
  obtain ⟨M,C,T,hM0,hC,hT,aa⟩ :=xmd hSD hSW hM hMP
  refine ⟨M,C,T,hM0,hC,hT,?_⟩
  intro m₁ bt
  filter_upwards [aa,xek bt,eventually_ge_atTop 1]
    with B ah hnB hB
  intro q _ hq f
  have ae:0 < B:=by omega
  have hn:=xaF bt ae
  have hqB:(q:ℝ)≤(B:ℝ)^(100:ℝ):=by
    have eK:(1:ℝ)≤B:=by exact_mod_cast hB
    calc
      (q:ℝ)≤B:=by exact_mod_cast hq
      _=(B:ℝ)^(1:ℝ):=(Real.rpow_one _).symm
      _ ≤ _:=Real.rpow_le_rpow_of_exponent_le eK (by norm_num)
  have hδ:=xaI hn
  have bS:=ah (Fin (xaa m₁ B)) q hqB
    (xad (xaa m₁ B)) (xaf (xaa m₁ B))
    (xcH hn) (xel _)
    (fun i => by linarith [xbD _ i])
    (fun i => (xem hn i).trans (by norm_num))
    (xac (xaa m₁ B)) hδ (xbD _) f
  have bb:=xhX (q:=q) hn
  have herr:=xmO (M:=M) hC.le hT.le ae
    (xen ae hn hnB hq)
    (show 0 ≤ ∑ _a:Fin (xaa m₁ B) × (ZMod q)ˣ,
      xac (xaa m₁ B)/(q.totient:ℝ) by rw [bb]; norm_num)
    (show (∑ _a:Fin (xaa m₁ B) × (ZMod q)ˣ,
      xac (xaa m₁ B)/(q.totient:ℝ))≤3 by rw [bb]; norm_num)
  have hin:0 ≤ ∑ x,xar (xab B) x*f x^2:=
    sum_nonneg (fun x _ => mul_nonneg (xcD _ (xaW B) x) (sq_nonneg _))
  exact bS.trans (mul_le_mul_of_nonneg_right herr hin)
end
section
open Filter Finset
open scoped Topology
open Classical in
theorem xfW
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay) :
    ∃ K:ℝ,0 < K∧∀ m₁:ℕ,0 < m₁→∀ᶠ B:ℕ in atTop,
      ∀ q:ℕ,[NeZero q]→ q≤B→
      ∀ f:(xab B→ Bool)→ℝ,
      (∑ a:Fin (xaa m₁ B) × (ZMod q)ˣ,
        (xac (xaa m₁ B)/(q.totient:ℝ)) *
          xas m₁ B q f a^2) ≤
        K * ∑ x,xar (xab B) x*f x^2:=by
  obtain ⟨M,C,hM0,hC,aa⟩ :=xeF hSD hSW hM hMP
    (Or.inr rfl:(1/2:ℝ)=1/4∨(1/2:ℝ)=1/2)
  refine ⟨M+C+1,by positivity,?_⟩
  intro m₁ bt
  filter_upwards [aa,xek bt,eventually_ge_atTop 1]
    with B ah hnB hB
  intro q _ hq f
  have ae:0 < B:=by omega
  have hn:=xaF bt ae
  let n:=xaa m₁ B
  let m:=xac n/(q.totient:ℝ)
  let cell:=xaA B q (xad n) (xaf n)
  have hφ:(0:ℝ) < q.totient:=by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hm:0 < m:=div_pos (xaI hn) hφ
  have hB1:(1:ℝ)≤B:=by exact_mod_cast hB
  have hqB:(q:ℝ)≤(B:ℝ)^(100:ℝ):=by
    calc
      (q:ℝ)≤B:=by exact_mod_cast hq
      _=(B:ℝ)^(1:ℝ):=(Real.rpow_one _).symm
      _ ≤ _:=Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  have hmin:=xen ae hn hnB hq
  have hE:C*(B:ℝ)^(-(80:ℝ))≤C*m:=by
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num:(-(80:ℝ)) ≤ -3)).trans hmin
  have hmar (a:Fin n × (ZMod q)ˣ) :
      (∑ x,xar (xab B) x *
        xaR (xab B) cell x a)≤(M+C+1)*m:=by
    rcases a with ⟨d,r⟩
    rw [xlE]
    have hw:(fun p:xab B => (1/(p.val:ℝ))/2) =
        (fun p:xab B => (1/2:ℝ)/p.val):=by funext p; ring
    rw [hw]
    change xam _ (fun x => xaA B q (xad n) (xaf n)
      (xah (xab B) x)) (d,r) ≤ _
    rw [xgl _ B q _ _ (xcH hn)]
    have hb:=ah (xad n d) (xaf n d)
      ((by norm_num:(1/4:ℝ)≤1/2).trans (xel n d))
      (by linarith [xbD n d,xaI hn])
      ((xem hn d).trans (by norm_num)) q hqB r
    rw [xbD] at hb
    have heq:M*xac n/(q.totient:ℝ)=M*m:=by dsimp [m]; ring
    rw [heq] at hb
    nlinarith
  exact xiY (xar (xab B)) (fun _ => m)
    (xaR (xab B) cell)
    (xcD _ (xaW B)) (fun _ => hm)
    (xlF _ cell) (by positivity) hmar
    (xlG _ cell) f
end
section
open Finset
noncomputable def xaJ (P:Finset ℕ):Finset ℕ:=
  P.powerset.image (fun A => ∏ p∈A,p)
noncomputable def xaZ (P:Finset ℕ) (g:(P→ Bool)→ℝ)
    (S:Finset ℕ):ℝ:=g (fun p => decide (p.val∈S))
theorem xmV (P:Finset ℕ) (S:P.powerset) :
    xah P (xbx P S) = ∏ p∈S.val,p:=by
  rw [xdS]
  congr 1
  ext p
  by_cases hp:p∈P
  · simp [xba,xbx,hp]
  · have hs:p ∉ S.val:=fun hs => hp (mem_powerset.mp S.property hs)
    simp [xba,hp,hs]
theorem xjw (P:Finset ℕ) (S:P.powerset) :
    xar P (xbx P S) =
      xaq P (fun p => 1/(p:ℝ)) S.val:=
by
  simpa only [xar,xau] using
    xdA P (fun p:ℕ => 1/(p:ℝ)) S
theorem xoe (P:Finset ℕ) (g:Finset ℕ→ℝ) (F:ℕ→ℝ) :
    (∑ n∈xaJ P,xaX P g n*F n) =
      ∑ S∈P.powerset,xaq P (fun p => 1/(p:ℝ)) S*g S *
        ∑ A∈P.powerset,xcw S A*F (∏ p∈A,p):=by
  classical
  unfold xaX xcU
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  rw [sum_eq_single (∏ p∈A,p)]
  · simp
    ring
  · intro n _ hn
    simp [Ne.symm hn]
  · intro hn
    exact False.elim (hn (mem_image.mpr ⟨A,hA,rfl⟩))
theorem xod (P:Finset ℕ)
    (g:(P→ Bool)→ℝ) (F:ℕ→ℝ) :
    (∑ n∈xaJ P,
      xaX P (xaZ P g) n*F n) =
      ∑ x:P→ Bool,xar P x*g x *
        ∑ y:P→ Bool,xbe x y*F (xah P y):=by
  classical
  rw [xoe]
  rw [← (xbx P).sum_comp]
  simp_rw [← (xbx P).sum_comp
    (fun y => xbe _ y*F (xah P y))]
  simp_rw [xjw,xfs,xmV]
  rw [← sum_coe_sort P.powerset]
  apply sum_congr rfl
  intro S _
  rw [sum_coe_sort P.powerset
    (fun A => xcw S.val A*F (∏ p∈A,p))]
  rfl
theorem xgP {A:Type*} [Fintype A] [DecidableEq A]
    (P:Finset ℕ) (g:(P→ Bool)→ℝ) (cell:ℕ→ Option A)
    (μ:A→ℝ) (a:A) (hμ:μ a ≠ 0) :
    (∑ n∈xaJ P,if cell n=some a then
      xaX P (xaZ P g) n else 0) =
      μ a*xaO (xar P) μ (xaR P cell) g a:=by
  classical
  have h:=xod P g
    (fun n => if cell n=some a then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at h
  rw [h,xaO,mul_div_cancel₀ _ hμ]
  apply sum_congr rfl
  intro x _
  unfold xaR xam
  ring
theorem xdd {m₁ B q:ℕ} [NeZero q]
    (hm:0 < m₁) (hB:0 < B) (g:(xab B→ Bool)→ℝ)
    (a:Fin (xaa m₁ B) × (ZMod q)ˣ) :
    (∑ n∈xaJ (xab B),
      if xaA B q (xad (xaa m₁ B))
        (xaf (xaa m₁ B)) n=some a then
        xaX (xab B) (xaZ (xab B) g) n
      else 0) =
      (xac (xaa m₁ B)/(q.totient:ℝ))*
        xas m₁ B q g a:=by
  apply xgP
  exact (div_pos (xaI (xaF hm hB))
    (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))).ne'
end
section
open Finset
theorem xmQ {q:ℕ} [NeZero q] (h:ZMod q) (n:ℕ) :
    ZMod.stdAddChar (h*(n:ZMod q))=xap ((n:ℝ)*h.val/q):=by
  conv_lhs => rw [← ZMod.natCast_zmod_val h,← Nat.cast_mul,xoH]
  push_cast
  congr 1
  ring
theorem xiB {D:Type*} [Fintype D] [DecidableEq D]
    {B q:ℕ} [NeZero q] (lower upper:D→ℝ)
    (ai : ∀ d e s,s∈Set.Ioc (lower d) (upper d)→
      s∈Set.Ioc (lower e) (upper e)→ d=e)
    (s:Finset ℕ) (J:Finset D) (c:ℕ→ℂ) (h:ZMod q) (ν:ℝ)
    (aw : ∀ n∈s,c n ≠ 0→∃ i∈J,∃ r:(ZMod q)ˣ,
      xaA B q lower upper n=some (i,r)) :
    (∑ n∈s,c n*xap ((n:ℝ)*(h.val/(q:ℝ)+ν))) =
      xax (fun r => ∑ i∈J,∑ n∈s,
        if xaA B q lower upper n=some (i,r)
        then c n*xap ((n:ℝ)*ν) else 0) h:=by
  classical
  unfold xax
  simp only [mul_sum]
  simp_rw [sum_comm (s:=J) (t:=s)]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  by_cases hc:c n=0
  · simp [hc]
  obtain ⟨i,hi,r,hr⟩ :=aw n hn hc
  have hmod:=((xco B q lower upper ai n i r).mp hr).2
  have hone:(∑ t:(ZMod q)ˣ,∑ j∈J,
      ZMod.stdAddChar (h*(t:ZMod q))*
        (if xaA B q lower upper n=some (j,t)
        then c n*xap ((n:ℝ)*ν) else 0)) =
        ZMod.stdAddChar (h*(r:ZMod q))*(c n*xap ((n:ℝ)*ν)):=by
    simp only [hr,Option.some.injEq,Prod.mk.injEq]
    rw [sum_eq_single r]
    · rw [sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · exact fun hni => False.elim (hni hi)
    · intro t _ htr
      simp [Ne.symm htr]
    · simp
  rw [hone,← hmod,xmQ]
  rw [show (n:ℝ)*(h.val/(q:ℝ)+ν)=(n:ℝ)*h.val/q+(n:ℝ)*ν by ring,
    xeV]
  ring
end
section
open MeasureTheory
noncomputable def xbM (a b:ℝ) (F:ℝ→ℂ):ℂ:=
  (∫ x in a..b,F x)/(b-a:ℝ)
theorem xfm {a b M:ℝ} {F:ℝ→ℂ}
    (hab:a < b) (hF : ∀ x∈Set.Icc a b,‖F x‖ ≤ M) :
    ‖xbM a b F‖ ≤ M:=by
  rw [xbM,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hab)]
  apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
  have hh:=intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=a) (b:=b) (f:=F) (C:=M) (fun x hx =>
      hF x (Set.uIcc_of_le hab.le ▸ Set.uIoc_subset_uIcc hx))
  simpa only [abs_of_pos (sub_pos.mpr hab)] using hh
theorem xii {a b A x:ℝ} {F:ℝ→ℂ}
    (hab:a < b) (hF:IntervalIntegrable F volume a b)
    (hosc : ∀ y∈Set.Icc a b,‖F x-F y‖ ≤ A) :
    ‖F x-xbM a b F‖ ≤ A:=by
  have he:F x-xbM a b F =
      (∫ y in a..b,F x-F y)/(b-a:ℝ):=by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hF,
      intervalIntegral.integral_const]
    simp only [xbM,Complex.real_smul]
    push_cast
    have habc:(b:ℂ)-(a:ℂ) ≠ 0:=by exact_mod_cast (sub_pos.mpr hab).ne'
    field_simp [habc]
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hab)]
  apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=a) (b:=b) (f:=fun y => F x-F y) (C:=A) (fun y hy =>
      hosc y (Set.uIcc_of_le hab.le ▸ Set.uIoc_subset_uIcc hy))
  simpa only [abs_of_pos (sub_pos.mpr hab)] using h
theorem xfl {a b L x:ℝ} {F:ℝ→ℂ}
    (hab:a < b) (hL:0≤L) (hF:IntervalIntegrable F volume a b)
    (hx:x∈Set.Icc a b)
    (hLip : ∀ u∈Set.Icc a b,∀ v∈Set.Icc a b,
      ‖F u-F v‖ ≤ L*|u-v|) :
    ‖F x-xbM a b F‖ ≤ L*(b-a):=by
  apply xii hab hF
  intro y hy
  apply (hLip x hx y hy).trans
  apply mul_le_mul_of_nonneg_left _ hL
  exact abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
end
section
open Finset MeasureTheory
theorem xgO {A:Type*} [DecidableEq A]
    (P:Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (g:Finset ℕ→ℝ) (hg : ∀ S ⊆ P,|g S| ≤ 1)
    (cell:ℕ→ Option A) (a:A) (F:ℕ→ℂ) (c:ℂ) (E:ℝ)
    (hosc : ∀ n∈xaJ P,cell n=some a→‖F n-c‖ ≤ E) :
    ‖(∑ n∈xaJ P,if cell n=some a then
        (xaX P g n:ℂ)*F n else 0) -
      ((∑ n∈xaJ P,if cell n=some a then
        xaX P g n else 0):ℝ)*c‖ ≤
      E * ∑ n∈xaJ P,if cell n=some a then
        xbW P (1/2) n else 0:=by
  classical
  have he:(∑ n∈xaJ P,if cell n=some a then
        (xaX P g n:ℂ)*F n else 0) -
      ((∑ n∈xaJ P,if cell n=some a then
        xaX P g n else 0):ℝ)*c =
      ∑ n∈xaJ P,if cell n=some a then
        (xaX P g n:ℂ)*(F n-c) else 0:=by
    simp only [Complex.ofReal_sum,apply_ite,Complex.ofReal_zero,
      sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    by_cases hn:cell n=some a
    · simp only [hn,ite_true]
      ring
    · simp only [hn,ite_false,zero_mul,sub_self]
  rw [he,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n hn
  by_cases aS:cell n=some a
  · simp only [aS,ite_true,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (xgN hP hg n) (hosc n hn aS)
      (norm_nonneg _) ((abs_nonneg _).trans (xgN hP hg n))).trans_eq
        (mul_comm _ _)
  · simp [aS]
theorem xkX {m₁ B q:ℕ} [NeZero q]
    (hm:0 < m₁) (hB:0 < B)
    (g:(xab B→ Bool)→ℝ) (hg : ∀ x,|g x| ≤ 1)
    (a:Fin (xaa m₁ B) × (ZMod q)ˣ)
    (F:ℝ→ℂ) {L:ℝ} (hL:0≤L)
    (hF:IntervalIntegrable F volume (xad (xaa m₁ B) a.1)
      (xaf (xaa m₁ B) a.1))
    (hLip : ∀ u∈Set.Icc (xad (xaa m₁ B) a.1)
        (xaf (xaa m₁ B) a.1),
      ∀ v∈Set.Icc (xad (xaa m₁ B) a.1)
        (xaf (xaa m₁ B) a.1),‖F u-F v‖ ≤ L*|u-v|) :
    let n:=xaa m₁ B
    let cell:=xaA B q (xad n) (xaf n)
    let μ:=xac n/(q.totient:ℝ)
    ‖(∑ k∈xaJ (xab B),if cell k=some a then
        (xaX (xab B) (xaZ (xab B) g) k:ℂ)*
          F (Real.log k/B) else 0) -
      (μ*xas m₁ B q g a:ℝ)*
        xbM (xad n a.1) (xaf n a.1) F‖ ≤
      (L*xac n)*μ*xas m₁ B q (fun _ => 1) a:=by
  classical
  dsimp only
  let n:=xaa m₁ B
  let cell:=xaA B q (xad n) (xaf n)
  have hn:=xaF hm hB
  have az:=xbD n a.1
  have hab:xad n a.1 < xaf n a.1:=by
    linarith [xaI hn]
  have h:=xgO (xab B) (xaW B)
    (xaZ (xab B) g) (fun S _ => hg _) cell a
    (fun k => F (Real.log k/B))
    (xbM (xad n a.1) (xaf n a.1) F)
    (L*xac n) (by
      intro k _ hk
      have hx:=(xco B q (xad n) (xaf n)
        (xcH hn) k a.1 a.2).mp hk
      have herr:=xfl hab hL hF
        (Set.Ioc_subset_Icc_self hx.1) hLip
      rwa [az] at herr)
  rw [xdd hm hB] at h
  have hone:(∑ k∈xaJ (xab B),if cell k=some a then
      xbW (xab B) (1/2) k else 0) =
      (xac n/(q.totient:ℝ))*xas m₁ B q (fun _ => 1) a:=by
    have hh:=xdd hm hB (fun _ => 1) a
    have he:xaZ (xab B) (fun _ => 1)=(fun _ => 1):=rfl
    rw [he] at hh
    simpa only [xeO] using hh
  rw [hone] at h
  exact h.trans_eq (by ring)
end
section
open Finset
theorem xer {ι:Type*} [DecidableEq ι]
    {q:ℕ} [NeZero q] (J:Finset ι) {δ M:ℝ}
    (_hδ:0 ≤ δ) (_hM:0≤M) (U:ι→(ZMod q)ˣ→ℝ)
    (v:(ZMod q)ˣ→ℂ)
    (hv : ∀ r,‖v r‖ ≤ δ*M*(∑ i∈J,U i r)) :
    (∑ h:ZMod q,‖xax v h/(q.totient:ℂ)‖^2) ≤
      ((q:ℝ)/(q.totient:ℝ))*((J.card:ℝ)*δ)*M^2*
        (∑ i∈J,∑ r:(ZMod q)ˣ,(δ/(q.totient:ℝ))*U i r^2):=by
  have hφ:0 < (q.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hper (r:(ZMod q)ˣ) : ‖v r‖^2 ≤
      δ^2*M^2*(J.card:ℝ)*(∑ i∈J,U i r^2):=by
    have ap:0 ≤ δ*M*(∑ i∈J,U i r):=(norm_nonneg _).trans (hv r)
    have hsq:=(sq_le_sq₀ (norm_nonneg _) ap).mpr (hv r)
    have hc:(∑ i∈J,U i r)^2≤(J.card:ℝ)*(∑ i∈J,U i r^2):=by
      simpa using sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) (fun i => U i r)
    calc
      ‖v r‖^2≤(δ*M)^2*(∑ i∈J,U i r)^2:=by simpa only [mul_pow] using hsq
      _≤(δ*M)^2*((J.card:ℝ)*(∑ i∈J,U i r^2)):=
        mul_le_mul_of_nonneg_left hc (sq_nonneg _)
      _ = _:=by ring
  rw [xlw]
  calc
    _≤((q:ℝ)/(q.totient:ℝ))*((1/(q.totient:ℝ))*
        ∑ r:(ZMod q)ˣ,δ^2*M^2*(J.card:ℝ)*(∑ i∈J,U i r^2)):=by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sum_le_sum (fun r _ => hper r)) (by positivity))
        (by positivity)
    _ = _:=by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro r _
      ring
end
section
open Finset MeasureTheory
noncomputable def xbo (m B q:ℕ) [NeZero q]
    (g:(xab B→ Bool)→ℝ) (F:ℝ→ℂ)
    (i:Fin (xaa m B)) (r:(ZMod q)ˣ):ℂ:=
  ∑ k∈xaJ (xab B),
    if xaA B q (xad (xaa m B))
      (xaf (xaa m B)) k=some (i,r) then
      (xaX (xab B) (xaZ (xab B) g) k:ℂ)*
        F (Real.log k/B) else 0
noncomputable def xbG (m B q:ℕ) [NeZero q]
    (g:(xab B→ Bool)→ℝ) (F:ℝ→ℂ)
    (i:Fin (xaa m B)) (r:(ZMod q)ˣ):ℂ:=
  ((xac (xaa m B)/(q.totient:ℝ))*xas m B q g (i,r):ℝ)*
    xbM (xad (xaa m B) i)
      (xaf (xaa m B) i) F
theorem xlh {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B)
    (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (hg : ∀ x,|g x| ≤ 1)
    (F:ℝ→ℂ) {L:ℝ} (hL:0≤L)
    (hF : ∀ i∈J,IntervalIntegrable F volume
      (xad (xaa m B) i) (xaf (xaa m B) i))
    (hLip : ∀ i∈J,∀ u∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),
      ∀ v∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),‖F u-F v‖ ≤ L*|u-v|) :
    (∑ h:ZMod q,‖xax
      (fun r => ∑ i∈J,xbo m B q g F i r) h -
        xax (fun r => ∑ i∈J,xbG m B q g F i r) h‖^2) ≤
      ((q:ℝ)/(q.totient:ℝ))*((J.card:ℝ)*xac (xaa m B))*
        (L*xac (xaa m B))^2*
        (∑ i∈J,∑ r:(ZMod q)ˣ,
          (xac (xaa m B)/(q.totient:ℝ))*
            xas m B q (fun _ => 1) (i,r)^2):=by
  classical
  let δ:=xac (xaa m B)
  let U:=fun i r => xas m B q (fun _ => 1) (i,r)
  let e:=fun r => (q.totient:ℂ)*
    (∑ i∈J,(xbo m B q g F i r-xbG m B q g F i r))
  have hδ:0 < δ:=xaI (xaF hm hB)
  have hφ:0 < (q.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have he (r:(ZMod q)ˣ) : ‖e r‖ ≤ δ*(L*δ)*(∑ i∈J,U i r):=by
    have af (i:Fin (xaa m B)) (hi:i∈J) :
        ‖xbo m B q g F i r-xbG m B q g F i r‖ ≤
          (L*δ)*(δ/(q.totient:ℝ))*U i r:=
      xkX hm hB g hg (i,r) F hL (hF i hi) (hLip i hi)
    calc
      ‖e r‖ = (q.totient:ℝ)*‖∑ i∈J,
          (xbo m B q g F i r-xbG m B q g F i r)‖:=by
        simp only [e,norm_mul,Complex.norm_natCast]
      _≤(q.totient:ℝ)*∑ i∈J,
          ‖xbo m B q g F i r-xbG m B q g F i r‖:=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hφ.le
      _≤(q.totient:ℝ)*∑ i∈J,(L*δ)*(δ/(q.totient:ℝ))*U i r:=
        mul_le_mul_of_nonneg_left (sum_le_sum af) hφ.le
      _ = δ*(L*δ)*(∑ i∈J,U i r):=by
        rw [← mul_sum]
        field_simp
  have hb:=xer J hδ.le (mul_nonneg hL hδ.le) U e he
  have hid (h:ZMod q):xax e h/(q.totient:ℂ) =
      xax (fun r => ∑ i∈J,xbo m B q g F i r) h -
      xax (fun r => ∑ i∈J,xbG m B q g F i r) h:=by
    have hφc:(q.totient:ℂ) ≠ 0:=by exact_mod_cast hφ.ne'
    unfold xax
    simp only [e,sum_sub_distrib,mul_sub]
    rw [← sum_sub_distrib,sum_div]
    conv_rhs => rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro r _
    field_simp
  simpa only [hid,δ,U] using hb
end
section
open MeasureTheory
noncomputable def xaz (w:ℝ→ℝ) (B N ω:ℝ) (x:ℝ):ℂ:=
  xcr w ω (Real.exp (B*x)/N)
noncomputable def xew (w w' : ℝ→ℝ) (B N ω:ℝ) (x:ℝ):ℂ:=
  xcT w w' ω (Real.exp (B*x)/N)*(B*(Real.exp (B*x)/N):ℝ)
theorem xfI {w w' : ℝ→ℝ} {B N ω x:ℝ}
    (hw:HasDerivAt w (w' (Real.exp (B*x)/N)) (Real.exp (B*x)/N)) :
    HasDerivAt (xaz w B N ω)
      (xew w w' B N ω x) x:=by
  have hz:=(((hasDerivAt_id x).const_mul B).exp).div_const N
  have hh:=(xjY (ξ:=ω) hw).scomp x hz
  convert! hh using 1
  change xcT w w' ω (Real.exp (B*x)/N) *
    (B*(Real.exp (B*x)/N):ℝ) = _
  simp only [xcT,Complex.real_smul,id_eq,mul_one]
  push_cast
  ring
theorem xex (w:ℝ→ℝ) (B N ω x:ℝ) :
    ‖xaz w B N ω x‖ = |w (Real.exp (B*x)/N)|:=
  xlA w ω _
theorem xkF {w w' : ℝ→ℝ} {B N ω x b M D:ℝ}
    (hB:0≤B) (hN:0 < N) (hM:0≤M) (hD:0≤D)
    (hb:Real.exp (B*x)/N≤b)
    (hw : |w (Real.exp (B*x)/N)| ≤ M)
    (hw' : |w' (Real.exp (B*x)/N)| ≤ D) :
    ‖xew w w' B N ω x‖ ≤
      (D+2*Real.pi*|ω| * M)*(B*b):=by
  have hz:0≤Real.exp (B*x)/N:=(div_pos (Real.exp_pos _) hN).le
  have he:=(xlz w w' ω (Real.exp (B*x)/N)).trans
    (add_le_add hw' (mul_le_mul_of_nonneg_left hw (by positivity)))
  rw [xew,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hB hz)]
  exact mul_le_mul he (mul_le_mul_of_nonneg_left hb hB) (mul_nonneg hB hz) (by positivity)
theorem xkG {w w' : ℝ→ℝ} {B N ω a b R M D:ℝ}
    (hB:0≤B) (hN:0 < N) (hM:0≤M) (hD:0≤D)
    (hw : ∀ t,HasDerivAt w (w' t) t)
    (aa : ∀ x∈Set.Icc a b,Real.exp (B*x)/N≤R)
    (ff : ∀ t,|w t| ≤ M) (fe : ∀ t,|w' t| ≤ D)
    {u v:ℝ} (hu:u∈Set.Icc a b) (hv:v∈Set.Icc a b) :
    ‖xaz w B N ω u-xaz w B N ω v‖ ≤
      ((D+2*Real.pi*|ω| * M)*(B*R))*|u-v|:=by
  have hh:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (_hx:x∈Set.Icc a b) => (xfI (ω:=ω) (hw _)).hasDerivWithinAt)
    (fun x hx => xkF (ω:=ω) hB hN hM hD (aa x hx)
      (ff _) (fe _)) (convex_Icc a b) hv hu
  simpa only [Real.norm_eq_abs] using hh
theorem xkH (w:ℝ→ℝ) {B N j X k ξ:ℝ}
    (hB:B ≠ 0) (hN:N ≠ 0) (hk:0 < k) :
    xaz w B N (ξ*N/(j*X)) (Real.log k/B) =
      (w (k/N):ℂ)*xap (ξ*k/(j*X)):=by
  unfold xaz xcr
  rw [mul_div_cancel₀ _ hB,Real.exp_log hk]
  congr 2
  field_simp
end
section
open Finset
theorem xhS {n:ℕ} (hn:0 < n) {x:ℝ}
    (hx:x∈Set.Ioc (1/2:ℝ) 3) :
    ∃ i:Fin n,x∈Set.Ioc (xad n i) (xaf n i):=by
  let f:=fun i:ℕ => (1/2:ℝ)+(i:ℝ)*xac n
  have hend:f n=3:=by
    dsimp [f,xac]
    field_simp
    ring
  have eW:f 0=1/2:=by simp [f]
  have hx' : x∈Set.Ioc (f 0) (f n):=by rwa [eW,hend]
  obtain ⟨i,hi,aS⟩ :=Set.mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc n f hx')
  refine ⟨⟨i,mem_range.mp hi⟩,?_⟩
  simpa only [f,xad,xaf,Nat.cast_add,Nat.cast_one] using aS
theorem xmf {P:Finset ℕ} (hP : ∀ p∈P,p.Prime)
    {k:ℕ} (hk:k∈xaJ P):0 < k:=by
  obtain ⟨A,hA,rfl⟩ :=mem_image.mp hk
  exact prod_pos (fun p hp => (hP p (mem_powerset.mp hA hp)).pos)
theorem xgp {P:Finset ℕ} (hP : ∀ p∈P,p.Prime)
    {q k:ℕ} (hq:q ≠ 0) (hcut : ∀ p∈P,q < p)
    (hk:k∈xaJ P):k.Coprime q:=by
  obtain ⟨A,hA,rfl⟩ :=mem_image.mp hk
  rw [Nat.coprime_prod_left_iff]
  intro p hp
  have hpP:=mem_powerset.mp hA hp
  apply (hP p hpP).coprime_iff_not_dvd.mpr
  intro hdiv
  exact (not_le_of_gt (hcut p hpP)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hdiv)
end
section
open Filter Finset
open scoped Topology
noncomputable def xbb (m B:ℕ):ℕ:=
  ⌈((5/2:ℝ)*(B:ℝ)^(11/10:ℝ))/m⌉₊
noncomputable def xci (m k:ℕ) (a:Fin m × Fin k):ℝ:=
  xad (m*k) (finProdFinEquiv a)
noncomputable def xcS (m k:ℕ) (a:Fin m × Fin k):ℝ:=
  xaf (m*k) (finProdFinEquiv a)
theorem xjU (m k:ℕ) (a:Fin m × Fin k) :
    xcS m k a - xci m k a=xac (m*k):=xbD _ _
theorem xjM (m k:ℕ) (a:Fin m × Fin k) :
    1/2≤xci m k a:=xel _ _
theorem xjS {m k:ℕ} (hm:0 < m) (hk:0 < k) (a:Fin m × Fin k) :
    xcS m k a≤3:=xem (Nat.mul_pos hm hk) _
theorem xfF {m k:ℕ} (hm:0 < m) (hk:0 < k)
    (a b:Fin m × Fin k) (s:ℝ)
    (ha:s∈Set.Ioc (xci m k a) (xcS m k a))
    (hb:s∈Set.Ioc (xci m k b) (xcS m k b)):a=b:=
  finProdFinEquiv.injective (xcH (Nat.mul_pos hm hk) _ _ s ha hb)
theorem xjL {m k:ℕ} (hm:0 < m) (hk:0 < k)
    (d:Fin m) (i j:Fin k) :
    |xci m k (d,i) - xci m k (d,j)| ≤ xac m:=by
  have hm0:(0:ℝ) < m:=by exact_mod_cast hm
  have hk0:(0:ℝ) < k:=by exact_mod_cast hk
  have hi:(i.val:ℝ)≤k:=by exact_mod_cast i.isLt.le
  have hj:(j.val:ℝ)≤k:=by exact_mod_cast j.isLt.le
  have hi0:(0:ℝ)≤ i.val:=Nat.cast_nonneg _
  have hj0:(0:ℝ)≤j.val:=Nat.cast_nonneg _
  have heq:xci m k (d,i) - xci m k (d,j) =
      ((i.val:ℝ) - j.val)*xac (m*k):=by
    change (1/2+((i.val+k*d.val:ℕ):ℝ)*xac (m*k)) -
      (1/2+((j.val+k*d.val:ℕ):ℝ)*xac (m*k)) = _
    push_cast
    ring
  have hmul:(k:ℝ)*xac (m*k)=xac m:=by
    unfold xac
    rw [Nat.cast_mul]
    field_simp
  rw [heq,abs_mul,abs_of_pos (xaI (Nat.mul_pos hm hk))]
  calc
    _≤(k:ℝ)*xac (m*k):=by
      apply mul_le_mul_of_nonneg_right _ (xaI (Nat.mul_pos hm hk)).le
      exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
    _ = _:=hmul
theorem xjT {m k:ℕ} (hm:0 < m) (hk:0 < k) :
    (∑ _a:Fin m × Fin k,xac (m*k))=5/2:=by
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin]
  unfold xac
  field_simp
theorem xfh {m B:ℕ} (hm:0 < m) :
    (5/2:ℝ)*(B:ℝ)^(11/10:ℝ)≤xaa m B:=by
  have hm0:(0:ℝ) < m:=by exact_mod_cast hm
  have h:=mul_le_mul_of_nonneg_left
    (Nat.le_ceil (((5/2:ℝ)*(B:ℝ)^(11/10:ℝ))/m)) hm0.le
  simpa only [xaa,Nat.cast_mul,mul_div_cancel₀ _ hm0.ne'] using h
theorem xhW {m B:ℕ} (hm:0 < m) (hB:1≤B) :
    xac (xaa m B)≤(5/2:ℝ)/B:=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast (show 0 < B by omega)
  have hB1:(1:ℝ)≤B:=by exact_mod_cast hB
  have hr:(B:ℝ)≤(B:ℝ)^(11/10:ℝ):=by
    conv_lhs => rw [← Real.rpow_one (B:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  have hn:(B:ℝ)≤xaa m B:=by
    calc
      _≤(5/2:ℝ)*(B:ℝ)^(11/10:ℝ):=by nlinarith
      _ ≤ _:=xfh hm
  unfold xac
  exact div_le_div_of_nonneg_left (by norm_num) hB0 hn
end
section
open Filter Finset
open scoped Topology
theorem xoX (q:ℕ) :
    (q.totient:ℝ)=q*∏ p∈q.primeFactors,(1-1/(p:ℝ)):=by
  have h:=congrArg (fun x:ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors q)
  simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,
    Rat.cast_one,Rat.cast_inv,one_div] using h
theorem xhk (hMP:PI.xay) :
    ∃ K:ℝ,0 < K∧∀ᶠ B:ℕ in atTop,∀ q:ℕ,
      0 < q→ q≤B^15→(q:ℝ)≤K*Real.log B*q.totient:=by
  let κ:=Real.exp (-Real.eulerMascheroniConstant)/2
  have hκ:0 < κ:=half_pos (Real.exp_pos _)
  have hlim:=hMP.comp ((tendsto_pow_atTop (by decide:(15:ℕ) ≠ 0)).comp
    tendsto_natCast_atTop_atTop)
  have ag:=hlim.eventually (eventually_ge_nhds (show κ < Real.exp (-Real.eulerMascheroniConstant) by
    dsimp [κ]; linarith [Real.exp_pos (-Real.eulerMascheroniConstant)]))
  refine ⟨15/κ,by positivity,?_⟩
  filter_upwards [ag,eventually_ge_atTop 2] with B eD hB
  intro q hq hqB
  have hB1:(1:ℝ)≤B:=by exact_mod_cast (by omega:1≤B)
  have hlog:0≤Real.log ((B:ℝ)^15):=Real.log_nonneg (one_le_pow₀ hB1)
  have hset:q.primeFactors ⊆ Nat.primesLE (B^15):=by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hqB,Nat.prime_of_mem_primeFactors hp⟩
  have aC:(∏ p∈Nat.primesLE (B^15),(1-1/(p:ℝ))) ≤
      ∏ p∈q.primeFactors,(1-1/(p:ℝ)):=by
    apply prod_le_prod_of_subset_of_le_one hset
    · intro p hp
      have hp1:(1:ℝ)≤p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp1)
    · intro p _ _
      exact sub_le_self _ (by positivity)
  have eC : κ≤Real.log ((B:ℝ)^15)*
      ∏ p∈Nat.primesLE (B^15),(1-1/(p:ℝ)):=by
    simpa only [Function.comp_def,← Nat.cast_pow,Nat.floor_natCast,← xds] using eD
  have hh:=eC.trans (mul_le_mul_of_nonneg_left aC hlog)
  have hh':=mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg q:(0:ℝ)≤q)
  have hh'' : (q:ℝ)*κ≤(15*Real.log B)*q.totient:=by
    refine hh'.trans_eq ?_
    rw [xoX,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    ring
  calc
    _≤((15*Real.log B)*q.totient)/κ:=(le_div_iff₀ hκ).mpr hh''
    _ = _:=by ring
end
section
open Filter Finset
open scoped Topology
noncomputable def xcn (j Q:ℕ):ℝ:=
  ∑ q∈ Icc 1 Q,(1/(q.totient:ℝ))*((j*q:ℕ)/(Nat.totient (j*q):ℝ))
theorem xkv
    (hMP:PI.xay) :
    ∃ K:ℝ,0 < K∧∀ᶠ B:ℕ in atTop,∀ j Q:ℕ,
      0 < j→0 < Q→ j*Q≤B^15→
      xcn j Q≤K^2*(Real.log B)^2*(1+15*Real.log B):=by
  obtain ⟨K,hK,aa⟩ :=xhk hMP
  refine ⟨K,hK,?_⟩
  filter_upwards [aa,eventually_ge_atTop 2] with B ah hB
  intro j Q hj hQ aq
  have hlog:0≤Real.log (B:ℝ):=Real.log_nonneg (by exact_mod_cast (by omega:1≤B))
  have cN:Q≤B^15:=(Nat.le_mul_of_pos_left Q hj).trans aq
  have bw (q:ℕ) (hq:q∈ Icc 1 Q) :
      (1/(q.totient:ℝ))*((j*q:ℕ)/(Nat.totient (j*q):ℝ)) ≤
        (K^2*(Real.log B)^2)*(1/(q:ℝ)):=by
    have hq0:0 < q:=(mem_Icc.mp hq).1
    have hjq:0 < j*q:=Nat.mul_pos hj hq0
    have hqB:q≤B^15:=(mem_Icc.mp hq).2.trans cN
    have hjqB:j*q≤B^15:=(Nat.mul_le_mul_left j (mem_Icc.mp hq).2).trans aq
    have hqφ:(0:ℝ) < q.totient:=by exact_mod_cast (Nat.totient_pos.mpr hq0)
    have dS:(0:ℝ) < (j*q).totient:=by exact_mod_cast (Nat.totient_pos.mpr hjq)
    have eG:(0:ℝ) < q:=by exact_mod_cast hq0
    have am:1/(q.totient:ℝ)≤K*Real.log B/q:=by
      apply (div_le_div_iff₀ hqφ eG).mpr
      simpa only [one_mul] using ah q hq0 hqB
    have ar:((j*q:ℕ):ℝ)/(Nat.totient (j*q):ℝ)≤K*Real.log B:=
      (div_le_iff₀ dS).mpr (ah (j*q) hjq hjqB)
    exact (mul_le_mul am ar (by positivity) (div_nonneg (mul_nonneg hK.le hlog) (Nat.cast_nonneg q))).trans_eq (by ring)
  have hsum:(∑ q∈ Icc 1 Q,1/(q:ℝ))≤1+Real.log Q:=by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using
      harmonic_le_one_add_log Q
  have fx:Real.log (Q:ℝ)≤15*Real.log B:=by
    have hh:=Real.log_le_log (by exact_mod_cast hQ:(0:ℝ) < Q)
      (show (Q:ℝ)≤(B:ℝ)^15 by exact_mod_cast cN)
    simpa only [Real.log_pow,Nat.cast_ofNat] using hh
  calc
    _ ≤ ∑ q∈ Icc 1 Q,(K^2*(Real.log B)^2)*(1/(q:ℝ)):=sum_le_sum bw
    _=(K^2*(Real.log B)^2)*(∑ q∈ Icc 1 Q,1/(q:ℝ)):=(mul_sum _ _ _).symm
    _ ≤ _:=mul_le_mul_of_nonneg_left (hsum.trans (by linarith)) (by positivity)
theorem xkw
    (hMP:PI.xay) {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ B:ℕ in atTop,∀ j Q:ℕ,0 < j→0 < Q→ j*Q≤B^15→
      xcn j Q≤(B:ℝ)^ε:=by
  obtain ⟨K,hK,aa⟩ :=xkv hMP
  have hlim:=(((xdc 2 hε).add
    ((xdc 3 hε).const_mul 15)).const_mul (K^2)).comp
      tendsto_natCast_atTop_atTop
  simp only [mul_zero,add_zero] at hlim
  filter_upwards [aa,hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 0] with B ah ag hB
  intro j Q hj hQ aq
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  refine (ah j Q hj hQ aq).trans ?_
  apply (div_le_one (Real.rpow_pos_of_pos hB0 ε)).mp
  convert! ag using 1
  simp only [Function.comp_def,Real.rpow_ofNat]
  ring
end
section
open Filter Finset
open scoped Topology
theorem xcI {m B:ℕ} (hm:0 < m) (hB:0 < B) :
    (B:ℝ)*xac (xaa m B)≤(B:ℝ)^(-(1/10:ℝ)):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hn:=xaF hm hB
  have hn0:(0:ℝ) < xaa m B:=by exact_mod_cast hn
  have hp:=Real.rpow_pos_of_pos hB0 (11/10:ℝ)
  have al:xac (xaa m B)≤1/(B:ℝ)^(11/10:ℝ):=by
    unfold xac
    apply (div_le_div_iff₀ hn0 hp).mpr
    simpa only [one_mul] using xfh (B:=B) hm
  calc
    _≤(B:ℝ)*(1/(B:ℝ)^(11/10:ℝ)):=mul_le_mul_of_nonneg_left al hB0.le
    _ = _:=by
      rw [mul_one_div]
      calc
        (B:ℝ)/(B:ℝ)^(11/10:ℝ)=(B:ℝ)^(1:ℝ)/(B:ℝ)^(11/10:ℝ):=by rw [Real.rpow_one]
        _ = _:=by rw [← Real.rpow_sub hB0]; norm_num
theorem xkg
    (hMP:PI.xay) {η:ℝ} (hη:0 < η) :
    ∃ ε:ℕ→ℝ,Tendsto ε atTop (𝓝 0)∧
      ∀ m:ℕ,0 < m→∀ᶠ B:ℕ in atTop,
      ∀ (j Q:ℕ) (T:ℝ),0 < j→0 < Q→0≤T→η*T≤j→ j*Q≤B^15→
      (T/j)*xcn j Q*
        ((B:ℝ)*xac (xaa m B)+(B:ℝ)^(-(1/200:ℝ))) ≤ ε B:=by
  let ε:=fun B:ℕ => (1/η)*((B:ℝ)^(-(1/20:ℝ))+(B:ℝ)^(-(1/400:ℝ)))
  refine ⟨ε,?_,?_⟩
  · have h₁:=(tendsto_rpow_neg_atTop (by norm_num:(0:ℝ) < 1/20)).comp tendsto_natCast_atTop_atTop
    have h₂:=(tendsto_rpow_neg_atTop (by norm_num:(0:ℝ) < 1/400)).comp tendsto_natCast_atTop_atTop
    simpa only [ε,Function.comp_def,add_zero,mul_zero] using (h₁.add h₂).const_mul (1/η)
  · intro m hm
    filter_upwards [xkw hMP (by norm_num:(0:ℝ) < 1/400),
      eventually_ge_atTop 1] with B hden hB
    intro j Q T hj hQ hT hlag aq
    have hB1:(1:ℝ)≤B:=by exact_mod_cast hB
    have hB0:(0:ℝ) < B:=lt_of_lt_of_le zero_lt_one hB1
    have hj0:(0:ℝ) < j:=by exact_mod_cast hj
    have cy:T/(j:ℝ)≤1/η:=by
      apply (div_le_div_iff₀ hj0 hη).mpr
      nlinarith
    have ct:(B:ℝ)^(1/400:ℝ)*
        ((B:ℝ)*xac (xaa m B)+(B:ℝ)^(-(1/200:ℝ))) ≤
        (B:ℝ)^(-(1/20:ℝ))+(B:ℝ)^(-(1/400:ℝ)):=by
      calc
        _≤(B:ℝ)^(1/400:ℝ)*
            ((B:ℝ)^(-(1/10:ℝ))+(B:ℝ)^(-(1/200:ℝ))):=by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hB0.le _)
          exact add_le_add (xcI (B:=B) hm (by omega)) (le_refl _)
        _=(B:ℝ)^(-(39/400:ℝ))+(B:ℝ)^(-(1/400:ℝ)):=by
          rw [mul_add,← Real.rpow_add hB0,← Real.rpow_add hB0]
          norm_num
        _ ≤ _:=add_le_add (Real.rpow_le_rpow_of_exponent_le hB1
          (by norm_num:(-(39/400:ℝ)) ≤ -(1/20))) (le_refl _)
    have dE:0≤xcn j Q:=by
      unfold xcn
      positivity
    have ek:0≤(B:ℝ)*xac (xaa m B)+(B:ℝ)^(-(1/200:ℝ)):=by
      unfold xac
      positivity
    calc
      _≤(1/η)*(B:ℝ)^(1/400:ℝ)*
          ((B:ℝ)*xac (xaa m B)+(B:ℝ)^(-(1/200:ℝ))):=
        mul_le_mul_of_nonneg_right
          (mul_le_mul cy (hden j Q hj hQ aq) dE (by positivity)) ek
      _ ≤ ε B:=by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ct (by positivity)
end
section
open Finset Filter
open scoped Topology
noncomputable def xaQ (n:ℕ) (l u:ℝ):Finset (Fin n):=
  univ.filter (fun i => xad n i≤u∧l≤xaf n i)
theorem xln {n:ℕ} {l u x:ℝ} {i:Fin n}
    (hx:x∈Set.Icc l u) (hi:x∈Set.Ioc (xad n i) (xaf n i)) :
    i∈xaQ n l u:=by
  simp only [xaQ,mem_filter,mem_univ,true_and]
  exact ⟨hi.1.le.trans hx.2,hx.1.trans hi.2⟩
theorem xfL {n:ℕ} (hn:0 < n) {l u:ℝ} (hlu:l≤u) :
    ((xaQ n l u).card:ℝ)*xac n≤u-l+2*xac n:=by
  classical
  let J:=xaQ n l u
  have hδ:=xaI hn
  by_cases hJ:J.Nonempty
  · let a:=J.min' hJ
    let b:=J.max' hJ
    have ha:a∈J:=min'_mem J hJ
    have hb:b∈J:=max'_mem J hJ
    have hab:a≤b:=min'_le J b hb
    have cQ:J.card≤b.val+1-a.val:=by
      have eX:J.image Fin.val ⊆ Icc a.val b.val:=by
        intro k hk
        obtain ⟨i,hi,rfl⟩ :=mem_image.mp hk
        exact mem_Icc.mpr ⟨min'_le J i hi,le_max' J i hi⟩
      have hc:=card_le_card eX
      rwa [card_image_of_injective J Fin.val_injective,Nat.card_Icc] at hc
    have hcR:(J.card:ℝ)≤(b.val:ℝ)+1-a.val:=by
      calc
        (J.card:ℝ)≤((b.val+1-a.val:ℕ):ℝ):=by exact_mod_cast cQ
        _ = _:=by rw [Nat.cast_sub (show a.val≤b.val+1 by omega),Nat.cast_add,Nat.cast_one]
    have ha' : l≤xaf n a:=(mem_filter.mp ha).2.2
    have hb' : xad n b≤u:=(mem_filter.mp hb).2.1
    have hlen:=mul_le_mul_of_nonneg_right hcR hδ.le
    dsimp [xad,xaf] at ha' hb'
    dsimp [J] at hlen
    nlinarith
  · have he:J = ∅:=not_nonempty_iff_eq_empty.mp hJ
    change (J.card:ℝ)*xac n ≤ _
    rw [he,card_empty,Nat.cast_zero,zero_mul]
    linarith
theorem xiC {a b:ℝ} (ha:0 < a) (hab:a≤b) :
    ∀ᶠ B:ℕ in atTop,∀ N:ℝ,0 < N→
      Real.log N∈Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B)→
      ∀ k:ℕ,a < (k:ℝ)/N→(k:ℝ)/N≤b→
        Real.log k/B∈Set.Ioc (1/2:ℝ) 3:=by
  have hb:0 < b:=ha.trans_le hab
  have hlo : ∀ᶠ B:ℕ in atTop,-Real.log a < (3/10:ℝ)*B:=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:(0:ℝ) < 3/10)).eventually_gt_atTop _
  have hhi : ∀ᶠ B:ℕ in atTop,Real.log b≤(1/2:ℝ)*B:=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:(0:ℝ) < 1/2)).eventually_ge_atTop _
  filter_upwards [hlo,hhi,eventually_gt_atTop 0] with B hloB hhiB hB
  intro N hN hlog k hklo hkhi
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hk0:(0:ℝ) < k:=(mul_pos ha hN).trans ((lt_div_iff₀ hN).mp hklo)
  have hloK:=Real.log_lt_log (mul_pos ha hN) ((lt_div_iff₀ hN).mp hklo)
  have hhiK:=Real.log_le_log hk0 ((div_le_iff₀ hN).mp hkhi)
  rw [Real.log_mul ha.ne' hN.ne'] at hloK
  rw [Real.log_mul hb.ne' hN.ne'] at hhiK
  exact ⟨(lt_div_iff₀ hB0).mpr (by nlinarith [hlog.1]),
    (div_le_iff₀ hB0).mpr (by nlinarith [hlog.2])⟩
end
section
open Finset
theorem xks (S:Finset ℤ) {a b:ℝ} (hab:a≤b)
    (hS : ∀ m∈S,a≤(m:ℝ)∧(m:ℝ)≤b) :
    (S.card:ℝ)≤b-a+1:=by
  classical
  by_cases hne:S.Nonempty
  · let lo:=S.min' hne
    let hi:=S.max' hne
    have hlo:lo∈S:=min'_mem S hne
    have hhi:hi∈S:=max'_mem S hne
    have hord:lo≤hi:=min'_le S hi hhi
    have hc:S.card≤(hi-lo+1).toNat:=by
      have hs:S ⊆ Icc lo hi:=fun m hm => mem_Icc.mpr ⟨min'_le S m hm,le_max' S m hm⟩
      have he:hi+1-lo=hi-lo+1:=by ring
      simpa only [Int.card_Icc,he] using card_le_card hs
    have hz:0≤hi-lo+1:=by omega
    have cc:(S.card:ℝ)≤(hi:ℝ)-(lo:ℝ)+1:=by
      have hh:(S.card:ℤ)≤hi-lo+1:=by
        have hh:=Int.ofNat_le.mpr hc
        simpa only [Int.toNat_of_nonneg hz] using hh
      exact_mod_cast hh
    exact cc.trans (by linarith [(hS lo hlo).1,(hS hi hhi).2])
  · have he:=not_nonempty_iff_eq_empty.mp hne
    simp only [he,card_empty,Nat.cast_zero]
    linarith
theorem xeu {B t L U:ℝ} (hB:0 < B) (ht:0 < t)
    (hLU:L≤U) {n:ℕ} (hn:0 < n) (S:Finset ℤ) (i:Fin n) :
    ((S.filter (fun (m:ℤ) => i∈xaQ n
      (((m:ℝ)*t+L)/B) (((m:ℝ)*t+U)/B))).card:ℝ) ≤
        (B*xac n+U-L)/t+1:=by
  classical
  let a:=(B*xad n i-U)/t
  let b:=(B*xaf n i-L)/t
  have hab:a≤b:=by
    apply (div_le_div_iff_of_pos_right ht).mpr
    have az:=xbD n i
    nlinarith [xaI hn]
  have hbnd:=xks
    (S.filter (fun (m:ℤ) => i∈xaQ n (((m:ℝ)*t+L)/B) (((m:ℝ)*t+U)/B))) hab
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
  have hw:=xbD n i
  field_simp
  nlinarith
end
section
open Finset MeasureTheory
theorem xjx {B j Q:ℕ} [NeZero j]
    (hQ:Q≤B^12) (X:ℝ) (F W:ℝ→ℂ) (a:ℕ+→ℂ) :
    xdb B j X Q F W a =
      (1/(j:ℂ))*∑ q∈xbp Q,a q*
        ∑ r:ZMod (j*(q:ℕ)),if r.val.Coprime (q:ℕ) then
          ∫ ξ:ℝ,F ((r.val:ℝ)/(j*(q:ℕ):ℕ)+ξ/((j:ℝ)*X))*W ξ else 0:=by
  classical
  have hf:(xbp (B^12)).filter (fun q:ℕ+ => (q:ℕ)≤Q)=xbp Q:=by
    ext q
    simp only [mem_filter,xdL]
    exact ⟨And.right,fun h =>⟨h.trans hQ,h⟩⟩
  unfold xdb
  rw [← sum_filter,hf]
  congr 1
  apply sum_congr rfl
  intro q _
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  split_ifs <;> simp only [mul_zero]
theorem xjy {B j Q:ℕ} [NeZero j]
    (hQ:Q≤B^12) (X:ℝ) (F W:ℝ→ℂ) (a:ℕ+→ℂ) (c:ℂ) :
    xdb B j X Q F (fun ξ => c*W ξ) a =
      (c/(j:ℂ))*∑ q∈xbp Q,a q*
        ∑ r:ZMod (j*(q:ℕ)),if r.val.Coprime (q:ℕ) then
          ∫ ξ:ℝ,W ξ*F ((r.val:ℝ)/(j*(q:ℕ):ℕ)+ξ/((j:ℝ)*X)) else 0:=by
  rw [xjx hQ]
  have hi (q:ℕ+) (r:ZMod (j*(q:ℕ))) :
      (∫ ξ:ℝ,F ((r.val:ℝ)/(j*(q:ℕ):ℕ)+ξ/((j:ℝ)*X))*(c*W ξ)) =
        c*(∫ ξ:ℝ,W ξ*F ((r.val:ℝ)/(j*(q:ℕ):ℕ)+ξ/((j:ℝ)*X))):=by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun ξ => by ring)
  simp_rw [hi]
  simp only [div_eq_mul_inv,mul_sum,mul_ite,mul_zero]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro r _
  split_ifs <;> ring
end
section
open Finset
theorem xiy {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (hcut:q≤xae B)
    {N l u:ℝ} (hN:0 < N)
    (g:(xab B→ Bool)→ℝ) (w:ℝ→ℝ) (h:ZMod q) (ν:ℝ)
    (aw : ∀ k∈xaJ (xab B),w (k/N) ≠ 0→
      Real.log k/B∈Set.Ioc (1/2:ℝ) 3∩Set.Icc l u) :
    (∑ k∈xaJ (xab B),
      (xaX (xab B) (xaZ (xab B) g) k*w (k/N):ℝ)*
        xap ((k:ℝ)*(h.val/(q:ℝ)+ν))) =
      xax (fun r => ∑ i∈xaQ (xaa m B) l u,
        xbo m B q g (xaz w B N (ν*N)) i r) h:=by
  classical
  let n:=xaa m B
  let P:=xab B
  let γ:=xaX P (xaZ P g)
  have hn:=xaF hm hB
  have bA (k:ℕ) (hk:k∈xaJ P)
      (hc:(γ k*w (k/N):ℝ) ≠ (0:ℂ)) :
      ∃ i∈xaQ n l u,∃ r:(ZMod q)ˣ,
        xaA B q (xad n) (xaf n) k=some (i,r):=by
    have hw:w (k/N) ≠ 0:=by intro hw; simp [hw] at hc
    obtain ⟨i,hi⟩ :=xhS hn (aw k hk hw).1
    have hcop:=xgp (xaW B) (NeZero.ne q)
      (fun p hp => hcut.trans_lt (by exact_mod_cast (mem_filter.mp hp).2)) hk
    refine ⟨i,xln (aw k hk hw).2 hi,ZMod.unitOfCoprime k hcop,?_⟩
    exact (xco B q (xad n) (xaf n)
      (xcH hn) k i _).mpr ⟨hi,rfl⟩
  have he:=xiB (B:=B) (xad n) (xaf n)
    (xcH hn) (xaJ P) (xaQ n l u)
    (fun k => ((γ k*w (k/N):ℝ):ℂ)) h ν bA
  rw [he]
  congr 1
  funext r
  apply sum_congr rfl
  intro i _
  unfold xbo
  apply sum_congr rfl
  intro k hk
  dsimp only [n,P,γ]
  by_cases hc:xaA B q (xad (xaa m B))
    (xaf (xaa m B)) k=some (i,r)
  · simp only [hc,ite_true]
    have hk0:(0:ℝ) < k:=by exact_mod_cast xmf (xaW B) hk
    have hlog:=xkH w (B:=(B:ℝ)) (N:=N)
      (j:=1) (X:=1) (k:=(k:ℝ)) (ξ:=ν) (by exact_mod_cast hB.ne') hN.ne' hk0
    simp only [mul_one,div_one] at hlog
    rw [hlog,Complex.ofReal_mul]
    ring_nf
  · simp only [hc,ite_false]
end
section
open Finset MeasureTheory
theorem xeA {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (g:(xab B→ Bool)→ℝ)
    (hg : ∀ x,|g x| ≤ 1) (F:ℝ→ℂ) (M:ℝ)
    (i:Fin (xaa m B)) (r:(ZMod q)ˣ)
    (hF : ∀ x∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),‖F x‖ ≤ M) :
    ‖xbo m B q g F i r‖ ≤
      M*(xac (xaa m B)/(q.totient:ℝ))*
        xas m B q (fun _ => 1) (i,r):=by
  let n:=xaa m B
  let cell:=xaA B q (xad n) (xaf n)
  have hh:=xgO (xab B) (xaW B)
    (xaZ (xab B) g) (fun _ _ => hg _) cell (i,r)
    (fun k => F (Real.log k/B)) 0 M (by
      intro k _ hk
      have hx:=(xco B q (xad n) (xaf n)
        (xcH (xaF hm hB)) k i r).mp hk
      simpa only [sub_zero] using hF _ (Set.Ioc_subset_Icc_self hx.1))
  have hone:=xdd hm hB (fun _ => 1) (i,r)
  change (∑ k∈xaJ (xab B),if cell k=some (i,r) then
    xaX (xab B) (fun _ => 1) k else 0) = _ at hone
  simp only [xeO] at hone
  rw [hone] at hh
  simpa only [mul_zero,sub_zero,xbo,n,cell,mul_assoc] using hh
theorem xkV {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (g:(xab B→ Bool)→ℝ)
    (hg : ∀ x,|g x| ≤ 1) (F:ℝ→ℂ) (M:ℝ)
    (i:Fin (xaa m B)) (r:(ZMod q)ˣ)
    (hF : ∀ x∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),‖F x‖ ≤ M) :
    ‖xbG m B q g F i r‖ ≤
      M*(xac (xaa m B)/(q.totient:ℝ))*
        xas m B q (fun _ => 1) (i,r):=by
  let A:=xbM (xad (xaa m B) i)
    (xaf (xaa m B) i) F
  have az:=xbD (xaa m B) i
  have hi:xad (xaa m B) i < xaf (xaa m B) i:=by
    linarith [xaI (xaF hm hB)]
  have hA : ‖A‖ ≤ M:=xfm hi hF
  have he:xbo m B q g (fun _ => A) i r=xbG m B q g F i r:=by
    unfold xbo xbG
    rw [← xdd hm hB g (i,r)]
    simp only [Complex.ofReal_sum,apply_ite,Complex.ofReal_zero,sum_mul]
    apply sum_congr rfl
    intro k _
    split_ifs <;> simp [A]
  rw [← he]
  exact xeA hm hB g hg (fun _ => A) M i r (fun _ _ => hA)
theorem xej {ι:Type*} [DecidableEq ι] {q:ℕ} [NeZero q]
    (J:Finset ι) {δ M:ℝ} (hδ:0 ≤ δ) (hM:0≤M)
    (U:ι→(ZMod q)ˣ→ℝ) (A:ι→(ZMod q)ˣ→ℂ)
    (hA : ∀ i∈J,∀ r,‖A i r‖ ≤ M*(δ/(q.totient:ℝ))*U i r) :
    (∑ h:ZMod q,‖xax (fun r => ∑ i∈J,A i r) h‖^2) ≤
      ((q:ℝ)/(q.totient:ℝ))*((J.card:ℝ)*δ)*M^2*
        (∑ i∈J,∑ r:(ZMod q)ˣ,(δ/(q.totient:ℝ))*U i r^2):=by
  let v:=fun r => (q.totient:ℂ)*(∑ i∈J,A i r)
  have hφ:0 < (q.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hv (r:(ZMod q)ˣ) : ‖v r‖ ≤ δ*M*(∑ i∈J,U i r):=by
    calc
      _=(q.totient:ℝ)*‖∑ i∈J,A i r‖:=by simp only [v,norm_mul,Complex.norm_natCast]
      _≤(q.totient:ℝ)*(∑ i∈J,‖A i r‖):=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hφ.le
      _≤(q.totient:ℝ)*(∑ i∈J,M*(δ/(q.totient:ℝ))*U i r):=
        mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi => hA i hi r)) hφ.le
      _ = _:=by rw [← mul_sum]; field_simp
  have hh:=xer J hδ hM U v hv
  have hid (h:ZMod q):xax v h/(q.totient:ℂ) =
      xax (fun r => ∑ i∈J,A i r) h:=by
    unfold xax
    rw [sum_div]
    apply sum_congr rfl
    intro r _
    dsimp [v]
    have hφc:(q.totient:ℂ) ≠ 0:=by exact_mod_cast hφ.ne'
    field_simp
  simpa only [hid] using hh
theorem xdK {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (hg : ∀ x,|g x| ≤ 1)
    (F:ℝ→ℂ) {M:ℝ} (hM:0≤M)
    (hF : ∀ i∈J,∀ x∈Set.Icc (xad (xaa m B) i)
      (xaf (xaa m B) i),‖F x‖ ≤ M) :
    let bound:=((q:ℝ)/(q.totient:ℝ))*((J.card:ℝ)*xac (xaa m B))*M^2*
      (∑ i∈J,∑ r:(ZMod q)ˣ,(xac (xaa m B)/(q.totient:ℝ))*
        xas m B q (fun _ => 1) (i,r)^2)
    (∑ h:ZMod q,‖xax (fun r => ∑ i∈J,xbo m B q g F i r) h‖^2)≤bound∧
    (∑ h:ZMod q,‖xax (fun r => ∑ i∈J,xbG m B q g F i r) h‖^2)≤bound:=by
  have hδ:=(xaI (xaF hm hB)).le
  exact ⟨xej J hδ hM _ _
    (fun i hi r => xeA hm hB g hg F M i r (hF i hi)),
    xej J hδ hM _ _
    (fun i hi r => xkV hm hB g hg F M i r (hF i hi))⟩
end
section
open Filter
open scoped Topology
theorem xht :
    ∀ᶠ B:ℕ in atTop,1/xaN B≤(B:ℝ)^(-(1/10:ℝ)):=by
  have ht:Tendsto (fun B:ℕ => 1000*(Real.log B/(B:ℝ)^(9/10:ℝ)))
      atTop (𝓝 0):=by
    simpa only [Real.rpow_one,Function.comp_def,mul_zero] using
      ((xdc 1 (by norm_num:(0:ℝ) < 9/10)).comp
        tendsto_natCast_atTop_atTop).const_mul 1000
  filter_upwards [ht.eventually (eventually_lt_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 1] with B hlim hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have hp:(B:ℝ)^(9/10:ℝ)=B*(B:ℝ)^(-(1/10:ℝ)):=by
    rw [show (9/10:ℝ)=1 + -(1/10:ℝ) by norm_num,Real.rpow_add hB0,Real.rpow_one]
  have heq:(1/xaN B)/(B:ℝ)^(-(1/10:ℝ)) =
      1000*(Real.log B/(B:ℝ)^(9/10:ℝ)):=by
    rw [hp]
    simp only [xaN,one_div,inv_div]
    ring
  apply (div_le_one (Real.rpow_pos_of_pos hB0 _)).mp
  rw [heq]
  exact hlim.le
theorem xmP {M C T:ℝ}
    (hM:0≤M) (hC:0≤C) (hT:0≤T) :
    ∃ K:ℝ,0 < K∧∀ᶠ B:ℕ in atTop,
      xdh M C T B≤K*(B:ℝ)^(-(1/40:ℝ)):=by
  let K:=8*T*(2:ℝ)^(1/4:ℝ)*(M+C+9/8) +
    12*(2*C+C^2+9/8)
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  filter_upwards [xht,eventually_ge_atTop 1] with B hR hB
  have hB1:(1:ℝ)≤B:=by exact_mod_cast hB
  have hB0:(0:ℝ) < B:=lt_of_lt_of_le zero_lt_one hB1
  have hp1 (p:ℝ) (hp:0≤p):(B:ℝ)^(-p)≤1:=by
    simpa using Real.rpow_le_rpow_of_exponent_le hB1 (neg_nonpos.mpr hp)
  have cw (p:ℝ) (hp:1/40≤p) :
      (B:ℝ)^(-p)≤(B:ℝ)^(-(1/40:ℝ)):=
    Real.rpow_le_rpow_of_exponent_le hB1 (neg_le_neg hp)
  have hR0:0≤1/xaN B:=one_div_nonneg.mpr
    (div_nonneg (Nat.cast_nonneg B) (mul_nonneg (by norm_num) (Real.log_natCast_nonneg B)))
  have av:((B:ℝ)^(-(1/10:ℝ))+1/xaN B)^(1/4:ℝ) ≤
      (2:ℝ)^(1/4:ℝ)*(B:ℝ)^(-(1/40:ℝ)):=by
    calc
      _≤(2*(B:ℝ)^(-(1/10:ℝ)))^(1/4:ℝ):=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = _:=by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hB0.le _),← Real.rpow_mul hB0.le]
        congr 2
        norm_num
  have ar:M+C*(B:ℝ)^(-(77:ℝ)) +
      (9/8:ℝ)*(B:ℝ)^(-(997:ℝ))≤M+C+9/8:=by
    have h77:=mul_le_mul_of_nonneg_left (hp1 77 (by norm_num)) hC
    have h997:=mul_le_mul_of_nonneg_left (hp1 997 (by norm_num)) (by norm_num:(0:ℝ)≤9/8)
    linarith
  have am:=mul_le_mul av ar (by positivity:(0:ℝ) ≤
      M+C*(B:ℝ)^(-(77:ℝ))+(9/8:ℝ)*(B:ℝ)^(-(997:ℝ))) (by positivity)
  have h74:=mul_le_mul_of_nonneg_left (cw 74 (by norm_num)) (by positivity:0≤2*C)
  have h154:=mul_le_mul_of_nonneg_left (cw 154 (by norm_num)) (sq_nonneg C)
  have h994:=mul_le_mul_of_nonneg_left (cw 994 (by norm_num)) (by norm_num:(0:ℝ)≤9/8)
  unfold xdh
  have eS:=mul_le_mul_of_nonneg_left am (by positivity:0≤8*T)
  dsimp [K]
  nlinarith
open Classical in
theorem xla
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay) :
    ∃ K:ℝ,0 < K∧∀ m₁:ℕ,0 < m₁→∀ᶠ B:ℕ in atTop,
      ∀ q:ℕ,[NeZero q]→ q≤B→
      ∀ f:(xab B→ Bool)→ℝ,
      (∑ a:Fin (xaa m₁ B) × (ZMod q)ˣ,
        (xac (xaa m₁ B)/(q.totient:ℝ)) *
          (xas m₁ B q f a -
            xai (fun r => xas m₁ B q f (a.1,r)))^2) ≤
        (K*(B:ℝ)^(-(1/40:ℝ))) *
          ∑ x,xar (xab B) x*f x^2:=by
  obtain ⟨M,C,T,hM0,hC,hT,aa⟩ :=xkZ hSD hSW hM hMP
  obtain ⟨K,hK,eI⟩ :=xmP hM0 hC.le hT.le
  refine ⟨K,hK,?_⟩
  intro m₁ bt
  filter_upwards [aa m₁ bt,eI] with B ah eJ
  intro q _ hq f
  exact (ah q hq f).trans (mul_le_mul_of_nonneg_right eJ
    (Finset.sum_nonneg (fun x _ => mul_nonneg
      (xcD _ (xaW B) x) (sq_nonneg _))))
end
section
open Finset MeasureTheory
theorem xke {ι:Type*} [DecidableEq ι]
    {q:ℕ} [NeZero q] (J:Finset ι) {δ M:ℝ}
    (hδ:0 ≤ δ) (hM:0≤M) (U:ι→(ZMod q)ˣ→ℝ)
    (F:ι→ℂ) (hF : ∀ i∈J,‖F i‖ ≤ M) :
    (∑ h:ZMod q,‖xax
      (fun r => ∑ i∈J,(δ:ℂ)*(U i r:ℂ)*F i) h/(q.totient:ℂ)‖^2) ≤
      ((q:ℝ)/(q.totient:ℝ))*((J.card:ℝ)*δ)*M^2*
        (∑ i∈J,∑ r:(ZMod q)ˣ,(δ/(q.totient:ℝ))*U i r^2):=by
  have hv (r:(ZMod q)ˣ) : ‖∑ i∈J,(δ:ℂ)*(U i r:ℂ)*F i‖ ≤
      δ*M*(∑ i∈J,|U i r|):=by
    calc
      _ ≤ ∑ i∈J,‖(δ:ℂ)*(U i r:ℂ)*F i‖:=norm_sum_le _ _
      _ ≤ ∑ i∈J,δ*M*|U i r|:=by
        apply sum_le_sum
        intro i hi
        rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
          Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hδ]
        exact (mul_le_mul_of_nonneg_left (hF i hi) (mul_nonneg hδ (abs_nonneg _))).trans_eq (by ring)
      _ = _:=(mul_sum _ _ _).symm
  simpa only [sq_abs] using xer J hδ hM
    (fun i r => |U i r|) _ hv
theorem xlk {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (F:Fin (xaa m B)→ℂ)
    {M:ℝ} (hM:0≤M) (hF : ∀ i∈J,‖F i‖ ≤ M) :
    (∑ h:ZMod q,‖xax
      (fun r => ∑ i∈J,(xac (xaa m B):ℂ)*
        ((xas m B q g (i,r)-
          xai (fun s => xas m B q g (i,s))):ℝ)*F i)
      h/(q.totient:ℂ)‖^2) ≤
      ((q:ℝ)/(q.totient:ℝ))*((J.card:ℝ)*xac (xaa m B))*M^2*
        (∑ i∈J,∑ r:(ZMod q)ˣ,
          (xac (xaa m B)/(q.totient:ℝ))*
            (xas m B q g (i,r)-
              xai (fun s => xas m B q g (i,s)))^2):=
  xke J (xaI (xaF hm hB)).le hM _ F hF
end
section
open Finset
theorem xmR {ι:Type*} [Fintype ι]
    (P:ι→ Prop) [DecidablePred P] (A B C D:ι→ℂ) :
    ‖∑ r,if P r then A r*B r-C r*D r else 0‖ ≤
      Real.sqrt (∑ r,‖A r-C r‖^2)*Real.sqrt (∑ r,‖B r‖^2)+
        Real.sqrt (∑ r,‖C r‖^2)*Real.sqrt (∑ r,‖B r-D r‖^2):=by
  classical
  have hp (r:ι) : ‖A r*B r-C r*D r‖ ≤
      ‖A r-C r‖*‖B r‖+‖C r‖*‖B r-D r‖:=by
    calc
      _ = ‖(A r-C r)*B r+C r*(B r-D r)‖:=by congr 1; ring
      _ ≤ ‖(A r-C r)*B r‖+‖C r*(B r-D r)‖:=norm_add_le _ _
      _ = _:=by rw [norm_mul,norm_mul]
  calc
    _ ≤ ∑ r,‖if P r then A r*B r-C r*D r else 0‖:=norm_sum_le _ _
    _ ≤ ∑ r,(‖A r-C r‖*‖B r‖+‖C r‖*‖B r-D r‖):=by
      apply sum_le_sum
      intro r _
      split_ifs
      · exact hp r
      · simpa using add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _=(∑ r,‖A r-C r‖*‖B r‖)+(∑ r,‖C r‖*‖B r-D r‖):=sum_add_distrib
    _ ≤ _:=add_le_add (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
      (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
theorem xmS {ι:Type*} [Fintype ι]
    (P:ι→ Prop) [DecidablePred P] (A B C D:ι→ℂ)
    {e₁ e₂ u v:ℝ}
    (h₁:(∑ r,‖A r-C r‖^2)≤e₁) (h₂:(∑ r,‖B r-D r‖^2)≤e₂)
    (hC:(∑ r,‖C r‖^2)≤u) (hB:(∑ r,‖B r‖^2)≤v) :
    ‖∑ r,if P r then A r*B r-C r*D r else 0‖ ≤
      Real.sqrt e₁*Real.sqrt v+Real.sqrt u*Real.sqrt e₂:=by
  refine (xmR P A B C D).trans ?_
  apply add_le_add
  · exact mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt hB)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · exact mul_le_mul (Real.sqrt_le_sqrt hC) (Real.sqrt_le_sqrt h₂)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
end
section
open Finset MeasureTheory
noncomputable def xaT (m B q:ℕ) [NeZero q]
    (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (F:ℝ→ℂ) (h:ZMod q):ℂ:=
  xax (fun r => ∑ i∈J,xbo m B q g F i r) h
noncomputable def xbB (m B q:ℕ) [NeZero q]
    (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (F:ℝ→ℂ) (h:ZMod q):ℂ:=
  xax (fun r => ∑ i∈J,xbG m B q g F i r) h
noncomputable def xav (m B q:ℕ) [NeZero q]
    (J:Finset (Fin (xaa m B))):ℝ:=
  ((q:ℝ)/(q.totient:ℝ))*((J.card:ℝ)*xac (xaa m B))*
    (∑ i∈J,∑ r:(ZMod q)ˣ,(xac (xaa m B)/(q.totient:ℝ))*
      xas m B q (fun _ => 1) (i,r)^2)
theorem xbO {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (J:Finset (Fin (xaa m B))) :
    0≤xav m B q J:=by
  have hδ:=(xaI (xaF hm hB)).le
  unfold xav
  positivity
theorem xeB {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (hg : ∀ x,|g x| ≤ 1)
    (F:ℝ→ℂ) {M L:ℝ} (hM:0≤M) (hL:0≤L)
    (hF : ∀ i∈J,∀ x∈Set.Icc (xad (xaa m B) i)
      (xaf (xaa m B) i),‖F x‖ ≤ M)
    (hI : ∀ i∈J,IntervalIntegrable F volume
      (xad (xaa m B) i) (xaf (xaa m B) i))
    (hLip : ∀ i∈J,∀ u∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),
      ∀ v∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),‖F u-F v‖ ≤ L*|u-v|) :
    (∑ h:ZMod q,‖xaT m B q J g F h‖^2)≤xav m B q J*M^2∧
    (∑ h:ZMod q,‖xbB m B q J g F h‖^2)≤xav m B q J*M^2∧
    (∑ h:ZMod q,‖xaT m B q J g F h-xbB m B q J g F h‖^2) ≤
      xav m B q J*(L*xac (xaa m B))^2:=by
  obtain ⟨ha,hc⟩ :=xdK (q:=q) hm hB J g hg F hM hF
  have he:=xlh (q:=q) hm hB J g hg F hL hI hLip
  have hb (x:ℝ) :
      ((q:ℝ)/(q.totient:ℝ))*((J.card:ℝ)*xac (xaa m B))*x*
        (∑ i∈J,∑ r:(ZMod q)ˣ,
          (xac (xaa m B)/(q.totient:ℝ))*
            xas m B q (fun _ => 1) (i,r)^2) =
      xav m B q J*x:=by unfold xav; ring
  exact ⟨ha.trans_eq (hb _),hc.trans_eq (hb _),he.trans_eq (hb _)⟩
end
section
open Finset
theorem xoc (P:Finset ℕ) (g:Finset ℕ→ℝ)
    {n:ℕ} (hn:n ∉ xaJ P):xaX P g n=0:=by
  classical
  have hp : ∀ A∈P.powerset,(∏ p∈A,p) ≠ n:=by
    intro A hA aC
    exact hn (mem_image.mpr ⟨A,hA,aC⟩)
  have hz (S:Finset ℕ):xcU P S n=0:=by
    unfold xcU
    apply sum_eq_zero
    intro A hA
    simp only [hp A hA,ite_false,mul_zero]
  simp only [xaX,hz,mul_zero,sum_const_zero]
theorem xiu {B:ℕ} {a b N:ℝ}
    (ha:0 < a) (hab:a≤b) (hN:0 < N)
    (g:Finset ℕ→ℝ) (w:ℝ→ℝ)
    (aw : ∀ x,x≤a∨b < x→ w x=0) (θ:ℝ) :
    xbT B a b N g w θ =
      ∑ n∈xaJ (xab B),
        (xaX (xab B) g n*w (n/N):ℝ)*xap ((n:ℝ)*θ):=by
  classical
  let S:=Ioc ⌊a*N⌋₊ ⌊b*N⌋₊
  let P:=xaJ (xab B)
  let f:=fun n:ℕ => (xaX (xab B) g n*w (n/N):ℝ)*
    xap ((n:ℝ)*θ)
  have bX (n:ℕ) (hn:n ∉ S):w (n/N)=0:=by
    apply aw
    by_contra! hc
    apply hn
    have hb:=ha.trans_le hab
    exact mem_Ioc.mpr ⟨(Nat.floor_lt (mul_pos ha hN).le).mpr ((lt_div_iff₀ hN).mp hc.1),
      (Nat.le_floor_iff (mul_pos hb hN).le).mpr ((div_le_iff₀ hN).mp hc.2)⟩
  change (∑ n∈S,f n) = ∑ n∈P,f n
  calc
    _ = ∑ n∈S∩P,f n:=by
      symm
      apply sum_subset inter_subset_left
      intro n hn hnot
      have hnP:n ∉ P:=fun hnP => hnot (mem_inter.mpr ⟨hn,hnP⟩)
      simp [f,xoc _ _ hnP]
    _ = ∑ n∈P,f n:=by
      apply sum_subset inter_subset_right
      intro n hn hnot
      have hnS:n ∉ S:=fun hnS => hnot (mem_inter.mpr ⟨hnS,hn⟩)
      simp [f,bX n hnS]
theorem xfp {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (hcut:q≤xae B)
    {a b N:ℝ} (ha:0 < a) (hab:a≤b) (hN:0 < N)
    (g:(xab B→ Bool)→ℝ) (w:ℝ→ℝ)
    (aw : ∀ x,x≤a∨b < x→ w x=0)
    (hlog : ∀ k∈xaJ (xab B),w (k/N) ≠ 0→
      Real.log k/B∈Set.Ioc (1/2:ℝ) 3)
    (h:ZMod q) (ν:ℝ) :
    xbT B a b N (xaZ (xab B) g) w (h.val/(q:ℝ)+ν) =
      xaT m B q
        (xaQ (xaa m B) (Real.log (a*N)/B) (Real.log (b*N)/B))
        g (xaz w B N (ν*N)) h:=by
  rw [xiu ha hab hN _ w aw]
  apply xiy hm hB hcut hN
  intro k hk hw
  refine ⟨hlog k hk hw,?_⟩
  have hb:=ha.trans_le hab
  have hx:a < (k:ℝ)/N∧(k:ℝ)/N≤b:=by
    constructor
    · by_contra he
      exact hw (aw _ (Or.inl (le_of_not_gt he)))
    · by_contra he
      exact hw (aw _ (Or.inr (lt_of_not_ge he)))
  have hk0:(0:ℝ) < k:=(mul_pos ha hN).trans ((lt_div_iff₀ hN).mp hx.1)
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  exact ⟨div_le_div_of_nonneg_right
    (Real.log_le_log (mul_pos ha hN) ((lt_div_iff₀ hN).mp hx.1).le) hB0.le,
    div_le_div_of_nonneg_right
      (Real.log_le_log hk0 ((div_le_iff₀ hN).mp hx.2)) hB0.le⟩
end
section
open Finset
open scoped ComplexConjugate
theorem xkD (w:ℝ→ℝ) (B N ω x:ℝ) :
    conj (xaz w B N ω x)=xaz w B N (-ω) x:=by
  unfold xaz xcr
  rw [map_mul,Complex.conj_ofReal,xeW]
  congr 2
  ring
theorem xkW (m B q:ℕ) [NeZero q]
    (g:(xab B→ Bool)→ℝ) (F:ℝ→ℂ)
    (i:Fin (xaa m B)) (r:(ZMod q)ˣ) :
    conj (xbo m B q g F i r) =
      xbo m B q g (fun x => conj (F x)) i r:=by
  classical
  unfold xbo
  rw [map_sum]
  apply sum_congr rfl
  intro k _
  split_ifs <;> simp only [map_mul,Complex.conj_ofReal,map_zero]
theorem xlb (m B q:ℕ) [NeZero q]
    (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (F:ℝ→ℂ) (h:ZMod q) :
    conj (xaT m B q J g F h) =
      xaT m B q J g (fun x => conj (F x)) (-h):=by
  unfold xaT xax
  rw [map_sum]
  apply sum_congr rfl
  intro r _
  rw [map_mul,xeR,map_sum]
  simp only [neg_mul,xkW]
theorem xiv {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (hcut:q≤xae B)
    {a b N:ℝ} (ha:0 < a) (hab:a≤b) (hN:0 < N)
    (g:(xab B→ Bool)→ℝ) (w:ℝ→ℝ)
    (aw : ∀ x,x≤a∨b < x→ w x=0)
    (hlog : ∀ k∈xaJ (xab B),w (k/N) ≠ 0→
      Real.log k/B∈Set.Ioc (1/2:ℝ) 3)
    (h:ZMod q) (ν:ℝ) :
    xbT B a b N (xaZ (xab B) g) w (-(h.val/(q:ℝ)+ν)) =
      xaT m B q
        (xaQ (xaa m B) (Real.log (a*N)/B) (Real.log (b*N)/B))
        g (xaz w B N (-(ν*N))) (-h):=by
  change xdo _ _ (-(h.val/(q:ℝ)+ν)) = _
  rw [xiW]
  change conj (xbT B a b N (xaZ (xab B) g) w _) = _
  rw [xfp hm hB hcut ha hab hN g w aw hlog h ν,
    xlb]
  simp_rw [xkD]
end
section
open Finset
noncomputable def xbR {q:ℕ} [NeZero q] (v:(ZMod q)ˣ→ℂ):ℂ:=
  (∑ r,v r)/(q.totient:ℂ)
theorem xij {q:ℕ} [NeZero q] (v:(ZMod q)ˣ→ℂ) :
    (q.totient:ℝ)*‖xbR v‖^2 ≤ ∑ r,‖v r‖^2:=by
  have hφ:(0:ℝ) < q.totient:=by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hn:=norm_sum_le univ v
  have hsq : ‖∑ r,v r‖^2≤(∑ r,‖v r‖)^2:=
    (sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun r _ => norm_nonneg _))).mpr hn
  have hcs:=sum_mul_sq_le_sq_mul_sq univ (fun _:(ZMod q)ˣ => (1:ℝ)) (fun r => ‖v r‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,ZMod.card_units_eq_totient] at hcs
  have hh:=hsq.trans hcs
  rw [xbR,norm_div,Complex.norm_natCast,div_pow]
  have he:(q.totient:ℝ)*(‖∑ r,v r‖^2/(q.totient:ℝ)^2) =
      ‖∑ r,v r‖^2/(q.totient:ℝ):=by field_simp
  rw [he]
  exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hh)
theorem xeU {q:ℕ} [NeZero q]
    (v:(ZMod q)ˣ→ℂ) :
    (∑ h:ZMod q,‖xax (fun _ => xbR v) h‖^2) ≤
      ∑ h:ZMod q,‖xax v h‖^2:=by
  rw [xed,xed]
  simp only [sum_const,card_univ,nsmul_eq_mul,ZMod.card_units_eq_totient]
  exact mul_le_mul_of_nonneg_left (xij v) (Nat.cast_nonneg q)
theorem xpm {q:ℕ} [NeZero q]
    (v:(ZMod q)ˣ→ℂ) (h:ZMod q) :
    xax (fun _ => xbR v) h =
      (xao q h/(q.totient:ℂ))*(∑ r,v r):=by
  unfold xax xbR xao
  rw [← sum_mul]
  ring
theorem xpl {q:ℕ} [NeZero q]
    (v:(ZMod q)ˣ→ℂ) (h:ZMod q) :
    xax v h-xax (fun _ => xbR v) h =
      xax (fun r => v r-xbR v) h:=by
  simp only [xax,mul_sub,sum_sub_distrib]
end
section
open Finset MeasureTheory
noncomputable def xdI (m B q:ℕ) [NeZero q]
    (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (F:ℝ→ℂ):ℂ:=
  ∑ i∈J,(xac (xaa m B):ℂ)*
    (xai (fun r => xas m B q g (i,r)):ℂ)*
      xbM (xad (xaa m B) i)
        (xaf (xaa m B) i) F
noncomputable def xce (m B q:ℕ) [NeZero q]
    (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (F:ℝ→ℂ) (h:ZMod q):ℂ:=
  xax (fun _ => xbR
    (fun r => ∑ i∈J,xbG m B q g F i r)) h
theorem xle (m B q:ℕ) [NeZero q]
    (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (F:ℝ→ℂ) :
    xdI m B q J g F =
      ∑ r:(ZMod q)ˣ,∑ i∈J,xbG m B q g F i r:=by
  unfold xdI xbG xai
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [ZMod.card_units_eq_totient,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast,Complex.ofReal_mul]
  rw [← sum_mul,← mul_sum]
  ring
theorem xga (m B q:ℕ) [NeZero q]
    (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (F:ℝ→ℂ) :
    (∑ h:ZMod q,‖xce m B q J g F h‖^2) ≤
      ∑ h:ZMod q,‖xbB m B q J g F h‖^2:=
  xeU _
theorem xlc (m B q:ℕ) [NeZero q]
    (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (F:ℝ→ℂ) (h:ZMod q) :
    xbB m B q J g F h-xce m B q J g F h =
      xax (fun r => ∑ i∈J,
        (xac (xaa m B):ℂ)*
          ((xas m B q g (i,r)-
            xai (fun s => xas m B q g (i,s))):ℝ)*
          xbM (xad (xaa m B) i)
            (xaf (xaa m B) i) F) h/(q.totient:ℂ):=by
  rw [xbB,xce,xpl]
  have ej:xbR (fun r => ∑ i∈J,xbG m B q g F i r) =
      xdI m B q J g F/(q.totient:ℂ):=by
    rw [xbR,xle]
  simp only [xax]
  rw [sum_div]
  apply sum_congr rfl
  intro r _
  rw [ej]
  unfold xdI xbG
  simp only [sum_div,← sum_sub_distrib,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_sub]
  simp only [mul_sum,sum_div]
  apply sum_congr rfl
  intro i _
  push_cast
  ring
end
section
open Finset MeasureTheory
noncomputable def xbw (m B q:ℕ) [NeZero q]
    (J:Finset (Fin (xaa m B))) (g:(xab B→ Bool)→ℝ):ℝ:=
  ((q:ℝ)/(q.totient:ℝ))*((J.card:ℝ)*xac (xaa m B))*
    (∑ i∈J,∑ r:(ZMod q)ˣ,(xac (xaa m B)/(q.totient:ℝ))*
      (xas m B q g (i,r)-xai (fun s => xas m B q g (i,s)))^2)
theorem xdJ {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ):0≤xbw m B q J g:=by
  have hδ:=(xaI (xaF hm hB)).le
  unfold xbw
  positivity
theorem xfZ {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (F:ℝ→ℂ) {M:ℝ} (hM:0≤M)
    (hF : ∀ i∈J,∀ x∈Set.Icc (xad (xaa m B) i)
      (xaf (xaa m B) i),‖F x‖ ≤ M) :
    (∑ h:ZMod q,‖xbB m B q J g F h-xce m B q J g F h‖^2) ≤
      xbw m B q J g*M^2:=by
  have dd : ∀ i∈J,‖xbM (xad (xaa m B) i)
      (xaf (xaa m B) i) F‖ ≤ M:=by
    intro i hi
    have hw:=xbD (xaa m B) i
    apply xfm _ (hF i hi)
    linarith [xaI (xaF hm hB)]
  have hh:=xlk (q:=q) hm hB J g
    (fun i => xbM (xad (xaa m B) i)
      (xaf (xaa m B) i) F) hM dd
  simp_rw [← xlc] at hh
  exact hh.trans_eq (by unfold xbw; ring)
end
section
open Finset MeasureTheory
theorem xkY {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (g:(xab B→ Bool)→ℝ) (hg : ∀ x,|g x| ≤ 1)
    (i:Fin (xaa m B)) (r:(ZMod q)ˣ) :
    ‖((xac (xaa m B)/(q.totient:ℝ))*xas m B q g (i,r):ℝ)‖ ≤
      (xac (xaa m B)/(q.totient:ℝ))*xas m B q (fun _ => 1) (i,r):=by
  have hh:=xeA hm hB g hg (fun _ => 1) 1 i r (by simp)
  have he:xbo m B q g (fun _ => 1) i r =
      (((xac (xaa m B)/(q.totient:ℝ))*xas m B q g (i,r):ℝ):ℂ):=by
    unfold xbo
    simp only [mul_one]
    rw [← xdd hm hB g (i,r)]
    simp only [Complex.ofReal_sum,apply_ite,Complex.ofReal_zero]
  rw [he,Complex.norm_real] at hh
  simpa only [one_mul] using hh
noncomputable def xcP (m B q:ℕ) [NeZero q]
    (J:Finset (Fin (xaa m B))) (g:(xab B→ Bool)→ℝ)
    (F:Fin (xaa m B)→ℂ) (h:ZMod q):ℂ:=
  xax (fun r => ∑ i∈J,
    (((xac (xaa m B)/(q.totient:ℝ))*xas m B q g (i,r):ℝ):ℂ)*F i) h
theorem xff {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (hg : ∀ x,|g x| ≤ 1)
    (F:Fin (xaa m B)→ℂ) {M:ℝ} (hM:0≤M)
    (hF : ∀ i∈J,‖F i‖ ≤ M) :
    (∑ h:ZMod q,‖xcP m B q J g F h‖^2) ≤
      xav m B q J*M^2:=by
  have hδ:=(xaI (xaF hm hB)).le
  have hh:=xej J hδ hM
    (fun i r => xas m B q (fun _ => 1) (i,r))
    (fun i r => (((xac (xaa m B)/(q.totient:ℝ))*
      xas m B q g (i,r):ℝ):ℂ)*F i) (by
      intro i hi r
      have hw:=xkY hm hB g hg i r
      rw [norm_mul,Complex.norm_real]
      exact (mul_le_mul hw (hF i hi) (norm_nonneg _)
        ((norm_nonneg _).trans hw)).trans_eq (by ring))
  exact hh.trans_eq (by unfold xav; ring)
theorem xhR (m B q:ℕ) [NeZero q]
    (J:Finset (Fin (xaa m B))) (g:(xab B→ Bool)→ℝ)
    (F G:Fin (xaa m B)→ℂ) (h:ZMod q) :
    xcP m B q J g F h-xcP m B q J g G h =
      xcP m B q J g (fun i => F i-G i) h:=by
  simp only [xcP,xax,mul_sub,sum_sub_distrib]
theorem xhy {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (hg : ∀ x,|g x| ≤ 1)
    (F:ℝ→ℂ) {L:ℝ} (hL:0≤L)
    (hI : ∀ i∈J,IntervalIntegrable F volume
      (xad (xaa m B) i) (xaf (xaa m B) i))
    (hLip : ∀ i∈J,∀ u∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),
      ∀ v∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),‖F u-F v‖ ≤ L*|u-v|) :
    (∑ h:ZMod q,‖xbB m B q J g F h-
      xcP m B q J g (fun i => F (xad (xaa m B) i)) h‖^2) ≤
      xav m B q J*(L*xac (xaa m B))^2:=by
  let A:=fun i => xbM (xad (xaa m B) i)
    (xaf (xaa m B) i) F
  have he (h:ZMod q):xbB m B q J g F h=xcP m B q J g A h:=rfl
  simp_rw [he,xhR]
  apply xff hm hB J g hg _ (by
    exact mul_nonneg hL (xaI (xaF hm hB)).le)
  intro i hi
  have hw:=xbD (xaa m B) i
  have hab:xad (xaa m B) i < xaf (xaa m B) i:=by
    linarith [xaI (xaF hm hB)]
  have hh:=xfl hab hL (hI i hi)
    (show xad (xaa m B) i∈Set.Icc
      (xad (xaa m B) i) (xaf (xaa m B) i) from ⟨le_rfl,hab.le⟩)
    (hLip i hi)
  rw [hw,norm_sub_rev] at hh
  exact hh
end
section
open Finset MeasureTheory
theorem xpn {q:ℕ} [NeZero q]
    (v w:(ZMod q)ˣ→ℂ) :
    (∑ h:ZMod q,‖xax (fun _ => xbR v) h-
      xax (fun _ => xbR w) h‖^2) ≤
      ∑ h:ZMod q,‖xax v h-xax w h‖^2:=by
  have hh:=xeU (fun r => v r-w r)
  simpa only [xbR,sum_sub_distrib,sub_div,xax,
    sub_mul,mul_sub] using hh
noncomputable def xcv (m B q:ℕ) [NeZero q]
    (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ)
    (F:Fin (xaa m B)→ℂ):ℂ:=
  ∑ i∈J,(xac (xaa m B):ℂ)*
    (xai (fun r => xas m B q g (i,r)):ℂ)*F i
noncomputable def xaL (m B q:ℕ) [NeZero q]
    (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ)
    (F:Fin (xaa m B)→ℂ) (h:ZMod q):ℂ:=
  xax (fun _ => xbR (fun r => ∑ i∈J,
    (((xac (xaa m B)/(q.totient:ℝ))*
      xas m B q g (i,r):ℝ):ℂ)*F i)) h
theorem xnM (m B q:ℕ) [NeZero q]
    (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ)
    (F:Fin (xaa m B)→ℂ) :
    xcv m B q J g F =
      ∑ r:(ZMod q)ˣ,∑ i∈J,
        (((xac (xaa m B)/(q.totient:ℝ))*
          xas m B q g (i,r):ℝ):ℂ)*F i:=by
  unfold xcv xai
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [ZMod.card_units_eq_totient,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast,Complex.ofReal_mul]
  rw [← sum_mul,← mul_sum]
  ring
theorem xeK (m B q:ℕ) [NeZero q]
    (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ)
    (F:Fin (xaa m B)→ℂ) (h:ZMod q) :
    xaL m B q J g F h =
      (xao q h/(q.totient:ℂ))*xcv m B q J g F:=by
  rw [xaL,xpm,xnM]
theorem xgF {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (hg : ∀ x,|g x| ≤ 1)
    (F:Fin (xaa m B)→ℂ) {M:ℝ} (hM:0≤M)
    (hF : ∀ i∈J,‖F i‖ ≤ M) :
    (∑ h:ZMod q,‖xaL m B q J g F h‖^2) ≤
      xav m B q J*M^2:=
  (xeU _).trans
    (xff hm hB J g hg F hM hF)
theorem xgt {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (hg : ∀ x,|g x| ≤ 1)
    (F:ℝ→ℂ) {L:ℝ} (hL:0≤L)
    (hI : ∀ i∈J,IntervalIntegrable F volume
      (xad (xaa m B) i) (xaf (xaa m B) i))
    (hLip : ∀ i∈J,∀ u∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),
      ∀ v∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),‖F u-F v‖ ≤ L*|u-v|) :
    (∑ h:ZMod q,‖xce m B q J g F h-
      xaL m B q J g (fun i => F (xad (xaa m B) i)) h‖^2) ≤
      xav m B q J*(L*xac (xaa m B))^2:=
  (xpn _ _).trans
    (xhy hm hB J g hg F hL hI hLip)
end
section
open Finset
theorem xhg {q:ℕ} [NeZero q] (F:ZMod q→ℂ) :
    (∑ h:ZMod q,‖F (-h)‖^2) = ∑ h:ZMod q,‖F h‖^2:=by
  simpa only [Equiv.neg_apply] using Equiv.sum_comp (Equiv.neg (ZMod q)) (fun h => ‖F h‖^2)
theorem xeI {q:ℕ} [NeZero q]
    (P:ZMod q→ Prop) [DecidablePred P] (A B C D:ZMod q→ℂ)
    {e₁ e₂ u v:ℝ}
    (h₁:(∑ r,‖A r-C r‖^2)≤e₁) (h₂:(∑ r,‖B r-D r‖^2)≤e₂)
    (hC:(∑ r,‖C r‖^2)≤u) (hB:(∑ r,‖B r‖^2)≤v) :
    ‖∑ r,if P r then A r*B (-r)-C r*D (-r) else 0‖ ≤
      Real.sqrt e₁*Real.sqrt v+Real.sqrt u*Real.sqrt e₂:=by
  apply xmS P A (fun r => B (-r)) C (fun r => D (-r)) h₁
  · change (∑ r,‖(fun x => B x-D x) (-r)‖^2)≤e₂
    rw [xhg (fun x => B x-D x)]
    exact h₂
  · exact hC
  · simpa only [xhg] using hB
end
section
open Finset MeasureTheory
theorem xli {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (J₁ J₂:Finset (Fin (xaa m B)))
    (g₁ g₂:(xab B→ Bool)→ℝ)
    (aK : ∀ x,|g₁ x| ≤ 1) (aL : ∀ x,|g₂ x| ≤ 1)
    (F₁ F₂:ℝ→ℂ) {M₁ M₂ L₁ L₂:ℝ}
    (ac:0≤M₁) (ad:0≤M₂) (aG:0≤L₁) (aA:0≤L₂)
    (aI : ∀ i∈J₁,∀ x∈Set.Icc (xad (xaa m B) i)
      (xaf (xaa m B) i),‖F₁ x‖ ≤ M₁)
    (aJ : ∀ i∈J₂,∀ x∈Set.Icc (xad (xaa m B) i)
      (xaf (xaa m B) i),‖F₂ x‖ ≤ M₂)
    (bm : ∀ i∈J₁,IntervalIntegrable F₁ volume
      (xad (xaa m B) i) (xaf (xaa m B) i))
    (bc : ∀ i∈J₂,IntervalIntegrable F₂ volume
      (xad (xaa m B) i) (xaf (xaa m B) i))
    (bn : ∀ i∈J₁,∀ u∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),
      ∀ v∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),‖F₁ u-F₁ v‖ ≤ L₁*|u-v|)
    (bd : ∀ i∈J₂,∀ u∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),
      ∀ v∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),‖F₂ u-F₂ v‖ ≤ L₂*|u-v|)
    (P:ZMod q→ Prop) [DecidablePred P] :
    ‖∑ h:ZMod q,if P h then
      xaT m B q J₁ g₁ F₁ h*xaT m B q J₂ g₂ F₂ (-h)-
      xbB m B q J₁ g₁ F₁ h*xbB m B q J₂ g₂ F₂ (-h) else 0‖ ≤
      Real.sqrt (xav m B q J₁)*Real.sqrt (xav m B q J₂)*
        xac (xaa m B)*(L₁*M₂+M₁*L₂):=by
  obtain ⟨_,dD,aZ⟩ :=xeB (q:=q) hm hB J₁ g₁ aK F₁ ac aG aI bm bn
  obtain ⟨bD,_,ba⟩ :=xeB (q:=q) hm hB J₂ g₂ aL F₂ ad aA aJ bc bd
  have hh:=xeI P _ _ _ _ aZ ba dD bD
  have hδ:=(xaI (xaF hm hB)).le
  rw [Real.sqrt_mul (xbO hm hB J₁),
    Real.sqrt_mul (xbO hm hB J₂),
    Real.sqrt_mul (xbO hm hB J₁),
    Real.sqrt_mul (xbO hm hB J₂),
    Real.sqrt_sq (mul_nonneg aG hδ),Real.sqrt_sq (mul_nonneg aA hδ),
    Real.sqrt_sq ac,Real.sqrt_sq ad] at hh
  exact hh.trans_eq (by ring)
theorem xld {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (J₁ J₂:Finset (Fin (xaa m B)))
    (g₁ g₂:(xab B→ Bool)→ℝ)
    (aK : ∀ x,|g₁ x| ≤ 1) (aL : ∀ x,|g₂ x| ≤ 1)
    (F₁ F₂:ℝ→ℂ) {M₁ M₂:ℝ} (ac:0≤M₁) (ad:0≤M₂)
    (aI : ∀ i∈J₁,∀ x∈Set.Icc (xad (xaa m B) i)
      (xaf (xaa m B) i),‖F₁ x‖ ≤ M₁)
    (aJ : ∀ i∈J₂,∀ x∈Set.Icc (xad (xaa m B) i)
      (xaf (xaa m B) i),‖F₂ x‖ ≤ M₂)
    (P:ZMod q→ Prop) [DecidablePred P] :
    ‖∑ h:ZMod q,if P h then
      xbB m B q J₁ g₁ F₁ h*xbB m B q J₂ g₂ F₂ (-h)-
      xce m B q J₁ g₁ F₁ h*xce m B q J₂ g₂ F₂ (-h) else 0‖ ≤
      M₁*M₂*(Real.sqrt (xbw m B q J₁ g₁)*Real.sqrt (xav m B q J₂)+
        Real.sqrt (xav m B q J₁)*Real.sqrt (xbw m B q J₂ g₂)):=by
  have aZ:=xfZ (q:=q) hm hB J₁ g₁ F₁ ac aI
  have ba:=xfZ (q:=q) hm hB J₂ g₂ F₂ ad aJ
  have bC:=(xdK (q:=q) hm hB J₁ g₁ aK F₁ ac aI).2
  have bD:=(xdK (q:=q) hm hB J₂ g₂ aL F₂ ad aJ).2
  have bu:=(xga m B q J₁ g₁ F₁).trans bC
  have eQ:(∑ h:ZMod q,‖xce m B q J₁ g₁ F₁ h‖^2) ≤
      xav m B q J₁*M₁^2:=bu.trans_eq (by unfold xav; ring)
  have eR:(∑ h:ZMod q,‖xbB m B q J₂ g₂ F₂ h‖^2) ≤
      xav m B q J₂*M₂^2:=bD.trans_eq (by unfold xav; ring)
  have hh:=xeI P _ _ _ _ aZ ba eQ eR
  rw [Real.sqrt_mul (xdJ hm hB J₁ g₁),
    Real.sqrt_mul (xdJ hm hB J₂ g₂),
    Real.sqrt_mul (xbO hm hB J₁),
    Real.sqrt_mul (xbO hm hB J₂),
    Real.sqrt_sq ac,Real.sqrt_sq ad] at hh
  exact hh.trans_eq (by ring)
theorem xml {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (J₁ J₂:Finset (Fin (xaa m B)))
    (g₁ g₂:(xab B→ Bool)→ℝ)
    (aK : ∀ x,|g₁ x| ≤ 1) (aL : ∀ x,|g₂ x| ≤ 1)
    (F₁ F₂:ℝ→ℂ) {M₁ M₂ L₁ L₂:ℝ}
    (ac:0≤M₁) (ad:0≤M₂) (aG:0≤L₁) (aA:0≤L₂)
    (aI : ∀ i∈J₁,∀ x∈Set.Icc (xad (xaa m B) i)
      (xaf (xaa m B) i),‖F₁ x‖ ≤ M₁)
    (aJ : ∀ i∈J₂,∀ x∈Set.Icc (xad (xaa m B) i)
      (xaf (xaa m B) i),‖F₂ x‖ ≤ M₂)
    (bm : ∀ i∈J₁,IntervalIntegrable F₁ volume
      (xad (xaa m B) i) (xaf (xaa m B) i))
    (bc : ∀ i∈J₂,IntervalIntegrable F₂ volume
      (xad (xaa m B) i) (xaf (xaa m B) i))
    (bn : ∀ i∈J₁,∀ u∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),
      ∀ v∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),‖F₁ u-F₁ v‖ ≤ L₁*|u-v|)
    (bd : ∀ i∈J₂,∀ u∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),
      ∀ v∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),‖F₂ u-F₂ v‖ ≤ L₂*|u-v|)
    (P:ZMod q→ Prop) [DecidablePred P] :
    ‖∑ h:ZMod q,if P h then
      xce m B q J₁ g₁ F₁ h*xce m B q J₂ g₂ F₂ (-h)-
      xaL m B q J₁ g₁ (fun i => F₁ (xad (xaa m B) i)) h*xaL m B q J₂ g₂ (fun i => F₂ (xad (xaa m B) i)) (-h) else 0‖ ≤
      Real.sqrt (xav m B q J₁)*Real.sqrt (xav m B q J₂)*
        xac (xaa m B)*(L₁*M₂+M₁*L₂):=by
  have aZ:=xgt (q:=q) hm hB J₁ g₁ aK F₁ aG bm bn
  have ba:=xgt (q:=q) hm hB J₂ g₂ aL F₂ aA bc bd
  have hlow (i:Fin (xaa m B)):xad (xaa m B) i∈
      Set.Icc (xad (xaa m B) i) (xaf (xaa m B) i):=by
    refine ⟨le_rfl,?_⟩
    linarith [xbD (xaa m B) i,
      xaI (xaF hm hB)]
  have aE:=xgF (q:=q) hm hB J₁ g₁ aK
    (fun i => F₁ (xad (xaa m B) i)) ac
    (fun i hi => aI i hi _ (hlow i))
  have bD:=(xeB (q:=q) hm hB J₂ g₂ aL F₂
    ad aA aJ bc bd).2.1
  have eF:=(xga m B q J₂ g₂ F₂).trans bD
  have hh:=xeI P _ _ _ _ aZ ba aE eF
  have hδ:=(xaI (xaF hm hB)).le
  rw [Real.sqrt_mul (xbO hm hB J₁),
    Real.sqrt_mul (xbO hm hB J₂),
    Real.sqrt_mul (xbO hm hB J₁),
    Real.sqrt_mul (xbO hm hB J₂),
    Real.sqrt_sq (mul_nonneg aG hδ),Real.sqrt_sq (mul_nonneg aA hδ),
    Real.sqrt_sq ac,Real.sqrt_sq ad] at hh
  exact hh.trans_eq (by ring)
end
section
open Finset MeasureTheory
noncomputable def xbi {q:ℕ} [NeZero q] (P:ZMod q→ Prop) [DecidablePred P]
    (A B:ZMod q→ℂ):ℂ:=∑ h:ZMod q,if P h then A h*B (-h) else 0
theorem xly {q:ℕ} [NeZero q] (P:ZMod q→ Prop) [DecidablePred P]
    (A B C D:ZMod q→ℂ) :
    xbi P A B-xbi P C D =
      ∑ h:ZMod q,if P h then A h*B (-h)-C h*D (-h) else 0:=by
  unfold xbi
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro h _
  split_ifs <;> simp
theorem xlm {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (J₁ J₂:Finset (Fin (xaa m B)))
    (g₁ g₂:(xab B→ Bool)→ℝ)
    (aK : ∀ x,|g₁ x| ≤ 1) (aL : ∀ x,|g₂ x| ≤ 1)
    (F₁ F₂:ℝ→ℂ) {M₁ M₂ L₁ L₂:ℝ}
    (ac:0≤M₁) (ad:0≤M₂) (aG:0≤L₁) (aA:0≤L₂)
    (aI : ∀ i∈J₁,∀ x∈Set.Icc (xad (xaa m B) i)
      (xaf (xaa m B) i),‖F₁ x‖ ≤ M₁)
    (aJ : ∀ i∈J₂,∀ x∈Set.Icc (xad (xaa m B) i)
      (xaf (xaa m B) i),‖F₂ x‖ ≤ M₂)
    (bm : ∀ i∈J₁,IntervalIntegrable F₁ volume
      (xad (xaa m B) i) (xaf (xaa m B) i))
    (bc : ∀ i∈J₂,IntervalIntegrable F₂ volume
      (xad (xaa m B) i) (xaf (xaa m B) i))
    (bn : ∀ i∈J₁,∀ u∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),
      ∀ v∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),‖F₁ u-F₁ v‖ ≤ L₁*|u-v|)
    (bd : ∀ i∈J₂,∀ u∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),
      ∀ v∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),‖F₂ u-F₂ v‖ ≤ L₂*|u-v|)
    (P:ZMod q→ Prop) [DecidablePred P] :
    ‖xbi P (xaT m B q J₁ g₁ F₁)
        (xaT m B q J₂ g₂ F₂)-
      xbi P
        (xaL m B q J₁ g₁ (fun i => F₁ (xad (xaa m B) i)))
        (xaL m B q J₂ g₂ (fun i => F₂ (xad (xaa m B) i)))‖ ≤
      2*Real.sqrt (xav m B q J₁)*Real.sqrt (xav m B q J₂)*
        xac (xaa m B)*(L₁*M₂+M₁*L₂)+
      M₁*M₂*(Real.sqrt (xbw m B q J₁ g₁)*Real.sqrt (xav m B q J₂)+
        Real.sqrt (xav m B q J₁)*Real.sqrt (xbw m B q J₂ g₂)):=by
  have cT:=xli hm hB J₁ J₂ g₁ g₂ aK aL
    F₁ F₂ ac ad aG aA aI aJ bm bc bn bd P
  have aZ:=xld hm hB J₁ J₂ g₁ g₂ aK aL
    F₁ F₂ ac ad aI aJ P
  have ba:=xml hm hB J₁ J₂ g₁ g₂ aK aL
    F₁ F₂ ac ad aG aA aI aJ bm bc bn bd P
  rw [← xly] at cT aZ ba
  have fb:=norm_sub_le_norm_sub_add_norm_sub
    (xbi P (xaT m B q J₁ g₁ F₁) (xaT m B q J₂ g₂ F₂))
    (xbi P (xbB m B q J₁ g₁ F₁) (xbB m B q J₂ g₂ F₂))
    (xbi P
      (xaL m B q J₁ g₁ (fun i => F₁ (xad (xaa m B) i)))
      (xaL m B q J₂ g₂ (fun i => F₂ (xad (xaa m B) i))))
  have hinner:=norm_sub_le_norm_sub_add_norm_sub
    (xbi P (xbB m B q J₁ g₁ F₁) (xbB m B q J₂ g₂ F₂))
    (xbi P (xce m B q J₁ g₁ F₁) (xce m B q J₂ g₂ F₂))
    (xbi P
      (xaL m B q J₁ g₁ (fun i => F₁ (xad (xaa m B) i)))
      (xaL m B q J₂ g₂ (fun i => F₂ (xad (xaa m B) i))))
  exact (fb.trans (add_le_add cT (hinner.trans (add_le_add aZ ba)))).trans_eq (by ring)
end
section
open Finset MeasureTheory
open scoped SchwartzMap
theorem xnX (w:𝓢(ℝ,ℝ)) (H:ℝ→ℂ)
    {A D:ℝ} (hD:0≤D) (hH : ∀ ξ,‖H ξ‖ ≤ A*(1+|ξ|)+D) :
    ‖∫ ξ:ℝ,xaw w ξ*H ξ‖ ≤
      (A+D)*(∫ ξ:ℝ,‖xaw w ξ‖*(1+|ξ|)):=by
  calc
    _ ≤ ∫ ξ:ℝ,(A+D)*(‖xaw w ξ‖*(1+|ξ|)):=by
      apply norm_integral_le_of_norm_le ((xnW w).const_mul (A+D))
      filter_upwards [] with ξ
      rw [norm_mul]
      have he:A*(1+|ξ|)+D≤(A+D)*(1+|ξ|):=by
        nlinarith [mul_nonneg hD (abs_nonneg ξ)]
      exact (mul_le_mul_of_nonneg_left ((hH ξ).trans he) (norm_nonneg _)).trans_eq (by ring)
    _ = _:=integral_const_mul _ _
theorem xll {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (J₁ J₂:Finset (Fin (xaa m B)))
    (g₁ g₂:(xab B→ Bool)→ℝ)
    (aK : ∀ x,|g₁ x| ≤ 1) (aL : ∀ x,|g₂ x| ≤ 1)
    (F₁ F₂:ℝ→ℝ→ℂ) {M₁ M₂ L₁ L₂:ℝ}
    (ac:0≤M₁) (ad:0≤M₂) (aG:0≤L₁) (aA:0≤L₂)
    (aI : ∀ ξ,∀ i∈J₁,∀ x∈Set.Icc (xad (xaa m B) i)
      (xaf (xaa m B) i),‖F₁ ξ x‖ ≤ M₁)
    (aJ : ∀ ξ,∀ i∈J₂,∀ x∈Set.Icc (xad (xaa m B) i)
      (xaf (xaa m B) i),‖F₂ ξ x‖ ≤ M₂)
    (bm : ∀ ξ,∀ i∈J₁,IntervalIntegrable (F₁ ξ) volume
      (xad (xaa m B) i) (xaf (xaa m B) i))
    (bc : ∀ ξ,∀ i∈J₂,IntervalIntegrable (F₂ ξ) volume
      (xad (xaa m B) i) (xaf (xaa m B) i))
    (bn : ∀ ξ,∀ i∈J₁,∀ u∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),
      ∀ v∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),‖F₁ ξ u-F₁ ξ v‖ ≤ (L₁*(1+|ξ|))*|u-v|)
    (bd : ∀ ξ,∀ i∈J₂,∀ u∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),
      ∀ v∈Set.Icc (xad (xaa m B) i)
        (xaf (xaa m B) i),‖F₂ ξ u-F₂ ξ v‖ ≤ (L₂*(1+|ξ|))*|u-v|)
    (P:ZMod q→ Prop) [DecidablePred P] (w:𝓢(ℝ,ℝ)) :
    ‖∫ ξ:ℝ,xaw w ξ*
      (xbi P (xaT m B q J₁ g₁ (F₁ ξ))
          (xaT m B q J₂ g₂ (F₂ ξ))-
        xbi P
          (xaL m B q J₁ g₁ (fun i => F₁ ξ (xad (xaa m B) i)))
          (xaL m B q J₂ g₂ (fun i => F₂ ξ (xad (xaa m B) i))))‖ ≤
      (2*Real.sqrt (xav m B q J₁)*Real.sqrt (xav m B q J₂)*
          xac (xaa m B)*(L₁*M₂+M₁*L₂)+
        M₁*M₂*(Real.sqrt (xbw m B q J₁ g₁)*Real.sqrt (xav m B q J₂)+
          Real.sqrt (xav m B q J₁)*Real.sqrt (xbw m B q J₂ g₂)))*
        (∫ ξ:ℝ,‖xaw w ξ‖*(1+|ξ|)):=by
  apply xnX w
  · positivity
  · intro ξ
    have hh:=xlm hm hB J₁ J₂ g₁ g₂ aK aL (F₁ ξ) (F₂ ξ)
      ac ad (mul_nonneg aG (by positivity)) (mul_nonneg aA (by positivity))
      (aI ξ) (aJ ξ) (bm ξ) (bc ξ) (bn ξ) (bd ξ) P
    exact hh.trans_eq (by ring)
end
section
open Finset
theorem xiz {m B:ℕ} (hm:0 < m) (hB:1≤B)
    {a b N:ℝ} (hb:0 < b) (hN:0 < N)
    {i:Fin (xaa m B)}
    (hi:i∈xaQ (xaa m B)
      (Real.log (a*N)/B) (Real.log (b*N)/B))
    {x:ℝ} (hx:x∈Set.Icc (xad (xaa m B) i)
      (xaf (xaa m B) i)) :
    Real.exp ((B:ℝ)*x)/N≤b*Real.exp 1:=by
  have ae:0 < B:=by omega
  have hB0:(0:ℝ) < B:=by exact_mod_cast ae
  have hB1:(1:ℝ)≤B:=by exact_mod_cast hB
  have aS:=(mem_filter.mp hi).2.1
  have hp:(B:ℝ)^(-(1/10:ℝ))≤1:=by
    simpa using (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num:(-(1/10:ℝ))≤0))
  have al:(B:ℝ)*xac (xaa m B)≤1:=
    (xcI (B:=B) hm ae).trans hp
  have az:=xbD (xaa m B) i
  have hup:(B:ℝ)*x≤Real.log (b*N)+1:=by
    have hl:=(le_div_iff₀ hB0).mp aS
    have hm:=mul_le_mul_of_nonneg_left hx.2 hB0.le
    nlinarith
  apply (div_le_iff₀ hN).mpr
  calc
    Real.exp ((B:ℝ)*x)≤Real.exp (Real.log (b*N)+1):=Real.exp_le_exp.mpr hup
    _=b*Real.exp 1*N:=by rw [Real.exp_add,Real.exp_log (mul_pos hb hN)]; ring
end
section
open Finset MeasureTheory
theorem xkE {w w' : ℝ→ℝ} (B N ω:ℝ)
    (hw : ∀ t,HasDerivAt w (w' t) t) :
    Continuous (xaz w B N ω):=by
  exact continuous_iff_continuousAt.mpr (fun x =>
    (xfI (ω:=ω) (hw _)).continuousAt)
end
section
open Finset MeasureTheory
theorem xfQ {m B:ℕ} (hm:0 < m) (hB:1≤B)
    {a b N M D:ℝ} (hb:0 < b) (hN:0 < N) (hM:0≤M) (hD:0≤D)
    (w w' : ℝ→ℝ) (hw : ∀ t,HasDerivAt w (w' t) t)
    (hwb : ∀ t,|w t| ≤ M) (hw'b : ∀ t,|w' t| ≤ D) (β:ℝ) :
    let J:=xaQ (xaa m B) (Real.log (a*N)/B) (Real.log (b*N)/B)
    let F:=fun ξ => xaz w B N (β*ξ)
    let L:=(D+2*Real.pi*|β| * M)*((B:ℝ)*(b*Real.exp 1))
    (∀ ξ,∀ i∈J,∀ x∈Set.Icc (xad (xaa m B) i)
      (xaf (xaa m B) i),‖F ξ x‖ ≤ M)∧
    (∀ ξ,∀ i∈J,IntervalIntegrable (F ξ) volume
      (xad (xaa m B) i) (xaf (xaa m B) i))∧
    (∀ ξ,∀ i∈J,∀ u∈Set.Icc (xad (xaa m B) i)
      (xaf (xaa m B) i),
      ∀ v∈Set.Icc (xad (xaa m B) i)
      (xaf (xaa m B) i),‖F ξ u-F ξ v‖ ≤ (L*(1+|ξ|))*|u-v|):=by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro ξ i _ x _
    rw [xex]
    exact hwb _
  · intro ξ i _
    exact (xkE B N (β*ξ) hw).intervalIntegrable _ _
  · intro ξ i hi u hu v hv
    have hh:=xkG (ω:=β*ξ) (Nat.cast_nonneg B) hN hM hD hw
      (fun x hx => xiz hm hB hb hN hi hx) hwb hw'b hu hv
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [abs_mul]
    have he:D+2*Real.pi*(|β| * |ξ|)*M≤(D+2*Real.pi*|β| * M)*(1+|ξ|):=by
      have hc:0≤2*Real.pi*|β| * M:=by positivity
      nlinarith [mul_nonneg hD (abs_nonneg ξ)]
    exact (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq (by ring)
end
section
open Finset MeasureTheory
open scoped SchwartzMap
theorem xfX (m B q:ℕ) [NeZero q]
    (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (F:ℝ→ℝ→ℂ)
    (hF : ∀ x,Continuous (fun ξ => F ξ x)) (r:ZMod q) :
    Continuous (fun ξ => xaT m B q J g (F ξ) r):=by
  classical
  unfold xaT xax xbo
  apply continuous_finsetSum
  intro s _
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro n _
  split_ifs
  · exact continuous_const.mul (hF _)
  · exact continuous_const
theorem xgE (m B q:ℕ) [NeZero q]
    (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (F:ℝ→ Fin (xaa m B)→ℂ)
    (hF : ∀ i,Continuous (fun ξ => F ξ i)) (r:ZMod q) :
    Continuous (fun ξ => xaL m B q J g (F ξ) r):=by
  simp_rw [xeK]
  apply continuous_const.mul
  unfold xcv
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (hF i)
theorem xgc {ι:Type*} [Fintype ι] (f:ι→ℂ) (i:ι)
    {C:ℝ} (hC:0≤C) (hs : ∑ j,‖f j‖^2≤C) : ‖f i‖ ≤ Real.sqrt C:=by
  have hle : ‖f i‖^2≤C:=
    (single_le_sum (fun j _ => sq_nonneg ‖f j‖) (mem_univ i)).trans hs
  nlinarith [Real.sq_sqrt hC,Real.sqrt_nonneg C,norm_nonneg (f i)]
theorem xfY {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (hg : ∀ x,|g x| ≤ 1)
    (F:ℝ→ℂ) {M:ℝ} (hM:0≤M)
    (hF : ∀ i∈J,∀ x∈Set.Icc (xad (xaa m B) i)
      (xaf (xaa m B) i),‖F x‖ ≤ M) (r:ZMod q) :
    ‖xaT m B q J g F r‖ ≤ Real.sqrt (xav m B q J*M^2):=by
  apply xgc _ r (mul_nonneg (xbO hm hB J) (sq_nonneg M))
  exact (xdK hm hB J g hg F hM hF).1.trans_eq
    (by unfold xav; ring)
theorem xeL {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (hg : ∀ x,|g x| ≤ 1)
    (F:Fin (xaa m B)→ℂ) {M:ℝ} (hM:0≤M)
    (hF : ∀ i∈J,‖F i‖ ≤ M) (r:ZMod q) :
    ‖xaL m B q J g F r‖ ≤ Real.sqrt (xav m B q J*M^2):=
  xgc _ r (mul_nonneg (xbO hm hB J) (sq_nonneg M))
    (xgF hm hB J g hg F hM hF)
theorem xgL (w:𝓢(ℝ,ℝ)) (F G:ℝ→ℂ)
    (hF:Continuous F) (hG:Continuous G) {M N:ℝ}
    (hM : ∀ ξ,‖F ξ‖ ≤ M) (hN : ∀ ξ,‖G ξ‖ ≤ N) (hMN:0≤M) :
    Integrable (fun ξ => xaw w ξ*(F ξ*G ξ)):=
  (xeN w).mul_bdd (hF.mul hG).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ξ => by
      rw [norm_mul]
      exact mul_le_mul (hM ξ) (hN ξ) (norm_nonneg _) hMN))
theorem xdH (w:ℝ→ℝ) (B N β x:ℝ) :
    Continuous (fun ξ => xaz w B N (β*ξ) x):=by
  unfold xaz xcr
  exact continuous_const.mul (xfn.comp
    ((continuous_const.mul continuous_id).mul continuous_const))
theorem xfT {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (J:Finset (Fin (xaa m B)))
    (g h:(xab B→ Bool)→ℝ)
    (hg : ∀ x,|g x| ≤ 1) (hh : ∀ x,|h x| ≤ 1)
    (w₁ w₂:ℝ→ℝ) {M₁ M₂:ℝ} (ac:0≤M₁) (ad:0≤M₂)
    (an : ∀ x,|w₁ x| ≤ M₁) (ao : ∀ x,|w₂ x| ≤ M₂)
    (N β:ℝ) (w:𝓢(ℝ,ℝ)) (r:ZMod q) :
    let F:=fun ξ => xaz w₁ B N (β*ξ)
    let G:=fun ξ => xaz w₂ B N (-β*ξ)
    Integrable (fun ξ => xaw w ξ*
      (xaT m B q J g (F ξ) r*xaT m B q J h (G ξ) (-r)))∧
    Integrable (fun ξ => xaw w ξ*
      (xaL m B q J g (fun i => F ξ (xad (xaa m B) i)) r*
        xaL m B q J h (fun i => G ξ (xad (xaa m B) i)) (-r))):=by
  dsimp only
  have hF (ξ x:ℝ) : ‖xaz w₁ B N (β*ξ) x‖ ≤ M₁:=by
    rw [xex]
    exact an _
  have hG (ξ x:ℝ) : ‖xaz w₂ B N (-β*ξ) x‖ ≤ M₂:=by
    rw [xex]
    exact ao _
  constructor
  · refine xgL
      (w:=w) (M:=Real.sqrt (xav m B q J*M₁^2))
      (N:=Real.sqrt (xav m B q J*M₂^2)) _ _ ?_ ?_ ?_ ?_ ?_
    · exact xfX m B q J g _
        (fun x => xdH _ _ _ _ x) _
    · exact xfX m B q J h _
        (fun x => xdH _ _ _ _ x) _
    · intro ξ
      exact xfY hm hB J g hg _ ac (fun _ _ x _ => hF ξ x) r
    · intro ξ
      exact xfY hm hB J h hh _ ad (fun _ _ x _ => hG ξ x) (-r)
    · positivity
  · refine xgL
      (w:=w) (M:=Real.sqrt (xav m B q J*M₁^2))
      (N:=Real.sqrt (xav m B q J*M₂^2)) _ _ ?_ ?_ ?_ ?_ ?_
    · exact xgE m B q J g _
        (fun i => xdH _ _ _ _ _) _
    · exact xgE m B q J h _
        (fun i => xdH _ _ _ _ _) _
    · intro ξ
      exact xeL hm hB J g hg _ ac (fun i _ => hF ξ _) r
    · intro ξ
      exact xeL hm hB J h hh _ ad (fun i _ => hG ξ _) (-r)
    · positivity
end
section
open Finset Filter
open scoped Topology
private theorem xkz {ι κ:Type*} [Fintype ι] [DecidableEq ι]
    (S:Finset κ) (J:κ→ Finset ι) (w:ι→ℝ) (hw : ∀ i,0≤w i)
    (K:ℝ) (hK : ∀ i,((S.filter (fun k => i∈J k)).card:ℝ)≤K) :
    (∑ k∈S,∑ i∈J k,w i)≤K*∑ i,w i:=by
  classical
  have he (k:κ):(∑ i∈J k,w i) = ∑ i,if i∈J k then w i else 0:=by
    rw [← sum_filter]
    simp
  simp_rw [he]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  have hc:(∑ k∈S,if i∈J k then w i else 0) =
      ((S.filter (fun k => i∈J k)).card:ℝ)*w i:=by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [hc]
  exact mul_le_mul_of_nonneg_right (hK i) (hw i)
theorem xlj
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay) :
    ∃ C:ℝ,0 < C∧∀ m:ℕ,0 < m→∀ᶠ B:ℕ in atTop,
      ∀ q:ℕ,[NeZero q]→ q≤B→
      ∀ (t L U:ℝ),0 < t→ L≤U→∀ S:Finset ℤ,
      ∀ g:(xab B→ Bool)→ℝ,
      (∑ k∈S,∑ i∈xaQ (xaa m B)
          (((k:ℝ)*t+L)/B) (((k:ℝ)*t+U)/B),
        ∑ r:(ZMod q)ˣ,
          (xac (xaa m B)/(q.totient:ℝ))*
            xas m B q g (i,r)^2) ≤
        C*((1+U-L)/t+1)*(∑ x,xar (xab B) x*g x^2):=by
  obtain ⟨C,hC,aa⟩ :=xfW hSD hSW hM hMP
  refine ⟨C,hC,?_⟩
  intro m hm
  filter_upwards [aa m hm,eventually_ge_atTop 1] with B ah hB
  intro q _ hq t L U ht hLU S g
  have ae:0 < B:=by omega
  have hB0:(0:ℝ) < B:=by exact_mod_cast ae
  have hδ:=xaI (xaF hm ae)
  let J:=fun k:ℤ => xaQ (xaa m B)
    (((k:ℝ)*t+L)/B) (((k:ℝ)*t+U)/B)
  let w:=fun i:Fin (xaa m B) =>
    ∑ r:(ZMod q)ˣ,(xac (xaa m B)/(q.totient:ℝ))*
      xas m B q g (i,r)^2
  have hw : ∀ i,0≤w i:=by intro i; dsimp [w]; positivity
  have al:(B:ℝ)*xac (xaa m B)≤1:=by
    have hp:(B:ℝ)^(-(1/10:ℝ))≤1:=by
      simpa using (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤B by exact_mod_cast hB)
        (by norm_num:(-(1/10:ℝ))≤0))
    exact (xcI hm ae).trans hp
  have hK : ∀ i,((S.filter (fun k => i∈J k)).card:ℝ)≤(1+U-L)/t+1:=by
    intro i
    refine (xeu hB0 ht hLU (xaF hm ae) S i).trans ?_
    exact add_le_add (div_le_div_of_nonneg_right (by linarith) ht.le) (le_refl _)
  have hsum:=xkz S J w hw _ hK
  have cm:(∑ i,w i)≤C*(∑ x,xar (xab B) x*g x^2):=by
    simpa only [w,Fintype.sum_prod_type] using ah q hq g
  have hK0:0≤(1+U-L)/t+1:=by
    have hu:0≤1+U-L:=by linarith
    positivity
  exact hsum.trans ((mul_le_mul_of_nonneg_left cm hK0).trans_eq (by ring))
end
section
open Finset Filter
open scoped Topology
theorem xfE {m B:ℕ} (hm:0 < m) (hB:1≤B)
    {t L U:ℝ} (hLU:L≤U) (k:ℤ) :
    ((xaQ (xaa m B) (((k:ℝ)*t+L)/B)
      (((k:ℝ)*t+U)/B)).card:ℝ)*xac (xaa m B)≤(U-L+2)/B:=by
  have ae:0 < B:=by omega
  have hB0:(0:ℝ) < B:=by exact_mod_cast ae
  have ax:((k:ℝ)*t+L)/B≤((k:ℝ)*t+U)/B:=
    div_le_div_of_nonneg_right (by linarith) hB0.le
  have hh:=xfL (xaF hm ae) ax
  have al:(B:ℝ)*xac (xaa m B)≤1:=by
    refine (xcI hm ae).trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ)≤B by exact_mod_cast hB) (by norm_num:(-(1/10:ℝ))≤0)
  refine hh.trans ?_
  apply (le_div_iff₀ hB0).mpr
  have he:(((k:ℝ)*t+U)/B-((k:ℝ)*t+L)/B)*(B:ℝ)=U-L:=by field_simp; ring
  nlinarith
theorem xgb
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay) :
    ∃ C:ℝ,0 < C∧∀ m:ℕ,0 < m→∀ᶠ B:ℕ in atTop,
      ∀ q:ℕ,[NeZero q]→ q≤B→
      ∀ t L U:ℝ,0 < t→ L≤U→∀ S:Finset ℤ,
      (∑ k∈S,xav m B q
        (xaQ (xaa m B) (((k:ℝ)*t+L)/B) (((k:ℝ)*t+U)/B))) ≤
        ((q:ℝ)/(q.totient:ℝ))*((U-L+2)/B)*C*((1+U-L)/t+1):=by
  obtain ⟨C,hC,aa⟩ :=xlj hSD hSW hM hMP
  refine ⟨C,hC,?_⟩
  intro m hm
  filter_upwards [aa m hm,eventually_ge_atTop 1] with B ah hB
  intro q _ hq t L U ht hLU S
  have ae:0 < B:=by omega
  let J:=fun k:ℤ => xaQ (xaa m B)
    (((k:ℝ)*t+L)/B) (((k:ℝ)*t+U)/B)
  let E:=fun k => ∑ i∈J k,∑ r:(ZMod q)ˣ,
    (xac (xaa m B)/(q.totient:ℝ))*xas m B q (fun _ => 1) (i,r)^2
  have hδ:=(xaI (xaF hm ae)).le
  have hE : ∀ k,0≤E k:=fun k => by dsimp [E]; positivity
  have af (k:ℤ):xav m B q (J k) ≤
      ((q:ℝ)/(q.totient:ℝ))*((U-L+2)/B)*E k:=by
    unfold xav
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (xfE hm hB hLU k) (by positivity)) (hE k)
  have hsum:=ah q hq t L U ht hLU S (fun _ => 1)
  have bU:(∑ x,xar (xab B) x*(1:ℝ)^2)=1:=by
    simpa only [one_pow,mul_one,xar] using (xdz (fun p:xab B => 1/(p.val:ℝ)))
  rw [bU,mul_one] at hsum
  calc
    _ ≤ ∑ k∈S,((q:ℝ)/(q.totient:ℝ))*((U-L+2)/B)*E k:=sum_le_sum (fun k _ => af k)
    _=((q:ℝ)/(q.totient:ℝ))*((U-L+2)/B)*(∑ k∈S,E k):=(mul_sum _ _ _).symm
    _ ≤ _:=by
      have hc0:0≤((q:ℝ)/(q.totient:ℝ))*((U-L+2)/B):=by
        have:0≤U-L+2:=by linarith
        positivity
      exact (mul_le_mul_of_nonneg_left hsum hc0).trans_eq (by ring)
end
section
open Finset Filter
open scoped Topology
theorem xoT {ι κ:Type*} [Fintype ι] [DecidableEq ι]
    (S:Finset κ) (J:κ→ Finset ι) (w:ι→ℝ) (hw : ∀ i,0≤w i)
    (K:ℝ) (hK : ∀ i,((S.filter (fun k => i∈J k)).card:ℝ)≤K) :
    (∑ k∈S,∑ i∈J k,w i)≤K*∑ i,w i:=by
  classical
  have he (k:κ):(∑ i∈J k,w i) = ∑ i,if i∈J k then w i else 0:=by
    rw [← sum_filter]
    simp
  simp_rw [he]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  have hc:(∑ k∈S,if i∈J k then w i else 0) =
      ((S.filter (fun k => i∈J k)).card:ℝ)*w i:=by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [hc]
  exact mul_le_mul_of_nonneg_right (hK i) (hw i)
theorem xlg
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay) :
    ∃ C:ℝ,0 < C∧∀ m:ℕ,0 < m→∀ᶠ B:ℕ in atTop,
      ∀ q:ℕ,[NeZero q]→ q≤B→
      ∀ t L U:ℝ,0 < t→ L≤U→∀ S:Finset ℤ,
      ∀ g:(xab B→ Bool)→ℝ,
      (∑ k∈S,xbw m B q
        (xaQ (xaa m B) (((k:ℝ)*t+L)/B) (((k:ℝ)*t+U)/B)) g) ≤
        ((q:ℝ)/(q.totient:ℝ))*((U-L+2)/B)*C*((1+U-L)/t+1)*
          (B:ℝ)^(-(1/40:ℝ))*(∑ x,xar (xab B) x*g x^2):=by
  obtain ⟨C,hC,aa⟩ :=xla hSD hSW hM hMP
  refine ⟨C,hC,?_⟩
  intro m hm
  filter_upwards [aa m hm,eventually_ge_atTop 1] with B ah hB
  intro q _ hq t L U ht hLU S g
  have ae:0 < B:=by omega
  have hB0:(0:ℝ) < B:=by exact_mod_cast ae
  let J:=fun k:ℤ => xaQ (xaa m B)
    (((k:ℝ)*t+L)/B) (((k:ℝ)*t+U)/B)
  let w:=fun i:Fin (xaa m B) => ∑ r:(ZMod q)ˣ,
    (xac (xaa m B)/(q.totient:ℝ))*
      (xas m B q g (i,r)-xai (fun s => xas m B q g (i,s)))^2
  have hδ:=(xaI (xaF hm ae)).le
  have hw : ∀ i,0≤w i:=fun i => by dsimp [w]; positivity
  have al:(B:ℝ)*xac (xaa m B)≤1:=by
    refine (xcI hm ae).trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ)≤B by exact_mod_cast hB) (by norm_num:(-(1/10:ℝ))≤0)
  have hK : ∀ i,((S.filter (fun k => i∈J k)).card:ℝ)≤(1+U-L)/t+1:=by
    intro i
    refine (xeu hB0 ht hLU (xaF hm ae) S i).trans ?_
    exact add_le_add (div_le_div_of_nonneg_right (by linarith) ht.le) le_rfl
  have hsum:=xoT S J w hw _ hK
  have cm:(∑ i,w i)≤C*(B:ℝ)^(-(1/40:ℝ))*
      (∑ x,xar (xab B) x*g x^2):=by
    simpa only [w,Fintype.sum_prod_type] using ah q hq g
  have hκ:0≤(1+U-L)/t+1:=by
    have:0≤1+U-L:=by linarith
    positivity
  have af (k:ℤ):xbw m B q (J k) g ≤
      ((q:ℝ)/(q.totient:ℝ))*((U-L+2)/B)*(∑ i∈J k,w i):=by
    unfold xbw
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (xfE hm hB hLU k) (by positivity))
      (sum_nonneg (fun i _ => hw i))
  calc
    _ ≤ ∑ k∈S,((q:ℝ)/(q.totient:ℝ))*((U-L+2)/B)*(∑ i∈J k,w i):=
      sum_le_sum (fun k _ => af k)
    _=((q:ℝ)/(q.totient:ℝ))*((U-L+2)/B)*(∑ k∈S,∑ i∈J k,w i):=
      (mul_sum _ _ _).symm
    _≤((q:ℝ)/(q.totient:ℝ))*((U-L+2)/B)*(((1+U-L)/t+1)*
        (C*(B:ℝ)^(-(1/40:ℝ))*(∑ x,xar (xab B) x*g x^2))):=by
      have eA:0≤((q:ℝ)/(q.totient:ℝ))*((U-L+2)/B):=by
        have:0≤U-L+2:=by linarith
        positivity
      exact mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left cm hκ)) eA
    _ = _:=by ring
end
section
open Finset
theorem xoU {ι:Type*} (S:Finset ι) (A D:ι→ℝ)
    (hA : ∀ i∈S,0≤A i) (hD : ∀ i∈S,0≤D i) :
    (∑ i∈S,Real.sqrt (A i)*Real.sqrt (D i)) ≤
      Real.sqrt (∑ i∈S,A i)*Real.sqrt (∑ i∈S,D i):=by
  have hh:=sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (A i)) (fun i => Real.sqrt (D i))
  have ha:(∑ i∈S,Real.sqrt (A i)^2) = ∑ i∈S,A i:=
    sum_congr rfl (fun i hi => Real.sq_sqrt (hA i hi))
  have hd:(∑ i∈S,Real.sqrt (D i)^2) = ∑ i∈S,D i:=
    sum_congr rfl (fun i hi => Real.sq_sqrt (hD i hi))
  rw [ha,hd] at hh
  apply (sq_le_sq₀ (sum_nonneg (fun i _ => by positivity)) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (sum_nonneg hA),Real.sq_sqrt (sum_nonneg hD)]
  exact hh
theorem xhi {ι:Type*} (S:Finset ι) (A R:ι→ℝ)
    (hA : ∀ i∈S,0≤A i) (hR : ∀ i∈S,0≤R i)
    {D r:ℝ} (hD:0≤D) (hAt : ∑ i∈S,A i≤D)
    (hRt : ∑ i∈S,R i≤D*r) :
    (∑ i∈S,Real.sqrt (A i)*Real.sqrt (R i))≤D*Real.sqrt r:=by
  calc
    _≤Real.sqrt (∑ i∈S,A i)*Real.sqrt (∑ i∈S,R i):=
      xoU S A R hA hR
    _≤Real.sqrt D*Real.sqrt (D*r):=
      mul_le_mul (Real.sqrt_le_sqrt hAt) (Real.sqrt_le_sqrt hRt)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _:=by
      rw [Real.sqrt_mul hD]
      calc
        _=(Real.sqrt D)^2*Real.sqrt r:=by ring
        _ = _:=by rw [Real.sq_sqrt hD]
end
section
open Finset
noncomputable def xbF {A:Type*} [Fintype A]
    (μ:A→ℝ) (K:A→ A→ℝ) (u v:A→ℝ):ℝ:=
  ∑ a,μ a*u a*xbU μ K v a
theorem xje {A:Type*} [Fintype A]
    (μ:A→ℝ) (K:A→ A→ℝ) (hμ : ∀ a,0 ≤ μ a)
    {C:ℝ} (hC:0≤C)
    (hrow : ∀ a,(∑ b,μ b*|K a b|)≤C)
    (hcol : ∀ b,(∑ a,μ a*|K a b|)≤C) (u v:A→ℝ) :
    |xbF μ K u v| ≤
      C*Real.sqrt (∑ a,μ a*u a^2)*Real.sqrt (∑ a,μ a*v a^2):=by
  have hu:0 ≤ ∑ a,μ a*u a^2:=sum_nonneg (fun a _ => mul_nonneg (hμ a) (sq_nonneg _))
  have hv:0 ≤ ∑ a,μ a*v a^2:=sum_nonneg (fun a _ => mul_nonneg (hμ a) (sq_nonneg _))
  have hs:xbF μ K u v^2 ≤
      (∑ a,μ a*u a^2)*(∑ a,μ a*xbU μ K v a^2):=by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro a _
      exact mul_nonneg (hμ a) (sq_nonneg _)
    · intro a _
      exact mul_nonneg (hμ a) (sq_nonneg _)
    · intro a _
      ring_nf
      exact le_rfl
  have dk:=xjd μ K hμ hC hrow hcol v
  have hh:=hs.trans (mul_le_mul_of_nonneg_left dk hu)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hu,Real.sq_sqrt hv]
  exact hh.trans_eq (by ring)
theorem xfx {A:Type*} [Fintype A]
    (μ:A→ℝ) (K:A→ A→ℝ) (hμ : ∀ a,0 ≤ μ a)
    {C:ℝ} (hC:0≤C)
    (hrow : ∀ a,(∑ b,μ b*|K a b|)≤C)
    (hcol : ∀ b,(∑ a,μ a*|K a b|)≤C) (u v:A→ℝ)
    {U V:ℝ} (hu:(∑ a,μ a*u a^2)≤U) (hv:(∑ a,μ a*v a^2)≤V) :
    |xbF μ K u v| ≤ C*Real.sqrt U*Real.sqrt V:=by
  apply (xje μ K hμ hC hrow hcol u v).trans
  gcongr
theorem xjg {A:Type*} [Fintype A]
    (μ:A→ℝ) (K:A→ A→ℝ) (u v s t:A→ℝ) :
    xbF μ K u v-xbF μ K s t =
      xbF μ K (fun a => u a-s a) v+
        xbF μ K s (fun a => v a-t a):=by
  simp only [xbF,xbU,mul_sum,mul_sub,sub_mul,
    sum_sub_distrib]
  ring
theorem xjf {A:Type*} [Fintype A]
    (μ:A→ℝ) (K:A→ A→ℝ) (hμ : ∀ a,0 ≤ μ a)
    {C:ℝ} (hC:0≤C)
    (hrow : ∀ a,(∑ b,μ b*|K a b|)≤C)
    (hcol : ∀ b,(∑ a,μ a*|K a b|)≤C) (u v s t:A→ℝ)
    {e₁ e₂ U V:ℝ}
    (aZ:(∑ a,μ a*(u a-s a)^2)≤e₁)
    (ba:(∑ a,μ a*(v a-t a)^2)≤e₂)
    (hU:(∑ a,μ a*s a^2)≤U) (hV:(∑ a,μ a*v a^2)≤V) :
    |xbF μ K u v-xbF μ K s t| ≤
      C*(Real.sqrt e₁*Real.sqrt V+Real.sqrt U*Real.sqrt e₂):=by
  rw [xjg]
  exact (abs_add_le _ _).trans ((add_le_add
    (xfx μ K hμ hC hrow hcol _ _ aZ hV)
    (xfx μ K hμ hC hrow hcol _ _ hU ba)).trans_eq (by ring))
end
section
open Finset
open Classical in
theorem xkJ {D:Type*} [DecidableEq D] {B q:ℕ} [NeZero q]
    (lower upper:D→ℝ)
    (ai : ∀ d e s,s∈Set.Ioc (lower d) (upper d)→
      s∈Set.Ioc (lower e) (upper e)→ d=e)
    (n:ℕ) (hn:n.Coprime q) (i:D) (c:ℝ) :
    (∑ r:(ZMod q)ˣ,if xaA B q lower upper n=some (i,r) then c else 0) =
      if Real.log n/B∈Set.Ioc (lower i) (upper i) then c else 0:=by
  classical
  simp_rw [xco B q lower upper ai]
  by_cases hi:Real.log n/B∈Set.Ioc (lower i) (upper i)
  · simp only [hi,true_and,ite_true]
    rw [sum_eq_single (ZMod.unitOfCoprime n hn)]
    · simp
    · intro r _ hr
      have hne:(n:ZMod q) ≠ (r:ZMod q):=by
        intro he
        apply hr
        exact Units.ext he.symm
      simp [hne]
    · simp
  · simp [hi]
noncomputable def xbh (m B:ℕ)
    (g:(xab B→ Bool)→ℝ) (i:Fin (xaa m B)):ℝ:=
  ∑ n∈xaJ (xab B),
    if Real.log n/B∈Set.Ioc (xad (xaa m B) i)
      (xaf (xaa m B) i) then
      xaX (xab B) (xaZ (xab B) g) n else 0
theorem xeC {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (hcut:q≤xae B)
    (g:(xab B→ Bool)→ℝ) (i:Fin (xaa m B)) :
    xac (xaa m B)*
      xai (fun r => xas m B q g (i,r)) =
      xbh m B g i:=by
  classical
  have havg:xac (xaa m B)*
      xai (fun r => xas m B q g (i,r)) =
      ∑ r:(ZMod q)ˣ,(xac (xaa m B)/(q.totient:ℝ))*
        xas m B q g (i,r):=by
    unfold xai
    rw [← mul_sum]
    simp only [ZMod.card_units_eq_totient]
    ring
  rw [havg]
  simp_rw [← xdd hm hB g]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  have hcop:=xgp (xaW B) (NeZero.ne q)
    (fun p hp => hcut.trans_lt (by exact_mod_cast (mem_filter.mp hp).2)) hn
  exact xkJ (B:=B) (q:=q) _ _
    (xcH (xaF hm hB)) n hcop i
      (xaX (xab B) (xaZ (xab B) g) n)
end
section
open MeasureTheory Finset
open Classical in
theorem xfP (x a b:ℝ) :
    IntervalIntegrable (fun t:ℝ => if t < x then (1:ℝ) else 0) volume a b:=by
  have h:=(intervalIntegrable_const:IntervalIntegrable (fun _:ℝ => (1:ℝ)) volume a b)
  have heq:(Set.Iio x).indicator (fun _:ℝ => (1:ℝ)) =
      (fun t => if t < x then (1:ℝ) else 0):=by
    funext t
    rfl
  rw [← heq]
  exact intervalIntegrable_iff.mpr (h.def'.indicator measurableSet_Iio)
open Classical in
theorem xjZ {C E A:Type*} [Fintype E] [DecidableEq A]
    (v:E→ℝ) (cell:C→ E→ Option A) (location:E→ℝ)
    (c:C) (a:A) (lo hi:ℝ) :
    IntervalIntegrable
      (fun t => xbn v cell (fun e => location e≤t) c a) volume lo hi:=by
  simp only [xdq,not_le]
  have hs:IntervalIntegrable (∑ e:E,fun t =>
      if t < location e∧cell c e=some a then v e else 0) volume lo hi:=by
    apply IntervalIntegrable.sum
    intro e _
    by_cases he:cell c e=some a
    · simpa only [he,and_true,mul_ite,mul_one,mul_zero] using
        (xfP (location e) lo hi).const_mul (v e)
    · simp only [he,and_false,↓reduceIte]
      exact intervalIntegrable_const
  convert! hs using 1
  funext t
  exact (Finset.sum_apply t Finset.univ
    (fun e:E => fun s:ℝ => if s < location e∧cell c e=some a then v e else 0)).symm
open Classical in
theorem xmC {C E A:Type*} [Fintype E] [DecidableEq A]
    (v:E→ℝ) (cell:C→ E→ Option A) (location:E→ℝ)
    (c:C) (a:A) {lo hi:ℝ} (ak:lo < hi) :
    xam (fun e => v e*xaU lo hi (location e)) (cell c) a =
      (∫ t in lo..hi,xbn v cell (fun e => location e≤t) c a)/(hi - lo):=by
  simp only [xdq,not_le]
  rw [intervalIntegral.integral_finsetSum]
  · unfold xam
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he:cell c e=some a
    · simp only [he,and_true,↓reduceIte]
      rw [xhz ak]
      have heq:(fun t => if t < location e then v e else 0) =
          (fun t => v e*(if t < location e then 1 else 0)):=by funext t; split_ifs <;> simp
      rw [heq,intervalIntegral.integral_const_mul]
      ring
    · simp [he]
  · intro e _
    by_cases he:cell c e=some a
    · simpa only [he,and_true,mul_ite,mul_one,mul_zero] using
        (xfP (location e) lo hi).const_mul (v e)
    · simp only [he,and_false,↓reduceIte]
      exact intervalIntegrable_const
open Classical in
theorem xmD {C E A:Type*} [Fintype E] [DecidableEq A]
    (v:E→ℝ) (cell:C→ E→ Option A) (location:E→ℝ)
    (c:C) (a:A) {lo hi ε:ℝ} (ak:lo < hi) (profile:ℝ→ℝ)
    (cx:IntervalIntegrable profile volume lo hi)
    (dL : ∀ t∈Set.Icc lo hi,
      |xbn v cell (fun e => location e≤t) c a - profile t| ≤ ε) :
    |xam (fun e => v e*xaU lo hi (location e)) (cell c) a -
      (∫ t in lo..hi,profile t)/(hi - lo)| ≤ ε:=by
  rw [xmC v cell location c a ak,← sub_div,
    ← intervalIntegral.integral_sub
      (xjZ v cell location c a lo hi) cx]
  rw [abs_div,abs_of_pos (sub_pos.mpr ak)]
  apply (div_le_iff₀ (sub_pos.mpr ak)).mpr
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=lo) (b:=hi) (f:=fun t =>
      xbn v cell (fun e => location e≤t) c a - profile t)
    (C:=ε) (fun t ht => by
      rw [Real.norm_eq_abs]
      exact dL t (Set.uIcc_of_le ak.le ▸ Set.uIoc_subset_uIcc ht))
  simpa only [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ak)] using h
end
section
open MeasureTheory Set
open Classical in
theorem xic (f:ℝ→ℝ) (θ a b t:ℝ) :
    xbm f θ a b t = ∫ s in min (b - t) (max θ (a - t))..b - t,f s:=by
  unfold xbm
  by_cases h:max θ (a - t)≤b - t
  · rw [if_pos h,min_eq_right h]
  · rw [if_neg h,min_eq_left (le_of_not_ge h)]
    simp
open Classical in
theorem xib (f:ℝ→ℝ) {lo hi:ℝ}
    (hf:ContinuousOn f (Ici lo)) (a b t:ℝ) :
    ContinuousOn (fun θ => xbm f θ a b t) (Icc lo hi):=by
  by_cases hb:lo≤b - t
  · have hfi:IntegrableOn f (uIcc lo (b - t)) volume:=by
      rw [uIcc_of_le hb]
      exact (hf.mono (fun _ hx => hx.1)).integrableOn_Icc
    have hp:=intervalIntegral.continuousOn_primitive_interval_left hfi
    have hc:Continuous (fun θ:ℝ => min (b - t) (max θ (a - t))):=
      continuous_const.min (continuous_id.max continuous_const)
    have hm:MapsTo (fun θ:ℝ => min (b - t) (max θ (a - t))) (Icc lo hi)
        (uIcc lo (b - t)):=by
      intro θ hθ
      rw [uIcc_of_le hb]
      exact ⟨le_min hb (hθ.1.trans (le_max_left _ _)),min_le_left _ _⟩
    exact (hp.comp hc.continuousOn hm).congr
      (fun θ _ => xic f θ a b t)
  · apply (continuousOn_const (c:=(0:ℝ))).congr
    intro θ hθ
    unfold xbm
    have h : ¬max θ (a - t)≤b - t:=by
      intro he
      exact hb (hθ.1.trans ((le_max_left _ _).trans he))
    exact if_neg h
open Classical in
theorem xnO (v:ℕ→ℝ) (z:ℝ) (H B:ℕ)
    {lo hi:ℝ} (hlo:0 < lo) (ak:lo≤hi) (a b t:ℝ) :
    IntervalIntegrable
      (fun θ => xbm (xaP v z H B) θ a b t)
      volume lo hi:=by
  have hc:ContinuousOn (xaP v z H B) (Ici lo):=by
    intro s hs
    exact (xet v z H B (hlo.trans_le hs)).continuousAt.continuousWithinAt
  exact (xib _ hc a b t).intervalIntegrable_of_Icc ak
end
section
open Filter MeasureTheory
open scoped Topology
open Classical in
noncomputable def xcL (f:ℝ→ℝ) (lo hi a b t:ℝ):ℝ:=
  (∫ θ in lo..hi,xbm f θ a b t)/(hi - lo)
open Classical in
theorem xma
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan) :
    ∃ v:ℕ→ℝ,v 0=xaS (1/4)∧0 < v 0∧
      ∃ H:ℕ,∃ C:ℝ,0 < C∧∀ᶠ B:ℕ in atTop,
        ∀ (D:Type*) [DecidableEq D],∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ)→
        ∀ lo hi:ℝ,(B:ℝ)^(-(1/10:ℝ))≤lo→ lo < hi→
        ∀ lower upper:D→ℝ,
        (∀ d e s,s∈Set.Ioc (lower d) (upper d)→ s∈Set.Ioc (lower e) (upper e)→ d=e)→
        (∀ d,upper d≤16/5)→∀ c:xab B→ Bool,∀ d:D,∀ r:(ZMod q)ˣ,
        |xam
            (fun e => xag (xab B) e *
              xaU lo hi (Real.log (xah (xab B) e)/B))
            (xal (xab B) (xaA B q lower upper) c) (d,r) -
          xcL (xaP v (1/4) H B)
            lo hi (lower d) (upper d)
            (Real.log (xah (xab B) c)/B)/q.totient| ≤
          C*(B:ℝ)^(-(80:ℝ)):=by
  obtain ⟨v,hv,bj,H,C,hC,aa⟩ :=xkd hSD hSW hM
  refine ⟨v,hv,bj,H,C,hC,?_⟩
  filter_upwards [aa,eventually_ge_atTop 1] with B ah hB
  intro D _ q _ hq lo hi hlo ak lower upper ai ap c d r
  have ae:0 < (B:ℝ):=by exact_mod_cast (show 0 < B by omega)
  have ef:0 < lo:=(Real.rpow_pos_of_pos ae _).trans_le hlo
  have hip:=(xnO v (1/4) H B
    ef ak.le (lower d) (upper d)
    (Real.log (xah (xab B) c)/B)).div_const (q.totient:ℝ)
  have herr:=xmD
    (xag (xab B))
    (xal (xab B) (xaA B q lower upper))
    (fun e => Real.log (xah (xab B) e)/B)
    c (d,r) ak _ hip (fun θ hθ =>
      ah D q hq θ (hlo.trans hθ.1) lower upper ai ap c d r)
  simpa only [xcL,intervalIntegral.integral_div,div_div,mul_comm] using herr
end
section
open MeasureTheory Set
open Classical in
theorem xid (f:ℝ→ℝ) {a b:ℝ}
    (hab:a≤b) (θ:ℝ) :
    xbm f θ a b 0 = ∫ s in a..b,if θ < s then f s else 0:=by
  have heq:(fun s => if θ < s then f s else 0)=(Ioi θ).indicator f:=by
    funext s
    rfl
  rw [heq,intervalIntegral.integral_of_le hab,integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,inter_comm,Ioc_inter_Ioi]
  unfold xbm
  simp only [sub_zero]
  by_cases h:max θ a≤b
  · rw [if_pos h,intervalIntegral.integral_of_le h,max_comm]
  · rw [if_neg h]
    have bJ:Ioc (max a θ) b = ∅:=Ioc_eq_empty_of_le (by simpa [max_comm] using (le_of_not_ge h))
    rw [bJ]
    simp
open Classical in
theorem xkr (f:ℝ→ℝ) (hf:Continuous f)
    (lo hi a b:ℝ) :
    IntegrableOn (fun p:ℝ × ℝ => if p.1 < p.2 then f p.2 else 0)
      (uIoc lo hi ×ˢ uIoc a b):=by
  have aH:IntegrableOn (fun p:ℝ × ℝ => f p.2) (uIcc lo hi ×ˢ uIcc a b):=
    (hf.comp continuous_snd).continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  have ag:=aH.mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hset:MeasurableSet {p:ℝ × ℝ | p.1 < p.2}:=measurableSet_lt measurable_fst measurable_snd
  have h:=ag.indicator hset
  convert! h using 1
open Classical in
theorem xmG (f:ℝ→ℝ) (hf:Continuous f)
    {lo hi a b:ℝ} (ak:lo < hi) (hab:a≤b) :
    xcL f lo hi a b 0 =
      ∫ s in a..b,xaU lo hi s*f s:=by
  unfold xcL
  have eU:(fun θ => xbm f θ a b 0) =
      (fun θ => ∫ s in a..b,if θ < s then f s else 0):=by
    funext θ
    exact xid f hab θ
  rw [eU,intervalIntegral_intervalIntegral_swap (F:=fun θ s => if θ < s then f s else 0)
    (a:=lo) (b:=hi) (c:=a) (d:=b) (xkr f hf lo hi a b)]
  have hin (s:ℝ):(∫ θ in lo..hi,if θ < s then f s else 0) =
      (hi - lo)*(xaU lo hi s*f s):=by
    have heq:(fun θ => if θ < s then f s else 0) =
        (fun θ => (if θ < s then (1:ℝ) else 0)*f s):=by
      funext θ
      split_ifs <;> simp
    rw [heq,intervalIntegral.integral_mul_const,xfO ak.le]
    unfold xaU
    field_simp [(sub_pos.mpr ak).ne']
  simp_rw [hin]
  rw [intervalIntegral.integral_const_mul]
  exact mul_div_cancel_left₀ _ (sub_pos.mpr ak).ne'
end
section
open scoped NNReal
noncomputable def xbX (f:ℝ→ℝ) (lo hi x:ℝ):ℝ:=
  xaU lo hi x*f (max lo x)
theorem xmE (f:ℝ→ℝ) {lo hi M:ℝ} (ak:lo < hi)
    (aa : ∀ x∈Set.Ici lo,|f x| ≤ M) (x:ℝ) :
    |xbX f lo hi x| ≤ M:=by
  have hr:=xeg ak x
  have hf:=aa (max lo x) (Set.mem_Ici.mpr (le_max_left _ _))
  rw [xbX,abs_mul,abs_of_nonneg hr.1]
  exact (mul_le_mul_of_nonneg_right hr.2 (abs_nonneg _)).trans (by simpa using hf)
theorem xfj (f:ℝ→ℝ) {lo:ℝ} {L:ℝ≥0}
    (hLip:LipschitzOnWith L f (Set.Ici lo)) :
    LipschitzWith L (fun x => f (max lo x)):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h:=hLip.dist_le_mul (max lo x) (Set.mem_Ici.mpr (le_max_left lo x))
    (max lo y) (Set.mem_Ici.mpr (le_max_left lo y))
  have hm:dist (max lo x) (max lo y)≤dist x y:=by
    simpa only [id_eq,NNReal.coe_one,one_mul] using (LipschitzWith.id.const_max lo).dist_le_mul x y
  exact h.trans (mul_le_mul_of_nonneg_left hm L.coe_nonneg)
theorem xmF (f:ℝ→ℝ) {lo hi:ℝ} {M L:ℝ≥0}
    (ak:lo < hi) (aa : ∀ x∈Set.Ici lo,|f x| ≤ M)
    (hLip:LipschitzOnWith L f (Set.Ici lo)) :
    LipschitzWith ⟨(L:ℝ)+(1/(hi - lo))*(M:ℝ),by positivity⟩ (xbX f lo hi):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hrx:=xeg ak x
  have hrd:=(xhA ak).dist_le_mul x y
  have hfd:=(xfj f hLip).dist_le_mul x y
  rw [Real.dist_eq,Real.dist_eq] at hrd hfd
  have hfy:=aa (max lo y) (Set.mem_Ici.mpr (le_max_left _ _))
  change |xbX f lo hi x - xbX f lo hi y| ≤
    ((L:ℝ)+(1/(hi - lo))*(M:ℝ)) * |x - y|
  calc
    _ = |xaU lo hi x*(f (max lo x) - f (max lo y)) +
      (xaU lo hi x - xaU lo hi y)*f (max lo y)|:=by
        unfold xbX
        congr 1
        ring
    _ ≤ |xaU lo hi x*(f (max lo x) - f (max lo y))| +
      |(xaU lo hi x - xaU lo hi y)*f (max lo y)|:=abs_add_le _ _
    _≤(L:ℝ) * |x - y| + ((1/(hi - lo)) * |x - y|)*M:=by
      rw [abs_mul,abs_mul,abs_of_nonneg hrx.1]
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_right hrx.2 (abs_nonneg _)).trans (by simpa using hfd)
      · exact mul_le_mul hrd hfy (abs_nonneg _) (by positivity)
    _ = _:=by ring
end
section
open MeasureTheory Set
open scoped NNReal
open Classical in
theorem xia (f g:ℝ→ℝ) {lo θ:ℝ}
    (hθ:lo ≤ θ) (hfg : ∀ s∈Ici lo,f s=g s) (a b t:ℝ) :
    xbm f θ a b t=xbm g θ a b t:=by
  unfold xbm
  split_ifs with hab
  · apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hab] at hs
    exact hfg s (hθ.trans ((le_max_left _ _).trans hs.1))
  · rfl
open Classical in
theorem xmH (f:ℝ→ℝ) {lo hi:ℝ} {L:ℝ≥0}
    (ak:lo < hi) (hLip:LipschitzOnWith L f (Ici lo))
    {a b:ℝ} (hab:a≤b) (t:ℝ) :
    xcL f lo hi a b t =
      ∫ x in a..b,xbX f lo hi (x - t):=by
  let g:ℝ→ℝ:=fun s => f (max lo s)
  have hg:Continuous g:=(xfj f hLip).continuous
  have heq:xcL f lo hi a b t =
      xcL g lo hi (a - t) (b - t) 0:=by
    unfold xcL
    congr 1
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le ak.le] at hθ
    have hc:=xia f g hθ.1
      (fun s hs => by simp only [g,max_eq_right (Set.mem_Ici.mp hs)]) a b t
    simpa only [xbm,sub_zero] using hc
  rw [heq,xmG g hg ak (sub_le_sub_right hab t)]
  rw [intervalIntegral.integral_comp_sub_right]
  rfl
end
section
open MeasureTheory
open scoped NNReal
theorem xhQ {f:ℝ→ℝ} {L:ℝ≥0} (hLip:LipschitzWith L f)
    {a b:ℝ} (hab:a < b) (t:ℝ) :
    |(∫ x in a..b,f (x - t))/(b - a) - f (a - t)| ≤ L*(b - a):=by
  have hint:IntervalIntegrable (fun x => f (x - t)) volume a b:=
    (hLip.continuous.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have heq:(∫ x in a..b,f (x - t))/(b - a) - f (a - t) =
      (∫ x in a..b,f (x - t) - f (a - t))/(b - a):=by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    field_simp [(sub_pos.mpr hab).ne']
  rw [heq,abs_div,abs_of_pos (sub_pos.mpr hab)]
  apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=a) (b:=b) (f:=fun x => f (x - t) - f (a - t))
    (C:=(L:ℝ)*(b - a)) (fun x hx => by
      rw [Set.uIoc_of_le hab.le] at hx
      rcases hx with ⟨hxa,hxb⟩
      have hh:=hLip.dist_le_mul (x - t) (a - t)
      rw [Real.dist_eq,Real.dist_eq,sub_sub_sub_cancel_right,abs_of_nonneg (by linarith:0≤x - a)] at hh
      rw [Real.norm_eq_abs]
      exact hh.trans (mul_le_mul_of_nonneg_left (by linarith:x - a≤b - a) L.coe_nonneg))
  simpa only [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hab)] using h
theorem xlu {f:ℝ→ℝ} {L:ℝ≥0} (hLip:LipschitzWith L f)
    {a b P φ ε:ℝ} (hab:a < b) (hφ:0 < φ) (t:ℝ)
    (af : |P - (∫ x in a..b,f (x - t))/φ| ≤ ε) :
    |P/((b - a)/φ) - f (a - t)| ≤ ε/((b - a)/φ)+L*(b - a):=by
  have hm:0 < (b - a)/φ:=div_pos (sub_pos.mpr hab) hφ
  have heq:P/((b - a)/φ) - f (a - t) =
      (P - (∫ x in a..b,f (x - t))/φ)/((b - a)/φ) +
      ((∫ x in a..b,f (x - t))/(b - a) - f (a - t)):=by
    field_simp [hφ.ne',(sub_pos.mpr hab).ne']
    ring
  rw [heq]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_div,abs_of_pos hm]
    exact div_le_div_of_nonneg_right af hm.le
  · exact xhQ hLip hab t
end
section
open Filter MeasureTheory
open scoped Topology NNReal
open Classical in
noncomputable def xdQ {D:Type*} [DecidableEq D]
    (B q:ℕ) (lower upper:D→ℝ) (lo hi:ℝ)
    (c:xab B→ Bool) (a:D × (ZMod q)ˣ):ℝ:=
  xam
    (fun e => xag (xab B) e *
      xaU lo hi (Real.log (xah (xab B) e)/B))
    (xal (xab B) (xaA B q lower upper) c) a
open Classical in
theorem xmc
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay) :
    ∃ v:ℕ→ℝ,v 0=xaS (1/4)∧
      ∃ H:ℕ,∃ C:ℝ,0 < C∧∀ lo hi:ℝ,0 < lo→ lo < hi→
      ∃ M L:ℝ≥0,∀ᶠ B:ℕ in atTop,
        (∀ x,|xbX (xaP v (1/4) H B) lo hi x| ≤ M)∧
        LipschitzWith L (xbX (xaP v (1/4) H B) lo hi)∧
        ∀ (D:Type*) [DecidableEq D],∀ (q:ℕ) [NeZero q],(q:ℝ)≤(B:ℝ)^(100:ℝ)→
        ∀ lower upper:D→ℝ,
        (∀ d e s,s∈Set.Ioc (lower d) (upper d)→ s∈Set.Ioc (lower e) (upper e)→ d=e)→
        (∀ d,lower d < upper d)→(∀ d,upper d≤16/5)→
        ∀ c:xab B→ Bool,∀ d:D,∀ r:(ZMod q)ˣ,
        |xdQ B q lower upper lo hi c (d,r) -
          (∫ x in lower d..upper d,
            xbX (xaP v (1/4) H B) lo hi
              (x - Real.log (xah (xab B) c)/B))/q.totient| ≤
          C*(B:ℝ)^(-(80:ℝ)):=by
  obtain ⟨v,hv,_,H,C,hC,af⟩ :=xma hSD hSW hM
  refine ⟨v,hv,H,C,hC,?_⟩
  intro lo hi hlo ak
  obtain ⟨M,hM0,L,aa⟩ :=xgK hM hMP v hv
    (by norm_num:(0:ℝ) < 1/4) (by norm_num:(1/4:ℝ)≤1/2) hlo H
  let M₀:ℝ≥0:=⟨M,hM0⟩
  let L₀:ℝ≥0:=⟨(L:ℝ)+(1/(hi - lo))*(M₀:ℝ),by positivity⟩
  refine ⟨M₀,L₀,?_⟩
  have ag : ∀ᶠ B:ℕ in atTop,(B:ℝ)^(-(1/10:ℝ))≤lo:=by
    have ht:=(tendsto_rpow_neg_atTop (by norm_num:(0:ℝ) < 1/10)).comp
      tendsto_natCast_atTop_atTop
    exact (ht.eventually (eventually_lt_nhds hlo)).mono (fun _ h => h.le)
  filter_upwards [af,aa,ag] with B cn ah br
  refine ⟨xmE _ ak ah.1,
    xmF _ ak ah.1 ah.2,?_⟩
  intro D _ q _ hq lower upper ai ax ap c d r
  have hh:=cn D q hq lo hi br ak lower upper ai ap c d r
  rw [xmH _ ak ah.2 (ax d).le] at hh
  exact hh
theorem xmb {D:Type*} [DecidableEq D]
    {v:ℕ→ℝ} {H B q:ℕ} {lower upper:D→ℝ} {lo hi:ℝ} {L:ℝ≥0} {ε:ℝ}
    (hφ:0 < (q.totient:ℝ))
    (hLip:LipschitzWith L (xbX (xaP v (1/4) H B) lo hi))
    (c:xab B→ Bool) (d:D) (r:(ZMod q)ˣ)
    (ax:lower d < upper d)
    (af : |xdQ B q lower upper lo hi c (d,r) -
      (∫ x in lower d..upper d,
        xbX (xaP v (1/4) H B) lo hi
          (x - Real.log (xah (xab B) c)/B))/q.totient| ≤ ε) :
    |xdQ B q lower upper lo hi c (d,r)/((upper d - lower d)/q.totient) -
      xbX (xaP v (1/4) H B) lo hi
        (lower d - Real.log (xah (xab B) c)/B)| ≤
      ε/((upper d - lower d)/q.totient)+L*(upper d - lower d):=
  xlu hLip ax hφ _ af
end
section
open scoped BigOperators
section
variable {C E A:Type*} [Fintype C] [Fintype E] [DecidableEq A]
noncomputable def xdk (w:C→ℝ) (v:E→ℝ)
    (cell:C→ E→ Option A) (weight:E→ℝ) (a b:A):ℝ:=
  xbY w v cell a b -
    xbY w (fun e => v e*weight e) cell a b
theorem xho (w:C→ℝ) (v:E→ℝ)
    (cell:C→ E→ Option A) (weight:E→ℝ) (a b:A) :
    xdk w v cell weight a b =
      ∑ c,∑ e₁,∑ e₂,if cell c e₁=some a∧cell c e₂=some b then
        w c*v e₁*v e₂*(1 - weight e₁*weight e₂) else 0:=by
  unfold xdk
  simp only [xev,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro e₁ _
  apply Finset.sum_congr rfl
  intro e₂ _
  split_ifs <;> ring
theorem xps (w:C→ℝ) (v:E→ℝ)
    (cell:C→ E→ Option A) (weight:E→ℝ)
    (hw : ∀ c,0≤w c) (hv : ∀ e,0≤v e)
    (ay : ∀ e,0≤weight e∧weight e≤1) (a b:A) :
    0≤xdk w v cell weight a b:=by
  rw [xho]
  apply Finset.sum_nonneg
  intro c _
  apply Finset.sum_nonneg
  intro e₁ _
  apply Finset.sum_nonneg
  intro e₂ _
  split_ifs
  · have hp:weight e₁*weight e₂≤1:=by
      nlinarith [(ay e₁).1,(ay e₁).2,(ay e₂).1,(ay e₂).2]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hw c) (hv e₁)) (hv e₂)) (sub_nonneg.mpr hp)
  · exact le_rfl
theorem xpr (w:C→ℝ) (v:E→ℝ)
    (cell:C→ E→ Option A) (weight:E→ℝ)
    (low:E→ Prop) [DecidablePred low]
    (hw : ∀ c,0≤w c) (hv : ∀ e,0≤v e)
    (ay : ∀ e,0≤weight e∧weight e≤1)
    (aB : ∀ e,¬low e→ weight e=1) (a b:A) :
    xdk w v cell weight a b≤xcq w v cell low a b:=by
  rw [xho]
  unfold xcq
  apply Finset.sum_le_sum
  intro c _
  apply Finset.sum_le_sum
  intro e₁ _
  apply Finset.sum_le_sum
  intro e₂ _
  by_cases hc:cell c e₁=some a∧cell c e₂=some b
  · simp only [hc,and_true,↓reduceIte]
    by_cases hl:low e₁∨low e₂
    · rw [if_pos hl]
      have hp:0≤weight e₁*weight e₂:=mul_nonneg (ay e₁).1 (ay e₂).1
      have hm:=mul_nonneg (mul_nonneg (hw c) (hv e₁)) (hv e₂)
      nlinarith
    · rw [if_neg hl]
      have hl':=not_or.mp hl
      rw [aB e₁ hl'.1,aB e₂ hl'.2]
      simp
  · have hc' : ¬((low e₁∨low e₂)∧cell c e₁=some a∧cell c e₂=some b):=by tauto
    rw [if_neg hc,if_neg hc']
noncomputable def xcN (w:C→ℝ) (v:E→ℝ)
    (cell:C→ E→ Option A) (weight:E→ℝ) (m:ℝ) (a b:A):ℝ:=
  xdk w v cell weight a b/(m*m)
theorem xpq (w:C→ℝ) (v:E→ℝ)
    (cell:C→ E→ Option A) (weight:E→ℝ)
    (hw : ∀ c,0≤w c) (hv : ∀ e,0≤v e)
    (ay : ∀ e,0≤weight e∧weight e≤1) {m:ℝ} (hm:0 ≤ m) (a b:A) :
    0≤xcN w v cell weight m a b:=
  div_nonneg (xps w v cell weight hw hv ay a b) (mul_nonneg hm hm)
theorem xpp (w:C→ℝ) (v:E→ℝ)
    (cell:C→ E→ Option A) (weight:E→ℝ)
    (low:E→ Prop) [DecidablePred low]
    (hw : ∀ c,0≤w c) (hv : ∀ e,0≤v e)
    (ay : ∀ e,0≤weight e∧weight e≤1)
    (aB : ∀ e,¬low e→ weight e=1) {m:ℝ} (hm:0 ≤ m) (a b:A) :
    xcN w v cell weight m a b ≤
      xcj w v cell low (fun _ => m) a b:=
  div_le_div_of_nonneg_right (xpr w v cell weight low hw hv
    ay aB a b) (mul_nonneg hm hm)
end
end
section
open scoped BigOperators NNReal
noncomputable def xbI {C A:Type*} [Fintype C]
    (w:C→ℝ) (f:C→ℝ→ℝ) (location:A→ℝ) (a b:A):ℝ:=
  ∑ c,w c*f c (location a)*f c (location b)
theorem xoy {C A:Type*} [Fintype C]
    (w:C→ℝ) (f:C→ℝ→ℝ) (location:A→ℝ)
    (hw : ∀ c,0≤w c) (hw1 : ∑ c,w c=1)
    {M mesh:ℝ} {L₀:ℝ≥0} (hM:0≤M) (al:0 ≤ mesh)
    (hf : ∀ c x,|f c x| ≤ M) (hLip : ∀ c,LipschitzWith L₀ (f c))
    (a a' b b' : A) (ha : |location a - location a'| ≤ mesh)
    (hb : |location b - location b'| ≤ mesh) :
    |xbI w f location a b - xbI w f location a' b'| ≤
      2*M*(L₀:ℝ)*mesh:=by
  have hLM:0≤(L₀:ℝ)*mesh:=mul_nonneg L₀.coe_nonneg al
  have bi (c:C) :
      |f c (location a)*f c (location b) - f c (location a')*f c (location b')| ≤
        2*M*(L₀:ℝ)*mesh:=by
    have ha' : |f c (location a) - f c (location a')| ≤ (L₀:ℝ)*mesh:=by
      have h:=(hLip c).dist_le_mul (location a) (location a')
      rw [Real.dist_eq,Real.dist_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_left ha L₀.coe_nonneg)
    have hb' : |f c (location b) - f c (location b')| ≤ (L₀:ℝ)*mesh:=by
      have h:=(hLip c).dist_le_mul (location b) (location b')
      rw [Real.dist_eq,Real.dist_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_left hb L₀.coe_nonneg)
    calc
      _ = |(f c (location a) - f c (location a'))*f c (location b) +
          f c (location a')*(f c (location b) - f c (location b'))|:=by congr 1; ring
      _ ≤ |(f c (location a) - f c (location a'))*f c (location b)| +
          |f c (location a')*(f c (location b) - f c (location b'))|:=abs_add_le _ _
      _ = |f c (location a) - f c (location a')| * |f c (location b)| +
          |f c (location a')| * |f c (location b) - f c (location b')|:=by
        rw [abs_mul,abs_mul]
      _≤((L₀:ℝ)*mesh)*M+M*((L₀:ℝ)*mesh):=add_le_add
        (mul_le_mul ha' (hf c _) (abs_nonneg _) hLM)
        (mul_le_mul (hf c _) hb' (abs_nonneg _) hM)
      _ = _:=by ring
  calc
    _ = |∑ c,w c *
        (f c (location a)*f c (location b) - f c (location a')*f c (location b'))|:=by
      unfold xbI
      rw [← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ ≤ ∑ c,|w c *
        (f c (location a)*f c (location b) - f c (location a')*f c (location b'))|:=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c,w c *
        |f c (location a)*f c (location b) - f c (location a')*f c (location b')|:=by
      simp_rw [abs_mul,abs_of_nonneg (hw _)]
    _ ≤ ∑ c,w c*(2*M*(L₀:ℝ)*mesh):=
      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (bi c) (hw c)
    _ = _:=by rw [← Finset.sum_mul,hw1,one_mul]
theorem xox {C D R:Type*} [Fintype C]
    (w:C→ℝ) (f:C→ℝ→ℝ) (location:D × R→ℝ)
    (hw : ∀ c,0≤w c) (hw1 : ∑ c,w c=1)
    {M mesh:ℝ} {L₀:ℝ≥0} (hM:0≤M) (al:0 ≤ mesh)
    (hf : ∀ c x,|f c x| ≤ M) (hLip : ∀ c,LipschitzWith L₀ (f c))
    (bo : ∀ d r s,|location (d,r) - location (d,s)| ≤ mesh)
    (r₀:R) (d e:D) (r s:R) :
    |xbI w f location (d,r) (e,s) -
      xbI w f location (d,r₀) (e,r₀)| ≤ 2*M*(L₀:ℝ)*mesh:=
  xoy w f location hw hw1 hM al hf hLip
    (d,r) (d,r₀) (e,s) (e,r₀) (bo d r r₀) (bo e s r₀)
theorem xif {Ω C D R:Type*}
    [Fintype Ω] [Fintype C] [Fintype D] [Fintype R] [Nonempty R]
    (wΩ:Ω→ℝ) (p:Ω→ D × R→ℝ) (w:C→ℝ)
    (f:C→ℝ→ℝ) (location:D × R→ℝ)
    (discarded retained:D × R→ D × R→ℝ)
    (hwΩ : ∀ x,0≤wΩ x) (hw : ∀ c,0≤w c) (hw1 : ∑ c,w c=1)
    {m B ε M mesh:ℝ} {L₀:ℝ≥0}
    (hm:0 < m) (hB:0≤B) (hε:0 ≤ ε) (hM:0≤M) (al:0 ≤ mesh)
    (hf : ∀ c x,|f c x| ≤ M) (hLip : ∀ c,LipschitzWith L₀ (f c))
    (bo : ∀ d r s,|location (d,r) - location (d,s)| ≤ mesh)
    (dG : ∀ a b,0≤discarded a b)
    (bv : ∀ a,(∑ b:D × R,m*discarded a b)≤B)
    (bI : ∀ a b,xaM wΩ (fun _ => m) p a b =
      discarded a b+retained a b)
    (dl : ∀ a b,|retained a b - xbI w f location a b| ≤ ε)
    (g:Ω→ℝ) :
    (∑ a:D × R,m *
      (xaO wΩ (fun _ => m) p g a - xai (fun r =>
        xaO wΩ (fun _ => m) p g (a.1,r)))^2) ≤
      (4*B+4*(ε+2*M*(L₀:ℝ)*mesh) * ∑ _a:D × R,m) *
        ∑ x,wΩ x*g x^2:=by
  let r₀:R:=Classical.choice inferInstance
  let G:D→ D→ℝ:=fun d e => xbI w f location (d,r₀) (e,r₀)
  have bs (d e:D) (r s:R) : |retained (d,r) (e,s) - G d e| ≤
      ε+2*M*(L₀:ℝ)*mesh:=by
    have hosc:=xox w f location hw hw1 hM al hf hLip
      bo r₀ d e r s
    calc
      _ = |(retained (d,r) (e,s) - xbI w f location (d,r) (e,s)) +
          (xbI w f location (d,r) (e,s) - G d e)|:=by congr 1; ring
      _ ≤ |retained (d,r) (e,s) - xbI w f location (d,r) (e,s)| +
          |xbI w f location (d,r) (e,s) - G d e|:=abs_add_le _ _
      _ ≤ _:=add_le_add (dl (d,r) (e,s)) hosc
  exact xgz wΩ (fun _:D => m) p discarded retained G
    hwΩ (fun _ => hm) dG bI hB
    (add_nonneg hε (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM)
      L₀.coe_nonneg) al)) bv bs g
end
section
open scoped BigOperators NNReal
theorem xmi {a b u v M η:ℝ}
    (hM:0≤M) (hη:0 ≤ η) (hu : |u| ≤ M) (hv : |v| ≤ M)
    (ha : |a - u| ≤ η) (hb : |b - v| ≤ η) :
    |a*b - u*v| ≤ 2*M*η+η^2:=by
  have cb : |b| ≤ M+η:=by
    calc
      |b| = |v+(b - v)|:=by congr 1; ring
      _ ≤ |v| + |b - v|:=abs_add_le _ _
      _≤M+η:=add_le_add hv hb
  calc
    |a*b - u*v| = |(a - u)*b+u*(b - v)|:=by congr 1; ring
    _ ≤ |(a - u)*b| + |u*(b - v)|:=abs_add_le _ _
    _ = |a - u| * |b| + |u| * |b - v|:=by rw [abs_mul,abs_mul]
    _ ≤ η*(M+η)+M*η:=add_le_add
      (mul_le_mul ha cb (abs_nonneg _) hη)
      (mul_le_mul hu hb (abs_nonneg _) hM)
    _ = _:=by ring
theorem xiD {C D R:Type*} [Fintype C]
    (w:C→ℝ) (p:C→ D × R→ℝ) {m:ℝ} (hm:m ≠ 0) (a b:D × R) :
    xcb w (fun _ => m) p a b =
      ∑ c,w c*(p c a/m)*(p c b/m):=by
  unfold xcb
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c _
  field_simp
theorem xiF {C D R:Type*} [Fintype C]
    (w:C→ℝ) (p:C→ D × R→ℝ) (f:C→ℝ→ℝ)
    (location:D × R→ℝ) (hw : ∀ c,0≤w c) (hw1 : ∑ c,w c=1)
    {m M η:ℝ} (hm:m ≠ 0) (hM:0≤M) (hη:0 ≤ η)
    (hf : ∀ c x,|f c x| ≤ M)
    (af : ∀ c a,|p c a/m - f c (location a)| ≤ η) (a b:D × R) :
    |xcb w (fun _ => m) p a b - xbI w f location a b| ≤
      2*M*η+η^2:=by
  rw [xiD w p hm]
  unfold xbI
  calc
    _ = |∑ c,w c*((p c a/m)*(p c b/m) - f c (location a)*f c (location b))|:=by
      rw [← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ ≤ ∑ c,|w c*((p c a/m)*(p c b/m) - f c (location a)*f c (location b))|:=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c,w c * |(p c a/m)*(p c b/m) - f c (location a)*f c (location b)|:=by
      simp_rw [abs_mul,abs_of_nonneg (hw _)]
    _ ≤ ∑ c,w c*(2*M*η+η^2):=by
      apply Finset.sum_le_sum
      intro c _
      exact mul_le_mul_of_nonneg_left
        (xmi hM hη (hf c _) (hf c _)
          (af c a) (af c b)) (hw c)
    _ = _:=by rw [← Finset.sum_mul,hw1,one_mul]
end
section
open scoped BigOperators NNReal
theorem xkl {C E D R:Type*} [Fintype C] [Fintype E]
    [DecidableEq D] [DecidableEq R]
    (w:C→ℝ) (v:E→ℝ) (cell:C→ E→ Option (D × R)) (weight:E→ℝ)
    (m:ℝ) (a b:D × R) :
    xbY w v cell a b/(m*m) =
      xcN w v cell weight m a b +
        xcb w (fun _ => m)
          (fun c => xam (fun e => v e*weight e) (cell c)) a b:=by
  unfold xcN xdk xcb xbY
  ring
theorem xlC {D R:Type*}
    [DecidableEq D] [DecidableEq R]
    (Q:Finset ℕ) (hQ : ∀ p∈Q,p.Prime) {N:ℕ} (hN:N ≠ 0)
    (hcut : ∀ p∈Q,N < p) (cell:ℕ→ Option (D × R))
    (weight:(Q→ Bool)→ℝ) (f:(Q→ Bool)→ℝ→ℝ) (location:D × R→ℝ)
    {m M η:ℝ} (hm:0 < m) (hM:0≤M) (hη:0 ≤ η)
    (hf : ∀ c x,|f c x| ≤ M)
    (af : ∀ c a,
      |xam (fun e => xag Q e*weight e) (xal Q cell c) a/m -
        f c (location a)| ≤ η) (a b:D × R) :
    |(xaM (xar Q) (fun _ => m) (xaR Q cell) a b -
        xcN (xag Q) (xag Q)
          (xal Q cell) weight m a b) -
      xbI (xag Q) f location a b| ≤
        2*M*η+η^2+(9/(8*N:ℝ))/(m*m):=by
  have herr:=xgf Q hQ hN hcut cell hm a b
  rw [xkl _ _ _ weight] at herr
  have aB:=xiF (xag Q)
    (fun c => xam (fun e => xag Q e*weight e) (xal Q cell c))
    f location (xdR Q hQ) (xdf Q) hm.ne' hM hη hf af a b
  have heq:(xaM (xar Q) (fun _ => m)
      (xaR Q cell) a b -
      xcN (xag Q) (xag Q)
        (xal Q cell) weight m a b) - xbI (xag Q) f location a b =
      (xaM (xar Q) (fun _ => m) (xaR Q cell) a b -
        (xcN (xag Q) (xag Q)
          (xal Q cell) weight m a b +
        xcb (xag Q) (fun _ => m)
          (fun c => xam (fun e => xag Q e*weight e) (xal Q cell c)) a b)) +
      (xcb (xag Q) (fun _ => m)
          (fun c => xam (fun e => xag Q e*weight e) (xal Q cell c)) a b -
        xbI (xag Q) f location a b):=by ring
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add herr aB).trans_eq (add_comm _ _))
theorem xlH {D R:Type*}
    [Fintype D] [Fintype R] [Nonempty R] [DecidableEq D] [DecidableEq R]
    (Q:Finset ℕ) (hQ : ∀ p∈Q,p.Prime) {N:ℕ} (hN:N ≠ 0)
    (hcut : ∀ p∈Q,N < p) (cell:ℕ→ Option (D × R))
    (weight:(Q→ Bool)→ℝ) (low:(Q→ Bool)→ Prop) [DecidablePred low]
    (ay : ∀ e,0≤weight e∧weight e≤1)
    (aB : ∀ e,¬low e→ weight e=1)
    (f:(Q→ Bool)→ℝ→ℝ) (location:D × R→ℝ)
    {m H M η mesh:ℝ} {L₀:ℝ≥0}
    (hm:0 < m) (hH:0≤H) (hM:0≤M) (hη:0 ≤ η) (al:0 ≤ mesh)
    (hf : ∀ c x,|f c x| ≤ M) (hLip : ∀ c,LipschitzWith L₀ (f c))
    (bo : ∀ d r s,|location (d,r) - location (d,s)| ≤ mesh)
    (aW : ∀ a,xbu (xag Q) (xag Q)
      (xal Q cell) a≤H*m)
    (aT : ∀ e,low e→∀ a,
      xam (xag Q) (fun c => xal Q cell c e) a≤H*m)
    (af : ∀ c a,
      |xam (fun e => xag Q e*weight e) (xal Q cell c) a/m -
        f c (location a)| ≤ η)
    (g:(Q→ Bool)→ℝ) :
    (∑ a:D × R,m *
      (xaO (xar Q) (fun _ => m) (xaR Q cell) g a -
        xai (fun r =>
          xaO (xar Q) (fun _ => m) (xaR Q cell) g (a.1,r)))^2) ≤
      (8*xbv (xag Q) low*H +
        4*(2*M*η+η^2+(9/(8*N:ℝ))/(m*m) +
          2*M*(L₀:ℝ)*mesh) * ∑ _a:D × R,m) *
            ∑ x,xar Q x*g x^2:=by
  have aD:=xdR Q hQ
  have hσ:=xez (xag Q) low aD
  let K:=xaM (xar Q) (fun _ => m) (xaR Q cell)
  let W:=xcN (xag Q) (xag Q)
    (xal Q cell) weight m
  have hW (a b:D × R):0≤W a b:=
    xpq _ _ _ weight aD aD ay hm.le a b
  have bv (a:D × R):(∑ b:D × R,m*W a b) ≤
      2*xbv (xag Q) low*H:=by
    calc
      _ ≤ ∑ b:D × R,m*xcj (xag Q) (xag Q)
          (xal Q cell) low (fun _ => m) a b:=by
        apply Finset.sum_le_sum
        intro b _
        exact mul_le_mul_of_nonneg_left
          (xpp _ _ _ weight low aD aD
            ay aB hm.le a b) hm.le
      _ ≤ _:=xfV _ _ _ _ aD aD
        (xdf Q) hm aW aT a
  have eV:=xlC Q hQ hN hcut cell weight f location
    hm hM hη hf af
  have hε:0≤2*M*η+η^2+(9/(8*N:ℝ))/(m*m):=by positivity
  have aa:=xif (xar Q) (xaR Q cell)
    (xag Q) f location W (fun a b => K a b - W a b)
    (xcD Q hQ) aD (xdf Q)
    hm (mul_nonneg (mul_nonneg (by norm_num) hσ) hH) hε hM al hf hLip bo hW bv
    (fun a b => by dsimp [K]; ring) eV g
  convert! aa using 1
  ring
end
section
open scoped BigOperators
theorem xge {E A B:Type*} [Fintype E] [DecidableEq A] [DecidableEq B]
    (v:E→ℝ) (cell:E→ Option A) (e:A ≃ B) (a:A) :
    xam v (fun x => (cell x).map e) (e a)=xam v cell a:=by
  unfold xam
  apply Finset.sum_congr rfl
  intro x _
  cases h:cell x with
  | none => simp [h]
  | some b => simp only [h,Option.map_some,Option.some.injEq,e.injective.eq_iff]
theorem xkj {C E A B:Type*}
    [Fintype C] [Fintype E] [DecidableEq A] [DecidableEq B]
    (w:C→ℝ) (v:E→ℝ) (cell:C→ E→ Option A) (e:A ≃ B) (a:A) :
    xbu w v (fun c x => (cell c x).map e) (e a) =
      xbu w v cell a:=by
  unfold xbu
  simp only [xge]
def xec (A:Type*):A × (ZMod 1)ˣ ≃ A where
  toFun:=Prod.fst
  invFun a:=(a,1)
  left_inv a:=by cases a with | mk a r => exact Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _:=rfl
noncomputable def xbV {A:Type*} [DecidableEq A]
    (B:ℕ) (lower upper:A→ℝ) (n:ℕ):Option A:=
  (xaA B 1 lower upper n).map (xec A)
theorem xkO {E A:Type*} [Fintype E] [DecidableEq A]
    (v:E→ℝ) (n:E→ℕ) (B:ℕ) (lower upper:A→ℝ) (a:A) :
    xam v (fun x => xbV B lower upper (n x)) a =
      xam v (fun x => xaA B 1 lower upper (n x)) (a,1):=
  xge v _ (xec A) (a,1)
theorem xfS {A:Type*} [DecidableEq A]
    (Q:Finset ℕ) (B:ℕ) (lower upper:A→ℝ)
    (v:(Q→ Bool)→ℝ) (c:Q→ Bool) (a:A) :
    xam v (xal Q (xbV B lower upper) c) a =
      xam v (xal Q (xaA B 1 lower upper) c) (a,1):=
  xkO v _ B lower upper a
theorem xkN {A:Type*} [DecidableEq A]
    (Q:Finset ℕ) (B:ℕ) (lower upper:A→ℝ) (a:A) :
    xbu (xag Q) (xag Q)
      (xal Q (xbV B lower upper)) a =
      xbu (xag Q) (xag Q)
        (xal Q (xaA B 1 lower upper)) (a,1):=
  xkj _ _ _ (xec A) (a,1)
end
section
open Filter Finset
open scoped Topology NNReal
noncomputable def xdB (A C T M L θ:ℝ) (B:ℕ) (δ mesh mass:ℝ):ℝ:=
  let E:=C*(B:ℝ)^(-(80:ℝ))
  let κ:=9/(8*(xae B:ℝ))
  let η:=E/δ+L*δ
  8*(T*(2*θ+1/xaN B)^(1/4:ℝ))*(A+(E+κ)/δ) +
    4*(2*M*η+η^2+κ/(δ*δ)+2*M*L*mesh)*mass
open Classical in
theorem xlM
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay) :
    ∃ A C T:ℝ,0≤A∧0 < C∧0 < T∧
      ∀ θ:ℝ,0 < θ→θ≤1/8→∃ M L:ℝ≥0,∀ᶠ B:ℕ in atTop,
      ∀ (D R:Type*) [Fintype D] [Fintype R] [Nonempty R] [DecidableEq D] [DecidableEq R],
      ∀ lower upper:D × R→ℝ,
      (∀ a b s,s∈Set.Ioc (lower a) (upper a)→ s∈Set.Ioc (lower b) (upper b)→ a=b)→
      (∀ a,1/2≤lower a)→(∀ a,upper a≤16/5)→
      ∀ δ mesh:ℝ,0 < δ→0 ≤ mesh→(∀ a,upper a - lower a = δ)→
      (∀ d r s,|lower (d,r) - lower (d,s)| ≤ mesh)→
      ∀ f:(xab B→ Bool)→ℝ,
      let U:=xaO (xar (xab B)) (fun _ => δ)
        (xaR (xab B) (xbV B lower upper)) f
      (∑ a:D × R,δ*(U a - xai (fun r => U (a.1,r)))^2) ≤
        xdB A C T M L θ B δ mesh (∑ _a:D × R,δ) *
          ∑ x,xar (xab B) x*f x^2:=by
  obtain ⟨v,_,H,C₀,bB,cx⟩ :=xmc hSD hSW hM hMP
  obtain ⟨A₁,C₁,da,cJ,aT⟩ :=xgi hSD hSW hM hMP
  obtain ⟨A₂,C₂,db,cK,aW⟩ :=xgh hSD hSW hM hMP
  obtain ⟨T,hT,av⟩ :=xgv hM
  let A:=A₁+A₂
  let C:=C₀+C₁+C₂
  have hA:0≤A:=add_nonneg da db
  have hC:0 < C:=by dsimp [C]; positivity
  refine ⟨A,C,T,hA,hC,hT,?_⟩
  intro θ hθ bY
  obtain ⟨M,L,eE⟩ :=cx θ (2*θ) hθ (by linarith)
  refine ⟨M,L,?_⟩
  filter_upwards [eE,aT,aW,av,eventually_ge_atTop 2]
    with B bV cf cv cF hB
  intro D R _ _ _ _ _ lower upper ai bf ap δ mesh hδ al az bo f
  let E:=C*(B:ℝ)^(-(80:ℝ))
  let κ:=9/(8*(xae B:ℝ))
  let A₀:=A+(E+κ)/δ
  let η:=E/δ+(L:ℝ)*δ
  let low:=xcp (xab B) B (2*θ)
  let weight (e:xab B→ Bool):=
    xaU θ (2*θ) (Real.log (xah (xab B) e)/B)
  let profile (c:xab B→ Bool) (x:ℝ):=
    xbX (xaP v (1/4) H B) θ (2*θ)
      (x - Real.log (xah (xab B) c)/B)
  have ax (a:D × R):lower a < upper a:=by linarith [az a]
  have hq:((1:ℕ):ℝ)≤(B:ℝ)^(100:ℝ):=by
    simpa only [Nat.cast_one] using
      (Real.one_le_rpow (by exact_mod_cast (show 1≤B by omega)) (by norm_num:(0:ℝ)≤100))
  have hE:0≤E:=mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg B) _)
  have hκ:0 ≤ κ:=by dsimp [κ]; positivity
  have cI:0≤A₀:=add_nonneg hA (div_nonneg (add_nonneg hE hκ) hδ.le)
  have hη:0 ≤ η:=add_nonneg (div_nonneg hE hδ.le) (mul_nonneg L.coe_nonneg hδ.le)
  have cH:A₀*δ=A*δ+E+κ:=by dsimp [A₀]; field_simp; ring
  have hN:xae B ≠ 0:=pow_ne_zero _ (by omega)
  have hcut : ∀ p∈xab B,xae B < p:=by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2
  have ay (e):0≤weight e∧weight e≤1:=xeg (by linarith) _
  have aB (e) (he : ¬low e):weight e=1:=by
    apply xhB (by linarith)
    exact le_of_lt (lt_of_not_ge he)
  have hmar : ∀ a:D × R,
      xbu (xag (xab B)) (xag (xab B))
        (xal (xab B) (xbV B lower upper)) a≤A₀*δ:=by
    intro a
    rw [xkN]
    have hb:=cv (D × R) 1 hq lower upper ai
      (fun a => by linarith [bf a]) (fun a => (ax a).le) ap a 1
    simp only [Nat.totient_one,Nat.cast_one,div_one,az] at hb
    have hAC:A₂*δ≤A*δ:=mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) hδ.le
    have hEC:C₂*(B:ℝ)^(-(80:ℝ))≤E:=
      mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_nonneg (Nat.cast_nonneg B) _)
    rw [cH]
    linarith
  have hcom : ∀ e,low e→∀ a:D × R,
      xam (xag (xab B))
        (fun c => xal (xab B) (xbV B lower upper) c e) a≤A₀*δ:=by
    intro e he a
    have he' : xcp (xab B) B (1/4) e:=by
      exact le_trans he (by linarith)
    have ce:(fun c => xal (xab B) (xbV B lower upper) c e) =
        xal (xab B) (xbV B lower upper) e:=by
      funext c
      simp only [xal,Nat.mul_comm]
    rw [ce,xfS]
    have hb:=cf (D × R) 1 hq lower upper ai bf
      (fun a => (ax a).le) ap e he' a 1
    have dx : (fun c => xal (xab B) (xaA B 1 lower upper) c e) =
        xal (xab B) (xaA B 1 lower upper) e:=by
      funext c
      simp only [xal,Nat.mul_comm]
    rw [dx] at hb
    simp only [Nat.totient_one,Nat.cast_one,div_one,az] at hb
    have hAC:A₁*δ≤A*δ:=mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) hδ.le
    have hEC:C₁*(B:ℝ)^(-(80:ℝ))≤E:=
      mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_nonneg (Nat.cast_nonneg B) _)
    rw [cH]
    linarith
  have hloc : ∀ c a,
      |xam (fun e => xag (xab B) e*weight e)
          (xal (xab B) (xbV B lower upper) c) a/δ -
        profile c (lower a)| ≤ η:=by
    intro c a
    rw [xfS]
    have hb:=bV.2.2 (D × R) 1 hq lower upper ai ax ap c a 1
    have hEC:C₀*(B:ℝ)^(-(80:ℝ))≤E:=
      mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_nonneg (Nat.cast_nonneg B) _)
    have hh:=xmb (by norm_num:(0:ℝ) < Nat.totient 1)
      bV.2.1 c a 1 (ax a) (hb.trans hEC)
    simpa only [xdQ,weight,profile,Nat.totient_one,Nat.cast_one,div_one,az] using hh
  have et (c):LipschitzWith L (profile c):=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h:=bV.2.1.dist_le_mul
      (x - Real.log (xah (xab B) c)/B)
      (y - Real.log (xah (xab B) c)/B)
    simpa only [Real.dist_eq,sub_sub_sub_cancel_right,profile] using h
  have hout:=xlH (xab B)
    (xaW B) hN hcut (xbV B lower upper) weight low ay aB
    profile lower hδ cI M.coe_nonneg hη al (fun c x => bV.1 _) et bo hmar hcom hloc f
  have hσ:xbv (xag (xab B)) low ≤
      T*(2*θ+1/xaN B)^(1/4:ℝ):=
    cF (2*θ) (by positivity) (by linarith)
  have hin:0 ≤ ∑ x,xar (xab B) x*f x^2:=
    sum_nonneg (fun x _ => mul_nonneg (xcD _ (xaW B) x) (sq_nonneg _))
  refine hout.trans (mul_le_mul_of_nonneg_right ?_ hin)
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hσ (by norm_num:(0:ℝ)≤8)) cI) le_rfl
end
section
open Filter
open scoped Topology
theorem xeE {δ:ℕ→ℝ} {C p s:ℝ}
    (hC:0≤C) (hps:s < p)
    (hδ : ∀ᶠ B:ℕ in atTop,(B:ℝ)^(-s) ≤ δ B) :
    Tendsto (fun B:ℕ => C*(B:ℝ)^(-p)/δ B) atTop (𝓝 0):=by
  have hlim:Tendsto (fun B:ℕ => C*(B:ℝ)^(-(p - s))) atTop (𝓝 0):=by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hps)).comp tendsto_natCast_atTop_atTop).const_mul C
  have hb : ∀ᶠ B:ℕ in atTop,
      0≤C*(B:ℝ)^(-p)/δ B∧
        C*(B:ℝ)^(-p)/δ B≤C*(B:ℝ)^(-(p - s)):=by
    filter_upwards [hδ,eventually_gt_atTop 0] with B hδB hB
    have hB0:(0:ℝ) < B:=by exact_mod_cast hB
    have hlow:0 < (B:ℝ)^(-s):=Real.rpow_pos_of_pos hB0 _
    have hn:0≤C*(B:ℝ)^(-p):=mul_nonneg hC (Real.rpow_nonneg hB0.le _)
    refine ⟨div_nonneg hn (hlow.trans_le hδB).le,?_⟩
    calc
      _≤C*(B:ℝ)^(-p)/(B:ℝ)^(-s):=div_le_div_of_nonneg_left hn hlow hδB
      _ = _:=by
        rw [mul_div_assoc,← Real.rpow_sub hB0]
        congr 2
        ring
  exact squeeze_zero' (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2) hlim
theorem xhV {m:ℕ} (hm:0 < m) :
    Tendsto (fun B:ℕ => xac (xaa m B)) atTop (𝓝 0):=by
  have ht:Tendsto (fun B:ℕ => (5/2:ℝ)/B) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall fun B => by unfold xac; positivity) _ ht
  filter_upwards [eventually_ge_atTop 1] with B hB
  exact xhW hm hB
theorem xhU {m:ℕ} (hm:0 < m) :
    ∀ᶠ B:ℕ in atTop,(B:ℝ)^(-(3:ℝ))≤xac (xaa m B):=by
  filter_upwards [xek hm,eventually_gt_atTop 0] with B hn hB
  simpa only [Nat.totient_one,Nat.cast_one,div_one] using
    (xen (q:=1) hB (xaF hm hB) hn (by omega:1≤B))
theorem xie (A T M L θ mesh:ℝ) {C:ℝ} (hC:0≤C)
    {m:ℕ} (hm:0 < m) :
    Tendsto (fun B:ℕ => xdB A C T M L θ B
      (xac (xaa m B)) mesh (5/2)) atTop
      (𝓝 (8*T*(2*θ)^(1/4:ℝ)*A+20*M*L*mesh)):=by
  let δ:ℕ→ℝ:=fun B => xac (xaa m B)
  have hδ:=xhV hm
  have hlow:=xhU hm
  have fl : ∀ᶠ B:ℕ in atTop,(B:ℝ)^(-(6:ℝ)) ≤ δ B*δ B:=by
    filter_upwards [hlow,eventually_gt_atTop 0] with B eg hB
    have hB0:(0:ℝ) < B:=by exact_mod_cast hB
    have heq:(B:ℝ)^(-(6:ℝ))=(B:ℝ)^(-(3:ℝ))*(B:ℝ)^(-(3:ℝ)):=by
      rw [← Real.rpow_add hB0]
      norm_num
    rw [heq]
    exact mul_self_le_mul_self (Real.rpow_nonneg hB0.le _) eg
  have hE:=xeE hC (by norm_num:(3:ℝ) < 80) hlow
  have hκ:Tendsto (fun B:ℕ => (9/(8*(xae B:ℝ)))/δ B) atTop (𝓝 0):=by
    apply (xeE (by norm_num:(0:ℝ)≤9/8)
      (by norm_num:(3:ℝ) < 1000) hlow).congr'
    filter_upwards [eventually_gt_atTop 0] with B hB
    rw [xdO hB]
  have fn:Tendsto (fun B:ℕ => (9/(8*(xae B:ℝ)))/(δ B*δ B)) atTop (𝓝 0):=by
    apply (xeE (by norm_num:(0:ℝ)≤9/8)
      (by norm_num:(6:ℝ) < 1000) fl).congr'
    filter_upwards [eventually_gt_atTop 0] with B hB
    rw [xdO hB]
  have hη:Tendsto (fun B:ℕ => C*(B:ℝ)^(-(80:ℝ))/δ B+L*δ B) atTop (𝓝 0):=by
    simpa only [mul_zero,add_zero] using hE.add (hδ.const_mul L)
  have hrow:Tendsto (fun B:ℕ => A +
      (C*(B:ℝ)^(-(80:ℝ))+9/(8*(xae B:ℝ)))/δ B)
      atTop (𝓝 A):=by
    simpa only [add_div,add_zero] using (hE.add hκ).const_add A
  have hinv:Tendsto (fun B:ℕ => 1/xaN B) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop xhr
  have av:=(hinv.const_add (2*θ)).rpow_const (Or.inr (by norm_num:(0:ℝ)≤1/4))
  have am:=((av.const_mul T).const_mul 8).mul hrow
  have ar:=(((hη.const_mul (2*M)).add (hη.pow 2)).add fn).const_add (2*M*L*mesh)
  convert! am.add ((ar.const_mul 4).mul_const (5/2)) using 1
  · funext B
    unfold xdB
    dsimp only [δ]
    ring
  · norm_num
    ring
end
section
open Filter Finset
open scoped Topology NNReal
noncomputable def xbc (m B:ℕ)
    (f:(xab B→ Bool)→ℝ) :
    Fin m × Fin (xbb m B)→ℝ:=
  xaO (xar (xab B)) (fun _ => xac (xaa m B))
    (xaR (xab B)
      (xbV B (xci m (xbb m B))
        (xcS m (xbb m B)))) f
open Classical in
theorem xjO
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay) :
    ∃ A C T:ℝ,0≤A∧0 < C∧0 < T∧
      ∀ θ:ℝ,0 < θ→θ≤1/8→∃ M L:ℝ≥0,
      ∀ m:ℕ,0 < m→∀ᶠ B:ℕ in atTop,
      ∀ f:(xab B→ Bool)→ℝ,
      (∑ a:Fin m × Fin (xbb m B),xac (xaa m B) *
        (xbc m B f a -
          xai (fun r => xbc m B f (a.1,r)))^2) ≤
        xdB A C T M L θ B (xac (xaa m B)) (xac m) (5/2) *
          ∑ x,xar (xab B) x*f x^2:=by
  obtain ⟨A,C,T,hA,hC,hT,aa⟩ :=xlM hSD hSW hM hMP
  refine ⟨A,C,T,hA,hC,hT,?_⟩
  intro θ hθ bY
  obtain ⟨M,L,aa⟩ :=aa θ hθ bY
  refine ⟨M,L,?_⟩
  intro m hm
  filter_upwards [aa,eventually_gt_atTop 0] with B ah hB
  intro f
  let k:=xbb m B
  have hk:0 < k:=by
    have hn:=xaF hm hB
    change 0 < m*k at hn
    by_contra h
    have hk0:k=0:=by omega
    simp [hk0] at hn
  let:NeZero k:=⟨Nat.ne_of_gt hk⟩
  have hh:=ah (Fin m) (Fin k) (xci m k) (xcS m k)
    (xfF hm hk) (xjM m k)
    (fun a => (xjS hm hk a).trans (by norm_num))
    (xac (m*k)) (xac m) (xaI (Nat.mul_pos hm hk))
    (xaI hm).le (xjU m k) (xjL hm hk) f
  rw [xjT hm hk] at hh
  exact hh
end
section
open Filter Finset
open scoped Topology
theorem xiH (A T:ℝ) {ε:ℝ} (hε:0 < ε) :
    ∃ θ:ℝ,0 < θ∧θ≤1/8∧8*T*(2*θ)^(1/4:ℝ)*A < ε:=by
  let θ:ℕ→ℝ:=fun n => (1/8)*(1/((n:ℝ)+1))
  have hθ:Tendsto θ atTop (𝓝 0):=by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (1/8:ℝ)
  have ht:Tendsto (fun n => 8*T*(2*θ n)^(1/4:ℝ)*A) atTop (𝓝 0):=by
    have hh:=(hθ.const_mul 2).rpow_const (Or.inr (by norm_num:(0:ℝ)≤1/4))
    simpa using (hh.const_mul (8*T)).mul_const A
  obtain ⟨n,hn⟩ :=(ht.eventually (eventually_lt_nhds hε)).exists
  refine ⟨θ n,?_,?_,hn⟩
  · dsimp [θ]
    positivity
  · have hinv:1/((n:ℝ)+1)≤1:=
      (div_le_one (by positivity:(0:ℝ) < n+1)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    dsimp [θ]
    linarith
open Classical in
theorem xjP
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay)
    {ε:ℝ} (hε:0 < ε) :
    ∃ m:ℕ,0 < m∧∀ᶠ B:ℕ in atTop,
      ∀ f:(xab B→ Bool)→ℝ,
      (∑ a:Fin m × Fin (xbb m B),xac (xaa m B) *
        (xbc m B f a -
          xai (fun r => xbc m B f (a.1,r)))^2) ≤
        ε * ∑ x,xar (xab B) x*f x^2:=by
  obtain ⟨A,C,T,_,hC,_,aa⟩ :=xjO hSD hSW hM hMP
  obtain ⟨θ,hθ,bY,av⟩ :=xiH A T (half_pos hε)
  obtain ⟨M,L,aa⟩ :=aa θ hθ bY
  have al:Tendsto (fun m:ℕ => 20*(M:ℝ)*L*xac m) atTop (𝓝 0):=by
    have hh:Tendsto (fun m:ℕ => (5/2:ℝ)/m) atTop (𝓝 0):=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [xac,mul_zero] using hh.const_mul (20*(M:ℝ)*L)
  obtain ⟨m,hm,ag⟩ :=((eventually_gt_atTop 0).and
    (al.eventually (eventually_lt_nhds (half_pos hε)))).exists
  refine ⟨m,hm,?_⟩
  have hlim:=xie A T M L θ (xac m) hC.le hm
  have bQ:8*T*(2*θ)^(1/4:ℝ)*A+20*(M:ℝ)*L*xac m < ε:=by
    linarith
  filter_upwards [aa m hm,hlim.eventually (eventually_lt_nhds bQ)] with B hb he
  intro f
  have hin:0 ≤ ∑ x,xar (xab B) x*f x^2:=
    sum_nonneg (fun x _ => mul_nonneg (xcD _ (xaW B) x) (sq_nonneg _))
  exact (hb f).trans (mul_le_mul_of_nonneg_right he.le hin)
end
section
open Finset Filter
open Classical in
theorem xkM {D:Type*} [DecidableEq D]
    (B:ℕ) (lower upper:D→ℝ)
    (ai : ∀ d e s,s∈Set.Ioc (lower d) (upper d)→
      s∈Set.Ioc (lower e) (upper e)→ d=e)
    (n:ℕ) (i:D) :
    xbV B lower upper n=some i↔
      Real.log n/B∈Set.Ioc (lower i) (upper i):=by
  unfold xbV
  constructor
  · intro he
    obtain ⟨⟨d,r⟩,hc,hi⟩ :=Option.map_eq_some_iff.mp he
    change d=i at hi
    subst d
    exact ((xco B 1 lower upper ai n i r).mp hc).1
  · intro hi
    have hc:xaA B 1 lower upper n=some (i,1):=
      (xco B 1 lower upper ai n i 1).mpr ⟨hi,Subsingleton.elim _ _⟩
    simp [hc,xec]
theorem xes {m B:ℕ}
    (hm:0 < m) (hB:0 < B) (g:(xab B→ Bool)→ℝ)
    (a:Fin m × Fin (xbb m B)) :
    xac (xaa m B)*xbc m B g a =
      xbh m B g (finProdFinEquiv a):=by
  classical
  have hk:0 < xbb m B:=by
    have hh:=xaF hm hB
    change 0 < m*xbb m B at hh
    exact Nat.pos_of_ne_zero (by intro he; simp [he] at hh)
  have he:=xgP (xab B) g
    (xbV B (xci m (xbb m B))
      (xcS m (xbb m B)))
    (fun _ => xac (xaa m B)) a
    (xaI (xaF hm hB)).ne'
  change _=xac (xaa m B)*xbc m B g a at he
  rw [← he]
  unfold xbh
  apply sum_congr rfl
  intro n _
  simp only [xkM B _ _ (xfF hm hk)]
  rfl
theorem xjQ {m B:ℕ}
    (hm:0 < m) (hB:0 < B) (g:(xab B→ Bool)→ℝ)
    (a:Fin m × Fin (xbb m B)) :
    xbc m B g a =
      xas m B 1 g (finProdFinEquiv a,1):=by
  apply mul_left_cancel₀ (xaI (xaF hm hB)).ne'
  rw [xes hm hB]
  have hcut:1≤xae B:=Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hB.ne')
  have ht:=xeC (q:=1) hm hB hcut g
    (finProdFinEquiv a:Fin (xaa m B))
  simpa only [xai,Fintype.sum_unique,Fintype.card_unique,Nat.cast_one,
    div_one,show (default:(ZMod 1)ˣ)=1 from Subsingleton.elim _ _] using ht.symm
theorem xjR
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay) :
    ∃ C:ℝ,0 < C∧∀ m:ℕ,0 < m→∀ᶠ B:ℕ in Filter.atTop,
      ∀ g:(xab B→ Bool)→ℝ,
      (∑ a:Fin m × Fin (xbb m B),xac (xaa m B)*
        xbc m B g a^2) ≤
        C*∑ x,xar (xab B) x*g x^2:=by
  obtain ⟨C,hC,aa⟩ :=xfW hSD hSW hM hMP
  refine ⟨C,hC,?_⟩
  intro m hm
  filter_upwards [aa m hm,Filter.eventually_gt_atTop 0] with B hb hB
  intro g
  have hh:=hb 1 (by omega) g
  simp only [Fintype.sum_prod_type,Fintype.sum_unique,Nat.totient_one,Nat.cast_one,div_one] at hh
  let e:Fin m × Fin (xbb m B) ≃ Fin (xaa m B):=finProdFinEquiv
  rw [← e.sum_comp] at hh
  simp only [show (default:(ZMod 1)ˣ)=1 from Subsingleton.elim _ _] at hh
  convert! hh using 1
  apply sum_congr rfl
  intro a _
  change xac (xaa m B)*xbc m B g a^2 =
    xac (xaa m B)*xas m B 1 g (finProdFinEquiv a,1)^2
  rw [xjQ hm hB g a]
end
section
open Finset Filter
noncomputable def xcy {D R:Type*} [Fintype R]
    (u:D × R→ℝ) (a:D × R):ℝ:=xai (fun r => u (a.1,r))
theorem xjp {R:Type*} [Fintype R] [Nonempty R]
    (f:R→ℝ) :
    (Fintype.card R:ℝ)*xai f^2 ≤ ∑ r,f r^2:=by
  have hn:(0:ℝ) < Fintype.card R:=by exact_mod_cast Fintype.card_pos
  have hh:=sum_mul_sq_le_sq_mul_sq univ (fun _:R => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  have he:(Fintype.card R:ℝ)*xai f^2 =
      (∑ r,f r)^2/(Fintype.card R:ℝ):=by
    unfold xai
    field_simp
  rw [he]
  exact (div_le_iff₀ hn).mpr (by simpa only [mul_comm] using hh)
theorem xig {D R:Type*} [Fintype D] [Fintype R] [Nonempty R]
    (u:D × R→ℝ) {δ:ℝ} (hδ:0 ≤ δ) :
    (∑ a:D × R,δ*xcy u a^2) ≤ ∑ a:D × R,δ*u a^2:=by
  simp only [Fintype.sum_prod_type,xcy]
  apply sum_le_sum
  intro d _
  have hh:=mul_le_mul_of_nonneg_left (xjp (fun r => u (d,r))) hδ
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_sum,mul_assoc,mul_left_comm] using hh
theorem xda (B:ℕ)
    (g:(xab B→ Bool)→ℝ) (hg : ∀ x,|g x| ≤ 1) :
    (∑ x,xar (xab B) x*g x^2)≤1:=by
  calc
    _ ≤ ∑ x,xar (xab B) x*1:=by
      apply sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (show g x^2≤1 by have hx:=abs_le.mp (hg x); nlinarith)
        (xcD _ (xaW B) x)
    _=1:=by simpa only [mul_one,xar] using (xdz (fun p:xab B => 1/(p.val:ℝ)))
theorem xjN
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay)
    {ε:ℝ} (hε:0 < ε) :
    ∃ m:ℕ,0 < m∧∀ᶠ B:ℕ in atTop,
      ∀ g h:(xab B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      ∀ K:(Fin m × Fin (xbb m B))→
        (Fin m × Fin (xbb m B))→ℝ,
      ∀ A:ℝ,0≤A→
      (∀ a,(∑ b,xac (xaa m B)*|K a b|)≤A)→
      (∀ b,(∑ a,xac (xaa m B)*|K a b|)≤A)→
      |xbF (fun _ => xac (xaa m B)) K
          (xbc m B g) (xbc m B h)-
        xbF (fun _ => xac (xaa m B)) K
          (xcy (xbc m B g))
          (xcy (xbc m B h))| ≤ A*ε:=by
  obtain ⟨C,hC,aa⟩ :=xjR hSD hSW hM hMP
  let η:=(ε/(2*Real.sqrt C))^2
  have eN:0 < Real.sqrt C:=Real.sqrt_pos.mpr hC
  have hη:0 < η:=sq_pos_of_pos (div_pos hε (mul_pos (by norm_num) eN))
  obtain ⟨m,hm,bF⟩ :=xjP hSD hSW hM hMP hη
  refine ⟨m,hm,?_⟩
  filter_upwards [bF,aa m hm,eventually_gt_atTop 0] with B he hb hB
  have hk:0 < xbb m B:=by
    have hp:=xaF hm hB
    change 0 < m*xbb m B at hp
    exact Nat.pos_of_ne_zero (by intro he; simp [he] at hp)
  let:NeZero (xbb m B):=⟨hk.ne'⟩
  intro g h hg hh K A hA hrow hcol
  have hδ:=(xaI (xaF hm hB)).le
  have hge:=(he g).trans (mul_le_of_le_one_right hη.le (xda B g hg))
  have hhe:=(he h).trans (mul_le_of_le_one_right hη.le (xda B h hh))
  have hgn:=(hb g).trans (mul_le_of_le_one_right hC.le (xda B g hg))
  have hhn:=(hb h).trans (mul_le_of_le_one_right hC.le (xda B h hh))
  have hgcn:=(xig (xbc m B g) hδ).trans hgn
  have hs:=xjf (fun _ => xac (xaa m B))
    K (fun _ => hδ) hA hrow hcol (xbc m B g)
    (xbc m B h) (xcy (xbc m B g))
    (xcy (xbc m B h)) hge hhe hgcn hhn
  have fm:Real.sqrt η = ε/(2*Real.sqrt C):=
    Real.sqrt_sq (div_nonneg hε.le (by positivity))
  have dz:Real.sqrt η*Real.sqrt C+Real.sqrt C*Real.sqrt η = ε:=by
    rw [fm]
    field_simp
    ring
  exact hs.trans_eq (by rw [dz])
end
section
open Finset Filter
open scoped Topology
noncomputable def xak (m B:ℕ) (t L U:ℝ) (k:ℤ) :
    Finset (Fin (xaa m B)):=
  xaQ (xaa m B) (((k:ℝ)*t+L)/B) (((k:ℝ)*t+U)/B)
theorem xjG
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay) :
    ∃ C:ℝ,0 < C∧∀ m:ℕ,0 < m→∀ᶠ B:ℕ in atTop,
      ∀ q:ℕ,[NeZero q]→ q≤B→
      ∀ t L U:ℝ,0 < t→ L≤U→∀ S:Finset ℤ,
      ∀ g h:(xab B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      ∀ M₁ M₂ L₁ L₂:ℝ,0≤M₁→0≤M₂→0≤L₁→0≤L₂→
      let A:=fun k => xav m B q (xak m B t L U k)
      let R:=fun k => xbw m B q (xak m B t L U k) g
      let T:=fun k => xbw m B q (xak m B t L U k) h
      (∑ k∈S,(2*A k*xac (xaa m B)*(L₁*M₂+M₁*L₂)+
        M₁*M₂*(Real.sqrt (R k)*Real.sqrt (A k)+Real.sqrt (A k)*Real.sqrt (T k)))) ≤
      ((q:ℝ)/(q.totient:ℝ))*((U-L+2)/B)*C*((1+U-L)/t+1)*
        (2*xac (xaa m B)*(L₁*M₂+M₁*L₂)+
          2*M₁*M₂*(B:ℝ)^(-(1/80:ℝ))):=by
  obtain ⟨C₁,cJ,hamp⟩ :=xgb hSD hSW hM hMP
  obtain ⟨C₂,cK,hres⟩ :=xlg hSD hSW hM hMP
  refine ⟨C₁+C₂,by positivity,?_⟩
  intro m hm
  filter_upwards [hamp m hm,hres m hm,eventually_ge_atTop 1] with B ha hr hB
  intro q _ hq t L U ht hLU S g h hg hh M₁ M₂ L₁ L₂ ac ad aG aA
  dsimp only
  let A:=fun k => xav m B q (xak m B t L U k)
  let R:=fun k => xbw m B q (xak m B t L U k) g
  let T:=fun k => xbw m B q (xak m B t L U k) h
  let P:=((q:ℝ)/(q.totient:ℝ))*((U-L+2)/B)*((1+U-L)/t+1)
  let D:=P*(C₁+C₂)
  let r:=(B:ℝ)^(-(1/40:ℝ))
  have ae:0 < B:=by omega
  have hB0:(0:ℝ) < B:=by exact_mod_cast ae
  have hP:0≤P:=by
    dsimp [P]
    have:0≤U-L+2:=by linarith
    have:0≤1+U-L:=by linarith
    positivity
  have hD:0≤D:=mul_nonneg hP (by positivity)
  have hA : ∀ k∈S,0≤A k:=fun k _ => xbO hm ae _
  have hR : ∀ k∈S,0≤R k:=fun k _ => xdJ hm ae _ g
  have hT : ∀ k∈S,0≤T k:=fun k _ => xdJ hm ae _ h
  have hAt : ∑ k∈S,A k≤D:=by
    have ha' : (∑ k∈S,A k)≤P*C₁:=(ha q hq t L U ht hLU S).trans_eq (by dsimp [P,A,xak]; ring)
    exact ha'.trans (mul_le_mul_of_nonneg_left (by linarith) hP)
  have hRt : ∑ k∈S,R k≤D*r:=by
    have he:=hr q hq t L U ht hLU S g
    have he' : (∑ k∈S,R k)≤P*C₂*r*(∑ x,xar (xab B) x*g x^2):=
      he.trans_eq (by dsimp [R,P,r,xak]; ring)
    calc
      _≤P*C₂*r:=(he'.trans (mul_le_mul_of_nonneg_left (xda B g hg) (by dsimp [r]; positivity))).trans_eq (mul_one _)
      _≤D*r:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hP) (by dsimp [r]; positivity)
  have hTt : ∑ k∈S,T k≤D*r:=by
    have he:=hr q hq t L U ht hLU S h
    have he' : (∑ k∈S,T k)≤P*C₂*r*(∑ x,xar (xab B) x*h x^2):=
      he.trans_eq (by dsimp [T,P,r,xak]; ring)
    calc
      _≤P*C₂*r:=(he'.trans (mul_le_mul_of_nonneg_left (xda B h hh) (by dsimp [r]; positivity))).trans_eq (mul_one _)
      _≤D*r:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hP) (by dsimp [r]; positivity)
  have hsR:(∑ k∈S,Real.sqrt (R k)*Real.sqrt (A k))≤D*Real.sqrt r:=by
    simpa only [mul_comm] using xhi S A R hA hR hD hAt hRt
  have hsT:=xhi S A T hA hT hD hAt hTt
  have cD:Real.sqrt r=(B:ℝ)^(-(1/80:ℝ)):=by
    dsimp [r]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hB0.le]
    norm_num
  calc
    _=(2*xac (xaa m B)*(L₁*M₂+M₁*L₂))*(∑ k∈S,A k)+
        M₁*M₂*((∑ k∈S,Real.sqrt (R k)*Real.sqrt (A k))+
          (∑ k∈S,Real.sqrt (A k)*Real.sqrt (T k))):=by
      simp only [mul_sum,sum_add_distrib]
      apply congrArg₂ (· + ·)
      · apply sum_congr rfl
        intro k _
        ring
      · simp only [A,R,T,mul_sum,sum_add_distrib,mul_add]
    _≤(2*xac (xaa m B)*(L₁*M₂+M₁*L₂))*D+
        M₁*M₂*(D*Real.sqrt r+D*Real.sqrt r):=by
      exact add_le_add (mul_le_mul_of_nonneg_left hAt (by unfold xac; positivity))
        (mul_le_mul_of_nonneg_left (add_le_add hsR hsT) (mul_nonneg ac ad))
    _ = _:=by rw [cD]; dsimp [D,P]; ring
end
section
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap
noncomputable def xcK (m B q:ℕ) [NeZero q]
    (J:Finset (Fin (xaa m B)))
    (g h:(xab B→ Bool)→ℝ) (F G:ℝ→ℝ→ℂ)
    (P:ZMod q→ Prop) [DecidablePred P] (w:𝓢(ℝ,ℝ)):ℂ:=
  ∫ ξ:ℝ,xaw w ξ*
    (xbi P (xaT m B q J g (F ξ))
        (xaT m B q J h (G ξ))-
      xbi P
        (xaL m B q J g (fun i => F ξ (xad (xaa m B) i)))
        (xaL m B q J h (fun i => G ξ (xad (xaa m B) i))))
theorem xjH
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay) :
    ∃ C:ℝ,0 < C∧∀ m:ℕ,0 < m→∀ᶠ B:ℕ in atTop,
      ∀ q:ℕ,[NeZero q]→ q≤B→∀ a b t:ℝ,0 < a→ a≤b→0 < t→
      ∀ S:Finset ℤ,∀ g h:(xab B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      ∀ (w₁ w₂ w₁' w₂' : ℝ→ℝ) (M₁ M₂ D₁ D₂ β:ℝ),
      0≤M₁→0≤M₂→0≤D₁→0≤D₂→
      (∀ x,HasDerivAt w₁ (w₁' x) x)→(∀ x,HasDerivAt w₂ (w₂' x) x)→
      (∀ x,|w₁ x| ≤ M₁)→(∀ x,|w₂ x| ≤ M₂)→
      (∀ x,|w₁' x| ≤ D₁)→(∀ x,|w₂' x| ≤ D₂)→
      ∀ (P:ZMod q→ Prop) [DecidablePred P],∀ w:𝓢(ℝ,ℝ),
      let J:=xak m B t (Real.log a) (Real.log b)
      let F:=fun k ξ => xaz w₁ B (Real.exp ((k:ℝ)*t)) (β*ξ)
      let G:=fun k ξ => xaz w₂ B (Real.exp ((k:ℝ)*t)) (-β*ξ)
      let L₁:=(D₁+2*Real.pi*|β| * M₁)*((B:ℝ)*(b*Real.exp 1))
      let L₂:=(D₂+2*Real.pi*|β| * M₂)*((B:ℝ)*(b*Real.exp 1))
      (∑ k∈S,‖xcK m B q (J k) g h (F k) (G k) P w‖) ≤
        ((q:ℝ)/(q.totient:ℝ))*((Real.log b-Real.log a+2)/B)*C*
          ((1+Real.log b-Real.log a)/t+1)*
          (2*xac (xaa m B)*(L₁*M₂+M₁*L₂)+
            2*M₁*M₂*(B:ℝ)^(-(1/80:ℝ)))*
          (∫ ξ:ℝ,‖xaw w ξ‖*(1+|ξ|)):=by
  obtain ⟨C,hC,eh⟩ :=xjG hSD hSW hM hMP
  refine ⟨C,hC,?_⟩
  intro m hm
  filter_upwards [eh m hm,eventually_ge_atTop 1] with B cu hB
  intro q _ hq a b t ha hab ht S g h hg hh w₁ w₂ w₁' w₂' M₁ M₂ D₁ D₂ β
    ac ad aQ aR an ao aO aP bk bl P _ w
  dsimp only
  let J:=xak m B t (Real.log a) (Real.log b)
  let F:=fun k ξ => xaz w₁ B (Real.exp ((k:ℝ)*t)) (β*ξ)
  let G:=fun k ξ => xaz w₂ B (Real.exp ((k:ℝ)*t)) (-β*ξ)
  let L₁:=(D₁+2*Real.pi*|β| * M₁)*((B:ℝ)*(b*Real.exp 1))
  let L₂:=(D₂+2*Real.pi*|β| * M₂)*((B:ℝ)*(b*Real.exp 1))
  let A:=fun k => xav m B q (J k)
  let R:=fun k => xbw m B q (J k) g
  let T:=fun k => xbw m B q (J k) h
  let E:=fun k => 2*A k*xac (xaa m B)*(L₁*M₂+M₁*L₂)+
    M₁*M₂*(Real.sqrt (R k)*Real.sqrt (A k)+Real.sqrt (A k)*Real.sqrt (T k))
  let W:=∫ ξ:ℝ,‖xaw w ξ‖*(1+|ξ|)
  have hW:0≤W:=integral_nonneg (fun ξ => by positivity)
  have hb:=ha.trans_le hab
  have ae:0 < B:=by omega
  have hJ (k:ℤ):J k=xaQ (xaa m B)
      (Real.log (a*Real.exp ((k:ℝ)*t))/B) (Real.log (b*Real.exp ((k:ℝ)*t))/B):=by
    simp only [J,xak,Real.log_mul ha.ne' (Real.exp_ne_zero _),
      Real.log_mul hb.ne' (Real.exp_ne_zero _),Real.log_exp]
    congr 2 <;> ring
  have af (k:ℤ) :
      ‖xcK m B q (J k) g h (F k) (G k) P w‖ ≤ E k*W:=by
    obtain ⟨hf,hi,hl⟩ :=xfQ (a:=a) hm hB hb
      (Real.exp_pos ((k:ℝ)*t)) ac aQ w₁ w₁' an aO bk β
    obtain ⟨hf',hi',hl'⟩ :=xfQ (a:=a) hm hB hb
      (Real.exp_pos ((k:ℝ)*t)) ad aR w₂ w₂' ao aP bl (-β)
    rw [← hJ k] at hf hi hl hf' hi' hl'
    simp only [abs_neg] at hl'
    have he:=xll hm ae (J k) (J k) g h hg hh
      (F k) (G k) (show 0≤M₁ from ac) (show 0≤M₂ from ad)
      (show 0≤L₁ by dsimp [L₁]; positivity) (show 0≤L₂ by dsimp [L₂]; positivity)
      hf hf' hi hi' hl hl' P w
    have hs:Real.sqrt (A k)*Real.sqrt (A k)=A k:=by
      nlinarith [Real.sq_sqrt (xbO (q:=q) hm ae (J k))]
    refine he.trans_eq ?_
    change (2*Real.sqrt (A k)*Real.sqrt (A k)*xac (xaa m B)*(L₁*M₂+M₁*L₂)+
      M₁*M₂*(Real.sqrt (R k)*Real.sqrt (A k)+Real.sqrt (A k)*Real.sqrt (T k)))*W=E k*W
    dsimp [E]
    rw [mul_assoc 2 (Real.sqrt (A k)),hs]
  have he:=cu q hq t (Real.log a) (Real.log b) ht (Real.log_le_log ha hab) S
    g h hg hh M₁ M₂ L₁ L₂ ac ad (by dsimp [L₁]; positivity) (by dsimp [L₂]; positivity)
  calc
    _ ≤ ∑ k∈S,E k*W:=sum_le_sum (fun k _ => af k)
    _=(∑ k∈S,E k)*W:=(sum_mul _ _ _).symm
    _ ≤ _:=mul_le_mul_of_nonneg_right he hW
end
section
open Finset MeasureTheory
open scoped SchwartzMap
theorem xfN {q:ℕ} [NeZero q]
    (P:ZMod q→ Prop) [DecidablePred P] (W:ℝ→ℂ)
    (A B:ℝ→ ZMod q→ℂ)
    (hI : ∀ r,Integrable (fun ξ => W ξ*(A ξ r*B ξ (-r)))) :
    (∫ ξ:ℝ,W ξ*xbi P (A ξ) (B ξ)) =
      ∑ r:ZMod q,if P r then ∫ ξ:ℝ,W ξ*(A ξ r*B ξ (-r)) else 0:=by
  have he:(fun ξ => W ξ*xbi P (A ξ) (B ξ)) =
      fun ξ => ∑ r:ZMod q,if P r then W ξ*(A ξ r*B ξ (-r)) else 0:=by
    funext ξ
    simp only [xbi,mul_sum,mul_ite,mul_zero]
  rw [he,integral_finsetSum]
  · apply sum_congr rfl
    intro r _
    by_cases hr:P r <;> simp only [hr,ite_true,ite_false,integral_zero]
  · intro r _
    by_cases hr:P r
    · simpa only [hr,ite_true] using hI r
    · simp only [hr,ite_false]
      exact integrable_zero ℝ ℂ volume
theorem xlf {m B q:ℕ} [NeZero q]
    (J:Finset (Fin (xaa m B)))
    (g h:(xab B→ Bool)→ℝ) (F G:ℝ→ℝ→ℂ)
    (P:ZMod q→ Prop) [DecidablePred P] (w:𝓢(ℝ,ℝ))
    (hI : ∀ r,Integrable (fun ξ => xaw w ξ*
      (xaT m B q J g (F ξ) r*xaT m B q J h (G ξ) (-r))))
    (hJ : ∀ r,Integrable (fun ξ => xaw w ξ*
      (xaL m B q J g (fun i => F ξ (xad (xaa m B) i)) r*
        xaL m B q J h (fun i => G ξ (xad (xaa m B) i)) (-r)))) :
    xcK m B q J g h F G P w =
      (∑ r:ZMod q,if P r then ∫ ξ:ℝ,xaw w ξ*
        (xaT m B q J g (F ξ) r*xaT m B q J h (G ξ) (-r)) else 0)-
      (∑ r:ZMod q,if P r then ∫ ξ:ℝ,xaw w ξ*
        (xaL m B q J g (fun i => F ξ (xad (xaa m B) i)) r*
          xaL m B q J h (fun i => G ξ (xad (xaa m B) i)) (-r)) else 0):=by
  have hsum (A C:ℝ→ ZMod q→ℂ)
      (hh : ∀ r,Integrable (fun ξ => xaw w ξ*(A ξ r*C ξ (-r)))) :
      Integrable (fun ξ => xaw w ξ*xbi P (A ξ) (C ξ)):=by
    have he:(fun ξ => xaw w ξ*xbi P (A ξ) (C ξ)) =
        fun ξ => ∑ r:ZMod q,if P r then xaw w ξ*(A ξ r*C ξ (-r)) else 0:=by
      funext ξ
      simp only [xbi,mul_sum,mul_ite,mul_zero]
    rw [he]
    apply integrable_finsetSum
    intro r _
    by_cases hr:P r
    · simpa only [hr,ite_true] using hh r
    · simp only [hr,ite_false]
      exact integrable_zero ℝ ℂ volume
  unfold xcK
  simp_rw [mul_sub]
  rw [integral_sub (hsum _ _ hI) (hsum _ _ hJ),
    xfN P _ _ _ hI,xfN P _ _ _ hJ]
end
section
open Finset MeasureTheory
open scoped SchwartzMap
theorem xiA {m B q:ℕ} [NeZero q]
    (hm:0 < m) (hB:0 < B) (hcut:q≤xae B)
    {a b N:ℝ} (ha:0 < a) (hab:a≤b) (hN:0 < N)
    (g h:(xab B→ Bool)→ℝ)
    (hg : ∀ x,|g x| ≤ 1) (hh : ∀ x,|h x| ≤ 1)
    (w₁ w₂:ℝ→ℝ) {M₁ M₂:ℝ} (ac:0≤M₁) (ad:0≤M₂)
    (an : ∀ x,|w₁ x| ≤ M₁) (ao : ∀ x,|w₂ x| ≤ M₂)
    (aE : ∀ x,x≤a∨b < x→ w₁ x=0)
    (aN : ∀ x,x≤a∨b < x→ w₂ x=0)
    (bg : ∀ k∈xaJ (xab B),w₁ (k/N) ≠ 0→
      Real.log k/B∈Set.Ioc (1/2:ℝ) 3)
    (bh : ∀ k∈xaJ (xab B),w₂ (k/N) ≠ 0→
      Real.log k/B∈Set.Ioc (1/2:ℝ) 3)
    (β:ℝ) (P:ZMod q→ Prop) [DecidablePred P] (w:𝓢(ℝ,ℝ)) :
    let J:=xaQ (xaa m B) (Real.log (a*N)/B) (Real.log (b*N)/B)
    let F:=fun ξ => xaz w₁ B N (β*ξ)
    let G:=fun ξ => xaz w₂ B N (-β*ξ)
    (∑ r:ZMod q,if P r then ∫ ξ:ℝ,xaw w ξ*
      (xbT B a b N (xaZ (xab B) g) w₁
          (r.val/(q:ℝ)+β*ξ/N)*
        xbT B a b N (xaZ (xab B) h) w₂
          (-(r.val/(q:ℝ)+β*ξ/N))) else 0)-
    (∑ r:ZMod q,if P r then ∫ ξ:ℝ,xaw w ξ*
      (xaL m B q J g (fun i => F ξ (xad (xaa m B) i)) r*
        xaL m B q J h (fun i => G ξ (xad (xaa m B) i)) (-r)) else 0) =
      xcK m B q J g h F G P w:=by
  dsimp only
  let J:=xaQ (xaa m B) (Real.log (a*N)/B) (Real.log (b*N)/B)
  let F:=fun ξ => xaz w₁ B N (β*ξ)
  let G:=fun ξ => xaz w₂ B N (-β*ξ)
  have hid (ξ:ℝ) (r:ZMod q) :
      xbT B a b N (xaZ (xab B) g) w₁
          (r.val/(q:ℝ)+β*ξ/N)=xaT m B q J g (F ξ) r:=by
    have he:=xfp (m:=m) (B:=B) (q:=q) hm hB hcut ha hab hN g w₁ aE bg r (β*ξ/N)
    rw [div_mul_cancel₀ _ hN.ne'] at he
    exact he
  have hid' (ξ:ℝ) (r:ZMod q) :
      xbT B a b N (xaZ (xab B) h) w₂
          (-(r.val/(q:ℝ)+β*ξ/N))=xaT m B q J h (G ξ) (-r):=by
    have he:=xiv (m:=m) (B:=B) (q:=q) hm hB hcut ha hab hN h w₂ aN bh r (β*ξ/N)
    rw [div_mul_cancel₀ _ hN.ne',← neg_mul] at he
    exact he
  simp_rw [hid,hid']
  symm
  exact xlf J g h F G P w
    (fun r => (xfT hm hB J g h hg hh w₁ w₂ ac ad an ao N β w r).1)
    (fun r => (xfT hm hB J g h hg hh w₁ w₂ ac ad an ao N β w r).2)
end
section
open Finset MeasureTheory
open scoped SchwartzMap
theorem xnU (w:𝓢(ℝ,ℝ)) (s:ℝ) :
    Integrable (fun ξ:ℝ => xaw w ξ*xap (ξ*s)):=
  (xeN w).mul_bdd
    (xfn.comp (continuous_id.mul_const s)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ξ => (xdr (ξ*s)).le))
theorem xju {ι κ:Type*} (s:Finset ι) (t:Finset κ)
    (a:ι→ℂ) (b:κ→ℂ) (x:ι→ℝ) (y:κ→ℝ) (w:𝓢(ℝ,ℝ)) :
    (∫ ξ:ℝ,xaw w ξ*(∑ i∈s,a i*xap (ξ*x i))*
      (∑ j∈t,b j*xap (-ξ*y j))) =
      ∑ i∈s,∑ j∈t,(a i*b j)*(w (x i-y j):ℂ):=by
  have hi (i:ι) (j:κ):Integrable (fun ξ:ℝ =>
      (a i*b j)*(xaw w ξ*xap (ξ*(x i-y j)))):=
    (xnU w _).const_mul _
  have he:(fun ξ:ℝ => xaw w ξ*(∑ i∈s,a i*xap (ξ*x i))*
      (∑ j∈t,b j*xap (-ξ*y j))) =
      fun ξ => ∑ i∈s,∑ j∈t,
        (a i*b j)*(xaw w ξ*xap (ξ*(x i-y j))):=by
    funext ξ
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    have hp:xap (ξ*(x i-y j))=xap (ξ*x i)*xap (-ξ*y j):=by
      rw [← xeV]
      congr 1
      ring
    rw [hp]
    ring
  rw [he,integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro j _
      rw [integral_const_mul,xnV]
    · exact fun j _ => hi i j
  · exact fun i _ => integrable_finsetSum _ (fun j _ => hi i j)
end
section
open Filter
open scoped Topology
theorem xoY
    (hMP:PI.xay) {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ q:ℕ in atTop,1/(q.totient:ℝ)≤(q:ℝ)^(-1+ε):=by
  obtain ⟨K,hK,aa⟩ :=xhk hMP
  have hlim:=((xdc 1 hε).const_mul K).comp
    tendsto_natCast_atTop_atTop
  simp only [mul_zero] at hlim
  filter_upwards [aa,hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_ge_atTop 1] with q dq ag hq
  have hq0:(0:ℝ) < q:=by exact_mod_cast (show 0 < q by omega)
  have hφ0:(0:ℝ) < q.totient:=by
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < q by omega))
  have ec:K*Real.log q≤(q:ℝ)^ε:=by
    apply (div_le_one (Real.rpow_pos_of_pos hq0 ε)).mp
    simpa only [Function.comp_def,Real.rpow_one,mul_div_assoc] using ag
  have hφ:1/(q.totient:ℝ)≤K*Real.log q/q:=by
    apply (div_le_div_iff₀ hφ0 hq0).mpr
    simpa only [one_mul] using dq q (by omega)
      (Nat.le_self_pow (by norm_num:15 ≠ 0) q)
  calc
    _≤K*Real.log q/q:=hφ
    _≤(q:ℝ)^ε/(q:ℝ):=div_le_div_of_nonneg_right ec hq0.le
    _=(q:ℝ)^ε/(q:ℝ)^(1:ℝ):=by rw [Real.rpow_one]
    _ = _:=by rw [← Real.rpow_sub hq0]; congr 1; ring
theorem xhj
    (hMP:PI.xay) :
    Summable (fun q:ℕ => 1/(q.totient:ℝ)^2):=by
  have aa:=xoY hMP (by norm_num:(0:ℝ) < 1/4)
  have hmaj:Summable (fun q:ℕ => (q:ℝ)^(-3/2:ℝ)):=
    Real.summable_nat_rpow.mpr (by norm_num)
  apply Summable.of_norm_bounded_eventually_nat hmaj
  filter_upwards [aa,eventually_ge_atTop 1] with q hq hq1
  have hq0:(0:ℝ) < q:=by exact_mod_cast (show 0 < q by omega)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤1/(q.totient:ℝ)^2)]
  calc
    _=(1/(q.totient:ℝ))^2:=by ring
    _≤((q:ℝ)^(-1+(1/4:ℝ)))^2:=pow_le_pow_left₀ (by positivity) hq 2
    _ = _:=by rw [← Real.rpow_mul_natCast hq0.le]; norm_num
end
section
open Finset Filter
open scoped Topology ArithmeticFunction.Moebius
noncomputable def xaE (j q:ℕ):ℝ:=
  if q.Coprime j then (μ q:ℝ)/(q.totient:ℝ)^2 else 0
noncomputable def singularSeries (j:ℕ):ℝ:=
  (j:ℝ)/j.totient * ∑' q,xaE j q
theorem xgR (j:ℕ):xaE j 1=1:=by
  simp [xaE]
theorem xog (j:ℕ) {a b:ℕ} (hab:a.Coprime b) :
    xaE j (a*b) =
      xaE j a*xaE j b:=by
  have hm:=ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab
  simp only [xaE,Nat.coprime_mul_iff_left,Nat.totient_mul hab,hm,
    Int.cast_mul,Nat.cast_mul]
  split_ifs <;> simp_all [div_mul_div_comm,mul_pow]
theorem xgQ (j q:ℕ) :
    ‖xaE j q‖ ≤ 1/(q.totient:ℝ)^2:=by
  unfold xaE
  split_ifs
  · rw [norm_div,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q))
  · simp only [norm_zero]
    positivity
theorem xgS
    (hMP:PI.xay) (j:ℕ) :
    Summable (fun q => ‖xaE j q‖):=by
  exact (xhj hMP).of_nonneg_of_le (fun _ => norm_nonneg _)
    (xgQ j)
theorem xoh (j:ℕ) {p e:ℕ}
    (hp:p.Prime) (he:2≤e):xaE j (p^e)=0:=by
  have hm:μ (p^e)=0:=by
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (show e ≠ 0 by omega),
      if_neg (show e ≠ 1 by omega)]
  simp [xaE,hm]
theorem xol (j:ℕ) {p:ℕ} (hp:p.Prime) :
    (∑' e:ℕ,xaE j (p^e)) =
      if p∣j then 1 else 1-1/((p:ℝ)-1)^2:=by
  classical
  have hs:(∑' e:ℕ,xaE j (p^e)) =
      ∑ e∈({0,1} : Finset ℕ),xaE j (p^e):=by
    apply tsum_eq_sum
    intro e he
    apply xoh j hp
    simp only [mem_insert,mem_singleton,not_or] at he
    omega
  rw [hs]
  simp only [sum_insert,mem_singleton,zero_ne_one,not_false_eq_true,sum_singleton,pow_zero,
    xgR,pow_one]
  rw [xaE,ArithmeticFunction.moebius_apply_prime hp,Nat.totient_prime hp]
  have hp1:1≤p:=hp.one_le
  rw [Nat.cast_sub hp1]
  simp only [Nat.cast_one,Int.cast_neg,Int.cast_one,hp.coprime_iff_not_dvd]
  by_cases hd:p∣j <;> simp [hd,sub_eq_add_neg,neg_div]
theorem xok (hMP:PI.xay) (j:ℕ) :
    HasProd (fun p:Nat.Primes =>
      if (p:ℕ)∣j then (1:ℝ) else 1-1/((p:ℝ)-1)^2)
      (∑' q,xaE j q):=by
  have hz:xaE j 0=0:=by simp [xaE]
  have h:=EulerProduct.eulerProduct_hasProd (xgR j)
    (fun {_ _} hab => xog j hab)
    (xgS hMP j) hz
  have he:(fun p:Nat.Primes => ∑' e,xaE j ((p:ℕ)^e)) =
      (fun p:Nat.Primes => if (p:ℕ)∣j then (1:ℝ) else 1-1/((p:ℝ)-1)^2):=by
    funext p
    exact xol j p.property
  rwa [he] at h
theorem xeP (j:ℕ) (p:Nat.Primes) :
    0≤(if (p:ℕ)∣j then (1:ℝ) else 1-1/((p:ℝ)-1)^2)∧
    (if (p:ℕ)∣j then (1:ℝ) else 1-1/((p:ℝ)-1)^2)≤1:=by
  have hp:(2:ℝ)≤p:=by exact_mod_cast p.property.two_le
  split_ifs
  · exact ⟨zero_le_one,le_rfl⟩
  · have hs:1≤((p:ℝ)-1)^2:=by nlinarith
    have hd:1/((p:ℝ)-1)^2≤1:=(div_le_one (by positivity)).mpr hs
    constructor
    · linarith
    · exact sub_le_self _ (by positivity)
theorem xoj (hMP:PI.xay) (j:ℕ) :
    0≤ singularSeries j∧singularSeries j≤(j:ℝ)/j.totient:=by
  have h:=xok hMP j
  have hlo:0 ≤ ∑' q,xaE j q:=
    h.nonneg (fun p => (xeP j p).1)
  have hhi:(∑' q,xaE j q)≤1:=by
    apply le_of_tendsto' h
    intro s
    exact prod_le_one (fun p _ => (xeP j p).1)
      (fun p _ => (xeP j p).2)
  constructor
  · exact mul_nonneg (by positivity) hlo
  · simpa only [singularSeries,mul_one] using
      mul_le_mul_of_nonneg_left hhi (show 0≤(j:ℝ)/j.totient by positivity)
end
section
open Finset Filter
open scoped Topology
noncomputable def xcm (Q:ℕ):ℝ:=
  ∑' k:ℕ,1/((k+Q).totient:ℝ)^2
theorem xoi (Q:ℕ):0≤xcm Q:=
  tsum_nonneg (fun _ => by positivity)
theorem xon (hMP:PI.xay)
    (j Q:ℕ) :
    ‖(∑' q,xaE j q) - ∑ q∈range Q,xaE j q‖ ≤
      xcm Q:=by
  have aX:=xgS hMP j
  have hsum:=aX.of_norm
  have hnQ:Summable (fun k => ‖xaE j (k+Q)‖):=
    aX.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have hmQ:Summable (fun k:ℕ => 1/((k+Q).totient:ℝ)^2):=
    (xhj hMP).comp_injective (fun _ _ h => Nat.add_right_cancel h)
  rw [← hsum.sum_add_tsum_nat_add Q,add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hnQ).trans
    (hnQ.tsum_le_tsum (fun k => xgQ j (k+Q)) hmQ)
theorem xpv {j q:ℕ} [NeZero j] [NeZero q] [NeZero (j*q)] :
    (ArithmeticFunction.moebius q:ℝ)/(q.totient:ℝ) *
      (∑ h:ZMod (j*q),if h.val.Coprime q then
        ‖xao (j*q) h‖^2/((j*q).totient:ℝ)^2 else 0) =
      ((j:ℝ)/j.totient)*xaE j q:=by
  classical
  by_cases hq:Squarefree q
  · rw [xmz hq]
    by_cases hcop:j.Coprime q
    · rw [if_pos hcop,xaE,if_pos hcop.symm]
      ring
    · have dC : ¬q.Coprime j:=fun h => hcop h.symm
      simp [hcop,dC,xaE]
  · have hm:=ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq
    simp [hm,xaE]
end
section
open Finset
open scoped ComplexConjugate ArithmeticFunction.Moebius
theorem xms {q:ℕ} [NeZero q] (h:ZMod q) :
    xao q (-h)=conj (xao q h):=by
  unfold xao
  rw [map_sum]
  apply sum_congr rfl
  intro r _
  rw [xeR,neg_mul]
theorem xlv {q:ℕ} [NeZero q] (h:ZMod q) (A B:ℂ) :
    ((xao q h/(q.totient:ℂ))*A)*
      ((xao q (-h)/(q.totient:ℂ))*B) =
      ((‖xao q h‖^2/(q.totient:ℝ)^2:ℝ):ℂ)*(A*B):=by
  rw [xms]
  have he:(xao q h/(q.totient:ℂ))*
      (conj (xao q h)/(q.totient:ℂ)) =
      ((‖xao q h‖^2/(q.totient:ℝ)^2:ℝ):ℂ):=by
    rw [div_mul_div_comm,Complex.mul_conj']
    push_cast
    ring
  calc
    _=((xao q h/(q.totient:ℂ))*
        (conj (xao q h)/(q.totient:ℂ)))*(A*B):=by ring
    _ = _:=by rw [he]
theorem xmn {j q:ℕ} [NeZero j] [NeZero q] [NeZero (j*q)]
    (A B:ℂ) :
    ((μ q:ℂ)/(q.totient:ℂ))*
      (∑ h:ZMod (j*q),if h.val.Coprime q then
        ((xao (j*q) h/((j*q).totient:ℂ))*A)*
          ((xao (j*q) (-h)/((j*q).totient:ℂ))*B) else 0) =
      (((j:ℝ)/j.totient*xaE j q:ℝ):ℂ)*(A*B):=by
  classical
  have he (h:ZMod (j*q)) :
      (if h.val.Coprime q then
        ((xao (j*q) h/((j*q).totient:ℂ))*A)*
          ((xao (j*q) (-h)/((j*q).totient:ℂ))*B) else 0) =
      ((if h.val.Coprime q then
        ‖xao (j*q) h‖^2/((j*q).totient:ℝ)^2 else 0:ℝ):ℂ)*(A*B):=by
    split_ifs
    · exact xlv h A B
    · simp
  simp_rw [he]
  rw [← sum_mul,← Complex.ofReal_sum]
  have hw:=congrArg (fun x:ℝ => (x:ℂ))
    (xpv (j:=j) (q:=q))
  push_cast at hw
  rw [← mul_assoc]
  push_cast
  rw [hw]
end
section
open Finset MeasureTheory
open scoped SchwartzMap ArithmeticFunction.Moebius
theorem xmm {j q:ℕ} [NeZero j] [NeZero q] [NeZero (j*q)]
    (W A B:ℝ→ℂ) :
    ((μ q:ℂ)/(q.totient:ℂ))*(∑ h:ZMod (j*q),if h.val.Coprime q then
      ∫ ξ:ℝ,W ξ*((xao (j*q) h/((j*q).totient:ℂ))*A ξ)*
        ((xao (j*q) (-h)/((j*q).totient:ℂ))*B ξ) else 0) =
      (((j:ℝ)/j.totient*xaE j q:ℝ):ℂ)*
        ∫ ξ:ℝ,W ξ*A ξ*B ξ:=by
  let I:ℂ:=∫ ξ:ℝ,W ξ*A ξ*B ξ
  have hi (h:ZMod (j*q)) :
      (∫ ξ:ℝ,W ξ*((xao (j*q) h/((j*q).totient:ℂ))*A ξ)*
        ((xao (j*q) (-h)/((j*q).totient:ℂ))*B ξ)) =
        ((xao (j*q) h/((j*q).totient:ℂ))*I)*
          ((xao (j*q) (-h)/((j*q).totient:ℂ))*1):=by
    have he:(fun ξ => W ξ*((xao (j*q) h/((j*q).totient:ℂ))*A ξ)*
        ((xao (j*q) (-h)/((j*q).totient:ℂ))*B ξ)) =
        fun ξ => ((xao (j*q) h/((j*q).totient:ℂ))*
          (xao (j*q) (-h)/((j*q).totient:ℂ)))*(W ξ*A ξ*B ξ):=by
      funext ξ
      ring
    rw [he,integral_const_mul]
    dsimp [I]
    ring
  simp_rw [hi]
  simpa only [mul_one,I] using xmn (j:=j) (q:=q) I 1
theorem xgG (m B d:ℕ) [NeZero d]
    (J K:Finset (Fin (xaa m B)))
    (g h:(xab B→ Bool)→ℝ)
    (a b:Fin (xaa m B)→ℂ)
    (x y:Fin (xaa m B)→ℝ) (w:𝓢(ℝ,ℝ)) :
    (∫ ξ:ℝ,xaw w ξ*
      xcv m B d J g (fun i => a i*xap (ξ*x i))*
      xcv m B d K h (fun i => b i*xap (-ξ*y i))) =
      ∑ i∈J,∑ k∈K,
        ((xac (xaa m B):ℂ)*
          (xai (fun r => xas m B d g (i,r)):ℂ)*a i)*
        ((xac (xaa m B):ℂ)*
          (xai (fun r => xas m B d h (k,r)):ℂ)*b k)*
        (w (x i-y k):ℂ):=by
  simpa only [xcv,mul_assoc] using xju J K
    (fun i => (xac (xaa m B):ℂ)*
      (xai (fun r => xas m B d g (i,r)):ℂ)*a i)
    (fun k => (xac (xaa m B):ℂ)*
      (xai (fun r => xas m B d h (k,r)):ℂ)*b k) x y w
theorem xnL (m B j q:ℕ) [NeZero j] [NeZero q] [NeZero (j*q)]
    (J K:Finset (Fin (xaa m B)))
    (g h:(xab B→ Bool)→ℝ)
    (a b:Fin (xaa m B)→ℂ)
    (x y:Fin (xaa m B)→ℝ) (w:𝓢(ℝ,ℝ)) :
    ((μ q:ℂ)/(q.totient:ℂ))*(∑ r:ZMod (j*q),if r.val.Coprime q then
      ∫ ξ:ℝ,xaw w ξ*
        xaL m B (j*q) J g (fun i => a i*xap (ξ*x i)) r*
        xaL m B (j*q) K h (fun i => b i*xap (-ξ*y i)) (-r)
      else 0) =
      (((j:ℝ)/j.totient*xaE j q:ℝ):ℂ)*
        ∑ i∈J,∑ k∈K,
          ((xac (xaa m B):ℂ)*
            (xai (fun s => xas m B (j*q) g (i,s)):ℂ)*a i)*
          ((xac (xaa m B):ℂ)*
            (xai (fun s => xas m B (j*q) h (k,s)):ℂ)*b k)*
          (w (x i-y k):ℂ):=by
  simp_rw [xeK]
  rw [xmm,xgG]
end
section
open Finset
open scoped ArithmeticFunction.Moebius
theorem xoO {E:Type*} [AddCommMonoid E] (Q:ℕ)
    (f:ℕ→ E) (hf:f 0=0) :
    (∑ q∈xbp Q,f (q:ℕ)) = ∑ q∈range (Q+1),f q:=by
  classical
  calc
    _ = ∑ q∈(range (Q+1)).filter (fun n => 0 < n),f q:=
      sum_subtype_eq_sum_filter f
    _ = _:=by
      apply sum_subset (filter_subset _ _)
      intro n hn en
      have hn0:n=0:=by
        have hnp : ¬ 0 < n:=fun hpos => en (mem_filter.mpr ⟨hn,hpos⟩)
        omega
      simpa only [hn0] using hf
theorem xom
    (hMP:PI.xay) (j Q:ℕ) :
    |((j:ℝ)/j.totient)*(∑ q∈xbp Q,xaE j (q:ℕ))-
      singularSeries j| ≤ ((j:ℝ)/j.totient)*xcm (Q+1):=by
  rw [xoO Q _ (by simp [xaE])]
  unfold singularSeries
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity:0≤(j:ℝ)/j.totient)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h:=xon hMP j (Q+1)
  simpa only [Real.norm_eq_abs,abs_sub_comm] using h
end
section
open Finset MeasureTheory
open scoped SchwartzMap ArithmeticFunction.Moebius
noncomputable def xcl (m B:ℕ)
    (J K:Finset (Fin (xaa m B)))
    (g h:(xab B→ Bool)→ℝ)
    (a b:Fin (xaa m B)→ℂ)
    (x y:Fin (xaa m B)→ℝ) (w:𝓢(ℝ,ℝ)):ℂ:=
  ∑ i∈J,∑ k∈K,((xbh m B g i:ℂ)*a i)*
    ((xbh m B h k:ℂ)*b k)*(w (x i-y k):ℂ)
noncomputable def xdv (m B j Q:ℕ) [NeZero j]
    (J K:Finset (Fin (xaa m B)))
    (g h:(xab B→ Bool)→ℝ)
    (a b:Fin (xaa m B)→ℂ)
    (x y:Fin (xaa m B)→ℝ) (w:𝓢(ℝ,ℝ)):ℂ:=
  ∑ q∈xbp Q,((μ (q:ℕ):ℂ)/((q:ℕ).totient:ℂ))*
    (∑ r:ZMod (j*(q:ℕ)),if r.val.Coprime (q:ℕ) then
      ∫ ξ:ℝ,xaw w ξ*
        xaL m B (j*(q:ℕ)) J g (fun i => a i*xap (ξ*x i)) r*
        xaL m B (j*(q:ℕ)) K h (fun i => b i*xap (-ξ*y i)) (-r)
      else 0)
theorem xgD {m B d:ℕ} [NeZero d]
    (hm:0 < m) (hB:0 < B) (hd:d≤xae B)
    (J K:Finset (Fin (xaa m B)))
    (g h:(xab B→ Bool)→ℝ)
    (a b:Fin (xaa m B)→ℂ)
    (x y:Fin (xaa m B)→ℝ) (w:𝓢(ℝ,ℝ)) :
    (∑ i∈J,∑ k∈K,
      ((xac (xaa m B):ℂ)*
        (xai (fun r => xas m B d g (i,r)):ℂ)*a i)*
      ((xac (xaa m B):ℂ)*
        (xai (fun r => xas m B d h (k,r)):ℂ)*b k)*
      (w (x i-y k):ℂ))=xcl m B J K g h a b x y w:=by
  unfold xcl
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  rw [← Complex.ofReal_mul,xeC hm hB hd,
    ← Complex.ofReal_mul,xeC hm hB hd]
theorem xnJ {m B j Q:ℕ} [NeZero j]
    (hm:0 < m) (hB:0 < B) (hcut:j*Q≤xae B)
    (J K:Finset (Fin (xaa m B)))
    (g h:(xab B→ Bool)→ℝ)
    (a b:Fin (xaa m B)→ℂ)
    (x y:Fin (xaa m B)→ℝ) (w:𝓢(ℝ,ℝ)) :
    xdv m B j Q J K g h a b x y w =
      (((j:ℝ)/j.totient*(∑ q∈xbp Q,
        xaE j (q:ℕ)):ℝ):ℂ)*
        xcl m B J K g h a b x y w:=by
  unfold xdv
  have he (q:ℕ+) (hq:q∈xbp Q) :
      ((μ (q:ℕ):ℂ)/((q:ℕ).totient:ℂ))*(∑ r:ZMod (j*(q:ℕ)),
        if r.val.Coprime (q:ℕ) then
          ∫ ξ:ℝ,xaw w ξ*
            xaL m B (j*(q:ℕ)) J g (fun i => a i*xap (ξ*x i)) r*
            xaL m B (j*(q:ℕ)) K h (fun i => b i*xap (-ξ*y i)) (-r)
        else 0) =
      (((j:ℝ)/j.totient*xaE j (q:ℕ):ℝ):ℂ)*
        xcl m B J K g h a b x y w:=by
    have hd:j*(q:ℕ)≤xae B:=
      (Nat.mul_le_mul_left j ((xdL Q q).mp hq)).trans hcut
    exact (xnL m B j (q:ℕ) J K g h a b x y w).trans
      (congrArg (fun z:ℂ =>
        (((j:ℝ)/j.totient*xaE j (q:ℕ):ℝ):ℂ)*z)
        (xgD hm hB hd J K g h a b x y w))
  rw [sum_congr rfl he]
  push_cast
  rw [mul_sum,sum_mul]
theorem xnK
    (hMP:PI.xay)
    {m B j Q:ℕ} [NeZero j]
    (hm:0 < m) (hB:0 < B) (hcut:j*Q≤xae B)
    (J K:Finset (Fin (xaa m B)))
    (g h:(xab B→ Bool)→ℝ)
    (a b:Fin (xaa m B)→ℂ)
    (x y:Fin (xaa m B)→ℝ) (w:𝓢(ℝ,ℝ)) :
    ‖xdv m B j Q J K g h a b x y w-
      (singularSeries j:ℂ)*xcl m B J K g h a b x y w‖ ≤
      ((j:ℝ)/j.totient)*xcm (Q+1)*
        ‖xcl m B J K g h a b x y w‖:=by
  rw [xnJ hm hB hcut,← sub_mul,norm_mul,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (xom hMP j Q)
    (norm_nonneg _)
end
section
open Finset
open scoped SchwartzMap
noncomputable def xcu (m B j Q:ℕ) [NeZero j]
    (J:Finset (Fin (xaa m B)))
    (g h:(xab B→ Bool)→ℝ) (w₁ w₂:ℝ→ℝ)
    (N β:ℝ) (w:𝓢(ℝ,ℝ)):ℂ:=
  xdv m B j Q J J g h
    (fun i => (w₁ (Real.exp ((B:ℝ)*xad (xaa m B) i)/N):ℂ))
    (fun i => (w₂ (Real.exp ((B:ℝ)*xad (xaa m B) i)/N):ℂ))
    (fun i => β*(Real.exp ((B:ℝ)*xad (xaa m B) i)/N))
    (fun i => β*(Real.exp ((B:ℝ)*xad (xaa m B) i)/N)) w
theorem xkI (w:ℝ→ℝ) (B N β ξ x:ℝ) :
    xaz w B N (β*ξ) x =
      (w (Real.exp (B*x)/N):ℂ)*xap (ξ*(β*(Real.exp (B*x)/N))):=by
  unfold xaz xcr
  congr 2
  ring
theorem xnF (m B j Q:ℕ) [NeZero j]
    (J:Finset (Fin (xaa m B)))
    (g h:(xab B→ Bool)→ℝ) (w₁ w₂:ℝ→ℝ)
    (N β:ℝ) (w:𝓢(ℝ,ℝ)) :
    xcu m B j Q J g h w₁ w₂ N β w =
      ∑ q∈xbp Q,((ArithmeticFunction.moebius (q:ℕ):ℂ)/((q:ℕ).totient:ℂ))*
        (∑ r:ZMod (j*(q:ℕ)),if r.val.Coprime (q:ℕ) then
          ∫ ξ:ℝ,xaw w ξ*
            (xaL m B (j*(q:ℕ)) J g
              (fun i => xaz w₁ B N (β*ξ) (xad (xaa m B) i)) r*
            xaL m B (j*(q:ℕ)) J h
              (fun i => xaz w₂ B N (-β*ξ) (xad (xaa m B) i)) (-r)) else 0):=by
  have hp (ξ:ℝ) :
      (fun i:Fin (xaa m B) =>
        (w₁ (Real.exp ((B:ℝ)*xad (xaa m B) i)/N):ℂ)*
          xap (ξ*(β*(Real.exp ((B:ℝ)*xad (xaa m B) i)/N)))) =
      fun i => xaz w₁ B N (β*ξ) (xad (xaa m B) i):=by
    funext i
    exact (xkI w₁ B N β ξ _).symm
  have hn (ξ:ℝ) :
      (fun i:Fin (xaa m B) =>
        (w₂ (Real.exp ((B:ℝ)*xad (xaa m B) i)/N):ℂ)*
          xap (-ξ*(β*(Real.exp ((B:ℝ)*xad (xaa m B) i)/N)))) =
      fun i => xaz w₂ B N (-β*ξ) (xad (xaa m B) i):=by
    funext i
    unfold xaz xcr
    congr 2
    ring
  unfold xcu xdv
  simp only [hp,hn,mul_assoc]
end
section
open Finset MeasureTheory
open scoped SchwartzMap ArithmeticFunction.Moebius
theorem xix {m B j Q:ℕ} [NeZero j]
    (hm:0 < m) (hB:0 < B) (hQ:Q≤B^12) (hcut:j*Q≤xae B)
    {a b N X:ℝ} (ha:0 < a) (hab:a≤b) (hN:0 < N) (hX:0 < X)
    (g h:(xab B→ Bool)→ℝ)
    (hg : ∀ x,|g x| ≤ 1) (hh : ∀ x,|h x| ≤ 1)
    (w₁ w₂:ℝ→ℝ) {M₁ M₂:ℝ} (ac:0≤M₁) (ad:0≤M₂)
    (an : ∀ x,|w₁ x| ≤ M₁) (ao : ∀ x,|w₂ x| ≤ M₂)
    (aE : ∀ x,x≤a∨b < x→ w₁ x=0)
    (aN : ∀ x,x≤a∨b < x→ w₂ x=0)
    (bg : ∀ k∈xaJ (xab B),w₁ (k/N) ≠ 0→
      Real.log k/B∈Set.Ioc (1/2:ℝ) 3)
    (bh : ∀ k∈xaJ (xab B),w₂ (k/N) ≠ 0→
      Real.log k/B∈Set.Ioc (1/2:ℝ) 3)
    (w:𝓢(ℝ,ℝ)) (c:ℂ) :
    let J:=xaQ (xaa m B) (Real.log (a*N)/B) (Real.log (b*N)/B)
    let β:=N/((j:ℝ)*X)
    let F:=fun ξ => xaz w₁ B N (β*ξ)
    let G:=fun ξ => xaz w₂ B N (-β*ξ)
    xdb B j X Q
      (fun θ => xbT B a b N (xaZ (xab B) g) w₁ θ*
        xbT B a b N (xaZ (xab B) h) w₂ (-θ))
      (fun ξ => c*xaw w ξ) (fun q => (μ (q:ℕ):ℂ)/((q:ℕ).totient:ℂ))-
      (c/j)*xcu m B j Q J g h w₁ w₂ N β w =
      (c/j)*∑ q∈xbp Q,((μ (q:ℕ):ℂ)/((q:ℕ).totient:ℂ))*
        xcK m B (j*(q:ℕ)) J g h F G
          (fun r => r.val.Coprime (q:ℕ)) w:=by
  dsimp only
  let J:=xaQ (xaa m B) (Real.log (a*N)/B) (Real.log (b*N)/B)
  let β:=N/((j:ℝ)*X)
  let F:=fun ξ => xaz w₁ B N (β*ξ)
  let G:=fun ξ => xaz w₂ B N (-β*ξ)
  rw [xjy hQ,xnF,
    ← mul_sub,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro q hq
  rw [← mul_sub]
  congr 1
  have hd:j*(q:ℕ)≤xae B:=
    (Nat.mul_le_mul_left j ((xdL Q q).mp hq)).trans hcut
  have he:=xiA (m:=m) (q:=j*(q:ℕ)) hm hB hd
    ha hab hN g h hg hh w₁ w₂ ac ad an ao aE aN bg bh β
    (fun r => r.val.Coprime (q:ℕ)) w
  have dP (ξ:ℝ):β*ξ/N = ξ/((j:ℝ)*X):=by
    dsimp [β]
    field_simp
  simp only [dP] at he
  exact he
end
section
theorem xkf {B m:ℕ} (hB:1≤B)
    {M₁ M₂ D₁ D₂ b R β:ℝ}
    (ac:0≤M₁) (ad:0≤M₂) (aQ:0≤D₁) (aR:0≤D₂)
    (hb:0≤b) (hR:0≤R) (hβ : |β| ≤ R) :
    let L₁:=(D₁+2*Real.pi*|β| * M₁)*((B:ℝ)*(b*Real.exp 1))
    let L₂:=(D₂+2*Real.pi*|β| * M₂)*((B:ℝ)*(b*Real.exp 1))
    let K:=2*(b*Real.exp 1)*((D₁+2*Real.pi*R*M₁)*M₂+M₁*(D₂+2*Real.pi*R*M₂))+2*M₁*M₂
    2*xac (xaa m B)*(L₁*M₂+M₁*L₂)+2*M₁*M₂*(B:ℝ)^(-(1/80:ℝ)) ≤
      K*((B:ℝ)*xac (xaa m B)+(B:ℝ)^(-(1/200:ℝ))):=by
  dsimp only
  let C:=2*(b*Real.exp 1)*((D₁+2*Real.pi*R*M₁)*M₂+M₁*(D₂+2*Real.pi*R*M₂))
  have hC:0≤C:=by dsimp [C]; positivity
  have hδ:0≤xac (xaa m B):=by unfold xac; positivity
  have aG:D₁+2*Real.pi*|β| * M₁≤D₁+2*Real.pi*R*M₁:=by
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ (by positivity:0≤2*Real.pi)) ac)
  have aA:D₂+2*Real.pi*|β| * M₂≤D₂+2*Real.pi*R*M₂:=by
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ (by positivity:0≤2*Real.pi)) ad)
  have hlin:2*xac (xaa m B)*
      ((D₁+2*Real.pi*|β| * M₁)*((B:ℝ)*(b*Real.exp 1))*M₂+
        M₁*((D₂+2*Real.pi*|β| * M₂)*((B:ℝ)*(b*Real.exp 1)))) ≤
      C*((B:ℝ)*xac (xaa m B)):=by
    calc
      _≤2*xac (xaa m B)*
          ((D₁+2*Real.pi*R*M₁)*((B:ℝ)*(b*Real.exp 1))*M₂+
            M₁*((D₂+2*Real.pi*R*M₂)*((B:ℝ)*(b*Real.exp 1)))):=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right aG (by positivity)) ad)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right aA (by positivity)) ac)
      _ = _:=by dsimp [C]; ring
  have hpow:(B:ℝ)^(-(1/80:ℝ))≤(B:ℝ)^(-(1/200:ℝ)):=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hB) (by norm_num)
  calc
    _≤C*((B:ℝ)*xac (xaa m B))+2*M₁*M₂*(B:ℝ)^(-(1/200:ℝ)):=
      add_le_add hlin (mul_le_mul_of_nonneg_left hpow (by positivity))
    _ ≤ _:=by
      change _≤(C+2*M₁*M₂)*_
      nlinarith [mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg B) (-(1/200:ℝ))),
        mul_nonneg (show 0≤2*M₁*M₂ by positivity)
          (mul_nonneg (Nat.cast_nonneg B) hδ)]
end
section
open Finset Filter
open scoped Topology ArithmeticFunction.Moebius
theorem xoP {E:Type*} [AddCommMonoid E] (Q:ℕ)
    (f:ℕ→ E) :
    (∑ q∈xbp Q,f (q:ℕ)) = ∑ q∈ Icc 1 Q,f q:=by
  classical
  calc
    _ = ∑ q∈(range (Q+1)).filter (fun n => 0 < n),f q:=sum_subtype_eq_sum_filter f
    _ = _:=by congr 1; ext n; simp; omega
noncomputable def xdi (B j Q:ℕ) (E:ℕ+→ℂ):ℂ:=
  ((B:ℂ)/j)*∑ q∈xbp Q,((μ (q:ℕ):ℂ)/(q:ℕ).totient)*E q
theorem xmT (B j Q:ℕ) (E:ℕ+→ℂ)
    {A:ℝ} (_hA:0≤A)
    (hE : ∀ q∈xbp Q,
      ‖E q‖ ≤ ((j*(q:ℕ):ℕ)/(Nat.totient (j*(q:ℕ)):ℝ))*A) :
    ‖xdi B j Q E‖ ≤ ((B:ℝ)/j)*xcn j Q*A:=by
  have hw (q:ℕ+) : ‖(μ (q:ℕ):ℂ)/((q:ℕ).totient:ℂ)‖ ≤ 1/((q:ℕ).totient:ℝ):=by
    rw [norm_div,Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=(q:ℕ))
  have hs:(∑ q∈xbp Q,‖((μ (q:ℕ):ℂ)/(q:ℕ).totient)*E q‖) ≤
      xcn j Q*A:=by
    calc
      _ ≤ ∑ q∈xbp Q,
          (1/((q:ℕ).totient:ℝ))*(((j*(q:ℕ):ℕ)/(Nat.totient (j*(q:ℕ)):ℝ))*A):=by
        apply sum_le_sum
        intro q hq
        rw [norm_mul]
        exact mul_le_mul (hw q) (hE q hq) (norm_nonneg _) (by positivity)
      _=xcn j Q*A:=by
        simp_rw [← mul_assoc]
        rw [← sum_mul,xoP Q
          (fun n:ℕ => (1/(n.totient:ℝ))*((j*n:ℕ)/(Nat.totient (j*n):ℝ)))]
        rfl
  unfold xdi
  rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hs) (by positivity)).trans_eq (by ring)
theorem xmU
    (hMP:PI.xay) {η:ℝ} (hη:0 < η) :
    ∃ ε:ℕ→ℝ,Tendsto ε atTop (𝓝 0)∧∀ m:ℕ,0 < m→∀ᶠ B:ℕ in atTop,
      ∀ j Q:ℕ,0 < j→0 < Q→ j*Q≤B^15→
      ∀ T C:ℝ,0≤T→0≤C→η*T≤j→∀ E:ℕ+→ℂ,
      (∀ q∈xbp Q,
        ‖E q‖ ≤ ((j*(q:ℕ):ℕ)/(Nat.totient (j*(q:ℕ)):ℝ))*(C/B)*
          ((B:ℝ)*xac (xaa m B)+(B:ℝ)^(-(1/200:ℝ))))→
      T*‖xdi B j Q E‖ ≤ C*ε B:=by
  obtain ⟨ε,hε,he⟩ :=xkg hMP hη
  refine ⟨ε,hε,?_⟩
  intro m hm
  filter_upwards [he m hm,eventually_ge_atTop 1] with B hb hB
  intro j Q hj hQ aq T C hT hC hlag E hE
  have hB0:(0:ℝ) < B:=by exact_mod_cast (show 0 < B by omega)
  have af : ∀ q∈xbp Q,
      ‖E q‖ ≤ ((j*(q:ℕ):ℕ)/(Nat.totient (j*(q:ℕ)):ℝ))*
        ((C/B)*((B:ℝ)*xac (xaa m B)+(B:ℝ)^(-(1/200:ℝ)))):=by
    intro q hq
    exact (hE q hq).trans_eq (by ring)
  have aa:=xmT B j Q E
    (show 0≤(C/B)*((B:ℝ)*xac (xaa m B)+(B:ℝ)^(-(1/200:ℝ))) by
      unfold xac; positivity) af
  calc
    _≤T*(((B:ℝ)/j)*xcn j Q*
        ((C/B)*((B:ℝ)*xac (xaa m B)+(B:ℝ)^(-(1/200:ℝ))))):=
      mul_le_mul_of_nonneg_left aa hT
    _=C*((T/j)*xcn j Q*
        ((B:ℝ)*xac (xaa m B)+(B:ℝ)^(-(1/200:ℝ)))):=by
      field_simp
    _≤C*ε B:=mul_le_mul_of_nonneg_left (hb j Q T hj hQ hT hlag aq) hC
end
section
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap
noncomputable def xdx (m B j:ℕ) [NeZero j] (q:ℕ+)
    (a b t β:ℝ) (S:Finset ℤ) (d:ℤ→ℂ) (g h:(xab B→ Bool)→ℝ)
    (w₁ w₂:ℝ→ℝ) (w:𝓢(ℝ,ℝ)):ℂ:=
  ∑ k∈S,d k*xcK m B (j*(q:ℕ))
    (xak m B t (Real.log a) (Real.log b) k) g h
    (fun ξ => xaz w₁ B (Real.exp ((k:ℝ)*t)) (β*ξ))
    (fun ξ => xaz w₂ B (Real.exp ((k:ℝ)*t)) (-β*ξ))
    (fun r => r.val.Coprime (q:ℕ)) w
theorem xpt
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay)
    {a b t η:ℝ} (ha:0 < a) (hab:a≤b) (ht:0 < t) (hη:0 < η)
    (w₁ w₂ w₁' w₂' : ℝ→ℝ) (w:𝓢(ℝ,ℝ))
    {M₁ M₂ D₁ D₂:ℝ} (ac:0≤M₁) (ad:0≤M₂) (aQ:0≤D₁) (aR:0≤D₂)
    (an : ∀ x,HasDerivAt w₁ (w₁' x) x) (ao : ∀ x,HasDerivAt w₂ (w₂' x) x)
    (aO : ∀ x,|w₁ x| ≤ M₁) (aP : ∀ x,|w₂ x| ≤ M₂)
    (bk : ∀ x,|w₁' x| ≤ D₁) (bl : ∀ x,|w₂' x| ≤ D₂)
    {D:ℝ} (hD:0≤D) :
    ∃ ε:ℕ→ℝ,Tendsto ε atTop (𝓝 0)∧∀ m:ℕ,0 < m→∀ᶠ B:ℕ in atTop,
      ∀ j:ℕ,[NeZero j]→∀ Q:ℕ,0 < Q→ j*Q≤B→
      ∀ T:ℝ,0≤T→η*T≤j→∀ S:Finset ℤ,
      ∀ d:ℤ→ℂ,(∀ k∈S,‖d k‖ ≤ D)→
      ∀ g h:(xab B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      T*‖xdi B j Q
        (fun q => xdx m B j q a b t (T/j) S d g h w₁ w₂ w)‖ ≤ ε B:=by
  obtain ⟨C,hC,hgeo⟩ :=xjH hSD hSW hM hMP
  obtain ⟨ε,hε,hden⟩ :=xmU hMP hη
  let R:=1/η
  let K:=2*(b*Real.exp 1)*((D₁+2*Real.pi*R*M₁)*M₂+M₁*(D₂+2*Real.pi*R*M₂))+2*M₁*M₂
  let W:=∫ ξ:ℝ,‖xaw w ξ‖*(1+|ξ|)
  let C₀:=D*((Real.log b-Real.log a+2)*C*((1+Real.log b-Real.log a)/t+1)*K*W)
  have hb:0 < b:=ha.trans_le hab
  have hlog:Real.log a≤Real.log b:=Real.log_le_log ha hab
  have hK:0≤K:=by dsimp [K,R]; positivity
  have hW:0≤W:=integral_nonneg (fun ξ => by positivity)
  have bB:0≤C₀:=by
    dsimp [C₀]
    have:0≤Real.log b-Real.log a+2:=by linarith
    have:0≤1+Real.log b-Real.log a:=by linarith
    positivity
  refine ⟨fun B => C₀*ε B,by simpa using hε.const_mul C₀,?_⟩
  intro m hm
  filter_upwards [hgeo m hm,hden m hm,eventually_ge_atTop 1] with B dQ dF hB
  intro j _ Q hQ aq T hT hlag S d hd g h hg hh
  have hj:0 < j:=NeZero.pos j
  have hj0:(0:ℝ) < j:=by exact_mod_cast hj
  have hβ : |T/(j:ℝ)| ≤ R:=by
    rw [abs_of_nonneg (div_nonneg hT hj0.le)]
    apply (div_le_div_iff₀ hj0 hη).mpr
    simpa only [one_mul,mul_one,mul_comm] using hlag
  have dc:B≤B^15:=Nat.le_pow (by omega)
  apply dF j Q hj hQ (aq.trans dc) T C₀ hT bB hlag
  intro q hq
  have hjq:j*(q:ℕ)≤B:=(Nat.mul_le_mul_left j ((xdL Q q).mp hq)).trans aq
  have he:=dQ (j*(q:ℕ)) hjq a b t ha hab ht S g h hg hh
    w₁ w₂ w₁' w₂' M₁ M₂ D₁ D₂ (T/j) ac ad aQ aR
    an ao aO aP bk bl (fun r => r.val.Coprime (q:ℕ)) w
  have ct:=xkf (m:=m) hB ac ad aQ aR hb.le
    (show 0≤R by dsimp [R]; positivity) hβ
  let P:=((j*(q:ℕ):ℕ)/(Nat.totient (j*(q:ℕ)):ℝ))*
    ((Real.log b-Real.log a+2)/B)*C*((1+Real.log b-Real.log a)/t+1)
  have hP:0≤P:=by
    dsimp [P]
    have:0≤Real.log b-Real.log a+2:=by linarith
    have:0≤1+Real.log b-Real.log a:=by linarith
    positivity
  have hs:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ct hP) hW
  have cG : ‖xdx m B j q a b t (T/j) S d g h w₁ w₂ w‖ ≤
      D*(∑ k∈S,‖xcK m B (j*(q:ℕ))
        (xak m B t (Real.log a) (Real.log b) k) g h
        (fun ξ => xaz w₁ B (Real.exp ((k:ℝ)*t)) ((T/j)*ξ))
        (fun ξ => xaz w₂ B (Real.exp ((k:ℝ)*t)) (-(T/j)*ξ))
        (fun r => r.val.Coprime (q:ℕ)) w‖):=by
    unfold xdx
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hd k hk) (norm_nonneg _)
  exact (cG.trans (mul_le_mul_of_nonneg_left (he.trans hs) hD)).trans_eq
    (by dsimp [P,C₀,K,W,R]; ring)
end
section
open Finset MeasureTheory
open scoped SchwartzMap ArithmeticFunction.Moebius
noncomputable def xcR (m B j Q:ℕ) [NeZero j]
    (a b T t:ℝ) (S:Finset ℤ) (d:ℤ→ℂ)
    (g h:(xab B→ Bool)→ℝ) (w₁ w₂:ℝ→ℝ) (w:𝓢(ℝ,ℝ)):ℂ:=
  (B:ℂ)*(∑ k∈S,
      (xdb B j (Real.exp ((k:ℝ)*t)/T) Q
        (fun θ => xbT B a b (Real.exp ((k:ℝ)*t)) (xaZ (xab B) g) w₁ θ*
          xbT B a b (Real.exp ((k:ℝ)*t)) (xaZ (xab B) h) w₂ (-θ))
        (fun ξ => d k*xaw w ξ) (fun q => (μ (q:ℕ):ℂ)/((q:ℕ).totient:ℂ))-
      (d k/j)*xcu m B j Q
        (xak m B t (Real.log a) (Real.log b) k)
        g h w₁ w₂ (Real.exp ((k:ℝ)*t)) (T/j) w))
theorem xjE {m B j Q:ℕ} [NeZero j]
    (hm:0 < m) (hB:0 < B) (hQ:Q≤B^12) (hcut:j*Q≤xae B)
    {a b T t:ℝ} (ha:0 < a) (hab:a≤b) (hT:0 < T)
    (S:Finset ℤ) (d:ℤ→ℂ) (g h:(xab B→ Bool)→ℝ)
    (hg : ∀ x,|g x| ≤ 1) (hh : ∀ x,|h x| ≤ 1)
    (w₁ w₂:ℝ→ℝ) {M₁ M₂:ℝ} (ac:0≤M₁) (ad:0≤M₂)
    (an : ∀ x,|w₁ x| ≤ M₁) (ao : ∀ x,|w₂ x| ≤ M₂)
    (aE : ∀ x,x≤a∨b < x→ w₁ x=0)
    (aN : ∀ x,x≤a∨b < x→ w₂ x=0)
    (bg : ∀ k∈S,∀ n∈xaJ (xab B),
      w₁ (n/Real.exp ((k:ℝ)*t)) ≠ 0→ Real.log n/B∈Set.Ioc (1/2:ℝ) 3)
    (bh : ∀ k∈S,∀ n∈xaJ (xab B),
      w₂ (n/Real.exp ((k:ℝ)*t)) ≠ 0→ Real.log n/B∈Set.Ioc (1/2:ℝ) 3)
    (w:𝓢(ℝ,ℝ)) :
    xcR m B j Q a b T t S d g h w₁ w₂ w =
      xdi B j Q (fun q => xdx m B j q
        a b t (T/j) S d g h w₁ w₂ w):=by
  unfold xcR
  have hj:(j:ℝ) ≠ 0:=by exact_mod_cast NeZero.ne j
  have hβ (k:ℤ):Real.exp ((k:ℝ)*t)/((j:ℝ)*(Real.exp ((k:ℝ)*t)/T))=T/j:=by
    field_simp
  have hJ (k:ℤ):xaQ (xaa m B)
      (Real.log (a*Real.exp ((k:ℝ)*t))/B) (Real.log (b*Real.exp ((k:ℝ)*t))/B) =
      xak m B t (Real.log a) (Real.log b) k:=by
    simp only [xak,Real.log_mul ha.ne' (Real.exp_ne_zero _),
      Real.log_mul (ha.trans_le hab).ne' (Real.exp_ne_zero _),Real.log_exp]
    congr 2 <;> ring
  have he (k:ℤ) (hk:k∈S):=xix hm hB hQ hcut ha hab
    (Real.exp_pos ((k:ℝ)*t)) (div_pos (Real.exp_pos ((k:ℝ)*t)) hT) g h hg hh w₁ w₂ ac ad
    an ao aE aN (bg k hk) (bh k hk) w (d k)
  simp only [hβ,hJ] at he
  rw [sum_congr rfl he]
  unfold xdi xdx
  simp only [div_eq_mul_inv,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro k _
  ring
end
section
open Finset
theorem xfv {n:ℕ} (hn:0 < n)
    (K:Fin n→ Fin n→ℝ) {B C M:ℝ}
    (hB:0 < B) (hC:0≤C) (hM:0≤M)
    (al:B*xac n≤1)
    (hK : ∀ i j,|K i j| ≤ M*B)
    (aw : ∀ i j,K i j ≠ 0→
      |xad n i-xad n j| ≤ C/B) (i:Fin n) :
    (∑ j,xac n*|K i j|)≤2*M*(C+1):=by
  classical
  let J:=xaQ n (xad n i-C/B) (xad n i+C/B)
  have hr:0≤C/B:=div_nonneg hC hB.le
  have hlen:=xfL hn (show xad n i-C/B ≤
    xad n i+C/B by linarith)
  have he:(∑ j,xac n*|K i j|) = ∑ j∈J,xac n*|K i j|:=by
    apply Eq.symm
    apply sum_subset (subset_univ J)
    intro j _ hj
    have hk:K i j=0:=by
      by_contra hk
      have hb:=abs_le.mp (aw i j hk)
      have hw:=xbD n j
      apply hj
      simp only [J,xaQ,mem_filter,mem_univ,true_and]
      constructor <;> linarith [xaI hn]
    simp [hk]
  rw [he]
  calc
    _ ≤ ∑ _j∈J,xac n*(M*B):=
      sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hK i j) (xaI hn).le)
    _=((J.card:ℝ)*xac n)*(M*B):=by
      rw [sum_const,nsmul_eq_mul]
      ring
    _≤(2*(C/B)+2*xac n)*(M*B):=by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hM hB.le)
      exact hlen.trans_eq (by ring)
    _=2*M*(C+B*xac n):=by field_simp
    _≤2*M*(C+1):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
theorem xiV {n:ℕ} (hn:0 < n)
    (K:Fin n→ Fin n→ℝ) {B C M:ℝ}
    (hB:0 < B) (hC:0≤C) (hM:0≤M)
    (al:B*xac n≤1)
    (hK : ∀ i j,|K i j| ≤ M*B)
    (aw : ∀ i j,K i j ≠ 0→
      |xad n i-xad n j| ≤ C/B) :
    (∀ i,(∑ j,xac n*|K i j|)≤2*M*(C+1))∧
    (∀ j,(∑ i,xac n*|K i j|)≤2*M*(C+1)):=by
  refine ⟨xfv hn K hB hC hM al hK aw,?_⟩
  apply xfv hn (fun i j => K j i) hB hC hM al (fun i j => hK j i)
  intro i j hij
  simpa only [abs_sub_comm] using aw j i hij
end
section
open Finset Filter
noncomputable def xbt (m B:ℕ) :
    Fin m × Fin (xbb m B) ≃ Fin (xaa m B):=finProdFinEquiv
noncomputable def xbC (m B:ℕ)
    (u v:Fin (xaa m B)→ℝ)
    (K:Fin (xaa m B)→ Fin (xaa m B)→ℝ):ℝ:=
  ∑ i,∑ k,u i*v k*K i k
noncomputable def xca (m B:ℕ)
    (g:(xab B→ Bool)→ℝ) (i:Fin (xaa m B)):ℝ:=
  xac (xaa m B)*
    xcy (xbc m B g) ((xbt m B).symm i)
theorem xfg (m B:ℕ)
    (u v:Fin (xaa m B)→ℝ)
    (U V:Fin m × Fin (xbb m B)→ℝ)
    (K:Fin (xaa m B)→ Fin (xaa m B)→ℝ)
    (hu : ∀ a,u (xbt m B a)=xac (xaa m B)*U a)
    (hv : ∀ a,v (xbt m B a)=xac (xaa m B)*V a) :
    xbC m B u v K =
      xbF (fun _ => xac (xaa m B))
        (fun a b => K (xbt m B a) (xbt m B b)) U V:=by
  unfold xbC xbF xbU
  rw [← (xbt m B).sum_comp]
  apply sum_congr rfl
  intro a _
  rw [← (xbt m B).sum_comp]
  simp only [hu,hv,mul_sum]
  apply sum_congr rfl
  intro b _
  ring
theorem xkC {m B:ℕ} (hm:0 < m) (hB:0 < B)
    (g h:(xab B→ Bool)→ℝ)
    (K:Fin (xaa m B)→ Fin (xaa m B)→ℝ) :
    xbC m B (xbh m B g) (xbh m B h) K =
      xbF (fun _ => xac (xaa m B))
        (fun a b => K (xbt m B a) (xbt m B b))
        (xbc m B g) (xbc m B h):=
  xfg m B _ _ _ _ K
    (fun a => (xes hm hB g a).symm)
    (fun a => (xes hm hB h a).symm)
theorem xih (m B:ℕ)
    (g h:(xab B→ Bool)→ℝ)
    (K:Fin (xaa m B)→ Fin (xaa m B)→ℝ) :
    xbC m B (xca m B g) (xca m B h) K =
      xbF (fun _ => xac (xaa m B))
        (fun a b => K (xbt m B a) (xbt m B b))
        (xcy (xbc m B g))
        (xcy (xbc m B h)):=by
  apply xfg
  · intro a
    simp only [xca,Equiv.symm_apply_apply]
  · intro a
    simp only [xca,Equiv.symm_apply_apply]
theorem xkB
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay)
    {ε:ℝ} (hε:0 < ε) :
    ∃ m:ℕ,0 < m∧∀ᶠ B:ℕ in atTop,
      ∀ g h:(xab B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      ∀ K:Fin (xaa m B)→ Fin (xaa m B)→ℝ,
      ∀ C M:ℝ,0≤C→0≤M→
      (∀ i k,|K i k| ≤ M*B)→
      (∀ i k,K i k ≠ 0→|xad (xaa m B) i-
        xad (xaa m B) k| ≤ C/B)→
      |xbC m B (xbh m B g) (xbh m B h) K-
        xbC m B (xca m B g) (xca m B h) K| ≤
        (2*M*(C+1))*ε:=by
  obtain ⟨m,hm,bF⟩ :=xjN hSD hSW hM hMP hε
  refine ⟨m,hm,?_⟩
  filter_upwards [bF,eventually_ge_atTop 1] with B hc hB
  intro g h hg hh K C M hC hM' hK aw
  have ae:0 < B:=by omega
  have hB0:(0:ℝ) < B:=by exact_mod_cast ae
  have hB1:(1:ℝ)≤B:=by exact_mod_cast hB
  have eP:(B:ℝ)^(-(1/10:ℝ))≤1:=by
    simpa using Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num:(-(1/10:ℝ))≤0)
  have al:(B:ℝ)*xac (xaa m B)≤1:=
    (xcI hm ae).trans eP
  obtain ⟨hrow,hcol⟩ :=xiV (xaF hm ae) K
    hB0 hC hM' al hK aw
  have eO (a:Fin m × Fin (xbb m B)) :
      (∑ b,xac (xaa m B)*
        |K (xbt m B a) (xbt m B b)|)≤2*M*(C+1):=by
    rw [(xbt m B).sum_comp
      (fun k => xac (xaa m B)*|K (xbt m B a) k|)]
    exact hrow _
  have dw (b:Fin m × Fin (xbb m B)) :
      (∑ a,xac (xaa m B)*
        |K (xbt m B a) (xbt m B b)|)≤2*M*(C+1):=by
    rw [(xbt m B).sum_comp
      (fun i => xac (xaa m B)*|K i (xbt m B b)|)]
    exact hcol _
  rw [xkC hm ae,xih]
  exact hc g h hg hh _ (2*M*(C+1)) (by positivity) eO dw
end
section
open Finset Filter
noncomputable def xcc (m B:ℕ) (t L U:ℝ) (S:Finset ℤ)
    (V:ℤ→ Fin (xaa m B)→ Fin (xaa m B)→ℝ)
    (i j:Fin (xaa m B)):ℝ:=
  (B:ℝ)*∑ k∈S,if i∈xak m B t L U k∧
    j∈xak m B t L U k then V k i j else 0
theorem xjD {m B:ℕ} (hm:0 < m) (hB:1≤B)
    {t L U:ℝ} {k:ℤ} {i j:Fin (xaa m B)}
    (hi:i∈xak m B t L U k)
    (hj:j∈xak m B t L U k) :
    |xad (xaa m B) i-xad (xaa m B) j| ≤
      (U-L+1)/B:=by
  have ae:0 < B:=by omega
  have hBr:(0:ℝ) < B:=by exact_mod_cast ae
  have al:(B:ℝ)*xac (xaa m B)≤1:=
    (xcI hm ae).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le
        (show (1:ℝ)≤B by exact_mod_cast hB) (by norm_num:(-(1/10:ℝ))≤0))
  have hi':=(mem_filter.mp hi).2
  have hj':=(mem_filter.mp hj).2
  have hwi:=xbD (xaa m B) i
  have hwj:=xbD (xaa m B) j
  have hilo:=(div_le_iff₀ hBr).mp hi'.2
  have hihi:=(le_div_iff₀ hBr).mp hi'.1
  have hjlo:=(div_le_iff₀ hBr).mp hj'.2
  have hjhi:=(le_div_iff₀ hBr).mp hj'.1
  apply abs_le.mpr
  constructor
  · have hh:xad (xaa m B) j-
        xad (xaa m B) i≤(U-L+1)/B:=by
      apply (le_div_iff₀ hBr).mpr
      nlinarith
    linarith
  · apply (le_div_iff₀ hBr).mpr
    nlinarith
theorem xjC {m B:ℕ} (hm:0 < m) (hB:1≤B)
    {t L U M:ℝ} (ht:0 < t) (hLU:L≤U) (hM:0≤M)
    (S:Finset ℤ)
    (V:ℤ→ Fin (xaa m B)→ Fin (xaa m B)→ℝ)
    (hV : ∀ k∈S,∀ i j,|V k i j| ≤ M) :
    (∀ i j,|xcc m B t L U S V i j| ≤ (((1+U-L)/t+1)*M)*B)∧
    (∀ i j,xcc m B t L U S V i j ≠ 0→
      |xad (xaa m B) i-xad (xaa m B) j| ≤
        (U-L+1)/B):=by
  classical
  have ae:0 < B:=by omega
  have hBr:(0:ℝ) < B:=by exact_mod_cast ae
  have al:(B:ℝ)*xac (xaa m B)≤1:=
    (xcI hm ae).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le
        (show (1:ℝ)≤B by exact_mod_cast hB) (by norm_num:(-(1/10:ℝ))≤0))
  constructor
  · intro i j
    let A:=S.filter (fun k => i∈xak m B t L U k)
    have cQ:(A.card:ℝ)≤(1+U-L)/t+1:=
      (xeu hBr ht hLU (xaF hm ae) S i).trans
        (by gcongr)
    have bw (k:ℤ) (hk:k∈S) :
        |(if i∈xak m B t L U k∧
          j∈xak m B t L U k then V k i j else 0)| ≤
          if i∈xak m B t L U k then M else 0:=by
      by_cases hi:i∈xak m B t L U k
      · by_cases hj:j∈xak m B t L U k
        · simpa only [hi,hj,and_self,ite_true] using hV k hk i j
        · simpa [hi,hj] using hM
      · simp [hi]
    unfold xcc
    rw [abs_mul,abs_of_pos hBr]
    calc
      _≤(B:ℝ)*∑ k∈S,|(if i∈xak m B t L U k∧
          j∈xak m B t L U k then V k i j else 0)|:=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hBr.le
      _≤(B:ℝ)*∑ k∈S,if i∈xak m B t L U k then M else 0:=
        mul_le_mul_of_nonneg_left (sum_le_sum bw) hBr.le
      _=(B:ℝ)*((A.card:ℝ)*M):=by rw [← sum_filter,sum_const,nsmul_eq_mul]
      _≤(B:ℝ)*(((1+U-L)/t+1)*M):=by gcongr
      _ = _:=by ring
  · intro i j hne
    have hs:(∑ k∈S,if i∈xak m B t L U k∧
        j∈xak m B t L U k then V k i j else 0) ≠ 0:=by
      intro hs
      exact hne (by simp [xcc,hs])
    obtain ⟨k,_hk,hkv⟩ :=exists_ne_zero_of_sum_ne_zero hs
    have hij:i∈xak m B t L U k∧
        j∈xak m B t L U k:=by
      by_contra h
      exact hkv (if_neg h)
    exact xjD hm hB hij.1 hij.2
end
section
open Finset Filter
open scoped Topology SchwartzMap
noncomputable def xcz (m B:ℕ) (t β:ℝ) (d:ℤ→ℝ)
    (w₁ w₂ w:ℝ→ℝ) (k:ℤ) (i j:Fin (xaa m B)):ℝ:=
  let zi:=Real.exp ((B:ℝ)*xad (xaa m B) i)/Real.exp ((k:ℝ)*t)
  let zj:=Real.exp ((B:ℝ)*xad (xaa m B) j)/Real.exp ((k:ℝ)*t)
  d k*w₁ zi*w₂ zj*w (β*zi-β*zj)
theorem xiw (m B:ℕ) (t β:ℝ) (S:Finset ℤ)
    (d:ℤ→ℝ) (w₁ w₂ w:ℝ→ℝ) {D M₁ M₂ M:ℝ}
    (hD:0≤D) (ac:0≤M₁) (ad:0≤M₂)
    (hd : ∀ k∈S,|d k| ≤ D) (an : ∀ x,|w₁ x| ≤ M₁)
    (ao : ∀ x,|w₂ x| ≤ M₂) (hw : ∀ x,|w x| ≤ M) :
    ∀ k∈S,∀ i j,|xcz m B t β d w₁ w₂ w k i j| ≤ D*M₁*M₂*M:=by
  intro k hk i j
  unfold xcz
  simp only [abs_mul]
  exact mul_le_mul (mul_le_mul (mul_le_mul (hd k hk) (an _) (abs_nonneg _) hD)
    (ao _) (abs_nonneg _) (mul_nonneg hD ac)) (hw _) (abs_nonneg _)
      (mul_nonneg (mul_nonneg hD ac) ad)
theorem xjB (m B:ℕ) (t L U:ℝ) (S:Finset ℤ)
    (u v:Fin (xaa m B)→ℝ)
    (V:ℤ→ Fin (xaa m B)→ Fin (xaa m B)→ℝ) :
    xbC m B u v (xcc m B t L U S V) =
      (B:ℝ)*∑ k∈S,∑ i∈xak m B t L U k,
        ∑ j∈xak m B t L U k,u i*v j*V k i j:=by
  classical
  unfold xbC xcc
  simp_rw [mul_sum]
  have bw (i j:Fin (xaa m B)) (k:ℤ) :
      u i*v j*((B:ℝ)*(if i∈xak m B t L U k∧
        j∈xak m B t L U k then V k i j else 0)) =
      (B:ℝ)*(if i∈xak m B t L U k∧
        j∈xak m B t L U k then u i*v j*V k i j else 0):=by
    split_ifs <;> ring
  simp_rw [bw]
  have eM (k:ℤ) :
      (∑ i:Fin (xaa m B),∑ j:Fin (xaa m B),
        (B:ℝ)*(if i∈xak m B t L U k∧
          j∈xak m B t L U k then u i*v j*V k i j else 0)) =
      ∑ i∈xak m B t L U k,
        ∑ j∈xak m B t L U k,(B:ℝ)*(u i*v j*V k i j):=by
    have hinner (i:Fin (xaa m B)) :
        (∑ j:Fin (xaa m B),
          (B:ℝ)*(if i∈xak m B t L U k∧
            j∈xak m B t L U k then u i*v j*V k i j else 0)) =
        if i∈xak m B t L U k then
          ∑ j∈xak m B t L U k,(B:ℝ)*(u i*v j*V k i j) else 0:=by
      by_cases hi:i∈xak m B t L U k
      · simp only [hi,true_and,ite_true,mul_ite,mul_zero]
        rw [← sum_filter]
        simp
      · simp [hi]
    simp_rw [hinner]
    rw [← sum_filter]
    simp
  calc
    _ = ∑ i:Fin (xaa m B),∑ k∈S,
        ∑ j:Fin (xaa m B),(B:ℝ)*(if i∈xak m B t L U k∧
          j∈xak m B t L U k then u i*v j*V k i j else 0):=by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = ∑ k∈S,∑ i:Fin (xaa m B),
        ∑ j:Fin (xaa m B),(B:ℝ)*(if i∈xak m B t L U k∧
          j∈xak m B t L U k then u i*v j*V k i j else 0):=sum_comm
    _ = _:=sum_congr rfl (fun k _ => eM k)
theorem xnI (m B:ℕ)
    (J:Finset (Fin (xaa m B)))
    (g h:(xab B→ Bool)→ℝ)
    (a b x y:Fin (xaa m B)→ℝ) (w:𝓢(ℝ,ℝ)) :
    xcl m B J J g h (fun i => (a i:ℂ)) (fun j => (b j:ℂ)) x y w =
      ((∑ i∈J,∑ j∈J,xbh m B g i*xbh m B h j*
        (a i*b j*w (x i-y j)):ℝ):ℂ):=by
  unfold xcl
  push_cast
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring
theorem xjA
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay)
    {ε t L U D M₁ M₂ M:ℝ} (hε:0 < ε) (ht:0 < t) (hLU:L≤U)
    (hD:0≤D) (ac:0≤M₁) (ad:0≤M₂) (cM:0≤M)
    (w₁ w₂ w:ℝ→ℝ) (an : ∀ x,|w₁ x| ≤ M₁)
    (ao : ∀ x,|w₂ x| ≤ M₂) (hw : ∀ x,|w x| ≤ M) :
    ∃ m:ℕ,0 < m∧∀ᶠ B:ℕ in atTop,∀ S:Finset ℤ,∀ β:ℝ,
      ∀ d:ℤ→ℝ,(∀ k∈S,|d k| ≤ D)→
      ∀ g h:(xab B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      let K:=xcc m B t L U S (xcz m B t β d w₁ w₂ w)
      |xbC m B (xbh m B g) (xbh m B h) K-
        xbC m B (xca m B g) (xca m B h) K| ≤
        2*(((1+U-L)/t+1)*(D*M₁*M₂*M))*(U-L+2)*ε:=by
  obtain ⟨m,hm,he⟩ :=xkB hSD hSW hM hMP hε
  refine ⟨m,hm,?_⟩
  filter_upwards [he,eventually_ge_atTop 1] with B heB hB
  intro S β d hd g h hg hh
  dsimp only
  have hV:=xiw m B t β S d w₁ w₂ w hD ac ad hd an ao hw
  have aa:=xjC hm hB ht hLU
    (show 0≤D*M₁*M₂*M by positivity) S _ hV
  have az:0≤1+U-L:=by linarith
  have cX:0≤((1+U-L)/t+1)*(D*M₁*M₂*M):=by positivity
  have hs:=heB g h hg hh _ (U-L+1) (((1+U-L)/t+1)*(D*M₁*M₂*M))
    (by linarith) cX aa.1 aa.2
  exact hs.trans_eq (by congr 1; ring)
end
section
open Finset
open scoped SchwartzMap
noncomputable def xch (m B:ℕ)
    (J:Finset (Fin (xaa m B)))
    (g h:(xab B→ Bool)→ℝ) (w₁ w₂:ℝ→ℝ)
    (N β:ℝ) (w:𝓢(ℝ,ℝ)):ℂ:=
  xcl m B J J g h
    (fun i => (w₁ (Real.exp ((B:ℝ)*xad (xaa m B) i)/N):ℂ))
    (fun i => (w₂ (Real.exp ((B:ℝ)*xad (xaa m B) i)/N):ℂ))
    (fun i => β*(Real.exp ((B:ℝ)*xad (xaa m B) i)/N))
    (fun i => β*(Real.exp ((B:ℝ)*xad (xaa m B) i)/N)) w
theorem xjI (m B:ℕ) (t L U β:ℝ)
    (S:Finset ℤ) (d:ℤ→ℝ) (g h:(xab B→ Bool)→ℝ)
    (w₁ w₂:ℝ→ℝ) (w:𝓢(ℝ,ℝ)) :
    (B:ℂ)*(∑ k∈S,(d k:ℂ)*xch m B
      (xak m B t L U k) g h w₁ w₂ (Real.exp ((k:ℝ)*t)) β w) =
    (xbC m B (xbh m B g) (xbh m B h)
      (xcc m B t L U S (xcz m B t β d w₁ w₂ w)):ℂ):=by
  rw [xjB]
  push_cast
  congr 1
  apply sum_congr rfl
  intro k _
  unfold xch
  rw [xnI]
  push_cast
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold xcz
  push_cast
  ring
theorem xnG
    (hMP:PI.xay)
    {m B j Q:ℕ} [NeZero j] (hm:0 < m) (hB:0 < B)
    (hcut:j*Q≤xae B)
    (J:Finset (Fin (xaa m B)))
    (g h:(xab B→ Bool)→ℝ) (w₁ w₂:ℝ→ℝ)
    (N β:ℝ) (w:𝓢(ℝ,ℝ)) :
    ‖xcu m B j Q J g h w₁ w₂ N β w-
      (singularSeries j:ℂ)*xch m B J g h w₁ w₂ N β w‖ ≤
      ((j:ℝ)/j.totient)*xcm (Q+1)*
        ‖xch m B J g h w₁ w₂ N β w‖:=
  xnK hMP hm hB hcut J J g h _ _ _ _ w
end
section
open Finset MeasureTheory Filter
open scoped SchwartzMap Topology
theorem xgH {m B:ℕ}
    (hm:0 < m) (hB:0 < B) (J:Finset (Fin (xaa m B)))
    (g:(xab B→ Bool)→ℝ) (hg : ∀ x,|g x| ≤ 1)
    (F:Fin (xaa m B)→ℂ) {M:ℝ} (hM:0≤M)
    (hF : ∀ i∈J,‖F i‖ ≤ M) :
    ‖xcv m B 1 J g F‖ ≤ Real.sqrt (xav m B 1 J*M^2):=by
  have h:=xeL (q:=1) hm hB J g hg F hM hF 0
  simpa only [xeK,xmw,Nat.totient_one,
    Nat.cast_one,div_one,one_mul] using h
theorem xnH {m B:ℕ}
    (hm:0 < m) (hB:0 < B) (J:Finset (Fin (xaa m B)))
    (g h:(xab B→ Bool)→ℝ)
    (hg : ∀ x,|g x| ≤ 1) (hh : ∀ x,|h x| ≤ 1)
    (a b:Fin (xaa m B)→ℂ)
    (x y:Fin (xaa m B)→ℝ) (w:𝓢(ℝ,ℝ))
    {M₁ M₂:ℝ} (ac:0≤M₁) (ad:0≤M₂)
    (ha : ∀ i∈J,‖a i‖ ≤ M₁) (hb : ∀ i∈J,‖b i‖ ≤ M₂) :
    ‖xcl m B J J g h a b x y w‖ ≤
      xav m B 1 J*M₁*M₂*(∫ ξ:ℝ,‖xaw w ξ‖):=by
  have hcut:1≤xae B:=Nat.succ_le_of_lt (pow_pos hB _)
  have he:=(xgG m B 1 J J g h a b x y w).trans
    (xgD hm hB hcut J J g h a b x y w)
  rw [← he]
  let A:=xav m B 1 J
  have hA:0≤A:=xbO hm hB J
  have cD:Real.sqrt (A*M₁^2)*Real.sqrt (A*M₂^2)=A*M₁*M₂:=by
    rw [Real.sqrt_mul hA,Real.sqrt_mul hA,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,
      abs_of_nonneg ac,abs_of_nonneg ad]
    calc
      _=(Real.sqrt A)^2*(M₁*M₂):=by ring
      _ = _:=by rw [Real.sq_sqrt hA]; ring
  have hp (ξ:ℝ) :
      ‖xcv m B 1 J g (fun i => a i*xap (ξ*x i))‖*
      ‖xcv m B 1 J h (fun i => b i*xap (-ξ*y i))‖ ≤ A*M₁*M₂:=by
    rw [← cD]
    apply mul_le_mul
    · apply xgH hm hB J g hg _ ac
      intro i hi
      simpa only [norm_mul,xdr,mul_one] using ha i hi
    · apply xgH hm hB J h hh _ ad
      intro i hi
      simpa only [norm_mul,xdr,mul_one] using hb i hi
    · exact norm_nonneg _
    · positivity
  calc
    _ ≤ ∫ ξ:ℝ,(A*M₁*M₂)*‖xaw w ξ‖:=by
      apply norm_integral_le_of_norm_le ((xeN w).norm.const_mul _)
      filter_upwards [] with ξ
      simp only [norm_mul]
      nlinarith [mul_le_mul_of_nonneg_left (hp ξ) (norm_nonneg (xaw w ξ))]
    _ = _:=integral_const_mul _ _
theorem xjJ
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay)
    {t L U:ℝ} (ht:0 < t) (hLU:L≤U)
    (w₁ w₂:ℝ→ℝ) (w:𝓢(ℝ,ℝ))
    {M₁ M₂:ℝ} (ac:0≤M₁) (ad:0≤M₂)
    (an : ∀ x,|w₁ x| ≤ M₁) (ao : ∀ x,|w₂ x| ≤ M₂) :
    ∃ C:ℝ,0≤C∧∀ m:ℕ,0 < m→∀ᶠ B:ℕ in atTop,
      ∀ S:Finset ℤ,∀ β:ℝ,∀ g h:(xab B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      (∑ k∈S,‖xcl m B
        (xak m B t L U k) (xak m B t L U k) g h
        (fun i => (w₁ (Real.exp ((B:ℝ)*xad (xaa m B) i)/Real.exp ((k:ℝ)*t)):ℂ))
        (fun i => (w₂ (Real.exp ((B:ℝ)*xad (xaa m B) i)/Real.exp ((k:ℝ)*t)):ℂ))
        (fun i => β*(Real.exp ((B:ℝ)*xad (xaa m B) i)/Real.exp ((k:ℝ)*t)))
        (fun i => β*(Real.exp ((B:ℝ)*xad (xaa m B) i)/Real.exp ((k:ℝ)*t))) w‖)≤C/B:=by
  obtain ⟨C,hC,he⟩ :=xgb hSD hSW hM hMP
  let V:=M₁*M₂*(∫ ξ:ℝ,‖xaw w ξ‖)
  have hV:0≤V:=by dsimp [V]; positivity
  have az:0≤U-L+2:=by linarith
  have fh : 0≤1+U-L:=by linarith
  have cX:0≤(1+U-L)/t+1:=by positivity
  refine ⟨(U-L+2)*C*((1+U-L)/t+1)*V,by positivity,?_⟩
  intro m hm
  filter_upwards [he m hm,eventually_ge_atTop 1] with B heB hB
  intro S β g h hg hh
  have ae:0 < B:=by omega
  have cS:=heB 1 (by omega) t L U ht hLU S
  simp only [Nat.cast_one,Nat.totient_one,div_self (one_ne_zero:(1:ℝ) ≠ 0),one_mul] at cS
  calc
    _ ≤ ∑ k∈S,xav m B 1 (xak m B t L U k)*V:=by
      apply sum_le_sum
      intro k _
      exact (xnH hm ae _ g h hg hh _ _ _ _ w ac ad
        (fun _ _ => by simpa only [Complex.norm_real,Real.norm_eq_abs] using an _)
        (fun _ _ => by simpa only [Complex.norm_real,Real.norm_eq_abs] using ao _)).trans_eq (by dsimp [V]; ring)
    _=(∑ k∈S,xav m B 1 (xak m B t L U k))*V:=
      (sum_mul _ _ _).symm
    _≤(((U-L+2)/B)*C*((1+U-L)/t+1))*V:=mul_le_mul_of_nonneg_right cS hV
    _ = _:=by ring
end
section
open Finset Filter
open scoped Topology SchwartzMap
theorem xjK
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay)
    {t L U:ℝ} (ht:0 < t) (hLU:L≤U)
    (w₁ w₂:ℝ→ℝ) (w:𝓢(ℝ,ℝ))
    {M₁ M₂:ℝ} (ac:0≤M₁) (ad:0≤M₂)
    (an : ∀ x,|w₁ x| ≤ M₁) (ao : ∀ x,|w₂ x| ≤ M₂) :
    ∃ C:ℝ,0≤C∧∀ m:ℕ,0 < m→∀ᶠ B:ℕ in atTop,
      ∀ j:ℕ,[NeZero j]→∀ Q:ℕ,j*Q≤xae B→
      ∀ S:Finset ℤ,∀ β D:ℝ,0≤D→∀ d:ℤ→ℝ,
      (∀ k∈S,|d k| ≤ D)→∀ g h:(xab B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      ‖((B:ℂ)/j)*∑ k∈S,(d k:ℂ)*
        (xcu m B j Q (xak m B t L U k)
          g h w₁ w₂ (Real.exp ((k:ℝ)*t)) β w-
        (singularSeries j:ℂ)*xch m B (xak m B t L U k)
          g h w₁ w₂ (Real.exp ((k:ℝ)*t)) β w)‖ ≤
        (D*C)*(((j:ℝ)/j.totient)/j)*xcm (Q+1):=by
  obtain ⟨C,hC,he⟩ :=xjJ hSD hSW hM hMP ht hLU
    w₁ w₂ w ac ad an ao
  refine ⟨C,hC,?_⟩
  intro m hm
  filter_upwards [he m hm,eventually_ge_atTop 1] with B heB hB
  intro j _ Q hcut S β D hD d hd g h hg hh
  have ae:0 < B:=by omega
  have hBr:(0:ℝ) < B:=by exact_mod_cast ae
  let E:=fun k => xcu m B j Q (xak m B t L U k)
      g h w₁ w₂ (Real.exp ((k:ℝ)*t)) β w-
    (singularSeries j:ℂ)*xch m B (xak m B t L U k)
      g h w₁ w₂ (Real.exp ((k:ℝ)*t)) β w
  let A:=((j:ℝ)/j.totient)*xcm (Q+1)
  have hA:0≤A:=mul_nonneg (by positivity) (xoi _)
  have hsum:(∑ k∈S,‖(d k:ℂ)*E k‖)≤D*A*(C/B):=by
    calc
      _ ≤ ∑ k∈S,D*A*‖xch m B (xak m B t L U k)
          g h w₁ w₂ (Real.exp ((k:ℝ)*t)) β w‖:=by
        apply sum_le_sum
        intro k hk
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact (mul_le_mul (hd k hk)
          (xnG hMP hm ae hcut _ g h w₁ w₂ _ β w)
          (norm_nonneg _) hD).trans_eq (by ring)
      _=D*A*(∑ k∈S,‖xch m B (xak m B t L U k)
          g h w₁ w₂ (Real.exp ((k:ℝ)*t)) β w‖):=(mul_sum _ _ _).symm
      _ ≤ _:=mul_le_mul_of_nonneg_left (heB S β g h hg hh) (mul_nonneg hD hA)
  change ‖((B:ℂ)/j)*∑ k∈S,(d k:ℂ)*E k‖ ≤ _
  rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  calc
    _≤((B:ℝ)/j)*(D*A*(C/B)):=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum) (by positivity)
    _ = _:=by dsimp [A]; field_simp
end
section
open Finset Filter
open scoped Topology SchwartzMap ArithmeticFunction.Moebius
noncomputable def xcQ (B j Q:ℕ) [NeZero j]
    (a b T t:ℝ) (S:Finset ℤ) (d:ℤ→ℝ)
    (g h:(xab B→ Bool)→ℝ) (w₁ w₂:ℝ→ℝ) (w:𝓢(ℝ,ℝ)):ℂ:=
  (B:ℂ)*∑ k∈S,
    xdb B j (Real.exp ((k:ℝ)*t)/T) Q
      (fun θ => xbT B a b (Real.exp ((k:ℝ)*t)) (xaZ (xab B) g) w₁ θ*
        xbT B a b (Real.exp ((k:ℝ)*t)) (xaZ (xab B) h) w₂ (-θ))
      (fun ξ => (d k:ℂ)*xaw w ξ) (fun q => (μ (q:ℕ):ℂ)/((q:ℕ).totient:ℂ))
theorem xjz (m B j Q:ℕ) [NeZero j]
    (a b T t:ℝ) (S:Finset ℤ) (d:ℤ→ℝ)
    (g h:(xab B→ Bool)→ℝ) (w₁ w₂:ℝ→ℝ) (w:𝓢(ℝ,ℝ)) :
    xcR m B j Q a b T t S (fun k => (d k:ℂ)) g h w₁ w₂ w =
      xcQ B j Q a b T t S d g h w₁ w₂ w-
        ((B:ℂ)/j)*∑ k∈S,(d k:ℂ)*xcu m B j Q
          (xak m B t (Real.log a) (Real.log b) k)
          g h w₁ w₂ (Real.exp ((k:ℝ)*t)) (T/j) w:=by
  unfold xcR xcQ
  rw [sum_sub_distrib,mul_sub]
  congr 1
  simp only [mul_sum]
  apply sum_congr rfl
  intro k _
  ring
theorem xjF (m B j Q:ℕ) [NeZero j]
    (a b T t:ℝ) (S:Finset ℤ) (d:ℤ→ℝ)
    (g h:(xab B→ Bool)→ℝ) (w₁ w₂:ℝ→ℝ) (w:𝓢(ℝ,ℝ)) :
    xcQ B j Q a b T t S d g h w₁ w₂ w-
      ((singularSeries j:ℂ)/j)*
        (xbC m B (xbh m B g) (xbh m B h)
          (xcc m B t (Real.log a) (Real.log b) S
            (xcz m B t (T/j) d w₁ w₂ w)):ℂ) =
      xcR m B j Q a b T t S (fun k => (d k:ℂ)) g h w₁ w₂ w+
      ((B:ℂ)/j)*∑ k∈S,(d k:ℂ)*
        (xcu m B j Q (xak m B t (Real.log a) (Real.log b) k)
            g h w₁ w₂ (Real.exp ((k:ℝ)*t)) (T/j) w-
          (singularSeries j:ℂ)*xch m B
            (xak m B t (Real.log a) (Real.log b) k)
            g h w₁ w₂ (Real.exp ((k:ℝ)*t)) (T/j) w):=by
  rw [xjz,← xjI]
  simp only [mul_sub,sum_sub_distrib,mul_sum]
  have cA :
      (∑ k∈S,(B:ℂ)/j*((d k:ℂ)*((singularSeries j:ℂ)*xch m B
        (xak m B t (Real.log a) (Real.log b) k)
          g h w₁ w₂ (Real.exp ((k:ℝ)*t)) (T/j) w))) =
      ∑ k∈S,((singularSeries j:ℂ)/j)*((B:ℂ)*((d k:ℂ)*xch m B
        (xak m B t (Real.log a) (Real.log b) k)
          g h w₁ w₂ (Real.exp ((k:ℝ)*t)) (T/j) w)):=by
    apply sum_congr rfl
    intro k _
    ring
  rw [cA]
  ring
end
section
open Finset Filter
open scoped Topology SchwartzMap
theorem xhI
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay)
    {D:ℝ} (hD:0≤D)
    {a b t η:ℝ} (ha:0 < a) (hab:a≤b) (ht:0 < t) (hη:0 < η)
    (w₁ w₂ w₁' w₂' : ℝ→ℝ) (w:𝓢(ℝ,ℝ))
    {M₁ M₂ D₁ D₂:ℝ} (ac:0≤M₁) (ad:0≤M₂) (aQ:0≤D₁) (aR:0≤D₂)
    (an : ∀ x,HasDerivAt w₁ (w₁' x) x) (ao : ∀ x,HasDerivAt w₂ (w₂' x) x)
    (aO : ∀ x,|w₁ x| ≤ M₁) (aP : ∀ x,|w₂ x| ≤ M₂)
    (bk : ∀ x,|w₁' x| ≤ D₁) (bl : ∀ x,|w₂' x| ≤ D₂)
    (aE : ∀ x,x≤a∨b < x→ w₁ x=0)
    (aN : ∀ x,x≤a∨b < x→ w₂ x=0) :
    ∃ ε:ℕ→ℝ,Tendsto ε atTop (𝓝 0)∧∀ m:ℕ,0 < m→∀ᶠ B:ℕ in atTop,
      ∀ j:ℕ,[NeZero j]→∀ Q:ℕ,0 < Q→ j*Q≤B→
      ∀ T:ℝ,0 < T→η*T≤j→∀ S:Finset ℤ,
      (∀ k∈S,(k:ℝ)*t∈Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B))→
      ∀ d:ℤ→ℂ,(∀ k∈S,‖d k‖ ≤ D)→
      ∀ g h:(xab B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      T*‖xcR m B j Q a b T t S d g h w₁ w₂ w‖ ≤ ε B:=by
  obtain ⟨ε,hε,he⟩ :=xpt hSD hSW hM hMP
    ha hab ht hη w₁ w₂ w₁' w₂' w ac ad aQ aR an ao aO aP bk bl hD
  refine ⟨ε,hε,?_⟩
  intro m hm
  filter_upwards [he m hm,xiC ha hab,eventually_ge_atTop 1]
    with B heB bA hB
  intro j _ Q hQ aq T hT hlag S hbox d hd g h hg hh
  have ae:0 < B:=by omega
  have df:Q≤B^12:=
    ((Nat.le_mul_of_pos_left Q (NeZero.pos j)).trans aq).trans (Nat.le_pow (by norm_num))
  have hpow:B≤B^1000:=le_self_pow₀ hB (by decide:(1000:ℕ) ≠ 0)
  have hcut:j*Q≤xae B:=by
    change j*Q≤B^1000
    exact Nat.le_trans aq hpow
  have af (v:ℝ→ℝ) (hs : ∀ x,x≤a∨b < x→ v x=0)
      (k:ℤ) (hk:k∈S) (n:ℕ) (_hn:n∈xaJ (xab B))
      (hw:v (n/Real.exp ((k:ℝ)*t)) ≠ 0):Real.log n/B∈Set.Ioc (1/2:ℝ) 3:=by
    have hinside:a < (n:ℝ)/Real.exp ((k:ℝ)*t)∧
        (n:ℝ)/Real.exp ((k:ℝ)*t)≤b:=by
      constructor
      · by_contra h
        exact hw (hs _ (Or.inl (le_of_not_gt h)))
      · by_contra h
        exact hw (hs _ (Or.inr (lt_of_not_ge h)))
    apply bA _ (Real.exp_pos _) (by simpa only [Real.log_exp] using hbox k hk) n
      hinside.1 hinside.2
  rw [xjE hm ae df hcut ha hab hT S _ g h hg hh
    w₁ w₂ ac ad aO aP aE aN (af w₁ aE) (af w₂ aN) w]
  exact heB j Q hQ aq T hT.le hlag S d hd g h hg hh
end
section
open Finset Filter
open scoped Topology SchwartzMap
theorem xhJ
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay)
    {D:ℝ} (hD:0≤D)
    {a b t η:ℝ} (ha:0 < a) (hab:a≤b) (ht:0 < t) (hη:0 < η)
    (w₁ w₂ w₁' w₂' : ℝ→ℝ) (w:𝓢(ℝ,ℝ))
    {M₁ M₂ D₁ D₂:ℝ} (ac:0≤M₁) (ad:0≤M₂) (aQ:0≤D₁) (aR:0≤D₂)
    (an : ∀ x,HasDerivAt w₁ (w₁' x) x) (ao : ∀ x,HasDerivAt w₂ (w₂' x) x)
    (aO : ∀ x,|w₁ x| ≤ M₁) (aP : ∀ x,|w₂ x| ≤ M₂)
    (bk : ∀ x,|w₁' x| ≤ D₁) (bl : ∀ x,|w₂' x| ≤ D₂)
    (aE : ∀ x,x≤a∨b < x→ w₁ x=0)
    (aN : ∀ x,x≤a∨b < x→ w₂ x=0) :
    ∃ C:ℝ,0≤C∧∃ ε:ℕ→ℝ,Tendsto ε atTop (𝓝 0)∧
      ∀ m:ℕ,0 < m→∀ᶠ B:ℕ in atTop,
      ∀ j:ℕ,[NeZero j]→∀ Q:ℕ,0 < Q→ j*Q≤B→
      ∀ T:ℝ,0 < T→η*T≤j→∀ S:Finset ℤ,
      (∀ k∈S,(k:ℝ)*t∈Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B))→
      ∀ d:ℤ→ℝ,(∀ k∈S,|d k| ≤ D)→
      ∀ g h:(xab B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      T*‖xcQ B j Q a b T t S d g h w₁ w₂ w-
        ((singularSeries j:ℂ)/j)*
          (xbC m B (xbh m B g) (xbh m B h)
            (xcc m B t (Real.log a) (Real.log b) S
              (xcz m B t (T/j) d w₁ w₂ w)):ℂ)‖ ≤
        ε B+C*(T/j)*((j:ℝ)/j.totient)*xcm (Q+1):=by
  obtain ⟨ε,hε,cl⟩ :=xhI hSD hSW hM hMP hD
    ha hab ht hη w₁ w₂ w₁' w₂' w ac ad aQ aR an ao aO aP bk bl aE aN
  have cs:Real.log a≤Real.log b:=Real.log_le_log ha hab
  obtain ⟨C,hC,eT⟩ :=xjK hSD hSW hM hMP ht cs
    w₁ w₂ w ac ad aO aP
  refine ⟨D*C,mul_nonneg hD hC,ε,hε,?_⟩
  intro m hm
  filter_upwards [cl m hm,eT m hm,eventually_ge_atTop 1]
    with B hf hs hB
  intro j _ Q hQ aq T hT hlag S hbox d bH g h hg hh
  have hcut:j*Q≤xae B:=by
    exact aq.trans (le_self_pow₀ hB (by decide:(1000:ℕ) ≠ 0))
  have am:=hf j Q hQ aq T hT hlag S hbox (fun k => (d k:ℂ))
    (fun k hk => by simpa only [Complex.norm_real,Real.norm_eq_abs] using bH k hk) g h hg hh
  have ar:=hs j Q hcut S (T/j) D hD d bH g h hg hh
  rw [xjF]
  calc
    _≤T*‖xcR m B j Q a b T t S (fun k => (d k:ℂ)) g h w₁ w₂ w‖+
        T*‖((B:ℂ)/j)*∑ k∈S,(d k:ℂ)*
          (xcu m B j Q (xak m B t (Real.log a) (Real.log b) k)
              g h w₁ w₂ (Real.exp ((k:ℝ)*t)) (T/j) w-
            (singularSeries j:ℂ)*xch m B
              (xak m B t (Real.log a) (Real.log b) k)
              g h w₁ w₂ (Real.exp ((k:ℝ)*t)) (T/j) w)‖:=by
      exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hT.le).trans_eq (mul_add _ _ _)
    _ ≤ ε B+T*((D*C)*(((j:ℝ)/j.totient)/j)*xcm (Q+1)):=
      add_le_add am (mul_le_mul_of_nonneg_left ar hT.le)
    _ = _:=by ring
end
section
open Finset Filter
open scoped Topology SchwartzMap
theorem xhH
    (hSD:PI.xaB)
    (hSW:PI.xaC)
    (hM:PI.xan)
    (hMP:PI.xay)
    {D:ℝ} (hD:0≤D)
    {a b t η:ℝ} (ha:0 < a) (hab:a≤b) (ht:0 < t) (hη:0 < η)
    (w₁ w₂ w₁' w₂' : ℝ→ℝ) (w:𝓢(ℝ,ℝ))
    {M₁ M₂ D₁ D₂ M₀:ℝ} (ac:0≤M₁) (ad:0≤M₂) (aQ:0≤D₁) (aR:0≤D₂)
    (cM:0≤M₀)
    (an : ∀ x,HasDerivAt w₁ (w₁' x) x) (ao : ∀ x,HasDerivAt w₂ (w₂' x) x)
    (aO : ∀ x,|w₁ x| ≤ M₁) (aP : ∀ x,|w₂ x| ≤ M₂)
    (bk : ∀ x,|w₁' x| ≤ D₁) (bl : ∀ x,|w₂' x| ≤ D₂)
    (fg : ∀ x,|w x| ≤ M₀)
    (aE : ∀ x,x≤a∨b < x→ w₁ x=0)
    (aN : ∀ x,x≤a∨b < x→ w₂ x=0)
 :
    ∃ C:ℝ,0≤C∧∃ ε:ℕ→ℝ,Tendsto ε atTop (𝓝 0)∧
      ∀ δ:ℝ,0 < δ→∃ m:ℕ,0 < m∧∀ᶠ B:ℕ in atTop,
      ∀ j:ℕ,[NeZero j]→∀ Q:ℕ,0 < Q→ j*Q≤B→
      ∀ T:ℝ,0 < T→η*T≤j→∀ S:Finset ℤ,
      (∀ k∈S,(k:ℝ)*t∈Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B))→
      ∀ d:ℤ→ℝ,(∀ k∈S,|d k| ≤ D)→
      ∀ g h:(xab B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      let K:=xcc m B t (Real.log a) (Real.log b) S
        (xcz m B t (T/j) d w₁ w₂ w)
      T*‖xcQ B j Q a b T t S d g h w₁ w₂ w-
        ((singularSeries j:ℂ)/j)*
          (xbC m B (xca m B g) (xca m B h) K:ℂ)‖ ≤
        ε B+C*(T/j)*((j:ℝ)/j.totient)*xcm (Q+1)+δ*(T/j)*singularSeries j:=by
  obtain ⟨C,hC,ε,hε,cl⟩ :=xhJ hSD hSW hM hMP hD
    ha hab ht hη w₁ w₂ w₁' w₂' w ac ad aQ aR an ao aO aP bk bl aE aN
  refine ⟨C,hC,ε,hε,?_⟩
  intro δ hδ
  let A:=2*(((1+Real.log b-Real.log a)/t+1)*(D*M₁*M₂*M₀))*(Real.log b-Real.log a+2)
  have cs:Real.log a≤Real.log b:=Real.log_le_log ha hab
  have az:0≤1+Real.log b-Real.log a:=by linarith
  have fh : 0≤Real.log b-Real.log a+2:=by linarith
  have hA:0≤A:=by dsimp [A]; positivity
  have he:0 < δ/(A+1):=div_pos hδ (by linarith)
  obtain ⟨m,hm,bF⟩ :=xjA hSD hSW hM hMP he ht cs
    hD ac ad cM w₁ w₂ w aO aP fg
  refine ⟨m,hm,?_⟩
  filter_upwards [cl m hm,bF,eventually_ge_atTop 1]
    with B hf hb hB
  intro j _ Q hQ aq T hT hlag S hbox d bH g h hg hh
  dsimp only
  let K:=xcc m B t (Real.log a) (Real.log b) S
    (xcz m B t (T/j) d w₁ w₂ w)
  let R:=xbC m B (xbh m B g) (xbh m B h) K
  let Rc:=xbC m B (xca m B g) (xca m B h) K
  have dv : |R-Rc| ≤ δ:=by
    have hb' : |R-Rc| ≤ A*(δ/(A+1)):=hb S (T/j) d bH g h hg hh
    refine hb'.trans ?_
    have he' : A/(A+1)≤1:=(div_le_one (by linarith)).mpr (by linarith)
    calc
      _ = δ*(A/(A+1)):=by ring
      _ ≤ δ*1:=mul_le_mul_of_nonneg_left he' hδ.le
      _ = δ:=mul_one _
  have hSp:0≤ singularSeries j:=(xoj hMP j).1
  have cA : ‖((singularSeries j:ℂ)/j)*((R:ℂ)-(Rc:ℂ))‖ ≤
      (singularSeries j/(j:ℝ))*δ:=by
    rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hSp,
      Complex.norm_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left dv (by positivity)
  have hf':=hf j Q hQ aq T hT hlag S hbox d bH g h hg hh
  calc
    _≤T*‖xcQ B j Q a b T t S d g h w₁ w₂ w-
        ((singularSeries j:ℂ)/j)*(R:ℂ)‖+
      T*‖((singularSeries j:ℂ)/j)*((R:ℂ)-(Rc:ℂ))‖:=by
      have htri:=norm_sub_le_norm_sub_add_norm_sub
        (xcQ B j Q a b T t S d g h w₁ w₂ w)
        (((singularSeries j:ℂ)/j)*(R:ℂ)) (((singularSeries j:ℂ)/j)*(Rc:ℂ))
      rw [← mul_sub] at htri
      exact (mul_le_mul_of_nonneg_left htri hT.le).trans_eq (mul_add _ _ _)
    _≤(ε B+C*(T/j)*((j:ℝ)/j.totient)*xcm (Q+1))+
        T*((singularSeries j/(j:ℝ))*δ):=
      add_le_add hf' (mul_le_mul_of_nonneg_left cA hT.le)
    _ = _:=by ring
end
end OAI.JD

open OAI.JD
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem OMA.solution:OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1:=by
  intro hd hw hp hr
  rw [arcBox.choose_spec,grid.choose_spec,st.choose_spec,series.choose_spec]
  intro D a b t v hD ha hab ht hv x y z q w M N L K G
  exact xhH hd hw hr hp hD ha hab ht hv x y z q w
    (M₁:=M) (M₂:=N) (D₁:=L) (D₂:=K) (M₀:=G)
