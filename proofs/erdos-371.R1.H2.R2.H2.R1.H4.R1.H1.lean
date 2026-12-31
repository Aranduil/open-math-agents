import OMAReductions.R_erdos_371_R1_H2_R2_H2_R1_H4_R1
/-!
改编自 OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15（Apache-2.0），
使用平滑放大的一阶矩、二阶矩与算术图相关估计。
-/
namespace OAI
namespace JointDickman
open ArithmeticFunction Finset
noncomputable def xaK (z:ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if Squarefree n then z^cardFactors n else 0,by simp⟩
@[simp] theorem xgG (z:ℝ):xaK z 1 = 1:=by
  simp [xaK]
theorem xgF (z:ℝ) :
    (xaK z).IsMultiplicative:=by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨xgG z,fun {m n} hm hn hmn => ?_⟩
  simp only [xaK,coe_mk,Nat.squarefree_mul hmn,
    ite_zero_mul_ite_zero,cardFactors_mul hm hn,pow_add]
noncomputable def xak (E:Finset ℕ) (z:ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if n = 0 then 0 else
    if n.primeFactors ⊆ E then (-z)^cardFactors n else 0,by simp⟩
@[simp] theorem xnP (E:Finset ℕ) (z:ℝ) :
    xak E z 1 = 1:=by simp [xak]
theorem xgA (E:Finset ℕ) (z:ℝ) :
    (xak E z).IsMultiplicative:=by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨xnP E z,fun {m n} hm hn _ => ?_⟩
  simp only [xak,coe_mk,hm,hn,mul_ne_zero hm hn,
    ↓reduceIte,Nat.primeFactors_mul hm hn,union_subset_iff,
    cardFactors_mul hm hn,pow_add,ite_zero_mul_ite_zero]
noncomputable def xaz (E:Finset ℕ) (z:ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if Disjoint n.primeFactors E then xaK z n else 0,by simp⟩
@[simp] theorem xmW (E:Finset ℕ) (z:ℝ) :
    xaz E z 1 = 1:=by simp [xaz]
theorem xmV (E:Finset ℕ) (z:ℝ) :
    (xaz E z).IsMultiplicative:=by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨xmW E z,fun {m n} hm hn hmn => ?_⟩
  simp only [xaz,coe_mk,Nat.primeFactors_mul hm hn,
    disjoint_union_left,(xgF z).2 hmn,
    ite_zero_mul_ite_zero]
theorem xgH (z:ℝ) {p k:ℕ} (hp:p.Prime) (hk:k ≠ 0) :
    xaK z (p^k) = if k = 1 then z else 0:=by
  by_cases hk1:k = 1
  · simp [hk1,xaK,hp.squarefree,cardFactors_apply_prime hp]
  · have hsq : ¬Squarefree (p^k):=by
      rw [Nat.squarefree_pow_iff hp.ne_one hk]
      simp [hk1]
    simp [xaK,hsq,hk1]
theorem xdV (E:Finset ℕ) (z:ℝ) {p k:ℕ}
    (hp:p.Prime) (hk:k ≠ 0) :
    xak E z (p^k) = if p ∈ E then (-z)^k else 0:=by
  rw [xak,coe_mk,if_neg (pow_ne_zero k hp.ne_zero),
    Nat.primeFactors_pow p hk,hp.primeFactors]
  simp [cardFactors_apply_prime_pow hp]
theorem xmX (E:Finset ℕ) (z:ℝ) {p k:ℕ}
    (hp:p.Prime) (hk:k ≠ 0) :
    xaz E z (p^k) =
      if p ∈ E then 0 else if k = 1 then z else 0:=by
  simp [xaz,Nat.primeFactors_pow p hk,hp.primeFactors,
    xgH z hp hk]
theorem xof (z:ℝ) (h:ArithmeticFunction ℝ)
    {p k:ℕ} (hp:p.Prime) (hk:k ≠ 0) :
    (xaK z*h) (p^k) = h (p^k)+z*h (p^(k - 1)):=by
  rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => xaK z a*h b),
    Nat.sum_divisors_prime_pow hp,
    Finset.sum_range_succ']
  simp only [pow_zero,xgG,one_mul,Nat.div_one]
  have hpdiv:p^k/p = p^(k - 1):=by
    have hh:=Nat.pow_div (m:=k) (n:=1) (by omega:1 ≤ k) hp.pos
    simpa only [pow_one] using hh
  simp_rw [xgH z hp (Nat.succ_ne_zero _)]
  simp [hk,hpdiv,add_comm]
theorem xog (E:Finset ℕ) (z:ℝ) :
    xaK z*xak E z = xaz E z:=by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((xgF z).mul (xgA E z))
    _ (xmV E z)).mpr
  intro p k hp
  by_cases hk:k = 0
  · simp [hk]
  rw [xof z _ hp hk,
    xdV E z hp hk,xmX E z hp hk]
  by_cases hpE:p ∈ E
  · simp only [hpE,if_pos]
    by_cases hk1:k = 1
    · simp [hk1]
    · rw [xdV E z hp (by omega)]
      simp only [hpE,if_pos]
      have hpow:k = (k - 1)+1:=by omega
      nth_rw 1 [hpow]
      rw [pow_succ]
      ring
  · simp only [hpE,↓reduceIte,zero_add]
    by_cases hk1:k = 1
    · simp [hk1]
    · rw [xdV E z hp (by omega)]
      simp [hpE,hk1]
theorem xmY (E:Finset ℕ) (z:ℝ) (N:ℕ) :
    (∑ n ∈ Ioc 0 N,xaz E z n) =
      ∑ v ∈ Ioc 0 N,xak E z v *
        ∑ m ∈ Ioc 0 (N/v),xaK z m:=by
  rw [← xog,mul_comm]
  exact sum_Ioc_mul_eq_sum_sum _ _ _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xcC (z Y:ℝ):ℝ:=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊,xaK z n
noncomputable def xaW (z:ℝ):ℝ:=
  (∏' p : {p:ℕ // p.Prime},
    (1+z/(p.val:ℝ))*(1 - 1/(p.val:ℝ))^z)/Real.Gamma z
namespace PublishedInputs
def xbe:Prop:=
  ∀ z:ℝ,z = 1/4 ∨ z = 1/2 →
    ∃ c:ℕ → ℝ,c 0 = xaW z ∧ 0 < c 0 ∧
      ∀ H:ℕ,∃ C:ℝ,0 ≤ C ∧ ∀ Y:ℝ,3 ≤ Y →
        |xcC z Y -
          Y * ∑ j ∈ range (H+1),c j*(Real.log Y)^(z - 1 - j)| ≤
            C*Y*(Real.log Y)^(z - 2 - H)
def xae:Prop:=
  ∃ M C:ℝ,0 ≤ C ∧ ∀ x:ℝ,2 ≤ x →
    |(∑ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ)) -
      Real.log (Real.log x) - M| ≤ C/Real.log x
def xbA:Prop:=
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
noncomputable def xaD:ℝ:=(8/5)*Real.log 2
theorem xea:1 < xaD:=by
  have h:=Real.log_two_gt_d9
  unfold xaD
  linarith
theorem xfT {a b:ℝ} (hab:a < b) :
    Tendsto (fun B:ℝ => B^a/B^b) atTop (𝓝 0):=by
  have h:=tendsto_rpow_neg_atTop (sub_pos.mpr hab)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
  rw [← Real.rpow_sub hB]
  congr 1
  ring
theorem xdM {k:ℕ} (hk:k < 1000) :
    Tendsto (fun B:ℝ => B^k/B^(1000:ℕ)) atTop (𝓝 0):=by
  have h:(k:ℝ) < (1000:ℝ):=by exact_mod_cast hk
  have hlim:=xfT h
  change Tendsto (fun B:ℝ => B^(k:ℝ)/B^((1000:ℕ):ℝ))
    atTop (𝓝 0) at hlim
  simpa only [Real.rpow_natCast] using hlim
theorem xey (r:ℝ) {s:ℝ} (hs:0 < s) :
    Tendsto (fun B:ℝ => (Real.log B)^r/B^s) atTop (𝓝 0):=
  (isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero
theorem xhA {α:ℝ} (hα:1 < α) :
    Tendsto (fun B:ℝ => B*(1000*Real.log B)^α/B^α)
      atTop (𝓝 0):=by
  have h:=(xey α (sub_pos.mpr hα)).const_mul
    ((1000:ℝ)^α)
  have heq:(fun B:ℝ => (1000:ℝ)^α*((Real.log B)^α/B^(α - 1)))
      =ᶠ[atTop] (fun B => B*(1000*Real.log B)^α/B^α):=by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with B hB
    have hB0:0 < B:=lt_trans zero_lt_one hB
    have hpow:B^α ≠ 0:=(Real.rpow_pos_of_pos hB0 α).ne'
    rw [Real.mul_rpow (by norm_num:(0:ℝ) ≤ 1000) (Real.log_nonneg hB.le),
      Real.rpow_sub hB0,Real.rpow_one]
    field_simp
  simpa only [mul_zero] using h.congr' heq
theorem xhz :
    Tendsto (fun B:ℝ => B*(1000*Real.log B)^xaD /
      B^xaD) atTop (𝓝 0):=
  xhA xea
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology BigOperators
noncomputable def xau (N y:ℝ):Finset ℕ:=
  (Nat.primesLE ⌊N⌋₊).filter (fun p => y < (p:ℝ))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xbc (x:ℝ):ℝ:=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊,1/(p:ℝ)
theorem xcJ (N:ℕ) :
    Nat.primesLE N = (Icc 2 N).filter Nat.Prime:=by
  apply Finset.ext
  intro p
  simp only [Nat.mem_primesLE,mem_filter,mem_Icc]
  constructor
  · rintro ⟨hle,hp⟩
    exact ⟨⟨hp.two_le,hle⟩,hp⟩
  · rintro ⟨⟨_,hle⟩,hp⟩
    exact ⟨hle,hp⟩
theorem xmc
    (hM:PublishedInputs.xae) :
    ∃ M:ℝ,Tendsto (fun x:ℝ => xbc x - Real.log (Real.log x))
      atTop (𝓝 M):=by
  obtain ⟨M,C,_,hC⟩:=hM
  refine ⟨M,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hlim:Tendsto (fun x:ℝ => C/Real.log x) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  simpa [Real.norm_eq_abs,xbc,xcJ] using hC x hx
theorem xlk {N y:ℝ} (hy:0 ≤ y) :
    xau N y = Nat.primesLE ⌊N⌋₊ \ Nat.primesLE ⌊y⌋₊:=by
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff]
  simp only [xau,Finset.mem_filter,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpN,hp⟩,hpy⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    rintro ⟨hpy',_⟩
    exact (not_le_of_gt hpy) ((Nat.le_floor_iff hy).mp hpy')
  · rintro ⟨⟨hpN,hp⟩,hnot⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    by_contra h
    exact hnot ⟨Nat.le_floor (le_of_not_gt h),hp⟩
theorem xfL {N y:ℝ} (hy:0 ≤ y) (hyN:y ≤ N) :
    (∑ p ∈ xau N y,1/(p:ℝ)) = xbc N - xbc y:=by
  have hsub:Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊N⌋₊:=by
    intro p hp
    obtain ⟨hpy,hp⟩:=Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpy.trans (Nat.floor_mono hyN),hp⟩
  rw [xlk hy]
  exact eq_sub_of_add_eq (sum_sdiff hsub)
namespace PublishedInputs
end PublishedInputs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def xab {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (S:Finset α):ℝ:=
  (∏ p ∈ S,q p) * ∏ p ∈ P \ S,(1 - q p)
theorem xaE {α:Type*} [DecidableEq α]
    {P S:Finset α} {q:α → ℝ} (hS:S ⊆ P)
    (hq : ∀ p ∈ P,0 ≤ q p ∧ q p ≤ 1) :
    0 ≤ xab P q S:=by
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun p hp => (hq p (hS hp)).1)
  · exact Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hq p
      (Finset.mem_sdiff.mp hp).1).2)
theorem xcu {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) :
    ∑ S ∈ P.powerset,xab P q S = 1:=by
  simp only [xab]
  rw [← Finset.prod_add]
  simp
theorem xdk {α:Type*} [DecidableEq α]
    (P:Finset α) (q v:α → ℝ) :
    ∑ S ∈ P.powerset,xab P q S*(∏ p ∈ S,v p) =
      ∏ p ∈ P,(1 - q p+q p*v p):=by
  calc
    _ = ∑ S ∈ P.powerset,
        (∏ p ∈ S,q p*v p) * ∏ p ∈ P \ S,(1 - q p):=by
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.prod_mul_distrib]
      unfold xab
      ring
    _ = _:=by rw [← Finset.prod_add]; congr 1; ext p; ring
theorem xih {α:Type*} [DecidableEq α]
    {P S:Finset α} (q:α → ℝ) (hS:S ⊆ P)
    (hq : ∀ p ∈ P,1 - q p ≠ 0) :
    xab P q S =
      (∏ p ∈ P,(1 - q p)) * ∏ p ∈ S,(q p/(1 - q p)):=by
  have hne:(∏ p ∈ S,(1 - q p)) ≠ 0:=
    Finset.prod_ne_zero_iff.mpr (fun p hp => hq p (hS hp))
  rw [Finset.prod_div_distrib]
  have hsplit:=Finset.prod_sdiff hS (f:=fun p => 1 - q p)
  rw [← hsplit]
  unfold xab
  field_simp
theorem xeH {P:Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    {S T:Finset ℕ} (hS:S ⊆ P) (hT:T ⊆ P)
    (heq:(∏ p ∈ S,p) = ∏ p ∈ T,p):S = T:=by
  have hSF:=Nat.primeFactors_prod (fun p hp => hP p (hS hp))
  have hTF:=Nat.primeFactors_prod (fun p hp => hP p (hT hp))
  rw [← hSF,← hTF,heq]
noncomputable def xah (P:Finset ℕ) (z:ℝ) (n:ℕ):ℝ:=
  ∑ S ∈ P.powerset,if (∏ p ∈ S,p) = n then
    xab P (fun p => z/p) S else 0
theorem xfZ {P S:Finset ℕ} (z:ℝ)
    (hP : ∀ p ∈ P,p.Prime) (hS:S ⊆ P) :
    xah P z (∏ p ∈ S,p) =
      xab P (fun p => z/p) S:=by
  classical
  unfold xah
  rw [Finset.sum_eq_single S]
  · simp
  · intro T hT hTS
    have hne:(∏ p ∈ T,p) ≠ ∏ p ∈ S,p:=
      fun heq => hTS (xeH hP (Finset.mem_powerset.mp hT) hS heq)
    simp [hne]
  · intro hn
    exact False.elim (hn (Finset.mem_powerset.mpr hS))
theorem xlX {P S:Finset ℕ} (z:ℝ)
    (hP : ∀ p ∈ P,p.Prime) (hS:S ⊆ P)
    (hz : ∀ p ∈ P,1 - z/(p:ℝ) ≠ 0) :
    xah P z (∏ p ∈ S,p) =
      (∏ p ∈ P,(1 - z/(p:ℝ))) *
        ∏ p ∈ S,((z/(p:ℝ))/(1 - z/(p:ℝ))):=by
  rw [xfZ z hP hS]
  exact xih _ hS hz
theorem xgb {P:Finset ℕ} (z:ℝ) (n:ℕ)
    (hn:n ∉ P.powerset.image (fun S => ∏ p ∈ S,p)) :
    xah P z n = 0:=by
  classical
  apply Finset.sum_eq_zero
  intro S hS
  have hne:(∏ p ∈ S,p) ≠ n:=fun heq =>
    hn (Finset.mem_image.mpr ⟨S,hS,heq⟩)
  simp [hne]
theorem xik {α:Type*} [DecidableEq α]
    {S T:Finset α} (hT:T ⊆ S) :
    xab S (fun _ => (1/2:ℝ)) T = (1/2:ℝ)^S.card:=by
  unfold xab
  simp only [Finset.prod_const]
  norm_num only [show 1 - (1/2:ℝ) = 1/2 by norm_num]
  rw [← pow_add,add_comm T.card,Finset.card_sdiff_add_card_eq_card hT]
theorem xkm {α:Type*} [DecidableEq α]
    {S T:Finset α} (hT:T ⊆ S) (L R:ℝ) (hR:0 ≤ R) :
    (L*Real.sqrt R*(1/2:ℝ)^T.card) *
        (Real.sqrt R*(1/2:ℝ)^(S \ T).card) =
      L*R*(1/2:ℝ)^S.card:=by
  calc
    _ = L*(Real.sqrt R*Real.sqrt R) *
        ((1/2:ℝ)^T.card*(1/2:ℝ)^(S \ T).card):=by ring
    _ = _:=by
      rw [Real.mul_self_sqrt hR,← pow_add,add_comm T.card,
        Finset.card_sdiff_add_card_eq_card hT]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def xat {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    (a : ∀ i,Ω i → ℝ) (x : ∀ i,Ω i):ℝ:=∏ i,a i (x i)
private theorem xks {ι:Type*} [Fintype ι] [DecidableEq ι]
    {Ω:ι → Type*} [∀ i,Fintype (Ω i)]
    (a b : ∀ i,Ω i → ℝ) (i:ι)
    (ha : ∀ j x,0 ≤ a j x) (ha1 : ∀ j,∑ x,a j x = 1)
    (hab : ∀ j,j ≠ i → ∀ x,a j x = b j x) :
    (∑ x,|xat a x - xat b x|) =
      ∑ y,|a i y - b i y|:=by
  classical
  let c : ∀ j,Ω j → ℝ:=fun j y => if j = i then |a j y - b j y| else a j y
  have hp (x : ∀ j,Ω j) :
      |xat a x - xat b x| = xat c x:=by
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
    unfold xat
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => b j (x j)) (Finset.mem_univ i),← hr,
      ← sub_mul,abs_mul,abs_of_nonneg (Finset.prod_nonneg (fun j _ => ha j (x j))),
      ← Finset.mul_prod_erase _ (fun j => c j (x j)) (Finset.mem_univ i),hcr]
    simp [c]
  simp_rw [hp]
  unfold xat
  rw [← Fintype.prod_sum]
  have hc (j:ι):(∑ y,c j y) = if j = i then (∑ y,|a j y - b j y|) else 1:=by
    by_cases hj:j = i
    · simp [c,hj]
    · simp [c,hj,ha1]
  simp_rw [hc]
  exact Fintype.prod_ite_eq' i (fun j => ∑ y,|a j y - b j y|)
theorem xfE {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    [∀ i,Fintype (Ω i)] (a b : ∀ i,Ω i → ℝ)
    (ha : ∀ i x,0 ≤ a i x) (hb : ∀ i x,0 ≤ b i x)
    (ha1 : ∀ i,∑ x,a i x = 1) (hb1 : ∀ i,∑ x,b i x = 1) :
    (∑ x,|xat a x - xat b x|) ≤
      ∑ i,∑ y,|a i y - b i y|:=by
  classical
  let mix (s:Finset ι) : ∀ i,Ω i → ℝ:=fun i y => if i ∈ s then a i y else b i y
  have hm (s:Finset ι) (i:ι) (y:Ω i):0 ≤ mix s i y:=by
    dsimp [mix]
    split_ifs <;> [exact ha i y; exact hb i y]
  have hm1 (s:Finset ι) (i:ι) : ∑ y,mix s i y = 1:=by
    by_cases hi:i ∈ s <;> simp [mix,hi,ha1,hb1]
  have h (s:Finset ι) :
      (∑ x,|xat (mix s) x - xat b x|) ≤
        ∑ i ∈ s,∑ y,|a i y - b i y|:=by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s hi ih =>
      have heq:=xks (mix (insert i s)) (mix s) i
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
noncomputable def xaG (q:ℝ) (b:Bool):ℝ:=if b then q else 1 - q
theorem xfp (q:ℝ) : ∑ b,xaG q b = 1:=by
  simp [xaG]
theorem xdB {q:ℝ} (hq:0 ≤ q ∧ q ≤ 1) (b:Bool) :
    0 ≤ xaG q b:=by
  cases b <;> simp only [xaG,Bool.false_eq_true,↓reduceIte]
  · exact sub_nonneg.mpr hq.2
  · exact hq.1
theorem xif (q r:ℝ) :
    (∑ b,|xaG q b - xaG r b|) = 2 * |q - r|:=by
  simp only [Fintype.sum_bool,xaG,Bool.false_eq_true,↓reduceIte]
  rw [show 1 - q - (1 - r) = -(q - r) by ring,abs_neg]
  ring
noncomputable def xaO {α:Type*} [DecidableEq α] (P:Finset α) :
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
    change decide (i.val ∈ P.filter (fun j => ∃ hj:j ∈ P,f ⟨j,hj⟩ = true)) = f i
    cases hf:f i <;> simp [Finset.mem_filter,i.property,hf]
theorem xdj {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (S:P.powerset) :
    xat (fun (i:P) => xaG (q i.val)) (xaO P S) =
      xab P q S.val:=by
  classical
  have hp:xat (fun (i:P) => xaG (q i.val))
      (xaO P S) = ∏ i:P,if i.val ∈ S.val then q i.val else 1 - q i.val:=by
    unfold xat
    apply Finset.prod_congr rfl
    intro i _
    simp [xaG,xaO]
  rw [hp,show (∏ i:P,if i.val ∈ S.val then q i.val else 1 - q i.val) =
    ∏ i ∈ P,if i ∈ S.val then q i else 1 - q i from
      Finset.prod_coe_sort P (fun i => if i ∈ S.val then q i else 1 - q i),Finset.prod_ite]
  have hs:P.filter (fun i => i ∈ S.val) = S.val:=by
    ext i
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hi => Finset.mem_powerset.mp S.property hi)
  have hc:P.filter (fun i => i ∉ S.val) = P \ S.val:=by
    ext i
    simp
  rw [hs,hc]
  rfl
theorem xil {α:Type*} [DecidableEq α]
    (P:Finset α) (q r:α → ℝ)
    (hq : ∀ i ∈ P,0 ≤ q i ∧ q i ≤ 1) (hr : ∀ i ∈ P,0 ≤ r i ∧ r i ≤ 1) :
    (∑ S ∈ P.powerset,|xab P q S - xab P r S|) ≤
      2 * ∑ i ∈ P,|q i - r i|:=by
  classical
  have h:=xfE
    (fun (i:P) => xaG (q i.val))
    (fun (i:P) => xaG (r i.val))
    (fun i b => xdB (hq i.val i.property) b)
    (fun i b => xdB (hr i.val i.property) b)
    (fun i => xfp (q i.val)) (fun i => xfp (r i.val))
  rw [← (xaO P).sum_comp
    (fun x => |xat (fun (i:P) => xaG (q i.val)) x -
      xat (fun (i:P) => xaG (r i.val)) x|)] at h
  simp_rw [xdj,xif] at h
  have hl:(∑ S:P.powerset,|xab P q S.val - xab P r S.val|) =
      ∑ S ∈ P.powerset,|xab P q S - xab P r S|:=
    Finset.sum_coe_sort P.powerset (fun S => |xab P q S - xab P r S|)
  rw [hl,show (∑ i:P,2 * |q i.val - r i.val|) = ∑ i ∈ P,2 * |q i - r i| from
    Finset.sum_coe_sort P (fun i => 2 * |q i - r i|),← Finset.mul_sum] at h
  exact h
theorem xkr {Ω:Type*} [Fintype Ω]
    (a b:Ω → ℝ) (F:Ω → ℂ) {L ε:ℝ} (hL:0 ≤ L)
    (hF : ∀ x,‖F x‖ ≤ L) (hε:(∑ x,|a x - b x|) ≤ ε) :
    ‖(∑ x,(a x:ℂ)*F x) - (∑ x,(b x:ℂ)*F x)‖ ≤ L*ε:=by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x,‖(a x:ℂ)*F x - (b x:ℂ)*F x‖:=norm_sum_le _ _
    _ ≤ ∑ x,|a x - b x| * L:=by
      apply Finset.sum_le_sum
      intro x _
      rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hF x) (abs_nonneg _)
    _ = L * ∑ x,|a x - b x|:=by rw [← Finset.sum_mul,mul_comm]
    _ ≤ _:=mul_le_mul_of_nonneg_left hε hL
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def xcz {A B:Type*} [Fintype A]
    (a:A → ℝ) (f:A → B) (y:B):ℝ:=by
  classical
  exact ∑ x,if f x = y then a x else 0
theorem xkv {A B:Type*} [Fintype A] [Fintype B]
    (a:A → ℝ) (f:A → B) (F:B → ℂ) :
    (∑ y,(xcz a f y:ℂ)*F y) = ∑ x,(a x:ℂ)*F (f x):=by
  classical
  calc
    _ = ∑ y,∑ x,if f x = y then (a x:ℂ)*F y else 0:=by
      apply Finset.sum_congr rfl
      intro y _
      rw [xcz,Complex.ofReal_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp
    _ = ∑ x,∑ y,if f x = y then (a x:ℂ)*F y else 0:=Finset.sum_comm
    _ = _:=by
      apply Finset.sum_congr rfl
      intro x _
      simp
theorem xkt {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A B:ι → Type*} [∀ i,Fintype (A i)] [∀ i,Fintype (B i)]
    (a : ∀ i,A i → ℝ) (f : ∀ i,A i → B i) (y : ∀ i,B i) :
    xat (fun i => xcz (a i) (f i)) y =
      xcz (xat a) (fun x i => f i (x i)) y:=by
  classical
  unfold xat xcz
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
theorem xku {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A B:ι → Type*} [∀ i,Fintype (A i)] [∀ i,Fintype (B i)]
    (a : ∀ i,A i → ℝ) (f : ∀ i,A i → B i) (F:(∀ i,B i) → ℂ) :
    (∑ y,(xat (fun i => xcz (a i) (f i)) y:ℂ)*F y) =
      ∑ x,(xat a x:ℂ)*F (fun i => f i (x i)):=by
  simp_rw [xkt]
  exact xkv _ _ _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xcO (Q:Finset ℕ) {N:ℕ} (hN:N ≠ 0)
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
theorem xex {x:ℝ} (hx:0 ≤ x) (hxhalf:x ≤ 1/2) :
    |Real.log (1 - x)+x| ≤ 2*x^2:=by
  have habs : |x| < 1:=by rw [abs_of_nonneg hx]; linarith
  have h:=Real.abs_log_sub_add_sum_range_le habs 1
  have hbase : |Real.log (1 - x)+x| ≤ x^2/(1 - x):=by
    simpa [abs_of_nonneg hx,add_comm] using h
  have hden:0 < 1 - x:=by linarith
  apply hbase.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith [sq_nonneg x,mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2*x by linarith)]
theorem xep {ι:Type*} (P:Finset ι) (x:ι → ℝ)
    (hx : ∀ i ∈ P,0 ≤ x i ∧ x i ≤ 1/2) :
    |Real.log (∏ i ∈ P,(1 - x i)) + ∑ i ∈ P,x i| ≤ 2 * ∑ i ∈ P,(x i)^2:=by
  rw [Real.log_prod (fun i hi => by linarith [(hx i hi).2]),← sum_add_distrib]
  calc
    _ ≤ ∑ i ∈ P,|Real.log (1 - x i)+x i|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ P,2*(x i)^2:=sum_le_sum fun i hi =>
      xex (hx i hi).1 (hx i hi).2
    _ = _:=(mul_sum _ _ _).symm
theorem xmg (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) {N:ℕ} (hN:N ≠ 0)
    (hcut : ∀ p ∈ P,N < p) :
    |Real.log (∏ p ∈ P,(1 - z/(p:ℝ)))+z * ∑ p ∈ P,1/(p:ℝ)| ≤
      2*z^2/(N:ℝ):=by
  have hx (p:ℕ) (hp:p ∈ P):0 ≤ z/(p:ℝ) ∧ z/(p:ℝ) ≤ 1/2:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).pos
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hP p hp).two_le
    exact ⟨div_nonneg hz hp0.le,(div_le_iff₀ hp0).mpr (by linarith)⟩
  have h:=xep P (fun p => z/(p:ℝ)) hx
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
        (mul_le_mul_of_nonneg_left (xcO P hN hcut) (sq_nonneg z))
        (by norm_num)
    _ = _:=by ring
theorem xev {ι:Type*} (P:Finset ι) (x:ι → ℝ)
    (hx : ∀ i ∈ P,0 ≤ x i ∧ x i ≤ 1/2) :
    (∏ i ∈ P,(1 - x i)⁻¹) ≤ Real.exp (2 * ∑ i ∈ P,x i):=by
  have hpoint (i:ι) (hi:i ∈ P):(1 - x i)⁻¹ ≤ Real.exp (2*x i):=by
    have hpos:0 < 1 - x i:=by linarith [(hx i hi).2]
    have herr:=xex (hx i hi).1 (hx i hi).2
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
noncomputable def xaq (P:Finset ℕ) (z:ℝ):ℝ:=
  ∏ p ∈ P,(1 - z/(p:ℝ))
theorem xeI
    (hM:PublishedInputs.xae) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ X Y:ℝ,2 ≤ X → X ≤ Y →
      |(∑ p ∈ xau Y X,1/(p:ℝ)) -
        (Real.log (Real.log Y) - Real.log (Real.log X))| ≤
        C/Real.log Y+C/Real.log X:=by
  obtain ⟨M,C,hC,hbound⟩:=hM
  refine ⟨C,hC,fun X Y hX hXY => ?_⟩
  have hY:2 ≤ Y:=hX.trans hXY
  have h₁ : |xbc X - Real.log (Real.log X) - M| ≤ C/Real.log X:=by
    simpa [xbc,xcJ] using hbound X hX
  have h₂ : |xbc Y - Real.log (Real.log Y) - M| ≤ C/Real.log Y:=by
    simpa [xbc,xcJ] using hbound Y hY
  rw [xfL (by linarith) hXY]
  calc
    _ = |(xbc Y - Real.log (Real.log Y) - M) -
        (xbc X - Real.log (Real.log X) - M)|:=by congr 1; ring
    _ ≤ |xbc Y - Real.log (Real.log Y) - M| +
        |xbc X - Real.log (Real.log X) - M|:=abs_sub _ _
    _ ≤ _:=add_le_add h₂ h₁
theorem xlU
    (hM:PublishedInputs.xae) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ (N:ℕ) (Y z:ℝ),2 ≤ N → (N:ℝ) ≤ Y →
      0 ≤ z → z ≤ 1 →
      |Real.log (xaq (xau Y N) z) +
        z*Real.log (Real.log Y/Real.log N)| ≤
        2*z^2/(N:ℝ)+z*(C/Real.log Y+C/Real.log N):=by
  obtain ⟨C,hC,hinterval⟩:=xeI hM
  refine ⟨C,hC,fun N Y z hN hNY hz hz1 => ?_⟩
  have hNreal:(2:ℝ) ≤ N:=by exact_mod_cast hN
  have hlogN:0 < Real.log N:=Real.log_pos (by linarith)
  have hlogY:0 < Real.log Y:=Real.log_pos (by linarith)
  have hP : ∀ p ∈ xau Y (N:ℝ),p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hcut : ∀ p ∈ xau Y (N:ℝ),N < p:=by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2
  have h₁:=xmg (xau Y N) hP hz hz1
    (show N ≠ 0 by omega) hcut
  have h₂:=hinterval (N:ℝ) Y hNreal hNY
  have hlog:Real.log (Real.log Y/Real.log N) =
      Real.log (Real.log Y) - Real.log (Real.log N):=
    Real.log_div hlogY.ne' hlogN.ne'
  let S:=∑ p ∈ xau Y (N:ℝ),1/(p:ℝ)
  change |Real.log (xaq (xau Y N) z)+z*Real.log (Real.log Y/Real.log N)| ≤ _
  calc
    _ = |(Real.log (xaq (xau Y N) z)+z*S) +
        z*(Real.log (Real.log Y/Real.log N) - S)|:=by congr 1; ring
    _ ≤ |Real.log (xaq (xau Y N) z)+z*S| +
        |z*(Real.log (Real.log Y/Real.log N) - S)|:=abs_add_le _ _
    _ ≤ 2*z^2/(N:ℝ)+z*(C/Real.log Y+C/Real.log N):=by
      apply add_le_add h₁
      rw [abs_mul,abs_of_nonneg hz,abs_sub_comm,hlog]
      exact mul_le_mul_of_nonneg_left h₂ hz
theorem xlV
    (hM:PublishedInputs.xae)
    (N:ℕ → ℕ) (Y:ℕ → ℝ) (hN:Tendsto N atTop atTop)
    (hY:Tendsto Y atTop atTop) (hNY : ∀ᶠ B in atTop,(N B:ℝ) ≤ Y B)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) :
    Tendsto (fun B => xaq (xau (Y B) (N B)) z *
      (Real.log (Y B)/Real.log (N B))^z) atTop (𝓝 1):=by
  obtain ⟨C,_,hbound⟩:=xlU hM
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
  let E:=fun B => Real.log (xaq (xau (Y B) (N B)) z) +
    z*Real.log (Real.log (Y B)/Real.log (N B))
  have hE:Tendsto E atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
    filter_upwards [hN.eventually (eventually_ge_atTop 2),hNY] with B hNB hNYB
    simpa [E,Real.norm_eq_abs] using hbound (N B) (Y B) z hNB hNYB hz hz1
  have hexp:=Real.continuous_exp.continuousAt.tendsto.comp hE
  have heq:(fun B => Real.exp (E B)) =ᶠ[atTop]
      (fun B => xaq (xau (Y B) (N B)) z *
        (Real.log (Y B)/Real.log (N B))^z):=by
    filter_upwards [hN.eventually (eventually_ge_atTop 2),hNY] with B hNB hNYB
    have hN2:(2:ℝ) ≤ N B:=by exact_mod_cast hNB
    have hlogN:0 < Real.log (N B):=Real.log_pos (by linarith)
    have hlogY:0 < Real.log (Y B):=Real.log_pos (by linarith)
    have hprod:0 < xaq (xau (Y B) (N B)) z:=by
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
noncomputable def xaX (P:Finset ℕ) (q:ℕ → ℝ) (S:Finset ℕ):ℝ:=
  (∏ p ∈ P,(1 - q p)) * ∏ p ∈ S,q p
theorem xeW {P S:Finset ℕ} (q:ℕ → ℝ) (hS:S ⊆ P) :
    xaX P q S = xab P q S * ∏ p ∈ S,(1 - q p):=by
  unfold xaX xab
  rw [← prod_sdiff hS (f:=fun p => 1 - q p)]
  ring
theorem xoP {P S:Finset ℕ} {q:ℕ → ℝ} (hS:S ⊆ P)
    (hq : ∀ p ∈ P,0 ≤ q p ∧ q p ≤ 1) :
    xaX P q S ≤ xab P q S:=by
  rw [xeW q hS]
  have hp:(∏ p ∈ S,(1 - q p)) ≤ 1:=prod_le_one
    (fun p hp => sub_nonneg.mpr (hq p (hS hp)).2)
    (fun p hp => by linarith [(hq p (hS hp)).1])
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (xaE hS hq)
theorem xoQ (P:Finset ℕ) (q:ℕ → ℝ) :
    (∑ S ∈ P.powerset,xaX P q S) = ∏ p ∈ P,(1 - (q p)^2):=by
  calc
    _ = ∑ S ∈ P.powerset,xab P q S * ∏ p ∈ S,(1 - q p):=by
      apply sum_congr rfl
      intro S hS
      exact xeW q (mem_powerset.mp hS)
    _ = ∏ p ∈ P,(1 - q p+q p*(1 - q p)):=xdk P q _
    _ = _:=prod_congr rfl (fun p _ => by ring)
theorem xlG (P:Finset ℕ) {f:ℕ → ℝ}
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
theorem xoN (P:Finset ℕ) (q:ℕ → ℝ)
    (hq : ∀ p ∈ P,0 ≤ q p ∧ q p ≤ 1) (E:Finset ℕ → Prop) :
    |(∑ S ∈ P.powerset,if E S then xab P q S else 0) -
      (∑ S ∈ P.powerset,if E S then xaX P q S else 0)| ≤
      ∑ p ∈ P,(q p)^2:=by
  have hδ (S:Finset ℕ) (hS:S ∈ P.powerset) :
      0 ≤ xab P q S - xaX P q S:=
    sub_nonneg.mpr (xoP (mem_powerset.mp hS) hq)
  calc
    _ = |∑ S ∈ P.powerset,if E S then
        xab P q S - xaX P q S else 0|:=by
      congr 1
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro S _
      split_ifs <;> ring
    _ = ∑ S ∈ P.powerset,if E S then
        xab P q S - xaX P q S else 0:=
      abs_of_nonneg (sum_nonneg (fun S hS => by split_ifs <;> first | exact hδ S hS | rfl))
    _ ≤ ∑ S ∈ P.powerset,(xab P q S - xaX P q S):=by
      apply sum_le_sum
      intro S hS
      split_ifs <;> first | exact le_refl _ | exact hδ S hS
    _ = 1 - ∏ p ∈ P,(1 - (q p)^2):=by
      rw [sum_sub_distrib,xcu,xoQ]
    _ ≤ _:=xlG P (fun p hp => ⟨sq_nonneg _,by nlinarith [(hq p hp).1,(hq p hp).2]⟩)
open Classical in
theorem xmd (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    {N:ℕ} (hN:N ≠ 0) (hcut : ∀ p ∈ P,N < p)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) (E:Finset ℕ → Prop) :
    |(∑ S ∈ P.powerset,if E S then xab P (fun p => z/p) S else 0) -
      (∑ S ∈ P.powerset,if E S then xaX P (fun p => z/p) S else 0)| ≤
      z^2/(N:ℝ):=by
  have hq : ∀ p ∈ P,0 ≤ z/(p:ℝ) ∧ z/(p:ℝ) ≤ 1:=by
    intro p hp
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).pos
    have hp1:(1:ℝ) ≤ p:=by exact_mod_cast (hP p hp).one_le
    exact ⟨div_nonneg hz hp0.le,(div_le_one hp0).mpr (hz1.trans hp1)⟩
  calc
    _ ≤ ∑ p ∈ P,(z/(p:ℝ))^2:=xoN P _ hq E
    _ = z^2 * ∑ p ∈ P,1/(p:ℝ)^2:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ z^2*(1/(N:ℝ)):=
      mul_le_mul_of_nonneg_left (xcO P hN hcut) (sq_nonneg z)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset ArithmeticFunction
theorem xge (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
    Squarefree (∏ p ∈ S,p):=by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
  · exact fun p hp => (hS p hp).squarefree
theorem xeG (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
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
theorem xoO {P S E:Finset ℕ} (z:ℝ)
    (hP : ∀ p ∈ P,p.Prime) (hS:S ⊆ P) (hE:Disjoint S E) :
    xaX P (fun p => z/p) S =
      xaq P z*xaz E z (∏ p ∈ S,p)/(∏ p ∈ S,p:ℕ):=by
  have hSP : ∀ p ∈ S,p.Prime:=fun p hp => hP p (hS hp)
  have hrough:xaz E z (∏ p ∈ S,p) = z^S.card:=by
    simp only [xaz,ArithmeticFunction.coe_mk,Nat.primeFactors_prod hSP,
      hE,if_pos,xaK,xge S hSP,
      xeG S hSP]
  rw [hrough]
  simp only [xaX,xaq,prod_div_distrib,prod_const,Nat.cast_prod]
  ring
noncomputable def xcS (P:Finset ℕ) (z:ℝ) (n:ℕ):ℝ:=
  ∑ S ∈ P.powerset,if (∏ p ∈ S,p) = n then
    xaX P (fun p => z/p) S else 0
theorem xgX {P S:Finset ℕ} (z:ℝ)
    (hP : ∀ p ∈ P,p.Prime) (hS:S ⊆ P) :
    xcS P z (∏ p ∈ S,p) = xaX P (fun p => z/p) S:=by
  classical
  unfold xcS
  rw [sum_eq_single S]
  · simp
  · intro T hT hTS
    have hne:(∏ p ∈ T,p) ≠ ∏ p ∈ S,p:=
      fun heq => hTS (xeH hP (mem_powerset.mp hT) hS heq)
    simp [hne]
  · intro hn
    exact False.elim (hn (mem_powerset.mpr hS))
theorem xoL {P:Finset ℕ} (z:ℝ) (n:ℕ)
    (hn:n ∉ P.powerset.image (fun S => ∏ p ∈ S,p)) :
    xcS P z n = 0:=by
  classical
  apply sum_eq_zero
  intro S hS
  have hne:(∏ p ∈ S,p) ≠ n:=fun heq => hn (mem_image.mpr ⟨S,hS,heq⟩)
  simp [hne]
theorem xgY {U:ℝ} {N n:ℕ}
    (hnU:(n:ℝ) ≤ U) (z:ℝ) :
    xcS (xau U N) z n =
      xaq (xau U N) z*xaz (Nat.primesLE N) z n/n:=by
  classical
  let P:=xau U N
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
    rw [← hSn,xgX z hP hS]
    exact xoO z hP hS hd
  · rw [xoL z n hn]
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
      · simp [xaz,hd,xaK,hsq]
    · simp [xaz,hd]
open Classical in
theorem xgc (P:Finset ℕ) (z:ℝ) (K:Finset ℕ) :
    (∑ n ∈ K,xah P z n) =
      ∑ S ∈ P.powerset,if (∏ p ∈ S,p) ∈ K then xab P (fun p => z/p) S else 0:=by
  unfold xah
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  simp only [eq_comm (a:=∏ p ∈ S,p)]
  simp
open Classical in
theorem xoM (P:Finset ℕ) (z:ℝ) (K:Finset ℕ) :
    (∑ n ∈ K,xcS P z n) =
      ∑ S ∈ P.powerset,if (∏ p ∈ S,p) ∈ K then xaX P (fun p => z/p) S else 0:=by
  unfold xcS
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  simp only [eq_comm (a:=∏ p ∈ S,p)]
  simp
theorem xlY {U:ℝ} {N:ℕ} (hN:N ≠ 0)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) (K:Finset ℕ)
    (hK : ∀ n ∈ K,(n:ℝ) ≤ U) :
    |(∑ n ∈ K,xah (xau U N) z n) -
      xaq (xau U N) z *
        ∑ n ∈ K,xaz (Nat.primesLE N) z n/n| ≤ z^2/(N:ℝ):=by
  have heq:xaq (xau U N) z *
      (∑ n ∈ K,xaz (Nat.primesLE N) z n/n) =
      ∑ n ∈ K,xcS (xau U N) z n:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    rw [xgY (hK n hn) z]
    ring
  classical
  have hP : ∀ p ∈ xau U (N:ℝ),p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hcut : ∀ p ∈ xau U (N:ℝ),N < p:=by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2
  have h:=xmd (xau U (N:ℝ)) hP hN hcut hz hz1
    (fun S:Finset ℕ => (∏ p ∈ S,p) ∈ K)
  rw [heq,xgc,xoM]
  convert! h using 1
  congr 1
  congr 1 <;> apply sum_congr rfl <;> intro S _ <;> split_ifs <;> rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xbo (z:ℝ) (p:ℕ):ℝ:=
  (1+z/(p:ℝ))*(1 - 1/(p:ℝ))^z
noncomputable def xbH (z:ℝ) (n:ℕ):ℝ:=
  if n.Prime then xbo z n else 1
theorem xln {x:ℝ} (hx:0 ≤ x) (hxhalf:x ≤ 1/2) :
    |Real.log (1+x) - x| ≤ 2*x^2:=by
  have h:=Real.abs_log_sub_add_sum_range_le
    (show |-x| < 1 by rw [abs_neg,abs_of_nonneg hx]; linarith) 1
  have hbase : |Real.log (1+x) - x| ≤ x^2/(1 - x):=by
    simpa [abs_neg,abs_of_nonneg hx,sub_neg_eq_add,sub_eq_add_neg,add_comm] using h
  apply hbase.trans
  apply (div_le_iff₀ (show 0 < 1 - x by linarith)).mpr
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2*x by linarith)]
theorem xob {z:ℝ} (hz:0 ≤ z) {p:ℕ} (hp:p.Prime) :
    0 < xbo z p:=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
  have hp1:(1:ℝ) < p:=by exact_mod_cast hp.one_lt
  apply mul_pos
  · have h:=div_nonneg hz hp0.le
    linarith
  · apply Real.rpow_pos_of_pos
    have h:=(div_lt_one hp0).mpr hp1
    linarith
theorem xoa {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1)
    {p:ℕ} (hp:p.Prime) :
    |Real.log (xbo z p)| ≤ 4/(p:ℝ)^2:=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
  have hp1:(1:ℝ) < p:=by exact_mod_cast hp.one_lt
  have hp2:(2:ℝ) ≤ p:=by exact_mod_cast hp.two_le
  have hsub:0 < 1 - 1/(p:ℝ):=by
    have h:=(div_lt_one hp0).mpr hp1
    linarith
  have hadd:0 < 1+z/(p:ℝ):=by positivity
  have hfrac:z/(p:ℝ) ≤ 1/2:=(div_le_iff₀ hp0).mpr (by linarith)
  have hrec:1/(p:ℝ) ≤ 1/2:=(div_le_iff₀ hp0).mpr (by linarith)
  have h₁:=xln (div_nonneg hz hp0.le) hfrac
  have h₂:=xex (by positivity:(0:ℝ) ≤ 1/p) hrec
  have heq:Real.log (xbo z p) =
      (Real.log (1+z/(p:ℝ)) - z/p)+z *
        (Real.log (1 - 1/(p:ℝ))+1/p):=by
    rw [xbo,Real.log_mul hadd.ne' (Real.rpow_pos_of_pos hsub z).ne',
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
theorem xfW {z:ℝ} (hz:0 ≤ z) (n:ℕ) :
    0 < xbH z n:=by
  by_cases hn:n.Prime
  · simpa only [xbH,if_pos hn] using xob hz hn
  · simp [xbH,hn]
theorem xfV {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) :
    Summable (fun n => Real.log (xbH z n)):=by
  have hsum:=(Real.summable_one_div_nat_pow.mpr (by norm_num:1 < (2:ℕ))).mul_left 4
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hsum
  intro n
  rw [Real.norm_eq_abs]
  by_cases hn:n.Prime
  · simpa only [xbH,if_pos hn,mul_one_div] using xoa hz hz1 hn
  · simp [xbH,hn]
theorem xlS {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) :
    Multipliable (xbH z):=
  Real.multipliable_of_summable_log (xfW hz) (xfV hz hz1)
theorem xoe {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) :
    0 < ∏' n:ℕ,xbH z n:=by
  rw [← Real.rexp_tsum_eq_tprod (xfW hz) (xfV hz hz1)]
  exact Real.exp_pos _
theorem xgE (z:ℝ) :
    (∏' n:ℕ,xbH z n) =
      ∏' p : {p:ℕ // p.Prime},xbo z p:=by
  calc
    _ = ∏' n:ℕ,({p:ℕ | p.Prime}.mulIndicator (xbo z)) n:=by
      apply tprod_congr
      intro n
      by_cases hn:n.Prime <;> simp [xbH,Set.mulIndicator,hn]
    _ = _:=(tprod_subtype {p:ℕ | p.Prime} (xbo z)).symm
theorem xoc (z:ℝ) (N:ℕ) :
    (∏ n ∈ range (N+1),xbH z n) =
      ∏ p ∈ Nat.primesLE N,xbo z p:=by
  have hset:(range (N+1)).filter Nat.Prime = Nat.primesLE N:=by
    ext p
    simp only [mem_filter,mem_range,Nat.mem_primesLE]
    constructor
    · rintro ⟨hpN,hp⟩
      exact ⟨by omega,hp⟩
    · rintro ⟨hpN,hp⟩
      exact ⟨by omega,hp⟩
  simp only [xbH]
  rw [← prod_filter,hset]
theorem xod {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) :
    Tendsto (fun N => ∏ p ∈ Nat.primesLE N,xbo z p)
      atTop (𝓝 (∏' p : {p:ℕ // p.Prime},xbo z p)):=by
  have h:=(xlS hz hz1).tendsto_prod_tprod_nat.comp
    (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,xoc,xgE] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem squarefreeWeight_abs_le_one {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) (n:ℕ) :
    |xaK z n| ≤ 1:=by
  unfold xaK
  simp only [ArithmeticFunction.coe_mk]
  split_ifs
  · rw [abs_of_nonneg (pow_nonneg hz _)]
    exact pow_le_one₀ hz hz1
  · norm_num
theorem xoh {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) (N:ℕ) :
    |∑ n ∈ Ioc 0 N,xaK z n| ≤ N:=by
  calc
    _ ≤ ∑ n ∈ Ioc 0 N,|xaK z n|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Ioc 0 N,(1:ℝ):=sum_le_sum fun n _ => squarefreeWeight_abs_le_one hz hz1 n
    _ = _:=by simp
noncomputable def xco (E:Finset ℕ) (z:ℝ) (N V:ℕ):ℝ:=
  ∑ v ∈ Ioc V N,xak E z v *
    ∑ m ∈ Ioc 0 (N/v),xaK z m
theorem xmI (E:Finset ℕ) {z:ℝ}
    (hz:0 ≤ z) (hz1:z ≤ 1) (N V:ℕ) :
    |xco E z N V| ≤
      (N:ℝ) * ∑ v ∈ Ioc V N,|xak E z v| / (v:ℝ):=by
  unfold xco
  calc
    _ ≤ ∑ v ∈ Ioc V N,|xak E z v *
        ∑ m ∈ Ioc 0 (N/v),xaK z m|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ Ioc V N,(N:ℝ)*(|xak E z v| / v):=by
      apply sum_le_sum
      intro v hv
      have hvpos:0 < v:=(mem_Ioc.mp hv).1.trans_le' (Nat.zero_le V)
      have hvpos' : (0:ℝ) < v:=by exact_mod_cast hvpos
      have hfloor:((N/v:ℕ):ℝ) ≤ (N:ℝ)/v:=by
        apply (le_div_iff₀ hvpos').mpr
        exact_mod_cast Nat.div_mul_le_self N v
      rw [abs_mul]
      calc
        _ ≤ |xak E z v| * ((N/v:ℕ):ℝ):=
          mul_le_mul_of_nonneg_left (xoh hz hz1 _) (abs_nonneg _)
        _ ≤ |xak E z v| * ((N:ℝ)/v):=
          mul_le_mul_of_nonneg_left hfloor (abs_nonneg _)
        _ = _:=by ring
    _ = _:=(mul_sum _ _ _).symm
theorem xkJ {ι:Type*} (s:Finset ι) (v a:ι → ℝ)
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
theorem xmJ (E:Finset ℕ) {z ε:ℝ}
    (hz:0 ≤ z) (hz1:z ≤ 1) (hε:0 ≤ ε) (N V:ℕ) (hV:0 < V) :
    |xco E z N V| ≤
      ((N:ℝ)/(V:ℝ)^ε) *
        ∑ v ∈ Ioc V N,|xak E z v| / (v:ℝ)^(1 - ε):=by
  have hV' : (0:ℝ) < V:=by exact_mod_cast hV
  have h:=xkJ (Ioc V N) (fun v:ℕ => (v:ℝ))
    (fun v => |xak E z v|) hV' hε
    (fun v hv => by exact_mod_cast (mem_Ioc.mp hv).1.le)
    (fun _ _ => abs_nonneg _)
  calc
    _ ≤ (N:ℝ) * ∑ v ∈ Ioc V N,|xak E z v| / (v:ℝ):=
      xmI E hz hz1 N V
    _ ≤ (N:ℝ)*((∑ v ∈ Ioc V N,|xak E z v| /
        (v:ℝ)^(1 - ε))/(V:ℝ)^ε):=
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xaT (E:Finset ℕ) (z s:ℝ) (n:ℕ):ℝ:=
  xak E z n/(n:ℝ)^s
@[simp] theorem xnT (E:Finset ℕ) (z s:ℝ) :
    xaT E z s 1 = 1:=by
  simp [xaT]
theorem xnS (E:Finset ℕ) (z s:ℝ) {m n:ℕ}
    (hmn:m.Coprime n) :
    xaT E z s (m*n) =
      xaT E z s m*xaT E z s n:=by
  simp only [xaT,(xgA E z).map_mul_of_coprime hmn,
    Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring
theorem xgC (E:Finset ℕ) (z s:ℝ) {p:ℕ}
    (hp:p.Prime) (k:ℕ) :
    xaT E z s (p^k) =
      (if p ∈ E then -z/(p:ℝ)^s else 0)^k:=by
  by_cases hk:k = 0
  · simp [hk]
  simp only [xaT,xdV E z hp hk,Nat.cast_pow,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg p),mul_comm (k:ℝ) s,
    Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  split_ifs <;> simp [div_pow,hk]
theorem xgD (E:Finset ℕ) {z s:ℝ}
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
theorem xnU (E:Finset ℕ) (z s:ℝ) :
    Function.support (xaT E z s) ⊆ Nat.factoredNumbers E:=by
  intro n hn
  rw [Function.mem_support] at hn
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
  have hn0:n ≠ 0:=by
    intro h
    subst n
    simp [xaT] at hn
  refine ⟨hn0,?_⟩
  by_contra h
  simp [xaT,xak,hn0,h] at hn
theorem xgz (E:Finset ℕ) {z s:ℝ}
    (hz : |z| < 1) (hs:0 ≤ s) :
    Summable (fun n => ‖xaT E z s n‖) ∧
      HasSum (xaT E z s)
        (∏ p ∈ E with p.Prime,(1+z/(p:ℝ)^s)⁻¹):=by
  have hlocal : ∀ {p:ℕ},p.Prime →
      Summable (fun k => ‖xaT E z s (p^k)‖):=by
    intro p hp
    simp_rw [xgC E z s hp]
    exact summable_norm_geometric_of_norm_lt_one
      (xgD E hz hs hp)
  obtain ⟨hnorm,hsum⟩:=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      (xnT E z s) (xnS E z s) hlocal E
  have hsupport:=xnU E z s
  have habs_support:Function.support (fun n => ‖xaT E z s n‖) ⊆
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
  simp_rw [xgC E z s hprime]
  rw [(hasSum_geometric_of_norm_lt_one
    (xgD E hz hs hprime)).tsum_eq]
  simp [mem_of_mem_filter p hp,sub_eq_add_neg,neg_div]
theorem xnQ (E:Finset ℕ) {z:ℝ} (hz : |z| < 1) :
    HasSum (fun n => xak E z n/(n:ℝ))
      (∏ p ∈ E with p.Prime,(1+z/(p:ℝ))⁻¹):=by
  have h:=(xgz E hz (by norm_num:(0:ℝ) ≤ 1)).2
  have hf:xaT E z 1 = fun n => xak E z n/(n:ℝ):=by
    funext n
    simp [xaT]
  rw [hf] at h
  simpa using h
theorem xnR (E:Finset ℕ) {z:ℝ} (hz:0 ≤ z)
    (s:ℝ) (n:ℕ) :
    |xaT E z s n| = xaT E (-z) s n:=by
  simp only [xaT,abs_div,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s),
    xak,ArithmeticFunction.coe_mk]
  split_ifs <;> simp [abs_pow,abs_neg,abs_of_nonneg hz]
theorem xeO (E:Finset ℕ) {z s:ℝ}
    (hz:0 ≤ z) (hz1:z < 1) (hs:0 ≤ s) :
    HasSum (fun n => |xak E z n| / (n:ℝ)^s)
      (∏ p ∈ E with p.Prime,(1 - z/(p:ℝ)^s)⁻¹):=by
  have hz' : |-z| < 1:=by simpa [abs_of_nonneg hz] using hz1
  have h:=(xgz E hz' hs).2
  have hf:xaT E (-z) s =
      fun n => |xak E z n| / (n:ℝ)^s:=by
    funext n
    rw [← xnR E hz]
    simp [xaT,abs_div,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s)]
  rw [hf] at h
  simpa [neg_div,sub_eq_add_neg] using h
theorem xnO (E S:Finset ℕ) {z s:ℝ}
    (hz:0 ≤ z) (hzhalf:z ≤ 1/2) (hs:0 ≤ s) :
    (∑ n ∈ S,|xak E z n| / (n:ℝ)^s) ≤
      Real.exp (2*z * ∑ p ∈ E with p.Prime,1/(p:ℝ)^s):=by
  have hsum:=xeO E hz (by linarith) hs
  calc
    _ ≤ ∏ p ∈ E with p.Prime,(1 - z/(p:ℝ)^s)⁻¹:=by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum S (fun n _ =>
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) s))
    _ ≤ Real.exp (2 * ∑ p ∈ E with p.Prime,z/(p:ℝ)^s):=by
      apply xev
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
def xac (B:ℕ):ℕ:=B^1000
noncomputable def xaY (B:ℕ):ℝ:=Real.exp (4*(B:ℝ))
noncomputable def xay (B:ℕ):ℝ:=
  (B:ℝ)/(1000*Real.log B)
noncomputable def xaa (B:ℕ):Finset ℕ:=
  xau (xaY B) (xac B)
theorem xba:Tendsto xac atTop atTop:=
  tendsto_pow_atTop (by norm_num:(1000:ℕ) ≠ 0)
theorem xhY:Tendsto xaY atTop atTop:=
  Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:(0:ℝ) < 4))
theorem xhQ :
    ∀ᶠ B in atTop,(xac B:ℝ) ≤ xaY B:=by
  have h:=(isLittleO_pow_exp_pos_mul_atTop 1000 (by norm_num:(0:ℝ) < 4)).def
    (by norm_num:(0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with B hB
  have hpow:(0:ℝ) ≤ (B:ℝ)^1000:=pow_nonneg (Nat.cast_nonneg B) _
  simpa only [Real.norm_eq_abs,abs_of_nonneg hpow,
    abs_of_pos (Real.exp_pos _),one_mul,xac,xaY,
    Nat.cast_pow] using hB
theorem xcH {B:ℕ} (hB:1 < B):0 < xay B:=by
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  exact div_pos (by linarith) (mul_pos (by norm_num) (Real.log_pos hBreal))
theorem xec:Tendsto xay atTop atTop:=by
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
  simp only [xay,Pi.inv_apply,mul_inv_rev,inv_div]
  ring
theorem xia (B:ℕ) :
    Real.log (xaY B)/Real.log (xac B) =
      4*xay B:=by
  simp only [xaY,Real.log_exp,xac,Nat.cast_pow,
    Real.log_pow,xay]
  ring
theorem xfo
    (hM:PublishedInputs.xae)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) :
    Tendsto (fun B => xaq (xaa B) z *
      xay B^z) atTop (𝓝 ((4:ℝ)^(-z))):=by
  have h:=xlV hM xac xaY
    xba xhY xhQ hz hz1
  simp_rw [xia] at h
  have hdiv:=h.div_const ((4:ℝ)^z)
  have heq:(fun B => xaq (xau (xaY B)
      (xac B)) z*(4*xay B)^z/(4:ℝ)^z)
      =ᶠ[atTop] (fun B => xaq (xaa B) z*xay B^z):=by
    filter_upwards [eventually_gt_atTop 1] with B hB
    rw [Real.mul_rpow (by norm_num:(0:ℝ) ≤ 4) (xcH hB).le]
    change _ = xaq (xau (xaY B) (xac B)) z*_
    have hfour:(4:ℝ)^z ≠ 0:=(Real.rpow_pos_of_pos (by norm_num) z).ne'
    field_simp
  simpa [Real.rpow_neg (by norm_num:(0:ℝ) ≤ 4)] using hdiv.congr' heq
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xnv {p P:ℝ} (hp:0 < p) (hpP:p ≤ P)
    (hlog:0 < Real.log P) :
    1/p^(1 - 1/Real.log P) ≤ Real.exp 1/p:=by
  have hpow:p^(1/Real.log P) ≤ Real.exp 1:=by
    rw [Real.rpow_def_of_pos hp]
    apply Real.exp_le_exp.mpr
    have hle:Real.log p ≤ Real.log P:=Real.log_le_log hp hpP
    simpa only [mul_one_div] using (div_le_one hlog).mpr hle
  rw [Real.rpow_sub hp,Real.rpow_one]
  simpa only [one_div_div] using div_le_div_of_nonneg_right hpow hp.le
theorem xnu (P:ℕ) (hlog:0 < Real.log P) :
    (∑ p ∈ Nat.primesLE P,1/(p:ℝ)^(1 - 1/Real.log P)) ≤
      Real.exp 1*xbc P:=by
  simp only [xbc,Nat.floor_natCast,mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpP,hprime⟩:=Nat.mem_primesLE.mp hp
  simpa only [mul_one_div] using xnv
    (by exact_mod_cast hprime.pos) (by exact_mod_cast hpP) hlog
theorem xeQ
    (hM:PublishedInputs.xae) :
    ∃ A:ℝ,0 < A ∧ ∀ (P:ℕ) (S:Finset ℕ) (z:ℝ),
      2 ≤ P → 1 ≤ Real.log P → 0 ≤ z → z ≤ 1/2 →
      (∑ n ∈ S,|xak (Nat.primesLE P) z n| /
        (n:ℝ)^(1 - 1/Real.log P)) ≤
        A*(Real.log P)^(Real.exp 1):=by
  obtain ⟨M,C,hC,hbound⟩:=hM
  refine ⟨Real.exp (Real.exp 1*(|M| + C)),Real.exp_pos _,?_⟩
  intro P S z hP hlog hz hzhalf
  have hlogpos:0 < Real.log P:=by linarith
  have hshift:0 ≤ 1 - 1/Real.log P:=by
    have h:=(div_le_one hlogpos).mpr hlog
    linarith
  have hMertens:xbc P ≤ Real.log (Real.log P) + |M| + C:=by
    have h:=(abs_le.mp (hbound P (by exact_mod_cast hP))).2
    have hCdiv:C/Real.log P ≤ C:=(div_le_iff₀ hlogpos).mpr (by nlinarith)
    have hMabs:=le_abs_self M
    simp only [← xcJ] at h
    change xbc P - Real.log (Real.log P) - M ≤ C/Real.log P at h
    linarith
  have hprime:(Nat.primesLE P).filter Nat.Prime = Nat.primesLE P:=
    filter_true_of_mem (fun p hp => (Nat.mem_primesLE.mp hp).2)
  calc
    _ ≤ Real.exp (2*z * ∑ p ∈ Nat.primesLE P,
        1/(p:ℝ)^(1 - 1/Real.log P)):=by
      simpa only [hprime] using xnO
        (Nat.primesLE P) S hz hzhalf hshift
    _ ≤ Real.exp (∑ p ∈ Nat.primesLE P,1/(p:ℝ)^(1 - 1/Real.log P)):=by
      apply Real.exp_le_exp.mpr
      have hsum:0 ≤ ∑ p ∈ Nat.primesLE P,1/(p:ℝ)^(1 - 1/Real.log P):=
        sum_nonneg (fun p _ => by positivity)
      nlinarith
    _ ≤ Real.exp (Real.exp 1*xbc P):=
      Real.exp_le_exp.mpr (xnu P hlogpos)
    _ ≤ Real.exp (Real.exp 1*(Real.log (Real.log P) + |M| + C)):=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hMertens (Real.exp_pos _).le)
    _ = _:=by
      rw [show Real.exp 1*(Real.log (Real.log P) + |M| + C) =
        Real.exp 1*(|M| + C)+Real.log (Real.log P)*Real.exp 1 by ring,
        Real.exp_add,← Real.rpow_def_of_pos hlogpos]
theorem xmK
    (hM:PublishedInputs.xae) :
    ∃ A:ℝ,0 < A ∧ ∀ (P N V:ℕ) (z:ℝ),
      2 ≤ P → 1 ≤ Real.log P → 0 < V → 0 ≤ z → z ≤ 1/2 →
      |xco (Nat.primesLE P) z N V| ≤
        (N:ℝ)/(V:ℝ)^(1/Real.log P) *
          (A*(Real.log P)^(Real.exp 1)):=by
  obtain ⟨A,hA,hmoment⟩:=xeQ hM
  refine ⟨A,hA,fun P N V z hP hlog hV hz hzhalf => ?_⟩
  have hlogpos:0 < Real.log P:=by linarith
  exact (xmJ (Nat.primesLE P) hz (by linarith)
    (by positivity) N V hV).trans
      (mul_le_mul_of_nonneg_left (hmoment P (Ioc V N) z hP hlog hz hzhalf)
        (by positivity))
theorem xfO (k:ℕ) {v ε:ℝ} (hv:1 ≤ v) (hε:0 < ε) :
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
theorem xgB (E S:Finset ℕ) (k:ℕ)
    (z:ℝ) {ε:ℝ} (hε:0 < ε) :
    (∑ n ∈ S,|xak E z n| / (n:ℝ)*(Real.log n)^k) ≤
      ((k.factorial:ℝ)/ε^k) *
        ∑ n ∈ S,|xak E z n| / (n:ℝ)^(1 - ε):=by
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  by_cases hn0:n = 0
  · simp [hn0]
  have hnpos:(0:ℝ) < n:=by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hn1:(1:ℝ) ≤ n:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  calc
    _ ≤ (|xak E z n| / (n:ℝ)) *
        (((k.factorial:ℝ)/ε^k)*(n:ℝ)^ε):=
      mul_le_mul_of_nonneg_left (xfO k hn1 hε) (by positivity)
    _ = _:=by
      rw [Real.rpow_sub hnpos,Real.rpow_one]
      field_simp
theorem xeP
    (hM:PublishedInputs.xae) :
    ∃ A:ℝ,0 < A ∧ ∀ (P:ℕ) (S:Finset ℕ) (z:ℝ) (k:ℕ),
      2 ≤ P → 1 ≤ Real.log P → 0 ≤ z → z ≤ 1/2 →
      (∑ n ∈ S,|xak (Nat.primesLE P) z n| / (n:ℝ) *
        (Real.log n)^k) ≤
        A*(k.factorial:ℝ)*(Real.log P)^(Real.exp 1+k):=by
  obtain ⟨A,hA,hbound⟩:=xeQ hM
  refine ⟨A,hA,fun P S z k hP hlog hz hzhalf => ?_⟩
  have hlogpos:0 < Real.log P:=by linarith
  calc
    _ ≤ ((k.factorial:ℝ)/(1/Real.log P)^k) *
        ∑ n ∈ S,|xak (Nat.primesLE P) z n| /
          (n:ℝ)^(1 - 1/Real.log P):=
      xgB _ _ k z (by positivity)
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
noncomputable def xbv (E:Finset ℕ) (z:ℝ) (k n:ℕ):ℝ:=
  xak E z n/(n:ℝ)*(Real.log n)^k
noncomputable def xbp (E:Finset ℕ) (z:ℝ) (k:ℕ):ℝ:=
  ∑' n,xbv E z k n
theorem xen (E:Finset ℕ) (z:ℝ) (k n:ℕ) :
    ‖xbv E z k n‖ =
      |xak E z n| / (n:ℝ)*(Real.log n)^k:=by
  rw [xbv,Real.norm_eq_abs,abs_mul,abs_div,
    abs_of_nonneg (Nat.cast_nonneg n:(0:ℝ) ≤ n),
    abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) k)]
theorem xfC (E:Finset ℕ) {z:ℝ}
    (hz:0 ≤ z) (hz1:z < 1) (k:ℕ) :
    Summable (fun n => ‖xbv E z k n‖):=by
  have hbase:=(xeO E hz hz1 (by norm_num:(0:ℝ) ≤ 1/2)).summable
  have hdom:Summable (fun n => ((k.factorial:ℝ)/(1/2:ℝ)^k) *
      (|xak E z n| / (n:ℝ)^(1 - (1/2:ℝ)))):=by
    simpa only [show (1:ℝ) - 1/2 = 1/2 by norm_num] using
      hbase.mul_left ((k.factorial:ℝ)/(1/2:ℝ)^k)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hdom
  intro n
  rw [xen]
  simpa using xgB E {n} k z (by norm_num:(0:ℝ) < 1/2)
theorem xjM (E:Finset ℕ) {z:ℝ} (hz : |z| < 1) :
    xbp E z 0 =
      ∏ p ∈ E with p.Prime,(1+z/(p:ℝ))⁻¹:=by
  simpa [xbp,xbv] using
    (xnQ E hz).tsum_eq
theorem xjK
    (hM:PublishedInputs.xae) :
    ∃ A:ℝ,0 < A ∧ ∀ (P:ℕ) (z:ℝ) (k:ℕ),
      2 ≤ P → 1 ≤ Real.log P → 0 ≤ z → z ≤ 1/2 →
      |xbp (Nat.primesLE P) z k| ≤
        A*(k.factorial:ℝ)*(Real.log P)^(Real.exp 1+k):=by
  obtain ⟨A,hA,hbound⟩:=xeP hM
  refine ⟨A,hA,fun P z k hP hlog hz hzhalf => ?_⟩
  have hsum:=xfC (Nat.primesLE P) hz (by linarith) k
  have hnorm:=hsum.tsum_le_of_sum_le (fun S => by
    simpa only [xen] using hbound P S z k hP hlog hz hzhalf)
  calc
    _ = ‖∑' n,xbv (Nat.primesLE P) z k n‖:=by
      rw [Real.norm_eq_abs,xbp]
    _ ≤ ∑' n,‖xbv (Nat.primesLE P) z k n‖:=norm_tsum_le_tsum_norm hsum
    _ ≤ _:=hnorm
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Set
noncomputable def xaA (a:ℝ) (k:ℕ):ℝ:=
  (k.factorial:ℝ)⁻¹ *
    iteratedDerivWithin k (fun t:ℝ => (1 - t)^a) (Icc 0 (1/2)) 0
@[simp] theorem xoW (a:ℝ):xaA a 0 = 1:=by
  simp [xaA]
theorem xnd (a:ℝ) (n:ℕ) :
    ContDiffOn ℝ n (fun t:ℝ => (1 - t)^a) (Icc 0 (1/2)):=by
  apply ContDiffOn.rpow_const_of_ne
  · exact contDiffOn_const.sub contDiffOn_id
  · intro t ht
    linarith [ht.2]
theorem xng (a t:ℝ) (H:ℕ) :
    taylorWithinEval (fun u:ℝ => (1 - u)^a) H (Icc 0 (1/2)) 0 t =
      ∑ k ∈ range (H+1),xaA a k*t^k:=by
  rw [taylor_within_apply]
  apply sum_congr rfl
  intro k _
  simp only [sub_zero,smul_eq_mul,xaA]
  ring
theorem xne (a:ℝ) (H:ℕ) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ t:ℝ,0 ≤ t → t ≤ 1/2 →
      |(1 - t)^a - ∑ k ∈ range (H+1),xaA a k*t^k| ≤
        C*t^(H+1):=by
  obtain ⟨C,hC⟩:=exists_taylor_mean_remainder_bound
    (by norm_num:(0:ℝ) ≤ 1/2) (xnd a (H+1))
  refine ⟨max C 0,le_max_right _ _,fun t ht ht1 => ?_⟩
  have h:=hC t ⟨ht,ht1⟩
  rw [Real.norm_eq_abs,xng,sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht _))
theorem xnf (a L v:ℝ) (k:ℕ) (hL:0 < L) :
    L^a*(xaA a k*(v/L)^k) =
      xaA a k*v^k*L^(a - k):=by
  rw [Real.rpow_sub hL,Real.rpow_natCast,div_pow]
  ring
theorem xnh (a:ℝ) (H:ℕ) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ L v:ℝ,0 < L → 0 ≤ v → v ≤ L/2 →
      |(L - v)^a - ∑ k ∈ range (H+1),
        xaA a k*v^k*L^(a - k)| ≤
          C*L^(a - (H+1))*v^(H+1):=by
  obtain ⟨C,hC,hbound⟩:=xne a H
  refine ⟨C,hC,fun L v hL hv hvL => ?_⟩
  have ht:0 ≤ v/L:=div_nonneg hv hL.le
  have ht1:v/L ≤ 1/2:=(div_le_iff₀ hL).mpr (by linarith)
  have hfactor:(L - v)^a = L^a*(1 - v/L)^a:=by
    rw [← Real.mul_rpow hL.le (by linarith:0 ≤ 1 - v/L)]
    congr 1
    field_simp
  have hsum:(∑ k ∈ range (H+1),xaA a k*v^k*L^(a - k)) =
      L^a * ∑ k ∈ range (H+1),xaA a k*(v/L)^k:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    exact (xnf a L v k hL).symm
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
noncomputable def xbd (c:ℕ → ℝ) (E:Finset ℕ) (z:ℝ) (ν:ℕ):ℝ:=
  ∑ j ∈ range (ν+1),c j*xaA (z - 1 - j) (ν - j) *
    xbp E z (ν - j)
theorem xmG (c:ℕ → ℝ) (E:Finset ℕ) {z:ℝ} (hz : |z| < 1) :
    xbd c E z 0 = c 0 *
      ∏ p ∈ E with p.Prime,(1+z/(p:ℝ))⁻¹:=by
  simp [xbd,xjM E hz]
theorem xmF (c:ℕ → ℝ) (E:Finset ℕ)
    (z L:ℝ) (H:ℕ) :
    (∑ ν ∈ range (H+1),xbd c E z ν*L^(z - 1 - ν)) =
      ∑ j ∈ range (H+1),c j *
        ∑ k ∈ range (H - j+1),xaA (z - 1 - j) k *
          xbp E z k*L^(z - 1 - j - k):=by
  let f:=fun j k:ℕ => c j*xaA (z - 1 - j) k *
    xbp E z k*L^(z - 1 - j - k)
  calc
    _ = ∑ ν ∈ range (H+1),∑ j ∈ range (ν+1),f j (ν - j):=by
      apply sum_congr rfl
      intro ν _
      rw [xbd,sum_mul]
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
theorem xmE
    (hM:PublishedInputs.xae) (c:ℕ → ℝ)
    {z:ℝ} (hz:0 ≤ z) (hzhalf:z ≤ 1/2) (ν:ℕ) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ P:ℕ,2 ≤ P → 1 ≤ Real.log P →
      |xbd c (Nat.primesLE P) z ν| ≤
        C*(Real.log P)^(Real.exp 1+ν):=by
  obtain ⟨A,hA,hmom⟩:=xjK hM
  let C:=∑ j ∈ range (ν+1),
    |c j*xaA (z - 1 - j) (ν - j)| * A*((ν - j).factorial:ℝ)
  have hC:0 ≤ C:=sum_nonneg (fun _ _ => by positivity)
  refine ⟨C,hC,fun P hP hlog => ?_⟩
  unfold xbd
  calc
    _ ≤ ∑ j ∈ range (ν+1),
        |c j*xaA (z - 1 - j) (ν - j) *
          xbp (Nat.primesLE P) z (ν - j)|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (ν+1),
        (|c j*xaA (z - 1 - j) (ν - j)| * A*((ν - j).factorial:ℝ)) *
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
        _ ≤ |c j*xaA (z - 1 - j) (ν - j)| *
            (A*((ν - j).factorial:ℝ)*(Real.log P)^(Real.exp 1+(ν - j:ℕ))):=
          mul_le_mul_of_nonneg_left (hmom P z (ν - j) hP hlog hz hzhalf) (abs_nonneg _)
        _ ≤ |c j*xaA (z - 1 - j) (ν - j)| *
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
noncomputable def xdR (z:ℝ) (P:ℕ):ℝ:=
  xaW z * ∏ p ∈ Nat.primesLE P,(1+z/(p:ℝ))⁻¹
theorem xmM {z:ℝ} (hz:0 ≤ z) (P:ℕ) :
    xdR z P*(Real.log P)^z =
      (xaW z / ∏ p ∈ Nat.primesLE P,xbo z p) *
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
  have hF:(∏ p ∈ S,xbo z p) =
      (∏ p ∈ S,(1+z/(p:ℝ)))*(∏ p ∈ S,(1 - 1/(p:ℝ)))^z:=by
    simp only [xbo,prod_mul_distrib]
    rw [Real.finsetProd_rpow S _ (fun p hp => (hlocal p hp).le)]
  change (xaW z * ∏ p ∈ S,(1+z/(p:ℝ))⁻¹) *
    (Real.log P)^z = (xaW z / ∏ p ∈ S,xbo z p) *
      (Real.log P * ∏ p ∈ S,(1 - 1/(p:ℝ)))^z
  rw [hF,Real.mul_rpow (Real.log_natCast_nonneg P) hU.le,prod_inv_distrib]
  have hUz:=(Real.rpow_pos_of_pos hU z).ne'
  field_simp [hA.ne',hUz]
theorem xmN
    (hM:PublishedInputs.xbA) {z:ℝ}
    (hz:0 < z) (hz1:z ≤ 1) :
    Tendsto (fun P => xdR z P*(Real.log P)^z) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)):=by
  let G:=∏' p : {p:ℕ // p.Prime},xbo z p
  have hG:0 < G:=by
    dsimp only [G]
    rw [← xgE]
    exact xoe hz.le hz1
  have hprod:Tendsto (fun P:ℕ => Real.log P *
      ∏ p ∈ Nat.primesLE P,(1 - 1/(p:ℝ))) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))):=by
    simpa only [← xcJ,Function.comp_def,Nat.floor_natCast] using
      hM.comp tendsto_natCast_atTop_atTop
  have h:=((tendsto_const_nhds:Tendsto (fun _:ℕ => xaW z) atTop
      (𝓝 (xaW z))).div
        (xod hz.le hz1) hG.ne').mul
          (hprod.rpow_const (Or.inr hz.le))
  have hconstant:xaW z/G *
      Real.exp (-Real.eulerMascheroniConstant)^z =
        Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z:=by
    change (G/Real.Gamma z)/G*_ = _
    rw [← Real.exp_mul]
    field_simp [hG.ne',(Real.Gamma_pos_of_pos hz).ne']
  rw [hconstant] at h
  exact h.congr' (Eventually.of_forall (fun P => (xmM hz.le P).symm))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xbj (c:ℕ → ℝ) (z:ℝ) (j B:ℕ):ℝ:=
  xaq (xaa B) z *
    xbd c (Nat.primesLE (xac B)) z j*(B:ℝ)^(z - j)
theorem xds (E:Finset ℕ) (hE : ∀ p ∈ E,p.Prime)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) :
    0 ≤ xaq E z ∧ xaq E z ≤ 1:=by
  have hlocal (p:ℕ) (hp:p ∈ E):0 ≤ 1 - z/(p:ℝ) ∧ 1 - z/(p:ℝ) ≤ 1:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hE p hp).pos
    have hp1:(1:ℝ) ≤ p:=by exact_mod_cast (hE p hp).one_le
    have hdiv:z/(p:ℝ) ≤ 1:=(div_le_one hp0).mpr (hz1.trans hp1)
    constructor
    · linarith
    · linarith [div_nonneg hz hp0.le]
  exact ⟨prod_nonneg (fun p hp => (hlocal p hp).1),
    prod_le_one (fun p hp => (hlocal p hp).1) (fun p hp => (hlocal p hp).2)⟩
theorem xam (B:ℕ) : ∀ p ∈ xaa B,p.Prime:=by
  intro p hp
  exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
theorem xmH (c:ℕ → ℝ) {z:ℝ}
    (hc:c 0 = xaW z) (hz : |z| < 1) (P:ℕ) :
    xbd c (Nat.primesLE P) z 0 = xdR z P:=by
  rw [xmG c _ hz,hc]
  have hp:(Nat.primesLE P).filter Nat.Prime = Nat.primesLE P:=
    filter_true_of_mem (fun p hp => (Nat.mem_primesLE.mp hp).2)
  simp only [xdR,hp]
theorem xcW {B:ℕ} (hB:1 < B) :
    xay B*Real.log (xac B) = B:=by
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  have hlog:Real.log B ≠ 0:=(Real.log_pos hBreal).ne'
  simp only [xay,xac,Nat.cast_pow,Real.log_pow]
  norm_num
  field_simp
theorem xnk
    (hM:PublishedInputs.xae)
    (hMP:PublishedInputs.xbA)
    (c:ℕ → ℝ) {z:ℝ} (hc:c 0 = xaW z)
    (hz:0 < z) (hz1:z < 1) :
    Tendsto (fun B => xbj c z 0 B) atTop
      (𝓝 ((4:ℝ)^(-z) *
        (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z))):=by
  have hlead:=(xmN hMP hz hz1.le).comp xba
  have h:=(xfo hM hz.le hz1.le).mul hlead
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with B hB
  have hR:0 ≤ xay B:=(xcH hB).le
  have hlog:0 ≤ Real.log (xac B):=Real.log_natCast_nonneg _
  have hpow:(xay B)^z*(Real.log (xac B))^z = (B:ℝ)^z:=by
    rw [← Real.mul_rpow hR hlog,xcW hB]
  unfold xbj
  rw [Nat.cast_zero,sub_zero,
    xmH c hc (by rwa [abs_of_pos hz])]
  dsimp only [Function.comp_def]
  rw [mul_mul_mul_comm,hpow]
theorem xnj
    (hM:PublishedInputs.xae)
    (c:ℕ → ℝ) {z:ℝ} (hz:0 ≤ z) (hzhalf:z ≤ 1/2) (j:ℕ) :
    Tendsto (fun B => xbj c z (j+1) B) atTop (𝓝 0):=by
  obtain ⟨C,hC,hbound⟩:=xmE hM c hz hzhalf (j+1)
  let a:ℝ:=(j+1:ℕ) - z
  let r:ℝ:=Real.exp 1+(j+1:ℕ)
  have ha:0 < a:=by dsimp [a]; push_cast; linarith [Nat.cast_nonneg j (α:=ℝ)]
  have hlimit:=((xey r ha).const_mul
    (C*(1000:ℝ)^r)).comp tendsto_natCast_atTop_atTop
  simp only [mul_zero] at hlimit
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlimit
  have hP : ∀ᶠ B:ℕ in atTop,2 ≤ xac B:=
    xba.eventually (eventually_ge_atTop 2)
  have hlogP : ∀ᶠ B:ℕ in atTop,1 ≤ Real.log (xac B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xba)).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hP,hlogP,eventually_gt_atTop 1] with B hp hlog hB
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  have hB0:(0:ℝ) < B:=by linarith
  have hQ:=xds _ (xam B) hz (by linarith:z ≤ 1)
  have hb:=hbound (xac B) hp hlog
  rw [Real.norm_eq_abs,xbj,abs_mul,abs_mul,
    abs_of_nonneg hQ.1,abs_of_pos (Real.rpow_pos_of_pos hB0 _)]
  calc
    _ ≤ 1*(C*(Real.log (xac B))^(Real.exp 1+(j+1:ℕ))) *
        (B:ℝ)^(z - (j+1:ℕ)):=by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hQ.2 hb (abs_nonneg _) (by norm_num)) (Real.rpow_nonneg hB0.le _)
    _ = C*(1000:ℝ)^r*((Real.log B)^r/(B:ℝ)^a):=by
      have hcut:Real.log (xac B) = 1000*Real.log B:=by
        simp only [xac,Nat.cast_pow,Real.log_pow]; norm_num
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
noncomputable def xbI (c:ℕ → ℝ) (E:Finset ℕ)
    (z:ℝ) (H:ℕ) (L:ℝ):ℝ:=
  ∑ j ∈ range (H+1),xbd c E z j *
    (L^(z - 1 - j)+(z - 1 - j)*L^(z - 2 - j))
noncomputable def xcc (c:ℕ → ℝ) (z:ℝ) (H B:ℕ) (s:ℝ):ℝ:=
  (∑ j ∈ range (H+1),xbj c z j B*s^(z - 1 - j)) +
    ∑ j ∈ range (H+1),
      (xbj c z j B/B*(z - 1 - j))*s^(z - 2 - j)
theorem xnm (c:ℕ → ℝ) (z:ℝ) (H B:ℕ) {s:ℝ}
    (hB:0 < B) (hs:0 < s) :
    xcc c z H B s =
      B*xaq (xaa B) z *
        xbI c (Nat.primesLE (xac B)) z H (B*s):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  unfold xcc xbI
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold xbj
  have hfirst:(B:ℝ)^(z - j) = B*(B:ℝ)^(z - 1 - j):=by
    rw [show z - (j:ℝ) = 1+(z - 1 - j) by ring,Real.rpow_add hB0,Real.rpow_one]
  have hsecond:(B:ℝ)^(z - 1 - j) = B*(B:ℝ)^(z - 2 - j):=by
    rw [show z - 1 - (j:ℝ) = 1+(z - 2 - j) by ring,Real.rpow_add hB0,Real.rpow_one]
  rw [Real.mul_rpow hB0.le hs.le,Real.mul_rpow hB0.le hs.le,hfirst]
  have hBn:(B:ℝ) ≠ 0:=hB0.ne'
  field_simp
  rw [hsecond]
  ring
theorem xni {a δ c:ℝ} {u:ℕ → ℝ}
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
theorem xfF (S:Finset ℕ) (a c:ℕ → ℝ) (u:ℕ → ℕ → ℝ)
    {δ:ℝ} (hδ:0 < δ) (ha : ∀ j ∈ S,a j ≤ 0)
    (hu : ∀ j ∈ S,Tendsto (fun B => u B j) atTop (𝓝 (c j))) :
    TendstoUniformlyOn (fun B s => ∑ j ∈ S,u B j*s^a j)
      (fun s => ∑ j ∈ S,c j*s^a j) atTop (Set.Ici δ):=by
  induction S using Finset.induction_on with
  | empty =>
      simpa using (tendsto_const_nhds:Tendsto (fun _:ℕ => (0:ℝ)) atTop (𝓝 0)).tendstoUniformlyOn_const (Set.Ici δ)
  | @insert i S hi ih =>
      have hfirst:=xni (ha i (mem_insert_self i S)) hδ (hu i (mem_insert_self i S))
      have hrest:=ih (fun j hj => ha j (mem_insert_of_mem hj))
        (fun j hj => hu j (mem_insert_of_mem hj))
      convert! hfirst.add hrest using 1 <;> ext <;> simp [sum_insert hi]
theorem xno
    (hM:PublishedInputs.xae)
    (hMP:PublishedInputs.xbA)
    (c:ℕ → ℝ) {z δ:ℝ} (hc:c 0 = xaW z)
    (hz:0 < z) (hzhalf:z ≤ 1/2) (hδ:0 < δ) (H:ℕ) :
    TendstoUniformlyOn (fun B s => xcc c z H B s)
      (fun s => ((4:ℝ)^(-z) *
        (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z))*s^(z - 1))
      atTop (Set.Ici δ):=by
  let k:=(4:ℝ)^(-z)*(Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)
  let b:ℕ → ℝ:=fun j => if j = 0 then k else 0
  have hcoef (j:ℕ):Tendsto (fun B => xbj c z j B) atTop (𝓝 (b j)):=by
    cases j with
    | zero => exact xnk hM hMP c hc hz (by linarith)
    | succ j => simpa [b] using xnj hM c hz.le hzhalf j
  have hfirst:=xfF (range (H+1)) (fun j => z - 1 - j) b
    (fun B j => xbj c z j B) hδ
    (fun j _ => by linarith [Nat.cast_nonneg j (α:=ℝ)]) (fun j _ => hcoef j)
  have hsecond:=xfF (range (H+1)) (fun j => z - 2 - j) (fun _ => 0)
    (fun B j => xbj c z j B/B*(z - 1 - j)) hδ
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
noncomputable def xnl (c:ℕ → ℝ) (z:ℝ) (H B:ℕ) (s:ℝ):ℝ:=
  (∑ j ∈ range (H+1),(xbj c z j B*(z - 1 - j))*s^(z - 2 - j)) +
    ∑ j ∈ range (H+1),
      (xbj c z j B/B*(z - 1 - j)*(z - 2 - j))*s^(z - 3 - j)
theorem xkL (c:ℕ → ℝ) (z:ℝ) (H B:ℕ)
    {s:ℝ} (hs:0 < s) :
    HasDerivAt (xcc c z H B) (xnl c z H B s) s:=by
  have hfirst : ∀ j ∈ range (H+1),
      HasDerivAt (fun t => xbj c z j B*t^(z - 1 - j))
        ((xbj c z j B*(z - 1 - j))*s^(z - 2 - j)) s:=by
    intro j _
    convert! (Real.hasDerivAt_rpow_const (p:=z - 1 - j) (Or.inl hs.ne')).const_mul
      (xbj c z j B) using 1
    rw [show z - 1 - (j:ℝ) - 1 = z - 2 - j by ring]
    ring
  have hsecond : ∀ j ∈ range (H+1),
      HasDerivAt (fun t => (xbj c z j B/B*(z - 1 - j))*t^(z - 2 - j))
        ((xbj c z j B/B*(z - 1 - j)*(z - 2 - j))*s^(z - 3 - j)) s:=by
    intro j _
    convert! (Real.hasDerivAt_rpow_const (p:=z - 2 - j) (Or.inl hs.ne')).const_mul
      (xbj c z j B/B*(z - 1 - j)) using 1
    rw [show z - 2 - (j:ℝ) - 1 = z - 3 - j by ring]
    ring
  exact (HasDerivAt.fun_sum hfirst).add (HasDerivAt.fun_sum hsecond)
theorem xkK (c:ℕ → ℝ) (E:Finset ℕ) (z:ℝ) (H:ℕ)
    {Y:ℝ} (hY:1 < Y) :
    HasDerivAt (fun X => X * ∑ j ∈ range (H+1),
      xbd c E z j*(Real.log X)^(z - 1 - j))
      (xbI c E z H (Real.log Y)) Y:=by
  have hY0:0 < Y:=by linarith
  have hlog:0 < Real.log Y:=Real.log_pos hY
  have hterm : ∀ j ∈ range (H+1),
      HasDerivAt (fun X => X*(xbd c E z j*(Real.log X)^(z - 1 - j)))
        (xbd c E z j*((Real.log Y)^(z - 1 - j) +
          (z - 1 - j)*(Real.log Y)^(z - 2 - j))) Y:=by
    intro j _
    have hp:=(Real.hasDerivAt_rpow_const (p:=z - 1 - j) (Or.inl hlog.ne')).comp Y
      (Real.hasDerivAt_log hY0.ne')
    convert! (hasDerivAt_id Y).mul (hp.const_mul (xbd c E z j)) using 1
    · dsimp only [Function.comp_def,id_eq]
      rw [show z - 1 - (j:ℝ) - 1 = z - 2 - j by ring]
      field_simp
  convert! HasDerivAt.fun_sum hterm using 1
  · ext X
    rw [mul_sum]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory
open scoped Interval
noncomputable def xaJ (w:ℕ → ℝ) (t:ℝ):ℝ:=
  ∑ n ∈ Icc 0 ⌊t⌋₊,w n
theorem xom (w:ℕ → ℝ) {a b:ℝ}
    (ha:0 < a) (hab:a ≤ b) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,w n/(n:ℝ)) =
      xaJ w b/b - xaJ w a/a +
        ∫ t in a..b,xaJ w t/t^2:=by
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
      (fun t => -(xaJ w t/t^2)):=by
    funext t
    unfold xaJ
    ring
  rw [heq,intervalIntegral.integral_neg] at h
  simpa only [div_eq_mul_inv,mul_comm,xaJ,sub_neg_eq_add] using h
theorem xkp (w:ℕ → ℝ) {a b:ℝ}
    (ha:0 < a) (hab:a ≤ b) :
    IntervalIntegrable (fun t => xaJ w t/t^2) volume a b:=by
  have hcont:ContinuousOn (fun t:ℝ => (t^2)⁻¹) (Set.Icc a b):=by
    intro t ht
    have ht0:t ≠ 0:=ne_of_gt (ha.trans_le ht.1)
    exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 ht0)).continuousWithinAt
  have hi:=integrableOn_mul_sum_Icc (m:=0) w ha.le hcont.integrableOn_Icc
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  simpa only [xaJ,div_eq_mul_inv,mul_comm] using hi
theorem xla (w:ℕ → ℝ) (F:ℝ → ℝ) {a b ε:ℝ}
    (ha:0 < a) (hab:a ≤ b)
    (herr : ∀ t ∈ Set.Icc a b,|xaJ w t - F t| ≤ ε*t) :
    |∫ t in a..b,(xaJ w t - F t)/t^2| ≤ ε*Real.log (b/a):=by
  have hb:0 < b:=ha.trans_le hab
  have hmajor:IntervalIntegrable (fun t => ε/t) volume a b:=by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht0:t ≠ 0:=ne_of_gt (ha.trans_le (Set.uIcc_of_le hab ▸ ht).1)
    fun_prop
  have h:=intervalIntegral.norm_integral_le_of_norm_le hab
    (f:=fun t => (xaJ w t - F t)/t^2)
    (g:=fun t => ε/t) (Filter.Eventually.of_forall (fun t ht => ?_)) hmajor
  · simpa only [Real.norm_eq_abs,div_eq_mul_inv,intervalIntegral.integral_const_mul,
      integral_inv_of_pos ha hb] using h
  have ht0:0 < t:=ha.trans_le ht.1.le
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos ht0)]
  calc
    _ ≤ ε*t/t^2:=div_le_div_of_nonneg_right (herr t ⟨ht.1.le,ht.2⟩) (sq_nonneg t)
    _ = ε/t:=by field_simp
theorem xkH (w:ℕ → ℝ) (F:ℝ → ℝ) {a b ε:ℝ}
    (ha:0 < a) (hab:a ≤ b) (hF:ContinuousOn F (Set.Icc a b))
    (herr : ∀ t ∈ Set.Icc a b,|xaJ w t - F t| ≤ ε*t) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,w n/(n:ℝ)) -
      (F b/b - F a/a + ∫ t in a..b,F t/t^2)| ≤
        ε*(2+Real.log (b/a)):=by
  have hb:0 < b:=ha.trans_le hab
  have hFi:IntervalIntegrable (fun t => F t/t^2) volume a b:=by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hF.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero 2 (ne_of_gt (ha.trans_le ht.1)))
  have hGi:=xkp w ha hab
  have hint:(∫ t in a..b,xaJ w t/t^2) -
      (∫ t in a..b,F t/t^2) =
      ∫ t in a..b,(xaJ w t - F t)/t^2:=by
    rw [← intervalIntegral.integral_sub hGi hFi]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have hbound (t:ℝ) (ht:t ∈ Set.Icc a b) :
      |(xaJ w t - F t)/t| ≤ ε:=by
    have ht0:0 < t:=ha.trans_le ht.1
    rw [abs_div,abs_of_pos ht0]
    exact (div_le_iff₀ ht0).mpr (herr t ht)
  rw [xom w ha hab]
  have heq:xaJ w b/b - xaJ w a/a +
      (∫ t in a..b,xaJ w t/t^2) -
      (F b/b - F a/a + ∫ t in a..b,F t/t^2) =
      ((xaJ w b - F b)/b - (xaJ w a - F a)/a) +
        ((∫ t in a..b,xaJ w t/t^2) -
          (∫ t in a..b,F t/t^2)):=by ring
  rw [heq,hint]
  calc
    _ ≤ |(xaJ w b - F b)/b| + |(xaJ w a - F a)/a| +
        |∫ t in a..b,(xaJ w t - F t)/t^2|:=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (le_refl _))
    _ ≤ ε+ε+ε*Real.log (b/a):=
      add_le_add (add_le_add (hbound b ⟨hab,le_rfl⟩) (hbound a ⟨le_rfl,hab⟩))
        (xla w F ha hab herr)
    _ = _:=by ring
theorem xkI (F M:ℝ → ℝ) {a b:ℝ}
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
noncomputable def xcp (c:ℕ → ℝ) (z:ℝ) (H:ℕ) (L:ℝ):ℝ:=
  ∑ j ∈ range (H+1),c j*L^(z - 1 - j)
noncomputable def xbx (E:Finset ℕ) (z Y:ℝ):ℝ:=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊,xaz E z n
theorem xnZ {Y:ℝ} {V:ℕ}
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
theorem xmU (E:Finset ℕ) (z Y:ℝ)
    (V:ℕ) (hV:V ≤ ⌊Y⌋₊) :
    xbx E z Y =
      (∑ v ∈ Ioc 0 V,xak E z v*xcC z (Y/v)) +
        xco E z ⌊Y⌋₊ V:=by
  unfold xbx
  rw [xmY,
    ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le V) hV,sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  congr 1
  apply sum_congr rfl
  intro v _
  simp only [xcC,Nat.floor_div_natCast]
theorem xnN (E:Finset ℕ) (c:ℕ → ℝ)
    (z Y:ℝ) (H V:ℕ) {C:ℝ} (hC:0 ≤ C) (hY:1 < Y)
    (hz:z ≤ 1)
    (hSD : ∀ X:ℝ,3 ≤ X →
      |xcC z X - X*xcp c z H (Real.log X)| ≤
        C*X*(Real.log X)^(z - 2 - H))
    (hsize : ∀ v ∈ Ioc 0 V,3 ≤ Y/(v:ℝ))
    (hlog : ∀ v ∈ Ioc 0 V,Real.log Y/2 ≤ Real.log (Y/(v:ℝ))) :
    |(∑ v ∈ Ioc 0 V,xak E z v*xcC z (Y/v)) -
      Y * ∑ v ∈ Ioc 0 V,xak E z v/(v:ℝ) *
        xcp c z H (Real.log (Y/v))| ≤
      C*Y*(Real.log Y/2)^(z - 2 - H) *
        ∑ v ∈ Ioc 0 V,|xak E z v| / (v:ℝ):=by
  have hlogpos:0 < Real.log Y/2:=div_pos (Real.log_pos hY) (by norm_num)
  have hexp:z - 2 - (H:ℝ) ≤ 0:=by linarith [Nat.cast_nonneg H (α:=ℝ)]
  have heq:(∑ v ∈ Ioc 0 V,xak E z v*xcC z (Y/v)) -
      Y * ∑ v ∈ Ioc 0 V,xak E z v/(v:ℝ) *
        xcp c z H (Real.log (Y/v)) =
      ∑ v ∈ Ioc 0 V,xak E z v *
        (xcC z (Y/v) -
          (Y/v)*xcp c z H (Real.log (Y/v))):=by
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
    _ ≤ |xak E z v| *
        (C*(Y/v)*(Real.log (Y/v))^(z - 2 - H)):=
      mul_le_mul_of_nonneg_left (hSD _ (hsize v hv)) (abs_nonneg _)
    _ ≤ |xak E z v| *
        (C*(Y/v)*(Real.log Y/2)^(z - 2 - H)):=by
      gcongr
    _ = _:=by ring
theorem xmO
    (hSD:PublishedInputs.xbe) {z:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) :
    ∃ c:ℕ → ℝ,c 0 = xaW z ∧ 0 < c 0 ∧
      ∀ H:ℕ,∃ C:ℝ,0 ≤ C ∧ ∀ (E:Finset ℕ) (Y:ℝ) (V:ℕ),
        1 < Y → V ≤ ⌊Y⌋₊ →
        (∀ v ∈ Ioc 0 V,3 ≤ Y/(v:ℝ)) →
        (∀ v ∈ Ioc 0 V,Real.log Y/2 ≤ Real.log (Y/(v:ℝ))) →
        |xbx E z Y -
          Y * ∑ v ∈ Ioc 0 V,xak E z v/(v:ℝ) *
            xcp c z H (Real.log (Y/v))| ≤
          C*Y*(Real.log Y/2)^(z - 2 - H) *
            (∑ v ∈ Ioc 0 V,|xak E z v| / (v:ℝ)) +
              |xco E z ⌊Y⌋₊ V|:=by
  obtain ⟨c,hc0,hcpos,horders⟩:=hSD z hz
  refine ⟨c,hc0,hcpos,fun H => ?_⟩
  obtain ⟨C,hC,hbound⟩:=horders H
  refine ⟨C,hC,fun E Y V hY hV hsize hlog => ?_⟩
  have hz1:z ≤ 1:=by rcases hz with rfl | rfl <;> norm_num
  have hsmall:=xnN E c z Y H V hC hY hz1 hbound hsize hlog
  rw [xmU E z Y V hV]
  calc
    _ = |((∑ v ∈ Ioc 0 V,xak E z v*xcC z (Y/v)) -
        Y * ∑ v ∈ Ioc 0 V,xak E z v/(v:ℝ) *
          xcp c z H (Real.log (Y/v))) +
            xco E z ⌊Y⌋₊ V|:=by congr 1; ring
    _ ≤ _:=(abs_add_le _ _).trans (add_le_add hsmall (le_refl _))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xlo (k:ℕ) {v V ε:ℝ}
    (hv:1 ≤ v) (hV:0 < V) (hVv:V ≤ v) (hε:0 < ε) :
    (Real.log v)^k ≤
      ((k.factorial:ℝ)/(ε/2)^k/V^(ε/2))*v^ε:=by
  have hhalf:0 < ε/2:=by positivity
  have hv0:0 < v:=lt_of_lt_of_le zero_lt_one hv
  have hcut:=Real.rpow_le_rpow hV.le hVv hhalf.le
  have hlog:=xfO k hv hhalf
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
theorem xjN (E:Finset ℕ) (z:ℝ) (k:ℕ)
    {n:ℕ} {V ε:ℝ} (hV:0 < V) (hn:V ≤ n) (hε:0 < ε) :
    ‖xbv E z k n‖ ≤
      ((k.factorial:ℝ)/(ε/2)^k/V^(ε/2)) *
        (|xak E z n| / (n:ℝ)^(1 - ε)):=by
  have hn0:(0:ℝ) < n:=hV.trans_le hn
  have hnNat:0 < n:=by exact_mod_cast hn0
  have hn1:(1:ℝ) ≤ n:=by exact_mod_cast hnNat
  rw [xen]
  calc
    _ ≤ (|xak E z n| / (n:ℝ)) *
        (((k.factorial:ℝ)/(ε/2)^k/V^(ε/2))*(n:ℝ)^ε):=
      mul_le_mul_of_nonneg_left (xlo k hn1 hV hn hε) (by positivity)
    _ = _:=by
      rw [Real.rpow_sub hn0,Real.rpow_one]
      field_simp
theorem xjL
    (hM:PublishedInputs.xae) :
    ∃ A:ℝ,0 < A ∧ ∀ (P V:ℕ) (z:ℝ) (k:ℕ),
      2 ≤ P → 1 ≤ Real.log P → 0 < V → 0 ≤ z → z ≤ 1/2 →
      |xbp (Nat.primesLE P) z k -
        ∑ n ∈ range (V+1),xbv (Nat.primesLE P) z k n| ≤
          ((k.factorial:ℝ)/((1/Real.log P)/2)^k /
            (V:ℝ)^((1/Real.log P)/2)) *
              (A*(Real.log P)^(Real.exp 1)):=by
  obtain ⟨A,hA,hbound⟩:=xeQ hM
  refine ⟨A,hA,fun P V z k hP hlog hV hz hzhalf => ?_⟩
  let E:=Nat.primesLE P
  let ε:=1/Real.log (P:ℝ)
  let D:=(k.factorial:ℝ)/(ε/2)^k/(V:ℝ)^(ε/2)
  let f:=xbv E z k
  let g:=fun n:ℕ => |xak E z n| / (n:ℝ)^(1 - ε)
  have hε:0 < ε:=by dsimp [ε]; positivity
  have hε1:ε ≤ 1:=by
    dsimp [ε]
    exact (div_le_one (by linarith)).mpr hlog
  have hVreal:(0:ℝ) < V:=by exact_mod_cast hV
  have hD:0 ≤ D:=by dsimp [D]; positivity
  have hg:Summable g:=
    (xeO E hz (by linarith) (by linarith:0 ≤ 1 - ε)).summable
  have hf:=xfC E hz (by linarith) k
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
    exact xjN E z k hVreal (by exact_mod_cast hnV.le) hε
  have htotal:(∑' n,g n) ≤ A*(Real.log P)^(Real.exp 1):=by
    apply hg.tsum_le_of_sum_le
    intro S
    exact hbound P S z hP hlog hz hzhalf
  have hsplit:=hf.of_norm.sum_add_tsum_subtype_compl (range (V+1))
  have heq:xbp E z k - ∑ n ∈ range (V+1),f n =
      ∑' n : {n // n ∉ range (V+1)},f n:=by
    change (∑' n,f n) - _ = _
    linarith [hsplit]
  change |xbp E z k - ∑ n ∈ range (V+1),f n| ≤ D*_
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
noncomputable def xcQ (E:Finset ℕ) (z:ℝ) (V k:ℕ):ℝ:=
  ∑ v ∈ Ioc 0 V,xbv E z k v
theorem xoy (E:Finset ℕ) (z:ℝ) (V k:ℕ) :
    xcQ E z V k = ∑ v ∈ range (V+1),xbv E z k v:=by
  have hset:insert 0 (Ioc 0 V) = range (V+1):=by
    ext n
    simp only [mem_insert,mem_Ioc,mem_range]
    omega
  rw [← hset,sum_insert (by simp)]
  simp [xcQ,xbv]
theorem xjO (E:Finset ℕ) (z a L:ℝ) (V H:ℕ) :
    (∑ k ∈ range (H+1),xaA a k*xcQ E z V k*L^(a - k)) =
      ∑ v ∈ Ioc 0 V,xak E z v/(v:ℝ) *
        ∑ k ∈ range (H+1),xaA a k*(Real.log v)^k*L^(a - k):=by
  unfold xcQ xbv
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro k _
  ring
theorem xjP
    (hM:PublishedInputs.xae) :
    ∃ A:ℝ,0 < A ∧ ∀ (z a:ℝ) (H:ℕ),0 ≤ z → z ≤ 1/2 →
      ∃ C:ℝ,0 ≤ C ∧ ∀ (P V:ℕ) (L:ℝ),
        2 ≤ P → 1 ≤ Real.log P → 0 < V → 0 < L →
        (∀ v ∈ Ioc 0 V,Real.log v ≤ L/2) →
        |(∑ v ∈ Ioc 0 V,xak (Nat.primesLE P) z v/(v:ℝ) *
            (L - Real.log v)^a) -
          ∑ k ∈ range (H+1),xaA a k *
            xbp (Nat.primesLE P) z k*L^(a - k)| ≤
          C*L^(a - (H+1))*(Real.log P)^(Real.exp 1+(H+1:ℕ)) +
            A*(Real.log P)^(Real.exp 1) *
              ∑ k ∈ range (H+1),|xaA a k| * L^(a - k) *
                ((k.factorial:ℝ)/((1/Real.log P)/2)^k /
                  (V:ℝ)^((1/Real.log P)/2)):=by
  obtain ⟨A,hA,htail⟩:=xjL hM
  obtain ⟨B,hB,hmom⟩:=xeP hM
  refine ⟨A,hA,fun z a H hz hzhalf => ?_⟩
  obtain ⟨C₀,hC₀,hunit⟩:=xnh a H
  refine ⟨C₀*B*((H+1).factorial:ℝ),by positivity,
    fun P V L hP hlog hV hL hsmall => ?_⟩
  let E:=Nat.primesLE P
  let T:=∑ k ∈ range (H+1),xaA a k*xcQ E z V k*L^(a - k)
  let F:=∑ k ∈ range (H+1),xaA a k*xbp E z k*L^(a - k)
  have hfirst : |(∑ v ∈ Ioc 0 V,xak E z v/(v:ℝ) *
      (L - Real.log v)^a) - T| ≤
      C₀*L^(a - (H+1)) *
        ∑ v ∈ Ioc 0 V,|xak E z v| / (v:ℝ)*(Real.log v)^(H+1):=by
    dsimp only [T]
    rw [xjO,← sum_sub_distrib,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro v hv
    have hv0:(0:ℝ) < v:=by exact_mod_cast (mem_Ioc.mp hv).1
    rw [← mul_sub,abs_mul,abs_div,abs_of_pos hv0]
    exact (mul_le_mul_of_nonneg_left
      (hunit L (Real.log v) hL (Real.log_natCast_nonneg v) (hsmall v hv))
        (by positivity)).trans_eq (by ring)
  have hfirst' : |(∑ v ∈ Ioc 0 V,xak E z v/(v:ℝ) *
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
      ∑ k ∈ range (H+1),|xaA a k| * L^(a - k) *
        ((k.factorial:ℝ)/((1/Real.log P)/2)^k /
          (V:ℝ)^((1/Real.log P)/2)):=by
    dsimp [T,F]
    rw [← sum_sub_distrib,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k _
    have hk:=htail P V z k hP hlog hV hz hzhalf
    rw [← xoy,abs_sub_comm] at hk
    have heq:xaA a k*xcQ E z V k*L^(a - k) -
        xaA a k*xbp E z k*L^(a - k) =
        (xaA a k*L^(a - k)) *
          (xcQ E z V k - xbp E z k):=by ring
    rw [heq,abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hL _)]
    exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans_eq (by ring)
  have heq:(∑ v ∈ Ioc 0 V,xak E z v/(v:ℝ) *
      (L - Real.log v)^a) - F =
      ((∑ v ∈ Ioc 0 V,xak E z v/(v:ℝ)*(L - Real.log v)^a) - T) +
        (T - F):=by ring
  change |(∑ v ∈ Ioc 0 V,xak E z v/(v:ℝ)*(L - Real.log v)^a) - F| ≤ _
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add hfirst' hsecond)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xdb (A C a:ℝ) (H P V:ℕ) (L:ℝ):ℝ:=
  C*L^(a - (H+1))*(Real.log P)^(Real.exp 1+(H+1:ℕ)) +
    A*(Real.log P)^(Real.exp 1) *
      ∑ k ∈ range (H+1),|xaA a k| * L^(a - k) *
        ((k.factorial:ℝ)/((1/Real.log P)/2)^k /
          (V:ℝ)^((1/Real.log P)/2))
theorem xlO {A C a L:ℝ} {H P V:ℕ}
    (hA:0 ≤ A) (ha:a ≤ 0) (hL:1 ≤ L)
    (hlog:1 ≤ Real.log P) (hV:0 < V) :
    xdb A C a H P V L ≤
      C*L^(a - (H+1))*(Real.log P)^(Real.exp 1+(H+1:ℕ)) +
        A*(∑ k ∈ range (H+1),|xaA a k| * (k.factorial:ℝ)*2^k) *
          (Real.log P)^(Real.exp 1+H)/(V:ℝ)^((1/Real.log P)/2):=by
  have hL0:0 < L:=by linarith
  have hlog0:0 < Real.log P:=by linarith
  have hV0:(0:ℝ) < V:=by exact_mod_cast hV
  have hVpow:0 < (V:ℝ)^((1/Real.log P)/2):=Real.rpow_pos_of_pos hV0 _
  have hsum:(∑ k ∈ range (H+1),|xaA a k| * L^(a - k) *
      ((k.factorial:ℝ)/((1/Real.log P)/2)^k /
        (V:ℝ)^((1/Real.log P)/2))) ≤
      (∑ k ∈ range (H+1),|xaA a k| * (k.factorial:ℝ)*2^k) *
        (Real.log P)^H/(V:ℝ)^((1/Real.log P)/2):=by
    rw [sum_mul,sum_div]
    apply sum_le_sum
    intro k hk
    have hkH:k ≤ H:=by simpa only [mem_range,Nat.lt_succ_iff] using hk
    have hpow:(Real.log P)^k ≤ (Real.log P)^H:=pow_le_pow_right₀ hlog hkH
    have hunit:L^(a - k) ≤ 1:=
      Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith [Nat.cast_nonneg k (α:=ℝ)])
    have hc:0 ≤ |xaA a k| * (k.factorial:ℝ)*2^k:=by positivity
    calc
      _ = (|xaA a k| * (k.factorial:ℝ)*2^k) *
          ((Real.log P)^k*L^(a - k))/(V:ℝ)^((1/Real.log P)/2):=by
        simp only [div_pow,one_pow]
        field_simp
      _ ≤ _:=by
        apply div_le_div_of_nonneg_right _ hVpow.le
        apply mul_le_mul_of_nonneg_left _ hc
        simpa using mul_le_mul hpow hunit (Real.rpow_nonneg hL0.le _) (by positivity:(0:ℝ) ≤ (Real.log P)^H)
  unfold xdb
  refine add_le_add (le_refl _) ?_
  calc
    _ ≤ A*(Real.log P)^(Real.exp 1) *
        ((∑ k ∈ range (H+1),|xaA a k| * (k.factorial:ℝ)*2^k) *
          (Real.log P)^H/(V:ℝ)^((1/Real.log P)/2)):=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hA (Real.rpow_nonneg hlog0.le _))
    _ = _:=by
      rw [Real.rpow_add hlog0,Real.rpow_natCast]
      ring
theorem xjQ (c:ℕ → ℝ) (E:Finset ℕ)
    (z Y:ℝ) (H V:ℕ) (hY:0 < Y) :
    (∑ v ∈ Ioc 0 V,xak E z v/(v:ℝ) *
      xcp c z H (Real.log (Y/v))) =
      ∑ j ∈ range (H+1),c j * ∑ v ∈ Ioc 0 V,
        xak E z v/(v:ℝ)*(Real.log Y - Real.log v)^(z - 1 - j):=by
  unfold xcp
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro v hv
  have hv0:(0:ℝ) < v:=by exact_mod_cast (mem_Ioc.mp hv).1
  rw [Real.log_div hY.ne' hv0.ne']
  ring
theorem xls
    (hSD:PublishedInputs.xbe)
    (hM:PublishedInputs.xae) {z:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) :
    ∃ c:ℕ → ℝ,c 0 = xaW z ∧ 0 < c 0 ∧
      ∃ A:ℝ,0 < A ∧ ∀ H:ℕ,∃ Csd:ℝ,∃ C:ℕ → ℝ,
        0 ≤ Csd ∧ (∀ j,0 ≤ C j) ∧ ∀ (P V:ℕ) (Y:ℝ),
          2 ≤ P → 1 ≤ Real.log P → 0 < V → 9 ≤ Y → (V:ℝ)^2 ≤ Y →
          |xbx (Nat.primesLE P) z Y -
            Y * ∑ ν ∈ range (H+1),xbd c (Nat.primesLE P) z ν *
              (Real.log Y)^(z - 1 - ν)| ≤
            Csd*Y*(Real.log Y/2)^(z - 2 - H) *
              (∑ v ∈ Ioc 0 V,|xak (Nat.primesLE P) z v| / (v:ℝ)) +
              |xco (Nat.primesLE P) z ⌊Y⌋₊ V| +
              Y * ∑ j ∈ range (H+1),|c j| *
                xdb A (C j) (z - 1 - j) (H - j) P V (Real.log Y):=by
  obtain ⟨c,hc0,hcpos,hclassical⟩:=xmO hSD hz
  obtain ⟨A,hA,hexp⟩:=xjP hM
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
  obtain ⟨hVfloor,hcut⟩:=xnZ hY hV2
  have hsmall : ∀ v ∈ Ioc 0 V,Real.log v ≤ Real.log Y/2:=by
    intro v hv
    have hv0:(0:ℝ) < v:=by exact_mod_cast (mem_Ioc.mp hv).1
    have hh:=(hcut v hv).2
    rw [Real.log_div hY0.ne' hv0.ne'] at hh
    linarith
  let W:=∑ v ∈ Ioc 0 V,xak (Nat.primesLE P) z v/(v:ℝ) *
    xcp c z H (Real.log (Y/v))
  let Q:=∑ ν ∈ range (H+1),xbd c (Nat.primesLE P) z ν *
    (Real.log Y)^(z - 1 - ν)
  have hfirst:=hraw (Nat.primesLE P) Y V hY1 hVfloor
    (fun v hv => (hcut v hv).1) (fun v hv => (hcut v hv).2)
  have hsecond : |W - Q| ≤ ∑ j ∈ range (H+1),|c j| *
      xdb A (C j) (z - 1 - j) (H - j) P V (Real.log Y):=by
    dsimp [W,Q]
    rw [xjQ c _ z Y H V hY0,
      xmF,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j hj
    rw [← mul_sub,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact hpower j P V (Real.log Y) hP hlogP hV hL hsmall
  have heq:xbx (Nat.primesLE P) z Y - Y*Q =
      (xbx (Nat.primesLE P) z Y - Y*W)+Y*(W - Q):=by ring
  change |xbx (Nat.primesLE P) z Y - Y*Q| ≤ _
  rw [heq]
  calc
    _ ≤ |xbx (Nat.primesLE P) z Y - Y*W| + |Y*(W - Q)|:=
      abs_add_le _ _
    _ = |xbx (Nat.primesLE P) z Y - Y*W| + Y * |W - Q|:=by
      rw [abs_mul,abs_of_pos hY0]
    _ ≤ _:=add_le_add hfirst (mul_le_mul_of_nonneg_left hsecond hY0.le)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xdN (a:ℝ) (H:ℕ):ℝ:=
  ∑ k ∈ range (H+1),|xaA a k| * (k.factorial:ℝ)*2^k
theorem xfS (a:ℝ) (H:ℕ) :
    0 ≤ xdN a H:=sum_nonneg (fun _ _ => by positivity)
theorem xlP {A C z L:ℝ} {H j P V:ℕ}
    (hA:0 ≤ A) (hC:0 ≤ C) (hz:z ≤ 1) (hj:j ≤ H)
    (hL:1 ≤ L) (hlog:1 ≤ Real.log P) (hV:0 < V) :
    xdb A C (z - 1 - j) (H - j) P V L ≤
      C*L^(z - 2 - H)*(Real.log P)^(Real.exp 1+(H+1:ℕ)) +
        A*xdN (z - 1 - j) (H - j) *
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
  have h:=xlO (C:=C) (H:=H - j) hA (by linarith:z - 1 - j ≤ 0) hL hlog hV
  rw [hexp] at h
  refine h.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left hpow1 (by positivity)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hpow2
      (mul_nonneg hA (xfS _ _))
theorem xlu
    (hSD:PublishedInputs.xbe)
    (hM:PublishedInputs.xae) {z:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) :
    ∃ c:ℕ → ℝ,c 0 = xaW z ∧ 0 < c 0 ∧
      ∀ H:ℕ,∃ K:ℝ,0 ≤ K ∧ ∀ (P V:ℕ) (Y:ℝ),
        2 ≤ P → 1 ≤ Real.log P → 0 < V → 9 ≤ Y → 1 ≤ Real.log Y →
        (V:ℝ)^2 ≤ Y →
        |xbx (Nat.primesLE P) z Y -
          Y * ∑ ν ∈ range (H+1),xbd c (Nat.primesLE P) z ν *
            (Real.log Y)^(z - 1 - ν)| ≤
          Y*K*((Real.log Y)^(z - 2 - H) *
            (Real.log P)^(Real.exp 1+(H+1:ℕ)) +
            (Real.log P)^(Real.exp 1+H)/(V:ℝ)^((1/Real.log P)/2)):=by
  obtain ⟨c,hc0,hcpos,A,hA,hraw⟩:=xls hSD hM hz
  obtain ⟨M,hMpos,hmom⟩:=xeP hM
  obtain ⟨T,hTpos,htail⟩:=xmK hM
  have hz0:0 ≤ z:=by rcases hz with rfl | rfl <;> norm_num
  have hzhalf:z ≤ 1/2:=by rcases hz with rfl | rfl <;> norm_num
  refine ⟨c,hc0,hcpos,fun H => ?_⟩
  obtain ⟨Csd,C,hCsd,hC,hbound⟩:=hraw H
  let E:=Csd*M*(2:ℝ)^(-(z - 2 - H))
  let F:=∑ j ∈ range (H+1),|c j| * C j
  let G:=∑ j ∈ range (H+1),|c j| * A*xdN (z - 1 - j) (H - j)
  have hE:0 ≤ E:=by dsimp [E]; positivity
  have hF:0 ≤ F:=sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (hC j))
  have hG:0 ≤ G:=sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) hA.le) (xfS _ _))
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
      (∑ v ∈ Ioc 0 V,|xak (Nat.primesLE P) z v| / (v:ℝ)) ≤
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
  have htail' : |xco (Nat.primesLE P) z ⌊Y⌋₊ V| ≤ Y*T*W:=by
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
      xdb A (C j) (z - 1 - j) (H - j) P V L) ≤ F*U+G*W:=by
    calc
      _ ≤ ∑ j ∈ range (H+1),|c j| * (C j*U +
          A*xdN (z - 1 - j) (H - j)*W):=by
        apply sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hjH:j ≤ H:=by simpa only [mem_range,Nat.lt_succ_iff] using hj
        simpa only [U,W,mul_div_assoc,mul_assoc] using
          xlP hA.le (hC j) (by linarith:z ≤ 1) hjH hLY hlog hV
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
theorem xnb {a K C:ℝ}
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
noncomputable def xbR (Y:ℝ):ℕ:=⌊Real.exp (Real.log Y/2)⌋₊
theorem xgr {Y:ℝ} (hY:0 < Y) (hL:16 ≤ Real.log Y) :
    0 < xbR Y ∧ (xbR Y:ℝ)^2 ≤ Y ∧
      Real.log Y/4 ≤ Real.log (xbR Y):=by
  let t:=Real.exp (Real.log Y/2)
  have ht0:0 < t:=Real.exp_pos _
  have ht2:2 ≤ t:=by
    have h:=Real.add_one_le_exp (Real.log Y/2)
    dsimp [t]
    linarith
  have ht1:1 ≤ t:=by linarith
  have hV:0 < xbR Y:=Nat.floor_pos.mpr ht1
  have hVle:(xbR Y:ℝ) ≤ t:=Nat.floor_le ht0.le
  have hVhalf:t/2 ≤ (xbR Y:ℝ):=by
    have h:=Nat.lt_floor_add_one t
    change t < (xbR Y:ℝ)+1 at h
    linarith
  refine ⟨hV,?_,?_⟩
  · have heq:t^2 = Y:=by
      dsimp [t]
      rw [sq,← Real.exp_add,add_halves,Real.exp_log hY]
    have hV0:(0:ℝ) ≤ xbR Y:=Nat.cast_nonneg _
    nlinarith
  · have h:=Real.log_le_log (div_pos ht0 (by norm_num)) hVhalf
    rw [Real.log_div ht0.ne' (by norm_num:(2:ℝ) ≠ 0),Real.log_exp] at h
    have hlog2:=Real.log_two_lt_d9
    linarith
theorem xmZ {Y:ℝ} {P:ℕ}
    (hY:0 < Y) (hL:16 ≤ Real.log Y) (hP:0 < Real.log P) :
    1/(xbR Y:ℝ)^((1/Real.log P)/2) ≤
      Real.exp (-(Real.log Y/(8*Real.log P))):=by
  obtain ⟨hV,_,hlogV⟩:=xgr hY hL
  have hV0:(0:ℝ) < xbR Y:=by exact_mod_cast hV
  rw [Real.rpow_def_of_pos hV0,one_div,← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have h:=mul_le_mul_of_nonneg_right hlogV
    (show 0 ≤ (1/Real.log P)/2 by positivity)
  have heq:(Real.log Y/4)*((1/Real.log P)/2) =
      Real.log Y/(8*Real.log P):=by ring
  rw [heq] at h
  linarith
theorem xlt
    (hSD:PublishedInputs.xbe)
    (hM:PublishedInputs.xae) {z:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) :
    ∃ c:ℕ → ℝ,c 0 = xaW z ∧ 0 < c 0 ∧
      ∀ H:ℕ,∃ K:ℝ,0 ≤ K ∧ ∀ (P:ℕ) (Y:ℝ),
        2 ≤ P → 1 ≤ Real.log P → 9 ≤ Y → 16 ≤ Real.log Y →
        |xbx (Nat.primesLE P) z Y -
          Y * ∑ ν ∈ range (H+1),xbd c (Nat.primesLE P) z ν *
            (Real.log Y)^(z - 1 - ν)| ≤
          Y*K*((Real.log Y)^(z - 2 - H) *
            (Real.log P)^(Real.exp 1+(H+1:ℕ)) +
            (Real.log P)^(Real.exp 1+H) *
              Real.exp (-(Real.log Y/(8*Real.log P)))):=by
  obtain ⟨c,hc0,hcpos,horders⟩:=xlu hSD hM hz
  refine ⟨c,hc0,hcpos,fun H => ?_⟩
  obtain ⟨K,hK,hbound⟩:=horders H
  refine ⟨K,hK,fun P Y hP hlog hY hL => ?_⟩
  have hY0:0 < Y:=by linarith
  obtain ⟨hV,hV2,_⟩:=xgr hY0 hL
  refine (hbound P (xbR Y) Y hP hlog hV hY (by linarith) hV2).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hY0.le hK)
  apply add_le_add (le_refl _)
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (xmZ hY0 hL (by linarith))
    (Real.rpow_nonneg (by linarith) _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xcM (z:ℝ) (H:ℕ) (B:ℝ):ℝ:=
  (B^(89/100:ℝ))^(z - 2 - H) *
      (1000*Real.log B)^(Real.exp 1+(H+1:ℕ)) +
    (1000*Real.log B)^(Real.exp 1+H) *
      Real.exp (-(B^(89/100:ℝ)/(8000*Real.log B)))
theorem xmL {z D:ℝ} {H:ℕ}
    (hH:D+(89/100:ℝ)*(z - 2 - H) < 0) :
    Tendsto (fun B:ℝ => B^D*xcM z H B) atTop (𝓝 0):=by
  let a:ℝ:=D+(89/100:ℝ)*(z - 2 - H)
  let C:ℝ:=Real.exp 1+(H+1:ℕ)
  have ha:0 < -a:=by dsimp [a]; linarith
  have hfirst:=(xey C ha).const_mul ((1000:ℝ)^C)
  have hsecond:=(xnb (by norm_num:(0:ℝ) < 89/100)
    (by norm_num:(0:ℝ) < 8000)
    (by positivity:0 ≤ Real.exp 1+H) D).const_mul
      ((1000:ℝ)^(Real.exp 1+H))
  have hsum:=hfirst.add hsecond
  simp only [mul_zero,add_zero] at hsum
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with B hB
  have hB0:0 < B:=by linarith
  have hlog:0 ≤ Real.log B:=(Real.log_pos hB).le
  dsimp [xcM,a,C]
  rw [Real.mul_rpow (by norm_num:(0:ℝ) ≤ 1000) hlog,
    Real.mul_rpow (by norm_num:(0:ℝ) ≤ 1000) hlog,
    Real.rpow_neg hB0.le,div_inv_eq_mul,← Real.rpow_mul hB0.le]
  rw [mul_add,← mul_assoc (B^D),← Real.rpow_add hB0]
  congr 1 <;> ring
theorem xna {z Y:ℝ} {B H:ℕ}
    (hB:1 < B) (hz:z ≤ 1) (hY:(B:ℝ)^(89/100:ℝ) ≤ Real.log Y) :
    (Real.log Y)^(z - 2 - H) *
        (Real.log (xac B))^(Real.exp 1+(H+1:ℕ)) +
      (Real.log (xac B))^(Real.exp 1+H) *
        Real.exp (-(Real.log Y/(8*Real.log (xac B)))) ≤
      xcM z H B:=by
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  have hB0:(0:ℝ) < B:=by linarith
  have hlog:0 < Real.log B:=Real.log_pos hBreal
  have hcut:Real.log (xac B) = 1000*Real.log B:=by
    simp only [xac,Nat.cast_pow,Real.log_pow]
    norm_num
  have hexp:z - 2 - (H:ℝ) ≤ 0:=by linarith [Nat.cast_nonneg H (α:=ℝ)]
  have hpow:=Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hB0 _) hY hexp
  rw [hcut]
  unfold xcM
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by positivity) _)
  · apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
    apply Real.exp_le_exp.mpr
    have hdiv:=div_le_div_of_nonneg_right hY (by positivity:0 ≤ 8000*Real.log B)
    convert! neg_le_neg hdiv using 1
    congr 1
    ring
theorem xlr
    (hSD:PublishedInputs.xbe)
    (hM:PublishedInputs.xae) {z:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) (D:ℝ) :
    ∃ c:ℕ → ℝ,c 0 = xaW z ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K:ℝ,0 ≤ K ∧ ∀ᶠ B:ℕ in atTop,∀ Y:ℝ,
        (B:ℝ)^(89/100:ℝ) ≤ Real.log Y → 9 ≤ Y →
        |xbx (Nat.primesLE (xac B)) z Y -
          Y * ∑ ν ∈ range (H+1),
            xbd c (Nat.primesLE (xac B)) z ν *
              (Real.log Y)^(z - 1 - ν)| ≤ K*Y*(B:ℝ)^(-D):=by
  obtain ⟨c,hc0,hcpos,horders⟩:=xlt hSD hM hz
  obtain ⟨H,hH⟩:=exists_nat_gt (D/(89/100:ℝ))
  have hz1:z ≤ 1:=by rcases hz with rfl | rfl <;> norm_num
  have hgap:D+(89/100:ℝ)*(z - 2 - H) < 0:=by
    have hHD:D < (H:ℝ)*(89/100:ℝ):=
      (div_lt_iff₀ (by norm_num:(0:ℝ) < 89/100)).mp hH
    linarith
  obtain ⟨K,hK,hbound⟩:=horders H
  refine ⟨c,hc0,hcpos,H,K,hK,?_⟩
  have hlim:=(xmL hgap).comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ B:ℕ in atTop,
      (B:ℝ)^D*xcM z H B ≤ 1:=
    hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1))
  have hlarge : ∀ᶠ B:ℕ in atTop,(16:ℝ) ≤ (B:ℝ)^(89/100:ℝ):=
    ((tendsto_rpow_atTop (by norm_num:(0:ℝ) < 89/100)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 16)
  have hP : ∀ᶠ B:ℕ in atTop,2 ≤ xac B:=
    xba.eventually (eventually_ge_atTop 2)
  have hlog : ∀ᶠ B:ℕ in atTop,1 ≤ Real.log (xac B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xba)).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hsmall,hlarge,hP,hlog,eventually_gt_atTop 1] with B hs hl hp hlogP hB
  intro Y hY hY9
  have hB0:(0:ℝ) < B:=by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have henv:xcM z H B ≤ (B:ℝ)^(-D):=by
    rw [Real.rpow_neg hB0.le,← one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hB0 D)).mpr (by simpa [mul_comm] using hs)
  calc
    _ ≤ Y*K*((Real.log Y)^(z - 2 - H) *
          (Real.log (xac B))^(Real.exp 1+(H+1:ℕ)) +
        (Real.log (xac B))^(Real.exp 1+H) *
          Real.exp (-(Real.log Y/(8*Real.log (xac B))))):=
      hbound (xac B) Y hp hlogP hY9 (hl.trans hY)
    _ ≤ Y*K*xcM z H B:=
      mul_le_mul_of_nonneg_left (xna hB hz1 hY)
        (mul_nonneg (by linarith) hK)
    _ ≤ Y*K*(B:ℝ)^(-D):=mul_le_mul_of_nonneg_left henv (by positivity)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xkq (E:Finset ℕ) (z t:ℝ) :
    xaJ (xaz E z) t = xbx E z t:=by
  unfold xaJ xbx
  rw [← Ioc_insert_left (Nat.zero_le ⌊t⌋₊),sum_insert left_notMem_Ioc]
  simp
theorem xgq (c:ℕ → ℝ) (E:Finset ℕ)
    (z:ℝ) (H:ℕ) {L:ℝ} (hL:0 < L) :
    ContinuousAt (xbI c E z H) L:=by
  apply tendsto_finsetSum
  intro j _
  apply continuousAt_const.mul
  apply ContinuousAt.add
  · exact continuousAt_id.rpow_const (Or.inl hL.ne')
  · exact continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hL.ne'))
theorem xnc
    (hSD:PublishedInputs.xbe)
    (hM:PublishedInputs.xae) {z:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) (D:ℝ) :
    ∃ c:ℕ → ℝ,c 0 = xaW z ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K:ℝ,0 ≤ K ∧ ∀ᶠ B:ℕ in atTop,∀ a b:ℝ,
        9 ≤ a → a ≤ b → (B:ℝ)^(89/100:ℝ) ≤ Real.log a →
        |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,xaz (Nat.primesLE (xac B)) z n/(n:ℝ)) -
          ∫ t in a..b,xbI c (Nat.primesLE (xac B)) z H (Real.log t)/t| ≤
          K*(B:ℝ)^(-D)*(2+Real.log (b/a)):=by
  obtain ⟨c,hc0,hcpos,H,K,hK,hbound⟩:=xlr hSD hM hz D
  refine ⟨c,hc0,hcpos,H,K,hK,?_⟩
  filter_upwards [hbound] with B hB
  intro a b ha hab hlog
  have ha0:0 < a:=by linarith
  let E:=Nat.primesLE (xac B)
  let F:=fun t:ℝ => t * ∑ j ∈ range (H+1),xbd c E z j*(Real.log t)^(z - 1 - j)
  let M:=fun t:ℝ => xbI c E z H (Real.log t)
  have hd (t:ℝ) (ht:t ∈ Set.Icc a b):HasDerivAt F (M t) t:=
    xkK c E z H (by linarith [ht.1])
  have hFc:ContinuousOn F (Set.Icc a b):=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hMc:ContinuousOn M (Set.Icc a b):=by
    intro t ht
    have ht1:1 < t:=by linarith [ht.1]
    exact ((xgq c E z H (Real.log_pos ht1)).comp
      (Real.continuousAt_log (by linarith:t ≠ 0))).continuousWithinAt
  have herr : ∀ t ∈ Set.Icc a b,
      |xaJ (xaz E z) t - F t| ≤
        (K*(B:ℝ)^(-D))*t:=by
    intro t ht
    have hlogt:(B:ℝ)^(89/100:ℝ) ≤ Real.log t:=
      hlog.trans (Real.log_le_log ha0 ht.1)
    simpa only [xkq,F,E,mul_assoc,mul_left_comm,mul_comm] using
      hB t hlogt (ha.trans ht.1)
  have h:=xkH (xaz E z) F ha0 hab hFc herr
  rw [← xkI F M ha0 hab hd hMc] at h
  exact h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xlZ
    (hSD:PublishedInputs.xbe)
    (hM:PublishedInputs.xae) {z:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) (D:ℝ) :
    ∃ c:ℕ → ℝ,c 0 = xaW z ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K:ℝ,0 ≤ K ∧ ∀ᶠ B:ℕ in atTop,∀ a b:ℝ,
        9 ≤ a → a ≤ b → b ≤ xaY B →
        (B:ℝ)^(89/100:ℝ) ≤ Real.log a →
        |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,xah (xaa B) z n) -
          xaq (xaa B) z *
            ∫ t in a..b,xbI c (Nat.primesLE (xac B)) z H (Real.log t)/t| ≤
          z^2/(xac B:ℝ) +
            K*(B:ℝ)^(-D)*(2+Real.log (b/a)):=by
  obtain ⟨c,hc0,hcpos,H,K,hK,hrough⟩:=xnc hSD hM hz D
  have hz0:0 ≤ z:=by rcases hz with rfl | rfl <;> norm_num
  have hz1:z ≤ 1:=by rcases hz with rfl | rfl <;> norm_num
  refine ⟨c,hc0,hcpos,H,K,hK,?_⟩
  filter_upwards [hrough,eventually_gt_atTop 0] with B hB hB0
  intro a b ha hab hb hlog
  have hb0:0 ≤ b:=by linarith
  have hcut:xac B ≠ 0:=by exact pow_ne_zero 1000 (Nat.ne_of_gt hB0)
  have hmass:=xlY (U:=xaY B) hcut hz0 hz1
    (Ioc ⌊a⌋₊ ⌊b⌋₊) (fun n hn =>
      ((by exact_mod_cast (mem_Ioc.mp hn).2:(n:ℝ) ≤ ⌊b⌋₊).trans (Nat.floor_le hb0)).trans hb)
  have hQ:=xds (xaa B) (xam B) hz0 hz1
  have hweighted : |xaq (xaa B) z *
      ((∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,xaz (Nat.primesLE (xac B)) z n/(n:ℝ)) -
        ∫ t in a..b,xbI c (Nat.primesLE (xac B)) z H (Real.log t)/t)| ≤
      K*(B:ℝ)^(-D)*(2+Real.log (b/a)):=by
    rw [abs_mul,abs_of_nonneg hQ.1]
    simpa only [one_mul] using mul_le_mul hQ.2 (hB a b ha hab hlog) (abs_nonneg _) (by norm_num:(0:ℝ) ≤ 1)
  have heq:(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,xah (xaa B) z n) -
      xaq (xaa B) z *
        (∫ t in a..b,xbI c (Nat.primesLE (xac B)) z H (Real.log t)/t) =
      ((∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,xah (xaa B) z n) -
        xaq (xaa B) z *
          ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,xaz (Nat.primesLE (xac B)) z n/(n:ℝ)) +
      xaq (xaa B) z *
        ((∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,xaz (Nat.primesLE (xac B)) z n/(n:ℝ)) -
          ∫ t in a..b,xbI c (Nat.primesLE (xac B)) z H (Real.log t)/t):=by ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add hmass hweighted)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xnn (c:ℕ → ℝ) (z:ℝ) (H B:ℕ)
    (hB:0 < B) {a b:ℝ} (ha:0 < a) (hab:a ≤ b) :
    (∫ s in a..b,xcc c z H B s) =
      xaq (xaa B) z *
        ∫ t in Real.exp (B*a)..Real.exp (B*b),
          xbI c (Nat.primesLE (xac B)) z H (Real.log t)/t:=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  let D:=xbI c (Nat.primesLE (xac B)) z H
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
    exact (((xgq c _ z H hlog).comp
      (Real.continuousAt_log hpos.ne')).div continuousAt_id hpos.ne').continuousWithinAt
  have hchange:=intervalIntegral.integral_comp_mul_deriv' hd hc hg
  calc
    _ = ∫ s in a..b,xaq (xaa B) z*((g ∘ f) s*f' s):=by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le hab] at hs
      have hs0:0 < s:=ha.trans_le hs.1
      rw [xnm c z H B hB hs0]
      dsimp [g,f,f',D]
      rw [Real.log_exp]
      field_simp
    _ = xaq (xaa B) z * ∫ s in a..b,(g ∘ f) s*f' s:=
      intervalIntegral.integral_const_mul _ _
    _ = _:=by rw [hchange]
theorem xmb
    (hSD:PublishedInputs.xbe)
    (hM:PublishedInputs.xae) {z:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) (D:ℝ) :
    ∃ c:ℕ → ℝ,c 0 = xaW z ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ K:ℝ,0 ≤ K ∧ ∀ᶠ B:ℕ in atTop,∀ a b:ℝ,
        0 < a → a ≤ b → b ≤ 4 →
        9 ≤ Real.exp (B*a) → (B:ℝ)^(89/100:ℝ) ≤ B*a →
        |(∑ n ∈ Ioc ⌊Real.exp (B*a)⌋₊ ⌊Real.exp (B*b)⌋₊,
            xah (xaa B) z n) -
          ∫ s in a..b,xcc c z H B s| ≤
          z^2/(xac B:ℝ)+K*(B:ℝ)^(-D)*(2+B*(b - a)):=by
  obtain ⟨c,hc0,hcpos,H,K,hK,hbound⟩:=xlZ hSD hM hz D
  refine ⟨c,hc0,hcpos,H,K,hK,?_⟩
  filter_upwards [hbound,eventually_gt_atTop 0] with B hB hB0
  intro a b ha hab hb hsize hscale
  have hBreal:(0:ℝ) < B:=by exact_mod_cast hB0
  have hexp:Real.exp (B*a) ≤ Real.exp (B*b):=Real.exp_le_exp.mpr (by nlinarith)
  have hupper:Real.exp (B*b) ≤ xaY B:=by
    apply Real.exp_le_exp.mpr
    nlinarith
  have h:=hB (Real.exp (B*a)) (Real.exp (B*b)) hsize hexp hupper
    (by simpa only [Real.log_exp] using hscale)
  rw [← xnn c z H B hB0 ha hab] at h
  have hlog:Real.log (Real.exp (B*b)/Real.exp (B*a)) = B*(b - a):=by
    rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
    ring
  simpa only [hlog] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xhZ {B:ℕ} {a:ℝ}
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
theorem xma
    (hSD:PublishedInputs.xbe)
    (hM:PublishedInputs.xae) {z:ℝ}
    (hz:z = 1/4 ∨ z = 1/2) :
    ∃ c:ℕ → ℝ,c 0 = xaW z ∧ 0 < c 0 ∧
      ∃ H:ℕ,∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,∀ a b:ℝ,
        (B:ℝ)^(-(1/10:ℝ)) ≤ a → a ≤ b → b ≤ 16/5 →
        |(∑ n ∈ Ioc ⌊Real.exp (B*a)⌋₊ ⌊Real.exp (B*b)⌋₊,
            xah (xaa B) z n) -
          ∫ s in a..b,xcc c z H B s| ≤ C*(B:ℝ)^(-(80:ℝ)):=by
  obtain ⟨c,hc0,hcpos,H,K,hK,hbound⟩:=xmb hSD hM hz 81
  refine ⟨c,hc0,hcpos,H,1+6*K,by positivity,?_⟩
  have hlarge : ∀ᶠ B:ℕ in atTop,(9:ℝ) ≤ (B:ℝ)^(9/10:ℝ):=
    ((tendsto_rpow_atTop (by norm_num:(0:ℝ) < 9/10)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 9)
  filter_upwards [hbound,hlarge,eventually_ge_atTop 1] with B hB hlargeB hB1
  intro a b ha hab hb
  have hBreal:(1:ℝ) ≤ B:=by exact_mod_cast hB1
  have hB0:(0:ℝ) < B:=by linarith
  obtain ⟨ha0,hsize,hscale⟩:=xhZ hB1 ha hlargeB
  have h:=hB a b ha0 hab (by linarith) hsize hscale
  have hzsq:z^2 ≤ 1:=by rcases hz with rfl | rfl <;> norm_num
  have htail:z^2/(xac B:ℝ) ≤ (B:ℝ)^(-(80:ℝ)):=by
    calc
      _ ≤ 1/(xac B:ℝ):=
        div_le_div_of_nonneg_right hzsq (by positivity)
      _ = (B:ℝ)^(-(1000:ℝ)):=by
        rw [Real.rpow_neg hB0.le]
        norm_num [xac]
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
    _ ≤ z^2/(xac B:ℝ) +
        K*(B:ℝ)^(-(81:ℝ))*(2+B*(b - a)):=h
    _ ≤ (B:ℝ)^(-(80:ℝ))+6*K*(B:ℝ)^(-(80:ℝ)):=add_le_add htail hpoly
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def xdo (hit retained:Bool):ℝ:=
  if hit then xaG (1/2) retained else if retained then 0 else 1
theorem xki (q:ℝ) (b:Bool) :
    (∑ hit,xaG q hit*xdo hit b) = xaG (q/2) b:=by
  cases b <;> simp [xdo,xaG] <;> ring
noncomputable def xee {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι → ℝ) (x:ι → Bool):ℝ:=xat (fun i => xaG (q i)) x
noncomputable def xcX {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x y:ι → Bool):ℝ:=xat (fun i => xdo (x i)) y
theorem xkj {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι → ℝ) (y:ι → Bool) :
    (∑ x,xee q x*xcX x y) =
      xee (fun i => q i/2) y:=by
  classical
  simp only [xee,xcX,xat,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i hit => xaG (q i) hit *
    xdo hit (y i))]
  simp_rw [xki]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xio (P Q:Finset ℕ) (q:ℕ → ℝ) (s:ℝ) :
    (∑ S ∈ P.powerset,xab P q S*Real.exp (s*(S ∩ Q).card)) =
      ∏ p ∈ P ∩ Q,(1 - q p+q p*Real.exp s):=by
  classical
  have hv (S:Finset ℕ):(∏ p ∈ S,if p ∈ Q then Real.exp s else 1) =
      Real.exp (s*(S ∩ Q).card):=by
    rw [← prod_filter,prod_const,← Real.exp_nat_mul]
    have hf:S.filter (fun p => p ∈ Q) = S ∩ Q:=by ext p; simp
    rw [hf]
    congr 1
    ring
  have h:=xdk P q (fun p => if p ∈ Q then Real.exp s else 1)
  simp_rw [hv] at h
  rw [h]
  have heq (p:ℕ):1 - q p+q p*(if p ∈ Q then Real.exp s else 1) =
      if p ∈ Q then 1 - q p+q p*Real.exp s else 1:=by
    by_cases hp:p ∈ Q <;> simp [hp]
  simp_rw [heq]
  rw [← prod_filter]
  congr 1
theorem xip (P Q:Finset ℕ)
    (q:ℕ → ℝ) (s:ℝ) (hq : ∀ p ∈ P,0 ≤ q p ∧ q p ≤ 1) :
    (∑ S ∈ P.powerset,xab P q S*Real.exp (s*(S ∩ Q).card)) ≤
      Real.exp ((Real.exp s - 1) * ∑ p ∈ P ∩ Q,q p):=by
  rw [xio]
  calc
    _ ≤ ∏ p ∈ P ∩ Q,Real.exp ((Real.exp s - 1)*q p):=by
      apply Finset.prod_le_prod
      · intro p hp
        have hpP:=(mem_inter.mp hp).1
        exact add_nonneg (sub_nonneg.mpr (hq p hpP).2)
          (mul_nonneg (hq p hpP).1 (Real.exp_pos _).le)
      · intro p _
        have h:=Real.add_one_le_exp ((Real.exp s - 1)*q p)
        nlinarith
    _ = _:=by rw [← Real.exp_sum,← mul_sum]
theorem xiq (P Q:Finset ℕ)
    (q:ℕ → ℝ) (s r:ℝ) (hq : ∀ p ∈ P,0 ≤ q p ∧ q p ≤ 1) :
    (∑ S ∈ P.powerset,if s*r ≤ s*(S ∩ Q).card then xab P q S else 0) ≤
      Real.exp (-s*r+(Real.exp s - 1) * ∑ p ∈ P ∩ Q,q p):=by
  classical
  have hmark:Real.exp (s*r) *
      (∑ S ∈ P.powerset,if s*r ≤ s*(S ∩ Q).card then xab P q S else 0) ≤
        ∑ S ∈ P.powerset,xab P q S*Real.exp (s*(S ∩ Q).card):=by
    rw [mul_sum]
    apply sum_le_sum
    intro S hS
    have hmass:=xaE (mem_powerset.mp hS) hq
    split_ifs with h
    · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hmass
    · simpa only [mul_zero] using mul_nonneg hmass (Real.exp_pos _).le
  have h:=mul_le_mul_of_nonneg_left
    (hmark.trans (xip P Q q s hq)) (Real.exp_pos (-s*r)).le
  have he:Real.exp (-s*r)*Real.exp (s*r) = 1:=by
    rw [← Real.exp_add]
    rw [show -s*r+s*r = 0 by ring,Real.exp_zero]
  simpa only [← mul_assoc,he,one_mul,← Real.exp_add] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xaI (B:ℕ):ℝ:=
  Real.log (xac B)*xay B^(1/2:ℝ)
noncomputable def xag (B n:ℕ):ℝ:=
  xaI B*xaz (Nat.primesLE (xac B)) (1/2) n
theorem xcv (B:ℕ):0 ≤ xaI B:=by
  unfold xaI
  exact mul_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg
    (div_nonneg (Nat.cast_nonneg B) (mul_nonneg (by norm_num) (Real.log_natCast_nonneg B))) _)
theorem xbm (B n:ℕ):0 ≤ xag B n:=by
  have hs:=xcv B
  unfold xag xaz xaK
  simp only [ArithmeticFunction.coe_mk]
  split_ifs <;> positivity
theorem xjj : ∀ᶠ B:ℕ in atTop,xaI B ≤ B:=by
  filter_upwards [xec.eventually_ge_atTop 1,eventually_gt_atTop 1] with B hR hB
  have hp:xay B^(1/2:ℝ) ≤ xay B:=by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hR (by norm_num:(1/2:ℝ) ≤ 1))
  calc
    xaI B ≤ Real.log (xac B)*xay B:=
      mul_le_mul_of_nonneg_left hp (Real.log_natCast_nonneg _)
    _ = B:=by rw [mul_comm,xcW hB]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
def xaS (Z:ℕ):Finset ℕ:=(Nat.primesLE Z).filter (fun p => 6 ≤ p)
noncomputable def xcN (P p:ℕ):ℝ:=if p ≤ P then 0 else 1/2
noncomputable def xaZ (P p:ℕ):ℝ:=(1 - xcN P p)/p
theorem xmT (P p:ℕ) :
    0 ≤ xcN P p ∧ xcN P p ≤ 1:=by
  unfold xcN
  split_ifs <;> norm_num
theorem xdf (P p:ℕ) (hp:p.Prime) :
    0 ≤ xaZ P p ∧ xaZ P p ≤ 1/(p:ℝ) ∧
      xaZ P p ≤ 1:=by
  have hp1:(1:ℝ) ≤ p:=by exact_mod_cast hp.one_le
  have hp0:(0:ℝ) < p:=by linarith
  have hθ:=xmT P p
  have hle:xaZ P p ≤ 1/(p:ℝ):=by
    unfold xaZ
    exact div_le_div_of_nonneg_right (by linarith) hp0.le
  exact ⟨div_nonneg (by linarith) hp0.le,hle,
    hle.trans ((div_le_one hp0).mpr hp1)⟩
theorem xmS {P Z:ℕ} (hPZ:P ≤ Z) :
    (∑ p ∈ Nat.primesLE Z,xaZ P p) = (1/2:ℝ) *
      ((∑ p ∈ Nat.primesLE Z,1/(p:ℝ))+(∑ p ∈ Nat.primesLE P,1/(p:ℝ))):=by
  classical
  have hfilter:(Nat.primesLE Z).filter (fun p => p ≤ P) = Nat.primesLE P:=by
    ext p
    simp only [mem_filter,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_,hp⟩,hle⟩
      exact ⟨hle,hp⟩
    · rintro ⟨hle,hp⟩
      exact ⟨⟨hle.trans hPZ,hp⟩,hle⟩
  have heq (p:ℕ):xaZ P p = (1/2:ℝ)*(1/(p:ℝ)) +
      (1/2:ℝ)*(if p ≤ P then 1/(p:ℝ) else 0):=by
    unfold xaZ xcN
    split_ifs <;> ring
  simp_rw [heq]
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,hfilter]
  ring
theorem xmR (P Z:ℕ) :
    (∑ p ∈ Nat.primesLE Z,xaZ P p) ≤
      (∑ p ∈ xaS Z,xaZ P p)+6:=by
  classical
  let S:=(Nat.primesLE Z).filter (fun p => ¬6 ≤ p)
  have hcard:S.card ≤ 6:=by
    apply le_trans (card_le_card (show S ⊆ range 6 from fun p hp =>
      mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp hp).2)))
    simp
  have hsum:(∑ p ∈ S,xaZ P p) ≤ 6:=by
    calc
      _ ≤ ∑ _p ∈ S,(1:ℝ):=sum_le_sum (fun p hp =>
        (xdf P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
      _ = S.card:=by simp
      _ ≤ 6:=by exact_mod_cast hcard
  have heq:=sum_filter_add_sum_filter_not (Nat.primesLE Z) (fun p => 6 ≤ p)
    (xaZ P)
  change (∑ p ∈ xaS Z,xaZ P p)+(∑ p ∈ S,xaZ P p) = _ at heq
  linarith
noncomputable def xcb (P Z:ℕ):ℝ:=
  ∏ p ∈ xaS Z,(1 - xaZ P p)
theorem xmP
    (hM:PublishedInputs.xae) :
    ∃ C:ℝ,0 < C ∧ ∀ P Z:ℕ,2 ≤ P → P ≤ Z →
      xcb P Z^2*Real.log P*Real.log Z ≤ C:=by
  obtain ⟨M,A,hA,hMertens⟩:=hM
  let K:=M - A/Real.log 2
  have hlow (N:ℕ) (hN:2 ≤ N) :
      Real.log (Real.log N)+K ≤ ∑ p ∈ Nat.primesLE N,1/(p:ℝ):=by
    have hN2:(2:ℝ) ≤ N:=by exact_mod_cast hN
    have h:=(abs_le.mp (hMertens N hN2)).1
    rw [Nat.floor_natCast,← xcJ] at h
    have hdiv:=div_le_div_of_nonneg_left hA (Real.log_pos (by norm_num:(1:ℝ) < 2))
      (Real.log_le_log (by norm_num) hN2)
    dsimp [K]
    linarith
  refine ⟨Real.exp (12 - 2*K),Real.exp_pos _,?_⟩
  intro P Z hP hPZ
  have hZ:2 ≤ Z:=hP.trans hPZ
  have hlP:0 < Real.log P:=Real.log_pos (by exact_mod_cast (by omega:1 < P))
  have hlZ:0 < Real.log Z:=Real.log_pos (by exact_mod_cast (by omega:1 < Z))
  let S:=∑ p ∈ xaS Z,xaZ P p
  have hS:(1/2:ℝ)*(Real.log (Real.log P)+Real.log (Real.log Z))+K - 6 ≤ S:=by
    have hrem:=xmR P Z
    rw [xmS hPZ] at hrem
    dsimp [S]
    linarith [hlow P hP,hlow Z hZ]
  have hd0:0 ≤ xcb P Z:=prod_nonneg (fun p hp =>
    sub_nonneg.mpr (xdf P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
  have hd:xcb P Z ≤ Real.exp (-S):=by
    calc
      _ ≤ ∏ p ∈ xaS Z,Real.exp (-xaZ P p):=Finset.prod_le_prod
        (fun p hp => sub_nonneg.mpr
          (xdf P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
        (fun p _ => Real.one_sub_le_exp_neg _)
      _ = Real.exp (-S):=by rw [← Real.exp_sum,sum_neg_distrib]
  calc
    _ ≤ Real.exp (-S)^2*Real.log P*Real.log Z:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hd0 hd 2) hlP.le) hlZ.le
    _ = Real.exp (-2*S+Real.log (Real.log P)+Real.log (Real.log Z)):=by
      rw [Real.exp_add,Real.exp_add,Real.exp_log hlP,Real.exp_log hlZ]
      have he:Real.exp (-S)^2 = Real.exp (-2*S):=by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [he]
    _ ≤ _:=Real.exp_le_exp.mpr (by linarith)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xjl {B:ℕ} (hB:1 < B) :
    xaI B^2 = (B:ℝ)*Real.log (xac B):=by
  have hR:=xcH hB
  have hpow:(xay B^(1/2:ℝ))^2 = xay B:=by
    rw [← Real.rpow_natCast,← Real.rpow_mul hR.le]
    norm_num
  rw [xaI,mul_pow,hpow]
  have hmul:=xcW hB
  nlinarith
theorem xmQ (P Z:ℕ):0 ≤ xcb P Z:=
  prod_nonneg (fun p hp => sub_nonneg.mpr
    (xdf P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
theorem xjr
    (hM:PublishedInputs.xae) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C ∧ ∀ B Z:ℕ,1 < B → xac B ≤ Z →
      δ*B ≤ Real.log Z →
      xaI B*xcb (xac B) Z ≤ C:=by
  obtain ⟨K,hK,hbound⟩:=xmP hM
  refine ⟨Real.sqrt (K/δ),Real.sqrt_pos.mpr (div_pos hK hδ),?_⟩
  intro B Z hB hPZ hlog
  have hP:2 ≤ xac B:=by
    exact one_lt_pow₀ hB (by decide:(1000:ℕ) ≠ 0)
  have hb:=hbound (xac B) Z hP hPZ
  have hδmul:=mul_le_mul_of_nonneg_left hlog
    (mul_nonneg (sq_nonneg (xcb (xac B) Z))
      (Real.log_natCast_nonneg (xac B)))
  have hsq:(xaI B*xcb (xac B) Z)^2 ≤ K/δ:=by
    apply (le_div_iff₀ hδ).mpr
    rw [mul_pow,xjl hB]
    nlinarith
  apply (sq_le_sq₀ (mul_nonneg (xcv B) (xmQ _ _))
    (Real.sqrt_nonneg _)).mp
  rwa [Real.sq_sqrt (div_pos hK hδ).le]
noncomputable def xan (c:ℝ) (B:ℕ):ℕ:=⌊Real.exp (c*B)⌋₊
theorem xdg {c:ℝ} (hc:0 < c) :
    ∀ᶠ B:ℕ in atTop,2 ≤ xan c B ∧ xac B ≤ xan c B ∧
      (c/2)*B ≤ Real.log (xan c B) ∧
      (xan c B:ℝ) ≤ Real.exp (c*B):=by
  have hlarge : ∀ᶠ B:ℕ in atTop,2 ≤ Real.exp ((c/2)*B):=
    (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith:0 < c/2))).eventually_ge_atTop 2
  have hpoly : ∀ᶠ B:ℕ in atTop,(B:ℝ)^1000 ≤ Real.exp ((c/2)*B):=by
    have h:=(isLittleO_pow_exp_pos_mul_atTop 1000 (by linarith:0 < c/2)).def
      (by norm_num:(0:ℝ) < 1)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with B hB
    simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg B:(0:ℝ) ≤ B) 1000),
      abs_of_pos (Real.exp_pos _),one_mul] using hB
  filter_upwards [hlarge,hpoly] with B hlargeB hpolyB
  have hfloor:Real.exp ((c/2)*B) ≤ (xan c B:ℝ):=by
    have heq:Real.exp (c*B) = Real.exp ((c/2)*B)^2:=by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h:=Nat.lt_floor_add_one (Real.exp (c*B))
    change Real.exp (c*B) < (xan c B:ℝ)+1 at h
    rw [heq] at h
    nlinarith
  refine ⟨?_,?_,?_,Nat.floor_le (Real.exp_pos _).le⟩
  · exact_mod_cast hlargeB.trans hfloor
  · have h:=hpolyB.trans hfloor
    exact_mod_cast h
  · have h:=Real.log_le_log (Real.exp_pos ((c/2)*B)) hfloor
    simpa only [Real.log_exp] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology BigOperators
private def xmz (q:ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun i:=(i.val:ZMod q)
  invFun a:=⟨a.val,ZMod.val_lt a⟩
  left_inv i:=by ext; exact ZMod.val_natCast_of_lt i.isLt
  right_inv a:=ZMod.natCast_zmod_val a
theorem xdu {q:ℕ} [NeZero q] (f:ZMod q → ℂ) :
    (∑ a:ZMod q,f a) = ∑ n ∈ Finset.range q,f (n:ZMod q):=by
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  exact Fintype.sum_equiv (xmz q) _ _ (fun _ => rfl)
theorem xfR {q:ℕ} (f:ZMod q → ℂ) (k r:ℕ) :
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
theorem xlN {q:ℕ} (f:ZMod q → ℂ) (N:ℕ) :
    (∑ n ∈ Finset.range N,f (n:ZMod q)) =
      (N/q:ℕ)*(∑ n ∈ Finset.range q,f (n:ZMod q)) +
        ∑ n ∈ Finset.range (N % q),f (n:ZMod q):=by
  have hsplit:N/q*q+N % q = N:=by
    simpa only [Nat.mul_comm] using Nat.div_add_mod N q
  simpa only [hsplit] using xfR f (N/q) (N % q)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
private theorem xmp {q:ℕ} (f:ZMod q → ℝ) (N:ℕ) :
    (∑ n ∈ range N,f n) =
      (N/q:ℕ)*(∑ n ∈ range q,f n) + ∑ n ∈ range (N % q),f n:=by
  have h:=xlN (fun a => (f a:ℂ)) N
  exact_mod_cast h
theorem xfP {q:ℕ} (hq:0 < q)
    (f:ZMod q → ℝ) (hf : ∀ a,0 ≤ f a) (N:ℕ) :
    |(∑ n ∈ range N,f n) - (N:ℝ)/q * ∑ n ∈ range q,f n| ≤
      ∑ n ∈ range q,f n:=by
  have hqR:(0:ℝ) < q:=by exact_mod_cast hq
  have hr:N % q < q:=Nat.mod_lt N hq
  have hrR:((N % q:ℕ):ℝ) ≤ q:=by exact_mod_cast hr.le
  have hfull:0 ≤ ∑ n ∈ range q,f n:=sum_nonneg (fun n _ => hf n)
  have hpart:0 ≤ ∑ n ∈ range (N % q),f n:=sum_nonneg (fun n _ => hf n)
  have hle:(∑ n ∈ range (N % q),f n) ≤ ∑ n ∈ range q,f n:=
    sum_le_sum_of_subset_of_nonneg (range_mono hr.le) (fun n _ _ => hf n)
  have hcoef:0 ≤ ((N % q:ℕ):ℝ)/q:=by positivity
  have hcoef1:((N % q:ℕ):ℝ)/q ≤ 1:=(div_le_one hqR).mpr hrR
  have hdecomp:(N:ℝ) = (N/q:ℕ)*(q:ℝ)+(N % q:ℕ):=by
    exact_mod_cast (by simpa only [Nat.mul_comm] using (Nat.div_add_mod N q).symm:N = N/q*q+N % q)
  rw [xmp]
  have hid:(N/q:ℕ)*(∑ n ∈ range q,f n) + ∑ n ∈ range (N % q),f n -
      (N:ℝ)/q * ∑ n ∈ range q,f n =
      (∑ n ∈ range (N % q),f n) -
        ((N % q:ℕ):ℝ)/q * ∑ n ∈ range q,f n:=by
    rw [hdecomp]
    field_simp
    ring
  rw [hid,abs_le]
  constructor <;> nlinarith
theorem xlF {q:ℕ} (hq:0 < q)
    (f:ZMod q → ℝ) (hf : ∀ a,0 ≤ f a) {a b:ℕ} (hab:a ≤ b) :
    |(∑ n ∈ Ico a b,f n) - ((b:ℝ) - a)/q * ∑ n ∈ range q,f n| ≤
      2 * ∑ n ∈ range q,f n:=by
  have ha:=xfP hq f hf a
  have hb:=xfP hq f hf b
  rw [sum_Ico_eq_sub (fun n:ℕ => f (n:ZMod q)) hab]
  calc
    _ = |((∑ n ∈ range b,f n) - (b:ℝ)/q * ∑ n ∈ range q,f n) -
        ((∑ n ∈ range a,f n) - (a:ℝ)/q * ∑ n ∈ range q,f n)|:=by
      congr 1
      ring
    _ ≤ _:=abs_sub _ _
    _ ≤ _:=by linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xjR {ι:Type*} [Fintype ι] [DecidableEq ι]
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
    have h:=xdu (fun a:ZMod (∏ i,m i) =>
      ((∏ i,f i (e a i):ℝ):ℂ))
    have heval (n:ℕ):e (n:ZMod (∏ i,m i)) = (n : ∀ i,ZMod (m i)):=
      map_natCast e n
    simp only [heval,Pi.natCast_apply] at h
    exact_mod_cast h
  exact hperiod.symm.trans hsum
theorem xjT {ι:Type*} [Fintype ι] [DecidableEq ι]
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
  rw [xjR m hm hcop (fun i a => if a ∈ A i then (1:ℝ) else 0)]
  apply prod_congr rfl
  intro i _
  let:NeZero (m i):=⟨(hm i).ne'⟩
  simp
theorem xjS {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι → ℕ) (hm : ∀ i,0 < m i)
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (A : ∀ i,Finset (ZMod (m i))) {a b:ℕ} (hab:a ≤ b) :
    |(∑ n ∈ Ico a b,if ∀ i,(n:ZMod (m i)) ∈ A i then (1:ℝ) else 0) -
      ((b:ℝ) - a) * ∏ i,((A i).card:ℝ)/(m i)| ≤
        2 * ∏ i,((A i).card:ℝ):=by
  classical
  let : ∀ i,NeZero (m i):=fun i => ⟨(hm i).ne'⟩
  have hM:0 < ∏ i,m i:=prod_pos (fun i _ => hm i)
  let:NeZero (∏ i,m i):=⟨hM.ne'⟩
  let e:=ZMod.prodEquivPi m hcop
  let F:=fun n:ZMod (∏ i,m i) => if ∀ i,e n i ∈ A i then (1:ℝ) else 0
  have hF (n:ℕ):F n = if ∀ i,(n:ZMod (m i)) ∈ A i then 1 else 0:=by
    have heval:e (n:ZMod (∏ i,m i)) = (n : ∀ i,ZMod (m i)):=map_natCast e n
    simp [F,heval]
  have hmass:(∑ n ∈ range (∏ i,m i),F n) = ∏ i,((A i).card:ℝ):=by
    simp_rw [hF]
    exact xjT m hm hcop A
  have h:=xlF hM F
    (fun n => by dsimp [F]; split_ifs <;> norm_num) hab
  rw [hmass] at h
  simp_rw [hF] at h
  convert! h using 1
  congr 2
  rw [prod_div_distrib,Nat.cast_prod]
  ring
theorem xmh (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (A : ∀ p:ℕ,Finset (ZMod p)) {a b:ℕ} (hab:a ≤ b) :
    |(∑ n ∈ Ico a b,if ∀ p ∈ P,(n:ZMod p) ∈ A p then (1:ℝ) else 0) -
      ((b:ℝ) - a) * ∏ p ∈ P,((A p).card:ℝ)/p| ≤
        2 * ∏ p ∈ P,((A p).card:ℝ):=by
  have hcop:Pairwise (fun p q:P => (p:ℕ).Coprime (q:ℕ)):=by
    intro p q hpq
    exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  have h:=xjS (fun p:P => (p:ℕ))
    (fun p => (hP p p.property).pos) hcop (fun p => A p) hab
  simpa only [P.prod_coe_sort (fun p:ℕ => ((A p).card:ℝ)/p),
    P.prod_coe_sort (fun p:ℕ => ((A p).card:ℝ)),Subtype.forall] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbf {ι:Type*} [DecidableEq ι]
    (S E:Finset ι):ℝ:=if Disjoint S E then 1 else 0
private theorem xie {ι:Type*} [DecidableEq ι]
    (S E:Finset ι):xbf S E = ∏ i ∈ S,if i ∈ E then (0:ℝ) else 1:=by
  classical
  by_cases h:Disjoint S E
  · rw [xbf,if_pos h]
    symm
    apply prod_eq_one
    intro i hi
    have hn:i ∉ E:=fun he => Finset.disjoint_left.mp h hi he
    simp [hn]
  · rw [xbf,if_neg h]
    symm
    obtain ⟨i,hi,he⟩:=Finset.not_disjoint_iff.mp h
    exact prod_eq_zero hi (by simp [he])
theorem xig {ι:Type*} [DecidableEq ι]
    (P E:Finset ι) (hE:E ⊆ P) (θ:ι → ℝ) :
    (∑ S ∈ P.powerset,xab P (fun i => 1 - θ i) S*xbf S E) =
      ∏ i ∈ E,θ i:=by
  simp_rw [xie]
  rw [xdk]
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
theorem xmn {ι X:Type*} [DecidableEq ι] [Fintype X]
    (P:Finset ι) (E:X → Finset ι) (hE : ∀ x,E x ⊆ P)
    (w:X → ℝ) (θ:ι → ℝ) :
    (∑ S ∈ P.powerset,xab P (fun i => 1 - θ i) S *
      ∑ x,w x*xbf S (E x)) = ∑ x,w x * ∏ i ∈ E x,θ i:=by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  calc
    (∑ S ∈ P.powerset,xab P (fun i => 1 - θ i) S *
        (w x*xbf S (E x))) =
      w x * ∑ S ∈ P.powerset,xab P (fun i => 1 - θ i) S *
        xbf S (E x):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro S _
      ring
    _ = _:=by rw [xig P (E x) (hE x)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xdU {X:Type*} [Fintype X]
    (E:X → Finset ℕ) (w:X → ℝ) (D:Finset ℕ):ℝ:=
  ∑ x,if D ⊆ E x then w x else 0
noncomputable def xbD {X:Type*} [Fintype X]
    (E:X → Finset ℕ) (w:X → ℝ) (M:ℝ) (g:ℕ → ℝ)
    (D:Finset ℕ):ℝ:=xdU E w D - M * ∏ p ∈ D,g p
def xbJ (P:Finset ℕ) (g:ℕ → ℝ) (κ A z:ℝ):Prop:=
  ∀ y v:ℝ,2 ≤ y → y ≤ v → v ≤ z →
    (∏ p ∈ P.filter (fun p:ℕ => y ≤ (p:ℝ) ∧ (p:ℝ) ≤ v),(1 - g p)⁻¹) ≤
      (Real.log v/Real.log y)^κ*Real.exp (A/Real.log y)
namespace PublishedInputs
def xaw:Prop:=
  ∀ κ A:ℝ,0 < κ → 0 ≤ A → ∃ C:ℝ,0 < C ∧
    ∀ (X:Type) [Fintype X] (P:Finset ℕ) (E:X → Finset ℕ)
      (w:X → ℝ) (M z:ℝ) (g:ℕ → ℝ),
      2 ≤ z → 0 ≤ M → (∀ x,0 ≤ w x) →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z) →
      (∀ p ∈ P,0 ≤ g p ∧ g p < 1) →
      xbJ P g κ A z →
      (∑ x,w x*xbf P (E x)) ≤
        C*M*(∏ p ∈ P,(1 - g p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ z),
            |xbD E w M g D|
end PublishedInputs
theorem xbJ.subset {P S:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hd:xbJ P g κ A z) (hS:S ⊆ P)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) :
    xbJ S g κ A z:=by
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
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xjd
    (hM:PublishedInputs.xae) :
    ∃ K:ℝ,0 ≤ K ∧ ∀ (P:Finset ℕ) (y v:ℝ),
      (∀ p ∈ P,p.Prime) → 2 ≤ y → y ≤ v →
      (∑ p ∈ P.filter (fun p:ℕ => y ≤ (p:ℝ) ∧ (p:ℝ) ≤ v),
        1/(p:ℝ)) ≤ Real.log (Real.log v/Real.log y)+K/Real.log y:=by
  obtain ⟨C,hC,hbound⟩:=xeI hM
  refine ⟨2*C+1,by positivity,?_⟩
  intro P y v hP hy hyv
  have hy0:0 ≤ y:=by linarith
  have hly:0 < Real.log y:=Real.log_pos (by linarith)
  have hlv:0 < Real.log v:=Real.log_pos (by linarith)
  have hlogle:Real.log y ≤ Real.log v:=Real.log_le_log (by linarith) hyv
  have hnle:(⌊y⌋₊ : ℝ) ≤ y:=Nat.floor_le hy0
  have hln:Real.log y ≤ (⌊y⌋₊ : ℝ):=by
    linarith [Real.log_le_sub_one_of_pos (show 0 < y by linarith),Nat.lt_floor_add_one y]
  have hnpos:(0:ℝ) < ⌊y⌋₊:=hly.trans_le hln
  have hnot : ⌊y⌋₊ ∉ xau v y:=by
    intro hn
    exact (not_lt_of_ge hnle) (mem_filter.mp hn).2
  have hsub:P.filter (fun p:ℕ => y ≤ (p:ℝ) ∧ (p:ℝ) ≤ v) ⊆
      insert ⌊y⌋₊ (xau v y):=by
    intro p hp
    obtain ⟨hpP,hpy,hpv⟩:=mem_filter.mp hp
    by_cases hlt:y < (p:ℝ)
    · apply mem_insert_of_mem
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpv,hP p hpP⟩,hlt⟩
    · have heq:(p:ℝ) = y:=le_antisymm (le_of_not_gt hlt) hpy
      apply mem_insert.mpr
      left
      rw [← heq,Nat.floor_natCast]
  calc
    _ ≤ ∑ p ∈ insert ⌊y⌋₊ (xau v y),1/(p:ℝ):=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = 1/(⌊y⌋₊ : ℝ) + ∑ p ∈ xau v y,1/(p:ℝ):=sum_insert hnot
    _ ≤ 1/Real.log y +
        ((Real.log (Real.log v) - Real.log (Real.log y)) +
          (C/Real.log v+C/Real.log y)):=by
      apply add_le_add
      · exact one_div_le_one_div_of_le hly hln
      · linarith [(abs_le.mp (hbound y v hy hyv)).2]
    _ ≤ Real.log (Real.log v/Real.log y)+(2*C+1)/Real.log y:=by
      rw [Real.log_div hlv.ne' hly.ne']
      have hd:=div_le_div_of_nonneg_left hC hly hlogle
      simp only [add_div,mul_div_assoc]
      linarith
theorem xnw
    (hM:PublishedInputs.xae) {k:ℝ} (hk:0 < k) :
    ∃ A:ℝ,0 ≤ A ∧ ∀ (P:Finset ℕ) (g:ℕ → ℝ) (z:ℝ),
      (∀ p ∈ P,p.Prime) →
      (∀ p ∈ P,0 ≤ g p ∧ g p ≤ 1/2 ∧ g p ≤ k/(p:ℝ)) →
      xbJ P g (2*k) A z:=by
  obtain ⟨K,hK,hbound⟩:=xjd hM
  refine ⟨2*k*K,by positivity,?_⟩
  intro P g z hP hg y v hy hyv _
  let S:=P.filter (fun p:ℕ => y ≤ (p:ℝ) ∧ (p:ℝ) ≤ v)
  have hsub:S ⊆ P:=filter_subset _ _
  have hsum:(∑ p ∈ S,g p) ≤ k * ∑ p ∈ S,1/(p:ℝ):=by
    rw [mul_sum]
    exact sum_le_sum (fun p hp => by simpa only [mul_one_div] using (hg p (hsub hp)).2.2)
  calc
    _ ≤ Real.exp (2 * ∑ p ∈ S,g p):=
      xev S g (fun p hp => ⟨(hg p (hsub hp)).1,(hg p (hsub hp)).2.1⟩)
    _ ≤ Real.exp (2*k *
        (Real.log (Real.log v/Real.log y)+K/Real.log y)):=by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (hbound P y v hP hy hyv) hk.le]
    _ = (Real.log v/Real.log y)^(2*k) *
        Real.exp ((2*k*K)/Real.log y):=by
      have hp:0 < Real.log v/Real.log y:=
        div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))
      rw [Real.rpow_def_of_pos hp,← Real.exp_add]
      congr 1
      ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xkA (hFord:PublishedInputs.xaw)
    {κ A:ℝ} (hκ:0 < κ) (hA:0 ≤ A) :
    ∃ C:ℝ,0 < C ∧ ∀ (X:Type) [Fintype X]
      (P:Finset ℕ) (E:X → Finset ℕ) (w:X → ℝ) (M z:ℝ)
      (g θ:ℕ → ℝ),2 ≤ z → 0 ≤ M → (∀ x,0 ≤ w x) →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z) → (∀ x,E x ⊆ P) →
      (∀ p ∈ P,0 ≤ g p ∧ g p < 1) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p ≤ 1) → xbJ P g κ A z →
      (∑ x,w x * ∏ p ∈ E x,θ p) ≤
        C*M*(∏ p ∈ P,(1 - g p+g p*θ p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ z),
            |xbD E w M g D|:=by
  classical
  obtain ⟨C,hC,hbound⟩:=hFord κ A hκ hA
  refine ⟨C,hC,?_⟩
  intro X _ P E w M z g θ hz hM hw hP hE hg hθ hd
  let R:=∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ z),
    |xbD E w M g D|
  have hq : ∀ p ∈ P,0 ≤ 1 - θ p ∧ 1 - θ p ≤ 1:=by
    intro p hp
    constructor <;> linarith [(hθ p hp).1,(hθ p hp).2]
  have hupper (S:Finset ℕ) (hS:S ⊆ P) :
      (∑ x,w x*xbf S (E x)) ≤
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
    _ = ∑ S ∈ P.powerset,xab P (fun p => 1 - θ p) S *
        ∑ x,w x*xbf S (E x):=
      (xmn P E hE w θ).symm
    _ ≤ ∑ S ∈ P.powerset,xab P (fun p => 1 - θ p) S *
        (C*M*(∏ p ∈ S,(1 - g p))+R):=by
      apply sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_left (hupper S (mem_powerset.mp hS))
        (xaE (mem_powerset.mp hS) hq)
    _ = C*M*(∑ S ∈ P.powerset,
          xab P (fun p => 1 - θ p) S * ∏ p ∈ S,(1 - g p)) +
        R*(∑ S ∈ P.powerset,xab P (fun p => 1 - θ p) S):=by
      simp_rw [mul_add,sum_add_distrib,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro S _ <;> ring
    _ = C*M*(∏ p ∈ P,(1 - g p+g p*θ p))+R:=by
      rw [xdk,xcu,mul_one]
      congr 2
      apply prod_congr rfl
      intro p _
      ring
theorem xoV
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae)
    {k:ℝ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (X:Type) [Fintype X]
      (P:Finset ℕ) (E:X → Finset ℕ) (w:X → ℝ) (M z:ℝ)
      (g θ:ℕ → ℝ),2 ≤ z → 0 ≤ M → (∀ x,0 ≤ w x) →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z) → (∀ x,E x ⊆ P) →
      (∀ p ∈ P,0 ≤ g p ∧ g p ≤ 1/2 ∧ g p ≤ k/(p:ℝ)) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ x,w x * ∏ p ∈ E x,θ p) ≤
        C*M*(∏ p ∈ P,(1 - g p+g p*θ p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ z),
            |xbD E w M g D|:=by
  obtain ⟨A,hA,hdim⟩:=xnw hM hk
  obtain ⟨C,hC,hbound⟩:=xkA hFord
    (show 0 < 2*k by positivity) hA
  refine ⟨C,hC,?_⟩
  intro X _ P E w M z g θ hz hM hw hP hE hg hθ
  exact hbound X P E w M z g θ hz hM hw hP hE
    (fun p hp => ⟨(hg p hp).1,by linarith [(hg p hp).2.1]⟩) hθ
    (hdim P g z (fun p hp => (hP p hp).1) hg)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xmf (D:Finset ℕ)
    (hD : ∀ p ∈ D,p.Prime) (k:ℕ) :
    k^D.card ≤ (∏ p ∈ D,p)^k:=by
  calc
    _ = ∏ _p ∈ D,k:=by simp
    _ ≤ ∏ p ∈ D,p^k:=Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
      k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (hD p hp).two_le k))
    _ = _:=prod_pow D k id
theorem xnx (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (k N:ℕ) :
    (∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p) ≤ N),k^D.card) ≤
      (N+1)*N^k:=by
  classical
  let S:=P.powerset.filter (fun D => (∏ p ∈ D,p) ≤ N)
  have hinj:Set.InjOn (fun D:Finset ℕ => ∏ p ∈ D,p) (↑S:Set (Finset ℕ)):=by
    intro D hD E hE heq
    exact xeH hP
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
      exact xmf D
        (fun p hp => hP p (mem_powerset.mp (mem_filter.mp hD).1 hp)) k
    _ = ∑ d ∈ S.image (fun D => ∏ p ∈ D,p),d^k:=(sum_image (f:=fun d:ℕ => d^k) hinj).symm
    _ ≤ ∑ d ∈ range (N+1),d^k:=sum_le_sum_of_subset hsub
    _ ≤ ∑ _d ∈ range (N+1),N^k:=by
      apply sum_le_sum
      intro d hd
      exact Nat.pow_le_pow_left (Nat.le_of_lt_succ (mem_range.mp hd)) k
    _ = _:=by simp
theorem xny (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (r:ℕ → ℕ) (k N:ℕ) (hr : ∀ p ∈ P,r p ≤ k) :
    (∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p) ≤ N),∏ p ∈ D,r p) ≤
      (N+1)*N^k:=by
  apply le_trans _ (xnx P hP k N)
  apply sum_le_sum
  intro D hD
  calc
    _ ≤ ∏ _p ∈ D,k:=Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
      hr p (mem_powerset.mp (mem_filter.mp hD).1 hp))
    _ = _:=by simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def rootEvents (P:Finset ℕ) (A : ∀ p:ℕ,Finset (ZMod p))
    (n:ℕ):Finset ℕ:=P.filter (fun p => (n:ZMod p) ∈ A p)
theorem xmD (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (A : ∀ p:ℕ,Finset (ZMod p)) {a b:ℕ} (hab:a ≤ b)
    {D:Finset ℕ} (hD:D ⊆ P) :
    |xbD (fun n:Ico a b => rootEvents P A n) (fun _ => 1)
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
  have hid:xbD (fun n:Ico a b => rootEvents P A n) (fun _ => 1)
      ((b:ℝ) - a) (fun p => ((A p).card:ℝ)/p) D =
      (∑ n ∈ Ico a b,if ∀ p ∈ D,(n:ZMod p) ∈ A p then (1:ℝ) else 0) -
        ((b:ℝ) - a) * ∏ p ∈ D,((A p).card:ℝ)/p:=by
    unfold xbD xdU
    simp_rw [hcond]
    rw [(Ico a b).sum_coe_sort (fun n:ℕ =>
      if ∀ p ∈ D,(n:ZMod p) ∈ A p then (1:ℝ) else 0)]
  rw [hid]
  exact xmh D (fun p hp => hP p (hD hp)) A hab
theorem xoT (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) {k:ℝ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ) (A : ∀ p:ℕ,Finset (ZMod p))
      (θ:ℕ → ℝ) (a b:ℕ) (z:ℝ),a ≤ b → 2 ≤ z →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z ∧ 2*k ≤ p) →
      (∀ p ∈ P,((A p).card:ℝ) ≤ k) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ n ∈ Ico a b,∏ p ∈ rootEvents P A n,θ p) ≤
        C*((b:ℝ) - a) *
          (∏ p ∈ P,(1 - ((A p).card:ℝ)/p+((A p).card:ℝ)/p*θ p)) +
        2 * ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ z),
          ∏ p ∈ D,((A p).card:ℝ):=by
  classical
  obtain ⟨C,hC,hbound⟩:=xoV hFord hM hk
  refine ⟨C,hC,?_⟩
  intro P A θ a b z hab hz hP hA hθ
  let E:=fun n:Ico a b => rootEvents P A n
  let g:=fun p => ((A p).card:ℝ)/p
  have hg : ∀ p ∈ P,0 ≤ g p ∧ g p ≤ 1/2 ∧ g p ≤ k/(p:ℝ):=by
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
  exact xmD P (fun p hp => (hP p hp).1) A hab
    (mem_powerset.mp (mem_filter.mp hD).1)
theorem xoU
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ) (A : ∀ p:ℕ,Finset (ZMod p))
      (θ:ℕ → ℝ) (a b Z:ℕ),a ≤ b → 2 ≤ Z →
      (∀ p ∈ P,p.Prime ∧ p ≤ Z ∧ 2*k ≤ p) →
      (∀ p ∈ P,(A p).card ≤ k) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ n ∈ Ico a b,∏ p ∈ rootEvents P A n,θ p) ≤
        C*((b:ℝ) - a) *
          (∏ p ∈ P,(1 - ((A p).card:ℝ)/p+((A p).card:ℝ)/p*θ p)) +
        2*(Z+1:ℝ)*(Z:ℝ)^k:=by
  obtain ⟨C,hC,hbound⟩:=xoT hFord hM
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
  have heq:P.powerset.filter (fun D => ((∏ p ∈ D,p:ℕ):ℝ) ≤ (Z:ℝ)) =
      P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ Z):=by
    ext D
    simp only [mem_filter,Nat.cast_le]
  rw [heq]
  exact_mod_cast xny P (fun p hp => (hP p hp).1)
    (fun p => (A p).card) k Z hA
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def xbk {α:Type*} (t:ℝ) (a x:α):ℝ:=
  if x = a then t else 1
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgn {α:Type*} (a x:α) {t:ℝ} (ht:0 ≤ t) :
    0 ≤ xbk t a x:=by
  classical
  unfold xbk
  split_ifs <;> positivity
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem primeProduct_dvd_iff (D:Finset ℕ) (hD : ∀ p ∈ D,p.Prime) (n:ℕ) :
    (∏ p ∈ D,p) ∣ n ↔ ∀ p ∈ D,p ∣ n:=by
  refine ⟨fun h p hp => (dvd_prod_of_mem id hp).trans h,?_⟩
  intro h
  by_cases hn:n = 0
  · simp [hn]
  have hsub:D ⊆ n.primeFactors:=fun p hp => (hD p hp).mem_primeFactors (h p hp) hn
  exact (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xao (B:ℕ):ℝ:=Real.log (xay B)
noncomputable def primePrefix (B:ℕ) (g:ℝ) (S:Finset ℕ):Finset ℕ:=
  if g < 1 then S.filter (fun p:ℕ => Real.log p ≤ (B:ℝ)^g) else S
noncomputable def xad (B i:ℕ):ℝ:=
  (2:ℝ)^i*Real.log (xac B)
def xaf (B L:ℕ) (τ C:ℝ) (S:Finset ℕ):Prop:=
  (∀ i ∈ Icc 1 L,(((i:ℝ)/L)/2 - τ)*xao B ≤
      (primePrefix B ((i:ℝ)/L) S).card ∧
    ((primePrefix B ((i:ℝ)/L) S).card:ℝ) ≤
      (((i:ℝ)/L)/2+τ)*xao B) ∧
  (∀ i:ℕ,(2/5:ℝ)*Real.log ((B:ℝ)/xad B i) - C ≤
    ((S.filter (fun p:ℕ => xad B i < Real.log p)).card:ℝ))
noncomputable def xaj (B n:ℕ):Finset ℕ:=
  (xaa B).filter (fun p => p ∣ n)
noncomputable def xcn (B:ℕ) (S:Finset ℕ):ℝ:=
  xay B^(1/2:ℝ)*(1/2:ℝ)^S.card
open Classical in
noncomputable def xbQ (B L:ℕ) (τ C:ℝ) (S:Finset ℕ):ℝ:=
  if xaf B L τ C S then xcn B S else 0
open Classical in
noncomputable def xax (B L:ℕ) (τ C:ℝ) (n:ℕ):ℝ:=
  if xaf B L τ C (xaj B n) then xag B n else 0
theorem xdt (B L:ℕ) (τ C:ℝ) (S:Finset ℕ) :
    0 ≤ xbQ B L τ C S:=by
  unfold xbQ xcn
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (by unfold xay; positivity) _) (by positivity)
  · rfl
theorem xde (B L:ℕ) (τ C:ℝ) (n:ℕ) :
    0 ≤ xax B L τ C n:=by
  unfold xax
  split_ifs
  · exact xbm _ _
  · rfl
theorem xei {B n:ℕ} (hn:n ≠ 0) :
    xaj B n = n.primeFactors ∩ xaa B:=by
  classical
  ext p
  simp only [xaj,mem_filter,mem_inter]
  constructor
  · rintro ⟨hp,hpn⟩
    exact ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.mem_primeFactors hpn hn,hp⟩
  · rintro ⟨hp,hP⟩
    exact ⟨hP,(Nat.mem_primeFactors.mp hp).2.1⟩
theorem xfX (B:ℕ) (g:ℝ) (S T:Finset ℕ) :
    primePrefix B g (S ∩ T) = S ∩ primePrefix B g T:=by
  classical
  unfold primePrefix
  split_ifs
  · ext p
    simp only [mem_filter,mem_inter]
    tauto
  · rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xcm (Q:Finset ℕ) (n:ℕ):ℕ:=
  (n.primeFactors ∩ Q).card
noncomputable def xbT (Q:Finset ℕ) (s:ℝ) (p:ℕ):ℝ:=
  if p ∈ Q then (1/2:ℝ)*Real.exp s else 1/2
noncomputable def xcP (B:ℕ) (Q:Finset ℕ) (s:ℝ) (n:ℕ):ℝ:=
  xag B n*Real.exp (s*xcm Q n)
noncomputable def xbz (P:ℕ) (Q:Finset ℕ) (s:ℝ) (p:ℕ):ℝ:=
  if p ≤ P then 0 else xbT Q s p
theorem xfA {B n:ℕ} (hn:n ≠ 0) (g:ℝ) :
    (primePrefix B g (xaj B n)).card =
      xcm (primePrefix B g (xaa B)) n:=by
  rw [xei hn,xfX]
  rfl
theorem xjs {B n:ℕ} (hn:n ≠ 0) (Y:ℝ) :
    ((xaj B n).filter (fun p:ℕ => Y < Real.log p)).card =
      xcm ((xaa B).filter (fun p:ℕ => Y < Real.log p)) n:=by
  classical
  rw [xei hn]
  congr 1
  ext p
  simp only [mem_filter,mem_inter]
  tauto
@[simp] theorem xek (B:ℕ):xag B 0 = 0:=by
  simp [xag,xaz,xaK]
theorem xeT (Q:Finset ℕ) {s:ℝ} (hs:Real.exp s ≤ 2) (p:ℕ) :
    0 ≤ xbT Q s p ∧ xbT Q s p ≤ 1:=by
  unfold xbT
  split_ifs <;> constructor <;> nlinarith [Real.exp_pos s]
theorem xdX (P:ℕ) (Q:Finset ℕ) {s:ℝ} (hs:Real.exp s ≤ 2) (p:ℕ) :
    0 ≤ xbz P Q s p ∧ xbz P Q s p ≤ 1:=by
  unfold xbz
  split_ifs
  · norm_num
  · exact xeT Q hs p
theorem xow (S Q:Finset ℕ) (s:ℝ) :
    (∏ p ∈ S,xbT Q s p) =
      (1/2:ℝ)^S.card*Real.exp (s*(S ∩ Q).card):=by
  classical
  have heq (p:ℕ):xbT Q s p =
      (1/2:ℝ)*(if p ∈ Q then Real.exp s else 1):=by
    by_cases hp:p ∈ Q <;> simp [xbT,hp]
  have hfilter:S.filter (fun p => p ∈ Q) = S ∩ Q:=by ext p; simp
  simp_rw [heq]
  rw [prod_mul_distrib,prod_const,← prod_filter,hfilter,prod_const,← Real.exp_nat_mul]
  congr 2; ring
theorem xov (B Z:ℕ) (Q:Finset ℕ) {s:ℝ}
    (hs:Real.exp s ≤ 2) (n:ℕ) :
    xcP B Q s n ≤ xaI B *
      ∏ p ∈ xaS Z,xbk (xbz (xac B) Q s p) 0 (n:ZMod p):=by
  classical
  have hnonneg:0 ≤ xaI B *
      ∏ p ∈ xaS Z,xbk (xbz (xac B) Q s p) 0 (n:ZMod p):=
    mul_nonneg (xcv _) (prod_nonneg (fun p _ =>
      xgn _ _ (xdX _ Q hs p).1))
  by_cases hd:Disjoint n.primeFactors (Nat.primesLE (xac B))
  · by_cases hsq:Squarefree n
    · have hcard:ArithmeticFunction.cardFactors n = n.primeFactors.card:=by
        calc
          _ = ArithmeticFunction.cardFactors (∏ p ∈ n.primeFactors,p):=
            congrArg ArithmeticFunction.cardFactors (Nat.prod_primeFactors_of_squarefree hsq).symm
          _ = _:=xeG _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
      have heq (p:ℕ) (hp:p ∈ xaS Z) :
          xbk (xbz (xac B) Q s p) 0 (n:ZMod p) =
            if p ∣ n then xbT Q s p else 1:=by
        have hpprime:=(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
        by_cases hpn:p ∣ n
        · have hpP : ¬p ≤ xac B:=by
            intro h
            exact disjoint_left.mp hd (hpprime.mem_primeFactors hpn hsq.ne_zero)
              (Nat.mem_primesLE.mpr ⟨h,hpprime⟩)
          simp [xbk,ZMod.natCast_eq_zero_iff,hpn,xbz,hpP]
        · simp [xbk,ZMod.natCast_eq_zero_iff,hpn]
      have hsub:(xaS Z).filter (fun p => p ∣ n) ⊆ n.primeFactors:=by
        intro p hp
        have hmem:=mem_filter.mp hp
        exact (Nat.mem_primesLE.mp (mem_filter.mp hmem.1).1).2.mem_primeFactors hmem.2 hsq.ne_zero
      have hprod:(∏ p ∈ n.primeFactors,xbT Q s p) ≤
          ∏ p ∈ (xaS Z).filter (fun p => p ∣ n),xbT Q s p:=
        prod_le_prod_of_subset_of_le_one hsub
          (fun p _ => (xeT Q hs p).1)
          (fun p _ _ => (xeT Q hs p).2)
      have htprod:=xow n.primeFactors Q s
      rw [htprod] at hprod
      have hbound:=mul_le_mul_of_nonneg_left hprod (xcv B)
      simpa only [xcP,xag,xaz,
        ArithmeticFunction.coe_mk,if_pos hd,xaK,if_pos hsq,
        hcard,xcm,mul_assoc,prod_congr rfl heq,← prod_filter] using hbound
    · simpa [xcP,xag,xaz,xaK,hd,hsq] using hnonneg
  · simpa [xcP,xag,xaz,hd] using hnonneg
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xaM (P Z:ℕ) (Q:Finset ℕ):ℝ:=
  ∑ p ∈ (xaS Z).filter (fun p => P < p ∧ p ∈ Q),1/(p:ℝ)
noncomputable def xdW (P Z:ℕ) (Q:Finset ℕ) (s:ℝ):ℝ:=
  ∏ p ∈ xaS Z,(1 - (1 - xbz P Q s p)/p)
theorem xox (P Z:ℕ) (Q:Finset ℕ) {s:ℝ}
    (hs:Real.exp s ≤ 2) :
    xdW P Z Q s ≤ xcb P Z *
      Real.exp (((Real.exp s - 1)/2)*xaM P Z Q+4):=by
  classical
  let S:=xaS Z
  let x:=fun p => (1 - xbz P Q s p)/(p:ℝ)
  let y:=xaZ P
  have hp (p:ℕ) (h:p ∈ S):p.Prime:=(Nat.mem_primesLE.mp (mem_filter.mp h).1).2
  have hx (p:ℕ) (h:p ∈ S):0 ≤ x p ∧ x p ≤ 1/2:=by
    have htheta:=xdX P Q hs p
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hp p h).two_le
    have hp0:(0:ℝ) < p:=by linarith
    dsimp [x]
    constructor
    · exact div_nonneg (by linarith) hp0.le
    · apply (div_le_iff₀ hp0).mpr
      linarith
  have hy (p:ℕ) (h:p ∈ S):0 ≤ y p ∧ y p ≤ 1/2:=by
    have hb:=xdf P p (hp p h)
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hp p h).two_le
    exact ⟨hb.1,hb.2.1.trans (one_div_le_one_div_of_le (by norm_num) hp2)⟩
  have hquad (f:ℕ → ℝ) (hf : ∀ p ∈ S,0 ≤ f p ∧ f p ≤ 1/(p:ℝ)) :
      ∑ p ∈ S,f p^2 ≤ 1:=by
    calc
      _ ≤ ∑ p ∈ S,1/(p:ℝ)^2:=by
        apply sum_le_sum
        intro p h
        simpa only [one_div_pow] using pow_le_pow_left₀ (hf p h).1 (hf p h).2 2
      _ ≤ 1:=by
        simpa using xcO S (by norm_num:(1:ℕ) ≠ 0)
          (fun p h => (hp p h).one_lt)
  have hxq:=hquad x (fun p h => ⟨(hx p h).1,by
    dsimp [x]
    exact div_le_div_of_nonneg_right (by linarith [(xdX P Q hs p).1]) (Nat.cast_nonneg p)⟩)
  have hyq:=hquad y (fun p h => ⟨(hy p h).1,(xdf P p (hp p h)).2.1⟩)
  have hxe:=xep S x hx
  have hye:=xep S y hy
  have hlin:(∑ p ∈ S,y p) - (∑ p ∈ S,x p) =
      ((Real.exp s - 1)/2)*xaM P Z Q:=by
    rw [← sum_sub_distrib]
    unfold xaM
    rw [sum_filter,mul_sum]
    apply sum_congr rfl
    intro p h
    by_cases hP:p ≤ P
    · have hn : ¬P < p:=by omega
      simp [x,y,xaZ,xcN,xbz,hP,hn]
    · have hP' : P < p:=by omega
      by_cases hQ:p ∈ Q <;>
        simp [x,y,xaZ,xcN,xbz,xbT,hP,hP',hQ]
      ring
  have hlog:Real.log (∏ p ∈ S,(1 - x p)) ≤
      Real.log (∏ p ∈ S,(1 - y p)) +
        ((Real.exp s - 1)/2)*xaM P Z Q+4:=by
    have hxe':=(abs_le.mp hxe).2
    have hye':=(abs_le.mp hye).1
    linarith
  have hxprod:0 < ∏ p ∈ S,(1 - x p):=
    prod_pos (fun p h => by linarith [(hx p h).2])
  have hyprod:0 < ∏ p ∈ S,(1 - y p):=
    prod_pos (fun p h => by linarith [(hy p h).2])
  calc
    _ = Real.exp (Real.log (∏ p ∈ S,(1 - x p))):=(Real.exp_log hxprod).symm
    _ ≤ Real.exp (Real.log (∏ p ∈ S,(1 - y p)) +
        ((Real.exp s - 1)/2)*xaM P Z Q+4):=Real.exp_le_exp.mpr hlog
    _ = _:=by rw [add_assoc,Real.exp_add,Real.exp_log hyprod]; rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem xcV:Tendsto xao atTop atTop:=
  Real.tendsto_log_atTop.comp xec
theorem xci (B:ℕ) :
    Real.log (xac B) = 1000*Real.log B:=by
  simp [xac,Nat.cast_pow,Real.log_pow]
theorem xhU {B:ℕ} (hB:1 < B) :
    xao B = Real.log B - Real.log 1000 - Real.log (Real.log B):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hlog:0 < Real.log B:=Real.log_pos (by exact_mod_cast hB)
  rw [xao,xay,Real.log_div hB0.ne' (mul_pos (by norm_num) hlog).ne',
    Real.log_mul (by norm_num:(1000:ℝ) ≠ 0) hlog.ne']
  ring
theorem xfM :
    Tendsto (fun B:ℕ => Real.log (Real.log (xac B))/Real.log B) atTop (𝓝 0):=by
  have hlog:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop:Tendsto (fun B:ℕ => (B:ℝ)) atTop atTop)
  have hsmall:=Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
  have hconst:Tendsto (fun B:ℕ => Real.log 1000/Real.log B) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hlog
  have h:=hconst.add hsmall
  norm_num only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with B hB
  have hl:0 < Real.log B:=Real.log_pos (by exact_mod_cast hB)
  rw [xci,Real.log_mul (by norm_num:(1000:ℝ) ≠ 0) hl.ne',add_div]
  rfl
theorem xhT :
    Tendsto (fun B:ℕ => xao B/Real.log B) atTop (𝓝 1):=by
  have h:=(tendsto_const_nhds:Tendsto (fun _:ℕ => (1:ℝ)) atTop (𝓝 1)).sub xfM
  norm_num only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with B hB
  have hl:0 < Real.log B:=Real.log_pos (by exact_mod_cast hB)
  rw [xhU hB,xci,
    Real.log_mul (by norm_num:(1000:ℝ) ≠ 0) hl.ne']
  field_simp
  ring
theorem xfN :
    Tendsto (fun B:ℕ => Real.log B/xao B) atTop (𝓝 1):=by
  have h:=xhT.inv₀ (by norm_num:(1:ℝ) ≠ 0)
  simpa only [inv_div,inv_one] using h
theorem xlm :
    Tendsto (fun B:ℕ => Real.log (Real.log (xac B))/xao B) atTop (𝓝 0):=by
  have h:=xfM.mul xfN
  norm_num only [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with B hB
  have hl:Real.log B ≠ 0:=(Real.log_pos (by exact_mod_cast hB)).ne'
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xhP {c g:ℝ} (hc:0 < c) (hg:0 < g) :
    ∀ᶠ B:ℕ in atTop,(xac B:ℝ) ≤ Real.exp (c*(B:ℝ)^g):=by
  have hlim:Tendsto (fun B:ℕ => (1000/c)*(Real.log B/(B:ℝ)^g)) atTop (𝓝 0):=by
    simpa only [mul_zero,Function.comp_def] using
      ((isLittleO_log_rpow_atTop hg).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul (1000/c)
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 1] with B hsmall hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hpow:0 < (B:ℝ)^g:=Real.rpow_pos_of_pos hB0 g
  have hsmall' : 1000*Real.log B ≤ c*(B:ℝ)^g:=by
    have hh:(1000*Real.log B)/(c*(B:ℝ)^g) ≤ 1:=by
      convert! hsmall using 1; field_simp
    exact (div_le_one (mul_pos hc hpow)).mp hh
  have hP:(0:ℝ) < xac B:=by
    exact_mod_cast pow_pos (by omega:0 < B) 1000
  calc
    _ = Real.exp (Real.log (xac B)):=(Real.exp_log hP).symm
    _ ≤ _:=Real.exp_le_exp.mpr (by simpa only [xci] using hsmall')
theorem xgl
    (hM:PublishedInputs.xae) {c g:ℝ}
    (hc:0 < c) (hg:0 < g) :
    Tendsto (fun B:ℕ =>
      (∑ p ∈ xau (Real.exp (c*(B:ℝ)^g)) (xac B),1/(p:ℝ)) /
        xao B) atTop (𝓝 g):=by
  obtain ⟨M,hrem⟩:=xmc hM
  have hpow:Tendsto (fun B:ℕ => c*(B:ℝ)^g) atTop atTop:=
    ((tendsto_rpow_atTop hg).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have hupper:=Real.tendsto_exp_atTop.comp hpow
  have hcut:Tendsto (fun B:ℕ => (xac B:ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp xba
  have herr:Tendsto (fun B:ℕ =>
      ((xbc (Real.exp (c*(B:ℝ)^g)) - Real.log (Real.log (Real.exp (c*(B:ℝ)^g)))) -
        (xbc (xac B) - Real.log (Real.log (xac B)))) /
          xao B) atTop (𝓝 0):=
    ((hrem.comp hupper).sub (hrem.comp hcut)).div_atTop xcV
  have hconst:Tendsto (fun B:ℕ => Real.log c/xao B) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop xcV
  have hmain:=(hconst.add (xfN.const_mul g)).sub
    xlm
  have h:=herr.add hmain
  norm_num only [zero_add,mul_one,sub_zero] at h
  apply h.congr'
  filter_upwards [xhP hc hg,eventually_gt_atTop 1] with B hPY hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  rw [xfL (Nat.cast_nonneg _) hPY,Real.log_exp,
    Real.log_mul hc.ne' (Real.rpow_pos_of_pos hB0 g).ne',Real.log_rpow hB0]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xmw
    (hM:PublishedInputs.xae) {c:ℝ} (hc:0 < c) :
    ∃ K:ℝ,0 ≤ K ∧ ∀ B X Y:ℝ,0 < B → 2 ≤ X → c*B ≤ Real.log X → 1 ≤ Y →
      Real.log (B/Y) - K ≤ ∑ p ∈ xau X (Real.exp Y),1/(p:ℝ):=by
  obtain ⟨C,hC,hm⟩:=xeI hM
  refine ⟨2*C + |Real.log c|,by positivity,?_⟩
  intro B X Y hB hX hlog hY
  have hX0:0 < X:=by linarith
  have hY0:0 < Y:=by linarith
  have hEY:2 ≤ Real.exp Y:=by
    calc
      (2:ℝ) ≤ Real.exp 1:=by linarith [Real.add_one_le_exp (1:ℝ)]
      _ ≤ _:=Real.exp_le_exp.mpr hY
  have hlogB:Real.log (c*B) = Real.log c+Real.log B:=
    Real.log_mul hc.ne' hB.ne'
  by_cases hYX:Real.exp Y ≤ X
  · have hlogXY:Y ≤ Real.log X:=by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos Y) hYX
    have hlogX1:1 ≤ Real.log X:=hY.trans hlogXY
    have herr:=hm (Real.exp Y) X hEY hYX
    rw [Real.log_exp] at herr
    have hCY:C/Y ≤ C:=div_le_self hC hY
    have hCX:C/Real.log X ≤ C:=div_le_self hC hlogX1
    have hcompare:Real.log c+Real.log B ≤ Real.log (Real.log X):=by
      rw [← hlogB]
      exact Real.log_le_log (mul_pos hc hB) hlog
    rw [Real.log_div hB.ne' hY0.ne']
    have hlo:=(abs_le.mp herr).1
    have habs:=neg_abs_le (Real.log c)
    linarith
  · have hXY:X < Real.exp Y:=lt_of_not_ge hYX
    have hlogXY:Real.log X < Y:=by
      simpa only [Real.log_exp] using Real.log_lt_log hX0 hXY
    have hcompare:Real.log c+Real.log B ≤ Real.log Y:=by
      rw [← hlogB]
      exact Real.log_le_log (mul_pos hc hB) (hlog.trans hlogXY.le)
    have hsum:0 ≤ ∑ p ∈ xau X (Real.exp Y),1/(p:ℝ):=
      sum_nonneg (fun _ _ => by positivity)
    rw [Real.log_div hB.ne' hY0.ne']
    have habs:=neg_abs_le (Real.log c)
    linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xkE (P Z:ℕ) {U:ℝ} (hP:6 ≤ P)
    (hU:0 ≤ U) (hUZ:U ≤ Z) :
    (xaS Z).filter (fun p => P < p ∧ p ∈ xau U P) = xau U P:=by
  classical
  ext p
  constructor
  · intro hp
    exact (mem_filter.mp hp).2.2
  · intro hp
    obtain ⟨hpU,hpP⟩:=mem_filter.mp hp
    obtain ⟨hpU,hprime⟩:=Nat.mem_primesLE.mp hpU
    have hpZ:p ≤ Z:=by
      have hpr:(p:ℝ) ≤ U:=(Nat.le_floor_iff hU).mp hpU
      exact_mod_cast hpr.trans hUZ
    have hPp:P < p:=by exact_mod_cast hpP
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpZ,hprime⟩,by omega⟩,⟨hPp,hp⟩⟩
theorem xkC (P Z:ℕ) {U:ℝ} (hP:6 ≤ P) (hZU:(Z:ℝ) ≤ U) :
    (xaS Z).filter (fun p => P < p ∧ p ∈ xau U P) = xau Z P:=by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨hpS,hpP,_⟩:=mem_filter.mp hp
    obtain ⟨hpZ,_⟩:=mem_filter.mp hpS
    apply mem_filter.mpr
    refine ⟨?_,?_⟩
    · simpa only [Nat.floor_natCast] using hpZ
    · exact_mod_cast hpP
  · intro hp
    obtain ⟨hpZ,hpP⟩:=mem_filter.mp hp
    rw [Nat.floor_natCast] at hpZ
    obtain ⟨hpZ,hprime⟩:=Nat.mem_primesLE.mp hpZ
    have hPp:P < p:=by exact_mod_cast hpP
    have hpU:p ≤ ⌊U⌋₊:=Nat.le_floor ((by exact_mod_cast hpZ:(p:ℝ) ≤ Z).trans hZU)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpZ,hprime⟩,by omega⟩,
      ⟨hPp,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpU,hprime⟩,hpP⟩⟩⟩
theorem xlW {B:ℕ} (hB:1 ≤ B) {g:ℝ} (hg:g < 1) :
    primePrefix B g (xaa B) =
      xau (Real.exp ((B:ℝ)^g)) (xac B):=by
  classical
  have hB1:(1:ℝ) ≤ B:=by exact_mod_cast hB
  have hpower:(B:ℝ)^g ≤ 4*B:=by
    have h:=Real.rpow_le_rpow_of_exponent_le hB1 hg.le
    rw [Real.rpow_one] at h
    linarith
  have hupper:Real.exp ((B:ℝ)^g) ≤ xaY B:=Real.exp_le_exp.mpr hpower
  rw [primePrefix,if_pos hg]
  ext p
  constructor
  · intro hp
    obtain ⟨hpP,hplog⟩:=mem_filter.mp hp
    obtain ⟨hpU,hpCut⟩:=mem_filter.mp hpP
    obtain ⟨_,hprime⟩:=Nat.mem_primesLE.mp hpU
    have hp0:(0:ℝ) < p:=by exact_mod_cast hprime.pos
    have hpX:(p:ℝ) ≤ Real.exp ((B:ℝ)^g):=by
      simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr hplog
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpX,hprime⟩,hpCut⟩
  · intro hp
    obtain ⟨hpU,hpCut⟩:=mem_filter.mp hp
    obtain ⟨hpU,hprime⟩:=Nat.mem_primesLE.mp hpU
    have hp0:(0:ℝ) < p:=by exact_mod_cast hprime.pos
    have hpX:(p:ℝ) ≤ Real.exp ((B:ℝ)^g):=
      (Nat.le_floor_iff (Real.exp_pos _).le).mp hpU
    have hpUpper:p ≤ ⌊xaY B⌋₊:=Nat.le_floor (hpX.trans hupper)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpUpper,hprime⟩,hpCut⟩,?_⟩
    simpa only [Real.log_exp] using Real.log_le_log hp0 hpX
theorem xlQ {c g:ℝ} (hc:0 < c) (hg:g < 1) :
    ∀ᶠ B:ℕ in atTop,Real.exp ((B:ℝ)^g) ≤ xan c B:=by
  have hlim:Tendsto (fun B:ℕ => (B:ℝ)^g/B) atTop (𝓝 0):=by
    simpa only [Real.rpow_one,Function.comp_def] using
      (xfT hg).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_le_nhds (by linarith:(0:ℝ) < c/2)),
    xdg hc,eventually_gt_atTop 0] with B hsmall hcut hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hpow:(B:ℝ)^g ≤ Real.log (xan c B):=by
    have h:=(div_le_iff₀ hB0).mp hsmall
    exact h.trans hcut.2.2.1
  have hZ:(0:ℝ) < xan c B:=by exact_mod_cast (by omega:0 < xan c B)
  simpa only [Real.exp_log hZ] using Real.exp_le_exp.mpr hpow
theorem xot
    (hM:PublishedInputs.xae) {c g:ℝ}
    (hc:0 < c) (hc4:c ≤ 4) (hg:0 < g) (hg1:g ≤ 1) :
    Tendsto (fun B:ℕ =>
      xaM (xac B) (xan c B)
        (primePrefix B g (xaa B))/xao B) atTop (𝓝 g):=by
  by_cases hglt:g < 1
  · have h:=xgl hM (by norm_num:(0:ℝ) < 1) hg
    apply h.congr'
    filter_upwards [xlQ hc hglt,
      xba.eventually_ge_atTop 6,eventually_ge_atTop 1] with B hX hP hB
    rw [one_mul,xlW hB hglt]
    unfold xaM
    rw [xkE _ _ hP (Real.exp_pos _).le hX]
  · have hg_eq:g = 1:=le_antisymm hg1 (le_of_not_gt hglt)
    subst g
    have h:=xgl hM hc (by norm_num:(0:ℝ) < 1)
    apply h.congr'
    filter_upwards [xdg hc,xba.eventually_ge_atTop 6] with B hcut hP
    have hZU:(xan c B:ℝ) ≤ xaY B:=by
      refine hcut.2.2.2.trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_right hc4 (Nat.cast_nonneg B)
    simp only [Real.rpow_one,primePrefix,lt_self_iff_false,ite_false]
    unfold xaM xaa
    rw [xkC _ _ hP hZU]
    simp only [xau,Nat.floor_natCast,xan]
open Classical in
theorem xor (B Z:ℕ) {Y:ℝ} (hP:6 ≤ xac B)
    (hZU:(Z:ℝ) ≤ xaY B) (hY:Real.log (xac B) ≤ Y) :
    (xaS Z).filter (fun p => xac B < p ∧
      p ∈ (xaa B).filter (fun p:ℕ => Y < Real.log p)) =
        xau Z (Real.exp Y):=by
  have hP0:(0:ℝ) < xac B:=by exact_mod_cast (by omega:0 < xac B)
  have hPY:(xac B:ℝ) ≤ Real.exp Y:=by
    simpa only [Real.exp_log hP0] using Real.exp_le_exp.mpr hY
  ext p
  constructor
  · intro hp
    obtain ⟨hpS,_hpP,hpQ⟩:=mem_filter.mp hp
    obtain ⟨hpZ,_⟩:=mem_filter.mp hpS
    obtain ⟨hpZ,hprime⟩:=Nat.mem_primesLE.mp hpZ
    have hp0:(0:ℝ) < p:=by exact_mod_cast hprime.pos
    have hYp:=(mem_filter.mp hpQ).2
    have hxp:Real.exp Y < (p:ℝ):=by
      simpa only [Real.exp_log hp0] using Real.exp_lt_exp.mpr hYp
    exact mem_filter.mpr ⟨by simpa only [Nat.floor_natCast] using Nat.mem_primesLE.mpr ⟨hpZ,hprime⟩,hxp⟩
  · intro hp
    obtain ⟨hpZ,hxp⟩:=mem_filter.mp hp
    rw [Nat.floor_natCast] at hpZ
    obtain ⟨hpZ,hprime⟩:=Nat.mem_primesLE.mp hpZ
    have hp0:(0:ℝ) < p:=by exact_mod_cast hprime.pos
    have hpP:xac B < p:=by exact_mod_cast (hPY.trans_lt hxp)
    have hpU:p ≤ ⌊xaY B⌋₊:=Nat.le_floor ((by exact_mod_cast hpZ:(p:ℝ) ≤ Z).trans hZU)
    have hlog:Y < Real.log p:=by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos Y) hxp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpZ,hprime⟩,by omega⟩,
      hpP,mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpU,hprime⟩,by exact_mod_cast hpP⟩,hlog⟩⟩
theorem xou
    (hM:PublishedInputs.xae) {c:ℝ} (hc:0 < c) (hc4:c ≤ 4) :
    ∃ K:ℝ,0 ≤ K ∧ ∀ᶠ B:ℕ in atTop,∀ Y:ℝ,Real.log (xac B) ≤ Y →
      Real.log ((B:ℝ)/Y) - K ≤ xaM (xac B) (xan c B)
        ((xaa B).filter (fun p:ℕ => Y < Real.log p)):=by
  classical
  obtain ⟨K,hK,hbound⟩:=xmw hM (by linarith:0 < c/2)
  refine ⟨K,hK,?_⟩
  have hloglarge : ∀ᶠ B:ℕ in atTop,1 ≤ Real.log (xac B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xba)).eventually_ge_atTop 1
  filter_upwards [xdg hc,xba.eventually_ge_atTop 6,
    hloglarge,eventually_gt_atTop 0] with B hcut hP hlog hB
  intro Y hY
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hZU:(xan c B:ℝ) ≤ xaY B:=
    hcut.2.2.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc4 hB0.le))
  unfold xaM
  rw [xor B _ hP hZU hY]
  exact hbound B (xan c B) Y hB0 (by exact_mod_cast hcut.1) hcut.2.2.1 (hlog.trans hY)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xjZ {τ:ℝ} (hτ:0 < τ) :
    ∃ s:ℝ,0 < s ∧ s ≤ τ ∧ s ≤ 1/10 ∧ Real.exp s ≤ 2 ∧ Real.exp (-s) ≤ 2 ∧
      ∀ g:ℝ,0 ≤ g → g ≤ 1 →
        -s*τ+(g/2)*(Real.exp s - 1 - s) ≤ -s*τ/2 ∧
        -s*τ+(g/2)*(Real.exp (-s) - 1+s) ≤ -s*τ/2:=by
  let s:=min τ (1/10:ℝ)
  have hs:0 < s:=lt_min hτ (by norm_num)
  have hsτ:s ≤ τ:=min_le_left _ _
  have hs1:s ≤ 1/10:=min_le_right _ _
  have hp:=Real.abs_exp_sub_one_sub_id_le (show |s| ≤ 1 by rw [abs_of_pos hs]; linarith)
  have hn:=Real.abs_exp_sub_one_sub_id_le (show |-s| ≤ 1 by rw [abs_neg,abs_of_pos hs]; linarith)
  have hp0:0 ≤ Real.exp s - 1 - s:=by linarith [Real.add_one_le_exp s]
  have hn0:0 ≤ Real.exp (-s) - 1+s:=by linarith [Real.add_one_le_exp (-s)]
  have hp2:=(abs_le.mp hp).2
  have hn2:=(abs_le.mp hn).2
  refine ⟨s,hs,hsτ,hs1,?_,?_,?_⟩
  · nlinarith [sq_nonneg (s - 1/10)]
  · calc
      Real.exp (-s) ≤ Real.exp 0:=Real.exp_le_exp.mpr (by linarith)
      _ ≤ 2:=by norm_num
  · intro g hg hg1
    have hst:=mul_nonneg hs.le (sub_nonneg.mpr hsτ)
    constructor
    · have hmul:=mul_nonneg (sub_nonneg.mpr hg1) hp0
      nlinarith
    · have hmul:=mul_nonneg (sub_nonneg.mpr hg1) hn0
      nlinarith
theorem xos :
    0 < (1/2:ℝ)*(1 - Real.exp (-(1/10:ℝ))) - (2/5:ℝ)*(1/10):=by
  have h:=(abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |-(1/10:ℝ)| ≤ 1 by norm_num))).2
  norm_num at h ⊢
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xkD (S:Finset ℕ) {r w:ℝ}
    (hr:1 < r) (hw:0 ≤ w) (hcap : ∀ i ∈ S,w*r^i ≤ 1) :
    (∑ i ∈ S,w*r^i) ≤ r/(r - 1):=by
  classical
  by_cases hS:S.Nonempty
  · let m:=S.max' hS
    have hm:m ∈ S:=S.max'_mem hS
    have hsub:S ⊆ range (m+1):=by
      intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (S.le_max' i hi))
    have hsum:(∑ i ∈ range (m+1),w*r^i)*(r - 1) = w*(r^(m+1) - 1):=by
      rw [← mul_sum,mul_assoc,geom_sum_mul]
    have hlast:=hcap m hm
    calc
      _ ≤ ∑ i ∈ range (m+1),w*r^i:=sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ r/(r - 1):=by
        apply (le_div_iff₀ (sub_pos.mpr hr)).mpr
        rw [hsum,pow_succ]
        have h:=mul_le_mul_of_nonneg_right hlast (by linarith:0 ≤ r)
        nlinarith
  · have he:S = ∅:=not_nonempty_iff_eq_empty.mp hS
    simp only [he,sum_empty]
    positivity
theorem xfD (S:Finset ℕ) {B Y a:ℝ}
    (hB:0 < B) (hY:0 ≤ Y) (ha:0 < a)
    (hcap : ∀ i ∈ S,(2:ℝ)^i*Y ≤ B) :
    (∑ i ∈ S,(((2:ℝ)^i*Y)/B)^a) ≤
      (2:ℝ)^a/((2:ℝ)^a - 1):=by
  have heq (i:ℕ):(((2:ℝ)^i*Y)/B)^a =
      (Y/B)^a*((2:ℝ)^a)^i:=by
    rw [mul_div_assoc,Real.mul_rpow (by positivity) (div_nonneg hY hB.le),
      ← Real.rpow_pow_comm (by norm_num:(0:ℝ) ≤ 2)]
    ring
  simp_rw [heq]
  apply xkD S (Real.one_lt_rpow (by norm_num) ha) (Real.rpow_nonneg (div_nonneg hY hB.le) _)
  intro i hi
  rw [← heq]
  have hle:((2:ℝ)^i*Y)/B ≤ 1:=(div_le_one hB).mpr (hcap i hi)
  have h:=Real.rpow_le_rpow (by positivity:0 ≤ ((2:ℝ)^i*Y)/B) hle ha.le
  simpa only [Real.one_rpow] using h
noncomputable def tailSaving:ℝ:=(1/2:ℝ)*(1 - Real.exp (-(1/10:ℝ))) - (2/5:ℝ)*(1/10)
theorem xgP:0 < tailSaving:=xos
theorem xoo {B Y M K C:ℝ}
    (hB:0 < B) (hY:0 < Y) (hM:Real.log (B/Y) - K ≤ M) :
    Real.exp ((1/10:ℝ)*((2/5:ℝ)*Real.log (B/Y) - C) +
      ((Real.exp (-(1/10:ℝ)) - 1)/2)*M) ≤
    Real.exp (K*((1 - Real.exp (-(1/10:ℝ)))/2)) *
      Real.exp (-(1/10:ℝ)*C)*(Y/B)^tailSaving:=by
  have hexp:Real.exp (-(1/10:ℝ)) ≤ 1:=by
    calc
      _ ≤ Real.exp 0:=Real.exp_le_exp.mpr (by norm_num)
      _ = 1:=Real.exp_zero
  have hm:=mul_le_mul_of_nonpos_left hM (show (Real.exp (-(1/10:ℝ)) - 1)/2 ≤ 0 by linarith)
  have hlog:Real.log (Y/B) = -Real.log (B/Y):=by
    rw [Real.log_div hY.ne' hB.ne',Real.log_div hB.ne' hY.ne']
    ring
  rw [Real.rpow_def_of_pos (div_pos hY hB),← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [hlog]
  unfold tailSaving
  nlinarith
theorem xjX (S:Finset ℕ) {B Y K C:ℝ}
    (hB:0 < B) (hY:0 < Y) (M:ℕ → ℝ)
    (hM : ∀ i ∈ S,Real.log (B/((2:ℝ)^i*Y)) - K ≤ M i)
    (hcap : ∀ i ∈ S,(2:ℝ)^i*Y ≤ B) :
    (∑ i ∈ S,Real.exp ((1/10:ℝ)*((2/5:ℝ)*Real.log (B/((2:ℝ)^i*Y)) - C) +
      ((Real.exp (-(1/10:ℝ)) - 1)/2)*M i)) ≤
      (Real.exp (K*((1 - Real.exp (-(1/10:ℝ)))/2)) *
        ((2:ℝ)^tailSaving/((2:ℝ)^tailSaving - 1)))*Real.exp (-(1/10:ℝ)*C):=by
  calc
    _ ≤ ∑ i ∈ S,Real.exp (K*((1 - Real.exp (-(1/10:ℝ)))/2)) *
        Real.exp (-(1/10:ℝ)*C)*(((2:ℝ)^i*Y)/B)^tailSaving:=
      sum_le_sum (fun i hi => xoo hB (by positivity) (hM i hi))
    _ = (Real.exp (K*((1 - Real.exp (-(1/10:ℝ)))/2))*Real.exp (-(1/10:ℝ)*C)) *
        ∑ i ∈ S,(((2:ℝ)^i*Y)/B)^tailSaving:=by rw [mul_sum]
    _ ≤ _:=by
      have h:(Real.exp (K*((1 - Real.exp (-(1/10:ℝ)))/2))*Real.exp (-(1/10:ℝ)*C)) *
          (∑ i ∈ S,(((2:ℝ)^i*Y)/B)^tailSaving) ≤
          (Real.exp (K*((1 - Real.exp (-(1/10:ℝ)))/2))*Real.exp (-(1/10:ℝ)*C)) *
          ((2:ℝ)^tailSaving/((2:ℝ)^tailSaving - 1)):=
        mul_le_mul_of_nonneg_left (xfD S hB hY.le xgP hcap) (by positivity)
      convert! h using 1; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xck (B:ℕ) (c g τ s:ℝ):ℝ:=
  Real.exp (-s*(g/2+τ)*xao B+((Real.exp s - 1)/2) *
    xaM (xac B) (xan c B) (primePrefix B g (xaa B)))
noncomputable def xcj (B:ℕ) (c g τ s:ℝ):ℝ:=
  Real.exp (s*(g/2 - τ)*xao B+((Real.exp (-s) - 1)/2) *
    xaM (xac B) (xan c B) (primePrefix B g (xaa B)))
theorem xha
    (hM:PublishedInputs.xae) {τ:ℝ} (hτ:0 < τ) :
    ∃ s:ℝ,0 < s ∧ s ≤ 1/10 ∧ Real.exp s ≤ 2 ∧ Real.exp (-s) ≤ 2 ∧
      ∀ c g:ℝ,0 < c → c ≤ 4 → 0 < g → g ≤ 1 →
        Tendsto (fun B => xck B c g τ s) atTop (𝓝 0) ∧
        Tendsto (fun B => xcj B c g τ s) atTop (𝓝 0):=by
  obtain ⟨s,hs,_hsτ,hs1,he,hen,hmargin⟩:=xjZ hτ
  refine ⟨s,hs,hs1,he,hen,?_⟩
  intro c g hc hc4 hg hg1
  let m:=fun B => xaM (xac B) (xan c B) (primePrefix B g (xaa B))
  have hm:Tendsto (fun B => m B/xao B) atTop (𝓝 g):=
    xot hM hc hc4 hg hg1
  have hpos : -s*(g/2+τ)+((Real.exp s - 1)/2)*g < 0:=by
    have h:=(hmargin g hg.le hg1).1
    nlinarith [mul_pos hs hτ]
  have hneg:s*(g/2 - τ)+((Real.exp (-s) - 1)/2)*g < 0:=by
    have h:=(hmargin g hg.le hg1).2
    nlinarith [mul_pos hs hτ]
  have hℓ : ∀ᶠ B:ℕ in atTop,xao B ≠ 0:=
    (xcV.eventually_gt_atTop 0).mono (fun _ h => ne_of_gt h)
  constructor
  · have hlim:=(hm.const_mul ((Real.exp s - 1)/2)).const_add (-s*(g/2+τ))
    have hprod:=hlim.neg_mul_atTop hpos xcV
    apply Real.tendsto_exp_atBot.comp (hprod.congr' ?_)
    filter_upwards [hℓ] with B hB
    dsimp [xck,m]
    field_simp
  · have hlim:=(hm.const_mul ((Real.exp (-s) - 1)/2)).const_add (s*(g/2 - τ))
    have hprod:=hlim.neg_mul_atTop hneg xcV
    apply Real.tendsto_exp_atBot.comp (hprod.congr' ?_)
    filter_upwards [hℓ] with B hB
    dsimp [xcj,m]
    field_simp
noncomputable def xcD (B i:ℕ) (c C:ℝ):ℝ:=
  Real.exp ((1/10:ℝ)*((2/5:ℝ)*Real.log ((B:ℝ)/xad B i) - C) +
    ((Real.exp (-(1/10:ℝ)) - 1)/2) *
      xaM (xac B) (xan c B)
        ((xaa B).filter (fun p:ℕ => xad B i < Real.log p)))
theorem xeX
    (hM:PublishedInputs.xae) {c:ℝ} (hc:0 < c) (hc4:c ≤ 4) :
    ∃ D:ℝ,0 < D ∧ ∀ᶠ B:ℕ in atTop,∀ (S:Finset ℕ) (C:ℝ),
      (∀ i ∈ S,xad B i ≤ B) →
      (∑ i ∈ S,xcD B i c C) ≤ D*Real.exp (-(1/10:ℝ)*C):=by
  classical
  obtain ⟨K,_hK,hbound⟩:=xou hM hc hc4
  let D:=Real.exp (K*((1 - Real.exp (-(1/10:ℝ)))/2)) *
    ((2:ℝ)^tailSaving/((2:ℝ)^tailSaving - 1))
  have hr:1 < (2:ℝ)^tailSaving:=Real.one_lt_rpow (by norm_num) xgP
  refine ⟨D,mul_pos (Real.exp_pos _) (div_pos (by positivity) (by linarith)),?_⟩
  have hloglarge : ∀ᶠ B:ℕ in atTop,1 ≤ Real.log (xac B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xba)).eventually_ge_atTop 1
  filter_upwards [hbound,hloglarge,eventually_gt_atTop 0] with B hB hlog hBpos
  intro S C hS
  have hB0:(0:ℝ) < B:=by exact_mod_cast hBpos
  have hY0:0 < Real.log (xac B):=by linarith
  have hY (i:ℕ):Real.log (xac B) ≤ xad B i:=by
    have hp:(1:ℝ) ≤ (2:ℝ)^i:=one_le_pow₀ (by norm_num)
    exact le_mul_of_one_le_left hY0.le hp
  exact xjX S hB0 hY0
    (fun i => xaM (xac B) (xan c B)
      ((xaa B).filter (fun p:ℕ => xad B i < Real.log p)))
    (fun i _ => hB (xad B i) (hY i)) hS
theorem xop {B i:ℕ} (hlog:1 ≤ Real.log (xac B))
    (hi:xad B i < B):i < B:=by
  have hp:(i:ℝ) < (2:ℝ)^i:=by exact_mod_cast (show i < 2^i from Nat.lt_two_pow_self)
  have hm:(2:ℝ)^i ≤ xad B i:=
    le_mul_of_one_le_right (by positivity) hlog
  exact_mod_cast hp.trans (hm.trans_lt hi)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xmB (P Q:Finset ℕ) (q:ℕ → ℝ) {D:ℝ}
    (hD:(∑ p ∈ P,|q p - (1/2:ℝ)/p|) ≤ D) :
    |(∑ p ∈ P ∩ Q,q p) - (1/2:ℝ)*(∑ p ∈ P ∩ Q,1/(p:ℝ))| ≤ D:=by
  calc
    _ = |∑ p ∈ P ∩ Q,(q p - (1/2:ℝ)/p)|:=by
      congr 1
      rw [sum_sub_distrib,mul_sum]
      congr 1
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ ∑ p ∈ P ∩ Q,|q p - (1/2:ℝ)/p|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P,|q p - (1/2:ℝ)/p|:=
      sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => abs_nonneg _)
    _ ≤ D:=hD
theorem xka {m M s r D:ℝ} (_hD:0 ≤ D)
    (hmean : |m - M/2| ≤ D) (hs:Real.exp s ≤ 2) :
    Real.exp (-s*r+(Real.exp s - 1)*m) ≤
      Real.exp D*Real.exp (-s*r+((Real.exp s - 1)/2)*M):=by
  have habs : |Real.exp s - 1| ≤ 1:=abs_le.mpr ⟨by linarith [Real.exp_pos s],by linarith⟩
  have hprod : |(Real.exp s - 1)*(m - M/2)| ≤ D:=by
    rw [abs_mul]
    exact (mul_le_mul habs hmean (abs_nonneg _) (by norm_num)).trans_eq (one_mul D)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hu:=(abs_le.mp hprod).2
  nlinarith only [hu]
theorem xkB (B:ℕ) (Q:Finset ℕ)
    (hP:6 ≤ xac B) :
    xaM (xac B) (xan 4 B) Q =
      ∑ p ∈ xaa B ∩ Q,1/(p:ℝ):=by
  classical
  have hset:(xaS (xan 4 B)).filter
      (fun p => xac B < p ∧ p ∈ Q) = xaa B ∩ Q:=by
    ext p
    simp only [mem_filter,mem_inter,xaS,xaa,xaY,
      xan,xau,mem_filter,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨hpZ,hp⟩,_hp6⟩,hpP,hpQ⟩
      exact ⟨⟨⟨hpZ,hp⟩,by exact_mod_cast hpP⟩,hpQ⟩
    · rintro ⟨⟨⟨hpZ,hp⟩,hpP⟩,hpQ⟩
      have hPp:xac B < p:=by exact_mod_cast hpP
      exact ⟨⟨⟨hpZ,hp⟩,by omega⟩,hPp,hpQ⟩
  unfold xaM
  rw [hset]
theorem xfr (B:ℕ) (Q:Finset ℕ) (q:ℕ → ℝ)
    (s r:ℝ) {D:ℝ} (hP:6 ≤ xac B) (hD:0 ≤ D)
    (hq : ∀ p ∈ xaa B,0 ≤ q p ∧ q p ≤ 1)
    (herr:(∑ p ∈ xaa B,|q p - (1/2:ℝ)/p|) ≤ D)
    (hs:Real.exp s ≤ 2) :
    (∑ S ∈ (xaa B).powerset,
      if s*r ≤ s*(S ∩ Q).card then xab (xaa B) q S else 0) ≤
      Real.exp D*Real.exp (-s*r+((Real.exp s - 1)/2) *
        xaM (xac B) (xan 4 B) Q):=by
  have hmean:=xmB (xaa B) Q q herr
  rw [← xkB B Q hP] at hmean
  have hmean' : |(∑ p ∈ xaa B ∩ Q,q p) -
      xaM (xac B) (xan 4 B) Q/2| ≤ D:=by
    convert! hmean using 1
    congr 1
    ring
  exact (xiq _ Q q s r hq).trans
    (xka hD hmean' hs)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xoS {α:Type*} (S:Finset α) (w N:α → ℝ) (s r:ℝ)
    (hw : ∀ x ∈ S,0 ≤ w x) :
    (∑ x ∈ S,if s*r ≤ s*N x then w x else 0) ≤
      Real.exp (-s*r) * ∑ x ∈ S,w x*Real.exp (s*N x):=by
  classical
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have hwx:=hw x hx
  by_cases h:s*r ≤ s*N x
  · rw [if_pos h]
    have he:1 ≤ Real.exp (-s*r)*Real.exp (s*N x):=by
      rw [← Real.exp_add,Real.one_le_exp_iff]
      linarith
    have hh:=mul_le_mul_of_nonneg_left he (hw x hx)
    nlinarith
  · rw [if_neg h]
    positivity
open Filter
open scoped Topology
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem xhS :
    ∀ᶠ B:ℕ in atTop,0 ≤ xao B ∧ xao B ≤ Real.log B:=by
  have hloglarge : ∀ᶠ B:ℕ in atTop,1 ≤ Real.log (xac B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xba)).eventually_ge_atTop 1
  filter_upwards [xcV.eventually_ge_atTop 0,
    hloglarge,eventually_gt_atTop 1] with B hℓ hlog hB
  refine ⟨hℓ,?_⟩
  have hr:xay B = (B:ℝ)/Real.log (xac B):=by
    rw [xci]
    rfl
  have hRB:xay B ≤ B:=by
    rw [hr]
    exact div_le_self (Nat.cast_nonneg _) hlog
  exact Real.log_le_log (xcH hB) hRB
theorem xlR {B:ℕ} {g τ s:ℝ}
    (hB:1 ≤ B) (hg:0 ≤ g) (hg1:g ≤ 1) (hτ:0 ≤ τ)
    (hs:0 ≤ s) (hs1:s ≤ 1)
    (hℓ:0 ≤ xao B) (hℓlog:xao B ≤ Real.log B) :
    Real.exp (-s*((g/2+τ)*xao B)) ≤ B ∧
    Real.exp (s*((g/2 - τ)*xao B)) ≤ B:=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hlog:0 ≤ Real.log B:=Real.log_nonneg (by exact_mod_cast hB)
  have hexp:Real.exp (Real.log B) = B:=Real.exp_log hB0
  constructor
  · have hexponent : -s*((g/2+τ)*xao B) ≤ Real.log B:=by
      have hm:=mul_nonneg hs (mul_nonneg (by linarith:0 ≤ g/2+τ) hℓ)
      nlinarith
    exact (Real.exp_le_exp.mpr hexponent).trans_eq hexp
  · have hscoeff:s*(g/2 - τ) ≤ 1:=by
      have h:=mul_le_mul_of_nonneg_left (show g/2 - τ ≤ 1 by linarith) hs
      nlinarith
    have h:=mul_le_mul_of_nonneg_right hscoeff hℓ
    have hexponent:s*((g/2 - τ)*xao B) ≤ Real.log B:=by nlinarith
    exact (Real.exp_le_exp.mpr hexponent).trans_eq hexp
theorem xoq {B Y C:ℝ} (hB:1 ≤ B) (hY:1 ≤ Y) (hC:0 ≤ C) :
    Real.exp ((1/10:ℝ)*((2/5:ℝ)*Real.log (B/Y) - C)) ≤ B:=by
  have hB0:0 < B:=by linarith
  have hY0:0 < Y:=by linarith
  have hlog:0 ≤ Real.log B:=Real.log_nonneg hB
  have hdiv:B/Y ≤ B:=div_le_self hB0.le hY
  have hlogdiv:=Real.log_le_log (div_pos hB0 hY0) hdiv
  have hexponent:(1/10:ℝ)*((2/5:ℝ)*Real.log (B/Y) - C) ≤ Real.log B:=by linarith
  exact (Real.exp_le_exp.mpr hexponent).trans_eq (Real.exp_log hB0)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def xcl (B L:ℕ) (τ:ℝ) (S:Finset ℕ) (w:ℝ):ℝ:=
  ∑ i ∈ Icc 1 L,
    ((if ((primePrefix B ((i:ℝ)/L) S).card:ℝ) <
        (((i:ℝ)/L)/2 - τ)*xao B then w else 0) +
    (if (((i:ℝ)/L)/2+τ)*xao B <
        ((primePrefix B ((i:ℝ)/L) S).card:ℝ) then w else 0))
open Classical in
noncomputable def xcr (B:ℕ) (C:ℝ) (S:Finset ℕ) (w:ℝ):ℝ:=
  ∑ i ∈ range B,
    if ((S.filter (fun p:ℕ => xad B i < Real.log p)).card:ℝ) <
      (2/5:ℝ)*Real.log ((B:ℝ)/xad B i) - C then w else 0
theorem xeE (B L:ℕ) (τ:ℝ) (S:Finset ℕ) {w:ℝ} (hw:0 ≤ w) :
    0 ≤ xcl B L τ S w:=by
  classical
  apply sum_nonneg
  intro i _
  split_ifs <;> linarith
theorem xeS (B:ℕ) (C:ℝ) (S:Finset ℕ) {w:ℝ} (hw:0 ≤ w) :
    0 ≤ xcr B C S w:=by
  classical
  apply sum_nonneg
  intro i _
  split_ifs <;> linarith
theorem xgk {B L:ℕ} {τ C w:ℝ} (S:Finset ℕ)
    (hC:0 ≤ C) (hlog:1 ≤ Real.log (xac B)) (hw:0 ≤ w)
    (hbad : ¬xaf B L τ C S) :
    w ≤ xcl B L τ S w+xcr B C S w:=by
  classical
  have hpnon:=xeE B L τ S hw
  have htnon:=xeS B C S hw
  unfold xaf at hbad
  rcases not_and_or.mp hbad with hprefix | htail
  · obtain ⟨i,hi⟩:=not_forall.mp hprefix
    obtain ⟨hi,hbad_i⟩:=_root_.not_imp.mp hi
    have hsingle :
        (if ((primePrefix B ((i:ℝ)/L) S).card:ℝ) <
            (((i:ℝ)/L)/2 - τ)*xao B then w else 0) +
        (if (((i:ℝ)/L)/2+τ)*xao B <
            ((primePrefix B ((i:ℝ)/L) S).card:ℝ) then w else 0) ≤ xcl B L τ S w:=by
      apply single_le_sum (fun j _ => ?_) hi
      split_ifs <;> linarith
    rcases not_and_or.mp hbad_i with hlo | hhi
    · rw [if_pos (lt_of_not_ge hlo)] at hsingle
      split_ifs at hsingle <;> linarith
    · rw [if_pos (lt_of_not_ge hhi)] at hsingle
      split_ifs at hsingle <;> linarith
  · obtain ⟨i,hi⟩:=not_forall.mp htail
    have hfail:=lt_of_not_ge hi
    have hY:0 < xad B i:=by
      unfold xad
      positivity
    have hcount:(0:ℝ) ≤ (S.filter (fun p:ℕ => xad B i < Real.log p)).card:=
      Nat.cast_nonneg _
    have hYi:xad B i < B:=by
      by_contra h
      have hBY:(B:ℝ) ≤ xad B i:=le_of_not_gt h
      have hdiv:(B:ℝ)/xad B i ≤ 1:=(div_le_one hY).mpr hBY
      have hlog':=Real.log_nonpos (div_nonneg (Nat.cast_nonneg B) hY.le) hdiv
      linarith
    have hiB:i ∈ range B:=mem_range.mpr (xop hlog hYi)
    have hsingle :
        (if ((S.filter (fun p:ℕ => xad B i < Real.log p)).card:ℝ) <
            (2/5:ℝ)*Real.log ((B:ℝ)/xad B i) - C then w else 0) ≤
          xcr B C S w:=by
      apply single_le_sum (fun j _ => ?_) hiB
      split_ifs <;> linarith
    rw [if_pos hfail] at hsingle
    linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xbG (B L:ℕ) (c τ s:ℝ):ℝ:=
  ∑ i ∈ Icc 1 L,
    (xcj B c ((i:ℝ)/L) τ s +
      xck B c ((i:ℝ)/L) τ s)
theorem xdO (B L:ℕ) (c τ s:ℝ) :
    0 ≤ xbG B L c τ s:=by
  apply sum_nonneg
  intro i _
  exact add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
theorem xfU
    (hM:PublishedInputs.xae)
    {τ:ℝ} (hτ:0 < τ) :
    ∃ s:ℝ,0 < s ∧ s ≤ 1/10 ∧ Real.exp s ≤ 2 ∧ Real.exp (-s) ≤ 2 ∧
      ∀ (L:ℕ) (c:ℝ),0 < L → 0 < c → c ≤ 4 →
        Tendsto (fun B => xbG B L c τ s) atTop (𝓝 0):=by
  obtain ⟨s,hs,hs1,he,hen,hdec⟩:=xha hM hτ
  refine ⟨s,hs,hs1,he,hen,?_⟩
  intro L c hL hc hc4
  have hL' : (0:ℝ) < L:=by exact_mod_cast hL
  have hlim:=tendsto_finsetSum (Icc 1 L) (f:=fun (i:ℕ) B =>
    xcj B c ((i:ℝ)/L) τ s +
      xck B c ((i:ℝ)/L) τ s) (a:=fun _ => (0:ℝ)) (fun i hi => by
        have hi':=mem_Icc.mp hi
        have hip:(0:ℝ) < i:=by exact_mod_cast (by omega:0 < i)
        have hil:(i:ℝ) ≤ L:=by exact_mod_cast hi'.2
        have hh:=hdec c ((i:ℝ)/L) hc hc4 (div_pos hip hL')
          ((div_le_one hL').mpr hil)
        simpa using hh.2.add hh.1)
  simpa only [xbG,sum_const_zero] using hlim
theorem xgO {ι:Type*} (S:Finset ι)
    (f t r:ι → ℝ) {A E R:ℝ} (hE:0 ≤ E)
    (hf : ∀ i ∈ S,f i ≤ A*t i+r i*E)
    (hr : ∀ i ∈ S,r i ≤ R) :
    (∑ i ∈ S,f i) ≤ A*(∑ i ∈ S,t i)+(S.card:ℝ)*R*E:=by
  calc
    _ ≤ ∑ i ∈ S,(A*t i+R*E):=sum_le_sum (fun i hi =>
      (hf i hi).trans (add_le_add_right (mul_le_mul_of_nonneg_right (hr i hi) hE) _))
    _ = _:=by simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xbV (B:ℕ):Finset ℕ:=
  (range B).filter (fun i => xad B i < B)
theorem xgQ {B:ℕ} {C:ℝ} (S:Finset ℕ) (w:ℝ)
    (hC:0 ≤ C) (hlog:1 ≤ Real.log (xac B)) :
    xcr B C S w = ∑ i ∈ xbV B,
      if ((S.filter (fun p:ℕ => xad B i < Real.log p)).card:ℝ) <
        (2/5:ℝ)*Real.log ((B:ℝ)/xad B i) - C then w else 0:=by
  classical
  unfold xcr xbV
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi:xad B i < B
  · simp only [hi,ite_true]
  · have hY:0 < xad B i:=by unfold xad; positivity
    have hdiv:(B:ℝ)/xad B i ≤ 1:=(div_le_one hY).mpr (le_of_not_gt hi)
    have hlog':=Real.log_nonpos (div_nonneg (Nat.cast_nonneg B) hY.le) hdiv
    have hcount:(0:ℝ) ≤ (S.filter (fun p:ℕ => xad B i < Real.log p)).card:=
      Nat.cast_nonneg _
    have hnot : ¬((S.filter (fun p:ℕ => xad B i < Real.log p)).card:ℝ) <
        (2/5:ℝ)*Real.log ((B:ℝ)/xad B i) - C:=by linarith
    simp only [hi,hnot,ite_false]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
private theorem xfY {S P:Finset ℕ} (hS:S ⊆ P) (B:ℕ) (g:ℝ) :
    primePrefix B g S = S ∩ primePrefix B g P:=by
  simpa only [inter_eq_left.mpr hS] using xfX B g S P
private theorem xme {S P:Finset ℕ} (hS:S ⊆ P) (Y:ℝ) :
    S.filter (fun p:ℕ => Y < Real.log p) = S ∩ P.filter (fun p:ℕ => Y < Real.log p):=by
  ext p
  simp only [mem_filter,mem_inter]
  exact ⟨fun h => ⟨h.1,hS h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
theorem xfs (B:ℕ) (Q:Finset ℕ) (q:ℕ → ℝ)
    (s r:ℝ) {D:ℝ} (hP:6 ≤ xac B) (hD:0 ≤ D)
    (hq : ∀ p ∈ xaa B,0 ≤ q p ∧ q p ≤ 1)
    (herr:(∑ p ∈ xaa B,|q p - (1/2:ℝ)/p|) ≤ D)
    (hs:0 < s) (he:Real.exp (-s) ≤ 2) :
    (∑ S ∈ (xaa B).powerset,
      if ((S ∩ Q).card:ℝ) < r then xab (xaa B) q S else 0) ≤
      Real.exp D*Real.exp (s*r+((Real.exp (-s) - 1)/2) *
        xaM (xac B) (xan 4 B) Q):=by
  classical
  have hb:=xfr B Q q (-s) r hP hD hq herr he
  have hc:(∑ S ∈ (xaa B).powerset,
      if ((S ∩ Q).card:ℝ) < r then xab (xaa B) q S else 0) ≤
      ∑ S ∈ (xaa B).powerset,
        if -s*r ≤ -s*(S ∩ Q).card then xab (xaa B) q S else 0:=by
    apply sum_le_sum
    intro S hS
    have hw:=xaE (mem_powerset.mp hS) hq
    split_ifs with h h' h'
    · exact le_rfl
    · exfalso
      exact h' (by nlinarith only [h,hs])
    · exact hw
    · exact le_rfl
  simpa only [neg_neg] using hc.trans hb
theorem xiv (B:ℕ) (Q:Finset ℕ) (q:ℕ → ℝ)
    (s r:ℝ) {D:ℝ} (hP:6 ≤ xac B) (hD:0 ≤ D)
    (hq : ∀ p ∈ xaa B,0 ≤ q p ∧ q p ≤ 1)
    (herr:(∑ p ∈ xaa B,|q p - (1/2:ℝ)/p|) ≤ D)
    (hs:0 < s) (he:Real.exp s ≤ 2) :
    (∑ S ∈ (xaa B).powerset,
      if r < ((S ∩ Q).card:ℝ) then xab (xaa B) q S else 0) ≤
      Real.exp D*Real.exp (-s*r+((Real.exp s - 1)/2) *
        xaM (xac B) (xan 4 B) Q):=by
  classical
  apply LE.le.trans _ (xfr B Q q s r hP hD hq herr he)
  apply sum_le_sum
  intro S hS
  have hw:=xaE (mem_powerset.mp hS) hq
  split_ifs with h h' h'
  · exact le_rfl
  · exfalso
    exact h' (by nlinarith only [h,hs])
  · exact hw
  · exact le_rfl
theorem xir (B:ℕ) (q:ℕ → ℝ) (g τ s:ℝ) {D:ℝ}
    (hP:6 ≤ xac B) (hD:0 ≤ D)
    (hq : ∀ p ∈ xaa B,0 ≤ q p ∧ q p ≤ 1)
    (herr:(∑ p ∈ xaa B,|q p - (1/2:ℝ)/p|) ≤ D)
    (hs:0 < s) (he:Real.exp (-s) ≤ 2) :
    (∑ S ∈ (xaa B).powerset,
      if ((primePrefix B g S).card:ℝ) < (g/2 - τ)*xao B
      then xab (xaa B) q S else 0) ≤
      Real.exp D*xcj B 4 g τ s:=by
  classical
  have hb:=xfs B (primePrefix B g (xaa B)) q
    s ((g/2 - τ)*xao B) hP hD hq herr hs he
  have heq:(∑ S ∈ (xaa B).powerset,
      if ((primePrefix B g S).card:ℝ) < (g/2 - τ)*xao B
      then xab (xaa B) q S else 0) =
      ∑ S ∈ (xaa B).powerset,
      if ((S ∩ primePrefix B g (xaa B)).card:ℝ) < (g/2 - τ)*xao B
      then xab (xaa B) q S else 0:=by
    apply sum_congr rfl
    intro S hS
    rw [xfY (mem_powerset.mp hS)]
  rw [heq]
  simpa only [xcj,mul_assoc] using hb
theorem xis (B:ℕ) (q:ℕ → ℝ) (g τ s:ℝ) {D:ℝ}
    (hP:6 ≤ xac B) (hD:0 ≤ D)
    (hq : ∀ p ∈ xaa B,0 ≤ q p ∧ q p ≤ 1)
    (herr:(∑ p ∈ xaa B,|q p - (1/2:ℝ)/p|) ≤ D)
    (hs:0 < s) (he:Real.exp s ≤ 2) :
    (∑ S ∈ (xaa B).powerset,
      if (g/2+τ)*xao B < ((primePrefix B g S).card:ℝ)
      then xab (xaa B) q S else 0) ≤
      Real.exp D*xck B 4 g τ s:=by
  classical
  have hb:=xiv B (primePrefix B g (xaa B)) q
    s ((g/2+τ)*xao B) hP hD hq herr hs he
  have heq:(∑ S ∈ (xaa B).powerset,
      if (g/2+τ)*xao B < ((primePrefix B g S).card:ℝ)
      then xab (xaa B) q S else 0) =
      ∑ S ∈ (xaa B).powerset,
      if (g/2+τ)*xao B < ((S ∩ primePrefix B g (xaa B)).card:ℝ)
      then xab (xaa B) q S else 0:=by
    apply sum_congr rfl
    intro S hS
    rw [xfY (mem_powerset.mp hS)]
  rw [heq]
  simpa only [xck,mul_assoc] using hb
theorem xiw (B i:ℕ) (q:ℕ → ℝ) (C:ℝ) {D:ℝ}
    (hP:6 ≤ xac B) (hD:0 ≤ D)
    (hq : ∀ p ∈ xaa B,0 ≤ q p ∧ q p ≤ 1)
    (herr:(∑ p ∈ xaa B,|q p - (1/2:ℝ)/p|) ≤ D) :
    (∑ S ∈ (xaa B).powerset,
      if ((S.filter (fun p:ℕ => xad B i < Real.log p)).card:ℝ) <
        (2/5:ℝ)*Real.log ((B:ℝ)/xad B i) - C
      then xab (xaa B) q S else 0) ≤
      Real.exp D*xcD B i 4 C:=by
  classical
  have he:Real.exp (-(1/10:ℝ)) ≤ 2:=
    (Real.exp_le_exp.mpr (by norm_num : -(1/10:ℝ) ≤ 0)).trans (by norm_num)
  have hb:=xfs B
    ((xaa B).filter (fun p:ℕ => xad B i < Real.log p)) q
    (1/10) ((2/5:ℝ)*Real.log ((B:ℝ)/xad B i) - C)
    hP hD hq herr (by norm_num) he
  have heq:(∑ S ∈ (xaa B).powerset,
      if ((S.filter (fun p:ℕ => xad B i < Real.log p)).card:ℝ) <
        (2/5:ℝ)*Real.log ((B:ℝ)/xad B i) - C
      then xab (xaa B) q S else 0) =
      ∑ S ∈ (xaa B).powerset,
      if ((S ∩ (xaa B).filter (fun p:ℕ => xad B i < Real.log p)).card:ℝ) <
        (2/5:ℝ)*Real.log ((B:ℝ)/xad B i) - C
      then xab (xaa B) q S else 0:=by
    apply sum_congr rfl
    intro S hS
    rw [xme (mem_powerset.mp hS)]
  rw [heq]
  exact hb
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xit (B L:ℕ) (q:ℕ → ℝ) (τ s:ℝ) {D:ℝ}
    (hP:6 ≤ xac B) (hD:0 ≤ D)
    (hq : ∀ p ∈ xaa B,0 ≤ q p ∧ q p ≤ 1)
    (herr:(∑ p ∈ xaa B,|q p - (1/2:ℝ)/p|) ≤ D)
    (hs:0 < s) (he:Real.exp s ≤ 2) (hen:Real.exp (-s) ≤ 2) :
    (∑ S ∈ (xaa B).powerset,
      xcl B L τ S (xab (xaa B) q S)) ≤
        Real.exp D*xbG B L 4 τ s:=by
  classical
  unfold xcl
  rw [sum_comm]
  unfold xbG
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  simp only [sum_add_distrib,mul_add]
  exact add_le_add (xir B q ((i:ℝ)/L) τ s hP hD hq herr hs hen)
    (xis B q ((i:ℝ)/L) τ s hP hD hq herr hs he)
theorem xix (B:ℕ) (q:ℕ → ℝ) (C:ℝ) {D:ℝ}
    (hP:6 ≤ xac B) (hD:0 ≤ D)
    (hlog:1 ≤ Real.log (xac B)) (hC:0 ≤ C)
    (hq : ∀ p ∈ xaa B,0 ≤ q p ∧ q p ≤ 1)
    (herr:(∑ p ∈ xaa B,|q p - (1/2:ℝ)/p|) ≤ D) :
    (∑ S ∈ (xaa B).powerset,
      xcr B C S (xab (xaa B) q S)) ≤
        Real.exp D*(∑ i ∈ xbV B,xcD B i 4 C):=by
  classical
  simp_rw [xgQ _ _ hC hlog]
  rw [sum_comm,mul_sum]
  exact sum_le_sum (fun i _ => xiw B i q C hP hD hq herr)
open Classical in
noncomputable def xdd (B L:ℕ) (τ C:ℝ) (q:ℕ → ℝ):ℝ:=
  ∑ S ∈ (xaa B).powerset,
    if xaf B L τ C S then 0 else xab (xaa B) q S
theorem xiu (B L:ℕ) (q:ℕ → ℝ) (τ s C:ℝ) {D:ℝ}
    (hP:6 ≤ xac B) (hD:0 ≤ D)
    (hlog:1 ≤ Real.log (xac B)) (hC:0 ≤ C)
    (hq : ∀ p ∈ xaa B,0 ≤ q p ∧ q p ≤ 1)
    (herr:(∑ p ∈ xaa B,|q p - (1/2:ℝ)/p|) ≤ D)
    (hs:0 < s) (he:Real.exp s ≤ 2) (hen:Real.exp (-s) ≤ 2) :
    xdd B L τ C q ≤
      Real.exp D*(xbG B L 4 τ s +
        ∑ i ∈ xbV B,xcD B i 4 C):=by
  classical
  have hpoint:xdd B L τ C q ≤
      (∑ S ∈ (xaa B).powerset,
        xcl B L τ S (xab (xaa B) q S)) +
      (∑ S ∈ (xaa B).powerset,
        xcr B C S (xab (xaa B) q S)):=by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro S hS
    have hw:=xaE (mem_powerset.mp hS) hq
    split_ifs with hreg
    · exact add_nonneg (xeE B L τ S hw) (xeS B C S hw)
    · exact xgk S hC hlog hw hreg
  have hp:=xit B L q τ s hP hD hq herr hs he hen
  have ht:=xix B q C hP hD hlog hC hq herr
  simpa only [mul_add] using hpoint.trans (add_le_add hp ht)
theorem xkX
    (hM:PublishedInputs.xae) {D:ℝ} (hD:0 ≤ D) :
    ∃ K:ℝ,0 < K ∧ ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ →
      ∃ ε:ℕ → ℝ,(∀ B,0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B:ℕ in atTop,∀ (q:ℕ → ℝ) (C:ℝ),0 ≤ C →
          (∀ p ∈ xaa B,0 ≤ q p ∧ q p ≤ 1) →
          (∑ p ∈ xaa B,|q p - (1/2:ℝ)/p|) ≤ D →
          xdd B L τ C q ≤
            K*(ε B+Real.exp (-(1/10:ℝ)*C)):=by
  obtain ⟨Dt,hDt,htail⟩:=xeX hM (by norm_num:(0:ℝ) < 4) (by norm_num)
  let K:=Real.exp D*(Dt+1)
  refine ⟨K,mul_pos (Real.exp_pos _) (by linarith only [hDt]),?_⟩
  intro L τ hL hτ
  obtain ⟨s,hs,_hs1,he,hen,hprefix⟩:=xfU hM hτ
  refine ⟨fun B => xbG B L 4 τ s,fun B => xdO ..,
    hprefix L 4 hL (by norm_num) (by norm_num),?_⟩
  have hloglarge : ∀ᶠ B:ℕ in atTop,1 ≤ Real.log (xac B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xba)).eventually_ge_atTop 1
  filter_upwards [htail,hloglarge,xba.eventually_ge_atTop 6] with B ht hlog hP
  intro q C hC hq herr
  have hb:=xiu B L q τ s C hP hD hlog hC hq herr hs he hen
  have ht':=ht (xbV B) C (fun i hi => (mem_filter.mp hi).2.le)
  have hbase:=xdO B L 4 τ s
  have hexp:=(Real.exp_pos (-(1/10:ℝ)*C)).le
  calc
    _ ≤ Real.exp D*(xbG B L 4 τ s+Dt*Real.exp (-(1/10:ℝ)*C)):=
      hb.trans (mul_le_mul_of_nonneg_left (add_le_add_right ht' _) (Real.exp_pos _).le)
    _ ≤ K*(xbG B L 4 τ s+Real.exp (-(1/10:ℝ)*C)):=by
      dsimp only [K]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos D).le
      nlinarith only [mul_nonneg hDt.le hbase,hexp]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xeM (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
    (S.card:ℝ)*Real.log 2 ≤ Real.log (∏ p ∈ S,p:ℕ):=by
  rw [Nat.cast_prod,Real.log_prod (fun p hp => by exact_mod_cast (hS p hp).ne_zero)]
  calc
    _ = ∑ _p ∈ S,Real.log 2:=by simp
    _ ≤ _:=sum_le_sum (fun p hp => Real.log_le_log (by norm_num)
      (by exact_mod_cast (hS p hp).two_le))
theorem xlf {P z:ℝ} (hP:0 < P)
    (hz:0 ≤ z) (hz1:z ≤ 1) (S:Finset ℕ)
    (hS : ∀ p ∈ S,p.Prime) (hcut : ∀ p ∈ S,P ≤ p) :
    (∏ p ∈ S,(1 - z/(p:ℝ))⁻¹) ≤ Real.exp (2*(S.card:ℝ)/P):=by
  have hx (p:ℕ) (hp:p ∈ S):0 ≤ z/(p:ℝ) ∧ z/(p:ℝ) ≤ 1/2:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hS p hp).pos
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hS p hp).two_le
    exact ⟨div_nonneg hz hp0.le,(div_le_iff₀ hp0).mpr (by linarith)⟩
  have hsum:(∑ p ∈ S,z/(p:ℝ)) ≤ (S.card:ℝ)/P:=by
    calc
      _ ≤ ∑ _p ∈ S,1/P:=sum_le_sum (fun p hp => by
        have hp0:(0:ℝ) < p:=hP.trans_le (hcut p hp)
        exact (div_le_div_of_nonneg_right hz1 hp0.le).trans
          (one_div_le_one_div_of_le hP (hcut p hp)))
      _ = _:=by simp [div_eq_mul_inv]
  exact (xev S (fun p => z/(p:ℝ)) hx).trans
    (Real.exp_le_exp.mpr (by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hsum (by norm_num:(0:ℝ) ≤ 2)))
theorem xii {P S:Finset ℕ} (q:ℕ → ℝ)
    (hS:S ⊆ P) (hq : ∀ p ∈ S,1 - q p ≠ 0) :
    xab P q S =
      xaX P q S * ∏ p ∈ S,(1 - q p)⁻¹:=by
  rw [xeW q hS,prod_inv_distrib,mul_assoc,
    mul_inv_cancel₀ (prod_ne_zero_iff.mpr hq),mul_one]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xjk {B:ℕ} (hB:1 < B) :
    xaI B*xay B^(1/2:ℝ) = B:=by
  unfold xaI
  rw [mul_assoc,← Real.rpow_add (xcH hB)]
  norm_num only [show (1/2:ℝ)+1/2 = 1 by norm_num,Real.rpow_one]
  rw [mul_comm,xcW hB]
theorem xlT
    (hM:PublishedInputs.xae) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,
      xaq (xaa B) (1/2) ≤ C*xaI B/B:=by
  let C:ℝ:=(4:ℝ)^(-(1/2:ℝ))+1
  have hC:0 < C:=by unfold C; positivity
  refine ⟨C,hC,?_⟩
  have ht:=xfo hM (z:=1/2) (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (Iio_mem_nhds (show (4:ℝ)^(-(1/2:ℝ)) < C by
      dsimp [C]; linarith)),eventually_gt_atTop 1] with B hQ hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (Nat.zero_lt_of_lt hB)
  apply (le_div_iff₀ hB0).mpr
  calc
    _ = (xaq (xaa B) (1/2)*xay B^(1/2:ℝ)) *
        xaI B:=by rw [mul_right_comm,mul_assoc,xjk hB]
    _ ≤ C*xaI B:=
      mul_le_mul_of_nonneg_right hQ.le (xcv B)
theorem xib :
    ∀ᶠ B:ℕ in atTop,∀ S:Finset ℕ,S ⊆ xaa B →
      (∏ p ∈ S,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) →
      (∏ p ∈ S,(1 - (1/2:ℝ)/p)⁻¹) ≤ Real.exp 1:=by
  have ht:Tendsto (fun B:ℕ => (32/(5*Real.log 2)) *
      ((B:ℝ)/(xac B:ℝ))) atTop (𝓝 0):=by
    have hp:=((xdM (k:=1) (by norm_num)).comp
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
  have hcut : ∀ p ∈ S,(xac B:ℝ) ≤ p:=by
    intro p hp
    exact (mem_filter.mp (hS hp)).2.le
  have hlog2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hcard:(S.card:ℝ) ≤ (16/5:ℝ)*B/Real.log 2:=by
    apply (le_div_iff₀ hlog2).mpr
    refine (xeM S hprime).trans ?_
    have hn0:(0:ℝ) < (∏ p ∈ S,p:ℕ):=by
      exact_mod_cast prod_pos (fun p hp => (hprime p hp).pos)
    simpa only [Real.log_exp] using Real.log_le_log hn0 hn
  apply (xlf hP (by norm_num) (by norm_num) S hprime hcut).trans
  apply Real.exp_le_exp.mpr
  calc
    2*(S.card:ℝ)/xac B ≤
        2*((16/5:ℝ)*B/Real.log 2)/xac B:=by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) hP.le
    _ = (32/(5*Real.log 2))*((B:ℝ)/(xac B:ℝ)):=by ring
    _ ≤ 1:=hsmall.le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xal (S:Finset ℕ) (p:ℕ):ℝ:=
  if p ∈ S then 0 else 1/(2*(p:ℝ) - 1)
theorem xcL (S:Finset ℕ) {p:ℕ} (hp:2 ≤ p) :
    0 ≤ xal S p ∧ xal S p ≤ 1:=by
  have hp' : (2:ℝ) ≤ p:=by exact_mod_cast hp
  unfold xal
  split_ifs
  · exact ⟨le_rfl,zero_le_one⟩
  · refine ⟨div_nonneg (by norm_num) (by linarith),?_⟩
    exact (div_le_one (by linarith:0 < 2*(p:ℝ) - 1)).mpr (by linarith)
theorem xgZ {p:ℕ} (hp:2 ≤ p) :
    |1/(2*(p:ℝ) - 1) - (1/2:ℝ)/p| ≤ 1/(p:ℝ)^2:=by
  have hp' : (2:ℝ) ≤ p:=by exact_mod_cast hp
  have hp0:(0:ℝ) < p:=by linarith
  have hd:0 < 2*(p:ℝ) - 1:=by linarith
  have heq:1/(2*(p:ℝ) - 1) - (1/2:ℝ)/p =
      1/(2*(p:ℝ)*(2*p - 1)):=by
    field_simp
    ring
  rw [heq,abs_of_nonneg (by positivity)]
  apply one_div_le_one_div_of_le (by positivity:(0:ℝ) < (p:ℝ)^2)
  nlinarith only [hp']
theorem xmx {P S:Finset ℕ}
    (hP : ∀ p ∈ P,p.Prime) (hS:S ⊆ P) :
    (∑ p ∈ P,|xal S p - (1/2:ℝ)/p|) ≤
      1 + ∑ p ∈ S,1/(p:ℝ):=by
  classical
  have hpoint (p:ℕ) (hp:p ∈ P) :
      |xal S p - (1/2:ℝ)/p| ≤
        1/(p:ℝ)^2+if p ∈ S then 1/(p:ℝ) else 0:=by
    by_cases hs:p ∈ S
    · have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).pos
      simp only [xal,hs,ite_true,zero_sub,abs_neg,
        abs_of_nonneg (by positivity:(0:ℝ) ≤ (1/2:ℝ)/p)]
      have hh:(1/2:ℝ)/p ≤ 1/(p:ℝ):=
        div_le_div_of_nonneg_right (by norm_num) hp0.le
      linarith [show (0:ℝ) ≤ 1/(p:ℝ)^2 by positivity]
    · simpa only [xal,hs,ite_false,add_zero] using
        xgZ (hP p hp).two_le
  have hsum:=sum_le_sum hpoint
  have heq:P.filter (fun p => p ∈ S) = S:=by
    ext p
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hS h,h⟩⟩
  have hsq:(∑ p ∈ P,1/(p:ℝ)^2) ≤ 1:=by
    simpa using xcO P (by norm_num:(1:ℕ) ≠ 0) (fun p hp => (hP p hp).one_lt)
  rw [sum_add_distrib,← sum_filter,heq] at hsum
  exact hsum.trans (add_le_add_left hsq _)
theorem xic {κ:ℝ} (_hκ:0 < κ) :
    ∀ᶠ B:ℕ in atTop,∀ S:Finset ℕ,S ⊆ xaa B →
      (∏ p ∈ S,p:ℕ) ≤ Real.exp (κ*B) → (∑ p ∈ S,1/(p:ℝ)) ≤ 1:=by
  have ht:Tendsto (fun B:ℕ => (κ/Real.log 2) *
      ((B:ℝ)/(xac B:ℝ))) atTop (𝓝 0):=by
    have hp:=((xdM (k:=1) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (κ/Real.log 2)
    simpa only [Function.comp_def,xac,Nat.cast_pow,pow_one,mul_zero] using hp
  filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 1] with B hsmall hB
  intro S hS hn
  have hP0:(0:ℝ) < xac B:=by
    exact_mod_cast (pow_pos (Nat.zero_lt_of_lt hB) 1000)
  have hprime : ∀ p ∈ S,p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp (hS hp)).1).2
  have hlog2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hcard:(S.card:ℝ) ≤ κ*B/Real.log 2:=by
    apply (le_div_iff₀ hlog2).mpr
    refine (xeM S hprime).trans ?_
    have hn0:(0:ℝ) < (∏ p ∈ S,p:ℕ):=by
      exact_mod_cast prod_pos (fun p hp => (hprime p hp).pos)
    simpa only [Real.log_exp] using Real.log_le_log hn0 hn
  calc
    _ ≤ ∑ _p ∈ S,1/(xac B:ℝ):=sum_le_sum (fun p hp =>
      one_div_le_one_div_of_le hP0 (mem_filter.mp (hS hp)).2.le)
    _ = (S.card:ℝ)/xac B:=by simp [div_eq_mul_inv]
    _ ≤ (κ*B/Real.log 2)/xac B:=div_le_div_of_nonneg_right hcard hP0.le
    _ = (κ/Real.log 2)*((B:ℝ)/(xac B:ℝ)):=by ring
    _ ≤ 1:=hsmall.le
theorem xmy
    (hM:PublishedInputs.xae) {κ:ℝ} (hκ:0 < κ) :
    ∃ K:ℝ,0 < K ∧ ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ →
      ∃ ε:ℕ → ℝ,(∀ B,0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B:ℕ in atTop,∀ (S:Finset ℕ) (C:ℝ),0 ≤ C → S ⊆ xaa B →
          (∏ p ∈ S,p:ℕ) ≤ Real.exp (κ*B) →
          xdd B L τ C (xal S) ≤
            K*(ε B+Real.exp (-(1/10:ℝ)*C)):=by
  obtain ⟨K,hK,hbound⟩:=xkX hM (by norm_num:(0:ℝ) ≤ 2)
  refine ⟨K,hK,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε,hlim,hevent⟩:=hbound L τ hL hτ
  refine ⟨ε,hε,hlim,?_⟩
  filter_upwards [hevent,xic hκ] with B hB hsmall
  intro S C hC hS hn
  have hprime : ∀ p ∈ xaa B,p.Prime:=
    fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  apply hB (xal S) C hC
  · exact fun p hp => xcL S (hprime p hp).two_le
  · exact (xmx hprime hS).trans (by linarith only [hsmall S hS hn])
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
private theorem xgJ {P S:Finset ℕ} (hS:S ⊆ P) (q:ℕ → ℝ) :
    xab P q S = ∏ p ∈ P,if p ∈ S then q p else 1 - q p:=by
  classical
  rw [prod_ite]
  have hyes:P.filter (fun p => p ∈ S) = S:=by
    ext p
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hS h,h⟩⟩
  have hno:P.filter (fun p => p ∉ S) = P \ S:=by ext p; simp
  rw [hyes,hno]
  rfl
private theorem xoj {P S:Finset ℕ} (hS:S ⊆ P) (q v:ℕ → ℝ) :
    xab P q S*(∏ p ∈ S,v p) =
      ∏ p ∈ P,if p ∈ S then q p*v p else 1 - q p:=by
  classical
  rw [prod_ite]
  have hyes:P.filter (fun p => p ∈ S) = S:=by
    ext p
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hS h,h⟩⟩
  have hno:P.filter (fun p => p ∉ S) = P \ S:=by ext p; simp
  rw [hyes,hno,prod_mul_distrib]
  unfold xab
  ring
open Classical in
noncomputable def xaH (P A R:Finset ℕ):ℝ:=
  if Disjoint A R then
    xab P (fun p => 1/(p:ℝ)) (A ∪ R)*(1/2:ℝ)^(A ∪ R).card
  else 0
theorem xeo {P A R:Finset ℕ}
    (hP : ∀ p ∈ P,p.Prime) (hA:A ⊆ P) (hR:R ⊆ P) :
    xaH P A R =
      xab P (fun p => (1/2:ℝ)/p) A *
      xab P (xal A) R:=by
  classical
  by_cases hd:Disjoint A R
  · rw [xaH,if_pos hd,
      show (1/2:ℝ)^(A ∪ R).card = ∏ _p ∈ A ∪ R,(1/2:ℝ) by simp,
      xoj (union_subset hA hR),xgJ hA,
      xgJ hR,← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hp0:(p:ℝ) ≠ 0:=by exact_mod_cast (hP p hp).ne_zero
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hP p hp).two_le
    have hden:2*(p:ℝ) - 1 ≠ 0:=by linarith only [hp2]
    have hden' : -1+(p:ℝ)*2 ≠ 0:=by linarith only [hp2]
    by_cases ha:p ∈ A <;> by_cases hr:p ∈ R
    · exact False.elim ((disjoint_left.mp hd) ha hr)
    · simp only [mem_union,ha,hr,true_or,ite_true,ite_false,xal]
      ring
    · simp only [mem_union,ha,hr,false_or,ite_true,ite_false,xal]
      field_simp [hp0,hden,hden']
      linear_combination - (mul_inv_cancel₀ hden')
    · simp only [mem_union,ha,hr,false_or,ite_false,xal]
      field_simp [hp0,hden,hden']
      linear_combination mul_inv_cancel₀ hden'
  · rw [xaH,if_neg hd]
    obtain ⟨p,hpA,hpR⟩:=not_disjoint_iff.mp hd
    have hzero:xab P (xal A) R = 0:=by
      unfold xab
      have hz:(∏ p ∈ R,xal A p) = 0:=by
        apply prod_eq_zero hpR
        simp only [xal,hpA,ite_true]
      rw [hz,zero_mul]
    rw [hzero,mul_zero]
open Classical in
theorem xkl (B L:ℕ) (τ C:ℝ) {A:Finset ℕ}
    (hA:A ⊆ xaa B) :
    (∑ R ∈ (xaa B).powerset,
      if xaf B L τ C R then 0 else xaH (xaa B) A R) =
      xab (xaa B) (fun p => (1/2:ℝ)/p) A *
        xdd B L τ C (xal A):=by
  classical
  unfold xdd
  rw [mul_sum]
  apply sum_congr rfl
  intro R hR
  have hP : ∀ p ∈ xaa B,p.Prime:=
    fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  rw [xeo hP hA (mem_powerset.mp hR)]
  split_ifs <;> simp only [mul_zero]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xgK {α:Type*} [DecidableEq α]
    (P Q:Finset α) (hd:Disjoint P Q) :
    (P ∪ Q).powerset ≃ P.powerset × Q.powerset where
  toFun S:=(⟨S.val ∩ P,mem_powerset.mpr inter_subset_right⟩,
    ⟨S.val ∩ Q,mem_powerset.mpr inter_subset_right⟩)
  invFun AB:=⟨AB.1.val ∪ AB.2.val,mem_powerset.mpr
    (union_subset_union (mem_powerset.mp AB.1.property) (mem_powerset.mp AB.2.property))⟩
  left_inv S:=by
    apply Subtype.ext
    ext p
    have hs:=mem_powerset.mp S.property
    simp only [mem_union,mem_inter]
    constructor
    · tauto
    · intro hp
      exact (mem_union.mp (hs hp)).elim (fun h => Or.inl ⟨hp,h⟩) (fun h => Or.inr ⟨hp,h⟩)
  right_inv AB:=by
    apply Prod.ext <;> apply Subtype.ext <;> ext p
    · have ha:=mem_powerset.mp AB.1.property
      have hb:=mem_powerset.mp AB.2.property
      simp only [mem_union,mem_inter]
      constructor
      · rintro ⟨hp | hp,hP⟩
        · exact hp
        · exact False.elim (disjoint_left.mp hd hP (hb hp))
      · intro hp
        exact ⟨Or.inl hp,ha hp⟩
    · have ha:=mem_powerset.mp AB.1.property
      have hb:=mem_powerset.mp AB.2.property
      simp only [mem_union,mem_inter]
      constructor
      · rintro ⟨hp | hp,hQ⟩
        · exact False.elim (disjoint_left.mp hd (ha hp) hQ)
        · exact hp
      · intro hp
        exact ⟨Or.inr hp,hb hp⟩
theorem xfq {α:Type*} [DecidableEq α]
    {P Q A D:Finset α} (hd:Disjoint P Q) (hA:A ⊆ P) (hD:D ⊆ Q)
    (q:α → ℝ) :
    xab (P ∪ Q) q (A ∪ D) =
      xab P q A*xab Q q D:=by
  classical
  have had:Disjoint A D:=hd.mono hA hD
  have hdiff:(P ∪ Q) \ (A ∪ D) = (P \ A) ∪ (Q \ D):=by
    ext p
    simp only [Finset.mem_sdiff,mem_union]
    have hAP:=@hA p
    have hDQ:=@hD p
    have hn : ¬(p ∈ P ∧ p ∈ Q):=fun h => disjoint_left.mp hd h.1 h.2
    tauto
  have hdd:Disjoint (P \ A) (Q \ D):=hd.mono sdiff_subset sdiff_subset
  unfold xab
  rw [hdiff,prod_union had,prod_union hdd]
  ring
theorem xim {α:Type*} [DecidableEq α]
    (P Q:Finset α) (hd:Disjoint P Q) (q:α → ℝ) (F:Finset α → ℝ) :
    (∑ S ∈ (P ∪ Q).powerset,xab (P ∪ Q) q S*F S) =
      ∑ A ∈ P.powerset,∑ D ∈ Q.powerset,
        xab P q A*xab Q q D*F (A ∪ D):=by
  classical
  have he:=(xgK P Q hd).symm.sum_comp
    (fun S:(P ∪ Q).powerset => xab (P ∪ Q) q S.val*F S.val)
  rw [Fintype.sum_prod_type] at he
  calc
    _ = ∑ S:(P ∪ Q).powerset,xab (P ∪ Q) q S.val*F S.val:=
      (sum_coe_sort _ _).symm
    _ = ∑ A:P.powerset,∑ D:Q.powerset,
        xab (P ∪ Q) q (A.val ∪ D.val)*F (A.val ∪ D.val):=he.symm
    _ = ∑ A ∈ P.powerset,∑ D ∈ Q.powerset,
        xab (P ∪ Q) q (A ∪ D)*F (A ∪ D):=by
      exact (sum_coe_sort P.powerset (fun A => ∑ D:Q.powerset,
        xab (P ∪ Q) q (A ∪ D.val)*F (A ∪ D.val))).trans
        (sum_congr rfl (fun A _ => sum_coe_sort Q.powerset
          (fun D => xab (P ∪ Q) q (A ∪ D)*F (A ∪ D))))
    _ = _:=by
      apply sum_congr rfl
      intro A hA
      apply sum_congr rfl
      intro D hD
      rw [xfq hd (mem_powerset.mp hA) (mem_powerset.mp hD)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def xai {α:Type*} [DecidableEq α]
    (S T:Finset α):ℝ:=if T ⊆ S then (1/2:ℝ)^S.card else 0
theorem xkk {α:Type*} [DecidableEq α]
    (P:Finset α) (S T:P.powerset) :
    xcX (xaO P S) (xaO P T) =
      xai S.val T.val:=by
  classical
  have heq:xcX (xaO P S) (xaO P T) =
      ∏ p ∈ P,if p ∈ S.val then (1/2:ℝ) else if p ∈ T.val then 0 else 1:=by
    unfold xcX xat
    calc
      _ = ∏ p:P,if p.val ∈ S.val then (1/2:ℝ) else if p.val ∈ T.val then 0 else 1:=by
        apply prod_congr rfl
        intro p _
        by_cases hs:p.val ∈ S.val <;> by_cases ht:p.val ∈ T.val <;>
          norm_num [xaO,xdo,xaG,hs,ht]
      _ = _:=prod_coe_sort P (fun p => if p ∈ S.val then (1/2:ℝ) else if p ∈ T.val then 0 else 1)
  rw [heq]
  by_cases ht:T.val ⊆ S.val
  · rw [xai,if_pos ht]
    have hp (p:α):(if p ∈ S.val then (1/2:ℝ) else if p ∈ T.val then 0 else 1) =
        if p ∈ S.val then (1/2:ℝ) else 1:=by
      by_cases hs:p ∈ S.val
      · simp [hs]
      · have hn:p ∉ T.val:=fun h => hs (ht h)
        simp [hs,hn]
    simp_rw [hp]
    rw [← prod_filter]
    have hf:P.filter (fun p => p ∈ S.val) = S.val:=by
      ext p
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hp => (mem_powerset.mp S.property) hp)
    rw [hf,prod_const]
  · rw [xai,if_neg ht]
    obtain ⟨p,hpT,hpS⟩:=not_subset.mp ht
    apply prod_eq_zero (mem_powerset.mp T.property hpT)
    simp only [hpT,hpS,ite_false,ite_true]
theorem xol {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) {T:Finset α} (hT:T ⊆ P) :
    (∑ S ∈ P.powerset,xab P q S*xai S T) =
      xab P (fun p => q p/2) T:=by
  classical
  let t:P.powerset:=⟨T,mem_powerset.mpr hT⟩
  have h:=xkj (fun p:P => q p.val) (xaO P t)
  rw [← (xaO P).sum_comp] at h
  change (∑ s:P.powerset,
    xat (fun p:P => xaG (q p.val)) (xaO P s) *
      xcX (xaO P s) (xaO P t)) =
    xat (fun p:P => xaG (q p.val/2)) (xaO P t) at h
  simp_rw [xdj,xkk] at h
  rw [xdj P (fun p => q p/2) t] at h
  exact (sum_coe_sort P.powerset (fun S => xab P q S*xai S T)).symm.trans h
theorem xok {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (F:Finset α → ℝ) :
    (∑ S ∈ P.powerset,xab P q S *
      ∑ T ∈ P.powerset,xai S T*F T) =
      ∑ T ∈ P.powerset,xab P (fun p => q p/2) T*F T:=by
  classical
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  rw [← sum_mul,xol P q (mem_powerset.mp hT)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xeR {α:Type*} [DecidableEq α]
    (P Q:Finset α) (hd:Disjoint P Q) (F:Finset α → ℝ) :
    (∑ S ∈ (P ∪ Q).powerset,F S) = ∑ A ∈ P.powerset,∑ D ∈ Q.powerset,F (A ∪ D):=by
  classical
  have he:=(xgK P Q hd).symm.sum_comp (fun S:(P ∪ Q).powerset => F S.val)
  rw [Fintype.sum_prod_type] at he
  calc
    _ = ∑ S:(P ∪ Q).powerset,F S.val:=(sum_coe_sort _ _).symm
    _ = ∑ A:P.powerset,∑ D:Q.powerset,F (A.val ∪ D.val):=he.symm
    _ = _:=(sum_coe_sort P.powerset (fun A => ∑ D:Q.powerset,F (A ∪ D.val))).trans
      (sum_congr rfl (fun A _ => sum_coe_sort Q.powerset (fun D => F (A ∪ D))))
theorem xgN {α:Type*} [DecidableEq α]
    {P Q S R U V:Finset α} (hd:Disjoint P Q)
    (hS:S ⊆ P) (hR:R ⊆ Q) (hU:U ⊆ P) (hV:V ⊆ Q) :
    xai (S ∪ R) (U ∪ V) = xai S U*xai R V:=by
  classical
  have hu:U ∪ V ⊆ S ∪ R ↔ U ⊆ S ∧ V ⊆ R:=by
    constructor
    · intro h
      constructor
      · intro p hp
        rcases mem_union.mp (h (mem_union_left V hp)) with hs | hr
        · exact hs
        · exact False.elim (disjoint_left.mp hd (hU hp) (hR hr))
      · intro p hp
        rcases mem_union.mp (h (mem_union_right U hp)) with hs | hr
        · exact False.elim (disjoint_left.mp hd (hS hs) (hV hp))
        · exact hr
    · rintro ⟨hu,hv⟩
      exact union_subset_union hu hv
  have hc:=card_union_of_disjoint (hd.mono hS hR)
  by_cases hus:U ⊆ S <;> by_cases hvr:V ⊆ R <;>
    simp [xai,hu,hus,hvr,hc,pow_add]
noncomputable def xaC {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (S T:Finset α):ℝ:=
  xab P q S*xai S T
theorem xlh {α:Type*} [DecidableEq α]
    {P Q S R U V:Finset α} (hd:Disjoint P Q)
    (hS:S ⊆ P) (hR:R ⊆ Q) (hU:U ⊆ P) (hV:V ⊆ Q) (q:α → ℝ) :
    xaC (P ∪ Q) q (S ∪ R) (U ∪ V) =
      xaC P q S U*xaC Q q R V:=by
  unfold xaC
  rw [xfq hd hS hR,xgN hd hS hR hU hV]
  ring
theorem xlg {α:Type*} [DecidableEq α]
    (P Q:Finset α) (hd:Disjoint P Q) (q:α → ℝ) (F:Finset α → Finset α → ℝ) :
    (∑ S ∈ (P ∪ Q).powerset,∑ T ∈ (P ∪ Q).powerset,
      xaC (P ∪ Q) q S T*F S T) =
      ∑ S ∈ P.powerset,∑ R ∈ Q.powerset,∑ U ∈ P.powerset,∑ V ∈ Q.powerset,
        xaC P q S U*xaC Q q R V*F (S ∪ R) (U ∪ V):=by
  rw [xeR P Q hd]
  apply sum_congr rfl
  intro S hS
  apply sum_congr rfl
  intro R hR
  rw [xeR P Q hd]
  apply sum_congr rfl
  intro U hU
  apply sum_congr rfl
  intro V hV
  rw [xlh hd (mem_powerset.mp hS) (mem_powerset.mp hR)
    (mem_powerset.mp hU) (mem_powerset.mp hV)]
open Classical in
theorem xdP {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (k:ℝ)
    (hq : ∀ p ∈ P,0 ≤ q p ∧ q p ≤ 1) :
    (∑ S ∈ P.powerset,if k ≤ (S.card:ℝ) then xaC P q S ∅ else 0) ≤
      (1/2:ℝ)^k:=by
  have hpow {n:ℕ} (hn:k ≤ (n:ℝ)):(1/2:ℝ)^n ≤ (1/2:ℝ)^k:=by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hn
  calc
    _ ≤ ∑ S ∈ P.powerset,xab P q S*(1/2:ℝ)^k:=by
      apply sum_le_sum
      intro S hS
      have hm:=xaE (mem_powerset.mp hS) hq
      split_ifs with hs
      · unfold xaC xai
        simp only [empty_subset,ite_true]
        exact mul_le_mul_of_nonneg_left (hpow hs) hm
      · exact mul_nonneg hm (Real.rpow_nonneg (by norm_num) _)
    _ = _:=by rw [← sum_mul,xcu,one_mul]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xer (P A:Finset ℕ) (hA:A ⊆ P) (F:Finset ℕ → ℝ) :
    (∑ S ∈ P.powerset,xab P (fun p => 1/(p:ℝ)) S *
      xai S A*F (S \ A)) =
      ∑ R ∈ P.powerset,xaH P A R*F R:=by
  classical
  calc
    _ = ∑ S ∈ P.powerset.filter (fun S => A ⊆ S),
        xab P (fun p => 1/(p:ℝ)) S*(1/2:ℝ)^S.card*F (S \ A):=by
      rw [sum_filter]
      apply sum_congr rfl
      intro S _
      unfold xai
      split_ifs <;> ring
    _ = ∑ R ∈ P.powerset.filter (fun R => Disjoint A R),xaH P A R*F R:=by
      apply sum_bij (fun S _ => S \ A)
      · intro S hS
        obtain ⟨hSP,_⟩:=mem_filter.mp hS
        exact mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp hSP)),
          disjoint_sdiff_self_right⟩
      · intro S hS T hT heq
        have hAS:=(mem_filter.mp hS).2
        have hAT:=(mem_filter.mp hT).2
        calc
          S = A ∪ (S \ A):=(union_sdiff_of_subset hAS).symm
          _ = A ∪ (T \ A):=congrArg (fun R => A ∪ R) heq
          _ = T:=union_sdiff_of_subset hAT
      · intro R hR
        obtain ⟨hRP,hd⟩:=mem_filter.mp hR
        refine ⟨A ∪ R,mem_filter.mpr ⟨mem_powerset.mpr
          (union_subset hA (mem_powerset.mp hRP)),subset_union_left⟩,?_⟩
        ext p
        have hn:p ∈ R → p ∉ A:=fun hr ha => disjoint_left.mp hd ha hr
        simp only [Finset.mem_sdiff,mem_union]
        tauto
      · intro S hS
        have hAS:=(mem_filter.mp hS).2
        have hd:Disjoint A (S \ A):=disjoint_sdiff_self_right
        rw [xaH,if_pos hd,union_sdiff_of_subset hAS]
    _ = _:=by
      rw [sum_filter]
      apply sum_congr rfl
      intro R _
      by_cases hd:Disjoint A R
      · simp only [hd,ite_true]
      · simp only [hd,ite_false,xaH,zero_mul]
theorem xns (A R:Finset ℕ) (hd:Disjoint A R)
    (F:Finset ℕ → Finset ℕ → ℝ) :
    (∑ C ∈ (A ∪ R).powerset,xai (A ∪ R) C*F C ((A ∪ R) \ C)) =
      ∑ I ∈ A.powerset,∑ U ∈ R.powerset,
        xai A I*xai R U *
          F (I ∪ U) ((A \ I) ∪ (R \ U)):=by
  rw [xeR A R hd]
  apply sum_congr rfl
  intro I hI
  apply sum_congr rfl
  intro U hU
  have hIA:=mem_powerset.mp hI
  have hUR:=mem_powerset.mp hU
  rw [xgN hd (Subset.refl A) (Subset.refl R) hIA hUR]
  have hdiff:(A ∪ R) \ (I ∪ U) = (A \ I) ∪ (R \ U):=by
    ext p
    have hi:=@hIA p
    have hu:=@hUR p
    have hn : ¬(p ∈ A ∧ p ∈ R):=fun h => disjoint_left.mp hd h.1 h.2
    simp only [Finset.mem_sdiff,mem_union]
    tauto
  rw [hdiff]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xcR (P:Finset ℕ)
    (F:Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ):ℝ:=
  ∑ S ∈ P.powerset,∑ A ∈ P.powerset,∑ D ∈ P.powerset,
    xab P (fun p => 1/(p:ℝ)) S *
      xai S A*xai S D*F A (S \ A) D (S \ D)
theorem xgM {P S:Finset ℕ} (hS:S ⊆ P)
    (F:Finset ℕ → ℝ) :
    (∑ D ∈ P.powerset,xai S D*F D) =
      ∑ D ∈ S.powerset,xai S D*F D:=by
  classical
  symm
  apply sum_subset (powerset_mono.mpr hS)
  intro D _ hD
  have hn : ¬ D ⊆ S:=fun h => hD (mem_powerset.mpr h)
  simp only [xai,hn,ite_false,zero_mul]
theorem xoK (P:Finset ℕ)
    (F:Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    xcR P F =
      ∑ A ∈ P.powerset,∑ R ∈ P.powerset,xaH P A R *
        ∑ I ∈ A.powerset,∑ U ∈ R.powerset,
          xai A I*xai R U *
            F A R (I ∪ U) ((A \ I) ∪ (R \ U)):=by
  classical
  unfold xcR
  rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  have hAP:=mem_powerset.mp hA
  let H:Finset ℕ → ℝ:=fun R => ∑ D ∈ P.powerset,
    xai (A ∪ R) D*F A R D ((A ∪ R) \ D)
  have hpoint (S:Finset ℕ) :
      (∑ D ∈ P.powerset,xab P (fun p => 1/(p:ℝ)) S *
        xai S A*xai S D*F A (S \ A) D (S \ D)) =
      xab P (fun p => 1/(p:ℝ)) S*xai S A*H (S \ A):=by
    by_cases hAS:A ⊆ S
    · dsimp [H]
      rw [union_sdiff_of_subset hAS,mul_sum]
      apply sum_congr rfl
      intro D _
      ring
    · simp only [xai,hAS,ite_false,mul_zero,zero_mul,sum_const_zero]
  simp_rw [hpoint]
  rw [xer P A hAP H]
  apply sum_congr rfl
  intro R hR
  by_cases hd:Disjoint A R
  · have hARP:A ∪ R ⊆ P:=union_subset hAP (mem_powerset.mp hR)
    dsimp [H]
    rw [xgM hARP]
    rw [xns A R hd]
  · simp only [xaH,hd,ite_false,zero_mul]
theorem xoJ (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (F:Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    xcR P F =
      ∑ A ∈ P.powerset,xab P (fun p => (1/2:ℝ)/p) A *
        ∑ R ∈ P.powerset,xab P (xal A) R *
          ∑ I ∈ A.powerset,∑ U ∈ R.powerset,
            xai A I*xai R U *
              F A R (I ∪ U) ((A \ I) ∪ (R \ U)):=by
  rw [xoK]
  apply sum_congr rfl
  intro A hA
  rw [mul_sum]
  apply sum_congr rfl
  intro R hR
  rw [xeo hP (mem_powerset.mp hA) (mem_powerset.mp hR)]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
open Classical in
theorem xko
    (hM:PublishedInputs.xae) {κ:ℝ} (hκ:0 < κ) :
    ∃ K:ℝ,0 < K ∧ ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ →
      ∃ ε:ℕ → ℝ,(∀ B,0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B:ℕ in atTop,∀ (A:Finset ℕ) (C:ℝ),0 ≤ C → A ⊆ xaa B →
          (∏ p ∈ A,p:ℕ) ≤ Real.exp (κ*B) →
          (∑ R ∈ (xaa B).powerset,
            if xaf B L τ C R then 0 else xaH (xaa B) A R) ≤
            xab (xaa B) (fun p => (1/2:ℝ)/p) A *
              K*(ε B+Real.exp (-(1/10:ℝ)*C)):=by
  obtain ⟨K,hK,hbound⟩:=xmy hM hκ
  refine ⟨K,hK,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε,hlim,hevent⟩:=hbound L τ hL hτ
  refine ⟨ε,hε,hlim,?_⟩
  filter_upwards [hevent] with B hB
  intro A C hC hA hprod
  rw [xkl B L τ C hA,mul_assoc]
  apply mul_le_mul_of_nonneg_left (hB A C hC hA hprod)
  apply xaE hA
  intro p hp
  have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.two_le
  refine ⟨by positivity,?_⟩
  exact (div_le_one (by linarith only [hp2] : (0:ℝ) < p)).mpr (by linarith only [hp2])
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xcy {P A R:Finset ℕ}
    (hP : ∀ p ∈ P,p.Prime) (hA:A ⊆ P) (hR:R ⊆ P) :
    0 ≤ xaH P A R:=by
  unfold xaH
  split_ifs
  · apply mul_nonneg _ (by positivity)
    apply xaE (union_subset hA hR)
    intro p hp
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hP p hp).two_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
  · exact le_rfl
theorem xcY {P A:Finset ℕ}
    (hP : ∀ p ∈ P,p.Prime) (hA:A ⊆ P) :
    (∑ R ∈ P.powerset,xaH P A R) =
      xab P (fun p => (1/2:ℝ)/p) A:=by
  calc
    _ = ∑ R ∈ P.powerset,
        xab P (fun p => (1/2:ℝ)/p) A *
          xab P (xal A) R:=by
      apply sum_congr rfl
      intro R hR
      exact xeo hP hA (mem_powerset.mp hR)
    _ = _:=by rw [← mul_sum,xcu,mul_one]
open Classical in
noncomputable def xbX (B L:ℕ) (τ C:ℝ) (A D:Finset ℕ):ℝ:=
  ∑ R ∈ (xaa B).powerset,∑ Q ∈ (xaa B).powerset,
    if xaf B L τ C R ∧ xaf B L τ C Q then 0 else
      xaH (xaa B) A R *
        xaH (xaa B) D Q
open Classical in
theorem xkh (B L:ℕ) (τ C:ℝ) {A D:Finset ℕ}
    (hA:A ⊆ xaa B) (hD:D ⊆ xaa B) :
    xbX B L τ C A D ≤
      (∑ R ∈ (xaa B).powerset,
        if xaf B L τ C R then 0 else xaH (xaa B) A R) *
          xab (xaa B) (fun p => (1/2:ℝ)/p) D +
      xab (xaa B) (fun p => (1/2:ℝ)/p) A *
        (∑ Q ∈ (xaa B).powerset,
          if xaf B L τ C Q then 0 else xaH (xaa B) D Q):=by
  classical
  have hP : ∀ p ∈ xaa B,p.Prime:=xam B
  rw [← xcY hP hD,← xcY hP hA,
    sum_mul_sum,sum_mul_sum,← sum_add_distrib]
  unfold xbX
  apply sum_le_sum
  intro R hR
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro Q hQ
  have hx:=xcy hP hA (mem_powerset.mp hR)
  have hy:=xcy hP hD (mem_powerset.mp hQ)
  by_cases hr:xaf B L τ C R <;> by_cases hq:xaf B L τ C Q
  all_goals simp only [hr,hq,and_self,and_true,and_false,ite_true,ite_false,
    zero_mul,mul_zero,zero_add,add_zero]
  all_goals nlinarith only [mul_nonneg hx hy]
theorem xkn
    (hM:PublishedInputs.xae) {κ:ℝ} (hκ:0 < κ) :
    ∃ K:ℝ,0 < K ∧ ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ →
      ∃ ε:ℕ → ℝ,(∀ B,0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B:ℕ in atTop,∀ (A D:Finset ℕ) (C:ℝ),0 ≤ C →
          A ⊆ xaa B → D ⊆ xaa B →
          (∏ p ∈ A,p:ℕ) ≤ Real.exp (κ*B) →
          (∏ p ∈ D,p:ℕ) ≤ Real.exp (κ*B) →
          xbX B L τ C A D ≤
            (xab (xaa B) (fun p => (1/2:ℝ)/p) A *
              xab (xaa B) (fun p => (1/2:ℝ)/p) D) *
                K*(ε B+Real.exp (-(1/10:ℝ)*C)):=by
  obtain ⟨K,hK,hbound⟩:=xko hM hκ
  refine ⟨2*K,by positivity,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε0,hε,hevent⟩:=hbound L τ hL hτ
  refine ⟨ε,hε0,hε,?_⟩
  filter_upwards [hevent] with B hb
  intro A D C hC hA hD ha hd
  have hq : ∀ p ∈ xaa B,0 ≤ (1/2:ℝ)/p ∧ (1/2:ℝ)/p ≤ 1:=by
    intro p hp
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (xam B p hp).two_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
  have hA0:=xaE hA hq
  have hD0:=xaE hD hq
  have ha':=mul_le_mul_of_nonneg_right (hb A C hC hA ha) hD0
  have hd':=mul_le_mul_of_nonneg_left (hb D C hC hD hd) hA0
  have hu:=xkh B L τ C hA hD
  nlinarith only [hu,ha',hd']
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgd (P:Finset ℕ) (z:ℝ)
    (S:Finset (ℕ × ℕ)) (f:ℕ × ℕ → ℝ) :
    (∑ ac ∈ S,f ac*(xah P z ac.1*xah P z ac.2)) =
      ∑ A ∈ P.powerset,∑ D ∈ P.powerset,
        if (∏ p ∈ A,p,∏ p ∈ D,p) ∈ S then
          f (∏ p ∈ A,p,∏ p ∈ D,p) *
            (xab P (fun p => z/p) A*xab P (fun p => z/p) D)
        else 0:=by
  classical
  unfold xah
  simp_rw [sum_mul_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  have hpoint (ac:ℕ × ℕ) :
      f ac*((if (∏ p ∈ A,p) = ac.1 then xab P (fun p => z/p) A else 0) *
        (if (∏ p ∈ D,p) = ac.2 then xab P (fun p => z/p) D else 0)) =
      if ac = (∏ p ∈ A,p,∏ p ∈ D,p) then
        f ac*(xab P (fun p => z/p) A*xab P (fun p => z/p) D)
      else 0:=by
    rcases ac with ⟨a,c⟩
    by_cases ha:(∏ p ∈ A,p) = a <;> by_cases hc:(∏ p ∈ D,p) = c
    all_goals simp only [ha,hc,ite_true,ite_false,zero_mul,mul_zero,Prod.mk.injEq]
    all_goals simp_all only [eq_comm,and_self,and_true,and_false,ite_false]
  simp_rw [hpoint]
  simp
theorem xeF (P:Finset ℕ) (z:ℝ) (S:Finset (ℕ × ℕ)) :
    (∑ ac ∈ S,xah P z ac.1*xah P z ac.2) =
      ∑ A ∈ P.powerset,∑ D ∈ P.powerset,
        if (∏ p ∈ A,p,∏ p ∈ D,p) ∈ S then
          xab P (fun p => z/p) A*xab P (fun p => z/p) D
        else 0:=by
  simpa only [one_mul] using xgd P z S (fun _ => 1)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgx
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ) (θ:ℕ → ℝ) (u v Z:ℕ),
      u ≤ v → 2 ≤ Z → (∀ p ∈ P,p.Prime ∧ p ≤ Z ∧ 2 ≤ p) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ n ∈ Ico u v,∏ p ∈ P,xbk (θ p) 0 (n:ZMod p)) ≤
        C*((v:ℝ) - u)*(∏ p ∈ P,(1 - (1 - θ p)/p))+2*(Z+1:ℝ)*Z:=by
  classical
  obtain ⟨C,hC,hbound⟩:=xoU hFord hM (by norm_num:0 < (1:ℕ))
  refine ⟨C,hC,?_⟩
  intro P θ u v Z huv hZ hP hθ
  have hb:=hbound P (fun _ => {0}) θ u v Z huv hZ
    (fun p hp => by simpa using hP p hp) (fun _ _ => by simp) hθ
  have heq (n:ℕ):(∏ p ∈ rootEvents P (fun _ => {0}) n,θ p) =
      ∏ p ∈ P,xbk (θ p) 0 (n:ZMod p):=by
    simp only [rootEvents,prod_filter,mem_singleton,xbk]
    congr!
  simp_rw [heq] at hb
  have hfactor (p:ℕ):1 - 1/(p:ℝ)+1/p*θ p = 1 - (1 - θ p)/p:=by ring
  simpa only [card_singleton,Nat.cast_one,pow_one,hfactor] using hb
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xnI
    (hM:PublishedInputs.xae) {δ:ℝ} (hδ:0 < δ) :
    ∃ M:ℝ,0 < M ∧ ∀ B Z:ℕ,1 < B → xac B ≤ Z → δ*B ≤ Real.log Z →
      ∀ (Q:Finset ℕ) (s:ℝ),Real.exp s ≤ 2 →
      xaI B*xdW (xac B) Z Q s ≤
      M*Real.exp (((Real.exp s - 1)/2)*xaM (xac B) Z Q):=by
  obtain ⟨C,hC,hbound⟩:=xjr hM hδ
  refine ⟨C*Real.exp 4,by positivity,?_⟩
  intro B Z hB hPZ hlog Q s hs
  calc
    _ ≤ xaI B*(xcb (xac B) Z *
        Real.exp (((Real.exp s - 1)/2)*xaM (xac B) Z Q+4)):=
      mul_le_mul_of_nonneg_left (xox _ _ Q hs) (xcv B)
    _ = (xaI B*xcb (xac B) Z) *
        Real.exp 4*Real.exp (((Real.exp s - 1)/2)*xaM (xac B) Z Q):=by
      rw [Real.exp_add]; ring
    _ ≤ _:=by gcongr; exact hbound B Z hB hPZ hlog
theorem xgu
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C ∧ ∀ B Z u v:ℕ,
      1 < B → 2 ≤ Z → xac B ≤ Z → δ*B ≤ Real.log Z → u ≤ v →
      ∀ (Q:Finset ℕ) (s:ℝ),Real.exp s ≤ 2 →
      (∑ n ∈ Ico u v,xcP B Q s n) ≤
      C*((v:ℝ) - u)*Real.exp (((Real.exp s - 1)/2) *
        xaM (xac B) Z Q) +
      xaI B*(2*(Z+1:ℝ)*Z):=by
  obtain ⟨Cs,hCs,hsieve⟩:=xgx hFord hM
  obtain ⟨M,hMpos,hnorm⟩:=xnI hM hδ
  refine ⟨Cs*M,mul_pos hCs hMpos,?_⟩
  intro B Z u v hB hZ hPZ hlog huv Q s hs
  have hP : ∀ p ∈ xaS Z,p.Prime ∧ p ≤ Z ∧ 2 ≤ p:=by
    intro p hp
    obtain ⟨hpZ,hp6⟩:=mem_filter.mp hp
    exact ⟨(Nat.mem_primesLE.mp hpZ).2,(Nat.mem_primesLE.mp hpZ).1,by omega⟩
  have hb:=hsieve (xaS Z) (xbz (xac B) Q s) u v Z huv hZ hP
    (fun p _ => xdX _ Q hs p)
  have hlen:0 ≤ (v:ℝ) - u:=sub_nonneg.mpr (by exact_mod_cast huv)
  have hmain:=mul_le_mul_of_nonneg_left (hnorm B Z hB hPZ hlog Q s hs)
    (mul_nonneg hCs.le hlen)
  calc
    _ ≤ ∑ n ∈ Ico u v,xaI B *
        ∏ p ∈ xaS Z,xbk (xbz (xac B) Q s p) 0 (n:ZMod p):=
      sum_le_sum (fun n _ => xov B Z Q hs n)
    _ = xaI B*(∑ n ∈ Ico u v,
        ∏ p ∈ xaS Z,xbk (xbz (xac B) Q s p) 0 (n:ZMod p)):=
      (mul_sum _ _ _).symm
    _ ≤ xaI B*(Cs*((v:ℝ) - u) *
        xdW (xac B) Z Q s+2*(Z+1:ℝ)*Z):=
      mul_le_mul_of_nonneg_left hb (xcv B)
    _ ≤ _:=by
      dsimp only [xdW] at hmain ⊢
      nlinarith only [hmain]
theorem xgt
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C ∧ ∀ B Z u v:ℕ,
      1 < B → 2 ≤ Z → xac B ≤ Z → δ*B ≤ Real.log Z → u ≤ v →
      ∀ (Q:Finset ℕ) (s r:ℝ),Real.exp s ≤ 2 →
      (∑ n ∈ Ico u v,if s*r ≤ s*xcm Q n then xag B n else 0) ≤
      C*((v:ℝ) - u)*Real.exp (-s*r+((Real.exp s - 1)/2) *
        xaM (xac B) Z Q) +
      Real.exp (-s*r)*xaI B*(2*(Z+1:ℝ)*Z):=by
  obtain ⟨C,hC,hbound⟩:=xgu hFord hM hδ
  refine ⟨C,hC,?_⟩
  intro B Z u v hB hZ hPZ hlog huv Q s r hs
  have hm:=xoS (Ico u v) (xag B) (fun n => xcm Q n) s r
    (fun n _ => xbm B n)
  have hb:=mul_le_mul_of_nonneg_left (hbound B Z u v hB hZ hPZ hlog huv Q s hs)
    (Real.exp_pos (-s*r)).le
  have h:=hm.trans hb
  simpa only [xcP,mul_add,Real.exp_add,mul_assoc,mul_left_comm,mul_comm] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
private theorem xeu {P Q:Prop} [Decidable P] [Decidable Q] {w:ℝ}
    (hw:0 ≤ w) (h:P → Q):(if P then w else 0) ≤ if Q then w else 0:=by
  split_ifs with hp hq hq
  · rfl
  · exact False.elim (hq (h hp))
  · exact hw
  · rfl
open Classical in
theorem xnE {B n:ℕ} (g τ s:ℝ) (hs:0 < s) :
    (if (g/2+τ)*xao B < ((primePrefix B g (xaj B n)).card:ℝ)
      then xag B n else 0) ≤
    if s*((g/2+τ)*xao B) ≤
      s*xcm (primePrefix B g (xaa B)) n then xag B n else 0:=by
  by_cases hn:n = 0
  · simp only [hn,xek,ite_self,le_refl]
  · apply xeu (xbm B n)
    intro h
    rw [← xfA (B:=B) hn g]
    exact mul_le_mul_of_nonneg_left h.le hs.le
open Classical in
theorem xnB {B n:ℕ} (g τ s:ℝ) (hs:0 < s) :
    (if ((primePrefix B g (xaj B n)).card:ℝ) < (g/2 - τ)*xao B
      then xag B n else 0) ≤
    if (-s)*((g/2 - τ)*xao B) ≤
      (-s)*xcm (primePrefix B g (xaa B)) n then xag B n else 0:=by
  by_cases hn:n = 0
  · simp only [hn,xek,ite_self,le_refl]
  · apply xeu (xbm B n)
    intro h
    rw [← xfA (B:=B) hn g]
    exact mul_le_mul_of_nonpos_left h.le (by linarith only [hs])
open Classical in
theorem xnF {B n i:ℕ} (C:ℝ) :
    (if (((xaj B n).filter (fun p:ℕ => xad B i < Real.log p)).card:ℝ) <
      (2/5:ℝ)*Real.log ((B:ℝ)/xad B i) - C then xag B n else 0) ≤
    if (-(1/10:ℝ))*((2/5:ℝ)*Real.log ((B:ℝ)/xad B i) - C) ≤
      (-(1/10:ℝ))*xcm
        ((xaa B).filter (fun p:ℕ => xad B i < Real.log p)) n
      then xag B n else 0:=by
  by_cases hn:n = 0
  · simp only [hn,xek,ite_self,le_refl]
  · apply xeu (xbm B n)
    intro h
    rw [← xjs (B:=B) hn (xad B i)]
    exact mul_le_mul_of_nonpos_left h.le (by norm_num)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xby (B Z:ℕ):ℝ:=
  xaI B*(2*(Z+1:ℝ)*Z)
theorem xeN (B Z:ℕ):0 ≤ xby B Z:=by
  have hs:=xcv B
  unfold xby
  positivity
open Classical in
theorem xnC
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C ∧ ∀ B u v:ℕ,
      1 < B → 2 ≤ xan (δ/8) B → xac B ≤ xan (δ/8) B →
      (δ/16)*B ≤ Real.log (xan (δ/8) B) → u ≤ v →
      ∀ (g τ s:ℝ),0 < s → Real.exp s ≤ 2 → Real.exp (-s) ≤ 2 →
      (∑ n ∈ Ico u v,
        ((if ((primePrefix B g (xaj B n)).card:ℝ) <
          (g/2 - τ)*xao B then xag B n else 0) +
        (if (g/2+τ)*xao B <
          ((primePrefix B g (xaj B n)).card:ℝ) then xag B n else 0))) ≤
      C*((v:ℝ) - u)*(xcj B (δ/8) g τ s+xck B (δ/8) g τ s) +
      (Real.exp (s*((g/2 - τ)*xao B)) +
        Real.exp (-s*((g/2+τ)*xao B))) *
          xby B (xan (δ/8) B):=by
  obtain ⟨C,hC,hb⟩:=xgt hFord hM (by linarith:0 < δ/16)
  refine ⟨C,hC,?_⟩
  intro B u v hB hZ hPZ hlog huv g τ s hs he hen
  have hlo:=hb B (xan (δ/8) B) u v hB hZ hPZ hlog huv
    (primePrefix B g (xaa B)) (-s) ((g/2 - τ)*xao B) hen
  have hup:=hb B (xan (δ/8) B) u v hB hZ hPZ hlog huv
    (primePrefix B g (xaa B)) s ((g/2+τ)*xao B) he
  have hlow:=(sum_le_sum (fun n _ => xnB (B:=B) (n:=n) g τ s hs)).trans hlo
  have hupp:=(sum_le_sum (fun n _ => xnE (B:=B) (n:=n) g τ s hs)).trans hup
  simp only [neg_neg,mul_assoc] at hlow hupp
  rw [sum_add_distrib]
  have h:=add_le_add hlow hupp
  convert! h using 1
  simp only [xcj,xck,xby,mul_assoc]
  ring
open Classical in
theorem xnH
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C ∧ ∀ B u v:ℕ,
      1 < B → 2 ≤ xan (δ/8) B → xac B ≤ xan (δ/8) B →
      (δ/16)*B ≤ Real.log (xan (δ/8) B) → u ≤ v →
      ∀ (i:ℕ) (C₀:ℝ),
      (∑ n ∈ Ico u v,if (((xaj B n).filter
        (fun p:ℕ => xad B i < Real.log p)).card:ℝ) <
          (2/5:ℝ)*Real.log ((B:ℝ)/xad B i) - C₀
        then xag B n else 0) ≤
      C*((v:ℝ) - u)*xcD B i (δ/8) C₀ +
      Real.exp ((1/10:ℝ)*((2/5:ℝ)*Real.log ((B:ℝ)/xad B i) - C₀)) *
        xby B (xan (δ/8) B):=by
  obtain ⟨C,hC,hb⟩:=xgt hFord hM (by linarith:0 < δ/16)
  refine ⟨C,hC,?_⟩
  intro B u v hB hZ hPZ hlog huv i C₀
  have he:Real.exp (-(1/10:ℝ)) ≤ 2:=
    (Real.exp_le_exp.mpr (by norm_num : -(1/10:ℝ) ≤ 0)).trans (by norm_num)
  have h:=hb B (xan (δ/8) B) u v hB hZ hPZ hlog huv
    ((xaa B).filter (fun p:ℕ => xad B i < Real.log p)) (-(1/10:ℝ))
    ((2/5:ℝ)*Real.log ((B:ℝ)/xad B i) - C₀) he
  have hh:=(sum_le_sum (fun n _ => xnF (B:=B) (n:=n) (i:=i) C₀)).trans h
  simpa only [xcD,xby,neg_neg,mul_assoc] using hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem xgw {δ:ℝ} (hδ:0 < δ) :
    ∀ᶠ B:ℕ in atTop,∀ H:ℝ,Real.exp (δ*B) ≤ H →
      xby B (xan (δ/8) B) ≤ H/(B:ℝ)^10:=by
  have hlim:Tendsto (fun B:ℕ => 4*((B:ℝ)^11/Real.exp ((3*δ/4)*B)))
      atTop (𝓝 0):=by
    have h:=(isLittleO_pow_exp_pos_mul_atTop 11 (by linarith:0 < 3*δ/4)).tendsto_div_nhds_zero
    simpa only [Function.comp_def,mul_zero] using (h.comp tendsto_natCast_atTop_atTop).const_mul 4
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    xjj,xdg (by linarith:0 < δ/8),
    eventually_gt_atTop 0] with B hsmall hscale hcut hB
  intro H hH
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hF:1 ≤ Real.exp ((δ/8)*B):=Real.one_le_exp_iff.mpr (mul_nonneg (by linarith) hB0.le)
  have hZ0:(0:ℝ) ≤ xan (δ/8) B:=Nat.cast_nonneg _
  have hZplus:(xan (δ/8) B+1:ℝ) ≤ 2*Real.exp ((δ/8)*B):=by
    linarith only [hcut.2.2.2,hF]
  have hbound:xby B (xan (δ/8) B) ≤
      4*(B:ℝ)*Real.exp ((δ/4)*B):=by
    calc
      _ ≤ (B:ℝ)*(2*(2*Real.exp ((δ/8)*B))*Real.exp ((δ/8)*B)):=by
        unfold xby
        apply mul_le_mul hscale _ (by positivity) hB0.le
        gcongr
        exact hcut.2.2.2
      _ = _:=by
        rw [show (δ/4)*(B:ℝ) = (δ/8)*B+(δ/8)*B by ring,Real.exp_add]
        ring
  have hsmall' : 4*(B:ℝ)^11 ≤ Real.exp ((3*δ/4)*B):=by
    apply (div_le_one (Real.exp_pos _)).mp
    convert! hsmall using 1
    ring
  have htotal:(4*(B:ℝ)*Real.exp ((δ/4)*B))*(B:ℝ)^10 ≤ Real.exp (δ*B):=by
    calc
      _ = (4*(B:ℝ)^11)*Real.exp ((δ/4)*B):=by ring
      _ ≤ Real.exp ((3*δ/4)*B)*Real.exp ((δ/4)*B):=
        mul_le_mul_of_nonneg_right hsmall' (Real.exp_pos _).le
      _ = _:=by rw [← Real.exp_add]; congr 1; ring
  apply (le_div_iff₀ (pow_pos hB0 10)).mpr
  exact ((mul_le_mul_of_nonneg_right hbound (pow_nonneg hB0.le 10)).trans htotal).trans hH
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xnD
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C ∧ ∀ B u v:ℕ,
      1 < B → 2 ≤ xan (δ/8) B → xac B ≤ xan (δ/8) B →
      (δ/16)*B ≤ Real.log (xan (δ/8) B) → u ≤ v →
      ∀ (L:ℕ) (τ s:ℝ),0 < L → 0 ≤ τ → 0 < s → s ≤ 1 →
      Real.exp s ≤ 2 → Real.exp (-s) ≤ 2 →
      0 ≤ xao B → xao B ≤ Real.log B →
      (∑ n ∈ Ico u v,xcl B L τ (xaj B n) (xag B n)) ≤
      C*((v:ℝ) - u)*xbG B L (δ/8) τ s +
      2*L*B*xby B (xan (δ/8) B):=by
  classical
  obtain ⟨C,hC,hbound⟩:=xnC hFord hM hδ
  refine ⟨C,hC,?_⟩
  intro B u v hB hZ hPZ hlog huv L τ s hL hτ hs hs1 he hen hℓ hℓlog
  unfold xcl
  rw [sum_comm]
  have hh:=xgO (Icc 1 L)
    (fun i => ∑ n ∈ Ico u v,
      ((if ((primePrefix B ((i:ℝ)/L) (xaj B n)).card:ℝ) <
        (((i:ℝ)/L)/2 - τ)*xao B then xag B n else 0) +
      (if (((i:ℝ)/L)/2+τ)*xao B <
        ((primePrefix B ((i:ℝ)/L) (xaj B n)).card:ℝ) then xag B n else 0)))
    (fun i => xcj B (δ/8) ((i:ℝ)/L) τ s+xck B (δ/8) ((i:ℝ)/L) τ s)
    (fun i => Real.exp (s*((((i:ℝ)/L)/2 - τ)*xao B)) +
      Real.exp (-s*((((i:ℝ)/L)/2+τ)*xao B)))
    (R:=2*B) (xeN _ _)
    (fun i _ => hbound B u v hB hZ hPZ hlog huv ((i:ℝ)/L) τ s hs he hen)
    (fun i hi => by
      have hL' : (0:ℝ) < L:=by exact_mod_cast hL
      have hiL:(i:ℝ) ≤ L:=by exact_mod_cast (mem_Icc.mp hi).2
      have hm:=xlR (by omega:1 ≤ B)
        (div_nonneg (Nat.cast_nonneg i) hL'.le) ((div_le_one hL').mpr hiL) hτ hs.le hs1 hℓ hℓlog
      linarith only [hm.1,hm.2])
  convert! hh using 1
  simp only [xbG,Nat.card_Icc,Nat.add_sub_cancel]
  ring
theorem xnG
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C ∧ ∀ B u v:ℕ,
      1 < B → 2 ≤ xan (δ/8) B → xac B ≤ xan (δ/8) B →
      (δ/16)*B ≤ Real.log (xan (δ/8) B) → u ≤ v →
      1 ≤ Real.log (xac B) → ∀ (C₀:ℝ),0 ≤ C₀ →
      (∑ n ∈ Ico u v,xcr B C₀ (xaj B n) (xag B n)) ≤
      C*((v:ℝ) - u)*(∑ i ∈ xbV B,xcD B i (δ/8) C₀) +
      (B:ℝ)^2*xby B (xan (δ/8) B):=by
  classical
  obtain ⟨C,hC,hbound⟩:=xnH hFord hM hδ
  refine ⟨C,hC,?_⟩
  intro B u v hB hZ hPZ hlog huv hlogP C₀ hC₀
  simp_rw [xgQ _ _ hC₀ hlogP]
  rw [sum_comm]
  have hh:=xgO (xbV B)
    (fun i => ∑ n ∈ Ico u v,
      if (((xaj B n).filter (fun p:ℕ => xad B i < Real.log p)).card:ℝ) <
        (2/5:ℝ)*Real.log ((B:ℝ)/xad B i) - C₀ then xag B n else 0)
    (fun i => xcD B i (δ/8) C₀)
    (fun i => Real.exp ((1/10:ℝ)*((2/5:ℝ)*Real.log ((B:ℝ)/xad B i) - C₀)))
    (R:=B) (xeN _ _)
    (fun i _ => hbound B u v hB hZ hPZ hlog huv i C₀)
    (fun i _ => by
      apply xoq (by exact_mod_cast (by omega:1 ≤ B)) _ hC₀
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hlogP)
  apply hh.trans
  apply add_le_add_right
  have hcard:((xbV B).card:ℝ) ≤ B:=by
    exact_mod_cast (calc (xbV B).card ≤ (range B).card:=card_filter_le _ _
                        _ = B:=card_range B)
  have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg B))
    (xeN B (xan (δ/8) B))
  nlinarith only [h]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xcK (B L:ℕ):ℝ:=
  (2*(L:ℝ)*B+(B:ℝ)^2)/(B:ℝ)^10
theorem xgj (B L:ℕ):0 ≤ xcK B L:=by
  unfold xcK
  positivity
theorem xmv (L:ℕ) :
    Tendsto (fun B => xcK B L) atTop (𝓝 0):=by
  have h₉:Tendsto (fun B:ℕ => (2*(L:ℝ))/(B:ℝ)^9) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num:(9:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have h₈:Tendsto (fun B:ℕ => (1:ℝ)/(B:ℝ)^8) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num:(8:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hlim:Tendsto (fun B:ℕ => (2*(L:ℝ))/(B:ℝ)^9+(1:ℝ)/(B:ℝ)^8) atTop (𝓝 0):=by
    simpa using h₉.add h₈
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with B hB
  have hB0:(B:ℝ) ≠ 0:=by exact_mod_cast (ne_of_gt hB)
  unfold xcK
  field_simp [hB0]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xjt (B L n:ℕ) (τ C:ℝ)
    (hC:0 ≤ C) (hlog:1 ≤ Real.log (xac B)) :
    xag B n - xax B L τ C n ≤
      xcl B L τ (xaj B n) (xag B n) +
      xcr B C (xaj B n) (xag B n):=by
  have hw:=xbm B n
  unfold xax
  split_ifs with hreg
  · simpa only [sub_self] using add_nonneg
      (xeE B L τ (xaj B n) hw)
      (xeS B C (xaj B n) hw)
  · simpa only [sub_zero] using xgk (xaj B n) hC hlog hw hreg
theorem xnA
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae)
    {δ:ℝ} (hδ:0 < δ) (hδ32:δ ≤ 32) :
    ∃ K:ℝ,0 < K ∧ ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ →
      ∃ ε:ℕ → ℝ,(∀ B,0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (u v:ℕ),0 ≤ C → u ≤ v →
          Real.exp (δ*B) ≤ (v:ℝ) - u →
          (∑ n ∈ Ico u v,(xag B n - xax B L τ C n)) ≤
            K*((v:ℝ) - u)*(ε B+Real.exp (-(1/10:ℝ)*C)):=by
  obtain ⟨Cp,hCp,hp⟩:=xnD hFord hM hδ
  obtain ⟨Ct,hCt,ht⟩:=xnG hFord hM hδ
  obtain ⟨D,hD,htail⟩:=xeX hM (by linarith:0 < δ/8)
    (by linarith:δ/8 ≤ 4)
  let K:=Cp+Ct*D+1
  have hK:0 < K:=by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro L τ hL hτ
  obtain ⟨s,hs,hs1,he,hen,hprefix⟩:=xfU hM hτ
  let ε:=fun B => xbG B L (δ/8) τ s+xcK B L
  have hε:Tendsto ε atTop (𝓝 0):=by
    simpa [ε] using (hprefix L (δ/8) hL (by linarith) (by linarith)).add (xmv L)
  refine ⟨ε,fun B => add_nonneg (xdO ..) (xgj ..),hε,?_⟩
  have hloglarge : ∀ᶠ B:ℕ in atTop,1 ≤ Real.log (xac B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xba)).eventually_ge_atTop 1
  filter_upwards [xdg (by linarith:0 < δ/8),htail,
    xhS,xgw hδ,hloglarge,
    eventually_gt_atTop 1] with B hcut htailB hℓ hrem hlog hB
  intro C u v hC huv hlen
  let H:=(v:ℝ) - u
  let E:=xby B (xan (δ/8) B)
  have hH:0 ≤ H:=(Real.exp_pos _).le.trans hlen
  have hpB:=hp B u v hB hcut.1 hcut.2.1 (by linarith only [hcut.2.2.1]) huv
    L τ s hL hτ.le hs (by linarith only [hs1]) he hen hℓ.1 hℓ.2
  have htB:=ht B u v hB hcut.1 hcut.2.1 (by linarith only [hcut.2.2.1]) huv hlog C hC
  have hmass:=sum_le_sum (s:=Ico u v) (fun n _ => xjt B L n τ C hC hlog)
  rw [sum_add_distrib] at hmass
  have hsum:=hmass.trans (add_le_add hpB htB)
  have htail':=mul_le_mul_of_nonneg_left
    (htailB (xbV B) C (fun i hi => (mem_filter.mp hi).2.le)) (mul_nonneg hCt.le hH)
  have hrem' : (2*(L:ℝ)*B+(B:ℝ)^2)*E ≤ H*xcK B L:=by
    have hh:=mul_le_mul_of_nonneg_left (hrem H hlen)
      (by positivity:(0:ℝ) ≤ 2*(L:ℝ)*B+(B:ℝ)^2)
    simpa only [E,xcK,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hh
  have hCpK:Cp ≤ K:=by dsimp [K]; linarith only [mul_pos hCt hD]
  have hCtK:Ct*D ≤ K:=by dsimp [K]; linarith only [hCp]
  have h1K:1 ≤ K:=by dsimp [K]; linarith only [hCp,mul_pos hCt hD]
  have hp':=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCpK hH)
    (xdO B L (δ/8) τ s)
  have ht':=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCtK hH)
    (Real.exp_pos (-(1/10:ℝ)*C)).le
  have hr':=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1K hH)
    (xgj B L)
  change _ ≤ K*H*(ε B+Real.exp (-(1/10:ℝ)*C))
  dsimp only [H,E] at htail' hrem' hp' ht' hr'
  dsimp only [ε,H]
  nlinarith only [hsum,htail',hrem',hp',ht',hr']
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xgv
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,∀ u v:ℕ,u ≤ v →
      Real.exp (δ*B) ≤ (v:ℝ) - u →
      (∑ n ∈ Ico u v,xag B n) ≤ C*((v:ℝ) - u):=by
  obtain ⟨C,hC,hbound⟩:=xgu hFord hM (by linarith:0 < δ/16)
  refine ⟨C+1,by linarith only [hC],?_⟩
  filter_upwards [xdg (by linarith:0 < δ/8),
    xgw hδ,eventually_gt_atTop 1] with B hcut hrem hB
  intro u v huv hlen
  have hb:=hbound B (xan (δ/8) B) u v hB hcut.1 hcut.2.1
    (by linarith only [hcut.2.2.1]) huv ∅ 0 (by norm_num)
  have hm:(∑ n ∈ Ico u v,xag B n) ≤ C*((v:ℝ) - u) +
      xby B (xan (δ/8) B):=by
    simpa [xcP,xby] using hb
  have hH:0 ≤ (v:ℝ) - u:=(Real.exp_pos _).le.trans hlen
  have hp:(1:ℝ) ≤ (B:ℝ)^10:=one_le_pow₀ (by exact_mod_cast (by omega:1 ≤ B))
  have he:=(hrem _ hlen).trans (div_le_self hH hp)
  nlinarith only [hm,he]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xeL (B L:ℕ) (τ C:ℝ) (n:ℕ) :
    xax B L τ C n ≤ xag B n:=by
  unfold xax
  split_ifs
  · exact le_rfl
  · exact xbm B n
theorem xel (B L:ℕ) (τ C:ℝ) (n:ℕ) :
    0 ≤ xag B n - xax B L τ C n:=
  sub_nonneg.mpr (xeL B L τ C n)
theorem xkY (B L:ℕ) (τ C:ℝ) (a b:ℕ) :
    xag B a*xag B b -
        xax B L τ C a*xax B L τ C b ≤
      (xag B a - xax B L τ C a)*xag B b +
        xag B a*(xag B b - xax B L τ C b):=by
  have h:=mul_nonneg (xel B L τ C a)
    (xel B L τ C b)
  nlinarith only [h]
theorem xkZ (B L:ℕ) (τ C:ℝ) (I J:Finset ℕ) :
    (∑ a ∈ I,∑ b ∈ J,(xag B a*xag B b -
        xax B L τ C a*xax B L τ C b)) ≤
      (∑ a ∈ I,(xag B a - xax B L τ C a)) *
        (∑ b ∈ J,xag B b) +
      (∑ a ∈ I,xag B a) *
        (∑ b ∈ J,(xag B b - xax B L τ C b)):=by
  calc
    _ ≤ ∑ a ∈ I,∑ b ∈ J,
        ((xag B a - xax B L τ C a)*xag B b +
          xag B a*(xag B b - xax B L τ C b)):=by
      exact sum_le_sum fun a _ => sum_le_sum fun b _ =>
        xkY B L τ C a b
    _ = _:=by
      simp only [sum_add_distrib,sum_mul,mul_sum]
      congr 1 <;> apply sum_comm
theorem xkW
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae)
    {δ:ℝ} (hδ:0 < δ) (hδ32:δ ≤ 32) :
    ∃ K:ℝ,0 < K ∧ ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ →
      ∃ ε:ℕ → ℝ,(∀ B,0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (u v x y:ℕ),0 ≤ C → u ≤ v → x ≤ y →
          Real.exp (δ*B) ≤ (v:ℝ) - u → Real.exp (δ*B) ≤ (y:ℝ) - x →
          (∑ a ∈ Ico u v,∑ b ∈ Ico x y,(xag B a*xag B b -
            xax B L τ C a*xax B L τ C b)) ≤
            K*((v:ℝ) - u)*((y:ℝ) - x)*(ε B+Real.exp (-(1/10:ℝ)*C)):=by
  obtain ⟨K,hK,hloss⟩:=xnA hFord hM hδ hδ32
  obtain ⟨M,hM0,hmean⟩:=xgv hFord hM hδ
  refine ⟨2*K*M,by positivity,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε0,hε,hlarge⟩:=hloss L τ hL hτ
  refine ⟨ε,hε0,hε,?_⟩
  filter_upwards [hlarge,hmean] with B hl hm
  intro C u v x y hC huv hxy huvlen hxylen
  have hu:=hl C u v hC huv huvlen
  have hx:=hl C x y hC hxy hxylen
  have hmu:=hm u v huv huvlen
  have hmx:=hm x y hxy hxylen
  have hu0:0 ≤ ∑ a ∈ Ico u v,xag B a:=
    sum_nonneg fun a _ => xbm B a
  have hx0:0 ≤ ∑ b ∈ Ico x y,xag B b:=
    sum_nonneg fun b _ => xbm B b
  have hdx0:0 ≤ ∑ b ∈ Ico x y,(xag B b - xax B L τ C b):=
    sum_nonneg fun b _ => xel B L τ C b
  have hU:0 ≤ (v:ℝ) - u:=(Real.exp_pos _).le.trans huvlen
  have hX:0 ≤ (y:ℝ) - x:=(Real.exp_pos _).le.trans hxylen
  have hF:0 ≤ ε B+Real.exp (-(1/10:ℝ)*C):=add_nonneg (hε0 B) (Real.exp_pos _).le
  have h1:=mul_le_mul hu hmx hx0 (mul_nonneg (mul_nonneg hK.le hU) hF)
  have h2:=mul_le_mul hmu hx hdx0 (mul_nonneg hM0.le hU)
  calc
    _ ≤ _:=xkZ B L τ C (Ico u v) (Ico x y)
    _ ≤ (K*((v:ℝ) - u)*(ε B+Real.exp (-(1/10:ℝ)*C)))*(M*((y:ℝ) - x)) +
        (M*((v:ℝ) - u))*(K*((y:ℝ) - x)*(ε B+Real.exp (-(1/10:ℝ)*C))):=
      add_le_add h1 h2
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
open Classical in
theorem xga
    (hM:PublishedInputs.xae) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,∀ n:ℕ,0 < n →
      (n:ℝ) ≤ Real.exp ((16/5:ℝ)*B) →
      xah (xaa B) (1/2) n ≤
        C*xag B n/((B:ℝ)*n):=by
  obtain ⟨C,hC,hQ⟩:=xlT hM
  refine ⟨Real.exp 1*C,mul_pos (Real.exp_pos _) hC,?_⟩
  filter_upwards [hQ,xib,eventually_gt_atTop 1] with B hQB hodds hB
  intro n hn hsize
  have hB0:(0:ℝ) < B:=by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn
  have hr:0 ≤ xaz (Nat.primesLE (xac B)) (1/2) n:=by
    unfold xaz xaK
    simp only [ArithmeticFunction.coe_mk]
    split_ifs <;> positivity
  by_cases hs:n ∈ (xaa B).powerset.image (fun S => ∏ p ∈ S,p)
  · obtain ⟨S,hSP,hSn⟩:=mem_image.mp hs
    have hS:S ⊆ xaa B:=mem_powerset.mp hSP
    have hprime : ∀ p ∈ xaa B,p.Prime:=by
      intro p hp
      exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    have hnonzero : ∀ p ∈ S,1 - (1/2:ℝ)/p ≠ 0:=by
      intro p hp
      have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hprime p (hS hp)).two_le
      have hp0:(0:ℝ) < p:=by linarith
      have hf:(1/2:ℝ)/p < 1:=(div_lt_one hp0).mpr (by linarith)
      linarith
    have hmass:xah (xaa B) (1/2) n =
        xaX (xaa B) (fun p => (1/2:ℝ)/p) S *
          ∏ p ∈ S,(1 - (1/2:ℝ)/p)⁻¹:=by
      rw [← hSn,xfZ (1/2) hprime hS,
        xii _ hS hnonzero]
    have hnU:(n:ℝ) ≤ xaY B:=by
      refine hsize.trans (Real.exp_le_exp.mpr ?_)
      nlinarith
    have hunc:xaX (xaa B) (fun p => (1/2:ℝ)/p) S =
        xaq (xaa B) (1/2) *
          xaz (Nat.primesLE (xac B)) (1/2) n/n:=by
      rw [← xgX (1/2) hprime hS,hSn]
      exact xgY hnU (1/2)
    have hunc0:0 ≤ xaX (xaa B) (fun p => (1/2:ℝ)/p) S:=by
      unfold xaX
      apply mul_nonneg
      · apply prod_nonneg
        intro p hp
        have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hprime p hp).two_le
        have hf:(1/2:ℝ)/p ≤ 1:=(div_le_one (by linarith:(0:ℝ) < p)).mpr (by linarith)
        linarith
      · exact prod_nonneg (fun p _ => div_nonneg (by norm_num) (Nat.cast_nonneg p))
    rw [hmass]
    calc
      _ ≤ xaX (xaa B) (fun p => (1/2:ℝ)/p) S*Real.exp 1:=
        mul_le_mul_of_nonneg_left (hodds S hS (by simpa only [hSn] using hsize)) hunc0
      _ = Real.exp 1*xaq (xaa B) (1/2) *
          xaz (Nat.primesLE (xac B)) (1/2) n/n:=by rw [hunc]; ring
      _ ≤ Real.exp 1*(C*xaI B/B) *
          xaz (Nat.primesLE (xac B)) (1/2) n/n:=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQB (Real.exp_pos _).le) hr) hn0.le
      _ = _:=by unfold xag; ring
  · rw [xgb (1/2) n hs]
    exact div_nonneg (mul_nonneg (mul_pos (Real.exp_pos _) hC).le (xbm B n))
      (mul_nonneg hB0.le hn0.le)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
open Classical in
noncomputable def xbl (B L:ℕ) (τ C:ℝ) (a c:ℕ):ℝ:=
  if xaf B L τ C (xaj B a) ∧
      xaf B L τ C (xaj B c) then 0
  else xah (xaa B) (1/2) a *
    xah (xaa B) (1/2) c
theorem xcG (B n:ℕ) :
    0 ≤ xah (xaa B) (1/2) n:=by
  classical
  unfold xah
  apply sum_nonneg
  intro S hS
  split_ifs
  · apply xaE (mem_powerset.mp hS)
    intro p hp
    have hp2:(2:ℝ) ≤ p:=by
      exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.two_le
    exact ⟨div_nonneg (by norm_num) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩
  · exact le_rfl
theorem xjg (B L:ℕ) (τ C:ℝ) (a c:ℕ) :
    0 ≤ xbl B L τ C a c:=by
  unfold xbl
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (xcG B a) (xcG B c)
theorem xjf {B L a c:ℕ} {τ C D:ℝ}
    (hB:0 < B) (ha:0 < a) (hc:0 < c)
    (hma:xah (xaa B) (1/2) a ≤
      D*xag B a/((B:ℝ)*a))
    (hmc:xah (xaa B) (1/2) c ≤
      D*xag B c/((B:ℝ)*c)) (hD:0 ≤ D) :
    xbl B L τ C a c ≤
      D^2/((B:ℝ)^2*a*c) *
        (xag B a*xag B c -
          xax B L τ C a*xax B L τ C c):=by
  classical
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have ha0:(0:ℝ) < a:=by exact_mod_cast ha
  have hc0:(0:ℝ) < c:=by exact_mod_cast hc
  by_cases hreg:xaf B L τ C (xaj B a) ∧
      xaf B L τ C (xaj B c)
  · simp only [xbl,if_pos hreg,xax,
      if_pos hreg.1,if_pos hreg.2,sub_self,mul_zero,le_refl]
  · have hzero:xax B L τ C a*xax B L τ C c = 0:=by
      unfold xax
      split_ifs with ha hc
      · exact False.elim (hreg ⟨ha,hc⟩)
      all_goals ring
    rw [xbl,if_neg hreg,hzero,sub_zero]
    calc
      _ ≤ (D*xag B a/((B:ℝ)*a)) *
          (D*xag B c/((B:ℝ)*c)):=
        mul_le_mul hma hmc (xcG B c)
          (div_nonneg (mul_nonneg hD (xbm B a)) (mul_nonneg hB0.le ha0.le))
      _ = _:=by field_simp
theorem xjp (B L:ℕ) (τ C:ℝ) (a c:ℕ) :
    0 ≤ xag B a*xag B c -
      xax B L τ C a*xax B L τ C c:=by
  exact sub_nonneg.mpr (mul_le_mul (xeL B L τ C a)
    (xeL B L τ C c) (xde B L τ C c)
    (xbm B a))
theorem xjn
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae)
    {δ:ℝ} (hδ:0 < δ) (hδ32:δ ≤ 32) :
    ∃ K:ℝ,0 < K ∧ ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ →
      ∃ ε:ℕ → ℝ,(∀ B,0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T X:ℕ),0 ≤ C → 0 < T →
          Real.exp (δ*B) ≤ X →
          (4*T*X:ℝ) ≤ Real.exp ((16/5:ℝ)*B) →
          (∑ a ∈ Ico (T*X) (4*T*X),∑ c ∈ Ico X (2*X),
            xbl B L τ C a c) ≤
            K/(B:ℝ)^2*(ε B+Real.exp (-(1/10:ℝ)*C)):=by
  obtain ⟨D,hD,hdom⟩:=xga hM
  obtain ⟨K,hK,hloss⟩:=xkW hFord hM hδ hδ32
  refine ⟨3*D^2*K,by positivity,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε0,hε,hlarge⟩:=hloss L τ hL hτ
  refine ⟨ε,hε0,hε,?_⟩
  filter_upwards [hlarge,hdom,eventually_gt_atTop 0] with B hl hd hB
  intro C T X hC hT hX hsize
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hT1:(1:ℝ) ≤ T:=by exact_mod_cast hT
  have hX0:(0:ℝ) < X:=(Real.exp_pos _).trans_le hX
  have hXnat:0 < X:=by exact_mod_cast hX0
  have hlen:Real.exp (δ*B) ≤ ((4*T*X:ℕ):ℝ) - (T*X:ℕ):=by
    push_cast
    nlinarith only [hX,mul_le_mul_of_nonneg_right hT1 hX0.le]
  have hsum:=hl C (T*X) (4*T*X) X (2*X) hC (by nlinarith) (by omega)
    hlen (by push_cast; linarith only [hX])
  let E:=ε B+Real.exp (-(1/10:ℝ)*C)
  have hprob:(∑ a ∈ Ico (T*X) (4*T*X),∑ c ∈ Ico X (2*X),
      xbl B L τ C a c) ≤
      D^2/((B:ℝ)^2*(T*X)*X) *
        (∑ a ∈ Ico (T*X) (4*T*X),∑ c ∈ Ico X (2*X),
          (xag B a*xag B c -
            xax B L τ C a*xax B L τ C c)):=by
    simp only [mul_sum]
    apply sum_le_sum
    intro a ha
    apply sum_le_sum
    intro c hc
    have ha':=mem_Ico.mp ha
    have hc':=mem_Ico.mp hc
    have ha0:0 < a:=lt_of_lt_of_le (Nat.mul_pos hT hXnat) ha'.1
    have hc0:0 < c:=hXnat.trans_le hc'.1
    have hasize:(a:ℝ) ≤ Real.exp ((16/5:ℝ)*B):=
      (by exact_mod_cast ha'.2.le:(a:ℝ) ≤ (4*T*X:ℝ)).trans hsize
    have hcsize:(c:ℝ) ≤ Real.exp ((16/5:ℝ)*B):=by
      have hh:(c:ℝ) ≤ 2*X:=by exact_mod_cast hc'.2.le
      exact hh.trans ((by nlinarith only [mul_le_mul_of_nonneg_right hT1 hX0.le] :
        (2*X:ℝ) ≤ 4*T*X).trans hsize)
    apply (xjf hB ha0 hc0 (hd a ha0 hasize) (hd c hc0 hcsize) hD.le).trans
    apply mul_le_mul_of_nonneg_right _ (xjp B L τ C a c)
    apply div_le_div_of_nonneg_left (sq_nonneg D) (by positivity)
    have haR:(T*X:ℝ) ≤ a:=by exact_mod_cast ha'.1
    have hcR:(X:ℝ) ≤ c:=by exact_mod_cast hc'.1
    gcongr
  calc
    _ ≤ _:=hprob
    _ ≤ D^2/((B:ℝ)^2*(T*X)*X) *
        (K*(((4*T*X:ℕ):ℝ) - (T*X:ℕ))*(((2*X:ℕ):ℝ) - X)*E):=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _:=by
      dsimp only [E]
      push_cast
      field_simp
      ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
def xbF (T k:ℕ):Finset (ℕ × ℕ):=
  (Ico (T*2^k) (4*T*2^k)) ×ˢ (Ico (2^k) (2*2^k))
def xdE (B T:ℕ):Finset (ℕ × ℕ):=
  (Ico B (4*B)).biUnion (xbF T)
theorem xfw (T:ℕ) {k l:ℕ} (hkl:k ≠ l) :
    Disjoint (xbF T k) (xbF T l):=by
  have hforward : ∀ k l:ℕ,k < l →
      Disjoint (xbF T k) (xbF T l):=by
    intro k l hlt
    apply disjoint_left.mpr
    intro ac hk hl
    have hkc:=mem_Ico.mp (mem_product.mp hk).2
    have hlc:=mem_Ico.mp (mem_product.mp hl).2
    have hpow:=Nat.pow_le_pow_right (by norm_num:0 < 2) hlt
    rw [pow_succ,mul_comm _ 2] at hpow
    omega
  rcases lt_or_gt_of_ne hkl with h | h
  · exact hforward k l h
  · exact (hforward l k h).symm
open Classical in
noncomputable def xav (B T:ℕ):Finset (ℕ × ℕ):=
  (xdE B T).filter fun ac =>
    Real.exp (B:ℝ) ≤ ac.2 ∧ (ac.2:ℝ) ≤ Real.exp (2*B) ∧
      T*ac.2 ≤ ac.1 ∧ ac.1 < 2*T*ac.2
theorem xdL (k:ℕ) :
    ((2^k:ℕ):ℝ) = Real.exp ((k:ℝ)*Real.log 2):=by
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num:(0:ℝ) < 2)]
  norm_cast
theorem xje {B T a c:ℕ} (hB:0 < B)
    (hcl:Real.exp (B:ℝ) ≤ c) (hcu:(c:ℝ) ≤ Real.exp (2*B))
    (ha:T*c ≤ a) (ha' : a < 2*T*c) :
    (a,c) ∈ xdE B T:=by
  have hc0:0 < c:=by exact_mod_cast (Real.exp_pos (B:ℝ)).trans_le hcl
  have hcne:c ≠ 0:=Nat.ne_of_gt hc0
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hlo:B ≤ Nat.log 2 c:=by
    apply (Nat.le_log_iff_pow_le (by norm_num) hcne).mpr
    have hpow:((2^B:ℕ):ℝ) ≤ c:=by
      rw [xdL]
      apply le_trans (Real.exp_le_exp.mpr _) hcl
      nlinarith only [Real.log_two_lt_d9]
    exact_mod_cast hpow
  have hhi:Nat.log 2 c < 4*B:=by
    apply (Nat.log_lt_iff_lt_pow (by norm_num) hcne).mpr
    have hpow:(c:ℝ) < ((2^(4*B):ℕ):ℝ):=by
      rw [xdL]
      apply lt_of_le_of_lt hcu
      apply Real.exp_lt_exp.mpr
      push_cast
      nlinarith only [Real.log_two_gt_d9,hB0]
    exact_mod_cast hpow
  have hcp:=Nat.pow_log_le_self 2 hcne
  have hcp':=Nat.lt_pow_succ_log_self (by norm_num:1 < 2) c
  rw [pow_succ,mul_comm _ 2] at hcp'
  apply mem_biUnion.mpr
  refine ⟨Nat.log 2 c,mem_Ico.mpr ⟨hlo,hhi⟩,?_⟩
  apply mem_product.mpr
  constructor
  · apply mem_Ico.mpr
    constructor
    · exact (Nat.mul_le_mul_left T hcp).trans ha
    · have hh:=Nat.mul_le_mul_left (2*T) hcp'.le
      nlinarith only [ha',hh]
  · exact mem_Ico.mpr ⟨hcp,hcp'⟩
theorem xdK {B T a c:ℕ} (hB:0 < B) :
    (a,c) ∈ xav B T ↔
      Real.exp (B:ℝ) ≤ c ∧ (c:ℝ) ≤ Real.exp (2*B) ∧
        T*c ≤ a ∧ a < 2*T*c:=by
  classical
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    exact mem_filter.mpr ⟨xje hB h.1 h.2.1 h.2.2.1 h.2.2.2,h⟩
theorem xeh :
    ∀ᶠ B:ℕ in atTop,∀ T k:ℕ,(T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      k ∈ Ico B (4*B) →
      Real.exp ((1/2:ℝ)*B) ≤ ((2^k:ℕ):ℝ) ∧
        (4*T*(2^k:ℕ):ℝ) ≤ Real.exp ((16/5:ℝ)*B):=by
  have hexp : ∀ᶠ B:ℕ in atTop,(4:ℝ) ≤ Real.exp ((1/10:ℝ)*B):=
    (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:(0:ℝ) < 1/10))).eventually_ge_atTop 4
  filter_upwards [hexp,eventually_gt_atTop 0] with B h4 hB
  intro T k hT hk
  have hk':=mem_Ico.mp hk
  have hklo:(B:ℝ) ≤ k:=by exact_mod_cast hk'.1
  have hkhi:(k:ℝ) ≤ 4*B:=by exact_mod_cast hk'.2.le
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hlog0:(0:ℝ) < Real.log 2:=Real.log_pos (by norm_num)
  have hlow:Real.exp ((1/2:ℝ)*B) ≤ ((2^k:ℕ):ℝ):=by
    rw [xdL]
    apply Real.exp_le_exp.mpr
    have hh:=mul_le_mul_of_nonneg_right hklo hlog0.le
    nlinarith only [hh,Real.log_two_gt_d9,hB0]
  have hhigh:((2^k:ℕ):ℝ) ≤ Real.exp ((14/5:ℝ)*B):=by
    rw [xdL]
    apply Real.exp_le_exp.mpr
    have hh:=mul_le_mul_of_nonneg_right hkhi hlog0.le
    nlinarith only [hh,Real.log_two_lt_d9,hB0]
  refine ⟨hlow,?_⟩
  calc
    (4*T*(2^k:ℕ):ℝ) ≤
        Real.exp ((1/10:ℝ)*B)*Real.exp ((1/10:ℝ)*B)*Real.exp ((14/5:ℝ)*B):=by
      gcongr
    _ = Real.exp (3*(B:ℝ)):=by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp ((16/5:ℝ)*B):=Real.exp_le_exp.mpr (by linarith only [hB0])
theorem xdZ :
    ∀ᶠ B:ℕ in atTop,∀ T a c:ℕ,0 < T →
      (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      (a,c) ∈ xav B T →
      (a:ℝ) ≤ Real.exp ((16/5:ℝ)*B) ∧
        (c:ℝ) ≤ Real.exp ((16/5:ℝ)*B):=by
  classical
  filter_upwards [xeh] with B hs
  intro T a c hT hTsize hac
  obtain ⟨k,hk,hbox⟩:=mem_biUnion.mp (mem_filter.mp hac).1
  have hscale:=(hs T k hTsize hk).2
  obtain ⟨ha,hc⟩:=mem_product.mp hbox
  have ha' : (a:ℝ) ≤ 4*T*(2^k:ℕ):=by exact_mod_cast (mem_Ico.mp ha).2.le
  have hc' : (c:ℝ) ≤ 2*(2^k:ℕ):=by exact_mod_cast (mem_Ico.mp hc).2.le
  have hT1:(1:ℝ) ≤ T:=by exact_mod_cast hT
  refine ⟨ha'.trans hscale,hc'.trans (le_trans ?_ hscale)⟩
  have hh:=mul_le_mul_of_nonneg_right hT1 (by positivity:(0:ℝ) ≤ (2^k:ℕ))
  nlinarith only [hh,show (0:ℝ) ≤ (2^k:ℕ) by positivity]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xjm
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) :
    ∃ K:ℝ,0 < K ∧ ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ →
      ∃ ε:ℕ → ℝ,(∀ B,0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T:ℕ),0 ≤ C → 0 < T →
          (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
          (B:ℝ)*(∑ ac ∈ xav B T,
            xbl B L τ C ac.1 ac.2) ≤
            K*(ε B+Real.exp (-(1/10:ℝ)*C)):=by
  classical
  obtain ⟨K,hK,hboxes⟩:=xjn hFord hM
    (by norm_num:(0:ℝ) < 1/2) (by norm_num:(1/2:ℝ) ≤ 32)
  refine ⟨4*K,by positivity,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε0,hε,hlarge⟩:=hboxes L τ hL hτ
  refine ⟨ε,hε0,hε,?_⟩
  filter_upwards [hlarge,xeh,eventually_gt_atTop 0] with B hb hs hB
  intro C T hC hT hTsize
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  let F:=ε B+Real.exp (-(1/10:ℝ)*C)
  have hF:0 ≤ F:=add_nonneg (hε0 B) (Real.exp_pos _).le
  have hpoint : ∀ k ∈ Ico B (4*B),
      (∑ ac ∈ xbF T k,xbl B L τ C ac.1 ac.2) ≤
        K/(B:ℝ)^2*F:=by
    intro k hk
    have hscale:=hs T k hTsize hk
    unfold xbF
    rw [sum_product]
    exact hb C T (2^k) hC hT hscale.1 hscale.2
  have hsum:(∑ ac ∈ xav B T,
      xbl B L τ C ac.1 ac.2) ≤
      ((Ico B (4*B)).card:ℝ)*(K/(B:ℝ)^2*F):=by
    calc
      _ ≤ ∑ ac ∈ xdE B T,xbl B L τ C ac.1 ac.2:=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun ac _ _ => xjg B L τ C ac.1 ac.2)
      _ = ∑ k ∈ Ico B (4*B),∑ ac ∈ xbF T k,
          xbl B L τ C ac.1 ac.2:=by
        apply sum_biUnion
        intro k _ l _ hkl
        exact xfw T hkl
      _ ≤ ∑ _k ∈ Ico B (4*B),K/(B:ℝ)^2*F:=sum_le_sum hpoint
      _ = _:=by simp only [sum_const,nsmul_eq_mul]
  have hcard:((Ico B (4*B)).card:ℝ) ≤ 4*B:=by
    exact_mod_cast (show (Ico B (4*B)).card ≤ 4*B by rw [Nat.card_Ico]; omega)
  calc
    _ ≤ (B:ℝ)*(((Ico B (4*B)).card:ℝ)*(K/(B:ℝ)^2*F)):=
      mul_le_mul_of_nonneg_left hsum hB0.le
    _ ≤ (B:ℝ)*((4*B)*(K/(B:ℝ)^2*F)):=by
      gcongr
    _ = _:=by
      dsimp only [F]
      field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xhR {B a c:ℕ} {D:ℝ}
    (hB:0 < B) (ha:0 < a) (hc:0 < c) (hD:0 ≤ D)
    (hma:xah (xaa B) (1/2) a ≤
      D*xag B a/((B:ℝ)*a))
    (hmc:xah (xaa B) (1/2) c ≤
      D*xag B c/((B:ℝ)*c)) :
    xah (xaa B) (1/2) a *
      xah (xaa B) (1/2) c ≤
      D^2/((B:ℝ)^2*a*c)*(xag B a*xag B c):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have ha0:(0:ℝ) < a:=by exact_mod_cast ha
  calc
    _ ≤ (D*xag B a/((B:ℝ)*a)) *
        (D*xag B c/((B:ℝ)*c)):=
      mul_le_mul hma hmc (xcG B c)
        (div_nonneg (mul_nonneg hD (xbm B a)) (mul_nonneg hB0.le ha0.le))
    _ = _:=by field_simp
theorem xjo
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T k:ℕ,
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) → k ∈ Ico B (4*B) →
      (∑ ac ∈ xbF T k,
        xah (xaa B) (1/2) ac.1 *
          xah (xaa B) (1/2) ac.2) ≤ K/(B:ℝ)^2:=by
  obtain ⟨D,hD,hdom⟩:=xga hM
  obtain ⟨M,hM0,hmean⟩:=xgv hFord hM (by norm_num:(0:ℝ) < 1/2)
  refine ⟨3*D^2*M^2,by positivity,?_⟩
  filter_upwards [hdom,hmean,xeh,eventually_gt_atTop 0]
    with B hd hm hs hB
  intro T k hT hTsize hk
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  let X:=2^k
  have hXnat:0 < X:=pow_pos (by norm_num) _
  have hX0:(0:ℝ) < X:=by exact_mod_cast hXnat
  have hT1:(1:ℝ) ≤ T:=by exact_mod_cast hT
  have hscale:=hs T k hTsize hk
  have hlen:Real.exp ((1/2:ℝ)*B) ≤ ((4*T*X:ℕ):ℝ) - (T*X:ℕ):=by
    push_cast
    nlinarith only [hscale.1,mul_le_mul_of_nonneg_right hT1 hX0.le]
  have hma:=hm (T*X) (4*T*X) (by nlinarith) hlen
  have hmc:=hm X (2*X) (by omega) (by push_cast; linarith only [hscale.1])
  have hcmean:0 ≤ ∑ c ∈ Ico X (2*X),xag B c:=
    sum_nonneg fun c _ => xbm B c
  have hprod:=mul_le_mul hma hmc hcmean
    (mul_nonneg hM0.le (sub_nonneg.mpr (by exact_mod_cast (show T*X ≤ 4*T*X by nlinarith))))
  have hpair:(∑ ac ∈ xbF T k,
      xah (xaa B) (1/2) ac.1 *
        xah (xaa B) (1/2) ac.2) ≤
      D^2/((B:ℝ)^2*(T*X)*X) *
        (∑ a ∈ Ico (T*X) (4*T*X),xag B a) *
        (∑ c ∈ Ico X (2*X),xag B c):=by
    unfold xbF
    rw [sum_product]
    have hfactor:D^2/((B:ℝ)^2*(T*X)*X) *
        (∑ a ∈ Ico (T*X) (4*T*X),xag B a) *
        (∑ c ∈ Ico X (2*X),xag B c) =
        ∑ a ∈ Ico (T*X) (4*T*X),∑ c ∈ Ico X (2*X),
          D^2/((B:ℝ)^2*(T*X)*X)*(xag B a*xag B c):=by
      simp only [mul_sum,sum_mul,mul_assoc]
      exact sum_comm
    rw [hfactor]
    apply sum_le_sum
    intro a ha
    apply sum_le_sum
    intro c hc
    have ha':=mem_Ico.mp ha
    have hc':=mem_Ico.mp hc
    have ha0:0 < a:=lt_of_lt_of_le (Nat.mul_pos hT hXnat) ha'.1
    have hc0:0 < c:=hXnat.trans_le hc'.1
    have hasize:(a:ℝ) ≤ Real.exp ((16/5:ℝ)*B):=
      (by exact_mod_cast ha'.2.le:(a:ℝ) ≤ (4*T*X:ℝ)).trans hscale.2
    have hcsize:(c:ℝ) ≤ Real.exp ((16/5:ℝ)*B):=by
      have hh:(c:ℝ) ≤ 2*X:=by exact_mod_cast hc'.2.le
      exact hh.trans ((by nlinarith only [mul_le_mul_of_nonneg_right hT1 hX0.le] :
        (2*X:ℝ) ≤ 4*T*X).trans hscale.2)
    apply (xhR hB ha0 hc0 hD.le (hd a ha0 hasize) (hd c hc0 hcsize)).trans
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (xbm B a) (xbm B c))
    apply div_le_div_of_nonneg_left (sq_nonneg D) (by positivity)
    have haR:(T*X:ℝ) ≤ a:=by exact_mod_cast ha'.1
    have hcR:(X:ℝ) ≤ c:=by exact_mod_cast hc'.1
    gcongr
  calc
    _ ≤ _:=hpair
    _ ≤ D^2/((B:ℝ)^2*(T*X)*X) *
        ((M*(((4*T*X:ℕ):ℝ) - (T*X:ℕ))) *
          (M*(((2*X:ℕ):ℝ) - X))):=by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _:=by
      push_cast
      field_simp
      ring
theorem xdF
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      (B:ℝ)*(∑ ac ∈ xav B T,
        xah (xaa B) (1/2) ac.1 *
          xah (xaa B) (1/2) ac.2) ≤ K:=by
  obtain ⟨K,hK,hbound⟩:=xjo hFord hM
  refine ⟨4*K,by positivity,?_⟩
  filter_upwards [hbound,eventually_gt_atTop 0] with B hb hB
  intro T hT hTsize
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hsum:(∑ ac ∈ xav B T,
      xah (xaa B) (1/2) ac.1 *
        xah (xaa B) (1/2) ac.2) ≤
      ((Ico B (4*B)).card:ℝ)*(K/(B:ℝ)^2):=by
    calc
      _ ≤ ∑ ac ∈ xdE B T,
          xah (xaa B) (1/2) ac.1 *
            xah (xaa B) (1/2) ac.2:=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun ac _ _ => mul_nonneg (xcG B ac.1) (xcG B ac.2))
      _ = ∑ k ∈ Ico B (4*B),∑ ac ∈ xbF T k,
          xah (xaa B) (1/2) ac.1 *
            xah (xaa B) (1/2) ac.2:=by
        apply sum_biUnion
        intro k _ l _ hkl
        exact xfw T hkl
      _ ≤ ∑ _k ∈ Ico B (4*B),K/(B:ℝ)^2:=
        sum_le_sum fun k hk => hb T k hT hTsize hk
      _ = _:=by simp only [sum_const,nsmul_eq_mul]
  have hcard:((Ico B (4*B)).card:ℝ) ≤ 4*B:=by
    exact_mod_cast (show (Ico B (4*B)).card ≤ 4*B by rw [Nat.card_Ico]; omega)
  calc
    _ ≤ (B:ℝ)*(((Ico B (4*B)).card:ℝ)*(K/(B:ℝ)^2)):=
      mul_le_mul_of_nonneg_left hsum hB0.le
    _ ≤ (B:ℝ)*((4*B)*(K/(B:ℝ)^2)):=by gcongr
    _ = _:=by field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xfx {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B) :
    xaj B (∏ p ∈ A,p) = A:=by
  have hprime : ∀ p ∈ A,p.Prime:=fun p hp => xam B p (hA hp)
  have hnonzero:(∏ p ∈ A,p) ≠ 0:=prod_ne_zero_iff.mpr fun p hp => (hprime p hp).ne_zero
  have hpf:=Nat.primeFactors_prod hprime
  ext p
  constructor
  · intro hp
    obtain ⟨hpP,hpd⟩:=mem_filter.mp hp
    have hh:=Nat.mem_primeFactors.mpr ⟨xam B p hpP,hpd,hnonzero⟩
    rwa [hpf] at hh
  · intro hp
    have hh:p ∈ (∏ p ∈ A,p).primeFactors:=by rwa [hpf]
    exact mem_filter.mpr ⟨hA hp,(Nat.mem_primeFactors.mp hh).2.1⟩
open Classical in
theorem xjh (B L T:ℕ) (τ C:ℝ) :
    (∑ ac ∈ xav B T,xbl B L τ C ac.1 ac.2) =
      ∑ A ∈ (xaa B).powerset,∑ D ∈ (xaa B).powerset,
        if (∏ p ∈ A,p,∏ p ∈ D,p) ∈ xav B T then
          if xaf B L τ C A ∧ xaf B L τ C D then 0 else
            xab (xaa B) (fun p => (1/2:ℝ)/p) A *
              xab (xaa B) (fun p => (1/2:ℝ)/p) D
        else 0:=by
  let f:ℕ × ℕ → ℝ:=fun ac =>
    if xaf B L τ C (xaj B ac.1) ∧
      xaf B L τ C (xaj B ac.2) then 0 else 1
  have h:=xgd (xaa B) (1/2)
    (xav B T) f
  have heq:(∑ ac ∈ xav B T,xbl B L τ C ac.1 ac.2) =
      ∑ ac ∈ xav B T,
        f ac*(xah (xaa B) (1/2) ac.1 *
          xah (xaa B) (1/2) ac.2):=by
    apply sum_congr rfl
    intro ac _
    dsimp [xbl,f]
    split_ifs <;> simp only [zero_mul,one_mul]
  rw [heq,h]
  apply sum_congr rfl
  intro A hA
  apply sum_congr rfl
  intro D hD
  dsimp only [f]
  rw [xfx (mem_powerset.mp hA),
    xfx (mem_powerset.mp hD)]
  split_ifs <;> simp only [zero_mul,one_mul]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def xcw (B L:ℕ) (τ C:ℝ) (A D:Finset ℕ):ℝ:=
  ∑ R ∈ (xaa B).powerset,∑ Q ∈ (xaa B).powerset,
    if (xaf B L τ C A ∧ xaf B L τ C D) ∧
        (xaf B L τ C R ∧ xaf B L τ C Q) then 0 else
      xaH (xaa B) A R *
        xaH (xaa B) D Q
open Classical in
noncomputable def xdn (B L T:ℕ) (τ C:ℝ):ℝ:=
  ∑ A ∈ (xaa B).powerset,∑ D ∈ (xaa B).powerset,
    if (∏ p ∈ A,p,∏ p ∈ D,p) ∈ xav B T then
      xcw B L τ C A D else 0
theorem xkg (B L:ℕ) (τ C:ℝ) {A D:Finset ℕ}
    (hA:A ⊆ xaa B) (hD:D ⊆ xaa B) :
    0 ≤ xbX B L τ C A D:=by
  unfold xbX
  apply sum_nonneg
  intro R hR
  apply sum_nonneg
  intro Q hQ
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (xcy (xam B) hA (mem_powerset.mp hR))
      (xcy (xam B) hD (mem_powerset.mp hQ))
open Classical in
theorem xkc (B L:ℕ) (τ C:ℝ) {A D:Finset ℕ}
    (hA:A ⊆ xaa B) (hD:D ⊆ xaa B) :
    xcw B L τ C A D ≤
      (if xaf B L τ C A ∧ xaf B L τ C D then 0 else
        xab (xaa B) (fun p => (1/2:ℝ)/p) A *
          xab (xaa B) (fun p => (1/2:ℝ)/p) D) +
      xbX B L τ C A D:=by
  by_cases hreg:xaf B L τ C A ∧ xaf B L τ C D
  · simp only [xcw,hreg,true_and,ite_true,zero_add,xbX]
    exact le_rfl
  · simp only [xcw,hreg,false_and,ite_false]
    rw [← sum_mul_sum,xcY (xam B) hA,
      xcY (xam B) hD]
    exact le_add_of_nonneg_right (xkg B L τ C hA hD)
open Classical in
theorem xkd (B L T:ℕ) (τ C:ℝ) :
    xdn B L T τ C ≤
      (∑ ac ∈ xav B T,xbl B L τ C ac.1 ac.2) +
      ∑ A ∈ (xaa B).powerset,∑ D ∈ (xaa B).powerset,
        if (∏ p ∈ A,p,∏ p ∈ D,p) ∈ xav B T then
          xbX B L τ C A D else 0:=by
  rw [xjh]
  simp only [← sum_add_distrib]
  unfold xdn
  apply sum_le_sum
  intro A hA
  apply sum_le_sum
  intro D hD
  by_cases hmem:(∏ p ∈ A,p,∏ p ∈ D,p) ∈ xav B T
  · simp only [hmem,ite_true]
    exact xkc B L τ C (mem_powerset.mp hA) (mem_powerset.mp hD)
  · simp only [hmem,ite_false,add_zero,le_refl]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xhE
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) :
    ∃ K:ℝ,0 < K ∧ ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ →
      ∃ ε:ℕ → ℝ,(∀ B,0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T:ℕ),0 ≤ C → 0 < T →
          (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
          (B:ℝ)*xdn B L T τ C ≤
            K*(ε B+Real.exp (-(1/10:ℝ)*C)):=by
  classical
  obtain ⟨Kc,hKc,hcoef⟩:=xjm hFord hM
  obtain ⟨Kr,hKr,hremaining⟩:=xkn hM
    (by norm_num:(0:ℝ) < 16/5)
  obtain ⟨M,hM0,hmass⟩:=xdF hFord hM
  let K:=Kc+M*Kr
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro L τ hL hτ
  obtain ⟨εc,hεc0,hεc,hclarge⟩:=hcoef L τ hL hτ
  obtain ⟨εr,hεr0,hεr,hrlarge⟩:=hremaining L τ hL hτ
  let ε:=fun B => εc B+εr B
  refine ⟨ε,fun B => add_nonneg (hεc0 B) (hεr0 B),?_,?_⟩
  · simpa only [ε,add_zero] using hεc.add hεr
  filter_upwards [hclarge,hrlarge,hmass,xdZ,
    eventually_gt_atTop 0] with B hc hr hm hsize hB
  intro C T hC hT hTsize
  let F:=εr B+Real.exp (-(1/10:ℝ)*C)
  have hF:0 ≤ F:=add_nonneg (hεr0 B) (Real.exp_pos _).le
  have hB0:(0:ℝ) ≤ B:=Nat.cast_nonneg B
  have hrem:(∑ A ∈ (xaa B).powerset,∑ D ∈ (xaa B).powerset,
      if (∏ p ∈ A,p,∏ p ∈ D,p) ∈ xav B T then
        xbX B L τ C A D else 0) ≤
      (∑ ac ∈ xav B T,
        xah (xaa B) (1/2) ac.1 *
          xah (xaa B) (1/2) ac.2)*Kr*F:=by
    rw [xeF]
    simp only [sum_mul]
    apply sum_le_sum
    intro A hA
    apply sum_le_sum
    intro D hD
    by_cases hp:(∏ p ∈ A,p,∏ p ∈ D,p) ∈ xav B T
    · simp only [hp,ite_true]
      obtain ⟨ha,hd⟩:=hsize T _ _ hT hTsize hp
      exact hr A D C hC (mem_powerset.mp hA) (mem_powerset.mp hD) ha hd
    · simp only [hp,ite_false,zero_mul,le_refl]
  have hrem' : (B:ℝ)*(∑ A ∈ (xaa B).powerset,∑ D ∈ (xaa B).powerset,
      if (∏ p ∈ A,p,∏ p ∈ D,p) ∈ xav B T then
        xbX B L τ C A D else 0) ≤ M*Kr*F:=by
    calc
      _ ≤ (B:ℝ)*((∑ ac ∈ xav B T,
          xah (xaa B) (1/2) ac.1 *
            xah (xaa B) (1/2) ac.2)*Kr*F):=
        mul_le_mul_of_nonneg_left hrem hB0
      _ = ((B:ℝ)*(∑ ac ∈ xav B T,
          xah (xaa B) (1/2) ac.1 *
            xah (xaa B) (1/2) ac.2))*Kr*F:=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hm T hT hTsize) hKr.le) hF
  have hc':=hc C T hC hT hTsize
  have hu:=mul_le_mul_of_nonneg_left (xkd B L T τ C) hB0
  have hx:=mul_nonneg hKc.le (hεr0 B)
  have hy:=mul_nonneg (mul_nonneg hM0.le hKr.le) (hεc0 B)
  dsimp only [K,ε,F] at *
  nlinarith only [hu,hc',hrem',hx,hy]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset MeasureTheory
open scoped Topology
theorem xkF
    (hM:PublishedInputs.xae)
    (hMP:PublishedInputs.xbA)
    (c:ℕ → ℝ) (hc:c 0 = xaW (1/2)) (H:ℕ) :
    ∃ d:ℝ,0 < d ∧ ∀ᶠ B:ℕ in atTop,∀ s:ℝ,1 ≤ s → s ≤ 3 →
      d ≤ xcc c (1/2) H B s:=by
  let k:=(4:ℝ)^(-(1/2:ℝ)) *
    (Real.exp (-Real.eulerMascheroniConstant*(1/2))/Real.Gamma (1/2))
  let d:=k*(3:ℝ)^(-(1/2:ℝ))/2
  have hk:0 < k:=mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (div_pos (Real.exp_pos _) (Real.Gamma_pos_of_pos (by norm_num)))
  have hd:0 < d:=by dsimp [d]; positivity
  refine ⟨d,hd,?_⟩
  have hu:=xno hM hMP c hc
    (by norm_num:(0:ℝ) < 1/2) (by norm_num:(1/2:ℝ) ≤ 1/2)
    (by norm_num:(0:ℝ) < 1) H
  have he:=(Metric.tendstoUniformlyOn_iff.mp hu) d hd
  filter_upwards [he] with B hb
  intro s hs hs3
  have hc':=hb s hs
  rw [Real.dist_eq] at hc'
  have hp:=Real.rpow_le_rpow_of_nonpos (by linarith only [hs] : 0 < s) hs3
    (by norm_num : -(1/2:ℝ) ≤ 0)
  have hm:=mul_le_mul_of_nonneg_left hp hk.le
  have hexp:(1/2:ℝ) - 1 = -(1/2:ℝ):=by norm_num
  rw [hexp] at hc'
  change |k*s^(-(1/2:ℝ)) - xcc c (1/2) H B s| < d at hc'
  dsimp only [d] at hc' ⊢
  nlinarith only [hm,(abs_lt.mp hc').2]
theorem xfI
    (hSD:PublishedInputs.xbe)
    (hM:PublishedInputs.xae)
    (hMP:PublishedInputs.xbA) :
    ∃ d E:ℝ,0 < d ∧ 0 < E ∧ ∀ᶠ B:ℕ in atTop,∀ a b:ℝ,
      1 ≤ a → a ≤ b → b ≤ 3 →
      d*(b - a) - E*(B:ℝ)^(-(80:ℝ)) ≤
        ∑ n ∈ Ioc ⌊Real.exp (B*a)⌋₊ ⌊Real.exp (B*b)⌋₊,
          xah (xaa B) (1/2) n:=by
  obtain ⟨c,hc,_,H,E,hE,hlocal⟩:=xma hSD hM
    (Or.inr rfl:(1/2:ℝ) = 1/4 ∨ (1/2:ℝ) = 1/2)
  obtain ⟨d,hd,hdensity⟩:=xkF hM hMP c hc H
  refine ⟨d,E,hd,hE,?_⟩
  filter_upwards [hlocal,hdensity,eventually_ge_atTop 1] with B hl hdB hB
  intro a b ha hab hb
  have hB1:(1:ℝ) ≤ B:=by exact_mod_cast hB
  have hp:(B:ℝ)^(-(1/10:ℝ)) ≤ 1:=Real.rpow_le_one_of_one_le_of_nonpos hB1 (by norm_num)
  have hloc:=hl a b (hp.trans ha) hab (by linarith only [hb])
  have hi:IntervalIntegrable (xcc c (1/2) H B) volume a b:=by
    apply ContinuousOn.intervalIntegrable
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    exact (xkL c (1/2) H B
      (by linarith only [ha,hs.1] : 0 < s)).continuousAt.continuousWithinAt
  have hilow:=intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c:=d)) hi (fun s hs => hdB s (ha.trans hs.1) (hs.2.trans hb))
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hilow
  nlinarith only [hilow,(abs_le.mp hloc).1]
theorem xkG
    (hSD:PublishedInputs.xbe)
    (hM:PublishedInputs.xae)
    (hMP:PublishedInputs.xbA) {h:ℝ} (hh:0 < h) :
    ∃ d:ℝ,0 < d ∧ ∀ᶠ B:ℕ in atTop,∀ a b:ℝ,
      1 ≤ a → a ≤ b → b ≤ 3 → h/B ≤ b - a →
      d/B ≤ ∑ n ∈ Ioc ⌊Real.exp (B*a)⌋₊ ⌊Real.exp (B*b)⌋₊,
        xah (xaa B) (1/2) n:=by
  obtain ⟨d,E,hd,_,hbound⟩:=xfI hSD hM hMP
  refine ⟨d*h/2,by positivity,?_⟩
  have hlim:Tendsto (fun B:ℕ => E*(B:ℝ)^(-(79:ℝ))) atTop (𝓝 0):=by
    simpa only [mul_zero,Function.comp_def] using
      (((tendsto_rpow_neg_atTop (by norm_num:(0:ℝ) < 79)).comp
        tendsto_natCast_atTop_atTop).const_mul E)
  have hsmall:=hlim.eventually (eventually_le_nhds (by positivity:(0:ℝ) < d*h/2))
  filter_upwards [hbound,hsmall,eventually_gt_atTop 0] with B hb hs hB
  intro a b ha hab hb3 hwidth
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hw:=mul_le_mul_of_nonneg_left ((div_le_iff₀ hB0).mp hwidth) hd.le
  have hmain:=mul_le_mul_of_nonneg_right (hb a b ha hab hb3) hB0.le
  have heq:E*(B:ℝ)^(-(80:ℝ))*B = E*(B:ℝ)^(-(79:ℝ)):=by
    rw [show (-(79:ℝ)) = -80+1 by norm_num,Real.rpow_add hB0,Real.rpow_one]
    ring
  rw [sub_mul,heq] at hmain
  apply (div_le_iff₀ hB0).mpr
  nlinarith only [hw,hmain,hs]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xdz (B:ℕ):Finset ℕ:=
  Ioc ⌊Real.exp (B:ℝ)⌋₊ ⌊Real.exp ((3/2:ℝ)*B)⌋₊
noncomputable def xfg (T c:ℕ):Finset ℕ:=
  Ioc (T*c) ⌊(3/2:ℝ)*T*c⌋₊
theorem xfh {B c:ℕ} (hc:c ∈ xdz B) :
    Real.exp (B:ℝ) < c ∧ (c:ℝ) ≤ Real.exp ((3/2:ℝ)*B):=by
  have h:=mem_Ioc.mp hc
  exact ⟨(Nat.floor_lt (Real.exp_pos _).le).mp h.1,
    (Nat.le_floor_iff (Real.exp_pos _).le).mp h.2⟩
theorem xhs {B T a c:ℕ} (hB:0 < B) (hT:0 < T)
    (hc:c ∈ xdz B) (ha:a ∈ xfg T c) :
    (a,c) ∈ xav B T:=by
  obtain ⟨hcl,hcu⟩:=xfh hc
  have hc0:(0:ℝ) < c:=(Real.exp_pos _).trans hcl
  have hT0:(0:ℝ) < T:=by exact_mod_cast hT
  have ha':=mem_Ioc.mp ha
  have hau:(a:ℝ) ≤ (3/2:ℝ)*T*c:=
    (Nat.le_floor_iff (by positivity)).mp ha'.2
  apply (xdK hB).mpr
  refine ⟨hcl.le,hcu.trans (Real.exp_le_exp.mpr ?_),ha'.1.le,?_⟩
  · have:(0:ℝ) ≤ B:=Nat.cast_nonneg _
    linarith only [this]
  · have hprod:(0:ℝ) < (T:ℝ)*c:=mul_pos hT0 hc0
    have hh:(a:ℝ) < (2*T*c:ℕ):=by push_cast; nlinarith only [hau,hprod]
    exact_mod_cast hh
theorem xhw {B T c:ℕ} (hB:0 < B) (hT:0 < T)
    (hTsize:(T:ℝ) ≤ Real.exp ((1/10:ℝ)*B))
    (hc:c ∈ xdz B) :
    1 ≤ Real.log ((T:ℝ)*c)/B ∧
      Real.log ((3/2:ℝ)*T*c)/B ≤ 3:=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hB1:(1:ℝ) ≤ B:=by exact_mod_cast hB
  have hT1:(1:ℝ) ≤ T:=by exact_mod_cast hT
  obtain ⟨hcl,hcu⟩:=xfh hc
  have hc0:(0:ℝ) < c:=(Real.exp_pos _).trans hcl
  have hTC:(0:ℝ) < (T:ℝ)*c:=mul_pos (by linarith only [hT1]) hc0
  constructor
  · apply (le_div_iff₀ hB0).mpr
    have hmul:(c:ℝ) ≤ (T:ℝ)*c:=by
      nlinarith only [mul_le_mul_of_nonneg_right hT1 hc0.le]
    have hh:=Real.log_le_log (Real.exp_pos (B:ℝ))
      (hcl.le.trans hmul)
    simpa only [Real.log_exp,one_mul] using hh
  · have hTu:(T:ℝ) ≤ Real.exp ((1/2:ℝ)*B):=
      hTsize.trans (Real.exp_le_exp.mpr (by linarith only [hB0]))
    have hTCu:(T:ℝ)*c ≤ Real.exp (2*(B:ℝ)):=by
      calc
        _ ≤ Real.exp ((1/2:ℝ)*B)*Real.exp ((3/2:ℝ)*B):=
          mul_le_mul hTu hcu hc0.le (Real.exp_pos _).le
        _ = _:=by rw [← Real.exp_add]; congr 1; ring
    have hconst:(3/2:ℝ) ≤ Real.exp (B:ℝ):=by
      have hh:=Real.add_one_le_exp (B:ℝ)
      linarith only [hh,hB1]
    have hhi:(3/2:ℝ)*T*c ≤ Real.exp (3*(B:ℝ)):=by
      calc
        _ = (3/2:ℝ)*((T:ℝ)*c):=by ring
        _ ≤ Real.exp (B:ℝ)*Real.exp (2*B):=
          mul_le_mul hconst hTCu hTC.le (Real.exp_pos _).le
        _ = _:=by rw [← Real.exp_add]; congr 1; ring
    apply (div_le_iff₀ hB0).mpr
    have hh:=Real.log_le_log (by positivity:(0:ℝ) < (3/2:ℝ)*T*c) hhi
    simpa only [Real.log_exp] using hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
open Classical in
noncomputable def xcx (B L:ℕ) (τ C:ℝ) (A D:Finset ℕ):ℝ:=
  ∑ R ∈ (xaa B).powerset,∑ Q ∈ (xaa B).powerset,
    if (xaf B L τ C A ∧ xaf B L τ C D) ∧
        (xaf B L τ C R ∧ xaf B L τ C Q) then
      xaH (xaa B) A R *
        xaH (xaa B) D Q else 0
theorem xke (B L:ℕ) (τ C:ℝ) {A D:Finset ℕ}
    (hA:A ⊆ xaa B) (hD:D ⊆ xaa B) :
    xcx B L τ C A D+xcw B L τ C A D =
      xab (xaa B) (fun p => (1/2:ℝ)/p) A *
        xab (xaa B) (fun p => (1/2:ℝ)/p) D:=by
  unfold xcx xcw
  rw [← sum_add_distrib]
  calc
    _ = ∑ R ∈ (xaa B).powerset,∑ Q ∈ (xaa B).powerset,
        xaH (xaa B) A R *
          xaH (xaa B) D Q:=by
      apply sum_congr rfl
      intro R _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro Q _
      split_ifs <;> simp only [zero_add,add_zero]
    _ = _:=by
      rw [← sum_mul_sum,xcY (xam B) hA,
        xcY (xam B) hD]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
structure xar (P:Finset ℕ) where
  site₁:P.powerset
  site₂:P.powerset
  first₁:P.powerset
  first₂:P.powerset
  second₁:P.powerset
  second₂:P.powerset
  deriving Fintype,DecidableEq
noncomputable def xaR (P:Finset ℕ) (x:xar P):ℝ:=
  xab P (fun p => 1/(p:ℝ)) x.site₁.val *
  xab P (fun p => 1/(p:ℝ)) x.site₂.val *
  xai x.site₁.val x.first₁.val *
  xai x.site₂.val x.first₂.val *
  xai x.site₁.val x.second₁.val *
  xai x.site₂.val x.second₂.val
def xar.swap {P:Finset ℕ} (x:xar P):xar P:=
  ⟨x.site₁,x.site₂,x.second₁,x.second₂,x.first₁,x.first₂⟩
theorem xar.swap_swap {P:Finset ℕ} (x:xar P):x.swap.swap = x:=by
  cases x
  rfl
def xoH (P:Finset ℕ):xar P ≃ xar P where
  toFun:=xar.swap
  invFun:=xar.swap
  left_inv:=xar.swap_swap
  right_inv:=xar.swap_swap
theorem xoC (P:Finset ℕ) (x:xar P) :
    xaR P x.swap = xaR P x:=by
  unfold xaR xar.swap
  ring
theorem xbS (S T:Finset ℕ):0 ≤ xai S T:=by
  unfold xai
  split_ifs <;> positivity
theorem xdw (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (x:xar P) :
    0 ≤ xaR P x:=by
  have hq : ∀ p ∈ P,0 ≤ 1/(p:ℝ) ∧ 1/(p:ℝ) ≤ 1:=by
    intro p hp
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).pos
    have hp1:(1:ℝ) ≤ p:=by exact_mod_cast (hP p hp).one_le
    exact ⟨by positivity,(div_le_one hp0).mpr hp1⟩
  unfold xaR
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (xaE (mem_powerset.mp x.site₁.property) hq)
    (xaE (mem_powerset.mp x.site₂.property) hq))
    (xbS _ _)) (xbS _ _))
    (xbS _ _)) (xbS _ _)
open Classical in
noncomputable def xap (P:Finset ℕ) (E:xar P → Prop):ℝ:=
  ∑ x,if E x then xaR P x else 0
theorem xgT (P:Finset ℕ) (E:xar P → Prop) :
    xap P (fun x => E x.swap) = xap P E:=by
  classical
  unfold xap
  have he:=(xoH P).sum_comp (fun x => if E x then xaR P x else 0)
  convert! he using 1
  apply sum_congr rfl
  intro x _
  change (if E x.swap then xaR P x else 0) =
    if E x.swap then xaR P x.swap else 0
  rw [xoC]
def xcF (B L T:ℕ) (τ C:ℝ) (S₁ S₂ A D:Finset ℕ):Prop:=
  (∏ p ∈ A,p,∏ p ∈ D,p) ∈ xav B T ∧
    xaf B L τ C A ∧ xaf B L τ C D ∧
    xaf B L τ C (S₁ \ A) ∧ xaf B L τ C (S₂ \ D)
def xaN (B L T:ℕ) (τ C:ℝ)
    (x:xar (xaa B)):Prop:=
  xcF B L T τ C x.site₁.val x.site₂.val x.first₁.val x.first₂.val ∧
  xcF B L T τ C x.site₁.val x.site₂.val x.second₁.val x.second₂.val
theorem xiy (B L T:ℕ) (τ C:ℝ)
    (x:xar (xaa B)) :
    xaN B L T τ C x.swap ↔ xaN B L T τ C x:=by
  change (_ ∧ _) ↔ (_ ∧ _)
  exact and_comm
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
def xgS (P:Finset ℕ):xar P ≃
    (P.powerset × P.powerset × P.powerset) × (P.powerset × P.powerset × P.powerset) where
  toFun x:=((x.site₁,x.first₁,x.second₁),(x.site₂,x.first₂,x.second₂))
  invFun x:=⟨x.1.1,x.2.1,x.1.2.1,x.2.2.1,x.1.2.2,x.2.2.2⟩
  left_inv x:=by cases x; rfl
  right_inv x:=by rcases x with ⟨⟨s,a,d⟩,⟨t,b,e⟩⟩; rfl
theorem xgU (P:Finset ℕ)
    (F:Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    (∑ x:xar P,F x.site₁.val x.first₁.val x.second₁.val x.site₂.val x.first₂.val x.second₂.val) =
      ∑ S ∈ P.powerset,∑ A ∈ P.powerset,∑ D ∈ P.powerset,
      ∑ T ∈ P.powerset,∑ C ∈ P.powerset,∑ E ∈ P.powerset,F S A D T C E:=by
  classical
  have he:=(xgS P).symm.sum_comp
    (fun x => F x.site₁.val x.first₁.val x.second₁.val x.site₂.val x.first₂.val x.second₂.val)
  simp only [xgS,Equiv.coe_fn_symm_mk,Fintype.sum_prod_type] at he
  have h3 (G:Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
      (∑ A:P.powerset,∑ D:P.powerset,∑ E:P.powerset,G A.val D.val E.val) =
        ∑ A ∈ P.powerset,∑ D ∈ P.powerset,∑ E ∈ P.powerset,G A D E:=by
    calc
      _ = ∑ A ∈ P.powerset,∑ D:P.powerset,∑ E:P.powerset,G A D.val E.val:=
        sum_coe_sort P.powerset (fun A => ∑ D:P.powerset,∑ E:P.powerset,G A D.val E.val)
      _ = _:=by
        apply sum_congr rfl
        intro A _
        exact (sum_coe_sort P.powerset (fun D => ∑ E:P.powerset,G A D E.val)).trans
          (sum_congr rfl (fun D _ => sum_coe_sort P.powerset (fun E => G A D E)))
  calc
    _ = ∑ S:P.powerset,∑ A:P.powerset,∑ D:P.powerset,
        ∑ T:P.powerset,∑ C:P.powerset,∑ E:P.powerset,
          F S.val A.val D.val T.val C.val E.val:=he.symm
    _ = ∑ S ∈ P.powerset,∑ A ∈ P.powerset,∑ D ∈ P.powerset,
        ∑ T:P.powerset,∑ C:P.powerset,∑ E:P.powerset,F S A D T.val C.val E.val:=
      h3 (fun S A D => ∑ T:P.powerset,∑ C:P.powerset,∑ E:P.powerset,F S A D T.val C.val E.val)
    _ = _:=by
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro A _
      apply sum_congr rfl
      intro D _
      exact h3 (F S A D)
theorem xoF (P:Finset ℕ)
    (F:Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ →
      Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    (∑ x:xar P,xaR P x *
      F x.first₁.val (x.site₁.val \ x.first₁.val) x.second₁.val (x.site₁.val \ x.second₁.val)
        x.first₂.val (x.site₂.val \ x.first₂.val) x.second₂.val (x.site₂.val \ x.second₂.val)) =
      xcR P (fun A R D Q => xcR P (fun C T E U => F A R D Q C T E U)):=by
  classical
  unfold xaR
  rw [xgU P (fun S A D T C E =>
    xab P (fun p => 1/(p:ℝ)) S *
      xab P (fun p => 1/(p:ℝ)) T *
      xai S A*xai T C *
      xai S D*xai T E *
        F A (S \ A) D (S \ D) C (T \ C) E (T \ E))]
  unfold xcR
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro D _
  simp only [mul_sum]
  apply sum_congr rfl
  intro T _
  apply sum_congr rfl
  intro C _
  apply sum_congr rfl
  intro E _
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbn (P S T:Finset ℕ)
    (F:Finset ℕ → Finset ℕ → ℝ):ℝ:=
  ∑ A ∈ P.powerset,∑ C ∈ P.powerset,
    xai S A*xai T C*F A C
theorem xoG (P:Finset ℕ)
    (F G:Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    (∑ x:xar P,xaR P x *
      F x.site₁.val x.site₂.val x.first₁.val x.first₂.val *
      G x.site₁.val x.site₂.val x.second₁.val x.second₂.val) =
    ∑ S ∈ P.powerset,xab P (fun p => 1/(p:ℝ)) S *
    ∑ T ∈ P.powerset,xab P (fun p => 1/(p:ℝ)) T *
      (xbn P S T (F S T)*xbn P S T (G S T)):=by
  unfold xaR
  rw [xgU P (fun S A D T C E =>
    xab P (fun p => 1/(p:ℝ)) S *
    xab P (fun p => 1/(p:ℝ)) T *
    xai S A*xai T C *
    xai S D*xai T E*F S T A C*G S T D E)]
  conv_rhs => arg 2; ext S; arg 2; arg 2; ext T; arg 2; rw [mul_comm]
  unfold xbn
  simp only [sum_mul,mul_sum]
  apply sum_congr rfl
  intro S _
  conv_lhs => arg 2; ext A; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  apply sum_congr rfl
  intro A _
  rw [sum_comm]
  apply sum_congr rfl
  intro C _
  apply sum_congr rfl
  intro D _
  apply sum_congr rfl
  intro E _
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xeC {α:Type*} [DecidableEq α]
    {P Q A D:Finset α} (hd:Disjoint P Q) (hA:A ⊆ P) (hD:D ⊆ Q) :
    (A ∪ D) ∩ P = A:=by
  ext p
  have ha:=@hA p
  have hn:p ∈ D → p ∉ P:=fun hp hpp => disjoint_left.mp hd hpp (hD hp)
  simp only [mem_inter,mem_union]
  tauto
theorem xeD {α:Type*} [DecidableEq α]
    {P Q A D:Finset α} (hd:Disjoint P Q) (hA:A ⊆ P) (hD:D ⊆ Q) :
    (A ∪ D) ∩ Q = D:=by
  rw [union_comm]
  exact xeC hd.symm hD hA
open Classical in
noncomputable def xaV {α:Type*} [DecidableEq α]
    (Q:Finset α) (q:α → ℝ) (k:ℝ):ℝ:=
  ∑ R ∈ Q.powerset,if k ≤ (R.card:ℝ) then xaC Q q R ∅ else 0
open Classical in
theorem xkN {α:Type*} [DecidableEq α]
    (P Q:Finset α) (hd:Disjoint P Q) (q:α → ℝ) (k:ℝ) (F:Finset α → ℝ) :
    (∑ S ∈ (P ∪ Q).powerset,∑ T ∈ (P ∪ Q).powerset,
      xaC (P ∪ Q) q S T *
        (if k ≤ ((S ∩ Q).card:ℝ) ∧ T ∩ Q = ∅ then F (T ∩ P) else 0)) =
      xaV Q q k *
        (∑ U ∈ P.powerset,xab P (fun p => q p/2) U*F U):=by
  classical
  rw [xlg P Q hd]
  have hinner (S R U:Finset α) (hS:S ⊆ P) (hR:R ⊆ Q) (hU:U ⊆ P) :
      (∑ V ∈ Q.powerset,xaC P q S U*xaC Q q R V *
        (if k ≤ (((S ∪ R) ∩ Q).card:ℝ) ∧ (U ∪ V) ∩ Q = ∅ then F ((U ∪ V) ∩ P) else 0)) =
      xaC P q S U*(if k ≤ (R.card:ℝ) then xaC Q q R ∅ else 0)*F U:=by
    have heq (V:Finset α) (hV:V ∈ Q.powerset) :
        xaC P q S U*xaC Q q R V *
          (if k ≤ (((S ∪ R) ∩ Q).card:ℝ) ∧ (U ∪ V) ∩ Q = ∅ then F ((U ∪ V) ∩ P) else 0) =
        if V = ∅ then
          xaC P q S U*(if k ≤ (R.card:ℝ) then xaC Q q R ∅ else 0)*F U
        else 0:=by
      rw [xeD hd hS hR,
        xeD hd hU (mem_powerset.mp hV),
        xeC hd hU (mem_powerset.mp hV)]
      by_cases hv:V = ∅ <;> by_cases hk:k ≤ (R.card:ℝ) <;> simp [hv,hk]
    rw [sum_congr rfl heq]
    simp only [sum_ite_eq',empty_mem_powerset,ite_true]
  calc
    _ = ∑ S ∈ P.powerset,∑ R ∈ Q.powerset,∑ U ∈ P.powerset,
        xaC P q S U*(if k ≤ (R.card:ℝ) then xaC Q q R ∅ else 0)*F U:=by
      apply sum_congr rfl
      intro S hS
      apply sum_congr rfl
      intro R hR
      apply sum_congr rfl
      intro U hU
      exact hinner S R U (mem_powerset.mp hS) (mem_powerset.mp hR) (mem_powerset.mp hU)
    _ = xaV Q q k *
        (∑ S ∈ P.powerset,∑ U ∈ P.powerset,xaC P q S U*F U):=by
      unfold xaV
      rw [sum_comm]
      rw [sum_mul]
      apply sum_congr rfl
      intro R _
      simp only [mul_sum]
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro U _
      ring
    _ = _:=by
      congr 1
      simpa only [xaC,← mul_sum,mul_assoc] using xok P q F
open Classical in
theorem xkz {α:Type*} [DecidableEq α]
    (P Q:Finset α) (hd:Disjoint P Q) (F:Finset α → ℝ) :
    (∑ S ∈ (P ∪ Q).powerset,xab (P ∪ Q) (fun _ => (1/2:ℝ)) S *
      (if S ∩ Q = Q then F (S ∩ P) else 0)) =
      (1/2:ℝ)^Q.card*(∑ A ∈ P.powerset,xab P (fun _ => (1/2:ℝ)) A*F A):=by
  classical
  rw [xim P Q hd]
  have hi (A:Finset α) (hA:A ⊆ P) :
      (∑ D ∈ Q.powerset,
        xab P (fun _ => (1/2:ℝ)) A *
          xab Q (fun _ => (1/2:ℝ)) D *
            (if (A ∪ D) ∩ Q = Q then F ((A ∪ D) ∩ P) else 0)) =
      (1/2:ℝ)^Q.card*(xab P (fun _ => (1/2:ℝ)) A*F A):=by
    have he (D:Finset α) (hD:D ∈ Q.powerset) :
        xab P (fun _ => (1/2:ℝ)) A *
          xab Q (fun _ => (1/2:ℝ)) D *
            (if (A ∪ D) ∩ Q = Q then F ((A ∪ D) ∩ P) else 0) =
        if D = Q then xab P (fun _ => (1/2:ℝ)) A *
          xab Q (fun _ => (1/2:ℝ)) Q*F A else 0:=by
      rw [xeD hd hA (mem_powerset.mp hD),
        xeC hd hA (mem_powerset.mp hD)]
      split_ifs with h
      · rw [h]
      · exact mul_zero _
    rw [sum_congr rfl he]
    simp only [sum_ite_eq',mem_powerset.mpr (Subset.refl Q),ite_true,
      xik (Subset.refl Q)]
    ring
  rw [sum_congr rfl (fun A hA => hi A (mem_powerset.mp hA)),mul_sum]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbr (P:Finset ℕ) (q:ℕ → ℝ) (F:Finset ℕ → ℝ):ℝ:=
  ∑ S ∈ P.powerset,xab P q S*F S
open Classical in
noncomputable def xbO (P Q:Finset ℕ) (F:Finset ℕ → ℝ):ℝ:=
  ∑ S ∈ (P ∪ Q).powerset,xab (P ∪ Q) (fun _ => (1/2:ℝ)) S *
    (if S ∩ Q = Q then F (S ∩ P) else 0)
open Classical in
noncomputable def xca (P Q:Finset ℕ) (q:ℕ → ℝ)
    (k:ℝ) (F:Finset ℕ → ℝ):ℝ:=
  ∑ S ∈ (P ∪ Q).powerset,∑ T ∈ (P ∪ Q).powerset,
    xaC (P ∪ Q) q S T *
      (if k ≤ ((S ∩ Q).card:ℝ) ∧ T ∩ Q = ∅ then F (T ∩ P) else 0)
theorem xew (P Q:Finset ℕ) (hd:Disjoint P Q) (F:Finset ℕ → ℝ) :
    xbO P Q F = (1/2:ℝ)^Q.card*xbr P (fun _ => 1/2) F:=
  xkz P Q hd F
theorem xeB (P Q:Finset ℕ) (hd:Disjoint P Q)
    (q:ℕ → ℝ) (k:ℝ) (F:Finset ℕ → ℝ) :
    xca P Q q k F = xaV Q q k *
      xbr P (fun p => q p/2) F:=xkN P Q hd q k F
theorem xoi (P:Finset ℕ) (q:ℕ → ℝ) (c:ℝ) (F:Finset ℕ → ℝ) :
    xbr P q (fun S => c*F S) = c*xbr P q F:=by
  unfold xbr
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  ring
theorem xgI (P:Finset ℕ) (q:ℕ → ℝ)
    (hq : ∀ p ∈ P,0 ≤ q p ∧ q p ≤ 1) (F:Finset ℕ → ℝ) (K:ℝ)
    (hF : ∀ S ⊆ P,F S ≤ K):xbr P q F ≤ K:=by
  calc
    _ ≤ ∑ S ∈ P.powerset,xab P q S*K:=
      sum_le_sum (fun S hS => mul_le_mul_of_nonneg_left (hF S (mem_powerset.mp hS))
        (xaE (mem_powerset.mp hS) hq))
    _ = K:=by rw [← sum_mul,xcu,one_mul]
theorem xcZ (Q:Finset ℕ) (q:ℕ → ℝ) (k:ℝ)
    (hq : ∀ p ∈ Q,0 ≤ q p ∧ q p ≤ 1):0 ≤ xaV Q q k:=by
  unfold xaV
  apply sum_nonneg
  intro S hS
  split_ifs
  · unfold xaC xai
    simp only [empty_subset,ite_true]
    exact mul_nonneg (xaE (mem_powerset.mp hS) hq) (by positivity)
  · exact le_rfl
theorem xlj (P Q R S:Finset ℕ) (hPQ:Disjoint P Q)
    (hRS:Disjoint R S) (F:Finset ℕ → Finset ℕ → ℝ) (K:ℝ)
    (hF : ∀ A ⊆ P,∀ D ⊆ R,F A D ≤ K) :
    xbO P Q (fun A => xbO R S (F A)) ≤
      (1/2:ℝ)^Q.card*(1/2:ℝ)^S.card*K:=by
  rw [xew P Q hPQ]
  have hi (A:Finset ℕ) (hA:A ⊆ P):xbO R S (F A) ≤ (1/2:ℝ)^S.card*K:=by
    rw [xew R S hRS]
    exact mul_le_mul_of_nonneg_left
      (xgI R (fun _ => 1/2) (by intros; norm_num) (F A) K (hF A hA)) (by positivity)
  have hh:=mul_le_mul_of_nonneg_left
    (xgI P (fun _ => 1/2) (by intros; norm_num) _ _ hi)
    (show (0:ℝ) ≤ (1/2:ℝ)^Q.card by positivity)
  exact hh.trans_eq (by ring)
theorem xlB (P Q:Finset ℕ) (hd:Disjoint P Q)
    (q r:ℕ → ℝ) (k:ℝ) (F:Finset ℕ → Finset ℕ → ℝ) :
    xca P Q r k (fun V => xca P Q q k (fun U => F U V)) =
      xaV Q r k*xaV Q q k *
        xbr P (fun p => r p/2) (fun V => xbr P (fun p => q p/2) (fun U => F U V)):=by
  rw [xeB P Q hd]
  simp_rw [xeB P Q hd]
  rw [xoi]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbP (p:ℕ):ℝ:=(1/4)/(1 - (1/4:ℝ)/p)
noncomputable def xbs (P p:ℕ):ℝ:=if p ≤ P then 0 else xbP p
noncomputable def xcd (P Z:ℕ):ℝ:=
  ∏ p ∈ Nat.primesLE Z,(1 - (1 - xbs P p)/p)
theorem xeK {p:ℕ} (hp:2 ≤ p):0 ≤ xbP p ∧ xbP p ≤ 1:=by
  have hp2:(2:ℝ) ≤ p:=by exact_mod_cast hp
  have hp0:(0:ℝ) < p:=by linarith only [hp2]
  have hfrac:(1/4:ℝ)/p ≤ 1/8:=by
    apply (div_le_iff₀ hp0).mpr
    linarith only [hp2]
  have hden:0 < 1 - (1/4:ℝ)/p:=by linarith only [hfrac]
  exact ⟨div_nonneg (by norm_num) hden.le,(div_le_one hden).mpr (by linarith only [hfrac])⟩
theorem xdy (P:ℕ) {p:ℕ} (hp:2 ≤ p) :
    0 ≤ xbs P p ∧ xbs P p ≤ 1:=by
  unfold xbs
  split_ifs
  · exact ⟨le_rfl,zero_le_one⟩
  · exact xeK hp
theorem xhk (P:ℕ) {p:ℕ} (hp:2 ≤ p) :
    (if P < p then 1 - (1/4:ℝ)/p else 1) *
        (1 - (1 - xbs P p)/p) ≤
      (1 - 1/(p:ℝ))*Real.exp (1/(p:ℝ)^2):=by
  have hp2:(2:ℝ) ≤ p:=by exact_mod_cast hp
  have hp0:(0:ℝ) < p:=by linarith only [hp2]
  have hrec:1/(p:ℝ) ≤ 1/2:=(div_le_iff₀ hp0).mpr (by linarith only [hp2])
  have hbase:0 ≤ 1 - 1/(p:ℝ):=by linarith only [hrec]
  have hexp:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/(p:ℝ)^2)) hbase
  by_cases hP:p ≤ P
  · simp only [xbs,hP,ite_true,Nat.not_lt.mpr hP,ite_false,sub_zero]
    have hsq:0 ≤ (1 - 1/(p:ℝ))*(1/(p:ℝ)^2):=mul_nonneg hbase (by positivity)
    nlinarith only [hexp,hsq]
  · have hden:1 - (1/4:ℝ)/p ≠ 0:=by
      have hh:(1/4:ℝ)/p ≤ 1/8:=(div_le_iff₀ hp0).mpr (by linarith only [hp2])
      linarith only [hh]
    have heq:(1 - (1/4:ℝ)/p)*(1 - (1 - xbP p)/p) =
        (1 - 1/(p:ℝ))+(1/4:ℝ)*(1/(p:ℝ)^2):=by
      have hden' : -1+(p:ℝ)*4 ≠ 0:=by linarith only [hp2]
      unfold xbP
      field_simp [hden']
      linear_combination (p:ℝ)*mul_inv_cancel₀ hden'
    simp only [xbs,hP,ite_false,Nat.lt_of_not_ge hP,ite_true,heq]
    have hcoef:(1/4:ℝ)*(1/(p:ℝ)^2) ≤
        (1 - 1/(p:ℝ))*(1/(p:ℝ)^2):=
      mul_le_mul_of_nonneg_right (by linarith only [hrec]) (by positivity)
    nlinarith only [hexp,hcoef]
theorem xhl (P Z:ℕ) :
    xaq ((Nat.primesLE Z).filter (fun p => P < p)) (1/4)*xcd P Z ≤
      Real.exp 1 * ∏ p ∈ Nat.primesLE Z,(1 - 1/(p:ℝ)):=by
  classical
  have hprime : ∀ p ∈ Nat.primesLE Z,p.Prime:=fun p hp => (Nat.mem_primesLE.mp hp).2
  have hbase:0 ≤ ∏ p ∈ Nat.primesLE Z,(1 - 1/(p:ℝ)):=by
    apply prod_nonneg
    intro p hp
    have hp1:(1:ℝ) ≤ p:=by exact_mod_cast (hprime p hp).one_le
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hprime p hp).pos
    exact sub_nonneg.mpr ((div_le_one hp0).mpr hp1)
  calc
    _ = ∏ p ∈ Nat.primesLE Z,
        (if P < p then 1 - (1/4:ℝ)/p else 1) *
          (1 - (1 - xbs P p)/p):=by
      rw [xaq,prod_filter,xcd,prod_mul_distrib]
    _ ≤ ∏ p ∈ Nat.primesLE Z,(1 - 1/(p:ℝ))*Real.exp (1/(p:ℝ)^2):=by
      apply Finset.prod_le_prod
      · intro p hp
        have hθ:=xdy P (hprime p hp).two_le
        have hp0:(0:ℝ) < p:=by exact_mod_cast (hprime p hp).pos
        have hp1:(1:ℝ) ≤ p:=by exact_mod_cast (hprime p hp).one_le
        have hfrac:(1 - xbs P p)/p ≤ 1:=
          (div_le_one hp0).mpr (by linarith only [hθ.1,hp1])
        apply mul_nonneg _ (sub_nonneg.mpr hfrac)
        split_ifs
        · have hh:(1/4:ℝ)/p ≤ 1:=(div_le_one hp0).mpr (by linarith only [hp1])
          exact sub_nonneg.mpr hh
        · exact zero_le_one
      · intro p hp
        exact xhk P (hprime p hp).two_le
    _ = (∏ p ∈ Nat.primesLE Z,(1 - 1/(p:ℝ))) *
        Real.exp (∑ p ∈ Nat.primesLE Z,1/(p:ℝ)^2):=by rw [prod_mul_distrib,Real.exp_sum]
    _ ≤ _:=by
      rw [mul_comm (Real.exp 1)]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hbase
      simpa using xcO (Nat.primesLE Z) (by norm_num:(1:ℕ) ≠ 0)
        (fun p hp => (hprime p hp).one_lt)
theorem xmi
    (hM:PublishedInputs.xae) :
    ∃ K:ℝ,0 < K ∧ ∀ Z:ℕ,2 ≤ Z →
      (∏ p ∈ Nat.primesLE Z,(1 - 1/(p:ℝ)))*Real.log Z ≤ K:=by
  obtain ⟨M,A,hA,hMertens⟩:=hM
  refine ⟨Real.exp (-M+A/Real.log 2),Real.exp_pos _,?_⟩
  intro Z hZ
  have hZ2:(2:ℝ) ≤ Z:=by exact_mod_cast hZ
  have hlog:0 < Real.log Z:=Real.log_pos (by linarith only [hZ2])
  have hm:=(abs_le.mp (hMertens Z hZ2)).1
  rw [Nat.floor_natCast,← xcJ] at hm
  have herror:=div_le_div_of_nonneg_left hA (Real.log_pos (by norm_num:(1:ℝ) < 2))
    (Real.log_le_log (by norm_num) hZ2)
  have hp:(∏ p ∈ Nat.primesLE Z,(1 - 1/(p:ℝ))) ≤
      Real.exp (-(∑ p ∈ Nat.primesLE Z,1/(p:ℝ))):=by
    rw [← sum_neg_distrib,Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hp
      have hp0:(0:ℝ) < p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
      have hp1:(1:ℝ) ≤ p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
      exact sub_nonneg.mpr ((div_le_one hp0).mpr hp1)
    · intro p _
      exact Real.one_sub_le_exp_neg _
  calc
    _ ≤ Real.exp (-(∑ p ∈ Nat.primesLE Z,1/(p:ℝ)))*Real.log Z:=
      mul_le_mul_of_nonneg_right hp hlog.le
    _ = Real.exp (-(∑ p ∈ Nat.primesLE Z,1/(p:ℝ))+Real.log (Real.log Z)):=by
      rw [Real.exp_add,Real.exp_log hlog]
    _ ≤ _:=Real.exp_le_exp.mpr (by linarith only [hm,herror])
theorem xhj
    (hM:PublishedInputs.xae) :
    ∃ K:ℝ,0 < K ∧ ∀ P Z:ℕ,2 ≤ Z →
      xaq ((Nat.primesLE Z).filter (fun p => P < p)) (1/4) *
        xcd P Z*Real.log Z ≤ K:=by
  obtain ⟨K,hK,hb⟩:=xmi hM
  refine ⟨Real.exp 1*K,mul_pos (Real.exp_pos _) hK,?_⟩
  intro P Z hZ
  have hl:0 ≤ Real.log Z:=Real.log_natCast_nonneg Z
  have hh:=mul_le_mul_of_nonneg_right (xhl P Z) hl
  have hh':=mul_le_mul_of_nonneg_left (hb Z hZ) (Real.exp_pos 1).le
  nlinarith only [hh,hh']
theorem xhi (P Z:ℕ):0 ≤ xcd P Z:=by
  apply prod_nonneg
  intro p hp
  have hθ:=xdy P (Nat.mem_primesLE.mp hp).2.two_le
  have hp0:(0:ℝ) < p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
  have hp1:(1:ℝ) ≤ p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
  exact sub_nonneg.mpr ((div_le_one hp0).mpr (by linarith only [hθ.1,hp1]))
theorem xmj {Q:Finset ℕ} {P Z:ℕ}
    (hQ : ∀ p ∈ Q,p.Prime) (hsub:(Nat.primesLE Z).filter (fun p => P < p) ⊆ Q) :
    xaq Q (1/4) ≤
      xaq ((Nat.primesLE Z).filter (fun p => P < p)) (1/4):=by
  apply prod_le_prod_of_subset_of_le_one hsub
  · intro p hp
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hQ p hp).pos
    have hp1:(1:ℝ) ≤ p:=by exact_mod_cast (hQ p hp).one_le
    exact sub_nonneg.mpr ((div_le_one hp0).mpr (by linarith only [hp1]))
  · intro p hp _
    have hp0:(0:ℝ) ≤ p:=Nat.cast_nonneg p
    have hf:(0:ℝ) ≤ (1/4:ℝ)/p:=div_nonneg (by norm_num) hp0
    linarith only [hf]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xcT (P Z n:ℕ):ℝ:=
  ∏ p ∈ Nat.primesLE Z,xbk (xbs P p) 0 (n:ZMod p)
theorem xeZ (P Z n:ℕ):0 ≤ xcT P Z n:=by
  apply prod_nonneg
  intro p hp
  exact xgn _ _ (xdy P (Nat.mem_primesLE.mp hp).2.two_le).1
theorem xmk {Q S:Finset ℕ}
    (hQ : ∀ p ∈ Q,p.Prime) (hS:S ⊆ Q) :
    xah Q (1/4) (∏ p ∈ S,p) =
      xaq Q (1/4)*(∏ p ∈ S,xbP p)/(∏ p ∈ S,p:ℕ):=by
  have hden : ∀ p ∈ Q,1 - (1/4:ℝ)/p ≠ 0:=by
    intro p hp
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hQ p hp).two_le
    have hp0:(0:ℝ) < p:=by linarith only [hp2]
    have hh:(1/4:ℝ)/p < 1:=(div_lt_one hp0).mpr (by linarith only [hp2])
    linarith only [hh]
  rw [xlX (1/4) hQ hS hden]
  have hfactor (p:ℕ):((1/4:ℝ)/p)/(1 - (1/4:ℝ)/p) = xbP p/p:=by
    unfold xbP
    ring
  simp_rw [hfactor]
  rw [prod_div_distrib,← Nat.cast_prod]
  unfold xaq
  ring
theorem xmm {Q S:Finset ℕ} (P Z:ℕ)
    (hQ : ∀ p ∈ Q,p.Prime) (hS:S ⊆ Q) (hrough : ∀ p ∈ Q,P < p) :
    (∏ p ∈ S,xbP p) ≤ xcT P Z (∏ p ∈ S,p):=by
  classical
  let n:=∏ p ∈ S,p
  have hprime : ∀ p ∈ S,p.Prime:=fun p hp => hQ p (hS hp)
  have hn:n ≠ 0:=prod_ne_zero_iff.mpr fun p hp => (hprime p hp).ne_zero
  have hpf:n.primeFactors = S:=Nat.primeFactors_prod hprime
  have heq (p:ℕ) (hp:p ∈ Nat.primesLE Z) :
      xbk (xbs P p) 0 (n:ZMod p) =
        if p ∈ S then xbP p else 1:=by
    have hpp:=(Nat.mem_primesLE.mp hp).2
    have hdiv:p ∣ n ↔ p ∈ S:=by
      rw [← hpf,Nat.mem_primeFactors]
      simp only [hpp,hn,and_true,true_and,ne_eq,not_false_eq_true]
    by_cases hpS:p ∈ S
    · have hpP : ¬p ≤ P:=Nat.not_le.mpr (hrough p (hS hpS))
      simp [xbk,ZMod.natCast_eq_zero_iff,hdiv,hpS,xbs,hpP]
    · simp [xbk,ZMod.natCast_eq_zero_iff,hdiv,hpS]
  have hsubset:(Nat.primesLE Z).filter (fun p => p ∈ S) ⊆ S:=fun p hp => (mem_filter.mp hp).2
  have hprod:=prod_le_prod_of_subset_of_le_one hsubset
    (fun p hp => (xeK (hprime p hp).two_le).1)
    (fun p hp _ => (xeK (hprime p hp).two_le).2)
  unfold xcT
  change _ ≤ ∏ p ∈ Nat.primesLE Z,xbk (xbs P p) 0 (n:ZMod p)
  rw [prod_congr rfl heq]
  rw [← prod_filter]
  exact hprod
theorem xml {Q:Finset ℕ} (P Z n:ℕ)
    (hQ : ∀ p ∈ Q,p.Prime) (hrough : ∀ p ∈ Q,P < p) :
    xah Q (1/4) n ≤
      xaq Q (1/4)/n*xcT P Z n:=by
  classical
  by_cases hs:n ∈ Q.powerset.image (fun S => ∏ p ∈ S,p)
  · obtain ⟨S,hS,rfl⟩:=mem_image.mp hs
    have hSQ:=mem_powerset.mp hS
    rw [xmk hQ hSQ]
    have hQ0:=(xds Q hQ (by norm_num:(0:ℝ) ≤ 1/4)
      (by norm_num:(1/4:ℝ) ≤ 1)).1
    calc
      _ = (xaq Q (1/4)/(∏ p ∈ S,p:ℕ))*(∏ p ∈ S,xbP p):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_left (xmm P Z hQ hSQ hrough)
        (div_nonneg hQ0 (Nat.cast_nonneg _))
  · rw [xgb (1/4) n hs]
    exact mul_nonneg (div_nonneg
      (xds Q hQ (by norm_num:(0:ℝ) ≤ 1/4) (by norm_num:(1/4:ℝ) ≤ 1)).1
      (Nat.cast_nonneg n)) (xeZ P Z n)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xhm
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) :
    ∃ K:ℝ,0 < K ∧ ∀ (P Z u v:ℕ) (Q:Finset ℕ) (X:ℝ),
      u ≤ v → 2 ≤ Z → 0 < X →
      (∀ p ∈ Q,p.Prime) → (∀ p ∈ Q,P < p) →
      (Nat.primesLE Z).filter (fun p => P < p) ⊆ Q →
      (∀ n ∈ Ico u v,X ≤ (n:ℝ)) →
      (∑ n ∈ Ico u v,xah Q (1/4) n) ≤
        K*(((v:ℝ) - u)/(X*Real.log Z))+2*(Z+1:ℝ)*Z/X:=by
  obtain ⟨C,hC,hsieve⟩:=xgx hFord hM
  obtain ⟨D,hD,hdensity⟩:=xhj hM
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro P Z u v Q X huv hZ hX hQ hrough hprefix hlow
  have hZ1:(1:ℝ) < Z:=by exact_mod_cast (by omega:1 < Z)
  have hlog:0 < Real.log Z:=Real.log_pos hZ1
  have hq:=xds Q hQ (by norm_num:(0:ℝ) ≤ 1/4) (by norm_num:(1/4:ℝ) ≤ 1)
  have hlen:0 ≤ (v:ℝ) - u:=sub_nonneg.mpr (by exact_mod_cast huv)
  have hw:=hsieve (Nat.primesLE Z) (xbs P) u v Z huv hZ
    (fun p hp => ⟨(Nat.mem_primesLE.mp hp).2,(Nat.mem_primesLE.mp hp).1,
      (Nat.mem_primesLE.mp hp).2.two_le⟩)
    (fun p hp => xdy P (Nat.mem_primesLE.mp hp).2.two_le)
  change (∑ n ∈ Ico u v,xcT P Z n) ≤
    C*((v:ℝ) - u)*xcd P Z+2*(Z+1:ℝ)*Z at hw
  have hqD:xaq Q (1/4)*xcd P Z ≤ D/Real.log Z:=by
    apply (le_div_iff₀ hlog).mpr
    calc
      _ ≤ xaq ((Nat.primesLE Z).filter (fun p => P < p)) (1/4) *
          xcd P Z*Real.log Z:=by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (xmj hQ hprefix)
            (xhi P Z)) hlog.le
      _ ≤ D:=hdensity P Z hZ
  have hsum:(∑ n ∈ Ico u v,xah Q (1/4) n) ≤
      (xaq Q (1/4)/X) * ∑ n ∈ Ico u v,xcT P Z n:=by
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    apply (xml P Z n hQ hrough).trans
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hq.1 hX (hlow n hn)) (xeZ P Z n)
  calc
    _ ≤ _:=hsum
    _ ≤ (xaq Q (1/4)/X) *
        (C*((v:ℝ) - u)*xcd P Z+2*(Z+1:ℝ)*Z):=
      mul_le_mul_of_nonneg_left hw (div_nonneg hq.1 hX.le)
    _ = (C*((v:ℝ) - u)*(xaq Q (1/4)*xcd P Z) +
        xaq Q (1/4)*(2*(Z+1:ℝ)*Z))/X:=by ring
    _ ≤ (C*((v:ℝ) - u)*(D/Real.log Z)+2*(Z+1:ℝ)*Z)/X:=by
      apply div_le_div_of_nonneg_right _ hX.le
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hqD (mul_nonneg hC.le hlen)
      · exact mul_le_of_le_one_left (by positivity) hq.2
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
noncomputable def xaQ (Y:ℝ):ℕ:=⌊Real.exp (Y/100)⌋₊
theorem xhh :
    ∀ᶠ Y:ℝ in atTop,0 < Y ∧ 2 ≤ xaQ Y ∧
      Y/200 ≤ Real.log (xaQ Y) ∧
      (xaQ Y:ℝ) ≤ Real.exp (Y/100) ∧
      (2*(xaQ Y+1:ℝ)*xaQ Y)*Y ≤ Real.exp (Y/2):=by
  have hexp : ∀ᶠ Y:ℝ in atTop,2 ≤ Real.exp (Y/200):=by
    apply (Real.tendsto_exp_atTop.comp ?_).eventually_ge_atTop 2
    exact tendsto_id.atTop_div_const (by norm_num:(0:ℝ) < 200)
  have hlim:Tendsto (fun Y:ℝ => 4*(Y/Real.exp ((12/25:ℝ)*Y))) atTop (𝓝 0):=by
    have h:=(isLittleO_pow_exp_pos_mul_atTop 1 (by norm_num:(0:ℝ) < 12/25)).tendsto_div_nhds_zero
    simpa only [pow_one,mul_zero] using h.const_mul 4
  filter_upwards [hexp,hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 0] with Y he hs hY
  have hfloor:Real.exp (Y/200) ≤ (xaQ Y:ℝ):=by
    have hh:=Nat.lt_floor_add_one (Real.exp (Y/100))
    change Real.exp (Y/100) < (xaQ Y:ℝ)+1 at hh
    have heq:Real.exp (Y/100) = Real.exp (Y/200)^2:=by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [heq] at hh
    nlinarith only [hh,he]
  have hlog:Y/200 ≤ Real.log (xaQ Y):=by
    have hh:=Real.log_le_log (Real.exp_pos (Y/200)) hfloor
    simpa only [Real.log_exp] using hh
  have hZupper:(xaQ Y:ℝ) ≤ Real.exp (Y/100):=Nat.floor_le (Real.exp_pos _).le
  have hZ0:(0:ℝ) ≤ xaQ Y:=Nat.cast_nonneg _
  have he1:1 ≤ Real.exp (Y/100):=Real.one_le_exp_iff.mpr (by positivity)
  have hrem:2*(xaQ Y+1:ℝ)*xaQ Y ≤
      4*Real.exp (Y/50):=by
    calc
      _ ≤ 2*(2*Real.exp (Y/100))*Real.exp (Y/100):=by gcongr; linarith only [hZupper,he1]
      _ = _:=by rw [show Y/50 = Y/100+Y/100 by ring,Real.exp_add]; ring
  have hsmall:4*Y ≤ Real.exp ((12/25:ℝ)*Y):=by
    apply (div_le_one (Real.exp_pos _)).mp
    convert! hs using 1
    ring
  refine ⟨hY,?_,hlog,hZupper,?_⟩
  · exact_mod_cast he.trans hfloor
  · calc
      _ ≤ (4*Real.exp (Y/50))*Y:=mul_le_mul_of_nonneg_right hrem hY.le
      _ = (4*Y)*Real.exp (Y/50):=by ring
      _ ≤ Real.exp ((12/25:ℝ)*Y)*Real.exp (Y/50):=
        mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
      _ = _:=by rw [← Real.exp_add]; congr 1; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xhn
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) {H:ℝ} (hH:0 ≤ H) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ Y:ℝ in atTop,∀ (P:ℕ) (Q:Finset ℕ) (v:ℝ),
      Y/2 ≤ v → (∀ p ∈ Q,p.Prime) → (∀ p ∈ Q,P < p) →
      (Nat.primesLE (xaQ Y)).filter (fun p => P < p) ⊆ Q →
      (∑ n ∈ Icc ⌈Real.exp v⌉₊ ⌊Real.exp (v+H)⌋₊,xah Q (1/4) n) ≤ K/Y:=by
  obtain ⟨K,hK,hsieve⟩:=xhm hFord hM
  refine ⟨200*K*(Real.exp H+1)+1,by positivity,?_⟩
  filter_upwards [xhh] with Y hscale
  intro P Q v hv hQ hrough hprefix
  have hY:0 < Y:=hscale.1
  have hZ:=hscale.2.1
  have hlog:=hscale.2.2.1
  have hrem:=hscale.2.2.2.2
  have hlog0:0 < Real.log (xaQ Y):=(by positivity:0 < Y/200).trans_le hlog
  have hv0:0 ≤ v:=(by positivity:0 ≤ Y/2).trans hv
  have hX:0 < Real.exp v:=Real.exp_pos v
  have hX1:1 ≤ Real.exp v:=Real.one_le_exp_iff.mpr hv0
  have huv : ⌈Real.exp v⌉₊ ≤ ⌊Real.exp (v+H)⌋₊ + 1:=by
    apply Nat.ceil_le.mpr
    have hh:Real.exp v ≤ Real.exp (v+H):=Real.exp_le_exp.mpr (by linarith only [hH])
    have hf:=Nat.lt_floor_add_one (Real.exp (v+H))
    exact hh.trans (by exact_mod_cast hf.le)
  have hlow : ∀ n ∈ Ico ⌈Real.exp v⌉₊ (⌊Real.exp (v+H)⌋₊ + 1),Real.exp v ≤ (n:ℝ):=by
    intro n hn
    exact (Nat.le_ceil (Real.exp v)).trans (by exact_mod_cast (mem_Ico.mp hn).1)
  have hbound:=hsieve P (xaQ Y) ⌈Real.exp v⌉₊ (⌊Real.exp (v+H)⌋₊ + 1)
    Q (Real.exp v) huv hZ hX hQ hrough hprefix hlow
  have hlen:((⌊Real.exp (v+H)⌋₊ + 1:ℕ):ℝ) - ⌈Real.exp v⌉₊ ≤
      (Real.exp H+1)*Real.exp v:=by
    have hf:=Nat.floor_le (Real.exp_pos (v+H)).le
    have hc:=Nat.le_ceil (Real.exp v)
    rw [Real.exp_add] at hf
    push_cast
    rw [Real.exp_add]
    nlinarith only [hf,hc,hX1]
  have hfrac:(((⌊Real.exp (v+H)⌋₊ + 1:ℕ):ℝ) - ⌈Real.exp v⌉₊) /
      (Real.exp v*Real.log (xaQ Y)) ≤ 200*(Real.exp H+1)/Y:=by
    calc
      _ ≤ ((Real.exp H+1)*Real.exp v)/(Real.exp v*Real.log (xaQ Y)):=
        div_le_div_of_nonneg_right hlen (mul_nonneg hX.le hlog0.le)
      _ = (Real.exp H+1)/Real.log (xaQ Y):=by field_simp
      _ ≤ _:=by
        apply (div_le_div_iff₀ hlog0 hY).mpr
        have hh:=mul_le_mul_of_nonneg_left hlog (by positivity:0 ≤ 200*(Real.exp H+1))
        nlinarith only [hh]
  have hrem' : 2*(xaQ Y+1:ℝ)*xaQ Y/Real.exp v ≤ 1/Y:=by
    apply (div_le_div_iff₀ hX hY).mpr
    simpa only [one_mul] using hrem.trans (Real.exp_le_exp.mpr hv)
  have hI:Ico ⌈Real.exp v⌉₊ (⌊Real.exp (v+H)⌋₊ + 1) =
      Icc ⌈Real.exp v⌉₊ ⌊Real.exp (v+H)⌋₊:=by
    ext n
    simp only [mem_Ico,mem_Icc]
    omega
  rw [hI] at hbound
  calc
    _ ≤ _:=hbound
    _ ≤ K*(200*(Real.exp H+1)/Y)+1/Y:=
      add_le_add (mul_le_mul_of_nonneg_left hfrac hK.le) hrem'
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xas (B:ℕ) (Y:ℝ):Finset ℕ:=
  xau (Real.exp (min Y (4*B))) (xac B)
theorem xct (B:ℕ) (Y:ℝ) : ∀ p ∈ xas B Y,p.Prime:=by
  intro p hp
  exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
theorem xhf (B:ℕ) (Y:ℝ) :
    ∀ p ∈ xas B Y,xac B < p:=by
  intro p hp
  exact_mod_cast (mem_filter.mp hp).2
theorem xhd {B:ℕ} {Y:ℝ} (hY:0 ≤ Y) (hYB:Y ≤ 8*B) :
    (Nat.primesLE (xaQ Y)).filter (fun p => xac B < p) ⊆ xas B Y:=by
  intro p hp
  obtain ⟨hpZ,hpP⟩:=mem_filter.mp hp
  have hscale:Y/100 ≤ min Y (4*B):=le_min (by linarith only [hY]) (by linarith only [hYB,hY])
  have hZ:(xaQ Y:ℝ) ≤ Real.exp (min Y (4*B)):=
    (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr hscale)
  have hpp:(p:ℝ) ≤ Real.exp (min Y (4*B)):=
    (by exact_mod_cast (Nat.mem_primesLE.mp hpZ).1:(p:ℝ) ≤ xaQ Y).trans hZ
  apply mem_filter.mpr
  refine ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpp,(Nat.mem_primesLE.mp hpZ).2⟩,?_⟩
  exact_mod_cast hpP
theorem xlp
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) {H:ℝ} (hH:0 ≤ H) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ Y v:ℝ,
      Real.log (xac B) ≤ Y → Y ≤ 8*B → Y/2 ≤ v →
      (∑ n ∈ Icc ⌈Real.exp v⌉₊ ⌊Real.exp (v+H)⌋₊,
        xah (xas B Y) (1/4) n) ≤ K/Y:=by
  obtain ⟨K,hK,hbound⟩:=xhn hFord hM hH
  obtain ⟨Y₀,hY₀⟩:=eventually_atTop.mp hbound
  have hlog:Tendsto (fun B:ℕ => Real.log (xac B)) atTop atTop:=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xba)
  refine ⟨K,hK,?_⟩
  filter_upwards [hlog.eventually_ge_atTop Y₀,hlog.eventually_ge_atTop 0] with B hb hb0
  intro Y v hY hYB hv
  exact hY₀ Y (hb.trans hY) (xac B) (xas B Y) v hv
    (xct B Y) (xhf B Y)
    (xhd (hb0.trans hY) hYB)
open Classical in
noncomputable def xdh (B:ℕ) (Y v H:ℝ):ℝ:=
  ∑ S ∈ (xas B Y).powerset,
    if v ≤ Real.log (∏ p ∈ S,p:ℕ) ∧ Real.log (∏ p ∈ S,p:ℕ) ≤ v+H ∧
        Y/2 ≤ Real.log (∏ p ∈ S,p:ℕ) then
      xab (xas B Y) (fun p => (1/4:ℝ)/p) S else 0
theorem xhb (B:ℕ) (Y v H:ℝ) :
    xdh B Y v H ≤
      ∑ n ∈ Icc ⌈Real.exp (max v (Y/2))⌉₊ ⌊Real.exp (max v (Y/2)+H)⌋₊,
        xah (xas B Y) (1/4) n:=by
  classical
  rw [xgc]
  unfold xdh
  apply sum_le_sum
  intro S hS
  have hSP:=mem_powerset.mp hS
  have hn:(0:ℝ) < (∏ p ∈ S,p:ℕ):=by
    exact_mod_cast prod_pos (fun p hp => (xct B Y p (hSP hp)).pos)
  have hw:0 ≤ xab (xas B Y) (fun p => (1/4:ℝ)/p) S:=by
    apply xaE hSP
    intro p hp
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (xct B Y p hp).two_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
  by_cases hlog:v ≤ Real.log (∏ p ∈ S,p:ℕ) ∧
      Real.log (∏ p ∈ S,p:ℕ) ≤ v+H ∧ Y/2 ≤ Real.log (∏ p ∈ S,p:ℕ)
  · have hlower:Real.exp (max v (Y/2)) ≤ (∏ p ∈ S,p:ℕ):=by
      rw [← Real.exp_log hn]
      exact Real.exp_le_exp.mpr (max_le hlog.1 hlog.2.2)
    have hupper:(∏ p ∈ S,p:ℕ) ≤ Real.exp (max v (Y/2)+H):=by
      rw [← Real.exp_log hn]
      exact Real.exp_le_exp.mpr (hlog.2.1.trans (add_le_add (le_max_left _ _) le_rfl))
    have hmem:(∏ p ∈ S,p) ∈ Icc ⌈Real.exp (max v (Y/2))⌉₊
        ⌊Real.exp (max v (Y/2)+H)⌋₊:=
      mem_Icc.mpr ⟨Nat.ceil_le.mpr hlower,Nat.le_floor hupper⟩
    simp only [hlog,hmem,and_self,ite_true,le_refl]
  · simp only [hlog,ite_false]
    split_ifs <;> first | exact hw | exact le_rfl
theorem xlq
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) {H:ℝ} (hH:0 ≤ H) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ Y v:ℝ,
      Real.log (xac B) ≤ Y → Y ≤ 8*B →
      xdh B Y v H ≤ K/Y:=by
  obtain ⟨K,hK,hbound⟩:=xlp hFord hM hH
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with B hb
  intro Y v hY hYB
  exact (xhb B Y v H).trans
    (hb Y (max v (Y/2)) hY hYB (le_max_right _ _))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xaU (A:Finset ℕ) (p:ℕ):ℝ:=
  xal A p/2
theorem xfB (A:Finset ℕ) {p:ℕ} (hp:2 ≤ p) :
    0 ≤ xaU A p ∧ xaU A p ≤ 1:=by
  obtain ⟨h0,h1⟩:=xcL A hp
  unfold xaU
  constructor <;> linarith only [h0,h1]
theorem xju (A:Finset ℕ) {p:ℕ} (hp:2 ≤ p) :
    |xaU A p - (1/4:ℝ)/p| ≤
      1/(p:ℝ)^2+if p ∈ A then 1/(p:ℝ) else 0:=by
  classical
  have hpR:(0:ℝ) < p:=by exact_mod_cast (lt_of_lt_of_le (by norm_num:0 < 2) hp)
  by_cases ha:p ∈ A
  · simp only [xaU,xal,ha,ite_true,zero_div,
      zero_sub,abs_neg,abs_of_nonneg (by positivity:(0:ℝ) ≤ (1/4:ℝ)/p)]
    have hd:(1/4:ℝ)/p ≤ 1/(p:ℝ):=div_le_div_of_nonneg_right (by norm_num) hpR.le
    linarith [show (0:ℝ) ≤ 1/(p:ℝ)^2 by positivity]
  · have heq:xaU A p - (1/4:ℝ)/p =
        (1/(2*(p:ℝ) - 1) - (1/2:ℝ)/p)/2:=by
      simp only [xaU,xal,ha,ite_false]
      ring
    rw [heq,abs_div,abs_of_pos (by norm_num:(0:ℝ) < 2)]
    have he:=xgZ hp
    simp only [ha,ite_false,add_zero]
    linarith [show (0:ℝ) ≤ 1/(p:ℝ)^2 by positivity]
theorem xnt {B:ℕ} {A:Finset ℕ} {κ:ℝ}
    (hB:1 < B) (hA:A ⊆ xaa B)
    (hsize:(∏ p ∈ A,p:ℕ) ≤ Real.exp (κ*B)) :
    (∑ p ∈ A,1/(p:ℝ)) ≤ (κ/Real.log 2)*(B:ℝ)/xac B:=by
  have hP0:(0:ℝ) < xac B:=by
    exact_mod_cast (pow_pos (Nat.zero_lt_of_lt hB) 1000)
  have hprime : ∀ p ∈ A,p.Prime:=fun p hp => xam B p (hA hp)
  have hlog2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hcard:(A.card:ℝ) ≤ κ*B/Real.log 2:=by
    apply (le_div_iff₀ hlog2).mpr
    refine (xeM A hprime).trans ?_
    have hn0:(0:ℝ) < (∏ p ∈ A,p:ℕ):=by
      exact_mod_cast prod_pos (fun p hp => (hprime p hp).pos)
    simpa only [Real.log_exp] using Real.log_le_log hn0 hsize
  calc
    _ ≤ ∑ _p ∈ A,1/(xac B:ℝ):=sum_le_sum (fun p hp =>
      one_div_le_one_div_of_le hP0 (mem_filter.mp (hA hp)).2.le)
    _ = (A.card:ℝ)/xac B:=by simp [div_eq_mul_inv]
    _ ≤ (κ*B/Real.log 2)/xac B:=div_le_div_of_nonneg_right hcard hP0.le
    _ = _:=by ring
theorem xjv {B:ℕ} {A P:Finset ℕ} {κ:ℝ}
    (hB:1 < B) (hA:A ⊆ xaa B) (hP:P ⊆ xaa B)
    (hsize:(∏ p ∈ A,p:ℕ) ≤ Real.exp (κ*B)) :
    (∑ p ∈ P,|xaU A p - (1/4:ℝ)/p|) ≤
      (1+(κ/Real.log 2)*B)/xac B:=by
  classical
  have hP0:xac B ≠ 0:=pow_ne_zero _ (Nat.ne_of_gt (Nat.zero_lt_of_lt hB))
  have hsq:=xcO P hP0 (fun p hp => by
    exact_mod_cast (mem_filter.mp (hP hp)).2)
  have hsum:=sum_le_sum (fun p hp => xju A
    (xam B p (hP hp)).two_le)
  have hsub:P.filter (fun p => p ∈ A) ⊆ A:=fun p hp => (mem_filter.mp hp).2
  have hsel:(∑ p ∈ P,if p ∈ A then 1/(p:ℝ) else 0) ≤
      (κ/Real.log 2)*B/xac B:=by
    rw [← sum_filter]
    exact (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans
      (xnt hB hA hsize)
  rw [sum_add_distrib] at hsum
  calc
    _ ≤ (∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,if p ∈ A then 1/(p:ℝ) else 0):=hsum
    _ ≤ 1/(xac B:ℝ)+(κ/Real.log 2)*B/xac B:=
      add_le_add hsq hsel
    _ = _:=by ring
open Classical in
theorem xij {α:Type*} [DecidableEq α]
    (P:Finset α) (q r:α → ℝ) (E:Finset α → Prop)
    (hq : ∀ p ∈ P,0 ≤ q p ∧ q p ≤ 1) (hr : ∀ p ∈ P,0 ≤ r p ∧ r p ≤ 1) :
    (∑ S ∈ P.powerset,if E S then xab P q S else 0) ≤
      (∑ S ∈ P.powerset,if E S then xab P r S else 0) +
        2 * ∑ p ∈ P,|q p - r p|:=by
  classical
  have hh:(∑ S ∈ P.powerset,if E S then xab P q S else 0) -
      (∑ S ∈ P.powerset,if E S then xab P r S else 0) ≤
        ∑ S ∈ P.powerset,|xab P q S - xab P r S|:=by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro S _
    split_ifs
    · exact le_abs_self _
    · simpa only [sub_self] using abs_nonneg (xab P q S - xab P r S)
  have hl:=xil P q r hq hr
  linarith only [hh,hl]
theorem xdY (B:ℕ) (Y:ℝ) :
    xas B Y ⊆ xaa B:=by
  intro p hp
  obtain ⟨hpp,hrough⟩:=mem_filter.mp hp
  apply mem_filter.mpr
  refine ⟨Nat.mem_primesLE.mpr ⟨?_,(Nat.mem_primesLE.mp hpp).2⟩,hrough⟩
  exact (Nat.mem_primesLE.mp hpp).1.trans
    (Nat.floor_mono (Real.exp_le_exp.mpr (min_le_right Y (4*(B:ℝ)))))
theorem xjw (κ:ℝ) :
    ∀ᶠ B:ℕ in atTop,0 < (B:ℝ) ∧
      2*((1+(κ/Real.log 2)*B)/xac B) ≤ 1/(8*B):=by
  have h1:=((xdM (k:=1) (by norm_num)).comp
    tendsto_natCast_atTop_atTop).const_mul 16
  have h2:=((xdM (k:=2) (by norm_num)).comp
    tendsto_natCast_atTop_atTop).const_mul (16*(κ/Real.log 2))
  have ht:Tendsto (fun B:ℕ =>
      (16*(B:ℝ)*(1+(κ/Real.log 2)*B))/xac B)
      atTop (𝓝 0):=by
    convert! h1.add h2 using 1
    · ext B
      simp only [xac,Nat.cast_pow,pow_one,Function.comp_def]
      ring
    · simp only [mul_zero,add_zero]
  filter_upwards [ht.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 1] with B hb hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (Nat.zero_lt_of_lt hB)
  refine ⟨hB0,?_⟩
  apply (le_div_iff₀ (by positivity:(0:ℝ) < 8*B)).mpr
  convert! hb using 1
  ring
open Classical in
noncomputable def xdG (B:ℕ) (A:Finset ℕ) (Y v H:ℝ):ℝ:=
  ∑ S ∈ (xas B Y).powerset,
    if v ≤ Real.log (∏ p ∈ S,p:ℕ) ∧ Real.log (∏ p ∈ S,p:ℕ) ≤ v+H ∧
        Y/2 ≤ Real.log (∏ p ∈ S,p:ℕ) then
      xab (xas B Y) (xaU A) S else 0
theorem xjA
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) {H κ:ℝ} (hH:0 ≤ H) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (A:Finset ℕ) (Y v:ℝ),
      A ⊆ xaa B → (∏ p ∈ A,p:ℕ) ≤ Real.exp (κ*B) →
      Real.log (xac B) ≤ Y → Y ≤ 8*B →
      xdG B A Y v H ≤ K/Y:=by
  obtain ⟨K,hK,hbound⟩:=xlq hFord hM hH
  have hlog:Tendsto (fun B:ℕ => Real.log (xac B)) atTop atTop:=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xba)
  refine ⟨K+1,by linarith only [hK],?_⟩
  filter_upwards [hbound,xjw κ,hlog.eventually_ge_atTop 1,
    eventually_gt_atTop 1] with B hb he hlogB hB
  intro A Y v hA hsize hY hYB
  have hY0:0 < Y:=lt_of_lt_of_le zero_lt_one (hlogB.trans hY)
  have hP:=xdY B Y
  have hq : ∀ p ∈ xas B Y,0 ≤ xaU A p ∧
      xaU A p ≤ 1:=
    fun p hp => xfB A (xct B Y p hp).two_le
  have hr : ∀ p ∈ xas B Y,0 ≤ (1/4:ℝ)/p ∧ (1/4:ℝ)/p ≤ 1:=by
    intro p hp
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (xct B Y p hp).two_le
    refine ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
  have hh:=xij (xas B Y)
    (xaU A) (fun p => (1/4:ℝ)/p)
    (fun S => v ≤ Real.log (∏ p ∈ S,p:ℕ) ∧ Real.log (∏ p ∈ S,p:ℕ) ≤ v+H ∧
      Y/2 ≤ Real.log (∏ p ∈ S,p:ℕ)) hq hr
  have hh' : xdG B A Y v H ≤ xdh B Y v H +
      2 * ∑ p ∈ xas B Y,|xaU A p - (1/4:ℝ)/p|:=by
    simpa only [xdG,xdh,Nat.cast_prod] using hh
  have herr:=xjv hB hA hP hsize
  have htail:1/(8*(B:ℝ)) ≤ 1/Y:=one_div_le_one_div_of_le hY0 hYB
  have hmain:=hb Y v hY hYB
  have herr2:=mul_le_mul_of_nonneg_left herr (by norm_num:(0:ℝ) ≤ 2)
  have hc:K/Y+1/Y = (K+1)/Y:=by ring
  rw [← hc]
  linarith only [hh',herr2,he.2,htail,hmain]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xmo {a c T:ℝ} (ha:0 < a) (hc:0 < c) (hT:0 < T)
    (hlo:T*c ≤ a) (hhi:a ≤ 2*(T*c)) :
    0 ≤ Real.log a - Real.log T - Real.log c ∧
      Real.log a - Real.log T - Real.log c ≤ Real.log 2:=by
  have hl:=Real.log_le_log (mul_pos hT hc) hlo
  have hu:=Real.log_le_log ha hhi
  rw [Real.log_mul hT.ne' hc.ne'] at hl
  rw [Real.log_mul (by norm_num:(2:ℝ) ≠ 0) (mul_pos hT hc).ne',
    Real.log_mul hT.ne' hc.ne'] at hu
  constructor <;> linarith only [hl,hu]
theorem xkw {a c T u v:ℝ}
    (ha:0 < a) (hc:0 < c) (hT:0 < T) (hu:0 < u) (hv:0 < v)
    (hlo:T*(c*v) ≤ a*u) (hhi:a*u ≤ 2*(T*(c*v))) :
    let t:=Real.log T+Real.log c+Real.log v - Real.log a
    t ≤ Real.log u ∧ Real.log u ≤ t+Real.log 2:=by
  obtain ⟨hl,hh⟩:=xmo (mul_pos ha hu) (mul_pos hc hv) hT hlo hhi
  rw [Real.log_mul ha.ne' hu.ne',Real.log_mul hc.ne' hv.ne'] at hl hh
  dsimp only
  constructor <;> linarith only [hl,hh]
open Classical in
noncomputable def xdI (B:ℕ) (A D:Finset ℕ) (Y T a c:ℝ):ℝ:=
  ∑ V ∈ (xas B Y).powerset,
    xab (xas B Y) (xaU D) V *
      ∑ U ∈ (xas B Y).powerset,
        if T*(c*(∏ p ∈ V,p:ℕ)) ≤ a*(∏ p ∈ U,p:ℕ) ∧
            a*(∏ p ∈ U,p:ℕ) ≤ 2*(T*(c*(∏ p ∈ V,p:ℕ))) ∧
            Y/2 ≤ Real.log (∏ p ∈ U,p:ℕ) then
          xab (xas B Y) (xaU A) U else 0
theorem xkx
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) (κ:ℝ) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (A D:Finset ℕ) (Y T a c:ℝ),
      A ⊆ xaa B → (∏ p ∈ A,p:ℕ) ≤ Real.exp (κ*B) →
      Real.log (xac B) ≤ Y → Y ≤ 8*B → 0 < T → 0 < a → 0 < c →
      xdI B A D Y T a c ≤ K/Y:=by
  classical
  obtain ⟨K,hK,hbound⟩:=xjA hFord hM
    (κ:=κ) (Real.log_nonneg (by norm_num:(1:ℝ) ≤ 2))
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with B hb
  intro A D Y T a c hA hsize hY hYB hT ha hc
  have hmass (E:Finset ℕ) (hE:E ⊆ xas B Y) (F:Finset ℕ) :
      0 ≤ xab (xas B Y) (xaU F) E:=
    xaE hE (fun p hp =>
      xfB F (xct B Y p hp).two_le)
  have hp (E:Finset ℕ) (hE:E ⊆ xas B Y):(0:ℝ) < (∏ p ∈ E,p:ℕ):=by
    exact_mod_cast prod_pos (fun p hpe => (xct B Y p (hE hpe)).pos)
  unfold xdI
  calc
    _ ≤ ∑ V ∈ (xas B Y).powerset,
        xab (xas B Y) (xaU D) V*(K/Y):=by
      apply sum_le_sum
      intro V hV
      apply mul_le_mul_of_nonneg_left _ (hmass V (mem_powerset.mp hV) D)
      let t:=Real.log T+Real.log c+Real.log (∏ p ∈ V,p:ℕ) - Real.log a
      refine le_trans ?_ (hb A Y t hA hsize hY hYB)
      unfold xdG
      apply sum_le_sum
      intro U hU
      have hU0:=hp U (mem_powerset.mp hU)
      have hV0:=hp V (mem_powerset.mp hV)
      split_ifs with he hwindow
      · exact le_rfl
      · obtain ⟨hl,hh⟩:=xkw ha hc hT hU0 hV0 he.1 he.2.1
        exact False.elim (hwindow ⟨hl,hh,he.2.2⟩)
      · exact hmass U (mem_powerset.mp hU) A
      · exact le_rfl
    _ = K/Y:=by rw [← sum_mul,xcu,one_mul]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xhF (S:Finset ℕ) {B L:ℝ}
    (hB:0 < B) (hL:0 < L)
    (hcap : ∀ i ∈ S,(2:ℝ)^i*L ≤ 8*B) :
    (∑ i ∈ S,(((2:ℝ)^i*L)/B)^xaD/((2:ℝ)^i*L)) ≤
      ((8:ℝ)^(xaD - 1) *
        ((2:ℝ)^(xaD - 1) /
          ((2:ℝ)^(xaD - 1) - 1)))/B:=by
  have ha:0 < xaD - 1:=sub_pos.mpr xea
  have heq (i:ℕ) :
      (((2:ℝ)^i*L)/B)^xaD/((2:ℝ)^i*L) =
      (8:ℝ)^(xaD - 1)/B *
        (((2:ℝ)^i*L)/(8*B))^(xaD - 1):=by
    have hx:0 < (2:ℝ)^i*L:=by positivity
    have hratio:((2:ℝ)^i*L)/B = 8*(((2:ℝ)^i*L)/(8*B)):=by field_simp
    have hpow:(((2:ℝ)^i*L)/B)^(xaD - 1) =
        (8:ℝ)^(xaD - 1) *
          (((2:ℝ)^i*L)/(8*B))^(xaD - 1):=by
      rw [hratio,Real.mul_rpow (by norm_num) (by positivity)]
    calc
      _ = (((2:ℝ)^i*L)/B)^(xaD - 1)/B:=by
        rw [Real.rpow_sub (div_pos hx hB),Real.rpow_one]
        field_simp
      _ = _:=by rw [hpow]; ring
  simp_rw [heq]
  rw [← mul_sum]
  have hsum:=xfD S (mul_pos (by norm_num:(0:ℝ) < 8) hB)
    hL.le ha hcap
  have hh:=mul_le_mul_of_nonneg_left hsum
    (by positivity:(0:ℝ) ≤ (8:ℝ)^(xaD - 1)/B)
  exact hh.trans_eq (by ring)
theorem xhB :
    Tendsto (fun B:ℕ => (B:ℝ)*(xay B)^(-xaD))
      atTop (𝓝 0):=by
  have ht:=xhz.comp tendsto_natCast_atTop_atTop
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1] with B hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have hlog:0 < Real.log (B:ℝ):=Real.log_pos (by exact_mod_cast hB)
  rw [xay,Real.rpow_neg (by positivity:(0:ℝ) ≤ B/(1000*Real.log B)),
    Real.div_rpow hB0.le (by positivity)]
  dsimp only [Function.comp_def]
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbY (Y:ℝ) (S:Finset ℕ):Finset ℕ:=
  S.filter (fun p => Y < Real.log p)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xaB (B:ℕ) (Y:ℝ):Finset ℕ:=
  xaa B \ xas B Y
theorem xhe (B:ℕ) (Y:ℝ) :
    xas B Y = (xaa B).filter (fun p:ℕ => Real.log p ≤ Y):=by
  classical
  ext p
  constructor
  · intro hp
    have haux:=xdY B Y hp
    refine mem_filter.mpr ⟨haux,?_⟩
    have hp0:(0:ℝ) < p:=by exact_mod_cast (xct B Y p hp).pos
    apply (Real.log_le_iff_le_exp hp0).mpr
    have hh:=(Nat.mem_primesLE.mp (mem_filter.mp hp).1).1
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mp hh |>.trans
      (Real.exp_le_exp.mpr (min_le_left _ _))
  · intro hp
    obtain ⟨haux,hlog⟩:=mem_filter.mp hp
    have hprime:=xam B p haux
    have hp0:(0:ℝ) < p:=by exact_mod_cast hprime.pos
    have hu:(p:ℝ) ≤ Real.exp (4*(B:ℝ)):=by
      exact (Nat.le_floor_iff (Real.exp_pos _).le).mp
        (Nat.mem_primesLE.mp (mem_filter.mp haux).1).1
    have hy:(p:ℝ) ≤ Real.exp Y:=(Real.log_le_iff_le_exp hp0).mp hlog
    have hmin:(p:ℝ) ≤ Real.exp (min Y (4*B)):=by
      rcases le_total Y (4*(B:ℝ)) with h | h
      · simpa only [min_eq_left h] using hy
      · simpa only [min_eq_right h] using hu
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hmin,hprime⟩,(mem_filter.mp haux).2⟩
theorem xhc (B:ℕ) (Y:ℝ) :
    Disjoint (xas B Y) (xaB B Y):=disjoint_sdiff_self_right
theorem xeY (B:ℕ) (Y:ℝ) :
    xas B Y ∪ xaB B Y = xaa B:=
  union_sdiff_of_subset (xdY B Y)
theorem xcq {B:ℕ} {Y:ℝ} {A:Finset ℕ}
    (hA:A ⊆ xaa B):A ∩ xaB B Y = xbY Y A:=by
  classical
  ext p
  simp only [xaB,xhe,mem_inter,Finset.mem_sdiff,
    mem_filter,xbY]
  constructor
  · rintro ⟨ha,_,hn⟩
    exact ⟨ha,lt_of_not_ge (fun h => hn ⟨hA ha,h⟩)⟩
  · rintro ⟨ha,hh⟩
    exact ⟨ha,hA ha,fun h => not_le_of_gt hh h.2⟩
theorem xdT {B:ℕ} {Y:ℝ} {A:Finset ℕ}
    (hA:A ⊆ xaa B) :
    (A ∩ xas B Y) ∪ (A ∩ xaB B Y) = A:=by
  rw [← inter_union_distrib_left,xeY,inter_eq_left.mpr hA]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
noncomputable def xbW (Y T a c:ℝ) (U V:Finset ℕ):ℝ:=
  if T*(c*(∏ p ∈ V,p:ℕ)) ≤ a*(∏ p ∈ U,p:ℕ) ∧
      a*(∏ p ∈ U,p:ℕ) ≤ 2*(T*(c*(∏ p ∈ V,p:ℕ))) ∧
      Y/2 ≤ Real.log (∏ p ∈ U,p:ℕ) then 1 else 0
noncomputable def xbi (B:ℕ) (A D:Finset ℕ) (Y C T:ℝ):ℝ:=
  let P:=xas B Y
  let Q:=xaB B Y
  let k:=(2/5:ℝ)*Real.log ((B:ℝ)/Y) - C
  xbO (A ∩ P) (A ∩ Q) (fun I =>
    xbO (D ∩ P) (D ∩ Q) (fun J =>
      xca P Q (xal D) k (fun V =>
        xca P Q (xal A) k (fun U =>
          xbW Y T (∏ p ∈ I ∪ (A ∩ Q),p:ℕ)
            (∏ p ∈ J ∪ (D ∩ Q),p:ℕ) U V))))
theorem xhg (B:ℕ) (A D:Finset ℕ) (Y T a c:ℝ) :
    xbr (xas B Y) (xaU D) (fun V =>
      xbr (xas B Y) (xaU A)
        (fun U => xbW Y T a c U V)) = xdI B A D Y T a c:=by
  classical
  unfold xbr xdI xbW
  apply sum_congr rfl
  intro V _
  congr 1
  apply sum_congr rfl
  intro U _
  simp only [mul_ite,mul_one,mul_zero]
theorem xlJ
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) (κ:ℝ) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (A D:Finset ℕ) (Y C T:ℝ),
      A ⊆ xaa B → D ⊆ xaa B →
      (∏ p ∈ A,p:ℕ) ≤ Real.exp (κ*B) →
      0 < Y → Real.log (xac B) ≤ Y → Y ≤ 8*B → 0 < T →
      xbi B A D Y C T ≤
        (1/2:ℝ)^(A ∩ xaB B Y).card *
        (1/2:ℝ)^(D ∩ xaB B Y).card *
        (xaV (xaB B Y) (xal D)
          ((2/5:ℝ)*Real.log ((B:ℝ)/Y) - C) *
        xaV (xaB B Y) (xal A)
          ((2/5:ℝ)*Real.log ((B:ℝ)/Y) - C)*(K/Y)):=by
  classical
  obtain ⟨K,hK,hbound⟩:=xkx hFord hM κ
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with B hb
  intro A D Y C T hA hD hsize hY0 hY hYB hT
  let P:=xas B Y
  let Q:=xaB B Y
  let k:=(2/5:ℝ)*Real.log ((B:ℝ)/Y) - C
  have hd:Disjoint P Q:=xhc B Y
  have hQA : ∀ p ∈ Q,0 ≤ xal A p ∧ xal A p ≤ 1:=
    fun p hp => xcL A (xam B p (Finset.mem_sdiff.mp hp).1).two_le
  have hQD : ∀ p ∈ Q,0 ≤ xal D p ∧ xal D p ≤ 1:=
    fun p hp => xcL D (xam B p (Finset.mem_sdiff.mp hp).1).two_le
  have hnonneg:0 ≤ xaV Q (xal D) k *
      xaV Q (xal A) k:=
    mul_nonneg (xcZ Q _ k hQD) (xcZ Q _ k hQA)
  unfold xbi
  apply xlj _ _ _ _ (hd.mono inter_subset_right inter_subset_right)
    (hd.mono inter_subset_right inter_subset_right)
  intro I hI J hJ
  have hIaux:I ∪ (A ∩ Q) ⊆ xaa B:=
    union_subset (fun p hp => hA (mem_inter.mp (hI hp)).1) (fun p hp => hA (mem_inter.mp hp).1)
  have hJaux:J ∪ (D ∩ Q) ⊆ xaa B:=
    union_subset (fun p hp => hD (mem_inter.mp (hJ hp)).1) (fun p hp => hD (mem_inter.mp hp).1)
  have ha:(0:ℝ) < (∏ p ∈ I ∪ (A ∩ Q),p:ℕ):=by
    exact_mod_cast prod_pos (fun p hp => (xam B p (hIaux hp)).pos)
  have hc:(0:ℝ) < (∏ p ∈ J ∪ (D ∩ Q),p:ℕ):=by
    exact_mod_cast prod_pos (fun p hp => (xam B p (hJaux hp)).pos)
  rw [xlB P Q hd]
  change xaV Q (xal D) k *
      xaV Q (xal A) k *
        xbr P (xaU D) (fun V =>
          xbr P (xaU A) (fun U =>
            xbW Y T (∏ p ∈ I ∪ (A ∩ Q),p:ℕ)
              (∏ p ∈ J ∪ (D ∩ Q),p:ℕ) U V)) ≤ _
  rw [xhg]
  exact mul_le_mul_of_nonneg_left
    (hb A D Y T _ _ hA hsize hY hYB hT ha hc) hnonneg
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
private theorem ite_sum_zero {ι:Type*} (s:Finset ι) (p:Prop) [Decidable p]
    (f:ι → ℝ):(if p then ∑ i ∈ s,f i else 0) = ∑ i ∈ s,if p then f i else 0:=by
  by_cases hp:p <;> simp [hp]
open Classical in
theorem xfQ (B:ℕ) (A D:Finset ℕ) (Y C T:ℝ)
    (hA:A ⊆ xaa B) (hD:D ⊆ xaa B) :
    let P:=xas B Y
    let H:=xaB B Y
    let k:=(2/5:ℝ)*Real.log ((B:ℝ)/Y) - C
    xbi B A D Y C T =
      ∑ I ∈ A.powerset,∑ J ∈ D.powerset,
      ∑ Q ∈ (xaa B).powerset,∑ V ∈ (xaa B).powerset,
      ∑ R ∈ (xaa B).powerset,∑ U ∈ (xaa B).powerset,
        xab A (fun _ => (1/2:ℝ)) I *
        xab D (fun _ => (1/2:ℝ)) J *
        xaC (xaa B) (xal D) Q V *
        xaC (xaa B) (xal A) R U *
        (if (I ∩ (A ∩ H) = A ∩ H) ∧ (J ∩ (D ∩ H) = D ∩ H) ∧
            (k ≤ ((Q ∩ H).card:ℝ) ∧ V ∩ H = ∅) ∧ (k ≤ ((R ∩ H).card:ℝ) ∧ U ∩ H = ∅) then
          xbW Y T (∏ p ∈ (I ∩ (A ∩ P)) ∪ (A ∩ H),p:ℕ)
            (∏ p ∈ (J ∩ (D ∩ P)) ∪ (D ∩ H),p:ℕ) (U ∩ P) (V ∩ P) else 0):=by
  dsimp only
  unfold xbi xbO xca
  dsimp only
  rw [xdT hA,xdT hD]
  simp only [xeY]
  simp only [ite_sum_zero,mul_sum,mul_ite,mul_zero]
  apply sum_congr rfl
  intro I _
  apply sum_congr rfl
  intro J _
  apply sum_congr rfl
  intro Q _
  apply sum_congr rfl
  intro V _
  apply sum_congr rfl
  intro R _
  apply sum_congr rfl
  intro U _
  simp only [← ite_and]
  split_ifs <;> ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xed {P S:Finset ℕ} (hS:S ⊆ P) :
    xab P (fun _ => (1/2:ℝ)) S = xai P S:=by
  classical
  simp only [xab,prod_const,show (1:ℝ) - 1/2 = 1/2 by norm_num,
    ← pow_add,card_sdiff_of_subset hS,Nat.add_sub_of_le (card_le_card hS),
    xai,if_pos hS]
noncomputable def xaL (P A D:Finset ℕ)
    (F:Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ):ℝ:=
  ∑ I ∈ A.powerset,∑ J ∈ D.powerset,
    ∑ Q ∈ P.powerset,∑ V ∈ P.powerset,∑ R ∈ P.powerset,∑ U ∈ P.powerset,
      xab A (fun _ => (1/2:ℝ)) I *
      xab D (fun _ => (1/2:ℝ)) J *
      xaC P (xal D) Q V *
      xaC P (xal A) R U*F R Q I J U V
theorem xdJ {P R U:Finset ℕ} (A:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (hR:R ⊆ P) :
    0 ≤ xaC P (xal A) R U:=
  mul_nonneg (xaE hR (fun p hp =>
    xcL A (hP p hp).two_le)) (xbS _ _)
theorem xjx {P A D:Finset ℕ}
    (hP : ∀ p ∈ P,p.Prime)
    (F G:Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ)
    (hFG : ∀ I ⊆ A,∀ J ⊆ D,∀ R ⊆ P,∀ Q ⊆ P,∀ U ⊆ P,∀ V ⊆ P,
      F R Q I J U V ≤ G R Q I J U V) :
    xaL P A D F ≤ xaL P A D G:=by
  unfold xaL
  apply sum_le_sum
  intro I hI
  apply sum_le_sum
  intro J hJ
  apply sum_le_sum
  intro Q hQ
  apply sum_le_sum
  intro V hV
  apply sum_le_sum
  intro R hR
  apply sum_le_sum
  intro U hU
  apply mul_le_mul_of_nonneg_left
    (hFG I (mem_powerset.mp hI) J (mem_powerset.mp hJ) R (mem_powerset.mp hR)
      Q (mem_powerset.mp hQ) U (mem_powerset.mp hU) V (mem_powerset.mp hV))
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (xaE (mem_powerset.mp hI) (by intros; norm_num))
    (xaE (mem_powerset.mp hJ) (by intros; norm_num)))
    (xdJ D hP (mem_powerset.mp hQ)))
    (xdJ A hP (mem_powerset.mp hR))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xjV {L X:ℝ} (hL:0 < L) (hLX:L ≤ X) :
    ∃ N:ℕ,0 < N ∧ X ≤ (2:ℝ)^N*L ∧ (2:ℝ)^N*L ≤ 2*X:=by
  obtain ⟨n,hn,hn'⟩:=exists_nat_pow_near ((one_le_div hL).mpr hLX) (by norm_num:(1:ℝ) < 2)
  refine ⟨n+1,by omega,?_,?_⟩
  · exact ((div_lt_iff₀ hL).mp hn').le
  · rw [pow_succ]
    have hh:=(le_div_iff₀ hL).mp hn
    linarith only [hh]
theorem xjW {L x:ℝ} {N:ℕ} (_hL:0 < L) (hx:L < x)
    (hcap:x ≤ (2:ℝ)^N*L) :
    ∃ i ∈ Icc 1 N,((2:ℝ)^i*L)/2 < x ∧ x ≤ (2:ℝ)^i*L:=by
  have hex : ∃ i:ℕ,x ≤ (2:ℝ)^i*L:=⟨N,hcap⟩
  let i:=Nat.find hex
  have hi:x ≤ (2:ℝ)^i*L:=Nat.find_spec hex
  have hiN:i ≤ N:=Nat.find_min' hex hcap
  have hi0:0 < i:=by
    by_contra h
    have hz:i = 0:=by omega
    rw [hz,pow_zero,one_mul] at hi
    linarith only [hx,hi]
  refine ⟨i,mem_Icc.mpr ⟨hi0,hiN⟩,?_,hi⟩
  have hprev : ¬ x ≤ (2:ℝ)^(i - 1)*L:=Nat.find_min hex (by omega)
  have heq:((2:ℝ)^i*L)/2 = (2:ℝ)^(i - 1)*L:=by
    obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi0)
    rw [hj]
    simp only [Nat.succ_sub_one,pow_succ]
    ring
  rw [heq]
  exact lt_of_not_ge hprev
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbU {P:Finset ℕ} (x:xar P):Finset ℕ:=
  (symmDiff x.first₁.val x.second₁.val) ∪ (symmDiff x.first₂.val x.second₂.val)
def xbE {P:Finset ℕ} (x:xar P):Prop:=
  x.first₁ = x.second₁ ∧ x.first₂ = x.second₂
def xdv {P:Finset ℕ} (x:xar P) (Y:ℝ):Prop:=
  ∀ p ∈ xbU x,Real.log p ≤ Y
def xcs {P:Finset ℕ} (x:xar P) (Y:ℝ) (site:Bool):Prop:=
  ∃ p ∈ (if site then x.second₂.val \ x.first₂.val else x.second₁.val \ x.first₁.val),
    Y/2 < Real.log p
theorem xgR {P:Finset ℕ} (x:xar P):xbU x ⊆ P:=by
  intro p hp
  rcases mem_union.mp hp with h | h
  · rcases mem_symmDiff.mp h with h | h
    · exact mem_powerset.mp x.first₁.property h.1
    · exact mem_powerset.mp x.second₁.property h.1
  · rcases mem_symmDiff.mp h with h | h
    · exact mem_powerset.mp x.first₂.property h.1
    · exact mem_powerset.mp x.second₂.property h.1
theorem xoz {P:Finset ℕ} (x:xar P) :
    xbU x = ∅ ↔ xbE x:=by
  simp only [xbU,union_eq_empty,symmDiff_eq_empty,xbE,Subtype.ext_iff]
theorem xoA {P:Finset ℕ} (x:xar P) :
    xbU x.swap = xbU x:=by
  simp only [xbU,xar.swap,symmDiff_comm]
theorem xoB {P:Finset ℕ} (x:xar P) (Y:ℝ) :
    xdv x.swap Y ↔ xdv x Y:=by
  unfold xdv
  rw [xoA]
theorem xoI {P:Finset ℕ} (x:xar P) {p:ℕ} {Y:ℝ}
    (hp:p ∈ xbU x) (hY:Y/2 < Real.log p) :
    xcs x Y false ∨ xcs x Y true ∨
      xcs x.swap Y false ∨ xcs x.swap Y true:=by
  rcases mem_union.mp hp with h | h
  · rcases mem_symmDiff.mp h with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨p,Finset.mem_sdiff.mpr h,hY⟩))
    · exact Or.inl ⟨p,Finset.mem_sdiff.mpr h,hY⟩
  · rcases mem_symmDiff.mp h with h | h
    · exact Or.inr (Or.inr (Or.inr ⟨p,Finset.mem_sdiff.mpr h,hY⟩))
    · exact Or.inr (Or.inl ⟨p,Finset.mem_sdiff.mpr h,hY⟩)
theorem xll {B N:ℕ}
    (hB:1 < B) (hcap:4*(B:ℝ) ≤ (2:ℝ)^N*Real.log (xac B))
    (x:xar (xaa B)) (hx : ¬ xbE x) :
    ∃ i ∈ Icc 1 N,xdv x (xad B i) ∧
      (xcs x (xad B i) false ∨ xcs x (xad B i) true ∨
        xcs x.swap (xad B i) false ∨ xcs x.swap (xad B i) true):=by
  classical
  have hne:(xbU x).Nonempty:=by
    apply nonempty_iff_ne_empty.mpr
    intro he
    exact hx ((xoz x).mp he)
  let p:=(xbU x).max' hne
  have hp:p ∈ xbU x:=max'_mem _ hne
  have hpP:=xgR x hp
  have hprime:=xam B p hpP
  have hp0:(0:ℝ) < p:=by exact_mod_cast hprime.pos
  have hP0:(0:ℝ) < xac B:=by exact_mod_cast pow_pos (Nat.zero_lt_of_lt hB) 1000
  have hL:0 < Real.log (xac B):=by
    rw [xci]
    exact mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hB))
  have hlo:Real.log (xac B) < Real.log p:=
    Real.log_lt_log hP0 (mem_filter.mp hpP).2
  have hhi:Real.log p ≤ 4*(B:ℝ):=by
    apply (Real.log_le_iff_le_exp hp0).mpr
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mp (Nat.mem_primesLE.mp (mem_filter.mp hpP).1).1
  obtain ⟨i,hi,hilow,hiup⟩:=xjW hL hlo (hhi.trans hcap)
  refine ⟨i,hi,?_,xoI x hp hilow⟩
  intro q hq
  have hq0:(0:ℝ) < q:=by exact_mod_cast (xam B q (xgR x hq)).pos
  have hqp:q ≤ p:=le_max' _ q hq
  exact (Real.log_le_log hq0 (by exact_mod_cast hqp)).trans hiup
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgm {P A R:Finset ℕ} (hd : ¬ Disjoint A R) :
    xab P (xal A) R = 0:=by
  classical
  obtain ⟨p,hpA,hpR⟩:=not_disjoint_iff.mp hd
  unfold xab
  have hz:(∏ p ∈ R,xal A p) = 0:=
    prod_eq_zero hpR (by simp only [xal,hpA,ite_true])
  rw [hz,zero_mul]
theorem xlE {A R I U:Finset ℕ} {Y:ℝ}
    (hd:Disjoint A R) (hI:I ⊆ A) (hU:U ⊆ R)
    (hno : ∀ p ∈ symmDiff A (I ∪ U),Real.log p ≤ Y) :
    xbY Y I = xbY Y A ∧ xbY Y U = ∅:=by
  classical
  constructor
  · ext p
    simp only [xbY,mem_filter]
    constructor
    · rintro ⟨hp,hy⟩
      exact ⟨hI hp,hy⟩
    · rintro ⟨hp,hy⟩
      refine ⟨?_,hy⟩
      by_contra hn
      have hnu:p ∉ U:=fun hu => disjoint_left.mp hd hp (hU hu)
      have hm:p ∈ symmDiff A (I ∪ U):=
        mem_symmDiff.mpr (Or.inl ⟨hp,by simpa only [mem_union,not_or] using And.intro hn hnu⟩)
      exact (not_le_of_gt hy) (hno p hm)
  · apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpu,hy⟩:=mem_filter.mp hp
    have hna:p ∉ A:=fun ha => disjoint_left.mp hd ha (hU hpu)
    have hm:p ∈ symmDiff A (I ∪ U):=
      mem_symmDiff.mpr (Or.inr ⟨mem_union_right I hpu,hna⟩)
    exact (not_le_of_gt hy) (hno p hm)
theorem xfa {P A I U:Finset ℕ} {Y:ℝ}
    (hP : ∀ p ∈ P,p.Prime) (hU:U ⊆ P)
    (hadd : ∃ p ∈ (I ∪ U) \ A,Y/2 < Real.log p) (hI:I ⊆ A) :
    Y/2 < Real.log (∏ p ∈ U,p:ℕ):=by
  obtain ⟨p,hp,hy⟩:=hadd
  obtain ⟨hpIU,hpA⟩:=Finset.mem_sdiff.mp hp
  have hpU:p ∈ U:=(mem_union.mp hpIU).elim (fun h => False.elim (hpA (hI h))) id
  have hn:0 < ∏ p ∈ U,p:=prod_pos (fun q hq => (hP q (hU hq)).pos)
  have hle:p ≤ ∏ p ∈ U,p:=Nat.le_of_dvd hn (dvd_prod_of_mem (fun p:ℕ => p) hpU)
  have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p (hU hpU)).pos
  exact hy.trans_le (Real.log_le_log hp0 (by exact_mod_cast hle))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xcB {B:ℕ} {Y:ℝ} {A R I U:Finset ℕ}
    (hA:A ⊆ xaa B) (hR:R ⊆ xaa B)
    (hd:Disjoint A R) (hI:I ⊆ A) (hU:U ⊆ R)
    (hno : ∀ p ∈ symmDiff A (I ∪ U),Real.log p ≤ Y) :
    I ∩ xaB B Y = A ∩ xaB B Y ∧
      U ∩ xaB B Y = ∅:=by
  obtain ⟨hi,hu⟩:=xlE hd hI hU hno
  rw [xcq (hI.trans hA),xcq hA,
    xcq (hU.trans hR)]
  exact ⟨hi,hu⟩
theorem xdQ {B:ℕ} {Y:ℝ} {A I:Finset ℕ}
    (hA:A ⊆ xaa B) (hI:I ⊆ A)
    (hhigh:I ∩ xaB B Y = A ∩ xaB B Y) :
    (I ∩ (A ∩ xas B Y)) ∪ (A ∩ xaB B Y) = I:=by
  have hi:I ∩ (A ∩ xas B Y) = I ∩ xas B Y:=by
    ext p
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hI h.1,h.2⟩⟩
  rw [hi,← hhigh]
  exact xdT (hI.trans hA)
theorem xdx {B:ℕ} {Y:ℝ} {U:Finset ℕ}
    (hU:U ⊆ xaa B) (hhigh:U ∩ xaB B Y = ∅) :
    U ∩ xas B Y = U:=by
  have hh:=xdT hU (Y:=Y)
  rwa [hhigh,union_empty] at hh
theorem xlw {B T:ℕ} {Y:ℝ}
    {A D R Q I J U V:Finset ℕ}
    (hB:0 < B) (hA:A ⊆ xaa B) (hD:D ⊆ xaa B)
    (hR:R ⊆ xaa B) (hQ:Q ⊆ xaa B)
    (hAR:Disjoint A R) (hDQ:Disjoint D Q)
    (hI:I ⊆ A) (hJ:J ⊆ D) (hU:U ⊆ R) (hV:V ⊆ Q)
    (hnoA : ∀ p ∈ symmDiff A (I ∪ U),Real.log p ≤ Y)
    (hnoD : ∀ p ∈ symmDiff D (J ∪ V),Real.log p ≤ Y)
    (hpair:(∏ p ∈ I ∪ U,p,∏ p ∈ J ∪ V,p) ∈ xav B T)
    (hadd : ∃ p ∈ (I ∪ U) \ A,Y/2 < Real.log p) :
    xbW Y T
      (∏ p ∈ (I ∩ (A ∩ xas B Y)) ∪ (A ∩ xaB B Y),p:ℕ)
      (∏ p ∈ (J ∩ (D ∩ xas B Y)) ∪ (D ∩ xaB B Y),p:ℕ)
      (U ∩ xas B Y) (V ∩ xas B Y) = 1:=by
  classical
  obtain ⟨hIA,hUhi⟩:=xcB hA hR hAR hI hU hnoA
  obtain ⟨hJD,hVhi⟩:=xcB hD hQ hDQ hJ hV hnoD
  rw [xdQ hA hI hIA,xdQ hD hJ hJD,
    xdx (hU.trans hR) hUhi,xdx (hV.trans hQ) hVhi]
  have hIU:Disjoint I U:=hAR.mono hI hU
  have hJV:Disjoint J V:=hDQ.mono hJ hV
  obtain ⟨_,_,hlo,hhi⟩:=(xdK hB).mp hpair
  have hlo' : (T:ℝ)*((∏ p ∈ J,p:ℕ)*(∏ p ∈ V,p:ℕ)) ≤
      (∏ p ∈ I,p:ℕ)*(∏ p ∈ U,p:ℕ):=by
    rw [prod_union hIU,prod_union hJV] at hlo
    exact_mod_cast hlo
  have hhi' : (∏ p ∈ I,p:ℕ)*(∏ p ∈ U,p:ℕ) ≤
      2*((T:ℝ)*((∏ p ∈ J,p:ℕ)*(∏ p ∈ V,p:ℕ))):=by
    rw [prod_union hIU,prod_union hJV] at hhi
    have hh:(∏ p ∈ I,p:ℕ)*(∏ p ∈ U,p:ℕ) <
        2*(T:ℝ)*((∏ p ∈ J,p:ℕ)*(∏ p ∈ V,p:ℕ)):=by exact_mod_cast hhi
    nlinarith only [hh]
  have hlarge:=xfa (xam B) (hU.trans hR) hadd hI
  unfold xbW
  rw [if_pos ⟨hlo',hhi',hlarge.le⟩]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
def xez (B L T:ℕ) (τ C Y:ℝ)
    (A D R Q I J U V:Finset ℕ):Prop:=
  Disjoint A R ∧ Disjoint D Q ∧ U ⊆ R ∧ V ⊆ Q ∧
  xaf B L τ C R ∧ xaf B L τ C Q ∧
  (∀ p ∈ symmDiff A (I ∪ U),Real.log p ≤ Y) ∧
  (∀ p ∈ symmDiff D (J ∪ V),Real.log p ≤ Y) ∧
  (∏ p ∈ I ∪ U,p,∏ p ∈ J ∪ V,p) ∈ xav B T ∧
  ∃ p ∈ (I ∪ U) \ A,Y/2 < Real.log p
open Classical in
noncomputable def xeA (B L T:ℕ) (τ C Y:ℝ) (A D:Finset ℕ):ℝ:=
  xaL (xaa B) A D
    (fun R Q I J U V => if xez B L T τ C Y A D R Q I J U V then 1 else 0)
theorem xlv {B L T i:ℕ} {τ C:ℝ} {A D:Finset ℕ}
    (hB:0 < B) (hA:A ⊆ xaa B) (hD:D ⊆ xaa B) :
    xeA B L T τ C (xad B i) A D ≤
      xbi B A D (xad B i) C T:=by
  classical
  rw [xfQ B A D (xad B i) C T hA hD]
  change xaL _ _ _ _ ≤ xaL _ _ _ _
  apply xjx (xam B)
  intro I hI J hJ R hR Q hQ U _ V _
  by_cases he:xez B L T τ C (xad B i) A D R Q I J U V
  · have he':=he
    obtain ⟨hAR,hDQ,hU,hV,hRreg,hQreg,hnoA,hnoD,hpair,hadd⟩:=he
    obtain ⟨hi,hu⟩:=xcB hA hR hAR hI hU hnoA
    obtain ⟨hj,hv⟩:=xcB hD hQ hDQ hJ hV hnoD
    have hi' : I ∩ (A ∩ xaB B (xad B i)) =
        A ∩ xaB B (xad B i):=by
      rw [← inter_assoc,inter_eq_left.mpr hI,hi]
    have hj' : J ∩ (D ∩ xaB B (xad B i)) =
        D ∩ xaB B (xad B i):=by
      rw [← inter_assoc,inter_eq_left.mpr hJ,hj]
    have hr:(2/5:ℝ)*Real.log ((B:ℝ)/xad B i) - C ≤
        ((R ∩ xaB B (xad B i)).card:ℝ):=by
      rw [xcq hR]
      exact hRreg.2 i
    have hq:(2/5:ℝ)*Real.log ((B:ℝ)/xad B i) - C ≤
        ((Q ∩ xaB B (xad B i)).card:ℝ):=by
      rw [xcq hQ]
      exact hQreg.2 i
    have ht:=xlw hB hA hD hR hQ hAR hDQ hI hJ hU hV
      hnoA hnoD hpair hadd
    simp only [he',hi',hj',hq,hv,hr,hu,and_self,ite_true,ht,le_refl]
  · simp only [if_neg he]
    split_ifs
    · unfold xbW
      split_ifs <;> norm_num
    · exact le_rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xem {P A D:Finset ℕ}
    (hP : ∀ p ∈ P,p.Prime)
    (F G:Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ)
    (hFG : ∀ I ⊆ A,∀ J ⊆ D,∀ R ⊆ P,∀ Q ⊆ P,∀ U ⊆ R,∀ V ⊆ Q,
      Disjoint A R → Disjoint D Q → F R Q I J U V ≤ G R Q I J U V) :
    xaL P A D F ≤ xaL P A D G:=by
  classical
  unfold xaL
  apply sum_le_sum
  intro I hI
  apply sum_le_sum
  intro J hJ
  apply sum_le_sum
  intro Q hQ
  apply sum_le_sum
  intro V _
  apply sum_le_sum
  intro R hR
  apply sum_le_sum
  intro U _
  by_cases hAR:Disjoint A R
  · by_cases hDQ:Disjoint D Q
    · by_cases hU:U ⊆ R
      · by_cases hV:V ⊆ Q
        · apply mul_le_mul_of_nonneg_left
            (hFG I (mem_powerset.mp hI) J (mem_powerset.mp hJ) R (mem_powerset.mp hR)
              Q (mem_powerset.mp hQ) U hU V hV hAR hDQ)
          exact mul_nonneg (mul_nonneg (mul_nonneg
            (xaE (mem_powerset.mp hI) (by intros; norm_num))
            (xaE (mem_powerset.mp hJ) (by intros; norm_num)))
            (xdJ D hP (mem_powerset.mp hQ)))
            (xdJ A hP (mem_powerset.mp hR))
        · simp only [xaC,xai,hV,ite_false,mul_zero,zero_mul,
            le_refl]
      · simp only [xaC,xai,hU,ite_false,mul_zero,zero_mul,
          le_refl]
    · simp only [xaC,xgm hDQ,zero_mul,mul_zero,
        le_refl]
  · simp only [xaC,xgm hAR,zero_mul,mul_zero,
      le_refl]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
private theorem xnM (P A D:Finset ℕ)
    (F:Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    (∑ I ∈ A.powerset,∑ J ∈ D.powerset,∑ Q ∈ P.powerset,
      ∑ V ∈ P.powerset,∑ R ∈ P.powerset,∑ U ∈ P.powerset,F R Q I J U V) =
    ∑ R ∈ P.powerset,∑ I ∈ A.powerset,∑ U ∈ P.powerset,
      ∑ Q ∈ P.powerset,∑ J ∈ D.powerset,∑ V ∈ P.powerset,F R Q I J U V:=by
  conv_lhs => arg 2; ext I; arg 2; ext J; arg 2; ext Q; rw [sum_comm]
  conv_lhs => arg 2; ext I; arg 2; ext J; rw [sum_comm]
  conv_lhs => arg 2; ext I; rw [sum_comm]
  rw [sum_comm]
  conv_lhs => arg 2; ext R; arg 2; ext I; arg 2; ext J; arg 2; ext Q; rw [sum_comm]
  conv_lhs => arg 2; ext R; arg 2; ext I; arg 2; ext J; rw [sum_comm]
  conv_lhs => arg 2; ext R; arg 2; ext I; rw [sum_comm]
  conv_lhs => arg 2; ext R; arg 2; ext I; arg 2; ext U; rw [sum_comm]
theorem xjy (P A D:Finset ℕ)
    (F:Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    xaL P A D F =
    ∑ R ∈ P.powerset,xab P (xal A) R *
    ∑ I ∈ A.powerset,∑ U ∈ P.powerset,xai A I*xai R U *
    (∑ Q ∈ P.powerset,xab P (xal D) Q *
    ∑ J ∈ D.powerset,∑ V ∈ P.powerset,xai D J*xai Q V *
      F R Q I J U V):=by
  unfold xaL
  rw [xnM]
  simp only [mul_sum]
  apply sum_congr rfl
  intro R _
  apply sum_congr rfl
  intro I hI
  apply sum_congr rfl
  intro U _
  apply sum_congr rfl
  intro Q _
  apply sum_congr rfl
  intro J hJ
  apply sum_congr rfl
  intro V _
  rw [xed (mem_powerset.mp hI),
    xed (mem_powerset.mp hJ)]
  unfold xaC
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgV (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (F:Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    xcR P F =
      ∑ A ∈ P.powerset,xab P (fun p => (1/2:ℝ)/p) A *
      ∑ R ∈ P.powerset,xab P (xal A) R *
      ∑ I ∈ A.powerset,∑ U ∈ P.powerset,xai A I*xai R U *
        F A R (I ∪ U) ((A \ I) ∪ (R \ U)):=by
  classical
  rw [xoJ P hP]
  apply sum_congr rfl
  intro A _
  congr 1
  apply sum_congr rfl
  intro R hR
  congr 1
  apply sum_congr rfl
  intro I _
  apply sum_subset (powerset_mono.mpr (mem_powerset.mp hR))
  intro U _ hU
  have hn : ¬ U ⊆ R:=fun h => hU (mem_powerset.mpr h)
  simp only [xai,hn,ite_false,mul_zero,zero_mul]
theorem xeV (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (F:Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ →
      Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    (∑ x:xar P,xaR P x *
      F x.first₁.val (x.site₁.val \ x.first₁.val) x.second₁.val (x.site₁.val \ x.second₁.val)
        x.first₂.val (x.site₂.val \ x.first₂.val) x.second₂.val (x.site₂.val \ x.second₂.val)) =
    ∑ A ∈ P.powerset,xab P (fun p => (1/2:ℝ)/p) A *
    ∑ D ∈ P.powerset,xab P (fun p => (1/2:ℝ)/p) D *
      xaL P A D (fun R Q I J U V =>
        F A R (I ∪ U) ((A \ I) ∪ (R \ U)) D Q (J ∪ V) ((D \ J) ∪ (Q \ V))):=by
  rw [xoF,xgV P hP]
  simp_rw [xgV P hP,xjy]
  simp only [mul_sum]
  apply sum_congr rfl
  intro A _
  conv_lhs => arg 2; ext R; arg 2; ext I; rw [sum_comm]
  conv_lhs => arg 2; ext R; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  apply sum_congr rfl
  intro R _
  apply sum_congr rfl
  intro I _
  apply sum_congr rfl
  intro U _
  apply sum_congr rfl
  intro Q _
  apply sum_congr rfl
  intro J _
  apply sum_congr rfl
  intro V _
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xeU (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (E F:xar P → Prop) :
    xap P (fun x => E x ∨ F x) ≤
      xap P E+xap P F:=by
  classical
  unfold xap
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hm:=xdw P hP x
  by_cases he:E x <;> by_cases hf:F x <;> simp [he,hf]
  all_goals linarith only [hm]
theorem xoD {ι:Type*} [DecidableEq ι]
    (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (I:Finset ι)
    (E N:xar P → Prop) (F:ι → xar P → Prop)
    (hcover : ∀ x,E x → N x ∨ ∃ i ∈ I,F i x) :
    xap P E ≤ xap P N +
      ∑ i ∈ I,xap P (F i):=by
  classical
  unfold xap
  rw [← sum_comm,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hm:=xdw P hP x
  have hsum:0 ≤ ∑ i ∈ I,if F i x then xaR P x else 0:=by
    apply sum_nonneg
    intro i _
    split_ifs <;> first | exact hm | exact le_rfl
  have hn:0 ≤ if N x then xaR P x else 0:=by
    split_ifs <;> first | exact hm | exact le_rfl
  by_cases he:E x
  · simp only [he,ite_true]
    rcases hcover x he with hN | ⟨i,hi,hFi⟩
    · simp only [hN,ite_true]
      linarith only [hsum]
    · have hterm:xaR P x ≤ ∑ j ∈ I,if F j x then xaR P x else 0:=by
        have hh:=single_le_sum (fun j (_hj:j ∈ I) => show 0 ≤ if F j x then xaR P x else 0 by
          split_ifs <;> first | exact hm | exact le_rfl) hi
        simpa only [hFi,ite_true] using hh
      linarith only [hn,hterm]
  · simp only [he,ite_false]
    exact add_nonneg hn hsum
theorem xoE (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (A B C D:xar P → Prop) :
    xap P (fun x => A x ∨ B x ∨ C x ∨ D x) ≤
      xap P A+xap P B +
        xap P C+xap P D:=by
  calc
    _ ≤ xap P A+xap P (fun x => B x ∨ C x ∨ D x):=
      xeU P hP A (fun x => B x ∨ C x ∨ D x)
    _ ≤ xap P A +
        (xap P B+xap P (fun x => C x ∨ D x)):=
      add_le_add le_rfl (xeU P hP B (fun x => C x ∨ D x))
    _ ≤ xap P A +
        (xap P B+(xap P C+xap P D)):=
      add_le_add le_rfl (add_le_add le_rfl (xeU P hP C D))
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
def xbq {P:Finset ℕ} (E:xar P → Prop)
    (Y:ℝ) (site:Bool) (x:xar P):Prop:=
  E x ∧ xdv x Y ∧ xcs x Y site
theorem xnX {B N:ℕ} (hB:1 < B)
    (hcap:4*(B:ℝ) ≤ (2:ℝ)^N*Real.log (xac B))
    (E:xar (xaa B) → Prop) (hE : ∀ x,E x.swap ↔ E x) :
    xap (xaa B) E ≤
      xap (xaa B) (fun x => E x ∧ xbE x) +
        2 * ∑ i ∈ Icc 1 N,
          (xap (xaa B) (xbq E (xad B i) false) +
           xap (xaa B) (xbq E (xad B i) true)):=by
  classical
  let G (i:ℕ) (b:Bool):=xbq E (xad B i) b
  let F (i:ℕ) (x:xar (xaa B)):=
    G i false x ∨ G i true x ∨ G i false x.swap ∨ G i true x.swap
  have hc : ∀ x,E x → (E x ∧ xbE x) ∨ ∃ i ∈ Icc 1 N,F i x:=by
    intro x hx
    by_cases hn:xbE x
    · exact Or.inl ⟨hx,hn⟩
    · obtain ⟨i,hi,hh,ho⟩:=xll hB hcap x hn
      refine Or.inr ⟨i,hi,?_⟩
      have hxs:=(hE x).mpr hx
      have hhs:=(xoB x (xad B i)).mpr hh
      rcases ho with h | h | h | h
      · exact Or.inl ⟨hx,hh,h⟩
      · exact Or.inr (Or.inl ⟨hx,hh,h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hxs,hhs,h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hxs,hhs,h⟩))
  have hcover:=xoD (xaa B) (xam B)
    (Icc 1 N) E (fun x => E x ∧ xbE x) F hc
  have hf (i:ℕ):xap (xaa B) (F i) ≤
      2*(xap (xaa B) (G i false) +
        xap (xaa B) (G i true)):=by
    have hh:=xoE (xaa B) (xam B)
      (G i false) (G i true) (fun x => G i false x.swap) (fun x => G i true x.swap)
    rw [xgT,xgT] at hh
    change xap (xaa B) (F i) ≤ _ at hh
    convert! hh using 1
    ring
  have hsum:=sum_le_sum (fun i (_:i ∈ Icc 1 N) => hf i)
  rw [← mul_sum] at hsum
  exact hcover.trans (add_le_add le_rfl hsum)
theorem xhC {B N:ℕ} (L T:ℕ) (τ C:ℝ) (hB:1 < B)
    (hcap:4*(B:ℝ) ≤ (2:ℝ)^N*Real.log (xac B)) :
    xap (xaa B) (xaN B L T τ C) ≤
      xap (xaa B)
        (fun x => xaN B L T τ C x ∧ xbE x) +
      2 * ∑ i ∈ Icc 1 N,
        (xap (xaa B)
          (xbq (xaN B L T τ C) (xad B i) false) +
         xap (xaa B)
          (xbq (xaN B L T τ C) (xad B i) true)):=
  xnX hB hcap _ (xiy B L T τ C)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
def xbh (B L T:ℕ) (τ C:ℝ) (A D:Finset ℕ):Prop:=
  (∏ p ∈ A,p,∏ p ∈ D,p) ∈ xav B T ∧
  xaf B L τ C A ∧ xaf B L τ C D
def xdr (B L T:ℕ) (τ C Y:ℝ)
    (A R E D Q F:Finset ℕ):Prop:=
  xbh B L T τ C A D ∧
  xaf B L τ C R ∧ xaf B L τ C Q ∧
  (∀ p ∈ symmDiff A E,Real.log p ≤ Y) ∧
  (∀ p ∈ symmDiff D F,Real.log p ≤ Y) ∧
  (∏ p ∈ E,p,∏ p ∈ F,p) ∈ xav B T ∧
  ∃ p ∈ E \ A,Y/2 < Real.log p
open Classical in
theorem xlH {B L T i:ℕ} {τ C:ℝ}
    {A D:Finset ℕ} (hB:0 < B)
    (hA:A ⊆ xaa B) (hD:D ⊆ xaa B) :
    xaL (xaa B) A D (fun R Q I J U V =>
      if xdr B L T τ C (xad B i) A R (I ∪ U) D Q (J ∪ V)
      then 1 else 0) ≤
    if xbh B L T τ C A D then
      xbi B A D (xad B i) C T else 0:=by
  by_cases hg:xbh B L T τ C A D
  · rw [if_pos hg]
    apply le_trans (b:=xeA B L T τ C (xad B i) A D)
      ?_ (xlv hB hA hD)
    unfold xeA
    apply xem (xam B)
    intro I _ J _ R _ Q _ U hU V hV hAR hDQ
    by_cases he:xdr B L T τ C (xad B i) A R (I ∪ U) D Q (J ∪ V)
    · have hn:xez B L T τ C (xad B i) A D R Q I J U V:=
        ⟨hAR,hDQ,hU,hV,he.2.1,he.2.2.1,he.2.2.2.1,
          he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2⟩
      simp only [he,hn,ite_true,le_refl]
    · simp only [he,ite_false]
      split_ifs <;> norm_num
  · have hf (R Q I J U V:Finset ℕ) :
        ¬ xdr B L T τ C (xad B i) A R (I ∪ U) D Q (J ∪ V):=
      fun h => hg h.1
    simp only [xaL,hg,hf,ite_false,mul_zero,sum_const_zero,le_refl]
open Classical in
theorem xlI {B L T i:ℕ} {τ C:ℝ} (hB:0 < B) :
    xap (xaa B)
      (xbq (xaN B L T τ C) (xad B i) false) ≤
    ∑ A ∈ (xaa B).powerset,xab (xaa B) (fun p => (1/2:ℝ)/p) A *
    ∑ D ∈ (xaa B).powerset,xab (xaa B) (fun p => (1/2:ℝ)/p) D *
      (if xbh B L T τ C A D then xbi B A D (xad B i) C T else 0):=by
  let F:=fun A R E (_:Finset ℕ) D Q H (_:Finset ℕ) =>
    if xdr B L T τ C (xad B i) A R E D Q H then (1:ℝ) else 0
  have hu:xap (xaa B)
      (xbq (xaN B L T τ C) (xad B i) false) ≤
      ∑ x:xar (xaa B),xaR (xaa B) x *
        F x.first₁.val (x.site₁.val \ x.first₁.val) x.second₁.val (x.site₁.val \ x.second₁.val)
          x.first₂.val (x.site₂.val \ x.first₂.val) x.second₂.val (x.site₂.val \ x.second₂.val):=by
    apply sum_le_sum
    intro x _
    have hm:=xdw (xaa B) (xam B) x
    by_cases he:xbq (xaN B L T τ C) (xad B i) false x
    · have ht:xdr B L T τ C (xad B i)
          x.first₁.val (x.site₁.val \ x.first₁.val) x.second₁.val
          x.first₂.val (x.site₂.val \ x.first₂.val) x.second₂.val:=by
        refine ⟨⟨he.1.1.1,he.1.1.2.1,he.1.1.2.2.1⟩,
          he.1.1.2.2.2.1,he.1.1.2.2.2.2,?_,?_,he.1.2.1,he.2.2⟩
        · intro p hp
          exact he.2.1 p (mem_union_left _ hp)
        · intro p hp
          exact he.2.1 p (mem_union_right _ hp)
      simp only [he,F,ht,ite_true,mul_one,le_refl]
    · simp only [he,ite_false,F]
      split_ifs <;> simp only [mul_one,mul_zero]
      · exact hm
      · exact le_rfl
  apply hu.trans
  rw [xeV (xaa B) (xam B)]
  apply sum_le_sum
  intro A hA
  apply mul_le_mul_of_nonneg_left
  · apply sum_le_sum
    intro D hD
    exact mul_le_mul_of_nonneg_left
      (xlH hB (mem_powerset.mp hA) (mem_powerset.mp hD))
      (xaE (mem_powerset.mp hD) (fun p hp => by
        have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (xam B p hp).two_le
        exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩))
  · apply xaE (mem_powerset.mp hA)
    intro p hp
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (xam B p hp).two_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def xbN (B L T:ℕ) (τ C:ℝ)
    (F:Finset ℕ → Finset ℕ → ℝ):ℝ:=
  ∑ A ∈ (xaa B).powerset,
    xab (xaa B) (fun p => (1/2:ℝ)/p) A *
  ∑ D ∈ (xaa B).powerset,
    xab (xaa B) (fun p => (1/2:ℝ)/p) D *
    (if xbh B L T τ C A D then F A D else 0)
theorem xdA {B:ℕ} {A:Finset ℕ} (hA:A ⊆ xaa B) :
    0 ≤ xab (xaa B) (fun p => (1/2:ℝ)/p) A:=by
  apply xaE hA
  intro p hp
  have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (xam B p hp).two_le
  exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
open Classical in
theorem xeq {B L T:ℕ} {τ C K:ℝ}
    (hK:0 ≤ K) (F:Finset ℕ → Finset ℕ → ℝ)
    (hF : ∀ A ⊆ xaa B,∀ D ⊆ xaa B,
      xbh B L T τ C A D → F A D ≤ K) :
    xbN B L T τ C F ≤ K *
      ∑ ac ∈ xav B T,
        xah (xaa B) (1/2) ac.1 *
          xah (xaa B) (1/2) ac.2:=by
  rw [xeF]
  simp only [mul_sum]
  unfold xbN
  apply sum_le_sum
  intro A hA
  rw [mul_sum]
  apply sum_le_sum
  intro D hD
  have ha:=xdA (mem_powerset.mp hA)
  have hd:=xdA (mem_powerset.mp hD)
  by_cases hg:xbh B L T τ C A D
  · have hm:=hg.1
    simp only [hg,hm,ite_true]
    calc
      _ ≤ xab (xaa B) (fun p => (1/2:ℝ)/p) A *
          (xab (xaa B) (fun p => (1/2:ℝ)/p) D*K):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hF A (mem_powerset.mp hA) D (mem_powerset.mp hD) hg) hd) ha
      _ = _:=by ring
  · simp only [hg,ite_false,mul_zero]
    split_ifs
    · exact mul_nonneg hK (mul_nonneg ha hd)
    · simp only [mul_zero,le_refl]
open Classical in
theorem xfG (B L T:ℕ) (τ C:ℝ) (S:Finset ℕ)
    (F:ℕ → Finset ℕ → Finset ℕ → ℝ) :
    (∑ i ∈ S,xbN B L T τ C (F i)) =
      xbN B L T τ C (fun A D => ∑ i ∈ S,F i A D):=by
  unfold xbN
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  simp only [← mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  simp only [← mul_sum]
  congr 1
  by_cases hg:xbh B L T τ C A D <;> simp [hg]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
theorem xkM {B Y C:ℝ} (hB:0 < B) (hY:0 < Y) :
    ((1/2:ℝ)^((2/5:ℝ)*Real.log (B/Y) - C))^4 =
      (2:ℝ)^(4*C)*(Y/B)^xaD:=by
  rw [Real.rpow_def_of_pos (by norm_num:(0:ℝ) < 1/2),← Real.exp_nat_mul,
    Real.rpow_def_of_pos (by norm_num:(0:ℝ) < 2),
    Real.rpow_def_of_pos (div_pos hY hB),← Real.exp_add]
  congr 1
  have hhalf:Real.log (1/2:ℝ) = -Real.log 2:=by rw [one_div,Real.log_inv]
  have hlog:Real.log (Y/B) = -Real.log (B/Y):=by
    rw [Real.log_div hY.ne' hB.ne',Real.log_div hB.ne' hY.ne']
    ring
  rw [hhalf,hlog]
  unfold xaD
  ring
theorem xfJ {B Y C x y:ℝ} {a d:ℕ}
    (hB:0 < B) (hY:0 < Y)
    (ha:(2/5:ℝ)*Real.log (B/Y) - C ≤ (a:ℝ))
    (hd:(2/5:ℝ)*Real.log (B/Y) - C ≤ (d:ℝ))
    (hx:0 ≤ x) (hy:0 ≤ y)
    (hxbound:x ≤ (1/2:ℝ)^((2/5:ℝ)*Real.log (B/Y) - C))
    (hybound:y ≤ (1/2:ℝ)^((2/5:ℝ)*Real.log (B/Y) - C)) :
    (1/2:ℝ)^a*(1/2:ℝ)^d*(x*y) ≤
      (2:ℝ)^(4*C)*(Y/B)^xaD:=by
  let q:=(1/2:ℝ)^((2/5:ℝ)*Real.log (B/Y) - C)
  have hq:0 ≤ q:=Real.rpow_nonneg (by norm_num) _
  have hpa:(1/2:ℝ)^a ≤ q:=by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ha
  have hpd:(1/2:ℝ)^d ≤ q:=by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hd
  have h1:=mul_le_mul hpa hpd (by positivity:(0:ℝ) ≤ (1/2:ℝ)^d) hq
  have h2:=mul_le_mul hxbound hybound hy hq
  have hh:=mul_le_mul h1 h2 (mul_nonneg hx hy) (mul_nonneg hq hq)
  calc
    _ ≤ q*q*(q*q):=hh
    _ = q^4:=by ring
    _ = _:=xkM hB hY
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xmu
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) (κ:ℝ) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ (A D:Finset ℕ) (L i:ℕ) (τ C T:ℝ),
      A ⊆ xaa B → D ⊆ xaa B →
      (∏ p ∈ A,p:ℕ) ≤ Real.exp (κ*B) →
      xaf B L τ C A → xaf B L τ C D →
      0 < xad B i →
      Real.log (xac B) ≤ xad B i →
      xad B i ≤ 8*B → 0 < T →
      xbi B A D (xad B i) C T ≤
        K*(2:ℝ)^(4*C)*(xad B i/B)^xaD /
          xad B i:=by
  obtain ⟨K,hK,hbound⟩:=xlJ hFord hM κ
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_gt_atTop 0] with B hb hB
  intro A D L i τ C T hA hD hsize hAr hDr hY hYL hYB hT
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  let Y:=xad B i
  let Q:=xaB B Y
  let k:=(2/5:ℝ)*Real.log ((B:ℝ)/Y) - C
  have ha:k ≤ ((A ∩ Q).card:ℝ):=by
    rw [xcq hA]
    exact hAr.2 i
  have hd:k ≤ ((D ∩ Q).card:ℝ):=by
    rw [xcq hD]
    exact hDr.2 i
  have hparam (S:Finset ℕ) : ∀ p ∈ Q,
      0 ≤ xal S p ∧ xal S p ≤ 1:=
    fun p hp => xcL S (xam B p (Finset.mem_sdiff.mp hp).1).two_le
  have hx:=xcZ Q (xal D) k (hparam D)
  have hy:=xcZ Q (xal A) k (hparam A)
  have hxb:=xdP Q (xal D) k (hparam D)
  have hyb:=xdP Q (xal A) k (hparam A)
  have hfour:=xfJ hB0 hY ha hd hx hy hxb hyb
  have hraw:=hb A D Y C T hA hD hsize hY hYL hYB hT
  have hmul:=mul_le_mul_of_nonneg_right hfour (div_nonneg hK.le hY.le)
  calc
    _ ≤ (1/2:ℝ)^(A ∩ Q).card*(1/2:ℝ)^(D ∩ Q).card *
        (xaV Q (xal D) k *
          xaV Q (xal A) k)*(K/Y):=by
      convert! hraw using 1; ring
    _ ≤ ((2:ℝ)^(4*C)*(Y/B)^xaD)*(K/Y):=hmul
    _ = _:=by ring
theorem xgi
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) (κ:ℝ) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ (A D:Finset ℕ) (L:ℕ) (S:Finset ℕ) (τ C T:ℝ),
      A ⊆ xaa B → D ⊆ xaa B →
      (∏ p ∈ A,p:ℕ) ≤ Real.exp (κ*B) →
      xaf B L τ C A → xaf B L τ C D →
      (∀ i ∈ S,xad B i ≤ 8*B) → 0 < T →
      (∑ i ∈ S,xbi B A D (xad B i) C T) ≤ K*(2:ℝ)^(4*C)/B:=by
  obtain ⟨K,hK,hbound⟩:=xmu hFord hM κ
  let G:=(8:ℝ)^(xaD - 1) *
    ((2:ℝ)^(xaD - 1)/((2:ℝ)^(xaD - 1) - 1))
  have hpow:1 < (2:ℝ)^(xaD - 1):=
    Real.one_lt_rpow (by norm_num) (sub_pos.mpr xea)
  have hG:0 < G:=by dsimp [G]; positivity
  have hlog:Tendsto (fun B:ℕ => Real.log (xac B)) atTop atTop:=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xba)
  refine ⟨K*G,mul_pos hK hG,?_⟩
  filter_upwards [hbound,hlog.eventually_gt_atTop 0,eventually_gt_atTop 0] with B hb hL0 hB
  intro A D L S τ C T hA hD hsize hAr hDr hcap hT
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hY0 (i:ℕ):0 < xad B i:=mul_pos (by positivity) hL0
  have hYL (i:ℕ):Real.log (xac B) ≤ xad B i:=by
    exact le_mul_of_one_le_left hL0.le (one_le_pow₀ (by norm_num:(1:ℝ) ≤ 2))
  have hs:=xhF S hB0 hL0 hcap
  change (∑ i ∈ S,(xad B i/B)^xaD/xad B i) ≤ G/B at hs
  calc
    _ ≤ ∑ i ∈ S,K*(2:ℝ)^(4*C)*(xad B i/B)^xaD/xad B i:=
      sum_le_sum (fun i hi => hb A D L i τ C T hA hD hsize hAr hDr (hY0 i) (hYL i) (hcap i hi) hT)
    _ = (K*(2:ℝ)^(4*C)) *
        ∑ i ∈ S,(xad B i/B)^xaD/xad B i:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ (K*(2:ℝ)^(4*C))*(G/B):=mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xky
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ (L T:ℕ) (τ C:ℝ) (S:Finset ℕ),
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      (∀ i ∈ S,xad B i ≤ 8*B) →
      (∑ i ∈ S,xap (xaa B)
        (xbq (xaN B L T τ C) (xad B i) false)) ≤
      K*(2:ℝ)^(4*C)/(B:ℝ)^2:=by
  obtain ⟨K,hK,hk⟩:=xgi hFord hM (16/5)
  obtain ⟨M,hM0,hm⟩:=xdF hFord hM
  refine ⟨K*M,mul_pos hK hM0,?_⟩
  filter_upwards [hk,hm,xdZ,eventually_gt_atTop 0]
    with B hkb hmb hsize hB
  intro L T τ C S hT hTsize hcap
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hT0:(0:ℝ) < T:=by exact_mod_cast hT
  have hpoint : ∀ A ⊆ xaa B,∀ D ⊆ xaa B,
      xbh B L T τ C A D →
      (∑ i ∈ S,xbi B A D (xad B i) C T) ≤
        K*(2:ℝ)^(4*C)/B:=by
    intro A hA D hD hg
    exact hkb A D L S τ C T hA hD (hsize T _ _ hT hTsize hg.1).1
      hg.2.1 hg.2.2 hcap hT0
  have hmass:(∑ ac ∈ xav B T,
      xah (xaa B) (1/2) ac.1 *
        xah (xaa B) (1/2) ac.2) ≤ M/B:=by
    apply (le_div_iff₀ hB0).mpr
    nlinarith only [hmb T hT hTsize]
  have hkn:0 ≤ K*(2:ℝ)^(4*C)/B:=by positivity
  calc
    _ ≤ ∑ i ∈ S,xbN B L T τ C
        (fun A D => xbi B A D (xad B i) C T):=
      sum_le_sum (fun i _ => xlI hB)
    _ = xbN B L T τ C
        (fun A D => ∑ i ∈ S,xbi B A D (xad B i) C T):=
      xfG B L T τ C S _
    _ ≤ (K*(2:ℝ)^(4*C)/B) *
        ∑ ac ∈ xav B T,
          xah (xaa B) (1/2) ac.1 *
            xah (xaa B) (1/2) ac.2:=
      xeq hkn _ hpoint
    _ ≤ (K*(2:ℝ)^(4*C)/B)*(M/B):=mul_le_mul_of_nonneg_left hmass hkn
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xmC {B:ℕ} {Y T:ℝ} {A D R Q I J U V:Finset ℕ}
    (hA:A ⊆ xaa B) (hD:D ⊆ xaa B)
    (hR:R ⊆ xaa B) (hQ:Q ⊆ xaa B)
    (hAR:Disjoint A R) (hDQ:Disjoint D Q)
    (hI:I ⊆ A) (hJ:J ⊆ D) (hU:U ⊆ R) (hV:V ⊆ Q)
    (hnoA : ∀ p ∈ symmDiff A (I ∪ U),Real.log p ≤ Y)
    (hnoD : ∀ p ∈ symmDiff D (J ∪ V),Real.log p ≤ Y)
    (hlo:T*(∏ p ∈ J ∪ V,p:ℕ) ≤ (∏ p ∈ I ∪ U,p:ℕ))
    (hhi:(∏ p ∈ I ∪ U,p:ℕ) ≤ 2*(T*(∏ p ∈ J ∪ V,p:ℕ)))
    (hadd : ∃ p ∈ (I ∪ U) \ A,Y/2 < Real.log p) :
    xbW Y T
      (∏ p ∈ (I ∩ (A ∩ xas B Y)) ∪ (A ∩ xaB B Y),p:ℕ)
      (∏ p ∈ (J ∩ (D ∩ xas B Y)) ∪ (D ∩ xaB B Y),p:ℕ)
      (U ∩ xas B Y) (V ∩ xas B Y) = 1:=by
  classical
  obtain ⟨hIA,hUhi⟩:=xcB hA hR hAR hI hU hnoA
  obtain ⟨hJD,hVhi⟩:=xcB hD hQ hDQ hJ hV hnoD
  rw [xdQ hA hI hIA,xdQ hD hJ hJD,
    xdx (hU.trans hR) hUhi,xdx (hV.trans hQ) hVhi]
  have hIU:Disjoint I U:=hAR.mono hI hU
  have hJV:Disjoint J V:=hDQ.mono hJ hV
  rw [prod_union hIU,prod_union hJV,Nat.cast_mul,Nat.cast_mul] at hlo hhi
  have hlarge:=xfa (xam B) (hU.trans hR) hadd hI
  exact if_pos ⟨hlo,hhi,hlarge.le⟩
theorem xmq {T a c:ℝ} (hT:0 < T)
    (hlo:T*c ≤ a) (hhi:a ≤ 2*(T*c)) :
    (1/(2*T))*a ≤ c ∧ c ≤ 2*((1/(2*T))*a):=by
  constructor
  · calc
      _ = a/(2*T):=by ring
      _ ≤ c:=(div_le_iff₀ (by positivity)).mpr (by nlinarith only [hhi])
  · calc
      c ≤ a/T:=(le_div_iff₀ hT).mpr (by nlinarith only [hlo])
      _ = _:=by field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem xjB {B L i:ℕ} {τ C T:ℝ} {A D:Finset ℕ}
    (hA:A ⊆ xaa B) (hD:D ⊆ xaa B)
    (E:Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Prop)
    (hE : ∀ I ⊆ A,∀ J ⊆ D,∀ R ⊆ xaa B,∀ Q ⊆ xaa B,
      ∀ U ⊆ R,∀ V ⊆ Q,Disjoint A R → Disjoint D Q → E R Q I J U V →
      xaf B L τ C R ∧ xaf B L τ C Q ∧
      (∀ p ∈ symmDiff A (I ∪ U),Real.log p ≤ xad B i) ∧
      (∀ p ∈ symmDiff D (J ∪ V),Real.log p ≤ xad B i) ∧
      T*(∏ p ∈ J ∪ V,p:ℕ) ≤ (∏ p ∈ I ∪ U,p:ℕ) ∧
      (∏ p ∈ I ∪ U,p:ℕ) ≤ 2*(T*(∏ p ∈ J ∪ V,p:ℕ)) ∧
      ∃ p ∈ (I ∪ U) \ A,xad B i/2 < Real.log p) :
    xaL (xaa B) A D
      (fun R Q I J U V => if E R Q I J U V then 1 else 0) ≤
      xbi B A D (xad B i) C T:=by
  rw [xfQ B A D (xad B i) C T hA hD]
  change xaL _ _ _ _ ≤ xaL _ _ _ _
  apply xem (xam B)
  intro I hI J hJ R hR Q hQ U hU V hV hAR hDQ
  by_cases he:E R Q I J U V
  · obtain ⟨hr,hq,hnA,hnD,hlo,hhi,hadd⟩:=hE I hI J hJ R hR Q hQ U hU V hV hAR hDQ he
    obtain ⟨hi,hu⟩:=xcB hA hR hAR hI hU hnA
    obtain ⟨hj,hv⟩:=xcB hD hQ hDQ hJ hV hnD
    have hi' : I ∩ (A ∩ xaB B (xad B i)) =
        A ∩ xaB B (xad B i):=by
      rw [← inter_assoc,inter_eq_left.mpr hI,hi]
    have hj' : J ∩ (D ∩ xaB B (xad B i)) =
        D ∩ xaB B (xad B i):=by
      rw [← inter_assoc,inter_eq_left.mpr hJ,hj]
    have hr' : (2/5:ℝ)*Real.log ((B:ℝ)/xad B i) - C ≤
        ((R ∩ xaB B (xad B i)).card:ℝ):=by
      rw [xcq hR]
      exact hr.2 i
    have hq' : (2/5:ℝ)*Real.log ((B:ℝ)/xad B i) - C ≤
        ((Q ∩ xaB B (xad B i)).card:ℝ):=by
      rw [xcq hQ]
      exact hq.2 i
    have ht:=xmC hA hD hR hQ hAR hDQ hI hJ hU hV hnA hnD hlo hhi hadd
    simp only [he,hi',hj',hq',hv,hr',hu,and_self,ite_true,ht,le_refl]
  · simp only [he,ite_false]
    split_ifs
    · unfold xbW
      split_ifs <;> norm_num
    · exact le_rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xjz (P A D:Finset ℕ)
    (F:Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    xaL P A D F =
      xaL P D A (fun R Q I J U V => F Q R J I V U):=by
  unfold xaL
  rw [sum_comm]
  conv_lhs => arg 2; ext J; arg 2; ext I; arg 2; ext Q; rw [sum_comm]
  conv_lhs => arg 2; ext J; arg 2; ext I; rw [sum_comm]
  conv_lhs => arg 2; ext J; arg 2; ext I; arg 2; ext R; arg 2; ext Q; rw [sum_comm]
  conv_lhs => arg 2; ext J; arg 2; ext I; arg 2; ext R; rw [sum_comm]
  apply sum_congr rfl
  intro J _
  apply sum_congr rfl
  intro I _
  apply sum_congr rfl
  intro R _
  apply sum_congr rfl
  intro U _
  apply sum_congr rfl
  intro Q _
  apply sum_congr rfl
  intro V _
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
def xdS (B L T:ℕ) (τ C Y:ℝ)
    (A R E D Q F:Finset ℕ):Prop:=
  xbh B L T τ C A D ∧
  xaf B L τ C R ∧ xaf B L τ C Q ∧
  (∀ p ∈ symmDiff A E,Real.log p ≤ Y) ∧
  (∀ p ∈ symmDiff D F,Real.log p ≤ Y) ∧
  (∏ p ∈ E,p,∏ p ∈ F,p) ∈ xav B T ∧
  ∃ p ∈ F \ D,Y/2 < Real.log p
open Classical in
theorem xnp {B L T i:ℕ} {τ C:ℝ}
    {A D:Finset ℕ} (hB:0 < B) (hT:0 < T)
    (hA:A ⊆ xaa B) (hD:D ⊆ xaa B) :
    xaL (xaa B) A D (fun R Q I J U V =>
      if xdS B L T τ C (xad B i) A R (I ∪ U) D Q (J ∪ V)
      then 1 else 0) ≤
    if xbh B L T τ C A D then
      xbi B D A (xad B i) C (1/(2*T)) else 0:=by
  by_cases hg:xbh B L T τ C A D
  · rw [if_pos hg,xjz]
    apply xjB (L:=L) (τ:=τ) hD hA
    intro I _ J _ R _ Q _ U _ V _ _ _ he
    obtain ⟨_,hQreg,hRreg,hnA,hnD,hpair,hadd⟩:=he
    obtain ⟨_,_,hlo,hhi⟩:=(xdK hB).mp hpair
    have hlo' : (T:ℝ)*(∏ p ∈ I ∪ U,p:ℕ) ≤ (∏ p ∈ J ∪ V,p:ℕ):=by
      exact_mod_cast hlo
    have hhi' : (∏ p ∈ J ∪ V,p:ℕ) ≤ 2*((T:ℝ)*(∏ p ∈ I ∪ U,p:ℕ)):=by
      have hh:(∏ p ∈ J ∪ V,p:ℕ) < 2*(T:ℝ)*(∏ p ∈ I ∪ U,p:ℕ):=by
        exact_mod_cast hhi
      nlinarith only [hh]
    have ht0:(0:ℝ) < T:=by exact_mod_cast hT
    obtain ⟨hrlo,hrhi⟩:=xmq ht0 hlo' hhi'
    exact ⟨hRreg,hQreg,hnD,hnA,hrlo,hrhi,hadd⟩
  · have hf (R Q I J U V:Finset ℕ) :
        ¬ xdS B L T τ C (xad B i) A R (I ∪ U) D Q (J ∪ V):=
      fun h => hg h.1
    simp only [xaL,hg,hf,ite_false,mul_zero,sum_const_zero,le_refl]
open Classical in
theorem xnq {B L T i:ℕ} {τ C:ℝ} (hB:0 < B) (hT:0 < T) :
    xap (xaa B)
      (xbq (xaN B L T τ C) (xad B i) true) ≤
    ∑ A ∈ (xaa B).powerset,xab (xaa B) (fun p => (1/2:ℝ)/p) A *
    ∑ D ∈ (xaa B).powerset,xab (xaa B) (fun p => (1/2:ℝ)/p) D *
      (if xbh B L T τ C A D then xbi B D A (xad B i) C (1/(2*T)) else 0):=by
  let F:=fun A R E (_:Finset ℕ) D Q H (_:Finset ℕ) =>
    if xdS B L T τ C (xad B i) A R E D Q H then (1:ℝ) else 0
  have hu:xap (xaa B)
      (xbq (xaN B L T τ C) (xad B i) true) ≤
      ∑ x:xar (xaa B),xaR (xaa B) x *
        F x.first₁.val (x.site₁.val \ x.first₁.val) x.second₁.val (x.site₁.val \ x.second₁.val)
          x.first₂.val (x.site₂.val \ x.first₂.val) x.second₂.val (x.site₂.val \ x.second₂.val):=by
    apply sum_le_sum
    intro x _
    have hm:=xdw (xaa B) (xam B) x
    by_cases he:xbq (xaN B L T τ C) (xad B i) true x
    · have ht:xdS B L T τ C (xad B i)
          x.first₁.val (x.site₁.val \ x.first₁.val) x.second₁.val
          x.first₂.val (x.site₂.val \ x.first₂.val) x.second₂.val:=by
        refine ⟨⟨he.1.1.1,he.1.1.2.1,he.1.1.2.2.1⟩,
          he.1.1.2.2.2.1,he.1.1.2.2.2.2,?_,?_,he.1.2.1,he.2.2⟩
        · intro p hp
          exact he.2.1 p (mem_union_left _ hp)
        · intro p hp
          exact he.2.1 p (mem_union_right _ hp)
      simp only [he,F,ht,ite_true,mul_one,le_refl]
    · simp only [he,ite_false,F]
      split_ifs <;> simp only [mul_one,mul_zero]
      · exact hm
      · exact le_rfl
  apply hu.trans
  rw [xeV (xaa B) (xam B)]
  apply sum_le_sum
  intro A hA
  apply mul_le_mul_of_nonneg_left
  · apply sum_le_sum
    intro D hD
    exact mul_le_mul_of_nonneg_left
      (xnp hB hT (mem_powerset.mp hA) (mem_powerset.mp hD))
      (xaE (mem_powerset.mp hD) (fun p hp => by
        have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (xam B p hp).two_le
        exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩))
  · apply xaE (mem_powerset.mp hA)
    intro p hp
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (xam B p hp).two_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xnr
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ (L T:ℕ) (τ C:ℝ) (S:Finset ℕ),
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      (∀ i ∈ S,xad B i ≤ 8*B) →
      (∑ i ∈ S,xap (xaa B)
        (xbq (xaN B L T τ C) (xad B i) true)) ≤
      K*(2:ℝ)^(4*C)/(B:ℝ)^2:=by
  obtain ⟨K,hK,hk⟩:=xgi hFord hM (16/5)
  obtain ⟨M,hM0,hm⟩:=xdF hFord hM
  refine ⟨K*M,mul_pos hK hM0,?_⟩
  filter_upwards [hk,hm,xdZ,eventually_gt_atTop 0]
    with B hkb hmb hsize hB
  intro L T τ C S hT hTsize hcap
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hT0:(0:ℝ) < T:=by exact_mod_cast hT
  have hpoint : ∀ A ⊆ xaa B,∀ D ⊆ xaa B,
      xbh B L T τ C A D →
      (∑ i ∈ S,xbi B D A (xad B i) C (1/(2*T))) ≤
        K*(2:ℝ)^(4*C)/B:=by
    intro A hA D hD hg
    exact hkb D A L S τ C (1/(2*T)) hD hA (hsize T _ _ hT hTsize hg.1).2
      hg.2.2 hg.2.1 hcap (by positivity)
  have hmass:(∑ ac ∈ xav B T,
      xah (xaa B) (1/2) ac.1 *
        xah (xaa B) (1/2) ac.2) ≤ M/B:=by
    apply (le_div_iff₀ hB0).mpr
    nlinarith only [hmb T hT hTsize]
  have hkn:0 ≤ K*(2:ℝ)^(4*C)/B:=by positivity
  calc
    _ ≤ ∑ i ∈ S,xbN B L T τ C
        (fun A D => xbi B D A (xad B i) C (1/(2*T))):=
      sum_le_sum (fun i _ => xnq hB hT)
    _ = xbN B L T τ C
        (fun A D => ∑ i ∈ S,xbi B D A (xad B i) C (1/(2*T))):=
      xfG B L T τ C S _
    _ ≤ (K*(2:ℝ)^(4*C)/B) *
        ∑ ac ∈ xav B T,
          xah (xaa B) (1/2) ac.1 *
            xah (xaa B) (1/2) ac.2:=
      xeq hkn _ hpoint
    _ ≤ (K*(2:ℝ)^(4*C)/B)*(M/B):=mul_le_mul_of_nonneg_left hmass hkn
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xes {B:ℕ} {A:Finset ℕ} (hB:1 < B)
    (hA:A ⊆ xaa B):xbY (Real.log (xac B)) A = A:=by
  classical
  apply filter_eq_self.mpr
  intro p hp
  have hP0:(0:ℝ) < xac B:=by
    exact_mod_cast pow_pos (Nat.zero_lt_of_lt hB) 1000
  exact Real.log_lt_log hP0 (mem_filter.mp (hA hp)).2
noncomputable def xcI (B:ℕ) (A D:Finset ℕ) (C:ℝ):ℝ:=
  let k:=(2/5:ℝ)*Real.log ((B:ℝ)/Real.log (xac B)) - C
  (1/2:ℝ)^A.card*(1/2:ℝ)^D.card *
    (xaV (xaa B) (xal D) k *
      xaV (xaa B) (xal A) k)
theorem xms {B L:ℕ} {A D:Finset ℕ} {τ C:ℝ}
    (hB:1 < B) (hA:A ⊆ xaa B) (hD:D ⊆ xaa B)
    (hAr:xaf B L τ C A) (hDr:xaf B L τ C D) :
    xcI B A D C ≤ (2:ℝ)^(4*C)*(xay B)^(-xaD):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hY0:0 < Real.log (xac B):=by
    rw [xci]
    exact mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hB))
  let k:=(2/5:ℝ)*Real.log ((B:ℝ)/Real.log (xac B)) - C
  have ha:k ≤ (A.card:ℝ):=by
    have hh:=hAr.2 0
    simp only [xad,pow_zero,one_mul] at hh
    change k ≤ (xbY (Real.log (xac B)) A).card at hh
    rwa [xes hB hA] at hh
  have hd:k ≤ (D.card:ℝ):=by
    have hh:=hDr.2 0
    simp only [xad,pow_zero,one_mul] at hh
    change k ≤ (xbY (Real.log (xac B)) D).card at hh
    rwa [xes hB hD] at hh
  have hparam (S:Finset ℕ) : ∀ p ∈ xaa B,
      0 ≤ xal S p ∧ xal S p ≤ 1:=
    fun p hp => xcL S (xam B p hp).two_le
  have hh:=xfJ hB0 hY0 ha hd
    (xcZ _ _ k (hparam D))
    (xcZ _ _ k (hparam A))
    (xdP _ _ k (hparam D))
    (xdP _ _ k (hparam A))
  have heq:Real.log (xac B)/(B:ℝ) = (xay B)⁻¹:=by
    rw [xci,xay,inv_div]
  rw [heq,← Real.rpow_neg_eq_inv_rpow] at hh
  exact hh
theorem xmt (L:ℕ) (τ C:ℝ) :
    ∀ ε:ℝ,0 < ε → ∀ᶠ B:ℕ in atTop,∀ A D:Finset ℕ,
      A ⊆ xaa B → D ⊆ xaa B →
      xaf B L τ C A → xaf B L τ C D →
      (B:ℝ)*xcI B A D C ≤ ε:=by
  intro ε hε
  have ht:=xhB.const_mul ((2:ℝ)^(4*C))
  simp only [mul_zero] at ht
  filter_upwards [ht.eventually (eventually_le_nhds hε),eventually_gt_atTop 1] with B hb hB
  intro A D hA hD hAr hDr
  have hh:=mul_le_mul_of_nonneg_left (xms hB hA hD hAr hDr)
    (Nat.cast_nonneg B)
  calc
    _ ≤ (2:ℝ)^(4*C)*((B:ℝ)*(xay B)^(-xaD)):=by
      exact hh.trans_eq (by ring)
    _ ≤ ε:=hb
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xli (P:Finset ℕ) (F:Finset ℕ → ℝ) :
    xbO ∅ P F = (1/2:ℝ)^P.card*F ∅:=by
  rw [xew ∅ P (disjoint_empty_left P)]
  simp [xbr,xab]
theorem xlA (P:Finset ℕ) (q:ℕ → ℝ) (k:ℝ) (F:Finset ℕ → ℝ) :
    xca ∅ P q k F = xaV P q k*F ∅:=by
  rw [xeB ∅ P (disjoint_empty_left P)]
  simp [xbr,xab]
noncomputable def xdp (P A D:Finset ℕ) (k:ℝ):ℝ:=
  xbO ∅ A (fun _ => xbO ∅ D (fun _ =>
    xca ∅ P (xal D) k (fun _ =>
      xca ∅ P (xal A) k (fun _ => 1))))
theorem xlx (P A D:Finset ℕ) (k:ℝ) :
    xdp P A D k = (1/2:ℝ)^A.card*(1/2:ℝ)^D.card *
      (xaV P (xal D) k *
        xaV P (xal A) k):=by
  simp only [xdp,xli,xlA,mul_one]
  ring
private theorem ite_sum_zero_aux {ι:Type*} (s:Finset ι) (p:Prop) [Decidable p]
    (f:ι → ℝ):(if p then ∑ i ∈ s,f i else 0) = ∑ i ∈ s,if p then f i else 0:=by
  by_cases hp:p <;> simp [hp]
open Classical in
theorem xly (P A D:Finset ℕ) (k:ℝ) :
    xdp P A D k = xaL P A D (fun R Q I J U V =>
      if I = A ∧ J = D ∧ (k ≤ (Q.card:ℝ) ∧ V = ∅) ∧ (k ≤ (R.card:ℝ) ∧ U = ∅)
      then 1 else 0):=by
  unfold xdp xbO xca xaL
  simp only [empty_union,ite_sum_zero_aux,mul_sum,mul_ite,mul_zero,mul_one]
  apply sum_congr rfl
  intro I hI
  apply sum_congr rfl
  intro J hJ
  apply sum_congr rfl
  intro Q hQ
  apply sum_congr rfl
  intro V hV
  apply sum_congr rfl
  intro R hR
  apply sum_congr rfl
  intro U hU
  rw [inter_eq_left.mpr (mem_powerset.mp hI),inter_eq_left.mpr (mem_powerset.mp hJ),
    inter_eq_left.mpr (mem_powerset.mp hQ),inter_eq_left.mpr (mem_powerset.mp hV),
    inter_eq_left.mpr (mem_powerset.mp hR),inter_eq_left.mpr (mem_powerset.mp hU)]
  simp only [← ite_and]
  split_ifs <;> ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgW {A R I U:Finset ℕ} (hd:Disjoint A R)
    (hU:U ⊆ R) (he:I ∪ U = A):I = A ∧ U = ∅:=by
  have huA:U ⊆ A:=by rw [← he]; exact subset_union_right
  have hu:U = ∅:=eq_empty_iff_forall_notMem.mpr (fun p hp =>
    disjoint_left.mp hd (huA hp) (hU hp))
  exact ⟨by simpa only [hu,union_empty] using he,hu⟩
theorem xgh {B L:ℕ} {τ C:ℝ} {R:Finset ℕ}
    (hB:1 < B) (hR:R ⊆ xaa B) (hr:xaf B L τ C R) :
    (2/5:ℝ)*Real.log ((B:ℝ)/Real.log (xac B)) - C ≤ (R.card:ℝ):=by
  have hh:=hr.2 0
  simp only [xad,pow_zero,one_mul] at hh
  change _ ≤ ((xbY (Real.log (xac B)) R).card:ℝ) at hh
  rwa [xes hB hR] at hh
def xdq (B L T:ℕ) (τ C:ℝ) (A R E D Q F:Finset ℕ):Prop:=
  xbh B L T τ C A D ∧ xaf B L τ C R ∧
    xaf B L τ C Q ∧ E = A ∧ F = D
open Classical in
theorem xlz {B L T:ℕ} {τ C:ℝ}
    {A D:Finset ℕ} (hB:1 < B)
    :
    xaL (xaa B) A D (fun R Q I J U V =>
      if xdq B L T τ C A R (I ∪ U) D Q (J ∪ V) then 1 else 0) ≤
    if xbh B L T τ C A D then xcI B A D C else 0:=by
  by_cases hg:xbh B L T τ C A D
  · rw [if_pos hg]
    let k:=(2/5:ℝ)*Real.log ((B:ℝ)/Real.log (xac B)) - C
    have hn:xcI B A D C = xdp (xaa B) A D k:=
      (xlx _ _ _ _).symm
    rw [hn,xly]
    apply xem (xam B)
    intro I _ J _ R hR Q hQ U hU V hV hAR hDQ
    by_cases he:xdq B L T τ C A R (I ∪ U) D Q (J ∪ V)
    · obtain ⟨hi,hu⟩:=xgW hAR hU he.2.2.2.1
      obtain ⟨hj,hv⟩:=xgW hDQ hV he.2.2.2.2
      have hr:=xgh hB hR he.2.1
      have hq:=xgh hB hQ he.2.2.1
      rw [if_pos he]
      change k ≤ (R.card:ℝ) at hr
      change k ≤ (Q.card:ℝ) at hq
      simp only [hi,hj,hu,hv,hr,hq,and_self,ite_true,le_refl]
    · simp only [he,ite_false]
      split_ifs <;> norm_num
  · have hf (R Q I J U V:Finset ℕ) :
        ¬ xdq B L T τ C A R (I ∪ U) D Q (J ∪ V):=fun h => hg h.1
    simp only [xaL,hg,hf,ite_false,mul_zero,sum_const_zero,le_refl]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem xlC {B L T:ℕ} {τ C:ℝ} (hB:1 < B) :
    xap (xaa B)
      (fun x => xaN B L T τ C x ∧ xbE x) ≤
    xbN B L T τ C (fun A D => xcI B A D C):=by
  let F:=fun A R E (_:Finset ℕ) D Q H (_:Finset ℕ) =>
    if xdq B L T τ C A R E D Q H then (1:ℝ) else 0
  have hu:xap (xaa B)
      (fun x => xaN B L T τ C x ∧ xbE x) ≤
      ∑ x:xar (xaa B),xaR (xaa B) x *
        F x.first₁.val (x.site₁.val \ x.first₁.val) x.second₁.val (x.site₁.val \ x.second₁.val)
          x.first₂.val (x.site₂.val \ x.first₂.val) x.second₂.val (x.site₂.val \ x.second₂.val):=by
    apply sum_le_sum
    intro x _
    have hm:=xdw (xaa B) (xam B) x
    by_cases he:xaN B L T τ C x ∧ xbE x
    · have ht:xdq B L T τ C
          x.first₁.val (x.site₁.val \ x.first₁.val) x.second₁.val
          x.first₂.val (x.site₂.val \ x.first₂.val) x.second₂.val:=
        ⟨⟨he.1.1.1,he.1.1.2.1,he.1.1.2.2.1⟩,
          he.1.1.2.2.2.1,he.1.1.2.2.2.2,
          congrArg Subtype.val he.2.1.symm,congrArg Subtype.val he.2.2.symm⟩
      simp only [he,F,ht,and_self,ite_true,mul_one,le_refl]
    · simp only [he,ite_false,F]
      split_ifs <;> simp only [mul_one,mul_zero]
      · exact hm
      · exact le_rfl
  apply hu.trans
  rw [xeV (xaa B) (xam B)]
  apply sum_le_sum
  intro A hA
  apply mul_le_mul_of_nonneg_left
  · apply sum_le_sum
    intro D hD
    exact mul_le_mul_of_nonneg_left
      (xlz hB)
      (xdA (mem_powerset.mp hD))
  · exact xdA (mem_powerset.mp hA)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xlD
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) :
    ∃ K:ℝ,0 < K ∧ ∀ (L:ℕ) (τ C:ℝ),∀ᶠ B:ℕ in atTop,
      ∀ T:ℕ,0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      xap (xaa B)
        (fun x => xaN B L T τ C x ∧ xbE x) ≤ K/(B:ℝ)^2:=by
  obtain ⟨M,hM0,hm⟩:=xdF hFord hM
  refine ⟨M,hM0,?_⟩
  intro L τ C
  filter_upwards [hm,xmt L τ C 1 (by norm_num),eventually_gt_atTop 1]
    with B hmb hnb hB
  intro T hT hTsize
  have hB0:(0:ℝ) < B:=by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hp : ∀ A ⊆ xaa B,∀ D ⊆ xaa B,
      xbh B L T τ C A D → xcI B A D C ≤ 1/B:=by
    intro A hA D hD hg
    apply (le_div_iff₀ hB0).mpr
    nlinarith only [hnb A D hA hD hg.2.1 hg.2.2]
  have hmass:(∑ ac ∈ xav B T,
      xah (xaa B) (1/2) ac.1 *
        xah (xaa B) (1/2) ac.2) ≤ M/B:=by
    apply (le_div_iff₀ hB0).mpr
    nlinarith only [hmb T hT hTsize]
  calc
    _ ≤ xbN B L T τ C (fun A D => xcI B A D C):=
      xlC hB
    _ ≤ (1/(B:ℝ)) * ∑ ac ∈ xav B T,
        xah (xaa B) (1/2) ac.1 *
          xah (xaa B) (1/2) ac.2:=
      xeq (by positivity) _ hp
    _ ≤ (1/(B:ℝ))*(M/B):=mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xhG
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) :
    ∀ (L:ℕ) (τ C:ℝ),∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ T:ℕ,0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      xap (xaa B) (xaN B L T τ C) ≤
        K/(B:ℝ)^2:=by
  obtain ⟨K₁,hK₁,hf⟩:=xky hFord hM
  obtain ⟨K₂,hK₂,hs⟩:=xnr hFord hM
  obtain ⟨K₀,hK₀,hn⟩:=xlD hFord hM
  intro L τ C
  refine ⟨K₀+2*(K₁+K₂)*(2:ℝ)^(4*C),by positivity,?_⟩
  filter_upwards [hf,hs,hn L τ C,xec.eventually_ge_atTop 1,
    eventually_gt_atTop 1] with B hfb hsb hnb hratio hB
  intro T hT hTsize
  have hB0:(0:ℝ) < B:=by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hlog:0 < Real.log (xac B):=by
    rw [xci]
    exact mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hB))
  have hLB:Real.log (xac B) ≤ (B:ℝ):=by
    have hh:1 ≤ (B:ℝ)/Real.log (xac B):=by
      simpa only [xay,xci] using hratio
    have hh':=(le_div_iff₀ hlog).mp hh
    simpa only [one_mul] using hh'
  obtain ⟨N,_,hcap,hcap'⟩:=xjV hlog
    (show Real.log (xac B) ≤ 4*(B:ℝ) by linarith only [hLB,hB0])
  have hi : ∀ i ∈ Icc 1 N,xad B i ≤ 8*B:=by
    intro i hi
    have hp:(2:ℝ)^i ≤ (2:ℝ)^N:=pow_le_pow_right₀ (by norm_num) (mem_Icc.mp hi).2
    exact (mul_le_mul_of_nonneg_right hp hlog.le).trans (by linarith only [hcap'])
  have hfirst:=hfb L T τ C (Icc 1 N) hT hTsize hi
  have hsecond:=hsb L T τ C (Icc 1 N) hT hTsize hi
  have hno:=hnb T hT hTsize
  calc
    _ ≤ xap (xaa B)
          (fun x => xaN B L T τ C x ∧ xbE x) +
        2 * ∑ i ∈ Icc 1 N,
          (xap (xaa B)
            (xbq (xaN B L T τ C) (xad B i) false) +
           xap (xaa B)
            (xbq (xaN B L T τ C) (xad B i) true)):=
      xhC L T τ C hB hcap
    _ ≤ K₀/(B:ℝ)^2 +
        2*(K₁*(2:ℝ)^(4*C)/(B:ℝ)^2+K₂*(2:ℝ)^(4*C)/(B:ℝ)^2):=by
      rw [sum_add_distrib]
      exact add_le_add hno (mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by norm_num))
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
noncomputable def xda (B L T:ℕ) (τ C:ℝ)
    (S R:Finset ℕ):ℝ:=
  B*xbn (xaa B) S R
    (fun A D => if xcF B L T τ C S R A D then 1 else 0)
open Classical in
theorem xkR (B L T:ℕ) (τ C:ℝ) :
    (∑ S ∈ (xaa B).powerset,
      xab (xaa B) (fun p => 1/(p:ℝ)) S *
    ∑ R ∈ (xaa B).powerset,
      xab (xaa B) (fun p => 1/(p:ℝ)) R *
      (xda B L T τ C S R)^2) =
    (B:ℝ)^2*xap (xaa B) (xaN B L T τ C):=by
  let F:=fun S R A D => if xcF B L T τ C S R A D then (1:ℝ) else 0
  have hp:(∑ x:xar (xaa B),xaR (xaa B) x *
      F x.site₁.val x.site₂.val x.first₁.val x.first₂.val *
      F x.site₁.val x.site₂.val x.second₁.val x.second₂.val) =
      xap (xaa B) (xaN B L T τ C):=by
    apply sum_congr rfl
    intro x _
    unfold F xaN
    by_cases h₁:xcF B L T τ C x.site₁.val x.site₂.val x.first₁.val x.first₂.val <;>
    by_cases h₂:xcF B L T τ C x.site₁.val x.site₂.val x.second₁.val x.second₂.val <;>
      simp only [h₁,h₂,and_self,and_false,false_and,ite_true,ite_false,mul_one,mul_zero]
  rw [← hp,xoG]
  simp only [xda,mul_sum]
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro R _
  dsimp only [F]
  ring
theorem xkQ
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) :
    ∀ (L:ℕ) (τ C:ℝ),∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ T:ℕ,0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      (∑ S ∈ (xaa B).powerset,
        xab (xaa B) (fun p => 1/(p:ℝ)) S *
      ∑ R ∈ (xaa B).powerset,
        xab (xaa B) (fun p => 1/(p:ℝ)) R *
        (xda B L T τ C S R)^2) ≤ K:=by
  intro L τ C
  obtain ⟨K,hK,hb⟩:=xhG hFord hM L τ C
  refine ⟨K,hK,?_⟩
  filter_upwards [hb,eventually_gt_atTop 0] with B hB hB0
  intro T hT hTsize
  rw [xkR]
  have hz:(B:ℝ)^2 ≠ 0:=pow_ne_zero _ (by exact_mod_cast (Nat.ne_of_gt hB0))
  calc
    _ ≤ (B:ℝ)^2*(K/(B:ℝ)^2):=
      mul_le_mul_of_nonneg_left (hB T hT hTsize) (sq_nonneg _)
    _ = K:=by field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgL {P S:Finset ℕ} (hS:S ⊆ P) :
    (∑ A ∈ P.powerset,xai S A) = 1:=by
  have hs:=xgM hS (fun _ => 1)
  simp only [mul_one] at hs
  rw [hs]
  calc
    _ = ∑ A ∈ S.powerset,xab S (fun _ => (1/2:ℝ)) A:=by
      apply sum_congr rfl
      intro A hA
      exact (xed (mem_powerset.mp hA)).symm
    _ = 1:=xcu _ _
theorem xnK {P S T:Finset ℕ} (hS:S ⊆ P) (hT:T ⊆ P) :
    xbn P S T (fun _ _ => 1) = 1:=by
  unfold xbn
  simp only [mul_one,← sum_mul_sum,xgL hS,xgL hT]
theorem xgy (P S T:Finset ℕ) (F G:Finset ℕ → Finset ℕ → ℝ)
    (hFG : ∀ A ⊆ P,∀ D ⊆ P,F A D ≤ G A D) :
    xbn P S T F ≤ xbn P S T G:=by
  apply sum_le_sum
  intro A hA
  apply sum_le_sum
  intro D hD
  exact mul_le_mul_of_nonneg_left (hFG A (mem_powerset.mp hA) D (mem_powerset.mp hD))
    (mul_nonneg (xbS _ _) (xbS _ _))
open Classical in
theorem xkP (B L T:ℕ) (τ C:ℝ) (S R:Finset ℕ) :
    0 ≤ xda B L T τ C S R:=by
  unfold xda xbn
  apply mul_nonneg (Nat.cast_nonneg _)
  apply sum_nonneg
  intro A _
  apply sum_nonneg
  intro D _
  apply mul_nonneg (mul_nonneg (xbS _ _) (xbS _ _))
  dsimp only
  split_ifs <;> norm_num
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xhX {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B):Disjoint A (Nat.primesLE (xac B)):=by
  apply disjoint_left.mpr
  intro p hp hsmall
  have hp0:xac B < p:=by exact_mod_cast (mem_filter.mp (hA hp)).2
  exact (not_lt_of_ge (Nat.mem_primesLE.mp hsmall).1) hp0
theorem xej {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B):xaj B (∏ p ∈ A,p) = A:=by
  have hp : ∀ p ∈ A,p.Prime:=fun p hp => xam B p (hA hp)
  have hn:(∏ p ∈ A,p) ≠ 0:=prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  rw [xei hn,Nat.primeFactors_prod hp,inter_eq_left.mpr hA]
theorem xfz {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B) :
    xag B (∏ p ∈ A,p) = Real.log (xac B)*xcn B A:=by
  have hp : ∀ p ∈ A,p.Prime:=fun p hp => xam B p (hA hp)
  simp only [xag,xaI,xcn,
    xaz,ArithmeticFunction.coe_mk,Nat.primeFactors_prod hp,
    xhX hA,ite_true,xaK,
    xge A hp,xeG A hp]
  ring
open Classical in
theorem xmr {B L:ℕ} {τ C:ℝ} {A:Finset ℕ}
    (hA:A ⊆ xaa B) :
    xax B L τ C (∏ p ∈ A,p) =
      Real.log (xac B)*xbQ B L τ C A:=by
  rw [xax,xej hA]
  by_cases hr:xaf B L τ C A <;>
    simp only [xbQ,hr,ite_true,ite_false,mul_zero]
  exact xfz hA
open Classical in
theorem xgg {B L:ℕ} {τ C:ℝ} {S A:Finset ℕ}
    (hB:1 < B) (hS:S ⊆ xaa B) (hA:A ⊆ S) :
    xax B L τ C (∏ p ∈ A,p)*xbQ B L τ C (S \ A) =
      (B:ℝ)*xai S A *
        (if xaf B L τ C A ∧ xaf B L τ C (S \ A) then 1 else 0):=by
  rw [xmr (hA.trans hS)]
  have he:=xkm hA (Real.log (xac B)) (xay B)
    (xcH hB).le
  have he' : (Real.log (xac B)*xcn B A) *
      xcn B (S \ A) = (B:ℝ)*xai S A:=by
    unfold xcn xai
    rw [if_pos hA,← Real.sqrt_eq_rpow]
    calc
      _ = Real.log (xac B)*xay B*(1/2:ℝ)^S.card:=by
        convert! he using 1; ring
      _ = _:=by rw [mul_comm (Real.log _) _,xcW hB]
  by_cases ha:xaf B L τ C A <;>
    by_cases hr:xaf B L τ C (S \ A)
  all_goals simp only [xbQ,ha,hr,and_self,and_false,false_and,
    ite_true,ite_false,mul_zero,zero_mul,mul_one]
  exact he'
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xdc {B n:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B) :
    (∏ p ∈ A,p) ∣ n ↔ A ⊆ xaj B n:=by
  rw [primeProduct_dvd_iff A (fun p hp => xam B p (hA hp))]
  constructor
  · intro h p hp
    exact mem_filter.mpr ⟨hA hp,h p hp⟩
  · intro h p hp
    exact (mem_filter.mp (h hp)).2
theorem xfy {B n:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B) (ha:(∏ p ∈ A,p) ∣ n)
    (hno : ∀ p ∈ xaa B,¬ p^2 ∣ n) :
    xaj B (n/(∏ p ∈ A,p)) = xaj B n \ A:=by
  have he:(∏ p ∈ A,p)*(n/(∏ p ∈ A,p)) = n:=Nat.mul_div_cancel' ha
  have hpos:(∏ p ∈ A,p) ≠ 0:=prod_ne_zero_iff.mpr
    (fun p hp => (xam B p (hA hp)).ne_zero)
  have hf:(∏ p ∈ A,p).primeFactors = A:=
    Nat.primeFactors_prod (fun p hp => xam B p (hA hp))
  ext p
  constructor
  · intro hp
    obtain ⟨hpP,hpq⟩:=mem_filter.mp hp
    have hpn:p ∣ n:=by rw [← he]; exact dvd_mul_of_dvd_right hpq _
    refine Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨hpP,hpn⟩,?_⟩
    intro hpA
    have hpa:p ∣ ∏ p ∈ A,p:=dvd_prod_of_mem id hpA
    have hsq:p^2 ∣ n:=by
      rw [pow_two,← he]
      exact Nat.mul_dvd_mul hpa hpq
    exact hno p hpP hsq
  · intro hp
    obtain ⟨hpn,hpA⟩:=Finset.mem_sdiff.mp hp
    obtain ⟨hpP,hpn⟩:=mem_filter.mp hpn
    have hprime:=xam B p hpP
    have hpa : ¬ p ∣ ∏ p ∈ A,p:=by
      intro h
      have hm:=hprime.mem_primeFactors h hpos
      rw [hf] at hm
      exact hpA hm
    refine mem_filter.mpr ⟨hpP,?_⟩
    rw [← he] at hpn
    exact (hprime.dvd_mul.mp hpn).resolve_left hpa
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
noncomputable def xbw (B L:ℕ) (τ C:ℝ)
    (w:ℕ → ℕ → ℝ) (S R:Finset ℕ):ℝ:=
  B*xbn (xaa B) S R (fun A D =>
    if xaf B L τ C A ∧ xaf B L τ C D ∧
      xaf B L τ C (S \ A) ∧ xaf B L τ C (R \ D)
    then w (∏ p ∈ A,p) (∏ p ∈ D,p) else 0)
open Classical in
theorem xet (B L:ℕ) (τ C:ℝ)
    (w:ℕ → ℕ → ℝ) (hw : ∀ a c,0 ≤ w a c) (S R:Finset ℕ) :
    0 ≤ xbw B L τ C w S R:=by
  unfold xbw xbn
  apply mul_nonneg (Nat.cast_nonneg _)
  apply sum_nonneg
  intro A _
  apply sum_nonneg
  intro D _
  apply mul_nonneg (mul_nonneg (xbS _ _) (xbS _ _))
  dsimp only
  split_ifs
  · exact hw _ _
  · exact le_rfl
open Classical in
theorem xkT (B L T:ℕ) (τ C:ℝ)
    (w:ℕ → ℕ → ℝ) (hw : ∀ a c,w a c ≤ 1)
    (hsupp : ∀ a c,(a,c) ∉ xav B T → w a c = 0)
    (S R:Finset ℕ) :
    xbw B L τ C w S R ≤ xda B L T τ C S R:=by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg B)
  apply xgy
  intro A _ D _
  unfold xcF
  by_cases hr:xaf B L τ C A ∧ xaf B L τ C D ∧
      xaf B L τ C (S \ A) ∧ xaf B L τ C (R \ D)
  · by_cases hp:(∏ p ∈ A,p,∏ p ∈ D,p) ∈ xav B T
    · simp only [hr,hp,true_and,ite_true]
      exact hw _ _
    · simp only [hr,hp,false_and,and_self,ite_true,ite_false,hsupp _ _ hp,le_refl]
  · simp only [hr,and_false,ite_false,le_refl]
theorem xoR
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) :
    ∀ (L:ℕ) (τ C:ℝ),∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ (T:ℕ) (w:ℕ → ℕ → ℝ),0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      (∀ a c,0 ≤ w a c ∧ w a c ≤ 1) →
      (∀ a c,(a,c) ∉ xav B T → w a c = 0) →
      (∑ S ∈ (xaa B).powerset,
        xab (xaa B) (fun p => 1/(p:ℝ)) S *
      ∑ R ∈ (xaa B).powerset,
        xab (xaa B) (fun p => 1/(p:ℝ)) R *
        (xbw B L τ C w S R)^2) ≤ K:=by
  intro L τ C
  obtain ⟨K,hK,hb⟩:=xkQ hFord hM L τ C
  refine ⟨K,hK,?_⟩
  filter_upwards [hb] with B hB
  intro T w hT hTsize hw hsupp
  apply le_trans _ (hB T hT hTsize)
  apply sum_le_sum
  intro S hS
  have hnonneg (A:Finset ℕ) (hA:A ⊆ xaa B) :
      0 ≤ xab (xaa B) (fun p => 1/(p:ℝ)) A:=by
    apply xaE hA
    intro p hp
    have hp1:(1:ℝ) ≤ p:=by exact_mod_cast (xam B p hp).one_le
    have hp0:(0:ℝ) < p:=by exact_mod_cast (xam B p hp).pos
    exact ⟨by positivity,(div_le_one hp0).mpr hp1⟩
  apply mul_le_mul_of_nonneg_left _ (hnonneg S (mem_powerset.mp hS))
  apply sum_le_sum
  intro R hR
  apply mul_le_mul_of_nonneg_left _ (hnonneg R (mem_powerset.mp hR))
  have hx:=xet B L τ C w (fun a c => (hw a c).1) S R
  have hy:=xkP B L T τ C S R
  exact (sq_le_sq₀ hx hy).mpr
    (xkT B L T τ C w (fun a c => (hw a c).2) hsupp S R)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def xcf (B L:ℕ) (τ C:ℝ)
    (w:ℕ → ℕ → ℝ) (n:ℕ):ℝ:=
  (1/(B:ℝ)) * ∑ A ∈ (xaa B).powerset,∑ D ∈ (xaa B).powerset,
    if (∏ p ∈ A,p) ∣ n ∧ (∏ p ∈ D,p) ∣ n+1 then
      (xax B L τ C (∏ p ∈ A,p) *
        xbQ B L τ C (xaj B (n/(∏ p ∈ A,p)))) *
      (xax B L τ C (∏ p ∈ D,p) *
        xbQ B L τ C (xaj B ((n+1)/(∏ p ∈ D,p)))) *
      w (∏ p ∈ A,p) (∏ p ∈ D,p) else 0
open Classical in
theorem xhJ {B L n:ℕ} {τ C:ℝ}
    (hB:1 < B) (w:ℕ → ℕ → ℝ)
    (hno₁ : ∀ p ∈ xaa B,¬ p^2 ∣ n)
    (hno₂ : ∀ p ∈ xaa B,¬ p^2 ∣ n+1) :
    xcf B L τ C w n =
      xbw B L τ C w
        (xaj B n) (xaj B (n+1)):=by
  have hB0:(B:ℝ) ≠ 0:=by exact_mod_cast (by omega:B ≠ 0)
  have hS:xaj B n ⊆ xaa B:=filter_subset _ _
  have hR:xaj B (n+1) ⊆ xaa B:=filter_subset _ _
  unfold xcf xbw xbn
  simp only [mul_sum]
  apply sum_congr rfl
  intro A hA
  apply sum_congr rfl
  intro D hD
  have hAP:=mem_powerset.mp hA
  have hDP:=mem_powerset.mp hD
  by_cases hd:(∏ p ∈ A,p) ∣ n ∧ (∏ p ∈ D,p) ∣ n+1
  · rw [if_pos hd,
      xfy hAP hd.1 hno₁,xfy hDP hd.2 hno₂]
    have hAS:=(xdc hAP).mp hd.1
    have hDR:=(xdc hDP).mp hd.2
    rw [xgg hB hS hAS,xgg hB hR hDR]
    by_cases h₁:xaf B L τ C A <;>
    by_cases h₂:xaf B L τ C D <;>
    by_cases h₃:xaf B L τ C (xaj B n \ A) <;>
    by_cases h₄:xaf B L τ C (xaj B (n+1) \ D)
    all_goals simp only [h₁,h₂,h₃,h₄,and_self,and_false,and_true,
      ite_true,ite_false,mul_zero,zero_mul,mul_one]
    field_simp
  · rw [if_neg hd,mul_zero]
    by_cases ha:A ⊆ xaj B n
    · have hdn : ¬ D ⊆ xaj B (n+1):=fun hh =>
        hd ⟨(xdc hAP).mpr ha,(xdc hDP).mpr hh⟩
      simp only [xai,hdn,ite_false,mul_zero,zero_mul]
    · simp only [xai,ha,ite_false,mul_zero,zero_mul]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xji {B n:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B) (ha:(∏ p ∈ A,p) ∣ n) :
    A ∪ xaj B (n/(∏ p ∈ A,p)) = xaj B n:=by
  have he:(∏ p ∈ A,p)*(n/(∏ p ∈ A,p)) = n:=Nat.mul_div_cancel' ha
  ext p
  constructor
  · intro hp
    rcases mem_union.mp hp with hp | hp
    · exact (xdc hA).mp ha hp
    · obtain ⟨hpP,hpq⟩:=mem_filter.mp hp
      exact mem_filter.mpr ⟨hpP,by rw [← he]; exact dvd_mul_of_dvd_right hpq _⟩
  · intro hp
    obtain ⟨hpP,hpn⟩:=mem_filter.mp hp
    have hprime:=xam B p hpP
    rw [← he] at hpn
    rcases hprime.dvd_mul.mp hpn with hpa | hpq
    · have hm:p ∈ xaj B (∏ p ∈ A,p):=mem_filter.mpr ⟨hpP,hpa⟩
      rw [xej hA] at hm
      exact mem_union_left _ hm
    · exact mem_union_right _ (mem_filter.mpr ⟨hpP,hpq⟩)
theorem xjq {B:ℕ} {A:Finset ℕ}
    (hB:1 < B) (hA:A ⊆ xaa B) (Q:Finset ℕ) :
    xag B (∏ p ∈ A,p)*xcn B Q =
      (B:ℝ)*(1/2:ℝ)^(A.card+Q.card):=by
  rw [xfz hA]
  unfold xcn
  rw [← Real.sqrt_eq_rpow,pow_add]
  calc
    _ = (Real.log (xac B) *
        (Real.sqrt (xay B)*Real.sqrt (xay B))) *
        ((1/2:ℝ)^A.card*(1/2:ℝ)^Q.card):=by ring
    _ = _:=by
      rw [Real.mul_self_sqrt (xcH hB).le,
        mul_comm (Real.log _) _,xcW hB]
open Classical in
theorem xhO {B L n:ℕ} {τ C:ℝ} {A:Finset ℕ}
    (hB:1 < B) (hA:A ⊆ xaa B) (ha:(∏ p ∈ A,p) ∣ n) :
    xax B L τ C (∏ p ∈ A,p) *
      xbQ B L τ C (xaj B (n/(∏ p ∈ A,p))) ≤
      (B:ℝ)*(1/2:ℝ)^(xaj B n).card:=by
  let Q:=xaj B (n/(∏ p ∈ A,p))
  have hcard:(xaj B n).card ≤ A.card+Q.card:=by
    rw [← xji hA ha]
    exact card_union_le _ _
  have hpow:(1/2:ℝ)^(A.card+Q.card) ≤ (1/2:ℝ)^(xaj B n).card:=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
  have hn:(0:ℝ) ≤ B:=Nat.cast_nonneg _
  rw [xax,xej hA]
  unfold xbQ
  split_ifs
  · exact (xjq hB hA Q).le.trans (mul_le_mul_of_nonneg_left hpow hn)
  all_goals simp only [mul_zero,zero_mul]
  all_goals positivity
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def xdi (B L:ℕ) (τ C:ℝ) (n:ℕ):ℝ:=
  ∑ A ∈ (xaa B).powerset,
    if (∏ p ∈ A,p) ∣ n then
      xax B L τ C (∏ p ∈ A,p) *
        xbQ B L τ C (xaj B (n/(∏ p ∈ A,p)))
    else 0
open Classical in
theorem xfm (B L n:ℕ) (τ C:ℝ) :
    0 ≤ xdi B L τ C n:=by
  apply sum_nonneg
  intro A _
  split_ifs
  · exact mul_nonneg (xde ..) (xdt ..)
  · exact le_rfl
open Classical in
theorem xfl {B L n:ℕ} (τ C:ℝ) (hB:1 < B) :
    xdi B L τ C n ≤ B:=by
  let S:=xaj B n
  have hS:S ⊆ xaa B:=filter_subset _ _
  have hf:(xaa B).powerset.filter (fun A => A ⊆ S) = S.powerset:=by
    ext A
    simp only [mem_filter,mem_powerset]
    exact and_iff_right_of_imp (fun h => h.trans hS)
  calc
    _ ≤ ∑ A ∈ (xaa B).powerset,
        if A ⊆ S then (B:ℝ)*(1/2:ℝ)^S.card else 0:=by
      apply sum_le_sum
      intro A hA
      have hAP:=mem_powerset.mp hA
      have he:A ⊆ S ↔ (∏ p ∈ A,p) ∣ n:=(xdc hAP).symm
      simp only [he]
      split_ifs with ha
      · exact xhO hB hAP ha
      · exact le_rfl
    _ = (2:ℝ)^S.card*((B:ℝ)*(1/2:ℝ)^S.card):=by
      rw [← sum_filter,hf]
      simp
    _ = B:=by
      calc
        _ = (B:ℝ)*((2:ℝ)*(1/2))^S.card:=by rw [mul_pow]; ring
        _ = _:=by norm_num
open Classical in
theorem xhL (B L n:ℕ) (τ C:ℝ)
    (w:ℕ → ℕ → ℝ) (hw : ∀ a c,0 ≤ w a c) :
    0 ≤ xcf B L τ C w n:=by
  unfold xcf
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro A _
  apply sum_nonneg
  intro D _
  split_ifs
  · exact mul_nonneg (mul_nonneg
      (mul_nonneg (xde ..) (xdt ..))
      (mul_nonneg (xde ..) (xdt ..))) (hw _ _)
  · exact le_rfl
open Classical in
theorem xhK {B L n:ℕ} (τ C:ℝ)
    (hB:1 < B) (w:ℕ → ℕ → ℝ) (hw : ∀ a c,w a c ≤ 1) :
    xcf B L τ C w n ≤ B:=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hs:=xfm B L n τ C
  have ht:=xfm B L (n+1) τ C
  calc
    _ ≤ (1/(B:ℝ))*(xdi B L τ C n *
        xdi B L τ C (n+1)):=by
      unfold xcf xdi
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [sum_mul]
      simp only [mul_sum]
      apply sum_le_sum
      intro A _
      apply sum_le_sum
      intro D _
      split_ifs
      · exact mul_le_of_le_one_right (mul_nonneg
          (mul_nonneg (xde ..) (xdt ..))
          (mul_nonneg (xde ..) (xdt ..)))
          (hw _ _)
      all_goals simp_all only [and_self,and_true,and_false,mul_zero,zero_mul,not_true_eq_false,le_refl]
    _ ≤ (1/(B:ℝ))*((B:ℝ)*B):=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (xfl τ C hB) (xfl τ C hB)
          ht hB0.le) (by positivity)
    _ = B:=by field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xaF (B:ℕ):ℕ:=
  (∏ p ∈ xaa B,p)^2
theorem xfn (B:ℕ):0 < xaF B:=by
  unfold xaF
  exact pow_pos (prod_pos (fun p hp => (xam B p hp).pos)) _
instance (B:ℕ):NeZero (xaF B):=
  ⟨(xfn B).ne'⟩
theorem xhV {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B):(∏ p ∈ A,p) ∣ xaF B:=by
  exact (prod_dvd_prod_of_subset A (xaa B) id hA).trans (dvd_pow_self _ (by omega))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xlM {d q:ℕ} [NeZero d] (hq:0 < q)
    (hd:d ∣ q) (F:ZMod d → ℝ) :
    (∑ n ∈ range q,F n)/(q:ℝ) = (∑ a:ZMod d,F a)/(d:ℝ):=by
  obtain ⟨k,hk⟩:=hd
  have he:q = k*d:=hk.trans (Nat.mul_comm _ _)
  have hd0:(d:ℝ) ≠ 0:=by exact_mod_cast (NeZero.ne d)
  have hk0:(k:ℝ) ≠ 0:=by
    have:k ≠ 0:=by intro h; simp [h] at he; omega
    exact_mod_cast this
  have hs:=xfR (fun a => (F a:ℂ)) k 0
  simp only [add_zero,sum_range_zero,add_zero] at hs
  have hs' : (∑ n ∈ range (k*d),F n) = (k:ℝ) * ∑ n ∈ range d,F n:=by
    exact_mod_cast hs
  have hf:=xdu (fun a => (F a:ℂ))
  have hf' : (∑ a:ZMod d,F a) = ∑ n ∈ range d,F n:=by exact_mod_cast hf
  rw [he,hs',hf',Nat.cast_mul]
  field_simp
theorem xgo {d q:ℕ} [NeZero d] [NeZero q]
    (hd:d ∣ q) (F:ZMod d → ℝ) :
    (∑ a:ZMod q,F (a.val:ZMod d))/(q:ℝ) =
      (∑ a:ZMod d,F a)/(d:ℝ):=by
  have hs:=xdu (fun a:ZMod q => (F (a.val:ZMod d):ℂ))
  have hs' : (∑ a:ZMod q,F (a.val:ZMod d)) = ∑ n ∈ range q,F n:=by
    have hn (n:ℕ) (hn:n ∈ range q):(n:ZMod q).val = n:=
      ZMod.val_natCast_of_lt (mem_range.mp hn)
    have hr:(∑ n ∈ range q,F ((n:ZMod q).val:ZMod d)) =
        ∑ n ∈ range q,F n:=sum_congr rfl (fun n hn' => by rw [hn n hn'])
    exact (by exact_mod_cast hs:(∑ a:ZMod q,F (a.val:ZMod d)) =
      ∑ n ∈ range q,F ((n:ZMod q).val:ZMod d)).trans hr
  rw [hs']
  exact xlM (NeZero.pos q) hd F
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
def xcE (B n:ℕ):Prop:=
  ∃ p ∈ xaa B,p^2 ∣ n ∨ p^2 ∣ n+1
theorem xhW {B p:ℕ} (hp:p ∈ xaa B) :
    p^2 ∣ xaF B:=by
  unfold xaF
  exact pow_dvd_pow_of_dvd (dvd_prod_of_mem id hp) 2
open Classical in
theorem xgp {B p:ℕ} (hp:p ∈ xaa B) (k:ℕ) :
    (∑ a:ZMod (xaF B),
      if p^2 ∣ a.val+k then (1:ℝ) else 0)/(xaF B:ℝ) =
        1/(p:ℝ)^2:=by
  let:NeZero (p^2):=⟨pow_ne_zero _ (xam B p hp).ne_zero⟩
  have h:=xgo (xhW hp)
    (fun r:ZMod (p^2) => if r = -(k:ZMod (p^2)) then (1:ℝ) else 0)
  have he (n:ℕ) :
      (if (n:ZMod (p^2)) = -(k:ZMod (p^2)) then (1:ℝ) else 0) =
        if p^2 ∣ n+k then 1 else 0:=by
    congr 1
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add,add_eq_zero_iff_eq_neg]
  simp only [he,sum_ite_eq',mem_univ,ite_true,Nat.cast_pow] at h
  exact h
open Classical in
theorem xnY (B n:ℕ) :
    (if xcE B n then (1:ℝ) else 0) ≤
      ∑ p ∈ xaa B,
        ((if p^2 ∣ n then (1:ℝ) else 0)+(if p^2 ∣ n+1 then (1:ℝ) else 0)):=by
  have hn (p:ℕ):0 ≤ (if p^2 ∣ n then (1:ℝ) else 0) +
      (if p^2 ∣ n+1 then (1:ℝ) else 0):=by positivity
  by_cases h:xcE B n
  · rw [if_pos h]
    obtain ⟨p,hp,hd⟩:=h
    have ht:(1:ℝ) ≤ (if p^2 ∣ n then (1:ℝ) else 0) +
        (if p^2 ∣ n+1 then (1:ℝ) else 0):=by
      rcases hd with hd | hd <;> simp only [hd,ite_true] <;> split_ifs <;> norm_num
    exact ht.trans (single_le_sum (fun p _ => hn p) hp)
  · rw [if_neg h]
    exact sum_nonneg (fun p _ => hn p)
open Classical in
theorem xmA (B:ℕ) :
    (∑ a:ZMod (xaF B),
      if xcE B a.val then (1:ℝ) else 0)/(xaF B:ℝ) ≤
        2 * ∑ p ∈ xaa B,1/(p:ℝ)^2:=by
  calc
    _ ≤ (∑ a:ZMod (xaF B),∑ p ∈ xaa B,
        ((if p^2 ∣ a.val then (1:ℝ) else 0) +
          (if p^2 ∣ a.val+1 then (1:ℝ) else 0)))/(xaF B:ℝ):=
      div_le_div_of_nonneg_right (sum_le_sum (fun a _ => xnY B a.val))
        (Nat.cast_nonneg _)
    _ = _:=by
      rw [sum_comm,sum_div]
      simp_rw [sum_add_distrib,add_div]
      have h0 (p:ℕ) (hp:p ∈ xaa B):=xgp hp 0
      simp only [add_zero] at h0
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [h0 p hp,xgp hp 1]
      ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xjU {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι → ℕ) [∀ i,NeZero (m i)]
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (F:(∀ i,ZMod (m i)) → ℝ) :
    (∑ n ∈ range (∏ i,m i),F (fun i => (n:ZMod (m i))))/(∏ i,(m i:ℝ)) =
      ∑ x,xat (fun i (_:ZMod (m i)) => 1/(m i:ℝ)) x*F x:=by
  classical
  let:NeZero (∏ i,m i):=⟨prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (m i))⟩
  let e:=ZMod.prodEquivPi m hcop
  have heval (n:ℕ):e (n:ZMod (∏ i,m i)) = (n : ∀ i,ZMod (m i)):=map_natCast e n
  have hr:=xdu (fun a:ZMod (∏ i,m i) => (F (e a):ℂ))
  simp only [heval] at hr
  have hr' : (∑ a:ZMod (∏ i,m i),F (e a)) =
      ∑ n ∈ range (∏ i,m i),F (fun i => (n:ZMod (m i))):=by exact_mod_cast hr
  have hs:(∑ a:ZMod (∏ i,m i),F (e a)) = ∑ x,F x:=
    e.toEquiv.sum_comp F
  rw [← hr',hs,sum_div]
  apply sum_congr rfl
  intro x _
  simp only [xat,prod_div_distrib,prod_const_one]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbb {p:ℕ} (r:ZMod p):Bool × Bool:=
  (decide (r = 0),decide (r = -1))
noncomputable def xbg (q:ℝ) (v:Bool × Bool):ℝ:=
  if v.1 then (if v.2 then 0 else q) else (if v.2 then q else 1 - 2*q)
noncomputable def xbZ (q:ℝ) (v:Bool × Bool):ℝ:=
  xaG q v.1*xaG q v.2
open Classical in
theorem xjF {p:ℕ} (hp:p.Prime) (v:Bool × Bool) :
    let:NeZero p:=⟨hp.ne_zero⟩
    (∑ r:ZMod p,if xbb r = v then (1/(p:ℝ)) else 0) =
      xbg (1/(p:ℝ)) v:=by
  let:NeZero p:=⟨hp.ne_zero⟩
  have hp0:(p:ℝ) ≠ 0:=by exact_mod_cast hp.ne_zero
  have hne:(0:ZMod p) ≠ -1:=by
    intro h
    have:(1:ZMod p) = 0:=by simpa using congrArg Neg.neg h.symm
    exact hp.ne_one (ZMod.one_eq_zero_iff.mp this)
  rcases v with ⟨b,c⟩
  cases b <;> cases c
  · have he (r:ZMod p) :
        (if xbb r = (false,false) then (1/(p:ℝ)) else 0) =
          (1/(p:ℝ)) - (if r = 0 then (1/(p:ℝ)) else 0) -
            (if r = -1 then (1/(p:ℝ)) else 0):=by
      by_cases h0:r = 0 <;> by_cases h1:r = -1
      · exact False.elim (hne (h0.symm.trans h1))
      all_goals simp [xbb,h0,h1,hne,Ne.symm hne]
    simp_rw [he]
    simp only [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
      sum_ite_eq',mem_univ,ite_true,xbg,Bool.false_eq_true,ite_false]
    field_simp
    ring
  · have he (r:ZMod p) :
        (if xbb r = (false,true) then (1/(p:ℝ)) else 0) =
          if r = -1 then (1/(p:ℝ)) else 0:=by
      by_cases h0:r = 0 <;> by_cases h1:r = -1
      · exact False.elim (hne (h0.symm.trans h1))
      all_goals simp [xbb,h0,h1,hne,Ne.symm hne]
    simp_rw [he]
    simp [xbg]
  · have he (r:ZMod p) :
        (if xbb r = (true,false) then (1/(p:ℝ)) else 0) =
          if r = 0 then (1/(p:ℝ)) else 0:=by
      by_cases h0:r = 0 <;> by_cases h1:r = -1
      · exact False.elim (hne (h0.symm.trans h1))
      all_goals simp [xbb,h0,h1,hne,Ne.symm hne]
    simp_rw [he]
    simp [xbg]
  · have he (r:ZMod p) :
        (if xbb r = (true,true) then (1/(p:ℝ)) else 0) = 0:=by
      by_cases h0:r = 0 <;> by_cases h1:r = -1
      · exact False.elim (hne (h0.symm.trans h1))
      all_goals simp [xbb,h0,h1,hne,Ne.symm hne]
    simp_rw [he]
    simp [xbg]
theorem xjD {q:ℝ} (hq:0 ≤ q) (h2:2*q ≤ 1)
    (v:Bool × Bool):0 ≤ xbg q v:=by
  rcases v with ⟨b,c⟩
  cases b <;> cases c <;> simp only [xbg,Bool.false_eq_true,
    ite_false,ite_true] <;> linarith
theorem xjE (q:ℝ) : ∑ v,xbg q v = 1:=by
  simp [Fintype.sum_prod_type,xbg]
  ring
theorem xkS (q:ℝ) : ∑ v,xbZ q v = 1:=by
  simp [Fintype.sum_prod_type,xbZ,xaG]
  ring
theorem xjC (q:ℝ) :
    (∑ v,|xbg q v - xbZ q v|) = 4*q^2:=by
  have hneg:1 - 2*q - (1-q)*(1-q) = -q^2:=by ring
  have hpos:q - (1-q)*q = q^2:=by ring
  have hpos' : q - q*(1-q) = q^2:=by ring
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,xbg,
    xbZ,xaG,Bool.false_eq_true,ite_false,ite_true,
    zero_sub,abs_neg,hneg,hpos,hpos',abs_of_nonneg (sq_nonneg q)]
  simp only [← pow_two,abs_of_nonneg (sq_nonneg q)]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xjG (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (F:(P → Bool × Bool) → ℝ) :
    (∑ n ∈ range (∏ p ∈ P,p),F (fun p => xbb (n:ZMod p.val))) /
        (∏ p ∈ P,(p:ℝ)) =
      ∑ x,xat (fun (p:P) => xbg (1/(p.val:ℝ))) x*F x:=by
  classical
  let : ∀ p:P,NeZero p.val:=fun p => ⟨(hP p.val p.property).ne_zero⟩
  have hcop:Pairwise (fun p q:P => p.val.Coprime q.val):=by
    intro p q hpq
    exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  have hc:=xjU (fun p:P => p.val) hcop
    (fun x => F (fun p => xbb (x p)))
  have hl (p:P):xcz (fun (_:ZMod p.val) => 1/(p.val:ℝ))
      xbb = xbg (1/(p.val:ℝ)):=by
    funext v
    simpa only [xcz] using xjF (hP p.val p.property) v
  have hp:=xku (fun (p:P) (_:ZMod p.val) => 1/(p.val:ℝ))
    (fun (_p:P) => xbb) (fun x => (F x:ℂ))
  simp only [hl] at hp
  have hp' : (∑ x,xat (fun (p:P) => xbg (1/(p.val:ℝ))) x*F x) =
      ∑ x,xat (fun (p:P) (_:ZMod p.val) => 1/(p.val:ℝ)) x *
        F (fun p => xbb (x p)):=by exact_mod_cast hp
  rw [P.prod_coe_sort (fun p:ℕ => p),P.prod_coe_sort (fun p:ℕ => (p:ℝ))] at hc
  exact hc.trans hp'.symm
theorem xjH (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime) :
    (∑ x,|xat (fun (p:P) => xbg (1/(p.val:ℝ))) x -
      xat (fun (p:P) => xbZ (1/(p.val:ℝ))) x|) ≤
      4 * ∑ p ∈ P,1/(p:ℝ)^2:=by
  classical
  have hq (p:P):0 ≤ 1/(p.val:ℝ) ∧ 1/(p.val:ℝ) ≤ 1:=by
    have h1:(1:ℝ) ≤ p.val:=by exact_mod_cast (hP p.val p.property).one_le
    exact ⟨by positivity,by simpa using one_div_le_one_div_of_le (by norm_num:(0:ℝ) < 1) h1⟩
  have htwo (p:P):2*(1/(p.val:ℝ)) ≤ 1:=by
    have h2:(2:ℝ) ≤ p.val:=by exact_mod_cast (hP p.val p.property).two_le
    have hp:(0:ℝ) < p.val:=by linarith
    calc
      2*(1/(p.val:ℝ)) = 2/(p.val:ℝ):=by ring
      _ ≤ 1:=(div_le_one hp).mpr h2
  have h:=xfE
    (fun (p:P) => xbg (1/(p.val:ℝ)))
    (fun (p:P) => xbZ (1/(p.val:ℝ)))
    (fun p v => xjD (hq p).1 (htwo p) v)
    (fun p v => mul_nonneg (xdB (hq p) v.1)
      (xdB (hq p) v.2))
    (fun p => xjE _) (fun p => xkS _)
  simp only [xjC,one_div_pow,← mul_sum] at h
  rw [P.sum_coe_sort (fun p:ℕ => 1/(p:ℝ)^2)] at h
  exact h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xcA (P:Finset ℕ) :
    (P.powerset × P.powerset) ≃ (P → Bool × Bool) where
  toFun S p:=(xaO P S.1 p,xaO P S.2 p)
  invFun x:=((xaO P).symm (fun p => (x p).1),
    (xaO P).symm (fun p => (x p).2))
  left_inv S:=by simp
  right_inv x:=by
    funext p
    exact Prod.ext
      (congrFun ((xaO P).apply_symm_apply (fun p => (x p).1)) p)
      (congrFun ((xaO P).apply_symm_apply (fun p => (x p).2)) p)
noncomputable def hitSites (P:Finset ℕ) (x:P → Bool × Bool):P.powerset × P.powerset:=
  (xcA P).symm x
theorem xlK (P:Finset ℕ) (q:ℕ → ℝ) (S D:P.powerset) :
    xat (fun p:P => xbZ (q p.val)) (xcA P (S,D)) =
      xab P q S.val*xab P q D.val:=by
  change (∏ p:P,xaG (q p.val) (xaO P S p) *
    xaG (q p.val) (xaO P D p)) = _
  rw [prod_mul_distrib]
  exact congrArg₂ (· * ·) (xdj P q S)
    (xdj P q D)
theorem xlL (P:Finset ℕ) (q:ℕ → ℝ) (F:Finset ℕ → Finset ℕ → ℝ) :
    (∑ x,xat (fun p:P => xbZ (q p.val)) x *
      F (hitSites P x).1.val (hitSites P x).2.val) =
      ∑ S ∈ P.powerset,∑ D ∈ P.powerset,
        xab P q S*xab P q D*F S D:=by
  rw [← (xcA P).sum_comp]
  simp only [hitSites,Equiv.symm_apply_apply,Fintype.sum_prod_type,xlK]
  calc
    _ = ∑ S:P.powerset,∑ D ∈ P.powerset,
        xab P q S.val*xab P q D*F S.val D:=by
      apply sum_congr rfl
      intro S _
      exact P.powerset.sum_coe_sort (fun D =>
        xab P q S.val*xab P q D*F S.val D)
    _ = _:=P.powerset.sum_coe_sort (fun S => ∑ D ∈ P.powerset,
      xab P q S*xab P q D*F S D)
theorem xkO (P:Finset ℕ) (n:ℕ) :
    hitSites P (fun p => xbb (n:ZMod p.val)) =
      (⟨P.filter (fun p => p ∣ n),mem_powerset.mpr (filter_subset _ _)⟩,
       ⟨P.filter (fun p => p ∣ n+1),mem_powerset.mpr (filter_subset _ _)⟩):=by
  apply (xcA P).injective
  rw [show xcA P (hitSites P (fun p => xbb (n:ZMod p.val))) =
      (fun p => xbb (n:ZMod p.val)) from (xcA P).apply_symm_apply _]
  funext p
  apply Prod.ext
  · simp [xcA,xaO,xbb,p.property,ZMod.natCast_eq_zero_iff]
  · have he:(n:ZMod p.val) = -1 ↔ p.val ∣ n+1:=by
      rw [← ZMod.natCast_eq_zero_iff]
      simp only [Nat.cast_add,Nat.cast_one,add_eq_zero_iff_eq_neg]
    simp [xcA,xaO,xbb,p.property,he]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xjJ (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (F:Finset ℕ → Finset ℕ → ℝ) {L:ℝ} (hL:0 ≤ L)
    (hF : ∀ S ∈ P.powerset,∀ D ∈ P.powerset,|F S D| ≤ L) :
    |(∑ n ∈ range (∏ p ∈ P,p),F (P.filter (fun p => p ∣ n)) (P.filter (fun p => p ∣ n+1))) /
        (∏ p ∈ P,(p:ℝ)) -
      ∑ S ∈ P.powerset,∑ D ∈ P.powerset,
        xab P (fun p => 1/(p:ℝ)) S *
          xab P (fun p => 1/(p:ℝ)) D*F S D| ≤
      4*L*∑ p ∈ P,1/(p:ℝ)^2:=by
  classical
  let G (x:P → Bool × Bool):=F (hitSites P x).1.val (hitSites P x).2.val
  have hG (x:P → Bool × Bool) : |G x| ≤ L:=
    hF _ (hitSites P x).1.property _ (hitSites P x).2.property
  have hc:=xjG P hP G
  simp only [G,xkO] at hc
  have hi:=xlL P (fun p => 1/(p:ℝ)) F
  have ht:=xkr
    (fun x => xat (fun p:P => xbg (1/(p.val:ℝ))) x)
    (fun x => xat (fun p:P => xbZ (1/(p.val:ℝ))) x)
    (fun x => (G x:ℂ)) hL
    (fun x => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hG x)
    (xjH P hP)
  have ht' : |(∑ x,xat (fun p:P => xbg (1/(p.val:ℝ))) x*G x) -
      (∑ x,xat (fun p:P => xbZ (1/(p.val:ℝ))) x*G x)| ≤
        L*(4*∑ p ∈ P,1/(p:ℝ)^2):=by
    simpa only [← Complex.ofReal_mul,← Complex.ofReal_sum,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs] using ht
  rw [hc,← hi]
  convert! ht' using 1; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgf {P:Finset ℕ} {q n m:ℕ}
    (hP : ∀ p ∈ P,p ∣ q) (h:n ≡ m [MOD q]) :
    P.filter (fun p => p ∣ n) = P.filter (fun p => p ∣ m):=by
  ext p
  simp only [mem_filter]
  exact and_congr_right (fun hp => h.dvd_iff (hP p hp))
theorem xjI (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    {q:ℕ} [NeZero q] (hd:(∏ p ∈ P,p) ∣ q)
    (F:Finset ℕ → Finset ℕ → ℝ) :
    (∑ a:ZMod q,F (P.filter (fun p => p ∣ a.val)) (P.filter (fun p => p ∣ a.val+1)))/(q:ℝ) =
      (∑ n ∈ range (∏ p ∈ P,p),F (P.filter (fun p => p ∣ n)) (P.filter (fun p => p ∣ n+1))) /
        (∏ p ∈ P,(p:ℝ)):=by
  classical
  let d:=∏ p ∈ P,p
  let:NeZero d:=⟨prod_ne_zero_iff.mpr (fun p hp => (hP p hp).ne_zero)⟩
  let G (a:ZMod d):=F (P.filter (fun p => p ∣ a.val)) (P.filter (fun p => p ∣ a.val+1))
  have hpd : ∀ p ∈ P,p ∣ d:=fun p hp => dvd_prod_of_mem id hp
  have hG (n:ℕ):G (n:ZMod d) =
      F (P.filter (fun p => p ∣ n)) (P.filter (fun p => p ∣ n+1)):=by
    dsimp only [G]
    rw [ZMod.val_natCast,xgf hpd (Nat.mod_modEq n d),
      xgf hpd ((Nat.mod_modEq n d).add_right 1)]
  have h:=xgo hd G
  simp only [hG] at h
  have hs:=xdu (fun a => (G a:ℂ))
  have hs' : (∑ a:ZMod d,G a) = ∑ n ∈ range d,G n:=by exact_mod_cast hs
  rw [hs'] at h
  simp only [hG] at h
  simpa only [d,Nat.cast_prod] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem xfK {B L:ℕ} {τ C:ℝ}
    (w:ℕ → ℕ → ℝ) (hw : ∀ a c,w a c ≤ 1) {S R:Finset ℕ}
    (hS:S ⊆ xaa B) (hR:R ⊆ xaa B) :
    xbw B L τ C w S R ≤ B:=by
  have hh:=xgy (xaa B) S R
    (fun A D => if xaf B L τ C A ∧ xaf B L τ C D ∧
      xaf B L τ C (S \ A) ∧ xaf B L τ C (R \ D)
      then w (∏ p ∈ A,p) (∏ p ∈ D,p) else 0)
    (fun _ _ => 1) (by intros; split_ifs; exact hw _ _; norm_num)
  rw [xnK hS hR] at hh
  exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg B)).trans_eq (mul_one _)
open Classical in
theorem xhN {B L n:ℕ} {τ C:ℝ}
    (hB:1 < B) (w:ℕ → ℕ → ℝ) (hw : ∀ a c,0 ≤ w a c ∧ w a c ≤ 1) (k:ℕ) :
    |(xcf B L τ C w n)^k -
      (xbw B L τ C w
        (xaj B n) (xaj B (n+1)))^k| ≤
      (B:ℝ)^k*(if xcE B n then 1 else 0):=by
  by_cases h:xcE B n
  · rw [if_pos h,mul_one]
    have ha0:=xhL B L n τ C w (fun a c => (hw a c).1)
    have ha1:=xhK (L:=L) τ C hB w (fun a c => (hw a c).2) (n:=n)
    have hb0:=xet B L τ C w (fun a c => (hw a c).1)
      (xaj B n) (xaj B (n+1))
    have hb1:=xfK (B:=B) (L:=L) (τ:=τ) (C:=C) w (fun a c => (hw a c).2)
      (S:=xaj B n) (R:=xaj B (n+1))
      (filter_subset _ _) (filter_subset _ _)
    have ha:=pow_le_pow_left₀ ha0 ha1 k
    have hb:=pow_le_pow_left₀ hb0 hb1 k
    have ha':=pow_nonneg ha0 k
    have hb':=pow_nonneg hb0 k
    rw [abs_le]
    constructor <;> linarith
  · have hn : ∀ p ∈ xaa B,¬p^2 ∣ n:=
      fun p hp hd => h ⟨p,hp,Or.inl hd⟩
    have hn' : ∀ p ∈ xaa B,¬p^2 ∣ n+1:=
      fun p hp hd => h ⟨p,hp,Or.inr hd⟩
    rw [xhJ hB w hn hn',sub_self,abs_zero,
      if_neg h,mul_zero]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xce (B L:ℕ) (τ C:ℝ)
    (w:ℕ → ℕ → ℝ) (k:ℕ):ℝ:=
  (∑ a:ZMod (xaF B),
    (xcf B L τ C w a.val)^k)/(xaF B:ℝ)
noncomputable def xch (B L:ℕ) (τ C:ℝ)
    (w:ℕ → ℕ → ℝ) (k:ℕ):ℝ:=
  ∑ S ∈ (xaa B).powerset,
    xab (xaa B) (fun p => 1/(p:ℝ)) S *
    ∑ R ∈ (xaa B).powerset,
      xab (xaa B) (fun p => 1/(p:ℝ)) R *
      (xbw B L τ C w S R)^k
open Classical in
theorem xhI {B L:ℕ} {τ C:ℝ}
    (hB:1 < B) (w:ℕ → ℕ → ℝ) (hw : ∀ a c,0 ≤ w a c ∧ w a c ≤ 1) (k:ℕ) :
    |xce B L τ C w k -
      (∑ a:ZMod (xaF B),
        (xbw B L τ C w
          (xaj B a.val) (xaj B (a.val+1)))^k) /
            (xaF B:ℝ)| ≤
      2*(B:ℝ)^k*∑ p ∈ xaa B,1/(p:ℝ)^2:=by
  have hM:(0:ℝ) < xaF B:=by exact_mod_cast xfn B
  unfold xce
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hM]
  calc
    _ ≤ (∑ a:ZMod (xaF B),
        |(xcf B L τ C w a.val)^k -
          (xbw B L τ C w
            (xaj B a.val) (xaj B (a.val+1)))^k|) /
              (xaF B:ℝ):=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hM.le
    _ ≤ ((B:ℝ)^k * ∑ a:ZMod (xaF B),
        if xcE B a.val then (1:ℝ) else 0)/(xaF B:ℝ):=by
      apply div_le_div_of_nonneg_right _ hM.le
      rw [mul_sum]
      exact sum_le_sum (fun a _ => xhN hB w hw k)
    _ = (B:ℝ)^k*((∑ a:ZMod (xaF B),
        if xcE B a.val then (1:ℝ) else 0)/(xaF B:ℝ)):=by ring
    _ ≤ (B:ℝ)^k*(2 * ∑ p ∈ xaa B,1/(p:ℝ)^2):=
      mul_le_mul_of_nonneg_left (xmA B) (by positivity)
    _ = _:=by ring
theorem xnJ {B L:ℕ} {τ C:ℝ}
    (w:ℕ → ℕ → ℝ) (hw : ∀ a c,0 ≤ w a c ∧ w a c ≤ 1) (k:ℕ) :
    |(∑ a:ZMod (xaF B),
        (xbw B L τ C w
          (xaj B a.val) (xaj B (a.val+1)))^k) /
            (xaF B:ℝ) -
      xch B L τ C w k| ≤
      4*(B:ℝ)^k*∑ p ∈ xaa B,1/(p:ℝ)^2:=by
  classical
  let F (S R:Finset ℕ):=(xbw B L τ C w S R)^k
  have hF (S:Finset ℕ) (hS:S ∈ (xaa B).powerset)
      (R:Finset ℕ) (hR:R ∈ (xaa B).powerset) : |F S R| ≤ (B:ℝ)^k:=by
    have h0:=xet B L τ C w (fun a c => (hw a c).1) S R
    have h1:=xfK (B:=B) (L:=L) (τ:=τ) (C:=C) w (fun a c => (hw a c).2)
      (mem_powerset.mp hS) (mem_powerset.mp hR)
    rw [abs_of_nonneg (pow_nonneg h0 k)]
    exact pow_le_pow_left₀ h0 h1 k
  have hc:=xjJ (xaa B) (xam B)
    F (by positivity:0 ≤ (B:ℝ)^k) hF
  have hm:=xjI (xaa B) (xam B)
    (xhV (Subset.refl (xaa B))) F
  change |(∑ a:ZMod (xaF B),
      F (xaj B a.val) (xaj B (a.val+1))) /
      (xaF B:ℝ) - _| ≤ _
  rw [show ((∑ a:ZMod (xaF B),
      F (xaj B a.val) (xaj B (a.val+1))) /
      (xaF B:ℝ)) = _ from hm]
  convert! hc using 2
  unfold xch
  congr 1
  apply sum_congr rfl
  intro S _
  rw [mul_sum]
  apply sum_congr rfl
  intro R _
  dsimp [F]
  ring
theorem xfk {B L:ℕ} {τ C:ℝ}
    (hB:1 < B) (w:ℕ → ℕ → ℝ) (hw : ∀ a c,0 ≤ w a c ∧ w a c ≤ 1) (k:ℕ) :
    |xce B L τ C w k - xch B L τ C w k| ≤
      6*(B:ℝ)^k*∑ p ∈ xaa B,1/(p:ℝ)^2:=by
  have h1:=xhI (L:=L) (τ:=τ) (C:=C) hB w hw k
  have h2:=xnJ (B:=B) (L:=L) (τ:=τ) (C:=C) w hw k
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xnL (P:Finset ℕ)
    (H:Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    (∑ S ∈ P.powerset,xab P (fun p => 1/(p:ℝ)) S *
      ∑ T ∈ P.powerset,xab P (fun p => 1/(p:ℝ)) T *
        xbn P S T (fun A D => H A (S \ A) D (T \ D))) =
    ∑ A ∈ P.powerset,∑ D ∈ P.powerset,
      ∑ R ∈ P.powerset,∑ Q ∈ P.powerset,
        xaH P A R*xaH P D Q*H A R D Q:=by
  unfold xbn
  simp only [mul_sum]
  conv_lhs => arg 2; ext S; rw [sum_comm]
  rw [sum_comm]
  conv_lhs => arg 2; ext A; arg 2; ext S; rw [sum_comm]
  conv_lhs => arg 2; ext A; rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  apply sum_congr rfl
  intro D hD
  calc
    _ = ∑ S ∈ P.powerset,xab P (fun p => 1/(p:ℝ)) S *
        xai S A*(∑ T ∈ P.powerset,
          xab P (fun p => 1/(p:ℝ)) T*xai T D*H A (S \ A) D (T \ D)):=by
      simp only [mul_sum]
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro T _
      ring
    _ = ∑ R ∈ P.powerset,xaH P A R *
        (∑ T ∈ P.powerset,xab P (fun p => 1/(p:ℝ)) T *
          xai T D*H A R D (T \ D)):=
      xer P A (mem_powerset.mp hA) (fun R =>
        ∑ T ∈ P.powerset,xab P (fun p => 1/(p:ℝ)) T *
          xai T D*H A R D (T \ D))
    _ = ∑ R ∈ P.powerset,xaH P A R *
        (∑ Q ∈ P.powerset,xaH P D Q*H A R D Q):=by
      apply sum_congr rfl
      intro R _
      rw [xer P D (mem_powerset.mp hD) (fun Q => H A R D Q)]
    _ = _:=by simp only [mul_sum,mul_assoc]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xbL (B:ℕ):Finset ℕ:=
  Ioc ⌊Real.exp ((5/4:ℝ)*B)⌋₊ ⌊Real.exp ((3/2:ℝ)*B)⌋₊
noncomputable def xcU (T c:ℕ):Finset ℕ:=
  Ioc ⌊(5/4:ℝ)*T*c⌋₊ ⌊(3/2:ℝ)*T*c⌋₊
theorem xeb {B c:ℕ} (hc:c ∈ xbL B) :
    Real.exp ((5/4:ℝ)*B) < c ∧ (c:ℝ) ≤ Real.exp ((3/2:ℝ)*B):=by
  have h:=mem_Ioc.mp hc
  exact ⟨(Nat.floor_lt (Real.exp_pos _).le).mp h.1,
    (Nat.le_floor_iff (Real.exp_pos _).le).mp h.2⟩
theorem xff (B:ℕ):xbL B ⊆ xdz B:=by
  intro c hc
  obtain ⟨hlo,hhi⟩:=xeb hc
  apply mem_Ioc.mpr
  constructor
  · apply (Nat.floor_lt (Real.exp_pos _).le).mpr
    exact (Real.exp_le_exp.mpr (by have:=Nat.cast_nonneg (α:=ℝ) B; linarith)).trans_lt hlo
  · exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr hhi
theorem xho (T c:ℕ):xcU T c ⊆ xfg T c:=by
  intro a ha
  obtain ⟨hlo,hhi⟩:=mem_Ioc.mp ha
  apply mem_Ioc.mpr
  refine ⟨?_,hhi⟩
  have hfloor:T*c ≤ ⌊(5/4:ℝ)*T*c⌋₊:=by
    apply (Nat.le_floor_iff (by positivity)).mpr
    push_cast
    have ht:(0:ℝ) ≤ (T:ℝ)*c:=by positivity
    nlinarith
  exact hfloor.trans_lt hlo
theorem xhp {B T a c:ℕ} (hB:0 < B) (hT:0 < T)
    (hc:c ∈ xbL B) (ha:a ∈ xcU T c) :
    (a,c) ∈ xav B T:=
  xhs hB hT (xff B hc) (xho T c ha)
theorem xhy
    (hSD:PublishedInputs.xbe)
    (hM:PublishedInputs.xae)
    (hMP:PublishedInputs.xbA) :
    ∃ d:ℝ,0 < d ∧ ∀ᶠ B:ℕ in atTop,∀ T c:ℕ,
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) → c ∈ xbL B →
      d/B ≤ ∑ a ∈ xcU T c,xah (xaa B) (1/2) a:=by
  have hlog:0 < Real.log (6/5:ℝ):=Real.log_pos (by norm_num)
  obtain ⟨d,hd,hbound⟩:=xkG hSD hM hMP hlog
  refine ⟨d,hd,?_⟩
  filter_upwards [hbound,eventually_gt_atTop 0] with B hb hB
  intro T c hT hTsize hc
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hT0:(0:ℝ) < T:=by exact_mod_cast hT
  have hc0:(0:ℝ) < c:=(Real.exp_pos _).trans (xeb hc).1
  have hTC0:(0:ℝ) < (T:ℝ)*c:=mul_pos hT0 hc0
  obtain ⟨hlo,hhi⟩:=xhw hB hT hTsize (xff B hc)
  have hlo' : 1 ≤ Real.log ((5/4:ℝ)*T*c)/B:=hlo.trans
    (div_le_div_of_nonneg_right (Real.log_le_log hTC0 (by nlinarith)) hB0.le)
  have hlogs:Real.log ((3/2:ℝ)*T*c)/B - Real.log ((5/4:ℝ)*T*c)/B =
      Real.log (6/5:ℝ)/B:=by
    rw [mul_assoc (3/2:ℝ),mul_assoc (5/4:ℝ),
      Real.log_mul (by norm_num) hTC0.ne',Real.log_mul (by norm_num) hTC0.ne']
    have hl:Real.log (6/5:ℝ) = Real.log (3/2:ℝ) - Real.log (5/4:ℝ):=by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [hl]
    ring
  have hwidth:Real.log ((5/4:ℝ)*T*c)/B ≤ Real.log ((3/2:ℝ)*T*c)/B:=by
    have:=div_nonneg hlog.le hB0.le
    linarith only [hlogs,this]
  have he1:Real.exp ((B:ℝ)*(Real.log ((5/4:ℝ)*T*c)/B)) = (5/4:ℝ)*T*c:=by
    rw [mul_div_cancel₀ _ hB0.ne',Real.exp_log (by positivity)]
  have he2:Real.exp ((B:ℝ)*(Real.log ((3/2:ℝ)*T*c)/B)) = (3/2:ℝ)*T*c:=by
    rw [mul_div_cancel₀ _ hB0.ne',Real.exp_log (by positivity)]
  have hh:=hb _ _ hlo' hwidth hhi hlogs.ge
  rw [he1,he2] at hh
  exact hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xbB (B T:ℕ):Finset (ℕ × ℕ):=
  (xbL B).biUnion fun c => (xcU T c).image fun a => (a,c)
theorem xhq {B T:ℕ} (hB:0 < B) (hT:0 < T) :
    xbB B T ⊆ xav B T:=by
  intro ac hac
  obtain ⟨c,hc,hca⟩:=mem_biUnion.mp hac
  obtain ⟨a,ha,rfl⟩:=mem_image.mp hca
  exact xhp hB hT hc ha
theorem xhr (B T:ℕ) (f:ℕ × ℕ → ℝ) :
    (∑ ac ∈ xbB B T,f ac) =
      ∑ c ∈ xbL B,∑ a ∈ xcU T c,f (a,c):=by
  unfold xbB
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro c _
    apply sum_image
    intro a _ b _ hab
    exact (Prod.mk.inj hab).1
  · intro c _ d _ hcd
    apply disjoint_left.mpr
    intro ac hac hdc
    obtain ⟨a,_,rfl⟩:=mem_image.mp hac
    obtain ⟨b,_,hb⟩:=mem_image.mp hdc
    exact hcd (congrArg Prod.snd hb).symm
theorem xhx
    (hSD:PublishedInputs.xbe)
    (hM:PublishedInputs.xae)
    (hMP:PublishedInputs.xbA) :
    ∃ d:ℝ,0 < d ∧ ∀ᶠ B:ℕ in atTop,
      d ≤ ∑ c ∈ xbL B,xah (xaa B) (1/2) c:=by
  obtain ⟨d,E,hd,_,hbound⟩:=xfI hSD hM hMP
  refine ⟨d/8,by positivity,?_⟩
  have hlim:Tendsto (fun B:ℕ => E*(B:ℝ)^(-(80:ℝ))) atTop (𝓝 0):=by
    simpa only [mul_zero,Function.comp_def] using
      (((tendsto_rpow_neg_atTop (by norm_num:(0:ℝ) < 80)).comp
        tendsto_natCast_atTop_atTop).const_mul E)
  filter_upwards [hbound,hlim.eventually (eventually_le_nhds (by positivity:(0:ℝ) < d/8))]
    with B hb hs
  have hh:=hb (5/4) (3/2) (by norm_num) (by norm_num) (by norm_num)
  simp only [mul_comm (B:ℝ) (5/4),mul_comm (B:ℝ) (3/2),xbL] at hh ⊢
  nlinarith only [hh,hs]
theorem xlb
    (hSD:PublishedInputs.xbe)
    (hM:PublishedInputs.xae)
    (hMP:PublishedInputs.xbA) :
    ∃ d:ℝ,0 < d ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      d ≤ (B:ℝ)*(∑ ac ∈ xbB B T,
        xah (xaa B) (1/2) ac.1 *
          xah (xaa B) (1/2) ac.2):=by
  obtain ⟨da,hda,ha⟩:=xhy hSD hM hMP
  obtain ⟨dc,hdc,hc⟩:=xhx hSD hM hMP
  refine ⟨da*dc,mul_pos hda hdc,?_⟩
  filter_upwards [ha,hc,eventually_gt_atTop 0] with B haB hcB hB
  intro T hT hTsize
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hrows:da/(B:ℝ) *
      (∑ c ∈ xbL B,xah (xaa B) (1/2) c) ≤
      ∑ ac ∈ xbB B T,
        xah (xaa B) (1/2) ac.1 *
          xah (xaa B) (1/2) ac.2:=by
    rw [mul_sum,xhr]
    apply sum_le_sum
    intro c hc
    dsimp only
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (haB T c hT hTsize hc) (xcG B c)
  calc
    da*dc = (B:ℝ)*(da/B*dc):=by field_simp
    _ ≤ (B:ℝ)*(da/B*(∑ c ∈ xbL B,
        xah (xaa B) (1/2) c)):=by gcongr
    _ ≤ _:=mul_le_mul_of_nonneg_left hrows hB0.le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
noncomputable def xdH (B L T:ℕ) (τ C:ℝ):ℝ:=
  ∑ A ∈ (xaa B).powerset,∑ D ∈ (xaa B).powerset,
    if (∏ p ∈ A,p,∏ p ∈ D,p) ∈ xbB B T then
      xcx B L τ C A D else 0
open Classical in
theorem xkb (B L:ℕ) (τ C:ℝ) {A D:Finset ℕ}
    (hA:A ⊆ xaa B) (hD:D ⊆ xaa B) :
    0 ≤ xcw B L τ C A D:=by
  unfold xcw
  apply sum_nonneg
  intro R hR
  apply sum_nonneg
  intro Q hQ
  split_ifs
  · exact le_rfl
  · exact mul_nonneg
      (xcy (xam B) hA (mem_powerset.mp hR))
      (xcy (xam B) hD (mem_powerset.mp hQ))
open Classical in
theorem xld {B L T:ℕ} (τ C:ℝ) (hB:0 < B) (hT:0 < T) :
    (∑ ac ∈ xbB B T,
      xah (xaa B) (1/2) ac.1 *
        xah (xaa B) (1/2) ac.2) ≤
      xdH B L T τ C+xdn B L T τ C:=by
  rw [xeF]
  unfold xdH xdn
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro A hA
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro D hD
  have hfail:=xkb B L τ C (mem_powerset.mp hA) (mem_powerset.mp hD)
  by_cases hp:(∏ p ∈ A,p,∏ p ∈ D,p) ∈ xbB B T
  · have hp':=xhq hB hT hp
    simp only [hp,hp',ite_true]
    exact (xke B L τ C (mem_powerset.mp hA) (mem_powerset.mp hD)).symm.le
  · simp only [hp,ite_false,zero_add]
    split_ifs
    · exact hfail
    · exact le_rfl
theorem xle
    (hFord:PublishedInputs.xaw)
    (hSD:PublishedInputs.xbe)
    (hM:PublishedInputs.xae)
    (hMP:PublishedInputs.xbA) :
    ∃ d:ℝ,0 < d ∧ ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ →
      ∃ C₀:ℝ,0 ≤ C₀ ∧ ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T:ℕ),C₀ ≤ C →
        0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
        d ≤ (B:ℝ)*xdH B L T τ C:=by
  obtain ⟨d,hd,hpositive⟩:=xlb hSD hM hMP
  obtain ⟨K,hK,hloss⟩:=xhE hFord hM
  refine ⟨d/2,by positivity,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,_,hε,hlarge⟩:=hloss L τ hL hτ
  let C₀:=max 0 (10*Real.log (4*K/d))
  have hC₀:0 ≤ C₀:=le_max_left _ _
  have htail : ∀ C:ℝ,C₀ ≤ C → K*Real.exp (-(1/10:ℝ)*C) ≤ d/4:=by
    intro C hC
    have hlog:10*Real.log (4*K/d) ≤ C:=(le_max_right _ _).trans hC
    have harg : -(1/10:ℝ)*C ≤ -Real.log (4*K/d):=by linarith only [hlog]
    calc
      _ ≤ K*Real.exp (-Real.log (4*K/d)):=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hK.le
      _ = d/4:=by
        rw [Real.exp_neg,Real.exp_log (by positivity:(0:ℝ) < 4*K/d)]
        field_simp
  refine ⟨C₀,hC₀,?_⟩
  have hsmall:=hε.eventually (eventually_le_nhds (by positivity:(0:ℝ) < d/(4*K)))
  filter_upwards [hpositive,hlarge,hsmall,eventually_gt_atTop 0] with B hp hl he hB
  intro C T hC hT hTsize
  have hpos:=hp T hT hTsize
  have hlos:=hl C T (hC₀.trans hC) hT hTsize
  have htails:=htail C hC
  have heps:K*ε B ≤ d/4:=by
    have hh:=mul_le_mul_of_nonneg_left he hK.le
    have heq:K*(d/(4*K)) = d/4:=by field_simp
    rwa [heq] at hh
  have hc:=mul_le_mul_of_nonneg_left (xld (L:=L) τ C hB hT) (Nat.cast_nonneg B:(0:ℝ) ≤ B)
  rw [mul_add] at hc
  nlinarith only [hpos,hlos,htails,heps,hc]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
theorem xkf (B L:ℕ) (τ C:ℝ) {A D:Finset ℕ}
    (hA:A ⊆ xaa B) (hD:D ⊆ xaa B) :
    0 ≤ xcx B L τ C A D:=by
  unfold xcx
  apply sum_nonneg
  intro R hR
  apply sum_nonneg
  intro Q hQ
  split_ifs
  · exact mul_nonneg
      (xcy (xam B) hA (mem_powerset.mp hR))
      (xcy (xam B) hD (mem_powerset.mp hQ))
  · exact le_rfl
open Classical in
theorem xkU (B L:ℕ) (τ C:ℝ) (w:ℕ → ℕ → ℝ) :
    xch B L τ C w 1 = (B:ℝ) *
      ∑ A ∈ (xaa B).powerset,∑ D ∈ (xaa B).powerset,
        xcx B L τ C A D*w (∏ p ∈ A,p) (∏ p ∈ D,p):=by
  let H:=fun A R D Q => if xaf B L τ C A ∧ xaf B L τ C D ∧
    xaf B L τ C R ∧ xaf B L τ C Q then w (∏ p ∈ A,p) (∏ p ∈ D,p) else 0
  have he:=xnL (xaa B) H
  have he' : (∑ S ∈ (xaa B).powerset,
      xab (xaa B) (fun p => 1/(p:ℝ)) S *
      ∑ R ∈ (xaa B).powerset,
        xab (xaa B) (fun p => 1/(p:ℝ)) R *
        xbn (xaa B) S R (fun A D => H A (S \ A) D (R \ D))) =
      ∑ A ∈ (xaa B).powerset,∑ D ∈ (xaa B).powerset,
        xcx B L τ C A D*w (∏ p ∈ A,p) (∏ p ∈ D,p):=by
    rw [he]
    unfold xcx
    simp only [sum_mul]
    apply sum_congr rfl
    intro A _
    apply sum_congr rfl
    intro D _
    apply sum_congr rfl
    intro R _
    apply sum_congr rfl
    intro Q _
    dsimp only [H]
    simp only [and_assoc]
    split_ifs <;> ring
  calc
    _ = (B:ℝ)*(∑ S ∈ (xaa B).powerset,
        xab (xaa B) (fun p => 1/(p:ℝ)) S *
        ∑ R ∈ (xaa B).powerset,
          xab (xaa B) (fun p => 1/(p:ℝ)) R *
          xbn (xaa B) S R (fun A D => H A (S \ A) D (R \ D))):=by
      simp only [xch,pow_one,xbw,mul_sum]
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro R _
      dsimp only [H]
      ac_rfl
    _ = _:=congrArg (fun x:ℝ => (B:ℝ)*x) he'
open Classical in
theorem xlc (B L T:ℕ) (τ C:ℝ) (w:ℕ → ℕ → ℝ)
    (hw : ∀ a c,0 ≤ w a c)
    (hi : ∀ a c,(a,c) ∈ xbB B T → 1 ≤ w a c) :
    (B:ℝ)*xdH B L T τ C ≤ xch B L τ C w 1:=by
  rw [xkU]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg B)
  apply sum_le_sum
  intro A hA
  apply sum_le_sum
  intro D hD
  have hn:=xkf B L τ C (mem_powerset.mp hA) (mem_powerset.mp hD)
  by_cases hp:(∏ p ∈ A,p,∏ p ∈ D,p) ∈ xbB B T
  · rw [if_pos hp]
    exact le_mul_of_one_le_right hn (hi _ _ hp)
  · rw [if_neg hp]
    exact mul_nonneg hn (hw _ _)
theorem xkV
    (hFord:PublishedInputs.xaw)
    (hSD:PublishedInputs.xbe)
    (hM:PublishedInputs.xae)
    (hMP:PublishedInputs.xbA) :
    ∃ d:ℝ,0 < d ∧ ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ →
      ∃ C₀:ℝ,0 ≤ C₀ ∧ ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T:ℕ) (w:ℕ → ℕ → ℝ),C₀ ≤ C →
        0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
        (∀ a c,0 ≤ w a c) → (∀ a c,(a,c) ∈ xbB B T → 1 ≤ w a c) →
        d ≤ xch B L τ C w 1:=by
  obtain ⟨d,hd,hl⟩:=xle hFord hSD hM hMP
  refine ⟨d,hd,?_⟩
  intro L τ hL hτ
  obtain ⟨C₀,hC₀,hb⟩:=hl L τ hL hτ
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [hb] with B hB
  intro C T w hC hT hTsize hw hi
  exact (hB C T hC hT hTsize).trans (xlc B L T τ C w hw hi)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xhD {B:ℕ} (hB:1 < B) :
    6*(B:ℝ)^2*(∑ p ∈ xaa B,1/(p:ℝ)^2) ≤ 6/(B:ℝ):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hB1:(1:ℝ) ≤ B:=by exact_mod_cast (by omega:1 ≤ B)
  have hc0:xac B ≠ 0:=pow_ne_zero _ (by omega)
  have ht:=xcO (xaa B) hc0 (by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2)
  have hp:(B:ℝ)^3 ≤ (xac B:ℝ):=by
    simp only [xac,Nat.cast_pow]
    exact pow_le_pow_right₀ hB1 (by norm_num:3 ≤ 1000)
  have ht':=ht.trans (one_div_le_one_div_of_le (pow_pos hB0 3) hp)
  calc
    _ ≤ 6*(B:ℝ)^2*(1/(B:ℝ)^3):=
      mul_le_mul_of_nonneg_left ht' (by positivity)
    _ = _:=by field_simp
theorem xfj :
    Tendsto (fun B:ℕ => 6*(B:ℝ)^2*(∑ p ∈ xaa B,1/(p:ℝ)^2))
      atTop (nhds 0):=by
  apply squeeze_zero'
    (Eventually.of_forall (fun _ => by positivity))
    ((eventually_gt_atTop 1).mono (fun _ h => xhD h))
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xhH
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) :
    ∀ (L:ℕ) (τ C:ℝ),∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ (T:ℕ) (w:ℕ → ℕ → ℝ),0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      (∀ a c,0 ≤ w a c ∧ w a c ≤ 1) →
      (∀ a c,(a,c) ∉ xav B T → w a c = 0) →
      xce B L τ C w 2 ≤ K:=by
  intro L τ C
  obtain ⟨K,hK,hb⟩:=xoR hFord hM L τ C
  have he:=xfj.eventually
    (eventually_le_nhds (by norm_num:(0:ℝ) < 1))
  refine ⟨K+1,by linarith,?_⟩
  filter_upwards [hb,he,eventually_gt_atTop 1] with B hB hE hB1
  intro T w hT hTsize hw hsupp
  have hi:xch B L τ C w 2 ≤ K:=hB T w hT hTsize hw hsupp
  have hc:=xfk (L:=L) (τ:=τ) (C:=C) hB1 w hw 2
  have hu:=(le_abs_self _).trans (hc.trans hE)
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xhM
    (hFord:PublishedInputs.xaw)
    (hSD:PublishedInputs.xbe)
    (hM:PublishedInputs.xae)
    (hMP:PublishedInputs.xbA) :
    ∃ d:ℝ,0 < d ∧ ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ →
      ∃ C₀:ℝ,0 ≤ C₀ ∧ ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T:ℕ) (w:ℕ → ℕ → ℝ),C₀ ≤ C →
        0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
        (∀ a c,0 ≤ w a c ∧ w a c ≤ 1) →
        (∀ a c,(a,c) ∈ xbB B T → 1 ≤ w a c) →
        d ≤ xce B L τ C w 1:=by
  obtain ⟨d,hd,hfirst⟩:=xkV hFord hSD hM hMP
  refine ⟨d/2,by positivity,?_⟩
  intro L τ hL hτ
  obtain ⟨C₀,hC₀,hb⟩:=hfirst L τ hL hτ
  have he:=xfj.eventually
    (eventually_le_nhds (by positivity:(0:ℝ) < d/2))
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [hb,he,eventually_gt_atTop 1] with B hB hE hB1
  intro C T w hC hT hTsize hw hi
  have hpos:=hB C T w hC hT hTsize (fun a c => (hw a c).1) hi
  have herr:=xfk (L:=L) (τ:=τ) (C:=C) hB1 w hw 1
  have hBN:(1:ℝ) ≤ B:=by exact_mod_cast (by omega:1 ≤ B)
  have hpow:(B:ℝ) ≤ (B:ℝ)^2:=by nlinarith
  have htail:0 ≤ ∑ p ∈ xaa B,1/(p:ℝ)^2:=by positivity
  have hcompare:6*(B:ℝ)^1*(∑ p ∈ xaa B,1/(p:ℝ)^2) ≤
      6*(B:ℝ)^2*(∑ p ∈ xaa B,1/(p:ℝ)^2):=by
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) htail
  have habs:=herr.trans (hcompare.trans hE)
  have hl:=neg_le_abs (xce B L τ C w 1 -
    xch B L τ C w 1)
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbK:ContDiffBump (11/8:ℝ) where
  rIn:=1/8
  rOut:=1/4
  rIn_pos:=by norm_num
  rIn_lt_rOut:=by norm_num
theorem xfb (x:ℝ):0 ≤ xbK x ∧ xbK x ≤ 1:=
  ⟨xbK.nonneg,xbK.le_one⟩
theorem xfc {x:ℝ} (hx:x ∈ Set.Icc (5/4:ℝ) (3/2)) :
    xbK x = 1:=by
  apply xbK.one_of_mem_closedBall
  change dist x (11/8:ℝ) ≤ (1/8:ℝ)
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [hx.1,hx.2]
theorem xfe {x:ℝ} (hx:x ≤ 1 ∨ 2 ≤ x):xbK x = 0:=by
  apply xbK.zero_of_le_dist
  change (1/4:ℝ) ≤ dist x (11/8:ℝ)
  rw [Real.dist_eq]
  rcases hx with h | h
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith
theorem xfd {x:ℝ} (hx:xbK x ≠ 0):1 < x ∧ x < 2:=by
  constructor
  · by_contra h
    exact hx (xfe (Or.inl (le_of_not_gt h)))
  · by_contra h
    exact hx (xfe (Or.inr (le_of_not_gt h)))
noncomputable def xbM (B T a c:ℕ):ℝ:=
  xbK (Real.log c/B)*xbK ((a:ℝ)/((T:ℝ)*c))
theorem xfi (B T a c:ℕ) :
    0 ≤ xbM B T a c ∧ xbM B T a c ≤ 1:=by
  obtain ⟨h0,h1⟩:=xfb (Real.log c/B)
  obtain ⟨h0',h1'⟩:=xfb ((a:ℝ)/((T:ℝ)*c))
  exact ⟨mul_nonneg h0 h0',(mul_le_mul h1 h1' h0' (by norm_num)).trans_eq (by norm_num)⟩
theorem xht {B T a c:ℕ} (hB:0 < B) (hT:0 < T)
    (hc:c ∈ xbL B) (ha:a ∈ xcU T c) :
    xbM B T a c = 1:=by
  obtain ⟨hcl,hcu⟩:=xeb hc
  have hc0:(0:ℝ) < c:=(Real.exp_pos _).trans hcl
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hT0:(0:ℝ) < T:=by exact_mod_cast hT
  have hTC0:=mul_pos hT0 hc0
  have hlog:Real.log c/B ∈ Set.Icc (5/4:ℝ) (3/2):=by
    constructor
    · apply (le_div_iff₀ hB0).mpr
      have hh:=Real.log_le_log (Real.exp_pos _) hcl.le
      simpa only [Real.log_exp] using hh
    · apply (div_le_iff₀ hB0).mpr
      have hh:=Real.log_le_log hc0 hcu
      simpa only [Real.log_exp] using hh
  have hr:(a:ℝ)/((T:ℝ)*c) ∈ Set.Icc (5/4:ℝ) (3/2):=by
    obtain ⟨hal,hau⟩:=mem_Ioc.mp ha
    constructor
    · apply (le_div_iff₀ hTC0).mpr
      have hh:=(Nat.floor_lt (by positivity:(0:ℝ) ≤ (5/4:ℝ)*T*c)).mp hal
      nlinarith only [hh]
    · apply (div_le_iff₀ hTC0).mpr
      have hh:=(Nat.le_floor_iff (by positivity:(0:ℝ) ≤ (3/2:ℝ)*T*c)).mp hau
      nlinarith only [hh]
  rw [xbM,xfc hlog,xfc hr,one_mul]
theorem xhu {B T a c:ℕ} (hB:0 < B) (hT:0 < T)
    (h:(a,c) ∈ xbB B T):xbM B T a c = 1:=by
  obtain ⟨d,hd,he⟩:=mem_biUnion.mp h
  obtain ⟨b,hb,he⟩:=mem_image.mp he
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj he
  exact xht hB hT hd hb
open Classical in
theorem xhv {B T:ℕ} (hB:0 < B) (hT:0 < T)
    (a c:ℕ) (h:(a,c) ∉ xav B T) :
    xbM B T a c = 0:=by
  by_contra hn
  have hs:=mul_ne_zero_iff.mp hn
  obtain ⟨hcl,hcu⟩:=xfd hs.1
  obtain ⟨hal,hau⟩:=xfd hs.2
  have hc:0 < c:=by
    by_contra hc
    have hz:c = 0:=by omega
    subst c
    norm_num at hcl
  have hc0:(0:ℝ) < c:=by exact_mod_cast hc
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hT0:(0:ℝ) < T:=by exact_mod_cast hT
  have hTC0:=mul_pos hT0 hc0
  apply h
  apply (xdK hB).mpr
  have hcl' : (B:ℝ) < Real.log c:=by
    have hh:=(lt_div_iff₀ hB0).mp hcl
    simpa only [one_mul] using hh
  have hcu':=(div_lt_iff₀ hB0).mp hcu
  have hal':=(lt_div_iff₀ hTC0).mp hal
  have hau':=(div_lt_iff₀ hTC0).mp hau
  refine ⟨?_,?_,?_,?_⟩
  · exact (Real.exp_le_exp.mpr hcl'.le).trans_eq (Real.exp_log hc0)
  · exact (Real.exp_log hc0).symm.trans_le (Real.exp_le_exp.mpr hcu'.le)
  · exact_mod_cast (by simpa only [one_mul] using hal'.le:(T:ℝ)*c ≤ a)
  · have hh:(a:ℝ) < (2*T*c:ℕ):=by push_cast; nlinarith only [hau']
    exact_mod_cast hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xnV
    (hFord:PublishedInputs.xaw)
    (hSD:PublishedInputs.xbe)
    (hM:PublishedInputs.xae)
    (hMP:PublishedInputs.xbA) :
    ∃ d:ℝ,0 < d ∧ ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ →
      ∃ C₀:ℝ,0 ≤ C₀ ∧ ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T:ℕ),C₀ ≤ C →
        0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
        d ≤ xce B L τ C (xbM B T) 1:=by
  obtain ⟨d,hd,hl⟩:=xhM hFord hSD hM hMP
  refine ⟨d,hd,?_⟩
  intro L τ hL hτ
  obtain ⟨C₀,hC₀,hb⟩:=hl L τ hL hτ
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [hb,eventually_gt_atTop 0] with B hB hB0
  intro C T hC hT hTsize
  exact hB C T (xbM B T) hC hT hTsize
    (xfi B T)
    (fun a c hac => (xhu hB0 hT hac).ge)
theorem xnW
    (hFord:PublishedInputs.xaw)
    (hM:PublishedInputs.xae) :
    ∀ (L:ℕ) (τ C:ℝ),∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ T:ℕ,0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
        xce B L τ C (xbM B T) 2 ≤ K:=by
  intro L τ C
  obtain ⟨K,hK,hb⟩:=xhH hFord hM L τ C
  refine ⟨K,hK,?_⟩
  filter_upwards [hb,eventually_gt_atTop 0] with B hB hB0
  intro T hT hTsize
  exact hB T (xbM B T) hT hTsize
    (xfi B T)
    (xhv hB0 hT)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem xin {α:Type*} [DecidableEq α]
    (P A:Finset α) (q:α → ℝ) (hA:A ⊆ P) :
    (∑ S ∈ P.powerset,if A ⊆ S then xab P q S else 0) =
      ∏ p ∈ A,q p:=by
  have hm {S:Finset α} (hS:S ⊆ P) (hAS:A ⊆ S) :
      xab P q S =
        (∏ p ∈ A,q p)*xab (P \ A) q (S \ A):=by
    have he:(P \ A) \ (S \ A) = P \ S:=by
      ext p
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hp,ha⟩,hs⟩
        exact ⟨hp,fun h => hs ⟨h,ha⟩⟩
      · rintro ⟨hp,hs⟩
        exact ⟨⟨hp,fun h => hs (hAS h)⟩,fun h => hs h.1⟩
    unfold xab
    rw [he,← prod_sdiff hAS]
    ring
  calc
    _ = ∑ S ∈ P.powerset.filter (fun S => A ⊆ S),xab P q S:=by
      rw [sum_filter]
    _ = ∑ T ∈ (P \ A).powerset,(∏ p ∈ A,q p)*xab (P \ A) q T:=by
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
    _ = _:=by rw [← mul_sum,xcu,mul_one]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbu (S:Finset ℕ) (m:ℕ):ℝ:=
  ∑ D ∈ S.powerset.filter (fun D => D.card ≤ m),(-1:ℝ)^D.card
theorem xiT (S:Finset ℕ) (m:ℕ) :
    xbu S m = ∑ k ∈ range (m+1),(-1:ℝ)^k*(S.card.choose k):=by
  classical
  have hf:=sum_fiberwise_of_maps_to (g:=Finset.card)
    (s:=S.powerset.filter (fun D => D.card ≤ m)) (t:=range (m+1))
    (fun D hD => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hD).2))
    (fun D => (-1:ℝ)^D.card)
  rw [xbu,← hf]
  apply sum_congr rfl
  intro k hk
  have hkm:k ≤ m:=Nat.le_of_lt_succ (mem_range.mp hk)
  have he:(S.powerset.filter (fun D => D.card ≤ m)).filter (fun D => D.card = k) =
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
theorem xeg (S:Finset ℕ) (r:ℕ) :
    xbu S (2*r) = if S = ∅ then 1 else ((S.card-1).choose (2*r):ℝ):=by
  classical
  rw [xiT]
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
    have hs:S.card = (S.card-1)+1:=by have:=card_pos.mpr (nonempty_iff_ne_empty.mpr hS); omega
    have h:=Int.alternating_sum_range_choose_eq_choose (n:=S.card-1) (m:=2*r)
    have hr:(-1:ℤ)^(2*r) = 1:=by simp [pow_mul]
    rw [← hs,hr,one_mul] at h
    exact_mod_cast h
theorem xfv (S:Finset ℕ) (r:ℕ):0 ≤ xbu S (2*r):=by
  rw [xeg]
  split_ifs <;> positivity
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xiU (S:Finset ℕ) (r:ℕ) :
    xbu S (2*r) ≤ (if S = ∅ then 1 else 0)+(4:ℝ)^S.card/(4:ℝ)^r:=by
  classical
  rw [xeg]
  by_cases hS:S = ∅
  · simp only [hS,ite_true,card_empty,pow_zero]
    have h:0 ≤ (1:ℝ)/4^r:=by positivity
    linarith
  · simp only [hS,ite_false,zero_add]
    by_cases hcard:S.card ≤ 2*r
    · have hlt:S.card-1 < 2*r:=by
        have hp:=card_pos.mpr (nonempty_iff_ne_empty.mpr hS)
        omega
      rw [Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero]
      positivity
    · have hcr:2*r ≤ S.card:=by omega
      have hchoose:((S.card-1).choose (2*r):ℝ) ≤ (2:ℝ)^(S.card-1):=by
        exact_mod_cast Nat.choose_le_two_pow (S.card-1) (2*r)
      apply hchoose.trans
      apply (le_div_iff₀ (by positivity:(0:ℝ) < 4^r)).mpr
      calc
        (2:ℝ)^(S.card-1)*4^r = 2^(S.card-1+2*r):=by
          rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_add]
        _ ≤ 2^(2*S.card):=pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4^S.card:=by rw [show (4:ℝ) = 2^2 by norm_num,pow_mul]
noncomputable def brunMean (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ):ℝ:=
  ∑ E ∈ P.powerset,xab P g E*xbu E (2*r)
theorem xiJ (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p ≤ 1) {B:ℝ} (hB : ∑ p ∈ P,g p ≤ B) :
    brunMean P g r ≤ (∏ p ∈ P,(1-g p))+Real.exp (3*B)/(4:ℝ)^r:=by
  classical
  have he:(∑ E ∈ P.powerset,xab P g E*(if E = ∅ then 1 else 0)) =
      ∏ p ∈ P,(1-g p):=by
    rw [sum_eq_single ∅]
    · simp [xab]
    · intro E _ hE
      simp [hE]
    · simp
  have hm:(∑ E ∈ P.powerset,xab P g E*(4:ℝ)^E.card) =
      ∏ p ∈ P,(1+3*g p):=by
    simpa only [prod_const,show ∀ p,1-g p+g p*4 = 1+3*g p by intro p; ring] using
      xdk P g (fun _ => 4)
  have hp:(∏ p ∈ P,(1+3*g p)) ≤ Real.exp (3*B):=by
    calc
      _ ≤ ∏ p ∈ P,Real.exp (3*g p):=Finset.prod_le_prod
        (fun p hp => by linarith [(hg p hp).1])
        (fun p _ => by simpa only [add_comm] using Real.add_one_le_exp (3*g p))
      _ = Real.exp (3*∑ p ∈ P,g p):=by rw [mul_sum,Real.exp_sum]
      _ ≤ _:=Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ ∑ E ∈ P.powerset,xab P g E *
        ((if E = ∅ then 1 else 0)+(4:ℝ)^E.card/(4:ℝ)^r):=by
      apply sum_le_sum
      intro E hE
      exact mul_le_mul_of_nonneg_left (xiU E r)
        (xaE (mem_powerset.mp hE) hg)
    _ = (∏ p ∈ P,(1-g p))+(∏ p ∈ P,(1+3*g p))/(4:ℝ)^r:=by
      simp only [mul_add,← mul_div_assoc,sum_add_distrib,← sum_div,he,hm]
    _ ≤ _:=add_le_add le_rfl (div_le_div_of_nonneg_right hp (pow_nonneg (by norm_num:(0:ℝ) ≤ 4) r))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xfu (P E:Finset ℕ) (m:ℕ) :
    xbu (P ∩ E) m = ∑ D ∈ P.powerset.filter (fun D => D.card ≤ m),
      if D ⊆ E then (-1:ℝ)^D.card else 0:=by
  classical
  rw [xbu,← sum_filter]
  apply sum_congr
  · ext D
    simp only [mem_filter,mem_powerset,subset_inter_iff]
    tauto
  · intros; rfl
theorem xiI (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ) :
    brunMean P g r = ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2*r),
      (-1:ℝ)^D.card * ∏ p ∈ D,g p:=by
  classical
  have he (E:Finset ℕ) (hE:E ∈ P.powerset):E = P ∩ E:=by
    symm
    exact inter_eq_right.mpr (mem_powerset.mp hE)
  have hexp (E:Finset ℕ) (hE:E ∈ P.powerset):xbu E (2*r) =
      ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2*r),
        if D ⊆ E then (-1:ℝ)^D.card else 0:=
    (congrArg (fun T => xbu T (2*r)) (he E hE)).trans (xfu P E (2*r))
  unfold brunMean
  rw [sum_congr rfl (fun E hE => congrArg (fun t => xab P g E*t) (hexp E hE))]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  calc
    _ = (-1:ℝ)^D.card * ∑ E ∈ P.powerset,
        if D ⊆ E then xab P g E else 0:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro E _
      split_ifs <;> ring
    _ = _:=by rw [xin P D g (mem_powerset.mp (mem_filter.mp hD).1)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbC {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (r:ι → ℕ):Finset (ι → Finset ℕ):=by
  classical
  exact Fintype.piFinset (fun i => (P i).powerset.filter (fun D => D.card ≤ 2*r i))
noncomputable def xaP {ι:Type*} [Fintype ι] (D:ι → Finset ℕ):Finset ℕ:=
  univ.biUnion D
noncomputable def xcg {ι:Type*} [Fintype ι] (D:ι → Finset ℕ):ℝ:=
  ∏ i,(-1:ℝ)^(D i).card
theorem xdl {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (D:ι → Finset ℕ):D ∈ xbC P r ↔ ∀ i,D i ⊆ P i ∧ (D i).card ≤ 2*r i:=by
  classical
  simp only [xbC,Fintype.mem_piFinset,mem_filter,mem_powerset]
theorem xiB {ι:Type*} [Fintype ι] (D:ι → Finset ℕ) : |xcg D| = 1:=by
  simp [xcg,abs_prod,abs_pow]
theorem xft {ι:Type*} [Fintype ι] (P D:ι → Finset ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (hD : ∀ i,D i ⊆ P i) (i:ι) :
    xaP D ∩ P i = D i:=by
  classical
  ext p
  simp only [mem_inter]
  constructor
  · rintro ⟨hp,hpi⟩
    obtain ⟨j,_,hpj⟩:=mem_biUnion.mp hp
    by_cases hji:j = i
    · simpa [hji] using hpj
    · exact False.elim (disjoint_left.mp (hP hji) (hD j hpj) hpi)
  · intro hp
    exact ⟨mem_biUnion.mpr ⟨i,mem_univ i,hp⟩,hD i hp⟩
theorem xiC {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) :
    Set.InjOn xaP (xbC P r:Set (ι → Finset ℕ)):=by
  intro D hD F hF he
  funext i
  rw [← xft P D hP (fun i => (xdl P r D).mp hD i |>.1),
    ← xft P F hP (fun i => (xdl P r F).mp hF i |>.1),he]
theorem xiH {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (E:Finset ℕ):xbf (xaP P) E ≤
      ∏ i,xbu (P i ∩ E) (2*r i):=by
  classical
  by_cases hd:Disjoint (xaP P) E
  · have he (i:ι):P i ∩ E = ∅:=by
      apply disjoint_iff_inter_eq_empty.mp
      apply disjoint_left.mpr
      intro p hp hpe
      exact disjoint_left.mp hd (mem_biUnion.mpr ⟨i,mem_univ i,hp⟩) hpe
    simp [xbf,hd,he,xeg]
  · simp only [xbf,hd,ite_false]
    exact prod_nonneg (fun i _ => xfv _ _)
theorem xiD {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (E:Finset ℕ) :
    (∏ i,xbu (P i ∩ E) (2*r i)) =
      ∑ D ∈ xbC P r,if xaP D ⊆ E then xcg D else 0:=by
  classical
  simp_rw [xfu]
  rw [prod_univ_sum]
  unfold xbC
  apply sum_congr rfl
  intro D _
  rw [Fintype.prod_ite_zero]
  have he:(∀ i,D i ⊆ E) ↔ xaP D ⊆ E:=by
    simp only [xaP,biUnion_subset,mem_univ,forall_true_left]
  simp only [he,xcg]
theorem xiE {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (g:ℕ → ℝ) :
    (∑ D ∈ xbC P r,xcg D * ∏ p ∈ xaP D,g p) =
      ∏ i,brunMean (P i) g (r i):=by
  classical
  simp_rw [xiI]
  rw [prod_univ_sum]
  unfold xbC
  apply sum_congr rfl
  intro D hD
  have hDP (i:ι):D i ⊆ P i:=((xdl P r D).mp hD i).1
  have hd:(↑(univ:Finset ι):Set ι).PairwiseDisjoint D:=by
    intro i _ j _ hij
    exact (hP hij).mono (hDP i) (hDP j)
  rw [xaP,prod_biUnion hd,xcg,← prod_mul_distrib]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xid {P Q E:Finset ℕ} (hQP:Q ⊆ P) :
    xbf P E ≤ xbf Q E:=by
  classical
  by_cases h:Disjoint P E
  · simp [xbf,h,h.mono_left hQP]
  · simp only [xbf,h,ite_false]
    split_ifs <;> norm_num
theorem xiG {X ι:Type*} [Fintype X] [Fintype ι]
    (P:ι → Finset ℕ) (r:ι → ℕ) (E:X → Finset ℕ) (w:X → ℝ) :
    (∑ x,w x * ∏ i,xbu (P i ∩ E x) (2*r i)) =
      ∑ D ∈ xbC P r,xcg D*xdU E w (xaP D):=by
  classical
  simp_rw [xiD,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [xdU,mul_sum]
  apply sum_congr rfl
  intro x _
  split_ifs <;> ring
theorem xiF {X ι:Type*} [Fintype X] [Fintype ι]
    (Q:Finset ℕ) (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (hPQ : ∀ i,P i ⊆ Q)
    (E:X → Finset ℕ) (w:X → ℝ) (hw : ∀ x,0 ≤ w x)
    (M z:ℝ) (g:ℕ → ℝ)
    (hcut : ∀ D ∈ xbC P r,(∏ p ∈ xaP D,p:ℕ) ≤ z) :
    (∑ x,w x*xbf Q (E x)) ≤
      M*(∏ i,brunMean (P i) g (r i)) +
      ∑ D ∈ Q.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ z),|xbD E w M g D|:=by
  classical
  have hUQ:xaP P ⊆ Q:=by
    intro p hp
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
    exact hPQ i hi
  calc
    _ ≤ ∑ x,w x * ∏ i,xbu (P i ∩ E x) (2*r i):=by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      exact (xid hUQ).trans (xiH P r (E x))
    _ = M*(∏ i,brunMean (P i) g (r i)) +
        ∑ D ∈ xbC P r,xcg D*xbD E w M g (xaP D):=by
      rw [xiG,← xiE P r hP,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro D _
      rw [xbD]
      ring
    _ ≤ M*(∏ i,brunMean (P i) g (r i)) +
        ∑ D ∈ xbC P r,|xbD E w M g (xaP D)|:=by
      apply add_le_add le_rfl
      apply sum_le_sum
      intro D _
      calc
        _ ≤ |xcg D*xbD E w M g (xaP D)|:=le_abs_self _
        _ = _:=by rw [abs_mul,xiB,one_mul]
    _ ≤ _:=by
      apply add_le_add le_rfl
      refine le_trans (b:=∑ D ∈ (xbC P r).image xaP,
        |xbD E w M g D|) ?_ ?_
      · rw [Finset.sum_image (xiC P r hP)]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro F hF
        obtain ⟨D,hD,rfl⟩:=mem_image.mp hF
        apply mem_filter.mpr
        refine ⟨mem_powerset.mpr ?_,hcut D hD⟩
        intro p hp
        obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
        exact hPQ i (((xdl P r D).mp hD i).1 hi)
      · intro D _ _
        exact abs_nonneg _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xon (P:Finset ℕ) (g:ℕ → ℝ)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) :
    (∑ p ∈ P,g p) ≤ Real.log (∏ p ∈ P,(1-g p)⁻¹):=by
  rw [Real.log_prod (fun p hp => inv_ne_zero (by linarith [(hg p hp).2]))]
  apply sum_le_sum
  intro p hp
  rw [Real.log_inv]
  have h:=Real.log_le_sub_one_of_pos (show 0 < 1-g p by linarith [(hg p hp).2])
  linarith
theorem xiK (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p ≤ 1):0 ≤ brunMean P g r:=by
  classical
  apply sum_nonneg
  intro E hE
  exact mul_nonneg (xaE (mem_powerset.mp hE) hg)
    (xfv E r)
theorem xiL (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) {B:ℝ}
    (hB:(∏ p ∈ P,(1-g p)⁻¹) ≤ Real.exp B) :
    brunMean P g r ≤ (∏ p ∈ P,(1-g p))*(1+Real.exp (4*B)/(4:ℝ)^r):=by
  have hpos:0 < ∏ p ∈ P,(1-g p):=prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hsum:(∑ p ∈ P,g p) ≤ B:=by
    apply (xon P g hg).trans
    exact (Real.log_le_log (prod_pos (fun p hp => inv_pos.mpr (by linarith [(hg p hp).2]))) hB).trans_eq (Real.log_exp B)
  have hmul:1 ≤ (∏ p ∈ P,(1-g p))*Real.exp B:=by
    rw [prod_inv_distrib] at hB
    have h:=mul_le_mul_of_nonneg_left hB hpos.le
    rwa [mul_inv_cancel₀ hpos.ne'] at h
  have he:Real.exp (3*B) ≤ (∏ p ∈ P,(1-g p))*Real.exp (4*B):=by
    have h:=mul_le_mul_of_nonneg_right hmul (Real.exp_pos (3*B)).le
    rw [show 4*B = B+3*B by ring,Real.exp_add]
    nlinarith
  calc
    _ ≤ (∏ p ∈ P,(1-g p))+Real.exp (3*B)/(4:ℝ)^r:=
      xiJ P g r (fun p hp => ⟨(hg p hp).1,(hg p hp).2.le⟩) hsum
    _ ≤ (∏ p ∈ P,(1-g p))+((∏ p ∈ P,(1-g p))*Real.exp (4*B))/(4:ℝ)^r:=
      add_le_add le_rfl (div_le_div_of_nonneg_right he (by positivity))
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xjb (N:ℕ) :
    (∑ j ∈ range N,((j:ℝ)+1)/(2:ℝ)^j) = 4-2*((N:ℝ)+2)/(2:ℝ)^N:=by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    push_cast
    field_simp
    ring
theorem xjc (N:ℕ) :
    (∑ j ∈ range N,((j:ℝ)+1)/(2:ℝ)^j) ≤ 4:=by
  rw [xjb]
  have:0 ≤ 2*((N:ℝ)+2)/(2:ℝ)^N:=by positivity
  linarith
theorem xiY (N:ℕ) :
    (∑ j ∈ range N,1/(4:ℝ)^(j+1)) = (1-1/(4:ℝ)^N)/3:=by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    field_simp
    ring
theorem xja (N:ℕ):(∑ j ∈ range N,1/(4:ℝ)^(j+1)) ≤ 1:=by
  rw [xiY]
  have:0 ≤ 1/(4:ℝ)^N:=by positivity
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xiX {ι:Type*} [Fintype ι] (e:ι → ℝ)
    (he : ∀ i,0 ≤ e i):(∏ i,(1+e i)) ≤ Real.exp (∑ i,e i):=by
  calc
    _ ≤ ∏ i,Real.exp (e i):=Finset.prod_le_prod (fun i _ => by linarith [he i])
      (fun i _ => by simpa only [add_comm] using Real.add_one_le_exp (e i))
    _ = _:=(Real.exp_sum _ _).symm
theorem xiZ (N:ℕ):(∑ i:Fin N,1/(4:ℝ)^(i.val+1)) ≤ 1:=by
  rw [Fin.sum_univ_eq_sum_range (fun j:ℕ => 1/(4:ℝ)^(j+1)) N]
  exact xja N
theorem xiW (N:ℕ) (B:ℝ) :
    (∏ i:Fin N,(1+Real.exp (4*B)/(4:ℝ)^(i.val+1))) ≤ Real.exp (Real.exp (4*B)):=by
  have hs:(∑ i:Fin N,Real.exp (4*B)/(4:ℝ)^(i.val+1)) ≤ Real.exp (4*B):=by
    calc
      _ = Real.exp (4*B)*(∑ i:Fin N,1/(4:ℝ)^(i.val+1)):=by rw [mul_sum]; simp only [mul_one_div]
      _ ≤ _:=mul_le_of_le_one_right (Real.exp_pos _).le (xiZ N)
  exact (xiX (fun i:Fin N => Real.exp (4*B)/(4:ℝ)^(i.val+1))
    (fun i => by positivity)).trans (Real.exp_le_exp.mpr hs)
theorem xiV {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (g:ℕ → ℝ) (hg : ∀ i p,p ∈ P i → g p ≤ 1) :
    0 ≤ ∏ i,∏ p ∈ P i,(1-g p):=by
  apply prod_nonneg
  intro i _
  exact prod_nonneg (fun p hp => sub_nonneg.mpr (hg i p hp))
theorem xiA {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (g:ℕ → ℝ) (r:ι → ℕ) {B:ℝ}
    (hg : ∀ i p,p ∈ P i → 0 ≤ g p ∧ g p < 1)
    (hB : ∀ i,(∏ p ∈ P i,(1-g p)⁻¹) ≤ Real.exp B) :
    (∏ i,brunMean (P i) g (r i)) ≤
      (∏ i,∏ p ∈ P i,(1-g p)) * ∏ i,(1+Real.exp (4*B)/(4:ℝ)^(r i)):=by
  rw [← prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _
    exact xiK (P i) g (r i) (fun p hp => ⟨(hg i p hp).1,(hg i p hp).2.le⟩)
  · intro i _
    exact xiL (P i) g (r i) (hg i) (hB i)
theorem xiz (N:ℕ) (P:Fin N → Finset ℕ) (g:ℕ → ℝ) {B:ℝ}
    (hg : ∀ i p,p ∈ P i → 0 ≤ g p ∧ g p < 1)
    (hB : ∀ i,(∏ p ∈ P i,(1-g p)⁻¹) ≤ Real.exp B) :
    (∏ i,brunMean (P i) g (i.val+1)) ≤
      (∏ i,∏ p ∈ P i,(1-g p))*Real.exp (Real.exp (4*B)):=by
  exact (xiA P g (fun i => i.val+1) hg hB).trans
    (mul_le_mul_of_nonneg_left (xiW N B)
      (xiV P g (fun i p hp => (hg i p hp).2.le)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgs {P Q:Finset ℕ} {g:ℕ → ℝ} {κ A z a b R:ℝ}
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1)
    (hp : ∀ p ∈ P,0 < (p:ℝ)) (hκ:0 ≤ κ) (hA:0 ≤ A)
    (hd:xbJ P g κ A z) (hQP:Q ⊆ P)
    (ha:Real.log 2 ≤ a) (hab:a ≤ b) (hbz:b ≤ Real.log z) (hz:0 < z)
    (hQ : ∀ p ∈ Q,a ≤ Real.log p ∧ Real.log p ≤ b)
    (hR:0 < R) (hba:b ≤ R*a) :
    (∏ p ∈ Q,(1-g p)⁻¹) ≤ Real.exp (κ*Real.log R+A/Real.log 2):=by
  have h2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have ha0:0 < a:=h2.trans_le ha
  have hsub:Q ⊆ P.filter (fun p:ℕ => Real.exp a ≤ (p:ℝ) ∧ (p:ℝ) ≤ Real.exp b):=by
    intro p hq
    refine mem_filter.mpr ⟨hQP hq,?_,?_⟩
    · exact (Real.exp_le_exp.mpr (hQ p hq).1).trans_eq (Real.exp_log (hp p (hQP hq)))
    · exact (Real.exp_log (hp p (hQP hq))).symm.trans_le (Real.exp_le_exp.mpr (hQ p hq).2)
  calc
    _ ≤ ∏ p ∈ P.filter (fun p:ℕ => Real.exp a ≤ (p:ℝ) ∧ (p:ℝ) ≤ Real.exp b),(1-g p)⁻¹:=by
      apply prod_le_prod_of_subset_of_one_le hsub
      · intro p hq
        exact inv_nonneg.mpr (by linarith [(hg p (hQP hq)).2])
      · intro p hq _
        exact (one_le_inv₀ (by linarith [(hg p (mem_filter.mp hq).1).2])).mpr
          (by linarith [(hg p (mem_filter.mp hq).1).1])
    _ ≤ (Real.log (Real.exp b)/Real.log (Real.exp a))^κ *
        Real.exp (A/Real.log (Real.exp a)):=by
      apply hd
      · calc (2:ℝ) = Real.exp (Real.log 2):=(Real.exp_log (by norm_num)).symm
             _ ≤ _:=Real.exp_le_exp.mpr ha
      · exact Real.exp_le_exp.mpr hab
      · exact (Real.exp_le_exp.mpr hbz).trans_eq (Real.exp_log hz)
    _ ≤ R^κ*Real.exp (A/Real.log 2):=by
      simp only [Real.log_exp]
      apply mul_le_mul
      · exact Real.rpow_le_rpow (div_nonneg (ha0.le.trans hab) ha0.le)
          ((div_le_iff₀ ha0).mpr hba) hκ
      · exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hA h2 ha)
      · exact (Real.exp_pos _).le
      · exact Real.rpow_nonneg hR.le κ
    _ = _:=by rw [Real.rpow_def_of_pos hR,← Real.exp_add]; congr 1; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbt (P:Finset ℕ) (L:ℝ) (j:ℕ):Finset ℕ:=
  P.filter (fun p => L/(2:ℝ)^(j+1) < Real.log p ∧ Real.log p ≤ L/(2:ℝ)^j)
theorem xdC (P:Finset ℕ) (L:ℝ) (j:ℕ):xbt P L j ⊆ P:=
  filter_subset _ _
theorem xdm {L:ℝ} (hL:0 ≤ L) {i j:ℕ} (hij:i ≤ j) :
    L/(2:ℝ)^j ≤ L/(2:ℝ)^i:=by
  exact div_le_div_of_nonneg_left hL (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij)
theorem xiM (P:Finset ℕ) {L:ℝ} (hL:0 ≤ L) :
    Pairwise (fun i j:ℕ => Disjoint (xbt P L i) (xbt P L j)):=by
  intro i j hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi:=(mem_filter.mp hpi).2
  have hj:=(mem_filter.mp hpj).2
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (not_lt_of_ge (hj.2.trans (xdm hL hlt))) hi.1
  · exact (not_lt_of_ge (hi.2.trans (xdm hL hgt))) hj.1
theorem xef (P:Finset ℕ) {L:ℝ} (hL:0 ≤ L) (N:ℕ) :
    Pairwise (fun i j:Fin N => Disjoint (xbt P L i.val) (xbt P L j.val)):=by
  intro i j hij
  exact xiM P hL (fun h => hij (Fin.ext h))
theorem xiR (P:Finset ℕ) {L:ℝ} (hL:0 ≤ L) (N:ℕ)
    (hN : ∀ p ∈ P,L/(2:ℝ)^N < Real.log p) :
    xaP (fun j:Fin N => xbt P L j.val) =
      P.filter (fun p:ℕ => Real.log p ≤ L):=by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
    obtain ⟨hp,hlo,hhi⟩:=mem_filter.mp hi
    exact mem_filter.mpr ⟨hp,hhi.trans (by simpa using xdm hL (Nat.zero_le i.val))⟩
  · intro hp
    obtain ⟨hp,hpL⟩:=mem_filter.mp hp
    have hex : ∃ n:ℕ,L/(2:ℝ)^n < Real.log p:=⟨N,hN p hp⟩
    let n:=Nat.find hex
    have hn:L/(2:ℝ)^n < Real.log p:=Nat.find_spec hex
    have hnN:n ≤ N:=Nat.find_min' hex (hN p hp)
    have hn0:n ≠ 0:=by
      intro he
      simp only [he,pow_zero,div_one] at hn
      exact (not_lt_of_ge hpL) hn
    have hj:n-1 < N:=by omega
    have hjp:Real.log p ≤ L/(2:ℝ)^(n-1):=by
      exact le_of_not_gt (Nat.find_min hex (show n-1 < n by omega))
    apply mem_biUnion.mpr
    refine ⟨⟨n-1,hj⟩,mem_univ _,mem_filter.mpr ⟨hp,?_,hjp⟩⟩
    simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0)] using hn
theorem xjY (L:ℝ) : ∃ N:ℕ,L/(2:ℝ)^N < Real.log 2:=by
  have hlog:0 < Real.log 2:=Real.log_pos (by norm_num)
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt (L/Real.log 2) (by norm_num:(1:ℝ)<2)
  refine ⟨N,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  exact (div_lt_iff₀ hlog).mp hN |>.trans_eq (mul_comm _ _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xeJ {p:ℕ} (hp:p.Prime):Real.log 2 ≤ Real.log p:=
  Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
theorem xiN {P:Finset ℕ} {g:ℕ → ℝ} {κ A z L:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0 ≤ A)
    (hd:xbJ P g κ A z) (hz:2 ≤ z) (hL:0 ≤ L) (hLz:L ≤ Real.log z)
    (j:ℕ) :
    (∏ p ∈ xbt P L j,(1-g p)⁻¹) ≤ Real.exp (κ*Real.log 2+A/Real.log 2):=by
  let a:=max (Real.log 2) (L/(2:ℝ)^(j+1))
  let b:=max (Real.log 2) (L/(2:ℝ)^j)
  have ha0:0 ≤ a:=(Real.log_pos (by norm_num:(1:ℝ)<2)).le.trans (le_max_left _ _)
  have hb:b ≤ Real.log z:=max_le
    (Real.log_le_log (by norm_num) hz)
    ((xdm hL (Nat.zero_le j)).trans (by simpa using hLz))
  have hba:b ≤ 2*a:=by
    apply max_le
    · have:=le_max_left (Real.log 2) (L/(2:ℝ)^(j+1))
      dsimp [a] at ha0 ⊢
      linarith
    · have hh:L/(2:ℝ)^j = 2*(L/(2:ℝ)^(j+1)):=by rw [pow_succ]; field_simp
      rw [hh]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  apply xgs hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd (xdC P L j) (le_max_left _ _)
    (max_le_max le_rfl (xdm hL (Nat.le_succ j))) hb (by linarith) _ (by norm_num) hba
  intro p hp
  have hh:=mem_filter.mp hp
  exact ⟨max_le (xeJ (hP p hh.1).1) hh.2.1.le,hh.2.2.trans (le_max_right _ _)⟩
theorem xiS {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0 ≤ A)
    (hd:xbJ P g κ A z) (hz:2 ≤ z) :
    (∏ p ∈ P \ P.filter (fun p:ℕ => Real.log p ≤ Real.log z/8),(1-g p)⁻¹) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2):=by
  have hz0:0 < z:=by linarith
  have hlz:0 ≤ Real.log z:=Real.log_nonneg (by linarith)
  apply xgs (a:=max (Real.log 2) (Real.log z/8)) (b:=Real.log z) (R:=8)
    hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd sdiff_subset (le_max_left _ _)
    (max_le (Real.log_le_log (by norm_num) hz) (by linarith)) le_rfl hz0 _ (by norm_num) _
  · intro p hp
    have hh:=Finset.mem_sdiff.mp hp
    have hlo:Real.log z/8 ≤ Real.log p:=by
      have hn : ¬ Real.log p ≤ Real.log z/8:=fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩)
      linarith
    exact ⟨max_le (xeJ (hP p hh.1).1) hlo,
      Real.log_le_log (by exact_mod_cast (hP p hh.1).1.pos) (hP p hh.1).2⟩
  · have hh:=le_max_right (Real.log 2) (Real.log z/8)
    linarith
theorem xnz {P Q:Finset ℕ} {g:ℕ → ℝ} {C:ℝ}
    (hQP:Q ⊆ P) (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1)
    (hC:(∏ p ∈ P \ Q,(1-g p)⁻¹) ≤ C) :
    (∏ p ∈ Q,(1-g p)) ≤ C*(∏ p ∈ P,(1-g p)):=by
  have hpos:0 < ∏ p ∈ P,(1-g p):=prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hne:(∏ p ∈ P \ Q,(1-g p)) ≠ 0:=
    (prod_pos (fun p hp => by linarith [(hg p (Finset.mem_sdiff.mp hp).1).2])).ne'
  have heq:(∏ p ∈ P,(1-g p))*(∏ p ∈ P \ Q,(1-g p)⁻¹) = ∏ p ∈ Q,(1-g p):=by
    rw [prod_inv_distrib,← prod_sdiff hQP]
    field_simp
  calc
    _ = (∏ p ∈ P,(1-g p))*(∏ p ∈ P \ Q,(1-g p)⁻¹):=heq.symm
    _ ≤ (∏ p ∈ P,(1-g p))*C:=mul_le_mul_of_nonneg_left hC hpos.le
    _ = _:=mul_comm _ _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xiO (P:Finset ℕ) {L z:ℝ} (hL:0 ≤ L)
    (hscale:8*L ≤ Real.log z) (hz:0 < z) (hp : ∀ p ∈ P,0 < (p:ℝ)) (N:ℕ)
    (D:Fin N → Finset ℕ)
    (hD:D ∈ xbC (fun j:Fin N => xbt P L j.val) (fun j => j.val+1)) :
    (∏ p ∈ xaP D,p:ℕ) ≤ z:=by
  classical
  have hchoice:=(xdl _ _ D).mp hD
  have hd:(↑(univ:Finset (Fin N)):Set (Fin N)).PairwiseDisjoint D:=by
    intro i _ j _ hij
    exact (xef P hL N hij).mono (hchoice i).1 (hchoice j).1
  have hDP (p:ℕ) (hpu:p ∈ xaP D):p ∈ P:=by
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hpu
    exact xdC P L i.val ((hchoice i).1 hi)
  have hpos:0 < (∏ p ∈ xaP D,(p:ℝ)):=prod_pos (fun p hpu => hp p (hDP p hpu))
  have heq:((∏ p ∈ xaP D,p:ℕ):ℝ) = ∏ p ∈ xaP D,(p:ℝ):=by simp only [Nat.cast_prod]
  rw [heq]
  apply (Real.log_le_log_iff hpos hz).mp
  calc
    _ = ∑ i:Fin N,∑ p ∈ D i,Real.log p:=by
      rw [Real.log_prod (fun p hpu => (hp p (hDP p hpu)).ne'),xaP,sum_biUnion hd]
    _ ≤ ∑ i:Fin N,(2*((i.val:ℝ)+1))*(L/(2:ℝ)^i.val):=by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ _p ∈ D i,L/(2:ℝ)^i.val:=by
          apply sum_le_sum
          intro p hpi
          exact (mem_filter.mp ((hchoice i).1 hpi)).2.2
        _ = (D i).card*(L/(2:ℝ)^i.val):=by simp
        _ ≤ _:=mul_le_mul_of_nonneg_right (by exact_mod_cast (hchoice i).2) (by positivity)
    _ = 2*L*(∑ j ∈ range N,((j:ℝ)+1)/(2:ℝ)^j):=by
      rw [Fin.sum_univ_eq_sum_range (fun i:ℕ => (2*((i:ℝ)+1))*(L/(2:ℝ)^i)) N,mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ 2*L*4:=mul_le_mul_of_nonneg_left (xjc N) (by positivity)
    _ ≤ Real.log z:=by linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xdD (κ A:ℝ):ℝ:=
  Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))+(κ*Real.log 8+A/Real.log 2))
theorem xiQ {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0 ≤ A)
    (hd:xbJ P g κ A z) (hz:2 ≤ z) (N:ℕ)
    (hN : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i:Fin N,∏ p ∈ xbt P (Real.log z/8) i.val,(1-g p)) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p ∈ P,(1-g p)):=by
  have hL:0 ≤ Real.log z/8:=div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have hdj:(↑(univ:Finset (Fin N)):Set (Fin N)).PairwiseDisjoint
      (fun i:Fin N => xbt P (Real.log z/8) i.val):=by
    intro i _ j _ hij
    exact xef P hL N hij
  rw [← prod_biUnion hdj]
  change (∏ p ∈ xaP (fun i:Fin N => xbt P (Real.log z/8) i.val),(1-g p)) ≤ _
  rw [xiR P hL N hN]
  exact xnz (filter_subset _ _) hg (xiS hP hg hκ hA hd hz)
theorem xiP {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0 ≤ A)
    (hd:xbJ P g κ A z) (hz:2 ≤ z) (N:ℕ)
    (hN : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i:Fin N,brunMean (xbt P (Real.log z/8) i.val) g (i.val+1)) ≤
      xdD κ A*(∏ p ∈ P,(1-g p)):=by
  have hlog:0 ≤ Real.log z:=Real.log_nonneg (by linarith)
  have hL:0 ≤ Real.log z/8:=by positivity
  have hLz:Real.log z/8 ≤ Real.log z:=by linarith
  calc
    _ ≤ (∏ i:Fin N,∏ p ∈ xbt P (Real.log z/8) i.val,(1-g p))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))):=by
      apply xiz
      · intro i p hp
        exact hg p (xdC _ _ _ hp)
      · intro i
        exact xiN hP hg hκ hA hd hz hL hLz i.val
    _ ≤ (Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p ∈ P,(1-g p)))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))):=
      mul_le_mul_of_nonneg_right (xiQ hP hg hκ hA hd hz N hN) (Real.exp_pos _).le
    _ = _:=by
      conv_rhs => rw [xdD,Real.exp_add]
      ring
theorem xfH:PublishedInputs.xaw:=by
  intro κ A hκ hA
  refine ⟨xdD κ A,Real.exp_pos _,?_⟩
  intro X _ P E w M z g hz hM hw hP hg hd
  have hlog:0 ≤ Real.log z:=Real.log_nonneg (by linarith)
  have hL:0 ≤ Real.log z/8:=by positivity
  obtain ⟨N,hN⟩:=xjY (Real.log z/8)
  have hNP : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p:=
    fun p hp => hN.trans_le (xeJ (hP p hp).1)
  have hpop:=xiF P (fun i:Fin N => xbt P (Real.log z/8) i.val)
    (fun i => i.val+1) (xef P hL N)
    (fun i => xdC _ _ _) E w hw M z g
    (fun D hD => xiO P hL (by linarith) (by linarith)
      (fun p hp => by exact_mod_cast (hP p hp).1.pos) N D hD)
  apply hpop.trans
  apply add_le_add _ le_rfl
  calc
    _ ≤ M*(xdD κ A*(∏ p ∈ P,(1-g p))):=
      mul_le_mul_of_nonneg_left (xiP hP hg hκ.le hA hd hz N hNP) hM
    _ = _:=by ring
end JointDickman
end OAI
open OAI.JointDickman Filter Topology Finset OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1

set_option maxHeartbeats 600000 in
private theorem moment_ident :
    moments.choose = fun B L t C T =>
      xce B L t C (xbM B T):=
  moments.choose_spec

set_option maxHeartbeats 800000 in
theorem OMA.solution:OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1.H1:=by
  intro hsd hmp hmr
  rw [moment_ident]
  exact ⟨xnV xfH hsd hmr hmp,
    xnW xfH hmr⟩
