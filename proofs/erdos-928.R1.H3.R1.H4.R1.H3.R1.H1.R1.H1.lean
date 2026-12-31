import OMAReductions.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H1_R1
/-!
改编自 OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15 的 JointDickman。
使用截范数采样、行矩界和算术核的逼近。
-/
namespace OAI
namespace JointDickman
open ArithmeticFunction Finset
noncomputable def xbH (z:ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if Squarefree n then z^cardFactors n else 0,by simp⟩
noncomputable def xaC (E:Finset ℕ) (z:ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if Disjoint n.primeFactors E then xbH z n else 0,by simp⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
namespace PublishedInputs
def xah:Prop:=
  ∃ M C:ℝ,0 ≤ C ∧ ∀ x:ℝ,2 ≤ x →
    |(∑ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ)) -
      Real.log (Real.log x) - M| ≤ C/Real.log x
end PublishedInputs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Asymptotics
open scoped Topology
noncomputable def xaD:ℝ:=(1 - Real.log 2)/2
noncomputable def xas (τ:ℝ):ℝ:=xaD+τ*Real.log 2
noncomputable def xaN:ℝ:=1/1000
theorem xjt:0 < xaN:=by norm_num [xaN]
theorem xkg:0 < xaD:=by
  have h:=Real.log_two_lt_d9
  unfold xaD
  linarith
theorem xfg:Monotone xas:=by
  intro a b hab
  unfold xas
  have hmul:=mul_le_mul_of_nonneg_right hab
    (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  linarith
theorem xju :
    2*xas xaN < (32/100:ℝ) ∧
      (7/100:ℝ) < 1 - 6*xas xaN ∧
      (229/1000:ℝ) < 1 - 5*xas xaN:=by
  have hlo:=Real.log_two_gt_d9
  have hhi:=Real.log_two_lt_d9
  unfold xas xaD xaN
  constructor
  · linarith
  constructor <;> linarith
theorem xkh {τ:ℝ} (hτ:τ ≤ xaN) :
    2*xas τ < (32/100:ℝ) ∧
      (7/100:ℝ) < 1 - 6*xas τ ∧
      (229/1000:ℝ) < 1 - 5*xas τ:=by
  have hm:=xfg hτ
  obtain ⟨h₂,h₆,h₅⟩:=xju
  constructor
  · linarith
  constructor <;> linarith
theorem xcP {a b:ℝ} (hab:a < b) :
    Tendsto (fun B:ℝ => B^a/B^b) atTop (𝓝 0):=by
  have h:=tendsto_rpow_neg_atTop (sub_pos.mpr hab)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
  rw [← Real.rpow_sub hB]
  congr 1
  ring
theorem xdm {k:ℕ} (hk:k < 1000) :
    Tendsto (fun B:ℝ => B^k/B^(1000:ℕ)) atTop (𝓝 0):=by
  have h:(k:ℝ) < (1000:ℝ):=by exact_mod_cast hk
  have hlim:=xcP h
  change Tendsto (fun B:ℝ => B^(k:ℝ)/B^((1000:ℕ):ℝ))
    atTop (𝓝 0) at hlim
  simpa only [Real.rpow_natCast] using hlim
theorem xdl (r:ℝ) {s:ℝ} (hs:0 < s) :
    Tendsto (fun B:ℝ => (Real.log B)^r/B^s) atTop (𝓝 0):=
  (isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology BigOperators
noncomputable def xap (N y:ℝ):Finset ℕ:=
  (Nat.primesLE ⌊N⌋₊).filter (fun p => y < (p:ℝ))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xbn (x:ℝ):ℝ:=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊,1/(p:ℝ)
theorem xcR (N:ℕ) :
    Nat.primesLE N = (Icc 2 N).filter Nat.Prime:=by
  apply Finset.ext
  intro p
  simp only [Nat.mem_primesLE,mem_filter,mem_Icc]
  constructor
  · rintro ⟨hle,hp⟩
    exact ⟨⟨hp.two_le,hle⟩,hp⟩
  · rintro ⟨⟨_,hle⟩,hp⟩
    exact ⟨hle,hp⟩
theorem xiR
    (hM:PublishedInputs.xah) :
    ∃ M:ℝ,Tendsto (fun x:ℝ => xbn x - Real.log (Real.log x))
      atTop (𝓝 M):=by
  obtain ⟨M,C,_,hC⟩:=hM
  refine ⟨M,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hlim:Tendsto (fun x:ℝ => C/Real.log x) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  simpa [Real.norm_eq_abs,xbn,xcR] using hC x hx
theorem xhQ {N y:ℝ} (hy:0 ≤ y) :
    xap N y = Nat.primesLE ⌊N⌋₊ \ Nat.primesLE ⌊y⌋₊:=by
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff]
  simp only [xap,Finset.mem_filter,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpN,hp⟩,hpy⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    rintro ⟨hpy',_⟩
    exact (not_le_of_gt hpy) ((Nat.le_floor_iff hy).mp hpy')
  · rintro ⟨⟨hpN,hp⟩,hnot⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    by_contra h
    exact hnot ⟨Nat.le_floor (le_of_not_gt h),hp⟩
theorem xeq {N y:ℝ} (hy:0 ≤ y) (hyN:y ≤ N) :
    (∑ p ∈ xap N y,1/(p:ℝ)) = xbn N - xbn y:=by
  have hsub:Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊N⌋₊:=by
    intro p hp
    obtain ⟨hpy,hp⟩:=Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpy.trans (Nat.floor_mono hyN),hp⟩
  rw [xhQ hy]
  exact eq_sub_of_add_eq (sum_sdiff hsub)
namespace PublishedInputs
end PublishedInputs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def xae {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (S:Finset α):ℝ:=
  (∏ p ∈ S,q p) * ∏ p ∈ P \ S,(1 - q p)
theorem xbv {α:Type*} [DecidableEq α]
    {P S:Finset α} {q:α → ℝ} (hS:S ⊆ P)
    (hq : ∀ p ∈ P,0 ≤ q p ∧ q p ≤ 1) :
    0 ≤ xae P q S:=by
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun p hp => (hq p (hS hp)).1)
  · exact Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hq p
      (Finset.mem_sdiff.mp hp).1).2)
theorem xct {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) :
    ∑ S ∈ P.powerset,xae P q S = 1:=by
  simp only [xae]
  rw [← Finset.prod_add]
  simp
theorem xcu {α:Type*} [DecidableEq α]
    (P:Finset α) (q v:α → ℝ) :
    ∑ S ∈ P.powerset,xae P q S*(∏ p ∈ S,v p) =
      ∏ p ∈ P,(1 - q p+q p*v p):=by
  calc
    _ = ∑ S ∈ P.powerset,
        (∏ p ∈ S,q p*v p) * ∏ p ∈ P \ S,(1 - q p):=by
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.prod_mul_distrib]
      unfold xae
      ring
    _ = _:=by rw [← Finset.prod_add]; congr 1; ext p; ring
theorem xcC {P:Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    {S T:Finset ℕ} (hS:S ⊆ P) (hT:T ⊆ P)
    (heq:(∏ p ∈ S,p) = ∏ p ∈ T,p):S = T:=by
  have hSF:=Nat.primeFactors_prod (fun p hp => hP p (hS hp))
  have hTF:=Nat.primeFactors_prod (fun p hp => hP p (hT hp))
  rw [← hSF,← hTF,heq]
noncomputable def xbZ (P:Finset ℕ) (z:ℝ) (n:ℕ):ℝ:=
  ∑ S ∈ P.powerset,if (∏ p ∈ S,p) = n then
    xae P (fun p => z/p) S else 0
theorem xiO {P S:Finset ℕ} (z:ℝ)
    (hP : ∀ p ∈ P,p.Prime) (hS:S ⊆ P) :
    xbZ P z (∏ p ∈ S,p) =
      xae P (fun p => z/p) S:=by
  classical
  unfold xbZ
  rw [Finset.sum_eq_single S]
  · simp
  · intro T hT hTS
    have hne:(∏ p ∈ T,p) ≠ ∏ p ∈ S,p:=
      fun heq => hTS (xcC hP (Finset.mem_powerset.mp hT) hS heq)
    simp [hne]
  · intro hn
    exact False.elim (hn (Finset.mem_powerset.mpr hS))
theorem xiQ {P:Finset ℕ} (z:ℝ) (n:ℕ)
    (hn:n ∉ P.powerset.image (fun S => ∏ p ∈ S,p)) :
    xbZ P z n = 0:=by
  classical
  apply Finset.sum_eq_zero
  intro S hS
  have hne:(∏ p ∈ S,p) ≠ n:=fun heq =>
    hn (Finset.mem_image.mpr ⟨S,hS,heq⟩)
  simp [hne]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def xbX {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    (a : ∀ i,Ω i → ℝ) (x : ∀ i,Ω i):ℝ:=∏ i,a i (x i)
theorem xht {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    (a : ∀ i,Ω i → ℝ) (ha : ∀ i x,0 ≤ a i x) (x : ∀ i,Ω i) :
    0 ≤ xbX a x:=
  Finset.prod_nonneg (fun i _ => ha i (x i))
theorem xhu {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    [∀ i,Fintype (Ω i)] (a : ∀ i,Ω i → ℝ)
    (ha : ∀ i,∑ x,a i x = 1) : ∑ x,xbX a x = 1:=by
  classical
  unfold xbX
  rw [← Fintype.prod_sum]
  simp only [ha,Finset.prod_const_one]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xdt (Q:Finset ℕ) {N:ℕ} (hN:N ≠ 0)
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
theorem xez {x:ℝ} (hx:0 ≤ x) (hxhalf:x ≤ 1/2) :
    |Real.log (1 - x)+x| ≤ 2*x^2:=by
  have habs : |x| < 1:=by rw [abs_of_nonneg hx]; linarith
  have h:=Real.abs_log_sub_add_sum_range_le habs 1
  have hbase : |Real.log (1 - x)+x| ≤ x^2/(1 - x):=by
    simpa [abs_of_nonneg hx,add_comm] using h
  have hden:0 < 1 - x:=by linarith
  apply hbase.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith [sq_nonneg x,mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2*x by linarith)]
theorem xhv {ι:Type*} (P:Finset ι) (x:ι → ℝ)
    (hx : ∀ i ∈ P,0 ≤ x i ∧ x i ≤ 1/2) :
    |Real.log (∏ i ∈ P,(1 - x i)) + ∑ i ∈ P,x i| ≤ 2 * ∑ i ∈ P,(x i)^2:=by
  rw [Real.log_prod (fun i hi => by linarith [(hx i hi).2]),← sum_add_distrib]
  calc
    _ ≤ ∑ i ∈ P,|Real.log (1 - x i)+x i|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ P,2*(x i)^2:=sum_le_sum fun i hi =>
      xez (hx i hi).1 (hx i hi).2
    _ = _:=(mul_sum _ _ _).symm
theorem xiT (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) {N:ℕ} (hN:N ≠ 0)
    (hcut : ∀ p ∈ P,N < p) :
    |Real.log (∏ p ∈ P,(1 - z/(p:ℝ)))+z * ∑ p ∈ P,1/(p:ℝ)| ≤
      2*z^2/(N:ℝ):=by
  have hx (p:ℕ) (hp:p ∈ P):0 ≤ z/(p:ℝ) ∧ z/(p:ℝ) ≤ 1/2:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).pos
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hP p hp).two_le
    exact ⟨div_nonneg hz hp0.le,(div_le_iff₀ hp0).mpr (by linarith)⟩
  have h:=xhv P (fun p => z/(p:ℝ)) hx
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
        (mul_le_mul_of_nonneg_left (xdt P hN hcut) (sq_nonneg z))
        (by norm_num)
    _ = _:=by ring
theorem xen {ι:Type*} (P:Finset ι) (x:ι → ℝ)
    (hx : ∀ i ∈ P,0 ≤ x i ∧ x i ≤ 1/2) :
    (∏ i ∈ P,(1 - x i)⁻¹) ≤ Real.exp (2 * ∑ i ∈ P,x i):=by
  have hpoint (i:ι) (hi:i ∈ P):(1 - x i)⁻¹ ≤ Real.exp (2*x i):=by
    have hpos:0 < 1 - x i:=by linarith [(hx i hi).2]
    have herr:=xez (hx i hi).1 (hx i hi).2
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
noncomputable def xay (P:Finset ℕ) (z:ℝ):ℝ:=
  ∏ p ∈ P,(1 - z/(p:ℝ))
theorem xeK
    (hM:PublishedInputs.xah) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ X Y:ℝ,2 ≤ X → X ≤ Y →
      |(∑ p ∈ xap Y X,1/(p:ℝ)) -
        (Real.log (Real.log Y) - Real.log (Real.log X))| ≤
        C/Real.log Y+C/Real.log X:=by
  obtain ⟨M,C,hC,hbound⟩:=hM
  refine ⟨C,hC,fun X Y hX hXY => ?_⟩
  have hY:2 ≤ Y:=hX.trans hXY
  have h₁ : |xbn X - Real.log (Real.log X) - M| ≤ C/Real.log X:=by
    simpa [xbn,xcR] using hbound X hX
  have h₂ : |xbn Y - Real.log (Real.log Y) - M| ≤ C/Real.log Y:=by
    simpa [xbn,xcR] using hbound Y hY
  rw [xeq (by linarith) hXY]
  calc
    _ = |(xbn Y - Real.log (Real.log Y) - M) -
        (xbn X - Real.log (Real.log X) - M)|:=by congr 1; ring
    _ ≤ |xbn Y - Real.log (Real.log Y) - M| +
        |xbn X - Real.log (Real.log X) - M|:=abs_sub _ _
    _ ≤ _:=add_le_add h₂ h₁
theorem xiL
    (hM:PublishedInputs.xah) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ (N:ℕ) (Y z:ℝ),2 ≤ N → (N:ℝ) ≤ Y →
      0 ≤ z → z ≤ 1 →
      |Real.log (xay (xap Y N) z) +
        z*Real.log (Real.log Y/Real.log N)| ≤
        2*z^2/(N:ℝ)+z*(C/Real.log Y+C/Real.log N):=by
  obtain ⟨C,hC,hinterval⟩:=xeK hM
  refine ⟨C,hC,fun N Y z hN hNY hz hz1 => ?_⟩
  have hNreal:(2:ℝ) ≤ N:=by exact_mod_cast hN
  have hlogN:0 < Real.log N:=Real.log_pos (by linarith)
  have hlogY:0 < Real.log Y:=Real.log_pos (by linarith)
  have hP : ∀ p ∈ xap Y (N:ℝ),p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hcut : ∀ p ∈ xap Y (N:ℝ),N < p:=by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2
  have h₁:=xiT (xap Y N) hP hz hz1
    (show N ≠ 0 by omega) hcut
  have h₂:=hinterval (N:ℝ) Y hNreal hNY
  have hlog:Real.log (Real.log Y/Real.log N) =
      Real.log (Real.log Y) - Real.log (Real.log N):=
    Real.log_div hlogY.ne' hlogN.ne'
  let S:=∑ p ∈ xap Y (N:ℝ),1/(p:ℝ)
  change |Real.log (xay (xap Y N) z)+z*Real.log (Real.log Y/Real.log N)| ≤ _
  calc
    _ = |(Real.log (xay (xap Y N) z)+z*S) +
        z*(Real.log (Real.log Y/Real.log N) - S)|:=by congr 1; ring
    _ ≤ |Real.log (xay (xap Y N) z)+z*S| +
        |z*(Real.log (Real.log Y/Real.log N) - S)|:=abs_add_le _ _
    _ ≤ 2*z^2/(N:ℝ)+z*(C/Real.log Y+C/Real.log N):=by
      apply add_le_add h₁
      rw [abs_mul,abs_of_nonneg hz,abs_sub_comm,hlog]
      exact mul_le_mul_of_nonneg_left h₂ hz
theorem xiM
    (hM:PublishedInputs.xah)
    (N:ℕ → ℕ) (Y:ℕ → ℝ) (hN:Tendsto N atTop atTop)
    (hY:Tendsto Y atTop atTop) (hNY : ∀ᶠ B in atTop,(N B:ℝ) ≤ Y B)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) :
    Tendsto (fun B => xay (xap (Y B) (N B)) z *
      (Real.log (Y B)/Real.log (N B))^z) atTop (𝓝 1):=by
  obtain ⟨C,_,hbound⟩:=xiL hM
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
  let E:=fun B => Real.log (xay (xap (Y B) (N B)) z) +
    z*Real.log (Real.log (Y B)/Real.log (N B))
  have hE:Tendsto E atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
    filter_upwards [hN.eventually (eventually_ge_atTop 2),hNY] with B hNB hNYB
    simpa [E,Real.norm_eq_abs] using hbound (N B) (Y B) z hNB hNYB hz hz1
  have hexp:=Real.continuous_exp.continuousAt.tendsto.comp hE
  have heq:(fun B => Real.exp (E B)) =ᶠ[atTop]
      (fun B => xay (xap (Y B) (N B)) z *
        (Real.log (Y B)/Real.log (N B))^z):=by
    filter_upwards [hN.eventually (eventually_ge_atTop 2),hNY] with B hNB hNYB
    have hN2:(2:ℝ) ≤ N B:=by exact_mod_cast hNB
    have hlogN:0 < Real.log (N B):=Real.log_pos (by linarith)
    have hlogY:0 < Real.log (Y B):=Real.log_pos (by linarith)
    have hprod:0 < xay (xap (Y B) (N B)) z:=by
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
noncomputable def xbz (P:Finset ℕ) (q:ℕ → ℝ) (S:Finset ℕ):ℝ:=
  (∏ p ∈ P,(1 - q p)) * ∏ p ∈ S,q p
theorem xke {P S:Finset ℕ} (q:ℕ → ℝ) (hS:S ⊆ P) :
    xbz P q S = xae P q S * ∏ p ∈ S,(1 - q p):=by
  unfold xbz xae
  rw [← prod_sdiff hS (f:=fun p => 1 - q p)]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset ArithmeticFunction
theorem xeI (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
    Squarefree (∏ p ∈ S,p):=by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
  · exact fun p hp => (hS p hp).squarefree
theorem xcQ (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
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
theorem xkd {P S E:Finset ℕ} (z:ℝ)
    (hP : ∀ p ∈ P,p.Prime) (hS:S ⊆ P) (hE:Disjoint S E) :
    xbz P (fun p => z/p) S =
      xay P z*xaC E z (∏ p ∈ S,p)/(∏ p ∈ S,p:ℕ):=by
  have hSP : ∀ p ∈ S,p.Prime:=fun p hp => hP p (hS hp)
  have hrough:xaC E z (∏ p ∈ S,p) = z^S.card:=by
    simp only [xaC,ArithmeticFunction.coe_mk,Nat.primeFactors_prod hSP,
      hE,if_pos,xbH,xeI S hSP,
      xcQ S hSP]
  rw [hrough]
  simp only [xbz,xay,prod_div_distrib,prod_const,Nat.cast_prod]
  ring
noncomputable def xcZ (P:Finset ℕ) (z:ℝ) (n:ℕ):ℝ:=
  ∑ S ∈ P.powerset,if (∏ p ∈ S,p) = n then
    xbz P (fun p => z/p) S else 0
theorem xff {P S:Finset ℕ} (z:ℝ)
    (hP : ∀ p ∈ P,p.Prime) (hS:S ⊆ P) :
    xcZ P z (∏ p ∈ S,p) = xbz P (fun p => z/p) S:=by
  classical
  unfold xcZ
  rw [sum_eq_single S]
  · simp
  · intro T hT hTS
    have hne:(∏ p ∈ T,p) ≠ ∏ p ∈ S,p:=
      fun heq => hTS (xcC hP (mem_powerset.mp hT) hS heq)
    simp [hne]
  · intro hn
    exact False.elim (hn (mem_powerset.mpr hS))
theorem xkb {P:Finset ℕ} (z:ℝ) (n:ℕ)
    (hn:n ∉ P.powerset.image (fun S => ∏ p ∈ S,p)) :
    xcZ P z n = 0:=by
  classical
  apply sum_eq_zero
  intro S hS
  have hne:(∏ p ∈ S,p) ≠ n:=fun heq => hn (mem_image.mpr ⟨S,hS,heq⟩)
  simp [hne]
theorem xkc {U:ℝ} {N n:ℕ}
    (hnU:(n:ℝ) ≤ U) (z:ℝ) :
    xcZ (xap U N) z n =
      xay (xap U N) z*xaC (Nat.primesLE N) z n/n:=by
  classical
  let P:=xap U N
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
    rw [← hSn,xff z hP hS]
    exact xkd z hP hS hd
  · rw [xkb z n hn]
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
      · simp [xaC,hd,xbH,hsq]
    · simp [xaC,hd]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Asymptotics
open scoped Topology
def xad (B:ℕ):ℕ:=B^1000
noncomputable def xbi (B:ℕ):ℝ:=Real.exp (4*(B:ℝ))
noncomputable def xaj (B:ℕ):ℝ:=
  (B:ℝ)/(1000*Real.log B)
noncomputable def xaa (B:ℕ):Finset ℕ:=
  xap (xbi B) (xad B)
theorem xbU:Tendsto xad atTop atTop:=
  tendsto_pow_atTop (by norm_num:(1000:ℕ) ≠ 0)
theorem xfC:Tendsto xbi atTop atTop:=
  Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:(0:ℝ) < 4))
theorem xfz :
    ∀ᶠ B in atTop,(xad B:ℝ) ≤ xbi B:=by
  have h:=(isLittleO_pow_exp_pos_mul_atTop 1000 (by norm_num:(0:ℝ) < 4)).def
    (by norm_num:(0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with B hB
  have hpow:(0:ℝ) ≤ (B:ℝ)^1000:=pow_nonneg (Nat.cast_nonneg B) _
  simpa only [Real.norm_eq_abs,abs_of_nonneg hpow,
    abs_of_pos (Real.exp_pos _),one_mul,xad,xbi,
    Nat.cast_pow] using hB
theorem xcg {B:ℕ} (hB:1 < B):0 < xaj B:=by
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  exact div_pos (by linarith) (mul_pos (by norm_num) (Real.log_pos hBreal))
theorem xdE:Tendsto xaj atTop atTop:=by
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
theorem xfD (B:ℕ) :
    Real.log (xbi B)/Real.log (xad B) =
      4*xaj B:=by
  simp only [xbi,Real.log_exp,xad,Nat.cast_pow,
    Real.log_pow,xaj]
  ring
theorem xdG
    (hM:PublishedInputs.xah)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) :
    Tendsto (fun B => xay (xaa B) z *
      xaj B^z) atTop (𝓝 ((4:ℝ)^(-z))):=by
  have h:=xiM hM xad xbi
    xbU xfC xfz hz hz1
  simp_rw [xfD] at h
  have hdiv:=h.div_const ((4:ℝ)^z)
  have heq:(fun B => xay (xap (xbi B)
      (xad B)) z*(4*xaj B)^z/(4:ℝ)^z)
      =ᶠ[atTop] (fun B => xay (xaa B) z*xaj B^z):=by
    filter_upwards [eventually_gt_atTop 1] with B hB
    rw [Real.mul_rpow (by norm_num:(0:ℝ) ≤ 4) (xcg hB).le]
    change _ = xay (xap (xbi B) (xad B)) z*_
    have hfour:(4:ℝ)^z ≠ 0:=(Real.rpow_pos_of_pos (by norm_num) z).ne'
    field_simp
  simpa [Real.rpow_neg (by norm_num:(0:ℝ) ≤ 4)] using hdiv.congr' heq
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xan (B:ℕ) : ∀ p ∈ xaa B,p.Prime:=by
  intro p hp
  exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
theorem xcF {B:ℕ} (hB:1 < B) :
    xaj B*Real.log (xad B) = B:=by
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  have hlog:Real.log B ≠ 0:=(Real.log_pos hBreal).ne'
  simp only [xaj,xad,Nat.cast_pow,Real.log_pow]
  norm_num
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xfL (P Q:Finset ℕ) (q:ℕ → ℝ) (s:ℝ) :
    (∑ S ∈ P.powerset,xae P q S*Real.exp (s*(S ∩ Q).card)) =
      ∏ p ∈ P ∩ Q,(1 - q p+q p*Real.exp s):=by
  classical
  have hv (S:Finset ℕ):(∏ p ∈ S,if p ∈ Q then Real.exp s else 1) =
      Real.exp (s*(S ∩ Q).card):=by
    rw [← prod_filter,prod_const,← Real.exp_nat_mul]
    have hf:S.filter (fun p => p ∈ Q) = S ∩ Q:=by ext p; simp
    rw [hf]
    congr 1
    ring
  have h:=xcu P q (fun p => if p ∈ Q then Real.exp s else 1)
  simp_rw [hv] at h
  rw [h]
  have heq (p:ℕ):1 - q p+q p*(if p ∈ Q then Real.exp s else 1) =
      if p ∈ Q then 1 - q p+q p*Real.exp s else 1:=by
    by_cases hp:p ∈ Q <;> simp [hp]
  simp_rw [heq]
  rw [← prod_filter]
  congr 1
theorem xfM (P Q:Finset ℕ)
    (q:ℕ → ℝ) (s:ℝ) (hq : ∀ p ∈ P,0 ≤ q p ∧ q p ≤ 1) :
    (∑ S ∈ P.powerset,xae P q S*Real.exp (s*(S ∩ Q).card)) ≤
      Real.exp ((Real.exp s - 1) * ∑ p ∈ P ∩ Q,q p):=by
  rw [xfL]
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
theorem xfN (P Q:Finset ℕ)
    (q:ℕ → ℝ) (s r:ℝ) (hq : ∀ p ∈ P,0 ≤ q p ∧ q p ≤ 1) :
    (∑ S ∈ P.powerset,if s*r ≤ s*(S ∩ Q).card then xae P q S else 0) ≤
      Real.exp (-s*r+(Real.exp s - 1) * ∑ p ∈ P ∩ Q,q p):=by
  classical
  have hmark:Real.exp (s*r) *
      (∑ S ∈ P.powerset,if s*r ≤ s*(S ∩ Q).card then xae P q S else 0) ≤
        ∑ S ∈ P.powerset,xae P q S*Real.exp (s*(S ∩ Q).card):=by
    rw [mul_sum]
    apply sum_le_sum
    intro S hS
    have hmass:=xbv (mem_powerset.mp hS) hq
    split_ifs with h
    · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hmass
    · simpa only [mul_zero] using mul_nonneg hmass (Real.exp_pos _).le
  have h:=mul_le_mul_of_nonneg_left
    (hmark.trans (xfM P Q q s hq)) (Real.exp_pos (-s*r)).le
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
noncomputable def xat (B:ℕ):ℝ:=
  Real.log (xad B)*xaj B^(1/2:ℝ)
noncomputable def xak (B n:ℕ):ℝ:=
  xat B*xaC (Nat.primesLE (xad B)) (1/2) n
theorem xbW (B:ℕ):0 ≤ xat B:=by
  unfold xat
  exact mul_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg
    (div_nonneg (Nat.cast_nonneg B) (mul_nonneg (by norm_num) (Real.log_natCast_nonneg B))) _)
theorem xbl (B n:ℕ):0 ≤ xak B n:=by
  have hs:=xbW B
  unfold xak xaC xbH
  simp only [ArithmeticFunction.coe_mk]
  split_ifs <;> positivity
theorem xgR : ∀ᶠ B:ℕ in atTop,xat B ≤ B:=by
  filter_upwards [xdE.eventually_ge_atTop 1,eventually_gt_atTop 1] with B hR hB
  have hp:xaj B^(1/2:ℝ) ≤ xaj B:=by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hR (by norm_num:(1/2:ℝ) ≤ 1))
  calc
    xat B ≤ Real.log (xad B)*xaj B:=
      mul_le_mul_of_nonneg_left hp (Real.log_natCast_nonneg _)
    _ = B:=by rw [mul_comm,xcF hB]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
def xaS (Z:ℕ):Finset ℕ:=(Nat.primesLE Z).filter (fun p => 6 ≤ p)
noncomputable def xbo (P p:ℕ):ℝ:=if p ≤ P then 0 else 1/2
noncomputable def xaM (P p:ℕ):ℝ:=(1 - xbo P p)/p
theorem xbS (P p:ℕ) :
    0 ≤ xbo P p ∧ xbo P p ≤ 1:=by
  unfold xbo
  split_ifs <;> norm_num
theorem xcp (P p:ℕ) (hp:p.Prime) :
    0 ≤ xaM P p ∧ xaM P p ≤ 1/(p:ℝ) ∧
      xaM P p ≤ 1:=by
  have hp1:(1:ℝ) ≤ p:=by exact_mod_cast hp.one_le
  have hp0:(0:ℝ) < p:=by linarith
  have hθ:=xbS P p
  have hle:xaM P p ≤ 1/(p:ℝ):=by
    unfold xaM
    exact div_le_div_of_nonneg_right (by linarith) hp0.le
  exact ⟨div_nonneg (by linarith) hp0.le,hle,
    hle.trans ((div_le_one hp0).mpr hp1)⟩
theorem xjr {P Z:ℕ} (hPZ:P ≤ Z) :
    (∑ p ∈ Nat.primesLE Z,xaM P p) = (1/2:ℝ) *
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
  have heq (p:ℕ):xaM P p = (1/2:ℝ)*(1/(p:ℝ)) +
      (1/2:ℝ)*(if p ≤ P then 1/(p:ℝ) else 0):=by
    unfold xaM xbo
    split_ifs <;> ring
  simp_rw [heq]
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,hfilter]
  ring
theorem xjq (P Z:ℕ) :
    (∑ p ∈ Nat.primesLE Z,xaM P p) ≤
      (∑ p ∈ xaS Z,xaM P p)+6:=by
  classical
  let S:=(Nat.primesLE Z).filter (fun p => ¬6 ≤ p)
  have hcard:S.card ≤ 6:=by
    apply le_trans (card_le_card (show S ⊆ range 6 from fun p hp =>
      mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp hp).2)))
    simp
  have hsum:(∑ p ∈ S,xaM P p) ≤ 6:=by
    calc
      _ ≤ ∑ _p ∈ S,(1:ℝ):=sum_le_sum (fun p hp =>
        (xcp P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
      _ = S.card:=by simp
      _ ≤ 6:=by exact_mod_cast hcard
  have heq:=sum_filter_add_sum_filter_not (Nat.primesLE Z) (fun p => 6 ≤ p)
    (xaM P)
  change (∑ p ∈ xaS Z,xaM P p)+(∑ p ∈ S,xaM P p) = _ at heq
  linarith
noncomputable def xbG (P Z:ℕ):ℝ:=
  ∏ p ∈ xaS Z,(1 - xaM P p)
theorem xjp
    (hM:PublishedInputs.xah) :
    ∃ C:ℝ,0 < C ∧ ∀ P Z:ℕ,2 ≤ P → P ≤ Z →
      xbG P Z^2*Real.log P*Real.log Z ≤ C:=by
  obtain ⟨M,A,hA,hMertens⟩:=hM
  let K:=M - A/Real.log 2
  have hlow (N:ℕ) (hN:2 ≤ N) :
      Real.log (Real.log N)+K ≤ ∑ p ∈ Nat.primesLE N,1/(p:ℝ):=by
    have hN2:(2:ℝ) ≤ N:=by exact_mod_cast hN
    have h:=(abs_le.mp (hMertens N hN2)).1
    rw [Nat.floor_natCast,← xcR] at h
    have hdiv:=div_le_div_of_nonneg_left hA (Real.log_pos (by norm_num:(1:ℝ) < 2))
      (Real.log_le_log (by norm_num) hN2)
    dsimp [K]
    linarith
  refine ⟨Real.exp (12 - 2*K),Real.exp_pos _,?_⟩
  intro P Z hP hPZ
  have hZ:2 ≤ Z:=hP.trans hPZ
  have hlP:0 < Real.log P:=Real.log_pos (by exact_mod_cast (by omega:1 < P))
  have hlZ:0 < Real.log Z:=Real.log_pos (by exact_mod_cast (by omega:1 < Z))
  let S:=∑ p ∈ xaS Z,xaM P p
  have hS:(1/2:ℝ)*(Real.log (Real.log P)+Real.log (Real.log Z))+K - 6 ≤ S:=by
    have hrem:=xjq P Z
    rw [xjr hPZ] at hrem
    dsimp [S]
    linarith [hlow P hP,hlow Z hZ]
  have hd0:0 ≤ xbG P Z:=prod_nonneg (fun p hp =>
    sub_nonneg.mpr (xcp P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
  have hd:xbG P Z ≤ Real.exp (-S):=by
    calc
      _ ≤ ∏ p ∈ xaS Z,Real.exp (-xaM P p):=Finset.prod_le_prod
        (fun p hp => sub_nonneg.mpr
          (xcp P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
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
theorem xgT {B:ℕ} (hB:1 < B) :
    xat B^2 = (B:ℝ)*Real.log (xad B):=by
  have hR:=xcg hB
  have hpow:(xaj B^(1/2:ℝ))^2 = xaj B:=by
    rw [← Real.rpow_natCast,← Real.rpow_mul hR.le]
    norm_num
  rw [xat,mul_pow,hpow]
  have hmul:=xcF hB
  nlinarith
theorem xeX (P Z:ℕ):0 ≤ xbG P Z:=
  prod_nonneg (fun p hp => sub_nonneg.mpr
    (xcp P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
theorem xgZ
    (hM:PublishedInputs.xah) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C ∧ ∀ B Z:ℕ,1 < B → xad B ≤ Z →
      δ*B ≤ Real.log Z →
      xat B*xbG (xad B) Z ≤ C:=by
  obtain ⟨K,hK,hbound⟩:=xjp hM
  refine ⟨Real.sqrt (K/δ),Real.sqrt_pos.mpr (div_pos hK hδ),?_⟩
  intro B Z hB hPZ hlog
  have hP:2 ≤ xad B:=by
    exact one_lt_pow₀ hB (by decide:(1000:ℕ) ≠ 0)
  have hb:=hbound (xad B) Z hP hPZ
  have hδmul:=mul_le_mul_of_nonneg_left hlog
    (mul_nonneg (sq_nonneg (xbG (xad B) Z))
      (Real.log_natCast_nonneg (xad B)))
  have hsq:(xat B*xbG (xad B) Z)^2 ≤ K/δ:=by
    apply (le_div_iff₀ hδ).mpr
    rw [mul_pow,xgT hB]
    nlinarith
  apply (sq_le_sq₀ (mul_nonneg (xbW B) (xeX _ _))
    (Real.sqrt_nonneg _)).mp
  rwa [Real.sq_sqrt (div_pos hK hδ).le]
noncomputable def xaA (c:ℝ) (B:ℕ):ℕ:=⌊Real.exp (c*B)⌋₊
theorem xcX {c:ℝ} (hc:0 < c) :
    ∀ᶠ B:ℕ in atTop,2 ≤ xaA c B ∧ xad B ≤ xaA c B ∧
      (c/2)*B ≤ Real.log (xaA c B) ∧
      (xaA c B:ℝ) ≤ Real.exp (c*B):=by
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
  have hfloor:Real.exp ((c/2)*B) ≤ (xaA c B:ℝ):=by
    have heq:Real.exp (c*B) = Real.exp ((c/2)*B)^2:=by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h:=Nat.lt_floor_add_one (Real.exp (c*B))
    change Real.exp (c*B) < (xaA c B:ℝ)+1 at h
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
private def xjl (q:ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun i:=(i.val:ZMod q)
  invFun a:=⟨a.val,ZMod.val_lt a⟩
  left_inv i:=by ext; exact ZMod.val_natCast_of_lt i.isLt
  right_inv a:=ZMod.natCast_zmod_val a
theorem xdp {q:ℕ} [NeZero q] (f:ZMod q → ℂ) :
    (∑ a:ZMod q,f a) = ∑ n ∈ Finset.range q,f (n:ZMod q):=by
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  exact Fintype.sum_equiv (xjl q) _ _ (fun _ => rfl)
theorem xiE {q:ℕ} (f:ZMod q → ℂ) (k r:ℕ) :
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
theorem xiF {q:ℕ} (f:ZMod q → ℂ) (N:ℕ) :
    (∑ n ∈ Finset.range N,f (n:ZMod q)) =
      (N/q:ℕ)*(∑ n ∈ Finset.range q,f (n:ZMod q)) +
        ∑ n ∈ Finset.range (N % q),f (n:ZMod q):=by
  have hsplit:N/q*q+N % q = N:=by
    simpa only [Nat.mul_comm] using Nat.div_add_mod N q
  simpa only [hsplit] using xiE f (N/q) (N % q)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
private theorem xiY {q:ℕ} (f:ZMod q → ℝ) (N:ℕ) :
    (∑ n ∈ range N,f n) =
      (N/q:ℕ)*(∑ n ∈ range q,f n) + ∑ n ∈ range (N % q),f n:=by
  have h:=xiF (fun a => (f a:ℂ)) N
  exact_mod_cast h
theorem xeA {q:ℕ} (hq:0 < q)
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
  rw [xiY]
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
    (f:ZMod q → ℝ) (hf : ∀ a,0 ≤ f a) {a b:ℕ} (hab:a ≤ b) :
    |(∑ n ∈ Ico a b,f n) - ((b:ℝ) - a)/q * ∑ n ∈ range q,f n| ≤
      2 * ∑ n ∈ range q,f n:=by
  have ha:=xeA hq f hf a
  have hb:=xeA hq f hf b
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
theorem xhb {ι:Type*} [Fintype ι] [DecidableEq ι]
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
    have h:=xdp (fun a:ZMod (∏ i,m i) =>
      ((∏ i,f i (e a i):ℝ):ℂ))
    have heval (n:ℕ):e (n:ZMod (∏ i,m i)) = (n : ∀ i,ZMod (m i)):=
      map_natCast e n
    simp only [heval,Pi.natCast_apply] at h
    exact_mod_cast h
  exact hperiod.symm.trans hsum
theorem xhd {ι:Type*} [Fintype ι] [DecidableEq ι]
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
  rw [xhb m hm hcop (fun i a => if a ∈ A i then (1:ℝ) else 0)]
  apply prod_congr rfl
  intro i _
  let:NeZero (m i):=⟨(hm i).ne'⟩
  simp
theorem xhc {ι:Type*} [Fintype ι] [DecidableEq ι]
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
    exact xhd m hm hcop A
  have h:=xiv hM F
    (fun n => by dsimp [F]; split_ifs <;> norm_num) hab
  rw [hmass] at h
  simp_rw [hF] at h
  convert! h using 1
  congr 2
  rw [prod_div_distrib,Nat.cast_prod]
  ring
theorem xiV (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (A : ∀ p:ℕ,Finset (ZMod p)) {a b:ℕ} (hab:a ≤ b) :
    |(∑ n ∈ Ico a b,if ∀ p ∈ P,(n:ZMod p) ∈ A p then (1:ℝ) else 0) -
      ((b:ℝ) - a) * ∏ p ∈ P,((A p).card:ℝ)/p| ≤
        2 * ∏ p ∈ P,((A p).card:ℝ):=by
  have hcop:Pairwise (fun p q:P => (p:ℕ).Coprime (q:ℕ)):=by
    intro p q hpq
    exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  have h:=xhc (fun p:P => (p:ℕ))
    (fun p => (hP p p.property).pos) hcop (fun p => A p) hab
  simpa only [P.prod_coe_sort (fun p:ℕ => ((A p).card:ℝ)/p),
    P.prod_coe_sort (fun p:ℕ => ((A p).card:ℝ)),Subtype.forall] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xaF {ι:Type*} [DecidableEq ι]
    (S E:Finset ι):ℝ:=if Disjoint S E then 1 else 0
private theorem xfF {ι:Type*} [DecidableEq ι]
    (S E:Finset ι):xaF S E = ∏ i ∈ S,if i ∈ E then (0:ℝ) else 1:=by
  classical
  by_cases h:Disjoint S E
  · rw [xaF,if_pos h]
    symm
    apply prod_eq_one
    intro i hi
    have hn:i ∉ E:=fun he => Finset.disjoint_left.mp h hi he
    simp [hn]
  · rw [xaF,if_neg h]
    symm
    obtain ⟨i,hi,he⟩:=Finset.not_disjoint_iff.mp h
    exact prod_eq_zero hi (by simp [he])
theorem xdK {ι:Type*} [DecidableEq ι]
    (P E:Finset ι) (hE:E ⊆ P) (θ:ι → ℝ) :
    (∑ S ∈ P.powerset,xae P (fun i => 1 - θ i) S*xaF S E) =
      ∏ i ∈ E,θ i:=by
  simp_rw [xfF]
  rw [xcu]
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
theorem xiX {ι X:Type*} [DecidableEq ι] [Fintype X]
    (P:Finset ι) (E:X → Finset ι) (hE : ∀ x,E x ⊆ P)
    (w:X → ℝ) (θ:ι → ℝ) :
    (∑ S ∈ P.powerset,xae P (fun i => 1 - θ i) S *
      ∑ x,w x*xaF S (E x)) = ∑ x,w x * ∏ i ∈ E x,θ i:=by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  calc
    (∑ S ∈ P.powerset,xae P (fun i => 1 - θ i) S *
        (w x*xaF S (E x))) =
      w x * ∑ S ∈ P.powerset,xae P (fun i => 1 - θ i) S *
        xaF S (E x):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro S _
      ring
    _ = _:=by rw [xdK P (E x) (hE x)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xcY {X:Type*} [Fintype X]
    (E:X → Finset ℕ) (w:X → ℝ) (D:Finset ℕ):ℝ:=
  ∑ x,if D ⊆ E x then w x else 0
noncomputable def xbt {X:Type*} [Fintype X]
    (E:X → Finset ℕ) (w:X → ℝ) (M:ℝ) (g:ℕ → ℝ)
    (D:Finset ℕ):ℝ:=xcY E w D - M * ∏ p ∈ D,g p
def xbA (P:Finset ℕ) (g:ℕ → ℝ) (κ A z:ℝ):Prop:=
  ∀ y v:ℝ,2 ≤ y → y ≤ v → v ≤ z →
    (∏ p ∈ P.filter (fun p:ℕ => y ≤ (p:ℝ) ∧ (p:ℝ) ≤ v),(1 - g p)⁻¹) ≤
      (Real.log v/Real.log y)^κ*Real.exp (A/Real.log y)
namespace PublishedInputs
def xam:Prop:=
  ∀ κ A:ℝ,0 < κ → 0 ≤ A → ∃ C:ℝ,0 < C ∧
    ∀ (X:Type) [Fintype X] (P:Finset ℕ) (E:X → Finset ℕ)
      (w:X → ℝ) (M z:ℝ) (g:ℕ → ℝ),
      2 ≤ z → 0 ≤ M → (∀ x,0 ≤ w x) →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z) →
      (∀ p ∈ P,0 ≤ g p ∧ g p < 1) →
      xbA P g κ A z →
      (∑ x,w x*xaF P (E x)) ≤
        C*M*(∏ p ∈ P,(1 - g p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ z),
            |xbt E w M g D|
end PublishedInputs
theorem xbA.subset {P S:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hd:xbA P g κ A z) (hS:S ⊆ P)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) :
    xbA S g κ A z:=by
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
theorem xgQ
    (hM:PublishedInputs.xah) :
    ∃ K:ℝ,0 ≤ K ∧ ∀ (P:Finset ℕ) (y v:ℝ),
      (∀ p ∈ P,p.Prime) → 2 ≤ y → y ≤ v →
      (∑ p ∈ P.filter (fun p:ℕ => y ≤ (p:ℝ) ∧ (p:ℝ) ≤ v),
        1/(p:ℝ)) ≤ Real.log (Real.log v/Real.log y)+K/Real.log y:=by
  obtain ⟨C,hC,hbound⟩:=xeK hM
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
  have hnot : ⌊y⌋₊ ∉ xap v y:=by
    intro hn
    exact (not_lt_of_ge hnle) (mem_filter.mp hn).2
  have hsub:P.filter (fun p:ℕ => y ≤ (p:ℝ) ∧ (p:ℝ) ≤ v) ⊆
      insert ⌊y⌋₊ (xap v y):=by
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
    _ ≤ ∑ p ∈ insert ⌊y⌋₊ (xap v y),1/(p:ℝ):=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = 1/(⌊y⌋₊ : ℝ) + ∑ p ∈ xap v y,1/(p:ℝ):=sum_insert hnot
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
theorem xjv
    (hM:PublishedInputs.xah) {k:ℝ} (hk:0 < k) :
    ∃ A:ℝ,0 ≤ A ∧ ∀ (P:Finset ℕ) (g:ℕ → ℝ) (z:ℝ),
      (∀ p ∈ P,p.Prime) →
      (∀ p ∈ P,0 ≤ g p ∧ g p ≤ 1/2 ∧ g p ≤ k/(p:ℝ)) →
      xbA P g (2*k) A z:=by
  obtain ⟨K,hK,hbound⟩:=xgQ hM
  refine ⟨2*k*K,by positivity,?_⟩
  intro P g z hP hg y v hy hyv _
  let S:=P.filter (fun p:ℕ => y ≤ (p:ℝ) ∧ (p:ℝ) ≤ v)
  have hsub:S ⊆ P:=filter_subset _ _
  have hsum:(∑ p ∈ S,g p) ≤ k * ∑ p ∈ S,1/(p:ℝ):=by
    rw [mul_sum]
    exact sum_le_sum (fun p hp => by simpa only [mul_one_div] using (hg p (hsub hp)).2.2)
  calc
    _ ≤ Real.exp (2 * ∑ p ∈ S,g p):=
      xen S g (fun p hp => ⟨(hg p (hsub hp)).1,(hg p (hsub hp)).2.1⟩)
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
theorem xhy (hFord:PublishedInputs.xam)
    {κ A:ℝ} (hκ:0 < κ) (hA:0 ≤ A) :
    ∃ C:ℝ,0 < C ∧ ∀ (X:Type) [Fintype X]
      (P:Finset ℕ) (E:X → Finset ℕ) (w:X → ℝ) (M z:ℝ)
      (g θ:ℕ → ℝ),2 ≤ z → 0 ≤ M → (∀ x,0 ≤ w x) →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z) → (∀ x,E x ⊆ P) →
      (∀ p ∈ P,0 ≤ g p ∧ g p < 1) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p ≤ 1) → xbA P g κ A z →
      (∑ x,w x * ∏ p ∈ E x,θ p) ≤
        C*M*(∏ p ∈ P,(1 - g p+g p*θ p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ z),
            |xbt E w M g D|:=by
  classical
  obtain ⟨C,hC,hbound⟩:=hFord κ A hκ hA
  refine ⟨C,hC,?_⟩
  intro X _ P E w M z g θ hz hM hw hP hE hg hθ hd
  let R:=∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ z),
    |xbt E w M g D|
  have hq : ∀ p ∈ P,0 ≤ 1 - θ p ∧ 1 - θ p ≤ 1:=by
    intro p hp
    constructor <;> linarith [(hθ p hp).1,(hθ p hp).2]
  have hupper (S:Finset ℕ) (hS:S ⊆ P) :
      (∑ x,w x*xaF S (E x)) ≤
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
    _ = ∑ S ∈ P.powerset,xae P (fun p => 1 - θ p) S *
        ∑ x,w x*xaF S (E x):=
      (xiX P E hE w θ).symm
    _ ≤ ∑ S ∈ P.powerset,xae P (fun p => 1 - θ p) S *
        (C*M*(∏ p ∈ S,(1 - g p))+R):=by
      apply sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_left (hupper S (mem_powerset.mp hS))
        (xbv (mem_powerset.mp hS) hq)
    _ = C*M*(∑ S ∈ P.powerset,
          xae P (fun p => 1 - θ p) S * ∏ p ∈ S,(1 - g p)) +
        R*(∑ S ∈ P.powerset,xae P (fun p => 1 - θ p) S):=by
      simp_rw [mul_add,sum_add_distrib,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro S _ <;> ring
    _ = C*M*(∏ p ∈ P,(1 - g p+g p*θ p))+R:=by
      rw [xcu,xct,mul_one]
      congr 2
      apply prod_congr rfl
      intro p _
      ring
theorem xkn
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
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
            |xbt E w M g D|:=by
  obtain ⟨A,hA,hdim⟩:=xjv hM hk
  obtain ⟨C,hC,hbound⟩:=xhy hFord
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
theorem xiS (D:Finset ℕ)
    (hD : ∀ p ∈ D,p.Prime) (k:ℕ) :
    k^D.card ≤ (∏ p ∈ D,p)^k:=by
  calc
    _ = ∏ _p ∈ D,k:=by simp
    _ ≤ ∏ p ∈ D,p^k:=Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
      k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (hD p hp).two_le k))
    _ = _:=prod_pow D k id
theorem xjw (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (k N:ℕ) :
    (∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p) ≤ N),k^D.card) ≤
      (N+1)*N^k:=by
  classical
  let S:=P.powerset.filter (fun D => (∏ p ∈ D,p) ≤ N)
  have hinj:Set.InjOn (fun D:Finset ℕ => ∏ p ∈ D,p) (↑S:Set (Finset ℕ)):=by
    intro D hD E hE heq
    exact xcC hP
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
      exact xiS D
        (fun p hp => hP p (mem_powerset.mp (mem_filter.mp hD).1 hp)) k
    _ = ∑ d ∈ S.image (fun D => ∏ p ∈ D,p),d^k:=(sum_image (f:=fun d:ℕ => d^k) hinj).symm
    _ ≤ ∑ d ∈ range (N+1),d^k:=sum_le_sum_of_subset hsub
    _ ≤ ∑ _d ∈ range (N+1),N^k:=by
      apply sum_le_sum
      intro d hd
      exact Nat.pow_le_pow_left (Nat.le_of_lt_succ (mem_range.mp hd)) k
    _ = _:=by simp
theorem xjx (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (r:ℕ → ℕ) (k N:ℕ) (hr : ∀ p ∈ P,r p ≤ k) :
    (∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p) ≤ N),∏ p ∈ D,r p) ≤
      (N+1)*N^k:=by
  apply le_trans _ (xjw P hP k N)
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
theorem xjn (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (A : ∀ p:ℕ,Finset (ZMod p)) {a b:ℕ} (hab:a ≤ b)
    {D:Finset ℕ} (hD:D ⊆ P) :
    |xbt (fun n:Ico a b => rootEvents P A n) (fun _ => 1)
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
  have hid:xbt (fun n:Ico a b => rootEvents P A n) (fun _ => 1)
      ((b:ℝ) - a) (fun p => ((A p).card:ℝ)/p) D =
      (∑ n ∈ Ico a b,if ∀ p ∈ D,(n:ZMod p) ∈ A p then (1:ℝ) else 0) -
        ((b:ℝ) - a) * ∏ p ∈ D,((A p).card:ℝ)/p:=by
    unfold xbt xcY
    simp_rw [hcond]
    rw [(Ico a b).sum_coe_sort (fun n:ℕ =>
      if ∀ p ∈ D,(n:ZMod p) ∈ A p then (1:ℝ) else 0)]
  rw [hid]
  exact xiV D (fun p hp => hP p (hD hp)) A hab
theorem xkj (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah) {k:ℝ} (hk:0 < k) :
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
  obtain ⟨C,hC,hbound⟩:=xkn hFord hM hk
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
  exact xjn P (fun p hp => (hP p hp).1) A hab
    (mem_powerset.mp (mem_filter.mp hD).1)
theorem xkk
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ) (A : ∀ p:ℕ,Finset (ZMod p))
      (θ:ℕ → ℝ) (a b Z:ℕ),a ≤ b → 2 ≤ Z →
      (∀ p ∈ P,p.Prime ∧ p ≤ Z ∧ 2*k ≤ p) →
      (∀ p ∈ P,(A p).card ≤ k) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ n ∈ Ico a b,∏ p ∈ rootEvents P A n,θ p) ≤
        C*((b:ℝ) - a) *
          (∏ p ∈ P,(1 - ((A p).card:ℝ)/p+((A p).card:ℝ)/p*θ p)) +
        2*(Z+1:ℝ)*(Z:ℝ)^k:=by
  obtain ⟨C,hC,hbound⟩:=xkj hFord hM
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
  exact_mod_cast xjx P (fun p hp => (hP p hp).1)
    (fun p => (A p).card) k Z hA
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xeb {ι:Type*} [Fintype ι] [DecidableEq ι]
    {Ω:ι → Type*} [∀ i,Fintype (Ω i)] (μ F : ∀ i,Ω i → ℝ) :
    (∑ ω,xbX μ ω * ∏ i,F i (ω i)) =
      ∏ i,∑ x,μ i x*F i x:=by
  simp_rw [xbX,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => μ i x*F i x)).symm
theorem xiW
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ) (Ω:P → Type) [∀ p,Fintype (Ω p)]
      (μ : ∀ p,Ω p → ℝ) (A : ∀ p:P,Ω p → Finset (ZMod p.val))
      (a b Z:ℕ),a ≤ b → 2 ≤ Z →
      (∀ p ∈ P,p.Prime ∧ p ≤ Z ∧ 2*k ≤ p) →
      (∀ p x,0 ≤ μ p x) → (∀ p,∑ x,μ p x = 1) →
      (∀ p x,(A p x).card ≤ k) →
      (∑ n ∈ Ico a b,∏ p:P,∑ x,μ p x *
        (if (n:ZMod p.val) ∈ A p x then 0 else 1)) ≤
      C*((b:ℝ) - a)*(∏ p:P,∑ x,μ p x *
        (1 - ((A p x).card:ℝ)/p.val)) +
      2*(Z+1:ℝ)*(Z:ℝ)^k:=by
  classical
  obtain ⟨C,hC,hbound⟩:=xkk hFord hM hk
  refine ⟨C,hC,?_⟩
  intro P Ω _ μ A a b Z hab hZ hP hμ hμ1 hA
  let roots (ω : ∀ p,Ω p) (q:ℕ):Finset (ZMod q):=
    if hq:q ∈ P then A ⟨q,hq⟩ (ω ⟨q,hq⟩) else ∅
  have hroot (ω : ∀ p,Ω p) (p:P):roots ω p.val = A p (ω p):=by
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
    _ = ∑ ω,xbX μ ω*(∑ n ∈ Ico a b,∏ p:P,
        if (n:ZMod p.val) ∈ A p (ω p) then (0:ℝ) else 1):=by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro n _
      exact (xeb μ
        (fun p x => if (n:ZMod p.val) ∈ A p x then 0 else 1)).symm
    _ ≤ ∑ ω,xbX μ ω *
        (C*((b:ℝ) - a)*(∏ p:P,(1 - ((A p (ω p)).card:ℝ)/p.val)) +
          2*(Z+1:ℝ)*(Z:ℝ)^k):=by
      apply sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (hpoint ω) (xht μ hμ ω)
    _ = _:=by
      simp_rw [mul_add,sum_add_distrib]
      have hfirst:(∑ ω,xbX μ ω *
          (C*((b:ℝ) - a) * ∏ p:P,(1 - ((A p (ω p)).card:ℝ)/p.val))) =
          C*((b:ℝ) - a) * ∏ p:P,∑ x,μ p x *
            (1 - ((A p x).card:ℝ)/p.val):=by
        rw [← xeb,mul_sum]
        apply sum_congr rfl
        intro ω _
        ring
      rw [hfirst,← sum_mul,xhu μ hμ1,one_mul]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xdL {ι α:Type*} [DecidableEq ι] [DecidableEq α]
    (I:Finset ι) (root:ι → α) (θ:ι → ℝ) (x:α) :
    (∑ S ∈ I.powerset,xae I (fun i => 1 - θ i) S *
      (if x ∈ S.image root then 0 else 1)) =
      ∏ i ∈ I.filter (fun i => root i = x),θ i:=by
  classical
  let E:=I.filter (fun i => root i = x)
  have hid (S:Finset ι) (hS:S ⊆ I) :
      xaF S E = if x ∈ S.image root then 0 else 1:=by
    have hiff:Disjoint S E ↔ x ∉ S.image root:=by
      constructor
      · intro h hx
        obtain ⟨i,hiS,hi⟩:=mem_image.mp hx
        exact disjoint_left.mp h hiS (mem_filter.mpr ⟨hS hiS,hi⟩)
      · intro h
        apply disjoint_left.mpr
        intro i hiS hiE
        exact h (mem_image.mpr ⟨i,hiS,(mem_filter.mp hiE).2⟩)
    unfold xaF
    by_cases hx:x ∈ S.image root
    · have hn : ¬ Disjoint S E:=fun h => (hiff.mp h) hx
      simp [hn,hx]
    · simp [hiff.mpr hx,hx]
  have h:=xdK I E (filter_subset _ _) θ
  apply Eq.trans _ h
  apply sum_congr rfl
  intro S hS
  rw [hid S (mem_powerset.mp hS)]
theorem xjo {α:Type*} [Fintype α] [DecidableEq α]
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
theorem xfO {ι α:Type*} [DecidableEq ι]
    [Fintype α] [DecidableEq α] (hα:0 < Fintype.card α)
    (I:Finset ι) (root:ι → α) (θ:ι → ℝ) :
    (∑ S ∈ I.powerset,xae I (fun i => 1 - θ i) S *
      (1 - ((S.image root).card:ℝ)/Fintype.card α)) =
      (∑ x:α,∏ i ∈ I.filter (fun i => root i = x),θ i)/Fintype.card α:=by
  simp_rw [← xjo hα,← mul_div_assoc]
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact xdL I root θ x
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def xaf {α:Type*} (t:ℝ) (a x:α):ℝ:=
  if x = a then t else 1
open Classical in
theorem xfc {α:Type*} [Fintype α] (t u:ℝ) (a b:α)
    (hab:a ≠ b) :
    ∑ x:α,xaf t a x*xaf u b x =
      (Fintype.card α:ℝ) - 2+t+u:=by
  have heq (x:α):xaf t a x*xaf u b x =
      1+(if x = a then t - 1 else 0)+(if x = b then u - 1 else 0):=by
    by_cases ha:x = a <;> by_cases hb:x = b
    · exact False.elim (hab (ha.symm.trans hb))
    all_goals simp [xaf,ha,hb,hab,Ne.symm hab]
  simp_rw [heq]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xbs {α:Type*} (a x:α) {t:ℝ} (ht:0 ≤ t) :
    0 ≤ xaf t a x:=by
  classical
  unfold xaf
  split_ifs <;> positivity
theorem xeW {α:Type*} (a x:α) {t:ℝ} (ht:t ≤ 1) :
    xaf t a x ≤ 1:=by
  classical
  unfold xaf
  split_ifs <;> linarith
theorem xiD {x d:ℝ} (hx:0 ≤ x) (hxhalf:x ≤ 1/2)
    (hd:0 ≤ d) (hd1:d ≤ 1) :
    1 ≤ (1 - d*x)^3*(1+24*x):=by
  have hdx:0 ≤ d*x:=mul_nonneg hd hx
  have hdxle:d*x ≤ x:=mul_le_of_le_one_left hx hd1
  have hcube:(1/8:ℝ) ≤ (1 - d*x)^3:=by
    have h:=pow_le_pow_left₀ (by norm_num:(0:ℝ) ≤ 1/2)
      (show (1/2:ℝ) ≤ 1 - d*x by linarith) 3
    norm_num at h
    exact h
  have hbernoulli:1 - 3*x ≤ (1 - d*x)^3:=by
    have hprod:=mul_nonneg (sq_nonneg (d*x)) (show 0 ≤ 3 - d*x by linarith)
    nlinarith
  have hextra:=mul_le_mul_of_nonneg_left hcube (show 0 ≤ 24*x by positivity)
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem Zaa (D:Finset ℕ) (hD : ∀ p ∈ D,p.Prime) (n:ℕ) :
    (∏ p ∈ D,p) ∣ n ↔ ∀ p ∈ D,p ∣ n:=by
  refine ⟨fun h p hp => (dvd_prod_of_mem id hp).trans h,?_⟩
  intro h
  by_cases hn:n = 0
  · simp [hn]
  have hsub:D ⊆ n.primeFactors:=fun p hp => (hD p hp).mem_primeFactors (h p hp) hn
  exact (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)
open Classical in
theorem xhh (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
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
  simp only [Zaa D (fun p hp => hP p (mem_powerset.mp hD hp))]
open Classical in
theorem xhi (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (b:ℕ → ℝ) (hb : ∀ p ∈ P,0 ≤ b p) (U:ℕ) :
    (∑ n ∈ Ioc 0 U,∏ p ∈ P,if p ∣ n then 1+b p else 1) ≤
      (U:ℝ) * ∏ p ∈ P,(1+b p/p):=by
  simp_rw [xhh P hP b]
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
noncomputable def xai (C:ℝ) (j:ℕ):ℝ:=
  ∏ p ∈ j.primeFactors,(1+C/p)
theorem xbT {C:ℝ} (hC:0 ≤ C) (j:ℕ) :
    1 ≤ xai C j:=by
  exact Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (div_nonneg hC (Nat.cast_nonneg p)))
theorem xew {C:ℝ} (hC:0 ≤ C) (r:ℕ)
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
theorem xeZ {C:ℝ} (hC:0 ≤ C) (r U:ℕ) :
    (∑ j ∈ Ioc 0 U,xai C j^r) ≤
      Real.exp ((r:ℝ)*C*(1+C)^(r - 1))*U:=by
  let P:=Nat.primesLE U
  let b:=fun p:ℕ => (1+C/(p:ℝ))^r - 1
  let K:=(r:ℝ)*C*(1+C)^(r - 1)
  have hK:0 ≤ K:=by dsimp [K]; positivity
  have hP (p:ℕ) (hp:p ∈ P):p.Prime:=(Nat.mem_primesLE.mp hp).2
  have hb (p:ℕ) (hp:p ∈ P):0 ≤ b p:=
    (xew hC r (hP p hp).one_le).1
  have hbBound (p:ℕ) (hp:p ∈ P):b p/p ≤ K/(p:ℝ)^2:=by
    have h:=div_le_div_of_nonneg_right
      (xew hC r (hP p hp).one_le).2 (Nat.cast_nonneg p)
    simpa [b,K,div_div,pow_two] using h
  have hsum:(∑ p ∈ P,b p/p) ≤ K:=by
    calc
      _ ≤ ∑ p ∈ P,K/(p:ℝ)^2:=sum_le_sum hbBound
      _ = K * ∑ p ∈ P,1/(p:ℝ)^2:=by simp_rw [div_eq_mul_inv]; rw [mul_sum]; simp
      _ ≤ K*1:=mul_le_mul_of_nonneg_left
        (by
          simpa using xdt P (by norm_num:(1:ℕ) ≠ 0)
            (fun p hp => (hP p hp).one_lt)) hK
      _ = K:=mul_one _
  have hprod:(∏ p ∈ P,(1+b p/p)) ≤ Real.exp K:=by
    calc
      _ ≤ ∏ p ∈ P,Real.exp (b p/p):=Finset.prod_le_prod
        (fun p hp => by have:=hb p hp; positivity)
        (fun p _ => by simpa [add_comm] using Real.add_one_le_exp (b p/p))
      _ = Real.exp (∑ p ∈ P,b p/p):=(Real.exp_sum _ _).symm
      _ ≤ _:=Real.exp_le_exp.mpr hsum
  have heq (j:ℕ) (hj:j ∈ Ioc 0 U):xai C j^r =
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
    rw [xai,hfac,← prod_pow,prod_filter]
    apply prod_congr rfl
    intro p _
    simp [b]
  calc
    _ = ∑ j ∈ Ioc 0 U,∏ p ∈ P,if p ∣ j then 1+b p else 1:=sum_congr rfl heq
    _ ≤ (U:ℝ) * ∏ p ∈ P,(1+b p/p):=xhi P hP b hb U
    _ ≤ (U:ℝ)*Real.exp K:=mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg U)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xeL {p:ℕ} [NeZero p] (f:ZMod p → ℝ) :
    (∑ r:ZMod p,f r) = ∑ n ∈ range p,f n:=by
  have h:=xdp (fun r => (f r:ℂ))
  exact_mod_cast h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xcb (P Z n:ℕ):ℝ:=
  ∏ p ∈ xaS Z,xaf (xbo P p) 0 (n:ZMod p)
theorem xdr (P Z n:ℕ):0 ≤ xcb P Z n:=
  prod_nonneg (fun p _ => xbs _ _ (xbS P p).1)
theorem xjs (P Z n:ℕ) :
    xaC (Nat.primesLE P) (1/2) n ≤ xcb P Z n:=by
  classical
  by_cases hd:Disjoint n.primeFactors (Nat.primesLE P)
  · by_cases hsq:Squarefree n
    · have hcard:ArithmeticFunction.cardFactors n = n.primeFactors.card:=by
        calc
          _ = ArithmeticFunction.cardFactors (∏ p ∈ n.primeFactors,p):=
            congrArg ArithmeticFunction.cardFactors (Nat.prod_primeFactors_of_squarefree hsq).symm
          _ = _:=xcQ _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
      have heq (p:ℕ) (hp:p ∈ xaS Z) :
          xaf (xbo P p) 0 (n:ZMod p) =
            if p ∣ n then (1/2:ℝ) else 1:=by
        have hpprime:=(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
        by_cases hpn:p ∣ n
        · have hpP : ¬ p ≤ P:=by
            intro h
            exact disjoint_left.mp hd (hpprime.mem_primeFactors hpn hsq.ne_zero)
              (Nat.mem_primesLE.mpr ⟨h,hpprime⟩)
          simp [xaf,ZMod.natCast_eq_zero_iff,hpn,xbo,hpP]
        · simp [xaf,ZMod.natCast_eq_zero_iff,hpn]
      have hsub:(xaS Z).filter (fun p => p ∣ n) ⊆ n.primeFactors:=by
        intro p hp
        have hmem:=mem_filter.mp hp
        exact (Nat.mem_primesLE.mp (mem_filter.mp hmem.1).1).2.mem_primeFactors hmem.2 hsq.ne_zero
      have hsieve:xcb P Z n =
          (1/2:ℝ)^((xaS Z).filter (fun p => p ∣ n)).card:=by
        unfold xcb
        simp_rw [prod_congr rfl heq,← prod_filter]
        simp
      rw [xaC,ArithmeticFunction.coe_mk,if_pos hd,
        xbH,ArithmeticFunction.coe_mk,if_pos hsq,hcard,hsieve]
      exact pow_le_pow_of_le_one (by norm_num:(0:ℝ) ≤ 1/2)
        (by norm_num:(1/2:ℝ) ≤ 1) (card_le_card hsub)
    · simpa [xaC,xbH,hd,hsq] using xdr P Z n
  · simpa [xaC,hd] using xdr P Z n
theorem xdW (B Z n:ℕ) :
    xak B n ≤ xat B*xcb (xad B) Z n:=
  mul_le_mul_of_nonneg_left (xjs _ _ _) (xbW B)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xab (B:ℕ):ℝ:=Real.log (xaj B)
noncomputable def primePrefix (B:ℕ) (g:ℝ) (S:Finset ℕ):Finset ℕ:=
  if g < 1 then S.filter (fun p:ℕ => Real.log p ≤ (B:ℝ)^g) else S
noncomputable def xeJ (B i:ℕ):ℝ:=
  (2:ℝ)^i*Real.log (xad B)
def xac (B L:ℕ) (τ C:ℝ) (S:Finset ℕ):Prop:=
  (∀ i ∈ Icc 1 L,(((i:ℝ)/L)/2 - τ)*xab B ≤
      (primePrefix B ((i:ℝ)/L) S).card ∧
    ((primePrefix B ((i:ℝ)/L) S).card:ℝ) ≤
      (((i:ℝ)/L)/2+τ)*xab B) ∧
  (∀ i:ℕ,(2/5:ℝ)*Real.log ((B:ℝ)/xeJ B i) - C ≤
    ((S.filter (fun p:ℕ => xeJ B i < Real.log p)).card:ℝ))
noncomputable def xaH (B n:ℕ):Finset ℕ:=
  (xaa B).filter (fun p => p ∣ n)
noncomputable def xar (B:ℕ) (S:Finset ℕ):ℝ:=
  xaj B^(1/2:ℝ)*(1/2:ℝ)^S.card
open Classical in
noncomputable def xao (B L:ℕ) (τ C:ℝ) (S:Finset ℕ):ℝ:=
  if xac B L τ C S then xar B S else 0
open Classical in
noncomputable def xav (B L:ℕ) (τ C:ℝ) (n:ℕ):ℝ:=
  if xac B L τ C (xaH B n) then xak B n else 0
theorem xac.total_lower {B L:ℕ} {τ C:ℝ} {S:Finset ℕ}
    (h:xac B L τ C S) (hL:1 ≤ L) :
    (1/2 - τ)*xab B ≤ (S.card:ℝ):=by
  have hL0:(L:ℝ) ≠ 0:=by exact_mod_cast (by omega:L ≠ 0)
  simpa only [div_self hL0,primePrefix,lt_self_iff_false,ite_false] using
    (h.1 L (mem_Icc.mpr ⟨hL,le_rfl⟩)).1
theorem xeU {B:ℕ} {τ:ℝ} {S:Finset ℕ}
    (hB:1 < B) (hS:(1/2 - τ)*xab B ≤ (S.card:ℝ)) :
    xar B S ≤ xaj B^xas τ:=by
  have hR:=xcg hB
  have hlog:Real.log (1/2:ℝ) = -Real.log 2:=by
    rw [one_div,Real.log_inv]
  have he:(1/2:ℝ)^S.card = Real.exp (-Real.log 2*(S.card:ℝ)):=by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num),hlog]
  rw [xar,he,Real.rpow_def_of_pos hR,← Real.exp_add,
    Real.rpow_def_of_pos hR]
  apply Real.exp_le_exp.mpr
  have hmul:=mul_le_mul_of_nonneg_left hS (Real.log_nonneg (by norm_num:(1:ℝ) ≤ 2))
  dsimp [xab,xas,xaD] at *
  nlinarith
theorem xca (B L:ℕ) (τ C:ℝ) (S:Finset ℕ) :
    0 ≤ xao B L τ C S:=by
  unfold xao xar
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (by unfold xaj; positivity) _) (by positivity)
  · rfl
theorem xaZ (B L:ℕ) (τ C:ℝ) (n:ℕ) :
    0 ≤ xav B L τ C n:=by
  unfold xav
  split_ifs
  · exact xbl _ _
  · rfl
theorem xgU {B n:ℕ} (hn:n ≠ 0) :
    xak B n ≤ Real.log (xad B)*xar B (xaH B n):=by
  classical
  have hs0:0 ≤ xat B:=xbW B
  have hright:0 ≤ Real.log (xad B)*xar B (xaH B n):=by
    exact mul_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (Real.rpow_nonneg (by unfold xaj; positivity) _) (by positivity))
  by_cases hd:Disjoint n.primeFactors (Nat.primesLE (xad B))
  · by_cases hsq:Squarefree n
    · have hcard:ArithmeticFunction.cardFactors n = n.primeFactors.card:=by
        calc
          _ = ArithmeticFunction.cardFactors (∏ p ∈ n.primeFactors,p):=
            congrArg ArithmeticFunction.cardFactors (Nat.prod_primeFactors_of_squarefree hsq).symm
          _ = _:=xcQ _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
      have hsub:xaH B n ⊆ n.primeFactors:=by
        intro p hp
        obtain ⟨hpP,hpn⟩:=mem_filter.mp hp
        exact (Nat.mem_primesLE.mp (mem_filter.mp hpP).1).2.mem_primeFactors hpn hn
      have hpow:=pow_le_pow_of_le_one (by norm_num:(0:ℝ) ≤ 1/2)
        (by norm_num:(1/2:ℝ) ≤ 1) (card_le_card hsub)
      simpa only [xak,xaC,ArithmeticFunction.coe_mk,
        if_pos hd,xbH,if_pos hsq,hcard,xar,
        xat,mul_assoc] using mul_le_mul_of_nonneg_left hpow hs0
    · simpa [xak,xaC,xbH,hd,hsq] using hright
  · simpa [xak,xaC,hd] using hright
theorem xdU {B n:ℕ} (hn:n ≠ 0) :
    xaH B n = n.primeFactors ∩ xaa B:=by
  classical
  ext p
  simp only [xaH,mem_filter,mem_inter]
  constructor
  · rintro ⟨hp,hpn⟩
    exact ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.mem_primeFactors hpn hn,hp⟩
  · rintro ⟨hp,hP⟩
    exact ⟨hP,(Nat.mem_primeFactors.mp hp).2.1⟩
theorem xbN (B:ℕ) (g:ℝ) (S T:Finset ℕ) :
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
noncomputable def xiJ (Q:Finset ℕ) (n:ℕ):ℕ:=
  (n.primeFactors ∩ Q).card
theorem xgY {B n:ℕ} (hn:n ≠ 0) (g:ℝ) :
    (primePrefix B g (xaH B n)).card =
      xiJ (primePrefix B g (xaa B)) n:=by
  rw [xdU hn,xbN]
  rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xcD (P Z:ℕ) (Q:Finset ℕ):ℝ:=
  ∑ p ∈ (xaS Z).filter (fun p => P < p ∧ p ∈ Q),1/(p:ℝ)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem xbq:Tendsto xab atTop atTop:=
  Real.tendsto_log_atTop.comp xdE
theorem xcN (B:ℕ) :
    Real.log (xad B) = 1000*Real.log B:=by
  simp [xad,Nat.cast_pow,Real.log_pow]
theorem xfB {B:ℕ} (hB:1 < B) :
    xab B = Real.log B - Real.log 1000 - Real.log (Real.log B):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hlog:0 < Real.log B:=Real.log_pos (by exact_mod_cast hB)
  rw [xab,xaj,Real.log_div hB0.ne' (mul_pos (by norm_num) hlog).ne',
    Real.log_mul (by norm_num:(1000:ℝ) ≠ 0) hlog.ne']
  ring
theorem xex :
    Tendsto (fun B:ℕ => Real.log (Real.log (xad B))/Real.log B) atTop (𝓝 0):=by
  have hlog:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop:Tendsto (fun B:ℕ => (B:ℝ)) atTop atTop)
  have hsmall:=Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
  have hconst:Tendsto (fun B:ℕ => Real.log 1000/Real.log B) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hlog
  have h:=hconst.add hsmall
  norm_num only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with B hB
  have hl:0 < Real.log B:=Real.log_pos (by exact_mod_cast hB)
  rw [xcN,Real.log_mul (by norm_num:(1000:ℝ) ≠ 0) hl.ne',add_div]
  rfl
theorem xfA :
    Tendsto (fun B:ℕ => xab B/Real.log B) atTop (𝓝 1):=by
  have h:=(tendsto_const_nhds:Tendsto (fun _:ℕ => (1:ℝ)) atTop (𝓝 1)).sub xex
  norm_num only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with B hB
  have hl:0 < Real.log B:=Real.log_pos (by exact_mod_cast hB)
  rw [xfB hB,xcN,
    Real.log_mul (by norm_num:(1000:ℝ) ≠ 0) hl.ne']
  field_simp
  ring
theorem xey :
    Tendsto (fun B:ℕ => Real.log B/xab B) atTop (𝓝 1):=by
  have h:=xfA.inv₀ (by norm_num:(1:ℝ) ≠ 0)
  simpa only [inv_div,inv_one] using h
theorem xif :
    Tendsto (fun B:ℕ => Real.log (Real.log (xad B))/xab B) atTop (𝓝 0):=by
  have h:=xex.mul xey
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
theorem xfy {c g:ℝ} (hc:0 < c) (hg:0 < g) :
    ∀ᶠ B:ℕ in atTop,(xad B:ℝ) ≤ Real.exp (c*(B:ℝ)^g):=by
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
  have hP:(0:ℝ) < xad B:=by
    exact_mod_cast pow_pos (by omega:0 < B) 1000
  calc
    _ = Real.exp (Real.log (xad B)):=(Real.exp_log hP).symm
    _ ≤ _:=Real.exp_le_exp.mpr (by simpa only [xcN] using hsmall')
theorem xeS
    (hM:PublishedInputs.xah) {c g:ℝ}
    (hc:0 < c) (hg:0 < g) :
    Tendsto (fun B:ℕ =>
      (∑ p ∈ xap (Real.exp (c*(B:ℝ)^g)) (xad B),1/(p:ℝ)) /
        xab B) atTop (𝓝 g):=by
  obtain ⟨M,hrem⟩:=xiR hM
  have hpow:Tendsto (fun B:ℕ => c*(B:ℝ)^g) atTop atTop:=
    ((tendsto_rpow_atTop hg).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have hupper:=Real.tendsto_exp_atTop.comp hpow
  have hcut:Tendsto (fun B:ℕ => (xad B:ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp xbU
  have herr:Tendsto (fun B:ℕ =>
      ((xbn (Real.exp (c*(B:ℝ)^g)) - Real.log (Real.log (Real.exp (c*(B:ℝ)^g)))) -
        (xbn (xad B) - Real.log (Real.log (xad B)))) /
          xab B) atTop (𝓝 0):=
    ((hrem.comp hupper).sub (hrem.comp hcut)).div_atTop xbq
  have hconst:Tendsto (fun B:ℕ => Real.log c/xab B) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop xbq
  have hmain:=(hconst.add (xey.const_mul g)).sub
    xif
  have h:=herr.add hmain
  norm_num only [zero_add,mul_one,sub_zero] at h
  apply h.congr'
  filter_upwards [xfy hc hg,eventually_gt_atTop 1] with B hPY hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  rw [xeq (Nat.cast_nonneg _) hPY,Real.log_exp,
    Real.log_mul hc.ne' (Real.rpow_pos_of_pos hB0 g).ne',Real.log_rpow hB0]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xhD (P Z:ℕ) {U:ℝ} (hP:6 ≤ P)
    (hU:0 ≤ U) (hUZ:U ≤ Z) :
    (xaS Z).filter (fun p => P < p ∧ p ∈ xap U P) = xap U P:=by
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
theorem xhC (P Z:ℕ) {U:ℝ} (hP:6 ≤ P) (hZU:(Z:ℝ) ≤ U) :
    (xaS Z).filter (fun p => P < p ∧ p ∈ xap U P) = xap Z P:=by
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
theorem xiN {B:ℕ} (hB:1 ≤ B) {g:ℝ} (hg:g < 1) :
    primePrefix B g (xaa B) =
      xap (Real.exp ((B:ℝ)^g)) (xad B):=by
  classical
  have hB1:(1:ℝ) ≤ B:=by exact_mod_cast hB
  have hpower:(B:ℝ)^g ≤ 4*B:=by
    have h:=Real.rpow_le_rpow_of_exponent_le hB1 hg.le
    rw [Real.rpow_one] at h
    linarith
  have hupper:Real.exp ((B:ℝ)^g) ≤ xbi B:=Real.exp_le_exp.mpr hpower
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
    have hpUpper:p ≤ ⌊xbi B⌋₊:=Nat.le_floor (hpX.trans hupper)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpUpper,hprime⟩,hpCut⟩,?_⟩
    simpa only [Real.log_exp] using Real.log_le_log hp0 hpX
theorem xiH {c g:ℝ} (hc:0 < c) (hg:g < 1) :
    ∀ᶠ B:ℕ in atTop,Real.exp ((B:ℝ)^g) ≤ xaA c B:=by
  have hlim:Tendsto (fun B:ℕ => (B:ℝ)^g/B) atTop (𝓝 0):=by
    simpa only [Real.rpow_one,Function.comp_def] using
      (xcP hg).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_le_nhds (by linarith:(0:ℝ) < c/2)),
    xcX hc,eventually_gt_atTop 0] with B hsmall hcut hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hpow:(B:ℝ)^g ≤ Real.log (xaA c B):=by
    have h:=(div_le_iff₀ hB0).mp hsmall
    exact h.trans hcut.2.2.1
  have hZ:(0:ℝ) < xaA c B:=by exact_mod_cast (by omega:0 < xaA c B)
  simpa only [Real.exp_log hZ] using Real.exp_le_exp.mpr hpow
theorem xjO
    (hM:PublishedInputs.xah) {c g:ℝ}
    (hc:0 < c) (hc4:c ≤ 4) (hg:0 < g) (hg1:g ≤ 1) :
    Tendsto (fun B:ℕ =>
      xcD (xad B) (xaA c B)
        (primePrefix B g (xaa B))/xab B) atTop (𝓝 g):=by
  by_cases hglt:g < 1
  · have h:=xeS hM (by norm_num:(0:ℝ) < 1) hg
    apply h.congr'
    filter_upwards [xiH hc hglt,
      xbU.eventually_ge_atTop 6,eventually_ge_atTop 1] with B hX hP hB
    rw [one_mul,xiN hB hglt]
    unfold xcD
    rw [xhD _ _ hP (Real.exp_pos _).le hX]
  · have hg_eq:g = 1:=le_antisymm hg1 (le_of_not_gt hglt)
    subst g
    have h:=xeS hM hc (by norm_num:(0:ℝ) < 1)
    apply h.congr'
    filter_upwards [xcX hc,xbU.eventually_ge_atTop 6] with B hcut hP
    have hZU:(xaA c B:ℝ) ≤ xbi B:=by
      refine hcut.2.2.2.trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_right hc4 (Nat.cast_nonneg B)
    simp only [Real.rpow_one,primePrefix,lt_self_iff_false,ite_false]
    unfold xcD xaa
    rw [xhC _ _ hP hZU]
    simp only [xap,Nat.floor_natCast,xaA]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xjm (P Q:Finset ℕ) (q:ℕ → ℝ) {D:ℝ}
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
theorem xhB (B:ℕ) (Q:Finset ℕ)
    (hP:6 ≤ xad B) :
    xcD (xad B) (xaA 4 B) Q =
      ∑ p ∈ xaa B ∩ Q,1/(p:ℝ):=by
  classical
  have hset:(xaS (xaA 4 B)).filter
      (fun p => xad B < p ∧ p ∈ Q) = xaa B ∩ Q:=by
    ext p
    simp only [mem_filter,mem_inter,xaS,xaa,xbi,
      xaA,xap,mem_filter,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨hpZ,hp⟩,_hp6⟩,hpP,hpQ⟩
      exact ⟨⟨⟨hpZ,hp⟩,by exact_mod_cast hpP⟩,hpQ⟩
    · rintro ⟨⟨⟨hpZ,hp⟩,hpP⟩,hpQ⟩
      have hPp:xad B < p:=by exact_mod_cast hpP
      exact ⟨⟨⟨hpZ,hp⟩,by omega⟩,hPp,hpQ⟩
  unfold xcD
  rw [hset]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem xcf :
    ∀ᶠ B:ℕ in atTop,0 ≤ xab B ∧ xab B ≤ Real.log B:=by
  have hloglarge : ∀ᶠ B:ℕ in atTop,1 ≤ Real.log (xad B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xbU)).eventually_ge_atTop 1
  filter_upwards [xbq.eventually_ge_atTop 0,
    hloglarge,eventually_gt_atTop 1] with B hℓ hlog hB
  refine ⟨hℓ,?_⟩
  have hr:xaj B = (B:ℝ)/Real.log (xad B):=by
    rw [xcN]
    rfl
  have hRB:xaj B ≤ B:=by
    rw [hr]
    exact div_le_self (Nat.cast_nonneg _) hlog
  exact Real.log_le_log (xcg hB) hRB
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xdq (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
    (S.card:ℝ)*Real.log 2 ≤ Real.log (∏ p ∈ S,p:ℕ):=by
  rw [Nat.cast_prod,Real.log_prod (fun p hp => by exact_mod_cast (hS p hp).ne_zero)]
  calc
    _ = ∑ _p ∈ S,Real.log 2:=by simp
    _ ≤ _:=sum_le_sum (fun p hp => Real.log_le_log (by norm_num)
      (by exact_mod_cast (hS p hp).two_le))
theorem xem {P z:ℝ} (hP:0 < P)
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
  exact (xen S (fun p => z/(p:ℝ)) hx).trans
    (Real.exp_le_exp.mpr (by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hsum (by norm_num:(0:ℝ) ≤ 2)))
theorem xfH {P S:Finset ℕ} (q:ℕ → ℝ)
    (hS:S ⊆ P) (hq : ∀ p ∈ S,1 - q p ≠ 0) :
    xae P q S =
      xbz P q S * ∏ p ∈ S,(1 - q p)⁻¹:=by
  rw [xke q hS,prod_inv_distrib,mul_assoc,
    mul_inv_cancel₀ (prod_ne_zero_iff.mpr hq),mul_one]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xgS {B:ℕ} (hB:1 < B) :
    xat B*xaj B^(1/2:ℝ) = B:=by
  unfold xat
  rw [mul_assoc,← Real.rpow_add (xcg hB)]
  norm_num only [show (1/2:ℝ)+1/2 = 1 by norm_num,Real.rpow_one]
  rw [mul_comm,xcF hB]
theorem xiK
    (hM:PublishedInputs.xah) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,
      xay (xaa B) (1/2) ≤ C*xat B/B:=by
  let C:ℝ:=(4:ℝ)^(-(1/2:ℝ))+1
  have hC:0 < C:=by unfold C; positivity
  refine ⟨C,hC,?_⟩
  have ht:=xdG hM (z:=1/2) (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (Iio_mem_nhds (show (4:ℝ)^(-(1/2:ℝ)) < C by
      dsimp [C]; linarith)),eventually_gt_atTop 1] with B hQ hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (Nat.zero_lt_of_lt hB)
  apply (le_div_iff₀ hB0).mpr
  calc
    _ = (xay (xaa B) (1/2)*xaj B^(1/2:ℝ)) *
        xat B:=by rw [mul_right_comm,mul_assoc,xgS hB]
    _ ≤ C*xat B:=
      mul_le_mul_of_nonneg_right hQ.le (xbW B)
theorem xdI :
    ∀ᶠ B:ℕ in atTop,∀ S:Finset ℕ,S ⊆ xaa B →
      (∏ p ∈ S,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) →
      (∏ p ∈ S,(1 - (1/2:ℝ)/p)⁻¹) ≤ Real.exp 1:=by
  have ht:Tendsto (fun B:ℕ => (32/(5*Real.log 2)) *
      ((B:ℝ)/(xad B:ℝ))) atTop (𝓝 0):=by
    have hp:=((xdm (k:=1) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (32/(5*Real.log 2))
    simpa only [Function.comp_def,xad,Nat.cast_pow,pow_one,mul_zero] using hp
  filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 1] with B hsmall hB
  intro S hS hn
  have hP:(0:ℝ) < xad B:=by
    exact_mod_cast (pow_pos (Nat.zero_lt_of_lt hB) 1000)
  have hprime : ∀ p ∈ S,p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp (hS hp)).1).2
  have hcut : ∀ p ∈ S,(xad B:ℝ) ≤ p:=by
    intro p hp
    exact (mem_filter.mp (hS hp)).2.le
  have hlog2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hcard:(S.card:ℝ) ≤ (16/5:ℝ)*B/Real.log 2:=by
    apply (le_div_iff₀ hlog2).mpr
    refine (xdq S hprime).trans ?_
    have hn0:(0:ℝ) < (∏ p ∈ S,p:ℕ):=by
      exact_mod_cast prod_pos (fun p hp => (hprime p hp).pos)
    simpa only [Real.log_exp] using Real.log_le_log hn0 hn
  apply (xem hP (by norm_num) (by norm_num) S hprime hcut).trans
  apply Real.exp_le_exp.mpr
  calc
    2*(S.card:ℝ)/xad B ≤
        2*((16/5:ℝ)*B/Real.log 2)/xad B:=by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) hP.le
    _ = (32/(5*Real.log 2))*((B:ℝ)/(xad B:ℝ)):=by ring
    _ ≤ 1:=hsmall.le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xbR (S:Finset ℕ) (p:ℕ):ℝ:=
  if p ∈ S then 0 else 1/(2*(p:ℝ) - 1)
theorem xkf {p:ℕ} (hp:2 ≤ p) :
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
theorem xjj {P S:Finset ℕ}
    (hP : ∀ p ∈ P,p.Prime) (hS:S ⊆ P) :
    (∑ p ∈ P,|xbR S p - (1/2:ℝ)/p|) ≤
      1 + ∑ p ∈ S,1/(p:ℝ):=by
  classical
  have hpoint (p:ℕ) (hp:p ∈ P) :
      |xbR S p - (1/2:ℝ)/p| ≤
        1/(p:ℝ)^2+if p ∈ S then 1/(p:ℝ) else 0:=by
    by_cases hs:p ∈ S
    · have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).pos
      simp only [xbR,hs,ite_true,zero_sub,abs_neg,
        abs_of_nonneg (by positivity:(0:ℝ) ≤ (1/2:ℝ)/p)]
      have hh:(1/2:ℝ)/p ≤ 1/(p:ℝ):=
        div_le_div_of_nonneg_right (by norm_num) hp0.le
      linarith [show (0:ℝ) ≤ 1/(p:ℝ)^2 by positivity]
    · simpa only [xbR,hs,ite_false,add_zero] using
        xkf (hP p hp).two_le
  have hsum:=sum_le_sum hpoint
  have heq:P.filter (fun p => p ∈ S) = S:=by
    ext p
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hS h,h⟩⟩
  have hsq:(∑ p ∈ P,1/(p:ℝ)^2) ≤ 1:=by
    simpa using xdt P (by norm_num:(1:ℕ) ≠ 0) (fun p hp => (hP p hp).one_lt)
  rw [sum_add_distrib,← sum_filter,heq] at hsum
  exact hsum.trans (add_le_add_left hsq _)
theorem xdJ {κ:ℝ} (_hκ:0 < κ) :
    ∀ᶠ B:ℕ in atTop,∀ S:Finset ℕ,S ⊆ xaa B →
      (∏ p ∈ S,p:ℕ) ≤ Real.exp (κ*B) → (∑ p ∈ S,1/(p:ℝ)) ≤ 1:=by
  have ht:Tendsto (fun B:ℕ => (κ/Real.log 2) *
      ((B:ℝ)/(xad B:ℝ))) atTop (𝓝 0):=by
    have hp:=((xdm (k:=1) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (κ/Real.log 2)
    simpa only [Function.comp_def,xad,Nat.cast_pow,pow_one,mul_zero] using hp
  filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 1] with B hsmall hB
  intro S hS hn
  have hP0:(0:ℝ) < xad B:=by
    exact_mod_cast (pow_pos (Nat.zero_lt_of_lt hB) 1000)
  have hprime : ∀ p ∈ S,p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp (hS hp)).1).2
  have hlog2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hcard:(S.card:ℝ) ≤ κ*B/Real.log 2:=by
    apply (le_div_iff₀ hlog2).mpr
    refine (xdq S hprime).trans ?_
    have hn0:(0:ℝ) < (∏ p ∈ S,p:ℕ):=by
      exact_mod_cast prod_pos (fun p hp => (hprime p hp).pos)
    simpa only [Real.log_exp] using Real.log_le_log hn0 hn
  calc
    _ ≤ ∑ _p ∈ S,1/(xad B:ℝ):=sum_le_sum (fun p hp =>
      one_div_le_one_div_of_le hP0 (mem_filter.mp (hS hp)).2.le)
    _ = (S.card:ℝ)/xad B:=by simp [div_eq_mul_inv]
    _ ≤ (κ*B/Real.log 2)/xad B:=div_le_div_of_nonneg_right hcard hP0.le
    _ = (κ/Real.log 2)*((B:ℝ)/(xad B:ℝ)):=by ring
    _ ≤ 1:=hsmall.le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xdo (B L:ℕ) (τ C:ℝ) (n:ℕ) :
    xav B L τ C n ≤ xak B n:=by
  unfold xav
  split_ifs
  · exact le_rfl
  · exact xbl B n
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
open Classical in
theorem xiP
    (hM:PublishedInputs.xah) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,∀ n:ℕ,0 < n →
      (n:ℝ) ≤ Real.exp ((16/5:ℝ)*B) →
      xbZ (xaa B) (1/2) n ≤
        C*xak B n/((B:ℝ)*n):=by
  obtain ⟨C,hC,hQ⟩:=xiK hM
  refine ⟨Real.exp 1*C,mul_pos (Real.exp_pos _) hC,?_⟩
  filter_upwards [hQ,xdI,eventually_gt_atTop 1] with B hQB hodds hB
  intro n hn hsize
  have hB0:(0:ℝ) < B:=by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn
  have hr:0 ≤ xaC (Nat.primesLE (xad B)) (1/2) n:=by
    unfold xaC xbH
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
    have hmass:xbZ (xaa B) (1/2) n =
        xbz (xaa B) (fun p => (1/2:ℝ)/p) S *
          ∏ p ∈ S,(1 - (1/2:ℝ)/p)⁻¹:=by
      rw [← hSn,xiO (1/2) hprime hS,
        xfH _ hS hnonzero]
    have hnU:(n:ℝ) ≤ xbi B:=by
      refine hsize.trans (Real.exp_le_exp.mpr ?_)
      nlinarith
    have hunc:xbz (xaa B) (fun p => (1/2:ℝ)/p) S =
        xay (xaa B) (1/2) *
          xaC (Nat.primesLE (xad B)) (1/2) n/n:=by
      rw [← xff (1/2) hprime hS,hSn]
      exact xkc hnU (1/2)
    have hunc0:0 ≤ xbz (xaa B) (fun p => (1/2:ℝ)/p) S:=by
      unfold xbz
      apply mul_nonneg
      · apply prod_nonneg
        intro p hp
        have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hprime p hp).two_le
        have hf:(1/2:ℝ)/p ≤ 1:=(div_le_one (by linarith:(0:ℝ) < p)).mpr (by linarith)
        linarith
      · exact prod_nonneg (fun p _ => div_nonneg (by norm_num) (Nat.cast_nonneg p))
    rw [hmass]
    calc
      _ ≤ xbz (xaa B) (fun p => (1/2:ℝ)/p) S*Real.exp 1:=
        mul_le_mul_of_nonneg_left (hodds S hS (by simpa only [hSn] using hsize)) hunc0
      _ = Real.exp 1*xay (xaa B) (1/2) *
          xaC (Nat.primesLE (xad B)) (1/2) n/n:=by rw [hunc]; ring
      _ ≤ Real.exp 1*(C*xat B/B) *
          xaC (Nat.primesLE (xad B)) (1/2) n/n:=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQB (Real.exp_pos _).le) hr) hn0.le
      _ = _:=by unfold xak; ring
  · rw [xiQ (1/2) n hs]
    exact div_nonneg (mul_nonneg (mul_pos (Real.exp_pos _) hC).le (xbl B n))
      (mul_nonneg hB0.le hn0.le)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xdF {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B):Disjoint A (Nat.primesLE (xad B)):=by
  apply disjoint_left.mpr
  intro p hp hsmall
  have hp0:xad B < p:=by exact_mod_cast (mem_filter.mp (hA hp)).2
  exact (not_lt_of_ge (Nat.mem_primesLE.mp hsmall).1) hp0
theorem xdV {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B):xaH B (∏ p ∈ A,p) = A:=by
  have hp : ∀ p ∈ A,p.Prime:=fun p hp => xan B p (hA hp)
  have hn:(∏ p ∈ A,p) ≠ 0:=prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  rw [xdU hn,Nat.primeFactors_prod hp,inter_eq_left.mpr hA]
theorem xgV {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B) :
    xak B (∏ p ∈ A,p) = Real.log (xad B)*xar B A:=by
  have hp : ∀ p ∈ A,p.Prime:=fun p hp => xan B p (hA hp)
  simp only [xak,xat,xar,
    xaC,ArithmeticFunction.coe_mk,Nat.primeFactors_prod hp,
    xdF hA,ite_true,xbH,
    xeI A hp,xcQ A hp]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem xjg {τ ε:ℝ} (hτ:0 ≤ τ) (hε:0 < ε) :
    ∀ᶠ B:ℕ in atTop,
      xaj B^xas τ ≤ (B:ℝ)^xas τ ∧
      Real.log (xad B)*xaj B^xas τ ≤
        (B:ℝ)^(xas τ+ε):=by
  have hh:0 ≤ xas τ:=by
    have h:=xfg hτ
    have hz:xas 0 = xaD:=by simp [xas]
    rw [hz] at h
    exact xkg.le.trans h
  have hlim:Tendsto (fun B:ℕ => 1000*(Real.log B/(B:ℝ)^ε)) atTop (𝓝 0):=by
    simpa only [mul_zero,Function.comp_def] using
      (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop |>.const_mul 1000
  have hloglarge : ∀ᶠ B:ℕ in atTop,1 ≤ Real.log (xad B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xbU)).eventually_ge_atTop 1
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    hloglarge,eventually_gt_atTop 1] with B hsmall hlog hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hR0:=(xcg hB).le
  have hr:xaj B = (B:ℝ)/Real.log (xad B):=by
    simp [xaj,xad,Nat.cast_pow,Real.log_pow]
  have hRB:xaj B ≤ B:=by
    rw [hr]
    exact div_le_self hB0.le hlog
  have hpow:=Real.rpow_le_rpow hR0 hRB hh
  refine ⟨hpow,?_⟩
  have hlogsmall:Real.log (xad B) ≤ (B:ℝ)^ε:=by
    have h:=(div_le_one (Real.rpow_pos_of_pos hB0 ε)).mp
      (show (1000*Real.log B)/(B:ℝ)^ε ≤ 1 by simpa only [mul_div_assoc] using hsmall)
    simpa only [xad,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] using h
  calc
    _ ≤ (B:ℝ)^ε*(B:ℝ)^xas τ:=
      mul_le_mul hlogsmall hpow (Real.rpow_nonneg hR0 _) (by positivity)
    _ = _:=by rw [← Real.rpow_add hB0]; congr 1; ring
theorem xjh {L:ℕ} (hL:1 ≤ L) {τ ε:ℝ}
    (hτ:0 ≤ τ) (hε:0 < ε) :
    ∀ᶠ B:ℕ in atTop,∀ C:ℝ,
      (∀ S:Finset ℕ,xao B L τ C S ≤ (B:ℝ)^(xas τ+ε)) ∧
      (∀ n:ℕ,xav B L τ C n ≤ (B:ℝ)^(xas τ+ε)):=by
  filter_upwards [xjg hτ hε,eventually_gt_atTop 1] with B hcap hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  intro C
  constructor
  · intro S
    unfold xao
    split_ifs with hreg
    · have hbase:=xeU hB (hreg.total_lower hL)
      have he:(B:ℝ)^xas τ ≤ (B:ℝ)^(xas τ+ε):=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega:1 ≤ B)) (by linarith)
      exact hbase.trans (hcap.1.trans he)
    · positivity
  · intro n
    unfold xav
    split_ifs with hreg
    · by_cases hn:n = 0
      · subst n
        simp [xak,xaC,xbH]
        positivity
      · calc
          _ ≤ Real.log (xad B)*xar B (xaH B n):=
            xgU hn
          _ ≤ Real.log (xad B)*xaj B^xas τ:=
            mul_le_mul_of_nonneg_left (xeU hB (hreg.total_lower hL))
              (Real.log_natCast_nonneg _)
          _ ≤ _:=hcap.2
    · positivity
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xac.total_upper {B L:ℕ} {τ C:ℝ} {S:Finset ℕ}
    (h:xac B L τ C S) (hL:1 ≤ L) :
    (S.card:ℝ) ≤ (1/2+τ)*xab B:=by
  have hL0:(L:ℝ) ≠ 0:=by exact_mod_cast (by omega:L ≠ 0)
  simpa only [div_self hL0,primePrefix,lt_self_iff_false,ite_false] using
    (h.1 L (mem_Icc.mpr ⟨hL,le_rfl⟩)).2
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
noncomputable def xaX (B L:ℕ) (τ C:ℝ) (S:Finset ℕ):Finset (Finset ℕ):=
  S.powerset.filter (fun A => xac B L τ C A ∧ xac B L τ C (S \ A))
theorem xbM {B L:ℕ} {τ C:ℝ} {S A:Finset ℕ} :
    A ∈ xaX B L τ C S ↔
      A ⊆ S ∧ xac B L τ C A ∧ xac B L τ C (S \ A):=by
  classical
  simp [xaX]
abbrev xag (M:ℕ):=(Fin M × Fin M) × (Finset ℕ × Finset ℕ)
noncomputable def xbc {M:ℕ} (e:xag M):ℕ:=∏ p ∈ e.2.1,p
noncomputable def xbb {M:ℕ} (e:xag M):ℕ:=∏ p ∈ e.2.2,p
def xcx {M:ℕ} (e:xag M):ℕ:=e.1.2.val-e.1.1.val
noncomputable def xaw {M:ℕ} (e:xag M):ℕ:=
  (xbb e-xbc e)/xcx e
open Classical in
noncomputable def xdd (B L M:ℕ) (τ C:ℝ) (S:Fin M → Finset ℕ) :
    Finset (xag M):=
  (univ:Finset (Fin M × Fin M)).biUnion (fun ik =>
    ((xaX B L τ C (S ik.1)).product (xaX B L τ C (S ik.2))).image
      (fun ab => (ik,ab)))
def xaO {M:ℕ} (B L T H:ℕ) (τ C:ℝ)
    (e:xag M):Prop:=
  e.1.1 < e.1.2 ∧ H < xcx e ∧ xcx e < T ∧
  0 < xaw e ∧
  xbb e = xbc e+xcx e*xaw e ∧
  (xbc e).Coprime (xbb e) ∧
  (xbc e).Coprime (xaw e) ∧
  (xbb e).Coprime (xaw e) ∧
  xaw e = ∏ p ∈ xaH B (xaw e),p ∧
  xac B L τ C (xaH B (xaw e)) ∧
  (B:ℝ) ≤ Real.log (xaw e) ∧
  Real.log (xaw e) ≤ 2*B ∧
  T*xaw e ≤ xbc e ∧ xbc e ≤ 2*T*xaw e ∧
  T*xaw e ≤ xbb e ∧ xbb e ≤ 2*T*xaw e
open Classical in
noncomputable def xbV (B L T H M:ℕ) (τ C:ℝ) (S:Fin M → Finset ℕ) :
    Finset (xag M):=
  (xdd B L M τ C S).filter (xaO B L T H τ C)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem xip {B L M:ℕ} {τ C:ℝ} {S:Fin M → Finset ℕ}
    {e:xag M} :
    e ∈ xdd B L M τ C S ↔
      e.2.1 ∈ xaX B L τ C (S e.1.1) ∧
      e.2.2 ∈ xaX B L τ C (S e.1.2):=by
  unfold xdd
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
theorem xcO {B L T H M:ℕ} {τ C:ℝ} {S:Fin M → Finset ℕ}
    {e:xag M} :
    e ∈ xbV B L T H M τ C S ↔
      (e.2.1 ∈ xaX B L τ C (S e.1.1) ∧
        e.2.2 ∈ xaX B L τ C (S e.1.2)) ∧
      xaO B L T H τ C e:=by
  simp only [xbV,mem_filter,xip]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xhK {p:ℕ} (hp:p.Prime) {d:ℝ}
    (hd:0 ≤ d) (hd1:d ≤ 1) :
    ((1 - d/p)⁻¹)^2 ≤ 1+24/(p:ℝ):=by
  have hp2:(2:ℝ) ≤ p:=by exact_mod_cast hp.two_le
  have hp0:(0:ℝ) < p:=by linarith
  have hx:1/(p:ℝ) ≤ 1/2:=one_div_le_one_div_of_le (by norm_num) hp2
  have hs0:0 < 1 - d/(p:ℝ):=by
    have:d/(p:ℝ) ≤ 1/2:=(div_le_iff₀ hp0).mpr (by linarith)
    linarith
  have hs1:1 - d/(p:ℝ) ≤ 1:=sub_le_self _ (div_nonneg hd hp0.le)
  have hcube:1 ≤ (1 - d/(p:ℝ))^3*(1+24/(p:ℝ)):=by
    simpa only [div_eq_mul_inv,one_mul] using
      xiD (by positivity:(0:ℝ) ≤ 1/p) hx hd hd1
  have hsquare:(1 - d/(p:ℝ))^3 ≤ (1 - d/(p:ℝ))^2:=by
    exact pow_le_pow_of_le_one hs0.le hs1 (by norm_num)
  have hsq:1 ≤ (1 - d/(p:ℝ))^2*(1+24/(p:ℝ)):=
    hcube.trans (mul_le_mul_of_nonneg_right hsquare (by positivity))
  rw [inv_pow]
  exact (inv_le_iff_one_le_mul₀ (sq_pos_of_pos hs0)).mpr (by simpa only [mul_comm] using hsq)
open Classical in
theorem xhe (P:Finset ℕ) (a b:ℕ → Prop) (f:ℕ → ℝ)
    (hf : ∀ p ∈ P,0 < f p ∧ f p ≤ 1) :
    (∏ p ∈ P.filter (fun p => ¬a p ∧ ¬b p),f p)^2 ≤
      (∏ p ∈ P,f p)^2*(∏ p ∈ P.filter a,(f p)⁻¹)^2 *
        (∏ p ∈ P.filter b,(f p)⁻¹)^2:=by
  rw [← prod_pow,prod_filter]
  have hlocal (p:ℕ) (hp:p ∈ P) :
      (if ¬a p ∧ ¬b p then f p^2 else 1) ≤
        f p^2*(if a p then (f p)⁻¹^2 else 1)*(if b p then (f p)⁻¹^2 else 1):=by
    have heq:f p^2*(f p)⁻¹^2 = 1:=by
      rw [← mul_pow,mul_inv_cancel₀ (hf p hp).1.ne',one_pow]
    have hinv:1 ≤ (f p)⁻¹^2:=one_le_pow₀ ((one_le_inv₀ (hf p hp).1).mpr (hf p hp).2)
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
theorem xhf (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (d:ℕ → ℝ) (hd : ∀ p ∈ P,0 ≤ d p ∧ d p ≤ 1) {j:ℕ} (hj:j ≠ 0) :
    (∏ p ∈ P.filter (fun p => p ∣ j),(1 - d p/p)⁻¹)^2 ≤ xai 24 j:=by
  rw [← prod_pow]
  calc
    _ ≤ ∏ p ∈ P.filter (fun p => p ∣ j),(1+24/(p:ℝ)):=by
      apply Finset.prod_le_prod (fun _ _ => sq_nonneg _)
      intro p hp
      exact xhK (hP p (mem_filter.mp hp).1)
        (hd p (mem_filter.mp hp).1).1 (hd p (mem_filter.mp hp).1).2
    _ ≤ _:=by
      apply prod_le_prod_of_subset_of_one_le
      · intro p hp
        exact (hP p (mem_filter.mp hp).1).mem_primeFactors (mem_filter.mp hp).2 hj
      · intros; positivity
      · intro p _ _
        exact le_add_of_nonneg_right (by positivity)
theorem xhS (κ:ℝ) :
    ∀ᶠ B:ℕ in atTop,∀ (b:ℕ) (S:Finset ℕ),b ≠ 0 →
      (b:ℝ) ≤ Real.exp (κ*B) → S ⊆ b.primeFactors →
      (∀ p ∈ S,xad B ≤ p) →
      (∏ p ∈ S,(1 - 1/(p:ℝ))⁻¹)^2 ≤ Real.exp 1:=by
  have hlim:Tendsto (fun B:ℕ => (4*κ/Real.log 2) *
      ((B:ℝ)/(xad B:ℝ))) atTop (𝓝 0):=by
    have h:=((xdm (k:=1) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (4*κ/Real.log 2)
    simpa only [Function.comp_def,xad,Nat.cast_pow,pow_one,mul_zero] using h
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 1] with B hsmall hB
  intro b S hb hbsize hS hcut
  have hP0:(0:ℝ) < xad B:=by exact_mod_cast pow_pos (Nat.zero_lt_of_lt hB) 1000
  have hprime : ∀ p ∈ S,p.Prime:=fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
  have hprod:(∏ p ∈ S,p) ∣ b:=
    (prod_dvd_prod_of_subset _ _ id hS).trans (Nat.prod_primeFactors_dvd b)
  have hcard:(S.card:ℝ)*Real.log 2 ≤ κ*B:=by
    refine (xdq S hprime).trans ?_
    have hle:(∏ p ∈ S,p:ℕ) ≤ b:=Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hprod
    have hp0:(0:ℝ) < (∏ p ∈ S,p:ℕ):=by exact_mod_cast prod_pos (fun p hp => (hprime p hp).pos)
    have hle' : (∏ p ∈ S,p:ℕ) ≤ (b:ℝ):=by exact_mod_cast hle
    have hbpos:(0:ℝ) < b:=by exact_mod_cast Nat.pos_of_ne_zero hb
    exact (Real.log_le_log hp0 hle').trans
      (by simpa only [Real.log_exp] using Real.log_le_log hbpos hbsize)
  have hinv:=xem hP0 (by norm_num:(0:ℝ) ≤ 1)
    le_rfl S hprime (fun p hp => by exact_mod_cast hcut p hp)
  have hs0:0 ≤ ∏ p ∈ S,(1 - 1/(p:ℝ))⁻¹:=by
    apply prod_nonneg
    intro p hp
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hprime p hp).two_le
    have hinvp:1/(p:ℝ) ≤ 1/2:=one_div_le_one_div_of_le (by norm_num) hp2
    exact inv_nonneg.mpr (by linarith)
  calc
    _ ≤ (Real.exp (2*(S.card:ℝ)/xad B))^2:=pow_le_pow_left₀ hs0 hinv 2
    _ = Real.exp (4*(S.card:ℝ)/xad B):=by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp 1:=by
      apply Real.exp_le_exp.mpr
      have hlog2:0 < Real.log 2:=Real.log_pos (by norm_num)
      have hcard':=(le_div_iff₀ hlog2).mpr hcard
      have h:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard' (by norm_num:(0:ℝ) ≤ 4)) hP0.le
      apply h.trans
      calc
        _ = (4*κ/Real.log 2)*((B:ℝ)/(xad B:ℝ)):=by ring
        _ ≤ 1:=hsmall
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgP {B L T H M:ℕ} {τ C:ℝ}
    {e:xag M} (he:xaO B L T H τ C e) :
    Real.exp (B:ℝ) ≤ xaw e ∧
      (xaw e:ℝ) ≤ Real.exp (2*B):=by
  have hc:(0:ℝ) < xaw e:=by exact_mod_cast he.2.2.2.1
  have hlo:=he.2.2.2.2.2.2.2.2.2.2.1
  have hhi:=he.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨(Real.exp_le_exp.mpr hlo).trans_eq (Real.exp_log hc),
    (Real.exp_log hc).symm.trans_le (Real.exp_le_exp.mpr hhi)⟩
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
noncomputable def xaW (w:Ω → ℝ) (f:Ω → ℝ):ℝ:=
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
theorem xhs {J:Type*} [Fintype J] (w:Ω → ℝ) (f:J → Ω → ℝ) :
    xaW w (fun x => ∑ j,f j x) = ∑ j,xaW w (f j):=by
  simp only [xaW,mul_sum]
  exact sum_comm
theorem xhr (w:Ω → ℝ) (hw : ∀ x,0 ≤ w x)
    {f g:Ω → ℝ} (hfg : ∀ x,f x ≤ g x):xaW w f ≤ xaW w g:=by
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x) (hw x)
end Expectation
section IndependentSites
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
end IndependentSites
section ConditionalSite
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
noncomputable def xds (p:ι → A → ℝ) (K:ι → ι → A → A → ℝ)
    (k:ι):ℝ:=
  xaW (p k) (fun a =>
    ∑ j : {j:ι // j ≠ k},xaW (p j) (fun b => K k j a b^2))
end ConditionalSite
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem xfI {α:Type*} [DecidableEq α]
    (P A:Finset α) (q:α → ℝ) (hA:A ⊆ P) :
    (∑ S ∈ P.powerset,if A ⊆ S then xae P q S else 0) =
      ∏ p ∈ A,q p:=by
  have hm {S:Finset α} (hS:S ⊆ P) (hAS:A ⊆ S) :
      xae P q S =
        (∏ p ∈ A,q p)*xae (P \ A) q (S \ A):=by
    have he:(P \ A) \ (S \ A) = P \ S:=by
      ext p
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hp,ha⟩,hs⟩
        exact ⟨hp,fun h => hs ⟨h,ha⟩⟩
      · rintro ⟨hp,hs⟩
        exact ⟨⟨hp,fun h => hs (hAS h)⟩,fun h => hs h.1⟩
    unfold xae
    rw [he,← prod_sdiff hAS]
    ring
  calc
    _ = ∑ S ∈ P.powerset.filter (fun S => A ⊆ S),xae P q S:=by
      rw [sum_filter]
    _ = ∑ T ∈ (P \ A).powerset,(∏ p ∈ A,q p)*xae (P \ A) q T:=by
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
    _ = _:=by rw [← mul_sum,xct,mul_one]
end JointDickman
end OAI

namespace OAI
open Finset
open scoped BigOperators
open JointDickman.PublishedInputs
namespace JointDickman
section ProbabilityTransfer
variable {Ω:Type*} [Fintype Ω]
theorem xea (w f:Ω → ℝ) (hw : ∀ x,0 ≤ w x)
    (hf : ∀ x,0 ≤ f x):0 ≤ xaW w f:=
  sum_nonneg fun x _ => mul_nonneg (hw x) (hf x)
end ProbabilityTransfer
section CutFamily
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
end CutFamily
section RandomMatrix
variable {Ω ι:Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
end RandomMatrix
section KernelMoments
variable {Ω ι:Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
end KernelMoments
section SiteKernel
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype A]
end SiteKernel
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xcy {ι κ:Type*} [Fintype ι] [DecidableEq κ]
    (row col:ι → κ) (v:ι → ℝ) (i k:κ):ℝ:=
  ∑ e,((if i = row e then if k = col e then v e else 0 else 0)+
    (if i = col e then if k = row e then v e else 0 else 0))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open PublishedInputs
open scoped Topology
noncomputable def xcJ {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xag M → ℝ)
    (e:xag M) (R:Finset ℕ):ℝ:=
  (xav B L τ C (xbc e) *
    xao B L τ C (S e.1.1 \ e.2.1) *
    (xav B L τ C (xbb e) *
      xao B L τ C (S e.1.2 \ e.2.2)) *
    (xav B L τ C (xaw e) *
      xao B L τ C R))/(B:ℝ)*χ e
noncomputable def xbD (B:ℕ) (R:(xaa B).powerset):ℝ:=
  xae (xaa B) (fun p => 1/(p:ℝ)) R.val
theorem xcL (B:ℕ) (R:(xaa B).powerset) :
    0 ≤ xbD B R:=by
  apply xbv (mem_powerset.mp R.property)
  intro p hp
  have hp1:(1:ℝ) ≤ p:=by exact_mod_cast (xan B p hp).one_le
  exact ⟨by positivity,(div_le_one (by linarith:(0:ℝ) < p)).mpr hp1⟩
theorem xgD {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xag M → ℝ)
    (hχ : ∀ e,0 ≤ χ e) (e:xag M) (R:Finset ℕ) :
    0 ≤ xcJ B L τ C S χ e R:=by
  unfold xcJ
  exact mul_nonneg (div_nonneg
    (mul_nonneg
      (mul_nonneg (mul_nonneg (xaZ _ _ _ _ _)
        (xca _ _ _ _ _))
        (mul_nonneg (xaZ _ _ _ _ _)
          (xca _ _ _ _ _)))
      (mul_nonneg (xaZ _ _ _ _ _)
        (xca _ _ _ _ _))) (Nat.cast_nonneg B)) (hχ e)
noncomputable def xbd {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xag M → ℝ)
    (e:xag M):ℝ:=
  xaW (xbD B)
    (fun R => xcJ B L τ C S χ e R.val)
noncomputable def xaL (B L T H M:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xag M → ℝ):Fin M → Fin M → ℝ:=
  xcy (fun e:xbV B L T H M τ C S => e.val.1.1)
    (fun e => e.val.1.2) (fun e => xbd B L τ C S χ e.val)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open PublishedInputs
open scoped Topology
theorem xgw {ι κ:Type*} [Fintype ι] [DecidableEq κ]
    (row col:ι → κ) (v:ι → ℝ) (hv : ∀ e,0 ≤ v e) (i k:κ) :
    0 ≤ xcy row col v i k:=by
  apply sum_nonneg
  intro e _
  apply add_nonneg <;> split_ifs <;> first | exact hv e | exact le_rfl
theorem xgy {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xag M → ℝ)
    (hχ : ∀ e,0 ≤ χ e) (e:xag M) :
    0 ≤ xbd B L τ C S χ e:=by
  exact xea _ _ (xcL B)
    (fun R => xgD B L τ C S χ hχ e R.val)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open PublishedInputs
open scoped Topology
noncomputable def xaY (B L:ℕ) (τ C:ℝ):ℝ:=
  xaW (xbD B)
    (fun R => xao B L τ C R.val)
theorem xiZ (B L:ℕ) (τ C:ℝ) (S:Finset ℕ) :
    xao B L τ C S ≤ xar B S:=by
  unfold xao
  split_ifs
  · exact le_rfl
  · unfold xar
    exact mul_nonneg (Real.rpow_nonneg (by unfold xaj; positivity) _) (by positivity)
theorem xhJ (B:ℕ) :
    xaW (xbD B) (fun R => xar B R.val) =
      xaj B^(1/2:ℝ)*xay (xaa B) (1/2):=by
  have he:=xcu (xaa B)
    (fun p => 1/(p:ℝ)) (fun _ => (1/2:ℝ))
  simp only [prod_const] at he
  have hlocal (p:ℕ):1-1/(p:ℝ)+1/(p:ℝ)*(1/2) = 1-(1/2)/(p:ℝ):=by ring
  simp_rw [hlocal] at he
  unfold xaW xbD
  change (∑ x:(xaa B).powerset,
    (fun R:Finset ℕ => xae (xaa B) (fun p => 1/(p:ℝ)) R *
      xar B R) x.val) = _
  calc
    _ = ∑ R ∈ (xaa B).powerset,
        xae (xaa B) (fun p => 1/(p:ℝ)) R*xar B R:=
      Finset.sum_coe_sort _ _
    _ = xaj B^(1/2:ℝ)*
        ∑ R ∈ (xaa B).powerset,
          xae (xaa B) (fun p => 1/(p:ℝ)) R*(1/2:ℝ)^R.card:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro R _
      unfold xar
      ring
    _ = _:=by rw [he]; rfl
theorem xcn (B L:ℕ) (τ C:ℝ) :
    0 ≤ xaY B L τ C:=
  xea _ _ (xcL B)
    (fun R => xca B L τ C R.val)
theorem xek (hM:xah) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (L:ℕ) (τ C:ℝ),
      xaY B L τ C ≤ K:=by
  let K:ℝ:=(4:ℝ)^(-(1/2:ℝ))+1
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  have ht:=xdG hM (z:=1/2) (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (Iio_mem_nhds (show (4:ℝ)^(-(1/2:ℝ)) < K by
    dsimp [K]; linarith))] with B hB
  intro L τ C
  calc
    _ ≤ xaW (xbD B) (fun R => xar B R.val):=
      xhr _ (xcL B)
        (fun R => xiZ B L τ C R.val)
    _ = xaj B^(1/2:ℝ)*xay (xaa B) (1/2):=
      xhJ B
    _ ≤ K:=by simpa only [mul_comm] using hB.le
theorem xdg {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xag M → ℝ)
    (e:xag M) :
    xbd B L τ C S χ e =
      (xav B L τ C (xbc e)*
        xao B L τ C (S e.1.1 \ e.2.1)*
        (xav B L τ C (xbb e)*
          xao B L τ C (S e.1.2 \ e.2.2))*
        xav B L τ C (xaw e))/(B:ℝ)*χ e*
          xaY B L τ C:=by
  unfold xbd xaY xaW xcJ
  rw [mul_sum]
  apply sum_congr rfl
  intro R _
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem xgO {M:ℕ} (B L T H:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (w:xag M → ℝ) (i k:Fin M) :
    (∑ e ∈ xbV B L T H M τ C S,
      if e.1 = (i,k) then w e else 0) =
      ∑ A ∈ xaX B L τ C (S i),
        ∑ D ∈ xaX B L τ C (S k),
          if xaO B L T H τ C ((i,k),(A,D))
          then w ((i,k),(A,D)) else 0:=by
  rw [← sum_filter]
  let J:=((xaX B L τ C (S i)).product
    (xaX B L τ C (S k))).filter
      (fun ab => xaO B L T H τ C ((i,k),ab))
  have heq:(∑ e ∈ (xbV B L T H M τ C S).filter (fun e => e.1 = (i,k)),w e) =
      ∑ ab ∈ J,w ((i,k),ab):=by
    apply sum_bij (fun e _ => e.2)
    · intro e he
      obtain ⟨he,hpair⟩:=mem_filter.mp he
      obtain ⟨hs,ha⟩:=xcO.mp he
      apply mem_filter.mpr
      constructor
      · simp only [Finset.product_eq_sprod,mem_product]
        simpa only [hpair] using hs
      · have heq:e = ((i,k),e.2):=Prod.ext hpair rfl
        exact heq ▸ ha
    · intro e he f hf hef
      have hepair:=(mem_filter.mp he).2
      have hfpair:=(mem_filter.mp hf).2
      exact Prod.ext (hepair.trans hfpair.symm) hef
    · intro ab hab
      obtain ⟨hs,ha⟩:=mem_filter.mp hab
      refine ⟨((i,k),ab),?_,rfl⟩
      apply mem_filter.mpr
      refine ⟨xcO.mpr ⟨?_,ha⟩,rfl⟩
      simpa only [Finset.product_eq_sprod,mem_product] using hs
    · intro e he
      exact congrArg w (Prod.ext (mem_filter.mp he).2 rfl)
  rw [heq]
  dsimp [J]
  rw [sum_filter,sum_product]
open Classical in
theorem xcM {M:ℕ} (B L T H:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xag M → ℝ) (i k:Fin M) (hik:i < k) :
    xaL B L T H M τ C S χ i k =
      ∑ A ∈ xaX B L τ C (S i),
        ∑ D ∈ xaX B L τ C (S k),
          if xaO B L T H τ C ((i,k),(A,D))
          then xbd B L τ C S χ ((i,k),(A,D)) else 0:=by
  classical
  rw [← xgO B L T H τ C S (xbd B L τ C S χ) i k]
  unfold xaL xcy
  change (∑ e:xbV B L T H M τ C S,
    (fun e:xag M =>
      (if i = e.1.1 then if k = e.1.2 then xbd B L τ C S χ e else 0 else 0)+
      (if i = e.1.2 then if k = e.1.1 then xbd B L τ C S χ e else 0 else 0)) e.val) = _
  trans ∑ e ∈ xbV B L T H M τ C S,
    ((if i = e.1.1 then if k = e.1.2 then xbd B L τ C S χ e else 0 else 0)+
      (if i = e.1.2 then if k = e.1.1 then xbd B L τ C S χ e else 0 else 0))
  · exact sum_coe_sort (xbV B L T H M τ C S)
      (fun (e:xag M) =>
        (if i = e.1.1 then if k = e.1.2 then xbd B L τ C S χ e else 0 else 0)+
        (if i = e.1.2 then if k = e.1.1 then xbd B L τ C S χ e else 0 else 0))
  · apply sum_congr rfl
    intro e he
    have heord:=(xcO.mp he).2.1
    have hback : ¬(i = e.1.2 ∧ k = e.1.1):=by
      rintro ⟨hi,hk⟩
      rw [← hi,← hk] at heord
      exact (not_lt_of_ge hik.le) heord
    have hpair:e.1 = (i,k) ↔ i = e.1.1 ∧ k = e.1.2:=by
      simp only [Prod.ext_iff]
      exact and_congr eq_comm eq_comm
    by_cases hi:i = e.1.1 <;> by_cases hk:k = e.1.2 <;>
      by_cases hi' : i = e.1.2 <;> by_cases hk' : k = e.1.1 <;>
      simp_all only [ite_true,ite_false,add_zero,not_true_eq_false,and_self,
        and_false,false_and,not_false_eq_true]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def xcm (Z j b:ℕ):Finset ℕ:=
  (xaS Z).filter (fun p => ¬p ∣ j ∧ ¬p ∣ b)
theorem xhE (κ:ℝ) :
    ∀ᶠ B:ℕ in atTop,∀ Z j b:ℕ,j ≠ 0 → b ≠ 0 →
      (b:ℝ) ≤ Real.exp (κ*B) → Disjoint b.primeFactors (Nat.primesLE (xad B)) →
      (∏ p ∈ xcm Z j b,(1 - xaM (xad B) p))^2 ≤
        xbG (xad B) Z^2*xai 24 j*Real.exp 1:=by
  classical
  filter_upwards [xhS κ] with B hlarge
  intro Z j b hj hb hbsize hbrough
  let P:=xaS Z
  let d:=fun p => 1 - xbo (xad B) p
  let f:=fun p => 1 - xaM (xad B) p
  have hP (p:ℕ) (hp:p ∈ P):p.Prime:=(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hd (p:ℕ) (_hp:p ∈ P):0 ≤ d p ∧ d p ≤ 1:=by
    have h:=xbS (xad B) p
    dsimp [d]
    constructor <;> linarith
  have hf (p:ℕ) (hp:p ∈ P):0 < f p ∧ f p ≤ 1:=by
    have h:=xcp (xad B) p (hP p hp)
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hP p hp).two_le
    have hp0:(0:ℝ) < p:=by linarith
    have hinv:1/(p:ℝ) ≤ 1/2:=one_div_le_one_div_of_le (by norm_num) hp2
    dsimp [f]
    constructor <;> linarith
  have hjfactor:(∏ p ∈ P.filter (fun p => p ∣ j),(f p)⁻¹)^2 ≤ xai 24 j:=
    xhf P hP d hd hj
  let S:=P.filter (fun p => p ∣ b)
  have hS:S ⊆ b.primeFactors:=fun p hp =>
    (hP p (mem_filter.mp hp).1).mem_primeFactors (mem_filter.mp hp).2 hb
  have hcut (p:ℕ) (hp:p ∈ S):xad B ≤ p:=by
    by_contra h
    have hpP:p ∈ Nat.primesLE (xad B):=
      Nat.mem_primesLE.mpr ⟨Nat.le_of_lt (Nat.lt_of_not_ge h),hP p (mem_filter.mp hp).1⟩
    exact disjoint_left.mp hbrough (hS hp) hpP
  have hinv:=hlarge b S hb hbsize hS hcut
  have hbprod:(∏ p ∈ S,(f p)⁻¹) ≤ ∏ p ∈ S,(1 - 1/(p:ℝ))⁻¹:=by
    apply Finset.prod_le_prod
    · intro p hp
      exact inv_nonneg.mpr (hf p (mem_filter.mp hp).1).1.le
    · intro p hp
      have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hP p (mem_filter.mp hp).1).two_le
      have hinvp:1/(p:ℝ) ≤ 1/2:=one_div_le_one_div_of_le (by norm_num) hp2
      apply (inv_le_inv₀ (hf p (mem_filter.mp hp).1).1 (by linarith:0 < 1 - 1/(p:ℝ))).mpr
      have h:=(xcp (xad B) p (hP p (mem_filter.mp hp).1)).2.1
      dsimp [f]
      linarith
  have hbfactor:(∏ p ∈ S,(f p)⁻¹)^2 ≤ Real.exp 1:=
    (pow_le_pow_left₀ (prod_nonneg (fun p hp => inv_nonneg.mpr (hf p (mem_filter.mp hp).1).1.le)) hbprod 2).trans hinv
  have hdelete:=xhe P (fun p => p ∣ j) (fun p => p ∣ b) f hf
  have hpost:(∏ p ∈ P,f p)^2*(∏ p ∈ P.filter (fun p => p ∣ j),(f p)⁻¹)^2 *
      (∏ p ∈ S,(f p)⁻¹)^2 ≤
      xbG (xad B) Z^2*xai 24 j*Real.exp 1:=by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hjfactor (sq_nonneg _)
    · exact hbfactor
    · exact sq_nonneg _
    · exact mul_nonneg (sq_nonneg _) (zero_le_one.trans (xbT (by norm_num) j))
  have hdelete' : (∏ p ∈ xcm Z j b,f p)^2 ≤
      (∏ p ∈ P,f p)^2*(∏ p ∈ P.filter (fun p => p ∣ j),(f p)⁻¹)^2 *
        (∏ p ∈ S,(f p)⁻¹)^2:=by
    convert! hdelete using 1 <;> simp only [xcm,P,S] <;> congr!
  exact hdelete'.trans hpost
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbf {k p:ℕ}
    (root:Fin k → ZMod p) (θ:Fin k → ℝ) (r:ZMod p):ℝ:=
  ∏ i ∈ univ.filter (fun i => root i = r),θ i
theorem xed
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ)
      (root : ∀ p:P,Fin k → ZMod p.val) (θ:P → Fin k → ℝ)
      (a b Z:ℕ),a ≤ b → 2 ≤ Z →
      (∀ p ∈ P,p.Prime ∧ p ≤ Z ∧ 2*k ≤ p) →
      (∀ p i,0 ≤ θ p i ∧ θ p i ≤ 1) →
      (∑ n ∈ Ico a b,∏ p:P,xbf (root p) (θ p) (n:ZMod p.val)) ≤
      C*((b:ℝ) - a) *
        (∏ p:P,(∑ r ∈ range p.val,
          xbf (root p) (θ p) (r:ZMod p.val))/p.val) +
        2*(Z+1:ℝ)*(Z:ℝ)^k:=by
  classical
  obtain ⟨C,hC,hbound⟩:=xiW hFord hM hk
  refine ⟨C,hC,?_⟩
  intro P root θ a b Z hab hZ hP hθ
  let I:Finset (Fin k):=univ
  let Ω:={S:Finset (Fin k) // S ∈ I.powerset}
  let μ (p:P) (S:Ω):=xae I (fun i => 1 - θ p i) S.val
  let A (p:P) (S:Ω):=S.val.image (root p)
  have hμ (p:P) (S:Ω):0 ≤ μ p S:=
    xbv (mem_powerset.mp S.property) (by
      intro i _
      constructor <;> linarith [(hθ p i).1,(hθ p i).2])
  have hμ1 (p:P) : ∑ S:Ω,μ p S = 1:=by
    rw [I.powerset.sum_coe_sort (fun S => xae I (fun i => 1 - θ p i) S)]
    exact xct I _
  have hA (p:P) (S:Ω):(A p S).card ≤ k:=by
    calc
      _ ≤ S.val.card:=card_image_le
      _ ≤ I.card:=card_le_card (mem_powerset.mp S.property)
      _ = k:=by simp [I]
  have hpoint (p:P) (n:ℕ) :
      (∑ S:Ω,μ p S*(if (n:ZMod p.val) ∈ A p S then 0 else 1)) =
        xbf (root p) (θ p) (n:ZMod p.val):=by
    change (∑ S:Ω,xae I (fun i => 1 - θ p i) S.val *
      (if (n:ZMod p.val) ∈ S.val.image (root p) then 0 else 1)) = _
    rw [I.powerset.sum_coe_sort (fun S => xae I (fun i => 1 - θ p i) S *
      (if (n:ZMod p.val) ∈ S.image (root p) then 0 else 1))]
    exact xdL I (root p) (θ p) n
  have hdensity (p:P) :
      (∑ S:Ω,μ p S*(1 - ((A p S).card:ℝ)/p.val)) =
        (∑ r ∈ range p.val,xbf (root p) (θ p) (r:ZMod p.val))/p.val:=by
    let:NeZero p.val:=⟨(hP p.val p.property).1.ne_zero⟩
    have h:=xfO (show 0 < Fintype.card (ZMod p.val) by
      rw [ZMod.card]; exact (hP p.val p.property).1.pos) I (root p) (θ p)
    simp only [ZMod.card] at h
    change (∑ S:Ω,xae I (fun i => 1 - θ p i) S.val *
      (1 - ((S.val.image (root p)).card:ℝ)/p.val)) = _
    rw [I.powerset.sum_coe_sort (fun S => xae I (fun i => 1 - θ p i) S *
      (1 - ((S.image (root p)).card:ℝ)/p.val)),h]
    congr 1
    have hp:=xdp (fun r:ZMod p.val =>
      (xbf (root p) (θ p) r:ℂ))
    exact_mod_cast hp
  have h:=hbound P (fun _ => Ω) μ A a b Z hab hZ hP hμ hμ1 hA
  simpa only [hpoint,hdensity] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xjK {p:ℕ} [NeZero p]
    (t:ℝ) (a b:ZMod p) (hab:a ≠ b) :
    (∑ x:ZMod p,xaf t a x*xaf t b x)/p ≤
      (1 - (1 - t)/p)^2:=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  rw [xfc t t a b hab,ZMod.card]
  have heq:(1 - (1 - t)/(p:ℝ))^2 - ((p:ℝ) - 2+t+t)/p =
      ((1 - t)/p)^2:=by field_simp; ring
  nlinarith [sq_nonneg ((1 - t)/(p:ℝ))]
theorem xda {p:ℕ} [Fact p.Prime] (b j x:ZMod p) (hj:j ≠ 0) :
    b+j*x = 0 ↔ x = -b/j:=by
  rw [eq_div_iff hj]
  constructor <;> intro h <;> linear_combination h
open Classical in
theorem xec {p:ℕ} (a b x:ZMod p) (t:ℝ) :
    xbf ![a,b] (fun _ => t) x = xaf t a x*xaf t b x:=by
  unfold xbf
  rw [prod_filter,Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,xaf]
  apply congrArg₂ (fun u v:ℝ => u*v)
  · exact @ite_cond_congr ℝ (a = x) (x = a) _ (Classical.propDecidable (x = a)) t 1 (propext eq_comm)
  · exact @ite_cond_congr ℝ (b = x) (x = b) _ (Classical.propDecidable (x = b)) t 1 (propext eq_comm)
theorem xka
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ) (θ:ℕ → ℝ) (j b u v Z:ℕ),
      u ≤ v → 2 ≤ Z →
      (∀ p ∈ P,p.Prime ∧ p ≤ Z ∧ 4 ≤ p ∧ ¬ p ∣ j ∧ ¬ p ∣ b) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ n ∈ Ico u v,∏ p ∈ P,
        xaf (θ p) 0 (n:ZMod p) *
          xaf (θ p) 0 ((b:ZMod p)+j*n)) ≤
        C*((v:ℝ) - u)*(∏ p ∈ P,(1 - (1 - θ p)/p))^2 +
          2*(Z+1:ℝ)*(Z:ℝ)^2:=by
  obtain ⟨C,hC,hbound⟩:=xed hFord hM (by norm_num:0 < (2:ℕ))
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
  have heq (p:P) (x:ZMod p.val):xbf (root p) (t p) x =
      xaf (θ p.val) 0 x*xaf (θ p.val) 0 ((b:ZMod p.val)+j*x):=by
    let:Fact p.val.Prime:=⟨(hP p.val p.property).1⟩
    have hj:(j:ZMod p.val) ≠ 0:=by simpa only [ne_eq,ZMod.natCast_eq_zero_iff] using (hP p.val p.property).2.2.2.1
    change xbf ![0,-(b:ZMod p.val)/(j:ZMod p.val)] (fun _ => θ p.val) x = _
    rw [xec]
    congr 1
    by_cases hx:x = -(b:ZMod p.val)/(j:ZMod p.val)
    · simp [xaf,xda _ _ _ hj,hx]
    · simp [xaf,xda _ _ _ hj,hx]
  have hmean (p:P):(∑ x ∈ range p.val,xbf (root p) (t p) (x:ZMod p.val))/p.val ≤
      (1 - (1 - θ p.val)/p.val)^2:=by
    let:Fact p.val.Prime:=⟨(hP p.val p.property).1⟩
    have h:=xjK (θ p.val) (0:ZMod p.val)
      (-(b:ZMod p.val)/(j:ZMod p.val)) (hroot p)
    rw [xeL] at h
    have hpoint (x:ZMod p.val):xbf (root p) (t p) x =
        xaf (θ p.val) 0 x*xaf (θ p.val) (-(b:ZMod p.val)/(j:ZMod p.val)) x:=by
      exact xec _ _ _ _
    simpa only [hpoint] using h
  have hh:=hbound P root t u v Z huv hZ
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1,(hP p hp).2.2.1⟩)
    (fun p _ => hθ p.val p.property)
  simp_rw [heq] at hh
  have hprod:(∏ p:P,(∑ x ∈ range p.val,xbf (root p) (t p) (x:ZMod p.val))/p.val) ≤
      (∏ p ∈ P,(1 - (1 - θ p)/p))^2:=by
    calc
      _ ≤ ∏ p:P,(1 - (1 - θ p.val)/p.val)^2:=Finset.prod_le_prod
        (fun p _ => div_nonneg (sum_nonneg (fun x _ => by
          rw [heq]
          exact mul_nonneg (xbs _ _ (hθ p.val p.property).1)
            (xbs _ _ (hθ p.val p.property).1))) (Nat.cast_nonneg _))
        (fun p _ => hmean p)
      _ = _:=by rw [prod_pow,P.prod_coe_sort (fun p:ℕ => (1 - (1 - θ p)/p))]
  have hweight (n:ℕ):(∏ p:P,xaf (θ p.val) 0 (n:ZMod p.val) *
      xaf (θ p.val) 0 ((b:ZMod p.val)+j*n)) =
      ∏ p ∈ P,xaf (θ p) 0 (n:ZMod p)*xaf (θ p) 0 ((b:ZMod p)+j*n):=
    P.prod_coe_sort (fun p:ℕ => xaf (θ p) 0 (n:ZMod p) *
      xaf (θ p) 0 ((b:ZMod p)+j*n))
  simp_rw [hweight] at hh
  simp_rw [heq] at hprod
  refine hh.trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_left hprod (mul_nonneg hC.le (sub_nonneg.mpr (by exact_mod_cast huv)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgX (B Z b j n:ℕ) :
    xak B n*xak B (b+j*n) ≤ xat B^2 *
      ∏ p ∈ xcm Z j b,xaf (xbo (xad B) p) 0 (n:ZMod p) *
        xaf (xbo (xad B) p) 0 ((b:ZMod p)+j*n):=by
  classical
  let f:=fun p => xaf (xbo (xad B) p) 0 (n:ZMod p) *
    xaf (xbo (xad B) p) 0 ((b:ZMod p)+j*n)
  have hf0 (p:ℕ):0 ≤ f p:=mul_nonneg
    (xbs _ _ (xbS (xad B) p).1)
    (xbs _ _ (xbS (xad B) p).1)
  have hf1 (p:ℕ):f p ≤ 1:=by
    have h:=mul_le_mul (xeW (0:ZMod p) n (xbS (xad B) p).2)
      (xeW (0:ZMod p) ((b:ZMod p)+j*n) (xbS (xad B) p).2)
      (xbs _ _ (xbS (xad B) p).1) zero_le_one
    simpa only [mul_one] using h
  have hprod:(∏ p ∈ xaS Z,f p) ≤ ∏ p ∈ xcm Z j b,f p:=
    prod_le_prod_of_subset_of_le_one (filter_subset _ _) (fun p _ => hf0 p) (fun p _ _ => hf1 p)
  calc
    _ ≤ (xat B*xcb (xad B) Z n) *
        (xat B*xcb (xad B) Z (b+j*n)):=
      mul_le_mul (xdW B Z n) (xdW B Z (b+j*n))
        (xbl _ _) (mul_nonneg (xbW _) (xdr _ _ _))
    _ = xat B^2 * ∏ p ∈ xaS Z,f p:=by
      simp only [xcb,f,prod_mul_distrib,Nat.cast_add,Nat.cast_mul]
      ring
    _ ≤ _:=mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem xgW {δ:ℝ} (hδ:0 < δ) :
    ∀ᶠ B:ℕ in atTop,∀ L:ℝ,Real.exp (δ*B) ≤ L →
      xat B^2 *
        (2*(xaA (δ/8) B+1:ℝ)*(xaA (δ/8) B:ℝ)^2) ≤ L:=by
  have hlim:Tendsto (fun B:ℕ => 4*((B:ℝ)^2 /
      Real.exp ((5*δ/8)*B))) atTop (𝓝 0):=by
    have h:=(isLittleO_pow_exp_pos_mul_atTop 2 (by linarith:0 < 5*δ/8)).tendsto_div_nhds_zero
    simpa only [Function.comp_def,mul_zero] using
      (h.comp tendsto_natCast_atTop_atTop).const_mul 4
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    xgR,xcX (by linarith:0 < δ/8)]
    with B hsmall hscale hcut
  intro L hL
  have hF:1 ≤ Real.exp ((δ/8)*B):=by
    have hZ1:(1:ℝ) ≤ xaA (δ/8) B:=by exact_mod_cast (show 1 ≤ xaA (δ/8) B by omega)
    exact hZ1.trans hcut.2.2.2
  have hZ0:(0:ℝ) ≤ xaA (δ/8) B:=Nat.cast_nonneg _
  have hZF:(xaA (δ/8) B:ℝ)+1 ≤ 2*Real.exp ((δ/8)*B):=by linarith [hcut.2.2.2]
  have heq:Real.exp ((δ/8)*B)^3*Real.exp ((5*δ/8)*B) = Real.exp (δ*B):=by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (B:ℝ)^2*(2*(2*Real.exp ((δ/8)*B))*Real.exp ((δ/8)*B)^2):=by
      apply mul_le_mul (pow_le_pow_left₀ (xbW B) hscale 2)
      · gcongr
        exact hcut.2.2.2
      · positivity
      · positivity
    _ = (4*((B:ℝ)^2/Real.exp ((5*δ/8)*B)))*Real.exp (δ*B):=by
      rw [← heq]
      field_simp
      ring
    _ ≤ 1*Real.exp (δ*B):=mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
    _ ≤ L:=by simpa only [one_mul] using hL
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xha
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {δ:ℝ} (hδ:0 < δ) (κ:ℝ) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,∀ j b u v:ℕ,
      j ≠ 0 → b ≠ 0 → (b:ℝ) ≤ Real.exp (κ*B) →
      Disjoint b.primeFactors (Nat.primesLE (xad B)) →
      u ≤ v → Real.exp (δ*B) ≤ (v:ℝ) - u →
      (∑ n ∈ Ico u v,xak B n*xak B (b+j*n)) ≤
        C*((v:ℝ) - u)*xai 24 j:=by
  classical
  obtain ⟨C,hC,hsieve⟩:=xka hFord hM
  obtain ⟨M,hM0,hnorm⟩:=xgZ hM
    (by linarith:0 < (δ/8)/2)
  refine ⟨C*M^2*Real.exp 1+1,by positivity,?_⟩
  filter_upwards [xcX (by linarith:0 < δ/8),
    xhE κ,xgW hδ,
    eventually_gt_atTop 1] with B hcut hgood herror hB
  intro j b u v hj hb hbsize hbrough huv hL
  let Z:=xaA (δ/8) B
  let P:=xcm Z j b
  let θ:=xbo (xad B)
  have hP (p:ℕ) (hp:p ∈ P) :
      p.Prime ∧ p ≤ Z ∧ 4 ≤ p ∧ ¬p ∣ j ∧ ¬p ∣ b:=by
    obtain ⟨hpS,hpj,hpb⟩:=mem_filter.mp hp
    obtain ⟨hpZ,hp6⟩:=mem_filter.mp hpS
    obtain ⟨hpZ,hpp⟩:=Nat.mem_primesLE.mp hpZ
    exact ⟨hpp,hpZ,by omega,hpj,hpb⟩
  have hs:=hsieve P θ j b u v Z huv hcut.1 hP (fun p _ => xbS _ p)
  have hg:=hgood Z j b hj hb hbsize hbrough
  have hn:=hnorm B Z hB hcut.2.1 hcut.2.2.1
  have hL0:0 ≤ (v:ℝ) - u:=sub_nonneg.mpr (by exact_mod_cast huv)
  have hS0:0 ≤ xai 24 j:=zero_le_one.trans (xbT (by norm_num) j)
  have hscaled:xat B^2*(∏ p ∈ P,(1 - (1 - θ p)/p))^2 ≤
      M^2*xai 24 j*Real.exp 1:=by
    calc
      _ ≤ xat B^2 *
          (xbG (xad B) Z^2*xai 24 j*Real.exp 1):=
        mul_le_mul_of_nonneg_left hg (sq_nonneg _)
      _ = (xat B*xbG (xad B) Z)^2 *
          xai 24 j*Real.exp 1:=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (xbW B) (xeX _ _)) hn 2) hS0)
        (Real.exp_pos _).le
  have herr:=herror ((v:ℝ) - u) hL
  calc
    _ ≤ ∑ n ∈ Ico u v,xat B^2 *
        ∏ p ∈ P,xaf (θ p) 0 (n:ZMod p) *
          xaf (θ p) 0 ((b:ZMod p)+j*n):=
      sum_le_sum (fun n _ => xgX B Z b j n)
    _ = xat B^2*(∑ n ∈ Ico u v,
        ∏ p ∈ P,xaf (θ p) 0 (n:ZMod p) *
          xaf (θ p) 0 ((b:ZMod p)+j*n)):=by rw [mul_sum]
    _ ≤ xat B^2 *
        (C*((v:ℝ) - u)*(∏ p ∈ P,(1 - (1 - θ p)/p))^2 +
          2*(Z+1:ℝ)*(Z:ℝ)^2):=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ ≤ C*((v:ℝ) - u)*(M^2*xai 24 j*Real.exp 1)+((v:ℝ) - u):=by
      rw [mul_add]
      apply add_le_add (b:=C*((v:ℝ) - u)*(M^2*xai 24 j*Real.exp 1)) ?_ herr
      calc
        _ = C*((v:ℝ) - u)*(xat B^2*(∏ p ∈ P,(1 - (1 - θ p)/p))^2):=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_left hscaled (mul_nonneg hC.le hL0)
    _ ≤ C*((v:ℝ) - u)*(M^2*xai 24 j*Real.exp 1) +
        ((v:ℝ) - u)*xai 24 j:=
      add_le_add le_rfl (le_mul_of_one_le_right hL0 (xbT (by norm_num) j))
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xjZ
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah) {δ:ℝ} (hδ:0 < δ) (κ:ℝ) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T q j b:ℕ,
      0 < T → Real.exp (δ*B) ≤ (q:ℝ) → T*q ≤ b → j ≠ 0 →
      (b:ℝ) ≤ Real.exp (κ*B) →
      Disjoint b.primeFactors (Nat.primesLE (xad B)) →
      (∑ c ∈ Ico q (4*q),
        (xak B c*xak B (b+j*c))/(b+j*c:ℕ)) ≤
          K/(T:ℝ)*xai 24 j:=by
  obtain ⟨K,hK,hbound⟩:=xha hFord hM hδ κ
  refine ⟨3*K,by positivity,?_⟩
  filter_upwards [hbound] with B hB
  intro T q j b hT hq hTb hj hbsize hbrough
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hqr:(0:ℝ) < q:=lt_of_lt_of_le (Real.exp_pos _) hq
  have hq0:0 < q:=by exact_mod_cast hqr
  have hb:b ≠ 0:=Nat.ne_of_gt (lt_of_lt_of_le (Nat.mul_pos hT hq0) hTb)
  have hlen:Real.exp (δ*B) ≤ (4*q:ℕ)-(q:ℝ):=by
    push_cast
    linarith
  have hsum:=hB j b q (4*q) hj hb hbsize hbrough (by omega) hlen
  have hden0:(0:ℝ) < (T:ℝ)*q:=mul_pos hTr hqr
  calc
    _ ≤ (∑ c ∈ Ico q (4*q),xak B c*xak B (b+j*c))/((T:ℝ)*q):=by
      rw [sum_div]
      apply sum_le_sum
      intro c _
      have hden:(T:ℝ)*q ≤ (b+j*c:ℕ):=by
        exact_mod_cast hTb.trans (Nat.le_add_right b (j*c))
      exact div_le_div_of_nonneg_left
        (mul_nonneg (xbl _ _) (xbl _ _)) hden0 hden
    _ ≤ (K*((4*q:ℕ)-(q:ℝ))*xai 24 j)/((T:ℝ)*q):=
      div_le_div_of_nonneg_right hsum hden0.le
    _ = _:=by
      push_cast
      field_simp
      ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
noncomputable def xdi (B b j q:ℕ):ℝ:=
  ∑ c ∈ Ico q (4*q),if (b+j*c:ℕ) ≤ Real.exp ((16/5:ℝ)*B) then
    xbZ (xaa B) (1/2) (b+j*c)*xak B c else 0
theorem xhj
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah) {δ:ℝ} (hδ:0 < δ) (κ:ℝ) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T q j b:ℕ,
      0 < T → Real.exp (δ*B) ≤ (q:ℝ) → T*q ≤ b → j ≠ 0 →
      (b:ℝ) ≤ Real.exp (κ*B) →
      Disjoint b.primeFactors (Nat.primesLE (xad B)) →
      xdi B b j q ≤ K/((B:ℝ)*T)*xai 24 j:=by
  obtain ⟨K,hK,harmonic⟩:=xjZ hFord hM hδ κ
  obtain ⟨D,hD,hdom⟩:=xiP hM
  refine ⟨D*K,by positivity,?_⟩
  filter_upwards [harmonic,hdom,eventually_gt_atTop 0] with B hB hmass hB0
  intro T q j b hT hq hTb hj hbsize hbrough
  have hBr:(0:ℝ) < B:=by exact_mod_cast hB0
  have hqr:(0:ℝ) < q:=lt_of_lt_of_le (Real.exp_pos _) hq
  have hq0:0 < q:=by exact_mod_cast hqr
  have hb:0 < b:=lt_of_lt_of_le (Nat.mul_pos hT hq0) hTb
  have hs:=hB T q j b hT hq hTb hj hbsize hbrough
  have hpoint (c:ℕ):(if (b+j*c:ℕ) ≤ Real.exp ((16/5:ℝ)*B) then
      xbZ (xaa B) (1/2) (b+j*c)*xak B c else 0) ≤
      D/(B:ℝ)*(xak B c*xak B (b+j*c)/(b+j*c:ℕ)):=by
    split_ifs with ha
    · have hh:=mul_le_mul_of_nonneg_right (hmass (b+j*c)
        (lt_of_lt_of_le hb (Nat.le_add_right _ _)) ha) (xbl B c)
      exact hh.trans_eq (by ring)
    · exact mul_nonneg (div_nonneg hD.le hBr.le)
        (div_nonneg (mul_nonneg (xbl B c) (xbl B (b+j*c)))
          (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ c ∈ Ico q (4*q),D/(B:ℝ)*
        (xak B c*xak B (b+j*c)/(b+j*c:ℕ)):=
      sum_le_sum (fun c _ => hpoint c)
    _ = D/(B:ℝ)*(∑ c ∈ Ico q (4*q),
        xak B c*xak B (b+j*c)/(b+j*c:ℕ)):=(mul_sum _ _ _).symm
    _ ≤ D/(B:ℝ)*(K/(T:ℝ)*xai 24 j):=
      mul_le_mul_of_nonneg_left hs (div_nonneg hD.le hBr.le)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def xcB (B b j q a:ℕ):ℝ:=
  ∑ c ∈ Ico q (4*q),if a = b+j*c ∧ (a:ℝ) ≤ Real.exp ((16/5:ℝ)*B)
    then xak B c else 0
theorem xhm (B b j q a:ℕ) :
    0 ≤ xcB B b j q a:=by
  apply sum_nonneg
  intro c _
  split_ifs
  · exact xbl B c
  · rfl
theorem xhk {B b j q a c:ℕ}
    (hc:c ∈ Ico q (4*q)) (ha:a = b+j*c)
    (hsize:(a:ℝ) ≤ Real.exp ((16/5:ℝ)*B)) :
    xak B c ≤ xcB B b j q a:=by
  classical
  calc
    _ = (if a = b+j*c ∧ (a:ℝ) ≤ Real.exp ((16/5:ℝ)*B)
        then xak B c else 0):=by rw [if_pos ⟨ha,hsize⟩]
    _ ≤ _:=single_le_sum (f:=fun d => if a = b+j*d ∧ (a:ℝ) ≤ Real.exp ((16/5:ℝ)*B) then xak B d else 0) (fun d _ => by split_ifs; exact xbl B d; rfl) hc
theorem xhl (B b j q:ℕ) :
    (∑ A ∈ (xaa B).powerset,
      xae (xaa B) (fun p => (1/2:ℝ)/p) A*
        xcB B b j q (∏ p ∈ A,p)) =
      xdi B b j q:=by
  classical
  unfold xcB xdi
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  by_cases hs:(b+j*c:ℕ) ≤ Real.exp ((16/5:ℝ)*B)
  · simp only [hs,ite_true]
    unfold xbZ
    rw [sum_mul]
    apply sum_congr rfl
    intro A _
    by_cases ha:(∏ p ∈ A,p) = b+j*c
    · rw [ha]
      simp only [eq_self,true_and,hs,ite_true]
    · simp only [ha,false_and,ite_false,mul_zero,zero_mul]
  · rw [if_neg hs]
    apply sum_eq_zero
    intro A _
    by_cases ha:(∏ p ∈ A,p) = b+j*c
    · rw [ha]
      simp only [eq_self,true_and,hs,ite_false,mul_zero]
    · simp only [ha,false_and,ite_false,mul_zero]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbB (T b:ℕ):ℕ:=⌈(b:ℝ)/(2*T)⌉₊
def xce (B T b:ℕ):Prop:=
  ∃ c:ℕ,0 < c ∧ (B:ℝ) ≤ Real.log c ∧ Real.log c ≤ 2*B ∧
    T*c ≤ b ∧ b ≤ 2*T*c
theorem xdY {B T b c:ℕ} (hB:2 ≤ B) (hT:0 < T)
    (hc:0 < c) (hlog:(B:ℝ) ≤ Real.log c)
    (hlo:T*c ≤ b) (hhi:b ≤ 2*T*c) :
    Real.exp ((1/2:ℝ)*B) ≤ (xbB T b:ℝ) ∧
      c ∈ Ico (xbB T b) (4*xbB T b) ∧
      T*xbB T b ≤ b:=by
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hcr:(0:ℝ) < c:=by exact_mod_cast hc
  have hlo' : (T:ℝ)*c ≤ b:=by exact_mod_cast hlo
  have hhi' : (b:ℝ) ≤ 2*T*c:=by exact_mod_cast hhi
  have hqc:xbB T b ≤ c:=by
    apply Nat.ceil_le.mpr
    exact (div_le_iff₀ (by positivity:(0:ℝ) < 2*T)).mpr (by nlinarith)
  have hbq:(b:ℝ) ≤ (xbB T b:ℝ)*(2*T):=by
    exact (div_le_iff₀ (by positivity:(0:ℝ) < 2*T)).mp (Nat.le_ceil _)
  have hcq:(c:ℝ) ≤ 2*(xbB T b:ℝ):=by nlinarith
  have hq0:(0:ℝ) < xbB T b:=by nlinarith
  have hclt:c < 4*xbB T b:=by exact_mod_cast (by nlinarith:(c:ℝ) < 4*(xbB T b:ℝ))
  have hexp:Real.exp (B:ℝ) ≤ c:=(Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hcr)
  have hB' : (2:ℝ) ≤ B:=by exact_mod_cast hB
  have he2:(2:ℝ) ≤ Real.exp ((1/2:ℝ)*B):=by
    have hh:=Real.add_one_le_exp ((1/2:ℝ)*B)
    linarith
  have he:Real.exp (B:ℝ) = Real.exp ((1/2:ℝ)*B)^2:=by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  refine ⟨?_,mem_Ico.mpr ⟨hqc,hclt⟩,(Nat.mul_le_mul_left T hqc).trans hlo⟩
  rw [he] at hexp
  nlinarith
theorem xcK {B T b:ℕ} (hB:10 ≤ B)
    (hT:(T:ℝ) ≤ Real.exp ((1/10:ℝ)*B))
    (hw:xce B T b) :
    (b:ℝ) ≤ Real.exp ((16/5:ℝ)*B):=by
  obtain ⟨c,hc,_,hcsize,_,hbc⟩:=hw
  have hcr:(0:ℝ) < c:=by exact_mod_cast hc
  have hce:(c:ℝ) ≤ Real.exp (2*B):=by
    rw [← Real.exp_log hcr]
    exact Real.exp_le_exp.mpr hcsize
  have hB' : (10:ℝ) ≤ B:=by exact_mod_cast hB
  have he2:(2:ℝ) ≤ Real.exp ((1/10:ℝ)*B):=by
    have hh:=Real.add_one_le_exp ((1/10:ℝ)*B)
    linarith
  calc
    (b:ℝ) ≤ 2*(T:ℝ)*c:=by exact_mod_cast hbc
    _ ≤ Real.exp ((1/10:ℝ)*B)*Real.exp ((1/10:ℝ)*B)*Real.exp (2*B):=by
      exact mul_le_mul (mul_le_mul he2 hT (Nat.cast_nonneg T) (Real.exp_pos _).le)
        hce (Nat.cast_nonneg c) (by positivity)
    _ = Real.exp ((11/5:ℝ)*B):=by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    _ ≤ _:=Real.exp_le_exp.mpr (by nlinarith [show (0:ℝ) ≤ B from Nat.cast_nonneg B])
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
noncomputable def xby (B T b j a:ℕ):ℝ:=
  if xce B T b then
    xcB B b j (xbB T b) a else 0
theorem xjN (B T b j a:ℕ) :
    0 ≤ xby B T b j a:=by
  unfold xby
  split_ifs
  · exact xhm _ _ _ _ _
  · rfl
theorem xjL {B T b j a c:ℕ}
    (hB:10 ≤ B) (hT:0 < T) (hTs:(T:ℝ) ≤ Real.exp ((1/10:ℝ)*B))
    (hc:0 < c) (hlog:(B:ℝ) ≤ Real.log c) (hlog' : Real.log c ≤ 2*B)
    (hlo:T*c ≤ b) (hhi:b ≤ 2*T*c) (ha:a = b+j*c)
    (hasize:a ≤ 2*T*c) :
    xak B c ≤ xby B T b j a:=by
  have hw:xce B T b:=⟨c,hc,hlog,hlog',hlo,hhi⟩
  have hwa:xce B T a:=
    ⟨c,hc,hlog,hlog',by omega,hasize⟩
  rw [xby,if_pos hw]
  exact xhk (xdY (by omega) hT hc hlog hlo hhi).2.1
    ha (xcK hB hTs hwa)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem xhA {M:ℕ} (i:Fin M) (T:ℕ) :
    (∑ k:Fin M,if i < k ∧ k.val-i.val < T then xai 24 (k.val-i.val) else 0) ≤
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
    _ = ∑ k ∈ I,xai 24 (k.val-i.val):=(sum_filter _ _).symm
    _ = ∑ j ∈ I.image (fun k => k.val-i.val),xai 24 j:=(sum_image hinj).symm
    _ ≤ ∑ j ∈ Ioc 0 T,xai 24 j:=sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => zero_le_one.trans (xbT (by norm_num) j))
    _ ≤ _:=by
      simpa only [pow_one,Nat.cast_one,Nat.sub_self,pow_zero,one_mul,mul_one] using
        xeZ (by norm_num:(0:ℝ) ≤ 24) 1 T
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology
theorem xet {B L T H M:ℕ} {τ C:ℝ}
    (S:Fin M → Finset ℕ) (χ:xag M → ℝ) (i k:Fin M)
    (hik:i < k) (hlag:T ≤ k.val-i.val) :
    xaL B L T H M τ C S χ i k = 0:=by
  classical
  rw [xcM B L T H τ C S χ i k hik]
  apply sum_eq_zero
  intro A _
  apply sum_eq_zero
  intro D _
  have hn : ¬ xaO B L T H τ C ((i,k),(A,D)):=by
    intro he
    have ht:=he.2.2.1
    change k.val-i.val < T at ht
    omega
  exact if_neg hn
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbk (S:Finset ℕ) (m:ℕ):ℝ:=
  ∑ D ∈ S.powerset.filter (fun D => D.card ≤ m),(-1:ℝ)^D.card
theorem xgj (S:Finset ℕ) (m:ℕ) :
    xbk S m = ∑ k ∈ range (m+1),(-1:ℝ)^k*(S.card.choose k):=by
  classical
  have hf:=sum_fiberwise_of_maps_to (g:=Finset.card)
    (s:=S.powerset.filter (fun D => D.card ≤ m)) (t:=range (m+1))
    (fun D hD => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hD).2))
    (fun D => (-1:ℝ)^D.card)
  rw [xbk,← hf]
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
theorem xdf (S:Finset ℕ) (r:ℕ) :
    xbk S (2*r) = if S = ∅ then 1 else ((S.card-1).choose (2*r):ℝ):=by
  classical
  rw [xgj]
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
theorem xdO (S:Finset ℕ) (r:ℕ):0 ≤ xbk S (2*r):=by
  rw [xdf]
  split_ifs <;> positivity
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgk (S:Finset ℕ) (r:ℕ) :
    xbk S (2*r) ≤ (if S = ∅ then 1 else 0)+(4:ℝ)^S.card/(4:ℝ)^r:=by
  classical
  rw [xdf]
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
  ∑ E ∈ P.powerset,xae P g E*xbk E (2*r)
theorem xfZ (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p ≤ 1) {B:ℝ} (hB : ∑ p ∈ P,g p ≤ B) :
    brunMean P g r ≤ (∏ p ∈ P,(1-g p))+Real.exp (3*B)/(4:ℝ)^r:=by
  classical
  have he:(∑ E ∈ P.powerset,xae P g E*(if E = ∅ then 1 else 0)) =
      ∏ p ∈ P,(1-g p):=by
    rw [sum_eq_single ∅]
    · simp [xae]
    · intro E _ hE
      simp [hE]
    · simp
  have hm:(∑ E ∈ P.powerset,xae P g E*(4:ℝ)^E.card) =
      ∏ p ∈ P,(1+3*g p):=by
    simpa only [prod_const,show ∀ p,1-g p+g p*4 = 1+3*g p by intro p; ring] using
      xcu P g (fun _ => 4)
  have hp:(∏ p ∈ P,(1+3*g p)) ≤ Real.exp (3*B):=by
    calc
      _ ≤ ∏ p ∈ P,Real.exp (3*g p):=Finset.prod_le_prod
        (fun p hp => by linarith [(hg p hp).1])
        (fun p _ => by simpa only [add_comm] using Real.add_one_le_exp (3*g p))
      _ = Real.exp (3*∑ p ∈ P,g p):=by rw [mul_sum,Real.exp_sum]
      _ ≤ _:=Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ ∑ E ∈ P.powerset,xae P g E *
        ((if E = ∅ then 1 else 0)+(4:ℝ)^E.card/(4:ℝ)^r):=by
      apply sum_le_sum
      intro E hE
      exact mul_le_mul_of_nonneg_left (xgk E r)
        (xbv (mem_powerset.mp hE) hg)
    _ = (∏ p ∈ P,(1-g p))+(∏ p ∈ P,(1+3*g p))/(4:ℝ)^r:=by
      simp only [mul_add,← mul_div_assoc,sum_add_distrib,← sum_div,he,hm]
    _ ≤ _:=add_le_add le_rfl (div_le_div_of_nonneg_right hp (pow_nonneg (by norm_num:(0:ℝ) ≤ 4) r))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xdN (P E:Finset ℕ) (m:ℕ) :
    xbk (P ∩ E) m = ∑ D ∈ P.powerset.filter (fun D => D.card ≤ m),
      if D ⊆ E then (-1:ℝ)^D.card else 0:=by
  classical
  rw [xbk,← sum_filter]
  apply sum_congr
  · ext D
    simp only [mem_filter,mem_powerset,subset_inter_iff]
    tauto
  · intros; rfl
theorem xfY (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ) :
    brunMean P g r = ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2*r),
      (-1:ℝ)^D.card * ∏ p ∈ D,g p:=by
  classical
  have he (E:Finset ℕ) (hE:E ∈ P.powerset):E = P ∩ E:=by
    symm
    exact inter_eq_right.mpr (mem_powerset.mp hE)
  have hexp (E:Finset ℕ) (hE:E ∈ P.powerset):xbk E (2*r) =
      ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2*r),
        if D ⊆ E then (-1:ℝ)^D.card else 0:=
    (congrArg (fun T => xbk T (2*r)) (he E hE)).trans (xdN P E (2*r))
  unfold brunMean
  rw [sum_congr rfl (fun E hE => congrArg (fun t => xae P g E*t) (hexp E hE))]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  calc
    _ = (-1:ℝ)^D.card * ∑ E ∈ P.powerset,
        if D ⊆ E then xae P g E else 0:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro E _
      split_ifs <;> ring
    _ = _:=by rw [xfI P D g (mem_powerset.mp (mem_filter.mp hD).1)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xbr {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (r:ι → ℕ):Finset (ι → Finset ℕ):=by
  classical
  exact Fintype.piFinset (fun i => (P i).powerset.filter (fun D => D.card ≤ 2*r i))
noncomputable def xaz {ι:Type*} [Fintype ι] (D:ι → Finset ℕ):Finset ℕ:=
  univ.biUnion D
noncomputable def xbP {ι:Type*} [Fintype ι] (D:ι → Finset ℕ):ℝ:=
  ∏ i,(-1:ℝ)^(D i).card
theorem xcv {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (D:ι → Finset ℕ):D ∈ xbr P r ↔ ∀ i,D i ⊆ P i ∧ (D i).card ≤ 2*r i:=by
  classical
  simp only [xbr,Fintype.mem_piFinset,mem_filter,mem_powerset]
theorem xfR {ι:Type*} [Fintype ι] (D:ι → Finset ℕ) : |xbP D| = 1:=by
  simp [xbP,abs_prod,abs_pow]
theorem xdM {ι:Type*} [Fintype ι] (P D:ι → Finset ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (hD : ∀ i,D i ⊆ P i) (i:ι) :
    xaz D ∩ P i = D i:=by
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
theorem xfS {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) :
    Set.InjOn xaz (xbr P r:Set (ι → Finset ℕ)):=by
  intro D hD F hF he
  funext i
  rw [← xdM P D hP (fun i => (xcv P r D).mp hD i |>.1),
    ← xdM P F hP (fun i => (xcv P r F).mp hF i |>.1),he]
theorem xfX {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (E:Finset ℕ):xaF (xaz P) E ≤
      ∏ i,xbk (P i ∩ E) (2*r i):=by
  classical
  by_cases hd:Disjoint (xaz P) E
  · have he (i:ι):P i ∩ E = ∅:=by
      apply disjoint_iff_inter_eq_empty.mp
      apply disjoint_left.mpr
      intro p hp hpe
      exact disjoint_left.mp hd (mem_biUnion.mpr ⟨i,mem_univ i,hp⟩) hpe
    simp [xaF,hd,he,xdf]
  · simp only [xaF,hd,ite_false]
    exact prod_nonneg (fun i _ => xdO _ _)
theorem xfT {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (E:Finset ℕ) :
    (∏ i,xbk (P i ∩ E) (2*r i)) =
      ∑ D ∈ xbr P r,if xaz D ⊆ E then xbP D else 0:=by
  classical
  simp_rw [xdN]
  rw [prod_univ_sum]
  unfold xbr
  apply sum_congr rfl
  intro D _
  rw [Fintype.prod_ite_zero]
  have he:(∀ i,D i ⊆ E) ↔ xaz D ⊆ E:=by
    simp only [xaz,biUnion_subset,mem_univ,forall_true_left]
  simp only [he,xbP]
theorem xfU {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (g:ℕ → ℝ) :
    (∑ D ∈ xbr P r,xbP D * ∏ p ∈ xaz D,g p) =
      ∏ i,brunMean (P i) g (r i):=by
  classical
  simp_rw [xfY]
  rw [prod_univ_sum]
  unfold xbr
  apply sum_congr rfl
  intro D hD
  have hDP (i:ι):D i ⊆ P i:=((xcv P r D).mp hD i).1
  have hd:(↑(univ:Finset ι):Set ι).PairwiseDisjoint D:=by
    intro i _ j _ hij
    exact (hP hij).mono (hDP i) (hDP j)
  rw [xaz,prod_biUnion hd,xbP,← prod_mul_distrib]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xfE {P Q E:Finset ℕ} (hQP:Q ⊆ P) :
    xaF P E ≤ xaF Q E:=by
  classical
  by_cases h:Disjoint P E
  · simp [xaF,h,h.mono_left hQP]
  · simp only [xaF,h,ite_false]
    split_ifs <;> norm_num
theorem xfW {X ι:Type*} [Fintype X] [Fintype ι]
    (P:ι → Finset ℕ) (r:ι → ℕ) (E:X → Finset ℕ) (w:X → ℝ) :
    (∑ x,w x * ∏ i,xbk (P i ∩ E x) (2*r i)) =
      ∑ D ∈ xbr P r,xbP D*xcY E w (xaz D):=by
  classical
  simp_rw [xfT,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [xcY,mul_sum]
  apply sum_congr rfl
  intro x _
  split_ifs <;> ring
theorem xfV {X ι:Type*} [Fintype X] [Fintype ι]
    (Q:Finset ℕ) (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (hPQ : ∀ i,P i ⊆ Q)
    (E:X → Finset ℕ) (w:X → ℝ) (hw : ∀ x,0 ≤ w x)
    (M z:ℝ) (g:ℕ → ℝ)
    (hcut : ∀ D ∈ xbr P r,(∏ p ∈ xaz D,p:ℕ) ≤ z) :
    (∑ x,w x*xaF Q (E x)) ≤
      M*(∏ i,brunMean (P i) g (r i)) +
      ∑ D ∈ Q.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ z),|xbt E w M g D|:=by
  classical
  have hUQ:xaz P ⊆ Q:=by
    intro p hp
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
    exact hPQ i hi
  calc
    _ ≤ ∑ x,w x * ∏ i,xbk (P i ∩ E x) (2*r i):=by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      exact (xfE hUQ).trans (xfX P r (E x))
    _ = M*(∏ i,brunMean (P i) g (r i)) +
        ∑ D ∈ xbr P r,xbP D*xbt E w M g (xaz D):=by
      rw [xfW,← xfU P r hP,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro D _
      rw [xbt]
      ring
    _ ≤ M*(∏ i,brunMean (P i) g (r i)) +
        ∑ D ∈ xbr P r,|xbt E w M g (xaz D)|:=by
      apply add_le_add le_rfl
      apply sum_le_sum
      intro D _
      calc
        _ ≤ |xbP D*xbt E w M g (xaz D)|:=le_abs_self _
        _ = _:=by rw [abs_mul,xfR,one_mul]
    _ ≤ _:=by
      apply add_le_add le_rfl
      refine le_trans (b:=∑ D ∈ (xbr P r).image xaz,
        |xbt E w M g D|) ?_ ?_
      · rw [Finset.sum_image (xfS P r hP)]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro F hF
        obtain ⟨D,hD,rfl⟩:=mem_image.mp hF
        apply mem_filter.mpr
        refine ⟨mem_powerset.mpr ?_,hcut D hD⟩
        intro p hp
        obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
        exact hPQ i (((xcv P r D).mp hD i).1 hi)
      · intro D _ _
        exact abs_nonneg _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xjJ (P:Finset ℕ) (g:ℕ → ℝ)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) :
    (∑ p ∈ P,g p) ≤ Real.log (∏ p ∈ P,(1-g p)⁻¹):=by
  rw [Real.log_prod (fun p hp => inv_ne_zero (by linarith [(hg p hp).2]))]
  apply sum_le_sum
  intro p hp
  rw [Real.log_inv]
  have h:=Real.log_le_sub_one_of_pos (show 0 < 1-g p by linarith [(hg p hp).2])
  linarith
theorem xga (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p ≤ 1):0 ≤ brunMean P g r:=by
  classical
  apply sum_nonneg
  intro E hE
  exact mul_nonneg (xbv (mem_powerset.mp hE) hg)
    (xdO E r)
theorem xgb (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) {B:ℝ}
    (hB:(∏ p ∈ P,(1-g p)⁻¹) ≤ Real.exp B) :
    brunMean P g r ≤ (∏ p ∈ P,(1-g p))*(1+Real.exp (4*B)/(4:ℝ)^r):=by
  have hpos:0 < ∏ p ∈ P,(1-g p):=prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hsum:(∑ p ∈ P,g p) ≤ B:=by
    apply (xjJ P g hg).trans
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
      xfZ P g r (fun p hp => ⟨(hg p hp).1,(hg p hp).2.le⟩) hsum
    _ ≤ (∏ p ∈ P,(1-g p))+((∏ p ∈ P,(1-g p))*Real.exp (4*B))/(4:ℝ)^r:=
      add_le_add le_rfl (div_le_div_of_nonneg_right he (by positivity))
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgr (N:ℕ) :
    (∑ j ∈ range N,((j:ℝ)+1)/(2:ℝ)^j) = 4-2*((N:ℝ)+2)/(2:ℝ)^N:=by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    push_cast
    field_simp
    ring
theorem xgs (N:ℕ) :
    (∑ j ∈ range N,((j:ℝ)+1)/(2:ℝ)^j) ≤ 4:=by
  rw [xgr]
  have:0 ≤ 2*((N:ℝ)+2)/(2:ℝ)^N:=by positivity
  linarith
theorem xgo (N:ℕ) :
    (∑ j ∈ range N,1/(4:ℝ)^(j+1)) = (1-1/(4:ℝ)^N)/3:=by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    field_simp
    ring
theorem xgq (N:ℕ):(∑ j ∈ range N,1/(4:ℝ)^(j+1)) ≤ 1:=by
  rw [xgo]
  have:0 ≤ 1/(4:ℝ)^N:=by positivity
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xgn {ι:Type*} [Fintype ι] (e:ι → ℝ)
    (he : ∀ i,0 ≤ e i):(∏ i,(1+e i)) ≤ Real.exp (∑ i,e i):=by
  calc
    _ ≤ ∏ i,Real.exp (e i):=Finset.prod_le_prod (fun i _ => by linarith [he i])
      (fun i _ => by simpa only [add_comm] using Real.add_one_le_exp (e i))
    _ = _:=(Real.exp_sum _ _).symm
theorem xgp (N:ℕ):(∑ i:Fin N,1/(4:ℝ)^(i.val+1)) ≤ 1:=by
  rw [Fin.sum_univ_eq_sum_range (fun j:ℕ => 1/(4:ℝ)^(j+1)) N]
  exact xgq N
theorem xgm (N:ℕ) (B:ℝ) :
    (∏ i:Fin N,(1+Real.exp (4*B)/(4:ℝ)^(i.val+1))) ≤ Real.exp (Real.exp (4*B)):=by
  have hs:(∑ i:Fin N,Real.exp (4*B)/(4:ℝ)^(i.val+1)) ≤ Real.exp (4*B):=by
    calc
      _ = Real.exp (4*B)*(∑ i:Fin N,1/(4:ℝ)^(i.val+1)):=by rw [mul_sum]; simp only [mul_one_div]
      _ ≤ _:=mul_le_of_le_one_right (Real.exp_pos _).le (xgp N)
  exact (xgn (fun i:Fin N => Real.exp (4*B)/(4:ℝ)^(i.val+1))
    (fun i => by positivity)).trans (Real.exp_le_exp.mpr hs)
theorem xgl {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (g:ℕ → ℝ) (hg : ∀ i p,p ∈ P i → g p ≤ 1) :
    0 ≤ ∏ i,∏ p ∈ P i,(1-g p):=by
  apply prod_nonneg
  intro i _
  exact prod_nonneg (fun p hp => sub_nonneg.mpr (hg i p hp))
theorem xfQ {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (g:ℕ → ℝ) (r:ι → ℕ) {B:ℝ}
    (hg : ∀ i p,p ∈ P i → 0 ≤ g p ∧ g p < 1)
    (hB : ∀ i,(∏ p ∈ P i,(1-g p)⁻¹) ≤ Real.exp B) :
    (∏ i,brunMean (P i) g (r i)) ≤
      (∏ i,∏ p ∈ P i,(1-g p)) * ∏ i,(1+Real.exp (4*B)/(4:ℝ)^(r i)):=by
  rw [← prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _
    exact xga (P i) g (r i) (fun p hp => ⟨(hg i p hp).1,(hg i p hp).2.le⟩)
  · intro i _
    exact xgb (P i) g (r i) (hg i) (hB i)
theorem xfP (N:ℕ) (P:Fin N → Finset ℕ) (g:ℕ → ℝ) {B:ℝ}
    (hg : ∀ i p,p ∈ P i → 0 ≤ g p ∧ g p < 1)
    (hB : ∀ i,(∏ p ∈ P i,(1-g p)⁻¹) ≤ Real.exp B) :
    (∏ i,brunMean (P i) g (i.val+1)) ≤
      (∏ i,∏ p ∈ P i,(1-g p))*Real.exp (Real.exp (4*B)):=by
  exact (xfQ P g (fun i => i.val+1) hg hB).trans
    (mul_le_mul_of_nonneg_left (xgm N B)
      (xgl P g (fun i p hp => (hg i p hp).2.le)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xeY {P Q:Finset ℕ} {g:ℕ → ℝ} {κ A z a b R:ℝ}
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1)
    (hp : ∀ p ∈ P,0 < (p:ℝ)) (hκ:0 ≤ κ) (hA:0 ≤ A)
    (hd:xbA P g κ A z) (hQP:Q ⊆ P)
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
noncomputable def xbj (P:Finset ℕ) (L:ℝ) (j:ℕ):Finset ℕ:=
  P.filter (fun p => L/(2:ℝ)^(j+1) < Real.log p ∧ Real.log p ≤ L/(2:ℝ)^j)
theorem xcG (P:Finset ℕ) (L:ℝ) (j:ℕ):xbj P L j ⊆ P:=
  filter_subset _ _
theorem xcw {L:ℝ} (hL:0 ≤ L) {i j:ℕ} (hij:i ≤ j) :
    L/(2:ℝ)^j ≤ L/(2:ℝ)^i:=by
  exact div_le_div_of_nonneg_left hL (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij)
theorem xgc (P:Finset ℕ) {L:ℝ} (hL:0 ≤ L) :
    Pairwise (fun i j:ℕ => Disjoint (xbj P L i) (xbj P L j)):=by
  intro i j hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi:=(mem_filter.mp hpi).2
  have hj:=(mem_filter.mp hpj).2
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (not_lt_of_ge (hj.2.trans (xcw hL hlt))) hi.1
  · exact (not_lt_of_ge (hi.2.trans (xcw hL hgt))) hj.1
theorem xde (P:Finset ℕ) {L:ℝ} (hL:0 ≤ L) (N:ℕ) :
    Pairwise (fun i j:Fin N => Disjoint (xbj P L i.val) (xbj P L j.val)):=by
  intro i j hij
  exact xgc P hL (fun h => hij (Fin.ext h))
theorem xgh (P:Finset ℕ) {L:ℝ} (hL:0 ≤ L) (N:ℕ)
    (hN : ∀ p ∈ P,L/(2:ℝ)^N < Real.log p) :
    xaz (fun j:Fin N => xbj P L j.val) =
      P.filter (fun p:ℕ => Real.log p ≤ L):=by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
    obtain ⟨hp,hlo,hhi⟩:=mem_filter.mp hi
    exact mem_filter.mpr ⟨hp,hhi.trans (by simpa using xcw hL (Nat.zero_le i.val))⟩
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
theorem xho (L:ℝ) : ∃ N:ℕ,L/(2:ℝ)^N < Real.log 2:=by
  have hlog:0 < Real.log 2:=Real.log_pos (by norm_num)
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt (L/Real.log 2) (by norm_num:(1:ℝ)<2)
  refine ⟨N,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  exact (div_lt_iff₀ hlog).mp hN |>.trans_eq (mul_comm _ _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem xdn {p:ℕ} (hp:p.Prime):Real.log 2 ≤ Real.log p:=
  Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
theorem xgd {P:Finset ℕ} {g:ℕ → ℝ} {κ A z L:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0 ≤ A)
    (hd:xbA P g κ A z) (hz:2 ≤ z) (hL:0 ≤ L) (hLz:L ≤ Real.log z)
    (j:ℕ) :
    (∏ p ∈ xbj P L j,(1-g p)⁻¹) ≤ Real.exp (κ*Real.log 2+A/Real.log 2):=by
  let a:=max (Real.log 2) (L/(2:ℝ)^(j+1))
  let b:=max (Real.log 2) (L/(2:ℝ)^j)
  have ha0:0 ≤ a:=(Real.log_pos (by norm_num:(1:ℝ)<2)).le.trans (le_max_left _ _)
  have hb:b ≤ Real.log z:=max_le
    (Real.log_le_log (by norm_num) hz)
    ((xcw hL (Nat.zero_le j)).trans (by simpa using hLz))
  have hba:b ≤ 2*a:=by
    apply max_le
    · have:=le_max_left (Real.log 2) (L/(2:ℝ)^(j+1))
      dsimp [a] at ha0 ⊢
      linarith
    · have hh:L/(2:ℝ)^j = 2*(L/(2:ℝ)^(j+1)):=by rw [pow_succ]; field_simp
      rw [hh]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  apply xeY hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd (xcG P L j) (le_max_left _ _)
    (max_le_max le_rfl (xcw hL (Nat.le_succ j))) hb (by linarith) _ (by norm_num) hba
  intro p hp
  have hh:=mem_filter.mp hp
  exact ⟨max_le (xdn (hP p hh.1).1) hh.2.1.le,hh.2.2.trans (le_max_right _ _)⟩
theorem xgi {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0 ≤ A)
    (hd:xbA P g κ A z) (hz:2 ≤ z) :
    (∏ p ∈ P \ P.filter (fun p:ℕ => Real.log p ≤ Real.log z/8),(1-g p)⁻¹) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2):=by
  have hz0:0 < z:=by linarith
  have hlz:0 ≤ Real.log z:=Real.log_nonneg (by linarith)
  apply xeY (a:=max (Real.log 2) (Real.log z/8)) (b:=Real.log z) (R:=8)
    hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd sdiff_subset (le_max_left _ _)
    (max_le (Real.log_le_log (by norm_num) hz) (by linarith)) le_rfl hz0 _ (by norm_num) _
  · intro p hp
    have hh:=Finset.mem_sdiff.mp hp
    have hlo:Real.log z/8 ≤ Real.log p:=by
      have hn : ¬ Real.log p ≤ Real.log z/8:=fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩)
      linarith
    exact ⟨max_le (xdn (hP p hh.1).1) hlo,
      Real.log_le_log (by exact_mod_cast (hP p hh.1).1.pos) (hP p hh.1).2⟩
  · have hh:=le_max_right (Real.log 2) (Real.log z/8)
    linarith
theorem xjy {P Q:Finset ℕ} {g:ℕ → ℝ} {C:ℝ}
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
theorem xge (P:Finset ℕ) {L z:ℝ} (hL:0 ≤ L)
    (hscale:8*L ≤ Real.log z) (hz:0 < z) (hp : ∀ p ∈ P,0 < (p:ℝ)) (N:ℕ)
    (D:Fin N → Finset ℕ)
    (hD:D ∈ xbr (fun j:Fin N => xbj P L j.val) (fun j => j.val+1)) :
    (∏ p ∈ xaz D,p:ℕ) ≤ z:=by
  classical
  have hchoice:=(xcv _ _ D).mp hD
  have hd:(↑(univ:Finset (Fin N)):Set (Fin N)).PairwiseDisjoint D:=by
    intro i _ j _ hij
    exact (xde P hL N hij).mono (hchoice i).1 (hchoice j).1
  have hDP (p:ℕ) (hpu:p ∈ xaz D):p ∈ P:=by
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hpu
    exact xcG P L i.val ((hchoice i).1 hi)
  have hpos:0 < (∏ p ∈ xaz D,(p:ℝ)):=prod_pos (fun p hpu => hp p (hDP p hpu))
  have heq:((∏ p ∈ xaz D,p:ℕ):ℝ) = ∏ p ∈ xaz D,(p:ℝ):=by simp only [Nat.cast_prod]
  rw [heq]
  apply (Real.log_le_log_iff hpos hz).mp
  calc
    _ = ∑ i:Fin N,∑ p ∈ D i,Real.log p:=by
      rw [Real.log_prod (fun p hpu => (hp p (hDP p hpu)).ne'),xaz,sum_biUnion hd]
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
    _ ≤ 2*L*4:=mul_le_mul_of_nonneg_left (xgs N) (by positivity)
    _ ≤ Real.log z:=by linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def xcH (κ A:ℝ):ℝ:=
  Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))+(κ*Real.log 8+A/Real.log 2))
theorem xgg {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0 ≤ A)
    (hd:xbA P g κ A z) (hz:2 ≤ z) (N:ℕ)
    (hN : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i:Fin N,∏ p ∈ xbj P (Real.log z/8) i.val,(1-g p)) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p ∈ P,(1-g p)):=by
  have hL:0 ≤ Real.log z/8:=div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have hdj:(↑(univ:Finset (Fin N)):Set (Fin N)).PairwiseDisjoint
      (fun i:Fin N => xbj P (Real.log z/8) i.val):=by
    intro i _ j _ hij
    exact xde P hL N hij
  rw [← prod_biUnion hdj]
  change (∏ p ∈ xaz (fun i:Fin N => xbj P (Real.log z/8) i.val),(1-g p)) ≤ _
  rw [xgh P hL N hN]
  exact xjy (filter_subset _ _) hg (xgi hP hg hκ hA hd hz)
theorem xgf {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0 ≤ A)
    (hd:xbA P g κ A z) (hz:2 ≤ z) (N:ℕ)
    (hN : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i:Fin N,brunMean (xbj P (Real.log z/8) i.val) g (i.val+1)) ≤
      xcH κ A*(∏ p ∈ P,(1-g p)):=by
  have hlog:0 ≤ Real.log z:=Real.log_nonneg (by linarith)
  have hL:0 ≤ Real.log z/8:=by positivity
  have hLz:Real.log z/8 ≤ Real.log z:=by linarith
  calc
    _ ≤ (∏ i:Fin N,∏ p ∈ xbj P (Real.log z/8) i.val,(1-g p))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))):=by
      apply xfP
      · intro i p hp
        exact hg p (xcG _ _ _ hp)
      · intro i
        exact xgd hP hg hκ hA hd hz hL hLz i.val
    _ ≤ (Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p ∈ P,(1-g p)))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))):=
      mul_le_mul_of_nonneg_right (xgg hP hg hκ hA hd hz N hN) (Real.exp_pos _).le
    _ = _:=by
      conv_rhs => rw [xcH,Real.exp_add]
      ring
theorem xhx:PublishedInputs.xam:=by
  intro κ A hκ hA
  refine ⟨xcH κ A,Real.exp_pos _,?_⟩
  intro X _ P E w M z g hz hM hw hP hg hd
  have hlog:0 ≤ Real.log z:=Real.log_nonneg (by linarith)
  have hL:0 ≤ Real.log z/8:=by positivity
  obtain ⟨N,hN⟩:=xho (Real.log z/8)
  have hNP : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p:=
    fun p hp => hN.trans_le (xdn (hP p hp).1)
  have hpop:=xfV P (fun i:Fin N => xbj P (Real.log z/8) i.val)
    (fun i => i.val+1) (xde P hL N)
    (fun i => xcG _ _ _) E w hw M z g
    (fun D hD => xge P hL (by linarith) (by linarith)
      (fun p hp => by exact_mod_cast (hP p hp).1.pos) N D hD)
  apply hpop.trans
  apply add_le_add _ le_rfl
  calc
    _ ≤ M*(xcH κ A*(∏ p ∈ P,(1-g p))):=
      mul_le_mul_of_nonneg_left (xgf hP hg hκ.le hA hd hz N hNP) hM
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xhz {p:ℕ} (a b x:ZMod p) (t u:ℝ) :
    xbf ![a,b] ![t,u] x = xaf t a x*xaf u b x:=by
  unfold xbf
  rw [prod_filter,Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,xaf]
  apply congrArg₂ (fun v w:ℝ => v*w)
  · exact @ite_cond_congr ℝ (a = x) (x = a) _ (Classical.propDecidable (x = a)) t 1 (propext eq_comm)
  · exact @ite_cond_congr ℝ (b = x) (x = b) _ (Classical.propDecidable (x = b)) u 1 (propext eq_comm)
theorem xit {p:ℕ} [NeZero p] (a b:ZMod p) (hab:a ≠ b) (q:ℝ) :
    (∑ n ∈ range p,xaf q a (n:ZMod p)*xaf (1/2) b (n:ZMod p))/(p:ℝ) =
      1-(3/2-q)/(p:ℝ):=by
  rw [← xeL (fun x:ZMod p => xaf q a x*xaf (1/2) b x),xfc q (1/2) a b hab,ZMod.card]
  have hp:(p:ℝ) ≠ 0:=by exact_mod_cast (NeZero.ne p)
  field_simp
  ring
theorem xis
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah) :
    ∃ K:ℝ,0 < K ∧ ∀ (P:Finset ℕ)
      (a b:(p:P) → ZMod p.val) (q:ℝ) (u v Z:ℕ),
      0 ≤ q → q ≤ 1 → u ≤ v → 2 ≤ Z →
      (∀ p ∈ P,p.Prime ∧ p ≤ Z ∧ 4 ≤ p) → (∀ p,a p ≠ b p) →
      (∑ n ∈ Ico u v,∏ p:P,
        xaf q (a p) (n:ZMod p.val)*xaf (1/2) (b p) (n:ZMod p.val)) ≤
        K*((v:ℝ)-u)*(∏ p ∈ P,(1-(3/2-q)/(p:ℝ)))+2*(Z+1:ℝ)*(Z:ℝ)^2:=by
  obtain ⟨K,hK,hbound⟩:=xed hFord hM (by norm_num:0 < (2:ℕ))
  refine ⟨K,hK,?_⟩
  intro P a b q u v Z hq hq1 huv hZ hP hab
  let root:(p:P) → Fin 2 → ZMod p.val:=fun p => ![a p,b p]
  let θ:P → Fin 2 → ℝ:=fun _ => ![q,1/2]
  have hθ (p:P) (i:Fin 2):0 ≤ θ p i ∧ θ p i ≤ 1:=by
    fin_cases i
    · exact ⟨hq,hq1⟩
    · norm_num [θ]
  have hh:=hbound P root θ u v Z huv hZ hP hθ
  have hpoint (p:P) (x:ZMod p.val):xbf (root p) (θ p) x =
      xaf q (a p) x*xaf (1/2) (b p) x:=xhz _ _ _ _ _
  simp_rw [hpoint] at hh
  have hmean (p:P) :
      (∑ n ∈ range p.val,xaf q (a p) (n:ZMod p.val)*
        xaf (1/2) (b p) (n:ZMod p.val))/(p.val:ℝ) =
      1-(3/2-q)/(p.val:ℝ):=by
    let:NeZero p.val:=⟨(hP p.val p.property).1.ne_zero⟩
    exact xit (a p) (b p) (hab p) q
  simp_rw [hmean] at hh
  rw [P.prod_coe_sort (fun p:ℕ => 1-(3/2-q)/(p:ℝ))] at hh
  exact hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xfr {p:ℕ} [Fact p.Prime] (a b c d:ZMod p)
    (hb:b ≠ 0) (hd:d ≠ 0) (hdet:a*d-c*b ≠ 0) : -a/b ≠ -c/d:=by
  intro h
  have he:=(div_eq_div_iff hb hd).mp h
  apply hdet
  linear_combination -he
theorem xeV {p:ℕ} [Fact p.Prime] (a b x:ZMod p)
    (hb:b ≠ 0) (q:ℝ) :
    xaf q 0 (a+b*x) = xaf q (-a/b) x:=by
  have he:=xda a b x hb
  simp only [xaf,he]
  split_ifs <;> rfl
theorem xir
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah) :
    ∃ K:ℝ,0 < K ∧ ∀ (P:Finset ℕ) (a b c d:ℤ) (q:ℝ) (u v Z:ℕ),
      0 ≤ q → q ≤ 1 → u ≤ v → 2 ≤ Z →
      (∀ p ∈ P,p.Prime ∧ p ≤ Z ∧ 4 ≤ p) →
      (∀ p ∈ P,(b:ZMod p) ≠ 0 ∧ (d:ZMod p) ≠ 0 ∧
        (a:ZMod p)*d-c*b ≠ 0) →
      (∑ n ∈ Ico u v,∏ p ∈ P,
        xaf q 0 ((a:ZMod p)+b*n)*xaf (1/2) 0 ((c:ZMod p)+d*n)) ≤
        K*((v:ℝ)-u)*(∏ p ∈ P,(1-(3/2-q)/(p:ℝ)))+2*(Z+1:ℝ)*(Z:ℝ)^2:=by
  obtain ⟨K,hK,hbound⟩:=xis hFord hM
  refine ⟨K,hK,?_⟩
  intro P a b c d q u v Z hq hq1 huv hZ hP hdet
  let : ∀ p:P,Fact p.val.Prime:=fun p => ⟨(hP p.val p.property).1⟩
  let r₁:=fun p:P => -(a:ZMod p.val)/(b:ZMod p.val)
  let r₂:=fun p:P => -(c:ZMod p.val)/(d:ZMod p.val)
  have hr (p:P):r₁ p ≠ r₂ p:=
    xfr _ _ _ _ (hdet p.val p.property).1 (hdet p.val p.property).2.1
      (hdet p.val p.property).2.2
  have hh:=hbound P r₁ r₂ q u v Z hq hq1 huv hZ hP hr
  have hterm (n:ℕ):(∏ p:P,
      xaf q (r₁ p) (n:ZMod p.val)*xaf (1/2) (r₂ p) (n:ZMod p.val)) =
      ∏ p ∈ P,xaf q 0 ((a:ZMod p)+b*n)*
        xaf (1/2) 0 ((c:ZMod p)+d*n):=by
    rw [← P.prod_coe_sort]
    apply prod_congr rfl
    intro p _
    rw [xeV _ _ _ (hdet p.val p.property).1,
      xeV _ _ _ (hdet p.val p.property).2.1]
  simpa only [hterm] using hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xiq
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah) :
    ∃ K:ℝ,0 < K ∧ ∀ (P:Finset ℕ) (a b c d:ℤ) (q W:ℝ) (u v Z:ℕ),
      0 ≤ q → q ≤ 1 → 0 < W → u ≤ v → 2 ≤ Z →
      (∀ p ∈ P,p.Prime ∧ p ≤ Z ∧ 4 ≤ p) →
      (∀ p ∈ P,(b:ZMod p) ≠ 0 ∧ (d:ZMod p) ≠ 0 ∧
        (a:ZMod p)*d-c*b ≠ 0) →
      (∀ n ∈ Ico u v,W ≤ (a:ℝ)+(b:ℝ)*n) →
      (∑ n ∈ Ico u v,(∏ p ∈ P,
        xaf q 0 ((a:ZMod p)+b*n)*xaf (1/2) 0 ((c:ZMod p)+d*n))/
          ((a:ℝ)+(b:ℝ)*n)) ≤
        (K*((v:ℝ)-u)*(∏ p ∈ P,(1-(3/2-q)/(p:ℝ)))+2*(Z+1:ℝ)*(Z:ℝ)^2)/W:=by
  obtain ⟨K,hK,hbound⟩:=xir hFord hM
  refine ⟨K,hK,?_⟩
  intro P a b c d q W u v Z hq hq1 hW huv hZ hP hdet hden
  have hh:=hbound P a b c d q u v Z hq hq1 huv hZ hP hdet
  calc
    _ ≤ (∑ n ∈ Ico u v,∏ p ∈ P,
        xaf q 0 ((a:ZMod p)+b*n)*xaf (1/2) 0 ((c:ZMod p)+d*n))/W:=by
      rw [sum_div]
      apply sum_le_sum
      intro n hn
      exact div_le_div_of_nonneg_left (prod_nonneg (fun p _ => mul_nonneg
        (xbs _ _ hq) (xbs _ _ (by norm_num)))) hW (hden n hn)
    _ ≤ _:=div_le_div_of_nonneg_right hh hW.le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xeG
    (hM:PublishedInputs.xah) {g:ℝ}
    (hg:0 < g) (hg1:g ≤ 1) :
    Tendsto (fun B:ℕ => (∑ p ∈ primePrefix B g (xaa B),1/(p:ℝ))/
      xab B) atTop (𝓝 g):=by
  have h:=xjO hM (by norm_num:(0:ℝ) < 4) (by norm_num) hg hg1
  apply h.congr'
  filter_upwards [xbU.eventually_ge_atTop 6] with B hB
  rw [xhB B _ hB]
  congr 2
  apply inter_eq_right.mpr
  unfold primePrefix
  split_ifs
  · exact filter_subset _ _
  · exact subset_rfl
theorem xji (P E Q:Finset ℕ) :
    (∑ p ∈ P ∩ Q,xbR E p) =
      ∑ p ∈ (P \ E) ∩ Q,1/(2*(p:ℝ)-1):=by
  calc
    _ = ∑ p ∈ (P \ E) ∩ Q,xbR E p:=by
      symm
      apply sum_subset
      · exact inter_subset_inter sdiff_subset subset_rfl
      · intro p hp hn
        have hpE:p ∈ E:=by
          by_contra he
          exact hn (mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨(mem_inter.mp hp).1,he⟩,(mem_inter.mp hp).2⟩)
        simp [xbR,hpE]
    _ = _:=by
      apply sum_congr rfl
      intro p hp
      simp [xbR,(Finset.mem_sdiff.mp (mem_inter.mp hp).1).2]
theorem xjW
    (hM:PublishedInputs.xah) {κ g:ℝ}
    (hκ:0 < κ) (hg:0 < g) (hg1:g ≤ 1) {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ B:ℕ in atTop,∀ E:Finset ℕ,E ⊆ xaa B →
      (∏ p ∈ E,p:ℕ) ≤ Real.exp (κ*B) →
      |(∑ p ∈ (xaa B \ E) ∩ primePrefix B g (xaa B),
          1/(2*(p:ℝ)-1))/xab B-g/2| ≤ ε:=by
  let m:=fun B:ℕ => ∑ p ∈ primePrefix B g (xaa B),1/(p:ℝ)
  have hm:Tendsto (fun B:ℕ => m B/xab B) atTop (𝓝 g):=
    xeG hM hg hg1
  have herr:Tendsto (fun B:ℕ => 2/xab B+
      (1/2:ℝ)*|m B/xab B-g|) atTop (𝓝 0):=by
    have h₂:Tendsto (fun B:ℕ => (2:ℝ)/xab B) atTop (𝓝 0):=
      tendsto_const_nhds.div_atTop xbq
    simpa using h₂.add (((hm.sub_const g).abs).const_mul (1/2:ℝ))
  filter_upwards [xdJ hκ,
    xbq.eventually_gt_atTop 0,
    herr.eventually (Iio_mem_nhds hε)] with B hsmall hℓ heps
  intro E hE hprod
  have he:=xjj (fun p hp => xan B p hp) hE
  have he':=xjm (D:=2) (xaa B)
    (primePrefix B g (xaa B)) (xbR E)
    (he.trans (by linarith [hsmall E hE hprod]))
  rw [xji] at he'
  have hQ:xaa B ∩ primePrefix B g (xaa B) =
      primePrefix B g (xaa B):=by
    apply inter_eq_right.mpr
    unfold primePrefix
    split_ifs
    · exact filter_subset _ _
    · exact subset_rfl
  rw [hQ] at he'
  let x:=∑ p ∈ (xaa B \ E) ∩ primePrefix B g (xaa B),
    1/(2*(p:ℝ)-1)
  have hdiv : |x/xab B-(1/2:ℝ)*(m B/xab B)| ≤
      2/xab B:=by
    rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos hℓ]
    exact div_le_div_of_nonneg_right he' hℓ.le
  have htri:=abs_sub_le (x/xab B) ((1/2:ℝ)*(m B/xab B)) (g/2)
  have hmid : |(1/2:ℝ)*(m B/xab B)-g/2| =
      (1/2:ℝ)*|m B/xab B-g|:=by
    rw [show (1/2:ℝ)*(m B/xab B)-g/2 =
      (1/2:ℝ)*(m B/xab B-g) by ring,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 1/2)]
  rw [hmid] at htri
  dsimp only [x] at htri hdiv
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xiI
    (hM:PublishedInputs.xah) {κ g ε:ℝ}
    (hκ:0 < κ) (hg:0 < g) (hg1:g ≤ 1) (hε:0 < ε) :
    ∀ᶠ B:ℕ in atTop,∀ E:Finset ℕ,E ⊆ xaa B →
      (∏ p ∈ E,p:ℕ) ≤ Real.exp (κ*B) →
      (g-ε)*xab B ≤
        ∑ p ∈ primePrefix B g (xaa B) \ E,1/(p:ℝ):=by
  have hm:=xeG hM hg hg1
  filter_upwards [hm.eventually (Ioi_mem_nhds (by linarith:g-ε/2 < g)),
    xdJ hκ,
    xbq.eventually_ge_atTop (2/ε),
    xbq.eventually_gt_atTop 0] with B hmean hEbound hlarge hℓ
  intro E hE hprod
  let Q:=primePrefix B g (xaa B)
  have hsum:(g-ε/2)*xab B ≤ ∑ p ∈ Q,1/(p:ℝ):=
    ((lt_div_iff₀ hℓ).mp hmean).le
  have herr:(∑ p ∈ Q ∩ E,1/(p:ℝ)) ≤ 1:=
    (sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros; positivity)).trans (hEbound E hE hprod)
  have he:=sum_sdiff (f:=fun p:ℕ => 1/(p:ℝ)) (show Q ∩ E ⊆ Q from inter_subset_left)
  have hset:Q \ (Q ∩ E) = Q \ E:=by
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  rw [hset] at he
  have hlarge':=(div_le_iff₀ hε).mp hlarge
  nlinarith
theorem xiy
    (hM:PublishedInputs.xah) {κ g ε:ℝ}
    (hκ:0 < κ) (hg:0 < g) (hg1:g ≤ 1) (hε:0 < ε) :
    ∀ᶠ B:ℕ in atTop,∀ (E:Finset ℕ) (q:ℝ),E ⊆ xaa B →
      (∏ p ∈ E,p:ℕ) ≤ Real.exp (κ*B) → 0 ≤ q → q ≤ 1 →
      (∏ p ∈ primePrefix B g (xaa B) \ E,(1-(3/2-q)/(p:ℝ))) ≤
        Real.exp ((-(3/2-q)*g+ε)*xab B):=by
  filter_upwards [xiI hM hκ hg hg1 (half_pos hε),
    xbq.eventually_gt_atTop 0] with B hsum hℓ
  intro E q hE hprod hq hq1
  let P:=primePrefix B g (xaa B) \ E
  have hprime (p:ℕ) (hp:p ∈ P):p.Prime:=by
    apply xan B p
    have hQ:primePrefix B g (xaa B) ⊆ xaa B:=by
      unfold primePrefix
      split_ifs
      · exact filter_subset _ _
      · exact subset_rfl
    exact hQ (Finset.mem_sdiff.mp hp).1
  have hprodexp:(∏ p ∈ P,(1-(3/2-q)/(p:ℝ))) ≤
      Real.exp (-(3/2-q)*(∑ p ∈ P,1/(p:ℝ))):=by
    calc
      _ ≤ ∏ p ∈ P,Real.exp (-(3/2-q)/(p:ℝ)):=by
        apply Finset.prod_le_prod
        · intro p hp
          have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hprime p hp).two_le
          apply sub_nonneg.mpr
          exact (div_le_one (by linarith:(0:ℝ) < p)).mpr (by linarith)
        · intro p _
          simpa only [neg_div,sub_eq_add_neg,add_comm] using
            Real.add_one_le_exp (-(3/2-q)/(p:ℝ))
      _ = _:=by
        rw [← Real.exp_sum]
        congr 1
        rw [mul_sum]
        apply sum_congr rfl
        intro p _
        ring
  refine hprodexp.trans (Real.exp_le_exp.mpr ?_)
  have hm:=hsum E hE hprod
  have hc:0 ≤ 3/2-q:=by linarith
  have hh:=mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr hc)
  have hεℓ:=mul_nonneg hε.le hℓ.le
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def xaq (B:ℕ) (g:ℝ):ℕ:=
  ⌊Real.exp ((B:ℝ)^g)⌋₊
theorem xeB
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {κ g ε:ℝ} (hκ:0 < κ) (hg:0 < g) (hg1:g < 1) (hε:0 < ε) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ (E:Finset ℕ) (a b c d:ℤ) (q W:ℝ) (u v:ℕ),
        E ⊆ xaa B → (∏ p ∈ E,p:ℕ) ≤ Real.exp (κ*B) →
        0 ≤ q → q ≤ 1 → 0 < W → u ≤ v →
        (∀ p ∈ primePrefix B g (xaa B) \ E,
          (b:ZMod p) ≠ 0 ∧ (d:ZMod p) ≠ 0 ∧ (a:ZMod p)*d-c*b ≠ 0) →
        (∀ n ∈ Ico u v,W ≤ (a:ℝ)+(b:ℝ)*n) →
        (∑ n ∈ Ico u v,(∏ p ∈ primePrefix B g (xaa B) \ E,
          xaf q 0 ((a:ZMod p)+b*n)*xaf (1/2) 0 ((c:ZMod p)+d*n))/
            ((a:ℝ)+(b:ℝ)*n)) ≤
          K*((v:ℝ)-u)/W*Real.exp ((-(3/2-q)*g+ε)*xab B)+
            2*(xaq B g+1:ℝ)*(xaq B g:ℝ)^2/W:=by
  obtain ⟨K,hK,hbound⟩:=xiq hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [xiy hM hκ hg hg1.le hε,
    eventually_ge_atTop 1,xbU.eventually_ge_atTop 4] with B hprod hB hcut
  intro E a b c d q W u v hE hEsize hq hq1 hW huv hdet hden
  let P:=primePrefix B g (xaa B) \ E
  let Z:=xaq B g
  have hB1:(1:ℝ) ≤ B:=by exact_mod_cast hB
  have hZ:2 ≤ Z:=by
    apply Nat.le_floor
    change (2:ℝ) ≤ Real.exp ((B:ℝ)^g)
    have hp:(1:ℝ) ≤ (B:ℝ)^g:=Real.one_le_rpow hB1 hg.le
    have he:=Real.add_one_le_exp ((B:ℝ)^g)
    linarith
  have hP (p:ℕ) (hp:p ∈ P):p.Prime ∧ p ≤ Z ∧ 4 ≤ p:=by
    have hpre:=Finset.mem_sdiff.mp hp
    have hmemb:p ∈ (xaa B).filter (fun p:ℕ => Real.log p ≤ (B:ℝ)^g):=by
      simpa only [primePrefix,if_pos hg1] using hpre.1
    have hpA:p ∈ xaa B:=(mem_filter.mp hmemb).1
    have hprime:=xan B p hpA
    have hp0:(0:ℝ) < p:=by exact_mod_cast hprime.pos
    have hlog:Real.log p ≤ (B:ℝ)^g:=(mem_filter.mp hmemb).2
    have hpZ:p ≤ Z:=Nat.le_floor (by
      simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr hlog)
    have hp4:4 ≤ p:=by
      have hh:=(mem_filter.mp hpA).2
      have hNat:xad B < p:=by exact_mod_cast hh
      omega
    exact ⟨hprime,hpZ,hp4⟩
  have hh:=hbound P a b c d q W u v Z hq hq1 hW huv hZ hP hdet hden
  have he:=hprod E q hE hEsize hq hq1
  have hnon:0 ≤ K*((v:ℝ)-u):=mul_nonneg hK.le (sub_nonneg.mpr (by exact_mod_cast huv))
  refine hh.trans ?_
  calc
    _ ≤ (K*((v:ℝ)-u)*Real.exp ((-(3/2-q)*g+ε)*xab B)+2*(Z+1:ℝ)*(Z:ℝ)^2)/W:=
      div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left he hnon) le_rfl) hW.le
    _ = _:=by dsimp [Z]; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xdH {B j:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B) (hj:0 < j) (hcut:j ≤ xad B) :
    (∏ p ∈ A,p:ℕ).Coprime j:=by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  have hprime:=xan B p (hA hp)
  have hbig:xad B < p:=by exact_mod_cast (mem_filter.mp (hA hp)).2
  exact Nat.coprime_of_lt_prime hj.ne' (lt_of_le_of_lt hcut hbig) hprime
theorem xfl {e j b z w c d:ℕ} (hej:e.Coprime j)
    (hz:e*z = b+j*c) (hw:e*w = b+j*d):Nat.ModEq j z w:=by
  have he:Nat.ModEq j (e*z) (e*w):=by
    change (e*z)%j = (e*w)%j
    rw [hz,hw]
    simp [Nat.add_mod]
  exact Nat.ModEq.cancel_left_of_coprime hej.symm he
theorem xfm {e j b w d:ℕ} (hj:0 < j) (hej:e.Coprime j)
    (hw:e*w = b+j*d) :
    ∃ (z₀:ℕ) (c₀:ℤ),z₀ < j ∧
      (e:ℤ)*z₀ = b+(j:ℤ)*c₀ ∧
      ∀ (z c:ℕ),e*z = b+j*c →
        z = z₀+j*(z/j) ∧ (c:ℤ) = c₀+(e:ℤ)*((z/j:ℕ):ℤ):=by
  let z₀:=w%j
  let c₀:ℤ:=(d:ℤ)-(e:ℤ)*((w/j:ℕ):ℤ)
  have hwdecomp:w = z₀+j*(w/j):=(Nat.mod_add_div w j).symm
  have hwInt:(e:ℤ)*w = b+(j:ℤ)*d:=by exact_mod_cast hw
  have hwdecInt:(w:ℤ) = z₀+(j:ℤ)*((w/j:ℕ):ℤ):=by exact_mod_cast hwdecomp
  have hbase:(e:ℤ)*z₀ = b+(j:ℤ)*c₀:=by
    dsimp [c₀]
    simp only [Int.natCast_ediv] at hwdecInt
    linear_combination hwInt-(e:ℤ)*hwdecInt
  refine ⟨z₀,c₀,Nat.mod_lt _ hj,hbase,?_⟩
  intro z c hz
  have hmod:z%j = w%j:=xfl hej hz hw
  have hzdec:z = z₀+j*(z/j):=by
    change z = w%j+j*(z/j)
    rw [← hmod]
    exact (Nat.mod_add_div z j).symm
  refine ⟨hzdec,?_⟩
  have hzInt:(e:ℤ)*z = b+(j:ℤ)*c:=by exact_mod_cast hz
  have hzdecInt:(z:ℤ) = z₀+(j:ℤ)*((z/j:ℕ):ℤ):=by exact_mod_cast hzdec
  apply mul_left_cancel₀ (show (j:ℤ) ≠ 0 by exact_mod_cast hj.ne')
  simp only [Int.natCast_ediv] at hzdecInt ⊢
  linear_combination -hzInt+hbase+(e:ℤ)*hzdecInt
theorem xfn {e j b z₀:ℕ} {c₀:ℤ}
    (hbase:(e:ℤ)*z₀ = b+(j:ℤ)*c₀) :
    (z₀:ℤ)*e-c₀*j = b:=by linear_combination hbase
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xaT (B e b:ℕ):Finset ℕ:=
  (e*b).primeFactors ∩ xaa B
theorem xdw (B e b:ℕ) :
    xaT B e b ⊆ xaa B:=inter_subset_right
theorem xdv {B e b:ℕ} (he:0 < e) (hb:0 < b) :
    (∏ p ∈ xaT B e b,p:ℕ) ≤ e*b:=by
  apply Nat.le_of_dvd (Nat.mul_pos he hb)
  exact (prod_dvd_prod_of_subset _ _ id inter_subset_left).trans (Nat.prod_primeFactors_dvd (e*b))
theorem xdC {B e j b z₀:ℕ} {g:ℝ}
    (he:0 < e) (hb:0 < b) (hj:0 < j) (hcut:j ≤ xad B)
    {c:ℤ} (hbase:(e:ℤ)*z₀ = b+(j:ℤ)*c) :
    ∀ p ∈ primePrefix B g (xaa B) \ xaT B e b,
      (j:ZMod p) ≠ 0 ∧ (e:ZMod p) ≠ 0 ∧
        (z₀:ZMod p)*e-(c:ZMod p)*j ≠ 0:=by
  intro p hp
  obtain ⟨hpQ,hpE⟩:=Finset.mem_sdiff.mp hp
  have hQ:primePrefix B g (xaa B) ⊆ xaa B:=by
    unfold primePrefix
    split_ifs
    · exact filter_subset _ _
    · exact subset_rfl
  have hpP:=hQ hpQ
  have hprime:=xan B p hpP
  have hbig:xad B < p:=by exact_mod_cast (mem_filter.mp hpP).2
  have hn : ¬p ∣ e*b:=by
    intro hd
    exact hpE (mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime,hd,(Nat.mul_pos he hb).ne'⟩,hpP⟩)
  have hne : ¬p ∣ e:=fun hd => hn (dvd_mul_of_dvd_left hd b)
  have hnb : ¬p ∣ b:=fun hd => hn (dvd_mul_of_dvd_right hd e)
  have hnj : ¬p ∣ j:=Nat.not_dvd_of_pos_of_lt hj (lt_of_le_of_lt hcut hbig)
  have hdet:=xfn hbase
  have hcast:(z₀:ZMod p)*e-(c:ZMod p)*j = (b:ZMod p):=by
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using congrArg (fun z:ℤ => (z:ZMod p)) hdet
  refine ⟨?_,?_,?_⟩
  · simpa only [ne_eq,ZMod.natCast_eq_zero_iff] using hnj
  · simpa only [ne_eq,ZMod.natCast_eq_zero_iff] using hne
  · rw [hcast]
    simpa only [ne_eq,ZMod.natCast_eq_zero_iff] using hnb
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xfo
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {κ g ε:ℝ} (hκ:0 < κ) (hg:0 < g) (hg1:g < 1) (hε:0 < ε) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ (e j b z₀:ℕ) (c₀:ℤ) (q W:ℝ) (u v:ℕ),
        0 < e → 0 < b → 0 < j → j ≤ xad B →
        (e*b:ℕ) ≤ Real.exp (κ*B) → (e:ℤ)*z₀ = b+(j:ℤ)*c₀ →
        0 ≤ q → q ≤ 1 → 0 < W → u ≤ v →
        (∀ n ∈ Ico u v,W ≤ (z₀:ℝ)+(j:ℝ)*n) →
        (∑ n ∈ Ico u v,(∏ p ∈ primePrefix B g (xaa B) \ xaT B e b,
          xaf q 0 ((z₀:ZMod p)+j*n)*xaf (1/2) 0 ((c₀:ZMod p)+e*n))/
            ((z₀:ℝ)+(j:ℝ)*n)) ≤
          K*((v:ℝ)-u)/W*Real.exp ((-(3/2-q)*g+ε)*xab B)+
            2*(xaq B g+1:ℝ)*(xaq B g:ℝ)^2/W:=by
  obtain ⟨K,hK,hbound⟩:=xeB hFord hM hκ hg hg1 hε
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with B hB
  intro e j b z₀ c₀ q W u v he hb hj hcut hsize hbase hq hq1 hW huv hden
  have hE:xaT B e b ⊆ xaa B:=xdw B e b
  have hEsize:(∏ p ∈ xaT B e b,p:ℕ) ≤ Real.exp (κ*B):=
    (show ((∏ p ∈ xaT B e b,p:ℕ):ℝ) ≤ (e*b:ℕ) by
      exact_mod_cast xdv he hb).trans hsize
  have hgeom:=xdC (g:=g) he hb hj hcut hbase
  have hh:=hB (xaT B e b) z₀ j c₀ e q W u v hE hEsize hq hq1 hW huv
    (by simpa only [Int.cast_natCast] using hgeom)
    (by simpa only [Int.cast_natCast] using hden)
  simpa only [Int.cast_natCast] using hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xaU (W:ℝ) (j:ℕ):ℕ:=⌊W/j⌋₊
noncomputable def xba (W:ℝ) (j:ℕ):ℕ:=⌊4*W/j⌋₊+1
theorem xdA {W:ℝ} {j:ℕ} (hW:0 ≤ W) :
    xaU W j ≤ xba W j:=by
  have hh:W/(j:ℝ) ≤ 4*W/j:=by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith
  exact (Nat.floor_mono hh).trans (Nat.le_succ _)
theorem xdx {W:ℝ} {j z:ℕ} (hWz:W ≤ (z:ℝ))
    (hzW:(z:ℝ) ≤ 4*W):z/j ∈ Ico (xaU W j) (xba W j):=by
  apply mem_Ico.mpr
  have hlo:=Nat.floor_mono (div_le_div_of_nonneg_right hWz (Nat.cast_nonneg j))
  have hhi:=Nat.floor_mono (div_le_div_of_nonneg_right hzW (Nat.cast_nonneg j))
  rw [Nat.floor_div_eq_div] at hlo hhi
  exact ⟨hlo,Nat.lt_succ_of_le hhi⟩
theorem xdy {W:ℝ} {j z₀ n:ℕ}
    (hj:0 < j) (hW:2*(j:ℝ) ≤ W)
    (hn:n ∈ Ico (xaU W j) (xba W j)) :
    W/2 ≤ (z₀:ℝ)+(j:ℝ)*n:=by
  have hjr:(0:ℝ) < j:=by exact_mod_cast hj
  have hf:=Nat.lt_floor_add_one (W/(j:ℝ))
  change W/(j:ℝ) < (xaU W j:ℝ)+1 at hf
  have hmul:=(div_lt_iff₀ hjr).mp hf
  have hnr:(xaU W j:ℝ) ≤ n:=by exact_mod_cast (mem_Ico.mp hn).1
  have hz₀:(0:ℝ) ≤ z₀:=Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hnr hjr.le]
theorem xdz {W:ℝ} {j:ℕ} (hj:0 < j) (hW:(j:ℝ) ≤ W) :
    (xba W j:ℝ)-xaU W j ≤ 5*W/j:=by
  have hjr:(0:ℝ) < j:=by exact_mod_cast hj
  have hW0:0 ≤ W:=hjr.le.trans hW
  have hf:=Nat.floor_le (div_nonneg (by linarith:0 ≤ 4*W) hjr.le)
  have hlo:(0:ℝ) ≤ xaU W j:=Nat.cast_nonneg _
  have hfrac:(1:ℝ) ≤ W/j:=(le_div_iff₀ hjr).mpr (by simpa using hW)
  dsimp only [xba]
  push_cast
  linarith [show 5*W/j = 4*W/j+W/j by ring]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xfq
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {κ g ε:ℝ} (hκ:0 < κ) (hg:0 < g) (hg1:g < 1) (hε:0 < ε) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ (e j b z₀:ℕ) (c₀:ℤ) (q W:ℝ),
        0 < e → 0 < b → 0 < j → j ≤ xad B →
        (e*b:ℕ) ≤ Real.exp (κ*B) → (e:ℤ)*z₀ = b+(j:ℤ)*c₀ →
        0 ≤ q → q ≤ 1 → 2*(j:ℝ) ≤ W →
        (∑ n ∈ Ico (xaU W j) (xba W j),
          (∏ p ∈ primePrefix B g (xaa B) \ xaT B e b,
            xaf q 0 ((z₀:ZMod p)+j*n)*xaf (1/2) 0 ((c₀:ZMod p)+e*n))/
              ((z₀:ℝ)+(j:ℝ)*n)) ≤
          K/(j:ℝ)*Real.exp ((-(3/2-q)*g+ε)*xab B)+
            4*(xaq B g+1:ℝ)*(xaq B g:ℝ)^2/W:=by
  obtain ⟨K,hK,hbound⟩:=xfo hFord hM hκ hg hg1 hε
  refine ⟨10*K,by positivity,?_⟩
  filter_upwards [hbound] with B hB
  intro e j b z₀ c₀ q W he hb hj hcut hsize hbase hq hq1 hW
  have hjr:(0:ℝ) < j:=by exact_mod_cast hj
  have hW0:0 < W:=by linarith
  have hWhalf:0 < W/2:=half_pos hW0
  have huv:=xdA (j:=j) hW0.le
  have hlen:=xdz hj (by linarith:(j:ℝ) ≤ W)
  have hh:=hB e j b z₀ c₀ q (W/2) (xaU W j) (xba W j)
    he hb hj hcut hsize hbase hq hq1 hWhalf huv
    (fun n hn => xdy hj hW hn)
  have hcoef:K*((xba W j:ℝ)-xaU W j)/(W/2) ≤
      (10*K)/(j:ℝ):=by
    calc
      _ ≤ K*(5*W/j)/(W/2):=div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlen hK.le) hWhalf.le
      _ = _:=by field_simp; ring
  refine hh.trans ?_
  have herr:2*(xaq B g+1:ℝ)*(xaq B g:ℝ)^2/(W/2) =
      4*(xaq B g+1:ℝ)*(xaq B g:ℝ)^2/W:=by ring
  rw [herr]
  exact add_le_add (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le) le_rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xiU (S P:Finset ℕ) {q:ℝ}
    (hq:0 ≤ q) (hq1:q ≤ 1) (hS : ∀ p ∈ S,p.Prime) (hP : ∀ p ∈ P,p.Prime) :
    q^S.card ≤ ∏ p ∈ P,xaf q 0 ((∏ r ∈ S,r:ℕ):ZMod p):=by
  let n:=∏ r ∈ S,r
  have hn:n ≠ 0:=prod_ne_zero_iff.mpr (fun p hp => (hS p hp).ne_zero)
  have hpf:n.primeFactors = S:=Nat.primeFactors_prod hS
  have hdiv (p:ℕ) (hp:p ∈ P):p ∣ n ↔ p ∈ S:=by
    rw [← hpf,Nat.mem_primeFactors]
    simp only [hP p hp,hn,and_true,true_and,ne_eq,not_false_eq_true]
  have he (p:ℕ) (hp:p ∈ P):xaf q 0 (n:ZMod p) = if p ∈ S then q else 1:=by
    simp only [xaf,ZMod.natCast_eq_zero_iff,hdiv p hp]
  have hs:P.filter (fun p => p ∈ S) ⊆ S:=fun p hp => (mem_filter.mp hp).2
  have hh:=prod_le_prod_of_subset_of_le_one hs (f:=fun _:ℕ => q)
    (fun _ _ => hq) (fun _ _ _ => hq1)
  change q^S.card ≤ ∏ p ∈ P,xaf q 0 (n:ZMod p)
  rw [prod_congr rfl he,← prod_filter]
  simpa only [prod_const] using hh
theorem xiG (n:ℕ) (Q P:Finset ℕ)
    (hn:n ≠ 0) (hPQ:P ⊆ Q) (hP : ∀ p ∈ P,p.Prime) {q:ℝ}
    (hq:0 ≤ q) (hq1:q ≤ 1) :
    q^(n.primeFactors ∩ Q).card ≤ ∏ p ∈ P,xaf q 0 (n:ZMod p):=by
  let S:=n.primeFactors ∩ Q
  have he (p:ℕ) (hp:p ∈ P):xaf q 0 (n:ZMod p) = if p ∈ S then q else 1:=by
    have hd:p ∈ S ↔ p ∣ n:=by
      simp only [S,mem_inter,Nat.mem_primeFactors,hP p hp,hn,hPQ hp,and_true,true_and,ne_eq,not_false_eq_true]
    simp only [xaf,ZMod.natCast_eq_zero_iff,hd]
  have hs:P.filter (fun p => p ∈ S) ⊆ S:=fun p hp => (mem_filter.mp hp).2
  have hh:=prod_le_prod_of_subset_of_le_one hs (f:=fun _:ℕ => q)
    (fun _ _ => hq) (fun _ _ _ => hq1)
  rw [prod_congr rfl he,← prod_filter]
  simpa only [prod_const,S] using hh
theorem xeR {B L k n:ℕ} {τ C q:ℝ}
    (S P:Finset ℕ) (hn:n ≠ 0) (hk:k ∈ Icc 1 L)
    (hreg:xac B L τ C (xaH B n))
    (hP:P ⊆ primePrefix B ((k:ℝ)/L) (xaa B))
    (hS : ∀ p ∈ S,p.Prime) (hq:0 ≤ q) (hq1:q ≤ 1) :
    q^S.card ≤ Real.exp (((((k:ℝ)/L)/2+τ)*xab B)*Real.log 2)*
      ∏ p ∈ P,xaf q 0 ((∏ r ∈ S,r:ℕ):ZMod p)*xaf (1/2) 0 (n:ZMod p):=by
  let Q:=primePrefix B ((k:ℝ)/L) (xaa B)
  have hPprime (p:ℕ) (hp:p ∈ P):p.Prime:=by
    apply xan B p
    have hsub:Q ⊆ xaa B:=by
      unfold Q primePrefix
      split_ifs
      · exact filter_subset _ _
      · exact subset_rfl
    exact hsub (hP hp)
  have hz:=xiU S P hq hq1 hS hPprime
  have hc:=xiG n Q P hn hP hPprime (by norm_num:(0:ℝ) ≤ 1/2) (by norm_num)
  have hncard:((n.primeFactors ∩ Q).card:ℝ) ≤ (((k:ℝ)/L)/2+τ)*xab B:=by
    have hh:=(hreg.1 k hk).2
    rwa [xgY hn] at hh
  have hweight:1 ≤ Real.exp (((((k:ℝ)/L)/2+τ)*xab B)*Real.log 2)*
      (1/2:ℝ)^(n.primeFactors ∩ Q).card:=by
    have hp:(1/2:ℝ)^(n.primeFactors ∩ Q).card =
        Real.exp (-((n.primeFactors ∩ Q).card:ℝ)*Real.log 2):=by
      rw [show -((n.primeFactors ∩ Q).card:ℝ)*Real.log 2 =
        ((n.primeFactors ∩ Q).card:ℝ)*(-Real.log 2) by ring,
        Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num:(0:ℝ) < 2)]
      norm_num
    rw [hp,← Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by nlinarith [Real.log_pos (by norm_num:(1:ℝ) < 2)])
  calc
    _ ≤ q^S.card*(Real.exp (((((k:ℝ)/L)/2+τ)*xab B)*Real.log 2)*
        (1/2:ℝ)^(n.primeFactors ∩ Q).card):=by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hweight (pow_nonneg hq _)
    _ = Real.exp (((((k:ℝ)/L)/2+τ)*xab B)*Real.log 2)*
        (q^S.card*(1/2:ℝ)^(n.primeFactors ∩ Q).card):=by ring
    _ ≤ Real.exp (((((k:ℝ)/L)/2+τ)*xab B)*Real.log 2)*
        ((∏ p ∈ P,xaf q 0 ((∏ r ∈ S,r:ℕ):ZMod p))*
          (∏ p ∈ P,xaf (1/2) 0 (n:ZMod p))):=by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact mul_le_mul hz hc (by positivity) (prod_nonneg (fun _ _ => xbs _ _ hq))
    _ = _:=by rw [prod_mul_distrib]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xiB (A R Q:Finset ℕ) (hadd:R \ A ⊆ Q) :
    (((A \ R) \ Q).card:ℝ) =
      (A.card:ℝ)-R.card-((A ∩ Q).card:ℝ)+(R ∩ Q).card:=by
  have hsub:R \ Q ⊆ A \ Q:=by
    intro p hp
    obtain ⟨hpR,hpQ⟩:=Finset.mem_sdiff.mp hp
    refine Finset.mem_sdiff.mpr ⟨?_,hpQ⟩
    by_contra hpA
    exact hpQ (hadd (Finset.mem_sdiff.mpr ⟨hpR,hpA⟩))
  have he:(A \ R) \ Q = (A \ Q) \ (R \ Q):=by
    ext p
    simp only [Finset.mem_sdiff]
    tauto
  have h₁:=card_sdiff_add_card_eq_card hsub
  have h₂:=card_sdiff_add_card_inter A Q
  have h₃:=card_sdiff_add_card_inter R Q
  rw [← he] at h₁
  have h₁' : (((A \ R) \ Q).card:ℝ)+(R \ Q).card = (A \ Q).card:=by exact_mod_cast h₁
  have h₂' : ((A \ Q).card:ℝ)+(A ∩ Q).card = A.card:=by exact_mod_cast h₂
  have h₃' : ((R \ Q).card:ℝ)+(R ∩ Q).card = R.card:=by exact_mod_cast h₃
  linarith
theorem xbY (B:ℕ) (g:ℝ) {A R:Finset ℕ} (h:A ⊆ R) :
    primePrefix B g A ⊆ primePrefix B g R:=by
  unfold primePrefix
  split_ifs
  · exact filter_subset_filter _ h
  · exact h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xeH {B:ℕ} (hB:1 ≤ B) {g h:ℝ}
    (hgh:g ≤ h) (P:Finset ℕ):primePrefix B g P ⊆ primePrefix B h P:=by
  by_cases hh:h < 1
  · have hg:g < 1:=hgh.trans_lt hh
    simp only [primePrefix,if_pos hg,if_pos hh]
    intro p hp
    obtain ⟨hp,hlog⟩:=mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,hlog.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hB) hgh)⟩
  · simp only [primePrefix,if_neg hh]
    split_ifs
    · exact filter_subset _ _
    · exact subset_rfl
noncomputable def xbF (B L:ℕ) (τ C:ℝ)
    (e j b d:ℕ) (W:ℝ):Finset (Finset ℕ):=
  (xaa B).powerset.filter (fun Z => Z.card = d ∧
    W ≤ (∏ p ∈ Z,p:ℕ) ∧ ((∏ p ∈ Z,p:ℕ):ℝ) ≤ 4*W ∧
    ∃ c:ℕ,0 < c ∧ e*(∏ p ∈ Z,p) = b+j*c ∧
      xac B L τ C (xaH B c))
theorem xcj {B L e j b d:ℕ} {τ C W:ℝ} {Z:Finset ℕ} :
    Z ∈ xbF B L τ C e j b d W ↔
      Z ⊆ xaa B ∧ Z.card = d ∧
        W ≤ (∏ p ∈ Z,p:ℕ) ∧ ((∏ p ∈ Z,p:ℕ):ℝ) ≤ 4*W ∧
        ∃ c:ℕ,0 < c ∧ e*(∏ p ∈ Z,p) = b+j*c ∧
          xac B L τ C (xaH B c):=by
  simp only [xbF,mem_filter,mem_powerset]
noncomputable def xcE (B:ℕ) (g:ℝ)
    (e j b z₀:ℕ) (c₀:ℤ) (q:ℝ) (n:ℕ):ℝ:=
  (∏ p ∈ primePrefix B g (xaa B) \ xaT B e b,
    xaf q 0 ((z₀:ZMod p)+j*n)*xaf (1/2) 0 ((c₀:ZMod p)+e*n))/
      ((z₀:ℝ)+(j:ℝ)*n)
theorem xfk {B e j b z₀ n:ℕ} {g q:ℝ} {c₀:ℤ}
    (hq:0 ≤ q):0 ≤ xcE B g e j b z₀ c₀ q n:=by
  apply div_nonneg _ (by positivity)
  exact prod_nonneg (fun _ _ => mul_nonneg (xbs _ _ hq)
    (xbs _ _ (by norm_num)))
theorem xix {B L k e j b d z₀:ℕ}
    {τ C W g q:ℝ} {c₀:ℤ}
    (hB:1 ≤ B) (hk:k ∈ Icc 1 L) (hg:g ≤ (k:ℝ)/L)
    (hq:0 < q) (hq1:q ≤ 1)
    (hprogress : ∀ z c:ℕ,e*z = b+j*c →
      z = z₀+j*(z/j) ∧ (c:ℤ) = c₀+(e:ℤ)*((z/j:ℕ):ℤ)) :
    (∑ Z ∈ xbF B L τ C e j b d W,
      (1/2:ℝ)^d/((∏ p ∈ Z,p:ℕ):ℝ)) ≤
      (((1/2:ℝ)/q)^d*Real.exp (((((k:ℝ)/L)/2+τ)*xab B)*Real.log 2))*
        ∑ n ∈ Ico (xaU W j) (xba W j),
          xcE B g e j b z₀ c₀ q n:=by
  let A:=xbF B L τ C e j b d W
  let f:Finset ℕ → ℕ:=fun Z => (∏ p ∈ Z,p)/j
  let F:=xcE B g e j b z₀ c₀ q
  let a:=((1/2:ℝ)/q)^d*Real.exp (((((k:ℝ)/L)/2+τ)*xab B)*Real.log 2)
  have ha:0 ≤ a:=by dsimp [a]; positivity
  have hf (Z:Finset ℕ) (hZ:Z ∈ A):f Z ∈
      Ico (xaU W j) (xba W j):=by
    obtain ⟨_,_,hlo,hhi,_⟩:=xcj.mp hZ
    exact xdx hlo hhi
  have hinj:Set.InjOn f (↑A:Set (Finset ℕ)):=by
    intro Z hZ V hV heq
    obtain ⟨hZ,_,_,_,c,_,hc,_⟩:=xcj.mp hZ
    obtain ⟨hV,_,_,_,a',_,ha',_⟩:=xcj.mp hV
    have hz:=(hprogress _ _ hc).1
    have hv:=(hprogress _ _ ha').1
    apply xcC (xan B) hZ hV
    calc
      _ = z₀+j*f Z:=hz
      _ = z₀+j*f V:=by rw [heq]
      _ = _:=hv.symm
  have hpoint (Z:Finset ℕ) (hZ:Z ∈ A) :
      (1/2:ℝ)^d/((∏ p ∈ Z,p:ℕ):ℝ) ≤ a*F (f Z):=by
    obtain ⟨hZ,hd,_,_,c,hc0,hc,hreg⟩:=xcj.mp hZ
    obtain ⟨hz,hcq⟩:=hprogress _ _ hc
    let P:=primePrefix B g (xaa B) \ xaT B e b
    have hP:P ⊆ primePrefix B ((k:ℝ)/L) (xaa B):=
      sdiff_subset.trans (xeH hB hg _)
    have hmajor:=xeR Z P hc0.ne' hk hreg hP
      (fun p hp => xan B p (hZ hp)) hq.le hq1
    rw [hd] at hmajor
    have hprod (p:ℕ):((∏ r ∈ Z,r:ℕ):ZMod p) =
        (z₀:ZMod p)+j*(f Z:ℕ):=by
      have ht:=congrArg (fun n:ℕ => (n:ZMod p)) hz
      simpa only [Nat.cast_add,Nat.cast_mul] using ht
    have hquot (p:ℕ):(c:ZMod p) = (c₀:ZMod p)+e*(f Z:ℕ):=by
      have ht:=congrArg (fun x:ℤ => (x:ZMod p)) hcq
      simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast] using ht
    have hden:((∏ p ∈ Z,p:ℕ):ℝ) = (z₀:ℝ)+(j:ℝ)*(f Z:ℕ):=by
      exact_mod_cast hz
    have heq:(1/2:ℝ)^d = ((1/2:ℝ)/q)^d*q^d:=by
      rw [← mul_pow,div_mul_cancel₀ _ hq.ne']
    rw [heq]
    have hmul:=mul_le_mul_of_nonneg_left hmajor (show 0 ≤ ((1/2:ℝ)/q)^d by positivity)
    have hdiv:=div_le_div_of_nonneg_right hmul (show 0 ≤ ((∏ p ∈ Z,p:ℕ):ℝ) by positivity)
    refine hdiv.trans_eq ?_
    dsimp only [a,F,xcE]
    simp_rw [hprod,hquot]
    rw [hden]
    dsimp only [P]
    ring
  calc
    _ ≤ ∑ Z ∈ A,a*F (f Z):=sum_le_sum hpoint
    _ = a*∑ Z ∈ A,F (f Z):=(mul_sum _ _ _).symm
    _ = a*∑ n ∈ A.image f,F n:=by rw [sum_image hinj]
    _ ≤ _:=mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (by
        intro n hn
        obtain ⟨Z,hZ,rfl⟩:=mem_image.mp hn
        exact hf Z hZ) (fun _ _ _ => xfk hq.le)) ha
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xiw
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {κ g ε:ℝ} (hκ:0 < κ) (hg:0 < g) (hg1:g < 1) (hε:0 < ε) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ (L k:ℕ) (τ C:ℝ) (e j b d:ℕ) (q W:ℝ),
        k ∈ Icc 1 L → g ≤ (k:ℝ)/L →
        0 < e → 0 < b → 0 < j → j ≤ xad B → e.Coprime j →
        (e*b:ℕ) ≤ Real.exp (κ*B) → 0 < q → q ≤ 1 → 2*(j:ℝ) ≤ W →
        (∑ Z ∈ xbF B L τ C e j b d W,
          (1/2:ℝ)^d/((∏ p ∈ Z,p:ℕ):ℝ)) ≤
          (((1/2:ℝ)/q)^d*Real.exp (((((k:ℝ)/L)/2+τ)*xab B)*Real.log 2))*
            (K/(j:ℝ)*Real.exp ((-(3/2-q)*g+ε)*xab B)+
              4*(xaq B g+1:ℝ)*(xaq B g:ℝ)^2/W):=by
  obtain ⟨K,hK,hbound⟩:=xfq hFord hM hκ hg hg1 hε
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 1] with B hB hB1
  intro L k τ C e j b d q W hk hgk he hb hj hcut hej hsize hq hq1 hW
  by_cases hne:(xbF B L τ C e j b d W).Nonempty
  · obtain ⟨Z,hZ⟩:=hne
    obtain ⟨_,_,_,_,c,_,hc,_⟩:=xcj.mp hZ
    obtain ⟨z₀,c₀,_,hbase,hprogress⟩:=xfm hj hej hc
    have hsum:=xix hB1 hk hgk hq hq1 hprogress
      (τ:=τ) (C:=C) (d:=d) (W:=W)
    refine hsum.trans (mul_le_mul_of_nonneg_left
      (hB e j b z₀ c₀ q W he hb hj hcut hsize hbase hq.le hq1 hW) ?_)
    positivity
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne,sum_empty]
    have hj0:(0:ℝ) < j:=by exact_mod_cast hj
    have hW0:0 < W:=by linarith
    positivity
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem xiz {g a:ℝ} (ha:0 < a) (hga:g < a) (D:ℝ) :
    Tendsto (fun B:ℝ => 32*B^(D+2)*Real.exp (3*B^g-B^a)) atTop (𝓝 0):=by
  have hp:=(xcP hga).const_mul 3
  have hl:=(xdl 1 ha).const_mul (D+2)
  have hc:=(xcP ha).const_mul (Real.log 32)
  have hq:Tendsto (fun B:ℝ =>
      3*(B^g/B^a)-1+(D+2)*(Real.log B/B^a)+Real.log 32/B^a) atTop (𝓝 (-1)):=by
    simpa only [Real.rpow_one,Real.rpow_zero,one_div,mul_zero,zero_sub,sub_zero,
      add_zero,mul_one,mul_inv_rev,div_eq_mul_inv,one_mul] using ((hp.sub_const 1).add hl).add hc
  have he:=hq.neg_mul_atTop (by norm_num:(-1:ℝ) < 0) (tendsto_rpow_atTop ha)
  have hlim:=Real.tendsto_exp_atBot.comp he
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
  dsimp
  have hBa:=(Real.rpow_pos_of_pos hB a).ne'
  have hident:(3*(B^g/B^a)-1+(D+2)*(Real.log B/B^a)+Real.log 32/B^a)*B^a =
      Real.log 32+(D+2)*Real.log B+(3*B^g-B^a):=by field_simp; ring
  rw [hident,Real.exp_add,Real.exp_add,Real.exp_log (by norm_num:(0:ℝ) < 32)]
  simp only [Real.rpow_def_of_pos hB]
  congr 2
  congr 1
  ring
theorem xeE {g a:ℝ} (ha:0 < a) (hga:g < a) (D:ℝ) :
    ∀ᶠ B:ℕ in atTop,∀ (j:ℕ) (W:ℝ),0 < j → (j:ℝ) ≤ (B:ℝ)^2 →
      Real.exp ((B:ℝ)^a)/4 ≤ W →
      4*(xaq B g+1:ℝ)*(xaq B g:ℝ)^2/W ≤
        (B:ℝ)^(-D)/(j:ℝ):=by
  have hlim:=(xiz ha hga D).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_ge_atTop 1] with B hsmall hB
  intro j W hj hjB hW
  have hB0:(0:ℝ) < B:=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hB)
  have hj0:(0:ℝ) < j:=by exact_mod_cast hj
  have hW0:0 < W:=(by positivity:0 < Real.exp ((B:ℝ)^a)/4).trans_le hW
  let E:=Real.exp ((B:ℝ)^g)
  have hE1:1 ≤ E:=Real.one_le_exp_iff.mpr (Real.rpow_nonneg hB0.le _)
  have hZ:(xaq B g:ℝ) ≤ E:=Nat.floor_le (Real.exp_pos _).le
  have herr:4*(xaq B g+1:ℝ)*(xaq B g:ℝ)^2/W ≤
      32*Real.exp (3*(B:ℝ)^g-(B:ℝ)^a):=by
    calc
      _ ≤ (4*(2*E)*E^2)/(Real.exp ((B:ℝ)^a)/4):=by
        apply div_le_div₀ (by positivity) _ (by positivity) hW
        gcongr
        linarith only [hZ,hE1]
      _ = _:=by
        dsimp only [E]
        rw [Real.exp_sub,show (3:ℝ)*(B:ℝ)^g = (B:ℝ)^g+2*(B:ℝ)^g by ring,
          Real.exp_add,show Real.exp (2*(B:ℝ)^g) = Real.exp ((B:ℝ)^g)^2 by
            simpa only [Nat.cast_ofNat] using Real.exp_nat_mul ((B:ℝ)^g) 2]
        ring
  have hpow:(B:ℝ)^(D+2) = (B:ℝ)^D*(B:ℝ)^2:=by
    rw [Real.rpow_add hB0,Real.rpow_two]
  have hepos:0 ≤ 32*Real.exp (3*(B:ℝ)^g-(B:ℝ)^a):=by positivity
  have hmul:(32*Real.exp (3*(B:ℝ)^g-(B:ℝ)^a))*(j:ℝ)*(B:ℝ)^D ≤ 1:=by
    calc
      _ ≤ (32*Real.exp (3*(B:ℝ)^g-(B:ℝ)^a))*(B:ℝ)^2*(B:ℝ)^D:=by gcongr
      _ = 32*(B:ℝ)^(D+2)*Real.exp (3*(B:ℝ)^g-(B:ℝ)^a):=by rw [hpow]; ring
      _ ≤ 1:=hsmall
  have hmain:32*Real.exp (3*(B:ℝ)^g-(B:ℝ)^a) ≤ (B:ℝ)^(-D)/(j:ℝ):=by
    rw [Real.rpow_neg hB0.le]
    apply (le_div_iff₀ hj0).mpr
    rw [inv_eq_one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hB0 D)).mpr hmul
  exact herr.trans hmain
end JointDickman
end OAI

namespace OAI
namespace JointDickman
noncomputable def xbC (u:ℝ):ℝ:=1/2-u+u*Real.log (2*u)
noncomputable def xaK (r:ℝ):ℝ:=r*(1+Real.log ((1/2)/r))
theorem xeg (r:ℝ) :
    xaK r-xbC (1/2-r) = (1/2)*Real.binEntropy (2*r):=by
  have hlog:Real.log ((1/2:ℝ)/r) = -Real.log (2*r):=by
    rw [show (1/2:ℝ)/r = (2*r)⁻¹ by simp [mul_inv_rev,div_eq_mul_inv,mul_comm],Real.log_inv]
  unfold xaK xbC Real.binEntropy
  rw [hlog,show 2*((1/2:ℝ)-r) = 1-2*r by ring]
  simp only [Real.log_inv]
  ring
theorem xee {u δ:ℝ} (hu:0 ≤ u) (hu1:u ≤ 1/2)
    (hδ:0 < δ) (hδ1:δ ≤ 1/2) :
    let t:=-Real.log (2*max δ u)
    0 ≤ t ∧ t ≤ -Real.log (2*δ) ∧
      t*u+(Real.exp (-t)-1)/2 ≤ -xbC u+δ:=by
  dsimp only
  have hmax:0 < max δ u:=lt_of_lt_of_le hδ (le_max_left _ _)
  have hm1:max δ u ≤ 1/2:=max_le hδ1 hu1
  have hlog:Real.log (2*max δ u) ≤ 0:=Real.log_nonpos (by positivity) (by linarith)
  have hmono:Real.log (2*δ) ≤ Real.log (2*max δ u):=
    Real.log_le_log (by positivity) (by nlinarith [le_max_left δ u])
  refine ⟨by linarith,by linarith,?_⟩
  rw [neg_neg,Real.exp_log (by positivity)]
  by_cases hdu:δ ≤ u
  · rw [max_eq_right hdu]
    unfold xbC
    linarith
  · have huδ:u ≤ δ:=le_of_not_ge hdu
    rw [max_eq_left huδ]
    by_cases hu0:u = 0
    · subst u
      simp only [xbC,zero_mul,mul_zero,sub_zero,add_zero]
      linarith
    · have hu' : 0 < u:=lt_of_le_of_ne hu (Ne.symm hu0)
      have hl:Real.log (2*u) ≤ Real.log (2*δ):=Real.log_le_log (by positivity) (by linarith)
      have hp:=mul_le_mul_of_nonneg_left hl hu
      unfold xbC
      nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
theorem xdT {x δ:ℝ} (hx:0 ≤ x) (hδ:0 < δ) (hδ1:δ ≤ 1/2) :
    let r:=min x (1/2)
    let q:=max δ r
    q+x*Real.log ((1/2)/q) ≤ xaK r+δ:=by
  dsimp only
  by_cases hx1:x ≤ 1/2
  · rw [min_eq_left hx1]
    by_cases hd:δ ≤ x
    · rw [max_eq_right hd]
      unfold xaK
      nlinarith
    · rw [max_eq_left (le_of_not_ge hd)]
      by_cases hx0:x = 0
      · subst x
        simp [xaK]
      · have hxpos:0 < x:=lt_of_le_of_ne hx (Ne.symm hx0)
        have hfrac:(1/2:ℝ)/δ ≤ (1/2:ℝ)/x:=
          div_le_div_of_nonneg_left (by norm_num) hxpos (le_of_not_ge hd)
        have hlog:=Real.log_le_log (by positivity:(0:ℝ) < (1/2:ℝ)/δ) hfrac
        have hm:=mul_le_mul_of_nonneg_left hlog hx
        unfold xaK
        nlinarith
  · rw [min_eq_right (le_of_not_ge hx1),max_eq_right hδ1]
    norm_num [xaK]
    exact hδ.le
theorem xhG {r:ℝ} (hr:0 ≤ r):xaK r ≤ 1/2:=by
  by_cases hr0:r = 0
  · simp [hr0,xaK]
  · have hrpos:0 < r:=lt_of_le_of_ne hr (Ne.symm hr0)
    have hlog:=Real.log_le_sub_one_of_pos (by positivity:(0:ℝ) < (1/2:ℝ)/r)
    have hh:=mul_le_mul_of_nonneg_left hlog hr
    have he:r*((1/2:ℝ)/r-1) = 1/2-r:=by field_simp
    rw [he] at hh
    unfold xaK
    nlinarith
theorem xeC {g γ τ x δ:ℝ}
    (hg:0 ≤ g) (hγ:γ ≤ g) (hx:0 ≤ x) (hδ:0 < δ) (hδ1:δ ≤ 1/2) :
    let r:=min x (1/2);
    let q:=max δ r;
    -(3/2-q)*γ+g*x*Real.log ((1/2)/q)+(g/2+τ)*Real.log 2 ≤
      g*(xaK r-1-xaD)+
        (3/2)*(g-γ)+g*δ+τ*Real.log 2:=by
  dsimp only
  have hclamp:=xdT hx hδ hδ1
  have hmul:=mul_le_mul_of_nonneg_left hclamp hg
  have hq:0 ≤ max δ (min x (1/2)):=hδ.le.trans (le_max_left _ _)
  have hgap:0 ≤ (g-γ)*max δ (min x (1/2)):=mul_nonneg (sub_nonneg.mpr hγ) hq
  unfold xaD
  nlinarith
theorem xeD {g τ ℓ:ℝ} {d:ℕ} {δ:ℝ}
    (hg:0 < g) (hg1:g ≤ 1) (hℓ:0 < ℓ) (hτ:τ ≤ 1)
    (hδ:0 < δ) (hδ1:δ ≤ 1/2) :
    let q:=max δ (min ((d:ℝ)/(g*ℓ)) (1/2))
    ((1/2:ℝ)/q)^d*Real.exp (((g/2+τ)*ℓ)*Real.log 2) ≤ Real.exp (3*ℓ):=by
  dsimp only
  let x:=(d:ℝ)/(g*ℓ)
  let q:=max δ (min x (1/2))
  have hx:0 ≤ x:=div_nonneg (Nat.cast_nonneg _) (mul_pos hg hℓ).le
  have hq:0 < q:=hδ.trans_le (le_max_left _ _)
  have hr:0 ≤ min x (1/2):=le_min hx (by norm_num)
  have hc:=xdT hx hδ hδ1
  have hf:=xhG hr
  have hclamp:x*Real.log ((1/2:ℝ)/q) ≤ 1:=by
    change q+x*Real.log ((1/2:ℝ)/q) ≤ _ at hc
    linarith
  have hmul:=mul_le_mul_of_nonneg_left hclamp (mul_pos hg hℓ).le
  have hxid:g*ℓ*x = (d:ℝ):=by dsimp only [x]; field_simp
  rw [← mul_assoc,hxid] at hmul
  have hd:(d:ℝ)*Real.log ((1/2:ℝ)/q) ≤ ℓ:=by
    have hgℓ:=mul_le_mul_of_nonneg_right hg1 hℓ.le
    nlinarith
  have hlog:0 ≤ Real.log 2:=Real.log_nonneg (by norm_num)
  have hlog1:Real.log 2 ≤ 1:=by
    have hh:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 2)
    norm_num at hh ⊢
    exact hh
  have hterm:(g/2+τ)*Real.log 2 ≤ 2:=by nlinarith
  have heq:((1/2:ℝ)/q)^d = Real.exp ((d:ℝ)*Real.log ((1/2:ℝ)/q)):=by
    rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
  change ((1/2:ℝ)/q)^d*Real.exp (((g/2+τ)*ℓ)*Real.log 2) ≤ _
  rw [heq,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith
theorem xef {r:ℝ} (hr:0 ≤ r) (hr1:r ≤ 1/2) :
    0 ≤ xaK r:=by
  by_cases hr0:r = 0
  · simp [hr0,xaK]
  · have hrpos:0 < r:=lt_of_le_of_ne hr (Ne.symm hr0)
    have hfrac:(1:ℝ) ≤ (1/2:ℝ)/r:=(le_div_iff₀ hrpos).mpr (by linarith)
    have hlog:=Real.log_nonneg hfrac
    unfold xaK
    positivity
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def xaR (g Δ δ τ ε ℓ:ℝ) (d:ℕ):ℝ:=
  g*(xaK (min ((d:ℝ)/(g*ℓ)) (1/2))-1-xaD)+
    3*Δ+δ+τ*Real.log 2+ε
theorem xhZ
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {L k:ℕ} (hk:k ∈ Icc 1 L) {g κ Δ δ ε:ℝ}
    (hkg:(k:ℝ)/L = g) (hg:0 < g) (hg1:g ≤ 1)
    (hκ:0 < κ) (hΔ:0 < Δ) (hgap:2*Δ < g)
    (hδ:0 < δ) (hδ1:δ ≤ 1/2) (hε:0 < ε) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ (τ C:ℝ) (e j b d:ℕ) (W:ℝ),0 ≤ τ → τ ≤ 1 →
        0 < e → 0 < b → 0 < j → j ≤ xad B → e.Coprime j →
        (e*b:ℕ) ≤ Real.exp (κ*B) → (j:ℝ) ≤ (B:ℝ)^2 →
        2*(j:ℝ) ≤ W → Real.exp ((B:ℝ)^(g-Δ))/4 ≤ W →
        (∑ Z ∈ xbF B L τ C e j b d W,
          (1/2:ℝ)^d/((∏ p ∈ Z,p:ℕ):ℝ)) ≤
          K/(j:ℝ)*Real.exp
            (xaR g Δ δ τ ε (xab B) d*xab B):=by
  have hγ:0 < g-2*Δ:=by linarith
  have hγ1:g-2*Δ < 1:=by linarith
  have ha:0 < g-Δ:=by linarith
  have hγa:g-2*Δ < g-Δ:=by linarith
  obtain ⟨K,hK,hbound⟩:=xiw hFord hM hκ hγ hγ1 hε
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [hbound,xeE ha hγa 10,
    xbq.eventually_gt_atTop 0,
    xcf,eventually_gt_atTop 1] with B hB herr hℓ hℓB hB1
  intro τ C e j b d W hτ hτ1 he hb hj hcut hej hsize hjB hW hWlarge
  let ℓ:=xab B
  let x:=(d:ℝ)/(g*ℓ)
  let r:=min x (1/2)
  let q:=max δ r
  let A:=xaR g Δ δ τ ε ℓ d
  let P:=((1/2:ℝ)/q)^d*Real.exp (((g/2+τ)*ℓ)*Real.log 2)
  have hjr:(0:ℝ) < j:=by exact_mod_cast hj
  have hBr:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hx:0 ≤ x:=div_nonneg (Nat.cast_nonneg _) (mul_pos hg hℓ).le
  have hr:0 ≤ r:=le_min hx (by norm_num)
  have hr1:r ≤ 1/2:=min_le_right _ _
  have hq:0 < q:=hδ.trans_le (le_max_left _ _)
  have hq1:q ≤ 1/2:=max_le hδ1 hr1
  have hP:0 ≤ P:=by dsimp [P]; positivity
  have hPsmall:P ≤ Real.exp (3*ℓ):=xeD hg hg1 hℓ hτ1 hδ hδ1
  have hclass:=hB L k τ C e j b d q W hk (by rw [hkg]; linarith)
    he hb hj hcut hej hsize hq (by linarith) hW
  rw [hkg] at hclass
  change (∑ Z ∈ xbF B L τ C e j b d W,
    (1/2:ℝ)^d/((∏ p ∈ Z,p:ℕ):ℝ)) ≤
      P*(K/(j:ℝ)*Real.exp ((-(3/2-q)*(g-2*Δ)+ε)*ℓ)+_) at hclass
  have hmain:P*Real.exp ((-(3/2-q)*(g-2*Δ)+ε)*ℓ) ≤ Real.exp (A*ℓ):=by
    have hpow:((1/2:ℝ)/q)^d = Real.exp ((d:ℝ)*Real.log ((1/2:ℝ)/q)):=by
      rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
    have hxid:g*ℓ*x = (d:ℝ):=by dsimp only [x]; field_simp [hg.ne',show ℓ ≠ 0 from hℓ.ne']
    have hexp:=xeC (τ:=τ) hg.le (by linarith:g-2*Δ ≤ g) hx hδ hδ1
    change -(3/2-q)*(g-2*Δ)+g*x*Real.log ((1/2)/q)+(g/2+τ)*Real.log 2 ≤ _ at hexp
    have hgδ:=mul_le_mul_of_nonneg_right hg1 hδ.le
    have hcoef : -(3/2-q)*(g-2*Δ)+g*x*Real.log ((1/2)/q)+(g/2+τ)*Real.log 2+ε ≤ A:=by
      dsimp only [A,xaR,r] at *
      nlinarith
    have hmul:=mul_le_mul_of_nonneg_right hcoef hℓ.le
    dsimp only [P]
    rw [hpow,← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hexact:(d:ℝ)*Real.log ((1/2)/q)+((g/2+τ)*ℓ)*Real.log 2+
        (-(3/2-q)*(g-2*Δ)+ε)*ℓ =
        (-(3/2-q)*(g-2*Δ)+g*x*Real.log ((1/2)/q)+(g/2+τ)*Real.log 2+ε)*ℓ:=by
      calc
        _ = (g*ℓ*x)*Real.log ((1/2)/q)+((g/2+τ)*ℓ)*Real.log 2+
          (-(3/2-q)*(g-2*Δ)+ε)*ℓ:=by rw [hxid]
        _ = _:=by ring
    rwa [hexact]
  have hA : -2 ≤ A:=by
    have hF:=xef hr hr1
    have hbase:xaD ≤ 1/2:=by
      unfold xaD
      have hlog:=Real.log_nonneg (by norm_num:(1:ℝ) ≤ 2)
      linarith
    have hlog:0 ≤ τ*Real.log 2:=mul_nonneg hτ (Real.log_nonneg (by norm_num))
    have hh : -2 ≤ g*(xaK r-1-xaD):=by
      have hp:=mul_nonneg hg.le hF
      have hb' : g*xaD ≤ g*(1/2):=mul_le_mul_of_nonneg_left hbase hg.le
      nlinarith
    dsimp only [A,xaR]
    change -2 ≤ g*(xaK r-1-xaD)+3*Δ+δ+τ*Real.log 2+ε
    linarith
  have hW0:0 < W:=by linarith
  have herr':=herr j W hj hjB hWlarge
  have herrfinal:P*(4*(xaq B (g-2*Δ)+1:ℝ)*
      (xaq B (g-2*Δ):ℝ)^2/W) ≤ Real.exp (A*ℓ)/(j:ℝ):=by
    calc
      _ ≤ Real.exp (3*ℓ)*((B:ℝ)^(-(10:ℝ))/(j:ℝ)):=
        mul_le_mul hPsmall herr' (by positivity) (Real.exp_pos _).le
      _ = Real.exp (3*ℓ-10*Real.log B)/(j:ℝ):=by
        rw [Real.rpow_def_of_pos hBr,← mul_div_assoc,← Real.exp_add]
        congr 2
        ring
      _ ≤ _:=by
        apply div_le_div_of_nonneg_right _ hjr.le
        apply Real.exp_le_exp.mpr
        have hmul:=mul_le_mul_of_nonneg_right hA hℓ.le
        have hupper:ℓ ≤ Real.log B:=hℓB.2
        linarith
  refine hclass.trans ?_
  rw [mul_add]
  calc
    _ = K/(j:ℝ)*(P*Real.exp ((-(3/2-q)*(g-2*Δ)+ε)*ℓ))+
        P*(4*(xaq B (g-2*Δ)+1:ℝ)*
          (xaq B (g-2*Δ):ℝ)^2/W):=by ring
    _ ≤ K/(j:ℝ)*Real.exp (A*ℓ)+Real.exp (A*ℓ)/(j:ℝ):=
      add_le_add (mul_le_mul_of_nonneg_left hmain (by positivity)) herrfinal
    _ = _:=by dsimp only [A,ℓ]; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xfK (P A:Finset ℕ) (q:ℕ → ℝ)
    (hA:A ⊆ P) (F:Finset ℕ → ℝ) :
    (∑ S ∈ P.powerset,if A ⊆ S then xae P q S*F S else 0) =
      (∏ p ∈ A,q p)*∑ R ∈ (P \ A).powerset,
        xae (P \ A) q R*F (A ∪ R):=by
  rw [← sum_filter,mul_sum]
  apply sum_bij (fun S _ => S \ A)
  · intro S hS
    exact mem_powerset.mpr (sdiff_subset_sdiff
      (mem_powerset.mp (mem_filter.mp hS).1) subset_rfl)
  · intro S hS T hT he
    have hs:=sdiff_union_of_subset (mem_filter.mp hS).2
    have ht:=sdiff_union_of_subset (mem_filter.mp hT).2
    rw [he] at hs
    exact hs.symm.trans ht
  · intro R hR
    have hr:=mem_powerset.mp hR
    refine ⟨A ∪ R,mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset hA (hr.trans sdiff_subset)),subset_union_left⟩,?_⟩
    ext p
    have hp:p ∈ R → p ∉ A:=fun h => (Finset.mem_sdiff.mp (hr h)).2
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  · intro S hS
    have has:=(mem_filter.mp hS).2
    have he:(P \ A) \ (S \ A) = P \ S:=by
      ext p
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hp,ha⟩,hs⟩
        exact ⟨hp,fun h => hs ⟨h,ha⟩⟩
      · rintro ⟨hp,hs⟩
        exact ⟨⟨hp,fun h => hs (has h)⟩,fun h => hs h.1⟩
    have hu:A ∪ (S \ A) = S:=union_sdiff_of_subset has
    rw [hu]
    unfold xae
    rw [he,← prod_sdiff has]
    ring
theorem xfJ (P A Q:Finset ℕ) (q:ℕ → ℝ)
    (hA:A ⊆ P) (hAQ:A ⊆ Q) (hq : ∀ p ∈ P,0 ≤ q p ∧ q p ≤ 1)
    {t:ℝ} (ht:0 ≤ t) (r:ℝ) :
    (∑ S ∈ P.powerset,if A ⊆ S ∧ ((S ∩ Q).card:ℝ) ≤ r then
      xae P q S else 0) ≤
      (∏ p ∈ A,q p)*Real.exp (t*(r-A.card)+
        (Real.exp (-t)-1)*∑ p ∈ (P \ A) ∩ Q,q p):=by
  have he:(∑ S ∈ P.powerset,if A ⊆ S ∧ ((S ∩ Q).card:ℝ) ≤ r then
      xae P q S else 0) =
      (∏ p ∈ A,q p)*∑ R ∈ (P \ A).powerset,
        if ((R ∩ Q).card:ℝ) ≤ r-A.card then xae (P \ A) q R else 0:=by
    calc
      _ = ∑ S ∈ P.powerset,if A ⊆ S then xae P q S*
          (if ((S ∩ Q).card:ℝ) ≤ r then 1 else 0) else 0:=by
        apply sum_congr rfl
        intro S _
        split_ifs <;> simp_all
      _ = (∏ p ∈ A,q p)*∑ R ∈ (P \ A).powerset,xae (P \ A) q R*
          (if (((A ∪ R) ∩ Q).card:ℝ) ≤ r then 1 else 0):=
        xfK P A q hA _
      _ = _:=by
        congr 1
        apply sum_congr rfl
        intro R hR
        have hr:=mem_powerset.mp hR
        have hd:Disjoint A (R ∩ Q):=by
          apply disjoint_left.mpr
          intro p hp hpR
          exact (Finset.mem_sdiff.mp (hr (mem_inter.mp hpR).1)).2 hp
        have hc:(((A ∪ R) ∩ Q).card:ℝ) = (A.card:ℝ)+(R ∩ Q).card:=by
          rw [union_inter_distrib_right,inter_eq_left.mpr hAQ,card_union_of_disjoint hd,Nat.cast_add]
        rw [hc]
        have hh:(A.card:ℝ)+(R ∩ Q).card ≤ r ↔ ((R ∩ Q).card:ℝ) ≤ r-A.card:=by
          constructor <;> intro hh <;> linarith
        simp only [hh,mul_ite,mul_one,mul_zero]
  rw [he]
  have htail:=xfN (P \ A) Q q (-t) (r-A.card)
    (fun p hp => hq p (Finset.mem_sdiff.mp hp).1)
  have hb:(∑ R ∈ (P \ A).powerset,
        if ((R ∩ Q).card:ℝ) ≤ r-A.card then xae (P \ A) q R else 0) ≤
      Real.exp (t*(r-A.card)+(Real.exp (-t)-1)*∑ p ∈ (P \ A) ∩ Q,q p):=by
    refine le_trans ?_ (by simpa only [neg_neg] using htail)
    apply sum_le_sum
    intro R hR
    have hnon:=xbv (mem_powerset.mp hR)
      (fun p hp => hq p (Finset.mem_sdiff.mp hp).1)
    split_ifs with hc hs
    · exact le_rfl
    · exact False.elim (hs (mul_le_mul_of_nonpos_left hc (neg_nonpos.mpr ht)))
    · exact hnon
    · exact le_rfl
  exact mul_le_mul_of_nonneg_left hb (prod_nonneg (fun p hp => (hq p (hA hp)).1))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xjk {P A S:Finset ℕ}
    (hA:A ⊆ S) (_hS:S ⊆ P) :
    xae P (fun p => 1/(p:ℝ)) S =
      (1/(∏ p ∈ A,p:ℕ))*
        xae (P \ A) (fun p => 1/(p:ℝ)) (S \ A):=by
  have he:(P \ A) \ (S \ A) = P \ S:=by
    ext p
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hp,ha⟩,hs⟩
      exact ⟨hp,fun h => hs ⟨h,ha⟩⟩
    · rintro ⟨hp,hs⟩
      exact ⟨⟨hp,fun h => hs (hA h)⟩,fun h => hs h.1⟩
  have hp:(∏ p ∈ A,1/(p:ℝ)) = 1/(∏ p ∈ A,p:ℕ):=by
    simp only [one_div,prod_inv_distrib,Nat.cast_prod]
  unfold xae
  rw [he,← prod_sdiff hA,← hp]
  ring
theorem xhH (P R:Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (hR:R ⊆ P) :
    xae P (fun p => 1/(p:ℝ)) R*(1/2:ℝ)^R.card =
      xay P (1/2)*
        xae P (fun p => 1/(2*(p:ℝ)-1)) R:=by
  have hs (p:ℕ) (hp:p ∈ P) :
      1/(p:ℝ)*(1/2) = (1-(1/2:ℝ)/p)*(1/(2*(p:ℝ)-1)):=by
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hP p hp).two_le
    have hp0:(p:ℝ) ≠ 0:=by linarith
    have hd:(p:ℝ)*2-1 ≠ 0:=by linarith
    field_simp [hp0,hd]
  have hn (p:ℕ) (hp:p ∈ P) :
      1-1/(p:ℝ) = (1-(1/2:ℝ)/p)*(1-1/(2*(p:ℝ)-1)):=by
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hP p hp).two_le
    have hp0:(p:ℝ) ≠ 0:=by linarith
    have hd:(p:ℝ)*2-1 ≠ 0:=by linarith
    field_simp [hp0,hd]
    ring
  have hsel:(∏ p ∈ R,1/(p:ℝ)*(1/2)) =
      ∏ p ∈ R,(1-(1/2:ℝ)/p)*(1/(2*(p:ℝ)-1)):=
    prod_congr rfl (fun p hp => hs p (hR hp))
  have hnon:(∏ p ∈ P \ R,(1-1/(p:ℝ))) =
      ∏ p ∈ P \ R,(1-(1/2:ℝ)/p)*(1-1/(2*(p:ℝ)-1)):=
    prod_congr rfl (fun p hp => hn p (Finset.mem_sdiff.mp hp).1)
  unfold xae xay
  rw [← prod_sdiff hR (f:=fun p:ℕ => 1-(1/2:ℝ)/p)]
  rw [prod_mul_distrib,prod_const] at hsel
  rw [mul_right_comm,hsel,hnon,prod_mul_distrib,prod_mul_distrib]
  ring
noncomputable def xaB (B:ℕ) (A:Finset ℕ):ℝ:=
  xaj B^(1/2:ℝ)*xay (xaa B \ A) (1/2)
theorem xkm {B:ℕ} {A S:Finset ℕ}
    (hA:A ⊆ S) (hS:S ⊆ xaa B) :
    xae (xaa B) (fun p => 1/(p:ℝ)) S*
        xar B (S \ A) =
      (xaB B A/(∏ p ∈ A,p:ℕ))*
        xae (xaa B \ A)
          (fun p => 1/(2*(p:ℝ)-1)) (S \ A):=by
  rw [xjk hA hS]
  have hR:S \ A ⊆ xaa B \ A:=sdiff_subset_sdiff hS subset_rfl
  have ht:=xhH (xaa B \ A) (S \ A)
    (fun p hp => xan B p (Finset.mem_sdiff.mp hp).1) hR
  unfold xar xaB
  calc
    _ = xaj B^(1/2:ℝ)/(∏ p ∈ A,p:ℕ)*
        (xae (xaa B \ A) (fun p => 1/(p:ℝ)) (S \ A)*
          (1/2:ℝ)^(S \ A).card):=by ring
    _ = _:=by rw [ht]; ring
theorem xkl {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B) (F:Finset ℕ → ℝ) :
    (∑ S ∈ (xaa B).powerset,if A ⊆ S then
      xae (xaa B) (fun p => 1/(p:ℝ)) S*
        xar B (S \ A)*F (S \ A) else 0) =
      xaB B A/(∏ p ∈ A,p:ℕ)*
        ∑ R ∈ (xaa B \ A).powerset,
          xae (xaa B \ A)
            (fun p => 1/(2*(p:ℝ)-1)) R*F R:=by
  rw [← sum_filter,mul_sum]
  apply sum_bij (fun S _ => S \ A)
  · intro S hS
    exact mem_powerset.mpr (sdiff_subset_sdiff
      (mem_powerset.mp (mem_filter.mp hS).1) subset_rfl)
  · intro S hS T hT he
    have hs:=sdiff_union_of_subset (mem_filter.mp hS).2
    have ht:=sdiff_union_of_subset (mem_filter.mp hT).2
    rw [he] at hs
    exact hs.symm.trans ht
  · intro R hR
    have hr:=mem_powerset.mp hR
    refine ⟨A ∪ R,mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset hA (hr.trans sdiff_subset)),subset_union_left⟩,?_⟩
    ext p
    have hp:p ∈ R → p ∉ A:=fun h => (Finset.mem_sdiff.mp (hr h)).2
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  · intro S hS
    rw [xkm (mem_filter.mp hS).2
      (mem_powerset.mp (mem_filter.mp hS).1)]
    ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xjX (Z:Finset ℕ) (hZ : ∀ p ∈ Z,p.Prime) :
    (∏ p ∈ Z,1/(2*(p:ℝ)-1)) =
      ((1/2:ℝ)^Z.card/(∏ p ∈ Z,p:ℕ))*
        ∏ p ∈ Z,(1-(1/2:ℝ)/p)⁻¹:=by
  have he (p:ℕ) (hp:p ∈ Z) :
      1/(2*(p:ℝ)-1) = ((1/2:ℝ)/(p:ℝ))*(1-(1/2:ℝ)/p)⁻¹:=by
    have hp0:(p:ℝ) ≠ 0:=by exact_mod_cast (hZ p hp).ne_zero
    field_simp [hp0]
  rw [prod_congr rfl he,prod_mul_distrib,prod_div_distrib,prod_const,Nat.cast_prod]
theorem xjY :
    ∀ᶠ B:ℕ in atTop,∀ Z:Finset ℕ,Z ⊆ xaa B →
      (∏ p ∈ Z,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) →
      (∏ p ∈ Z,1/(2*(p:ℝ)-1)) ≤
        Real.exp 1*((1/2:ℝ)^Z.card/(∏ p ∈ Z,p:ℕ)):=by
  filter_upwards [xdI] with B hB
  intro Z hZ hsize
  rw [xjX Z (fun p hp => xan B p (hZ hp))]
  have hnon:0 ≤ (1/2:ℝ)^Z.card/(∏ p ∈ Z,p:ℕ):=by positivity
  exact (mul_le_mul_of_nonneg_left (hB Z hZ hsize) hnon).trans_eq (mul_comm _ _)
theorem xjV {B L k:ℕ} {τ C:ℝ}
    (A Z:Finset ℕ) (hZ:Z ⊆ xaa B \ A)
    (hk:k ∈ Icc 1 L)
    (hprefix:Z ⊆ primePrefix B ((k:ℝ)/L) Z)
    {t:ℝ} (ht:0 ≤ t) :
    (∑ R ∈ (xaa B \ A).powerset,
      if Z ⊆ R ∧ xac B L τ C R then
        xae (xaa B \ A) (fun p => 1/(2*(p:ℝ)-1)) R else 0) ≤
      (∏ p ∈ Z,1/(2*(p:ℝ)-1))*
        Real.exp (t*((((k:ℝ)/L)/2+τ)*xab B-Z.card)+
          (Real.exp (-t)-1)*
            ∑ p ∈ ((xaa B \ A) \ Z) ∩
              primePrefix B ((k:ℝ)/L) (xaa B),1/(2*(p:ℝ)-1)):=by
  let P:=xaa B \ A
  let Q:=primePrefix B ((k:ℝ)/L) (xaa B)
  let q:=fun p:ℕ => 1/(2*(p:ℝ)-1)
  have hq : ∀ p ∈ P,0 ≤ q p ∧ q p ≤ 1:=by
    intro p hp
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (xan B p (Finset.mem_sdiff.mp hp).1).two_le
    exact ⟨div_nonneg (by norm_num) (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
  have hZQ:Z ⊆ Q:=hprefix.trans (xbY B _ (hZ.trans sdiff_subset))
  refine le_trans ?_ (xfJ P Z Q q hZ hZQ hq ht
    ((((k:ℝ)/L)/2+τ)*xab B))
  apply sum_le_sum
  intro R hR
  have hr:=mem_powerset.mp hR
  have hnon:=xbv hr hq
  split_ifs with hgood hcount
  · exact le_rfl
  · exfalso
    apply hcount
    refine ⟨hgood.1,?_⟩
    have he:R ∩ Q = primePrefix B ((k:ℝ)/L) R:=by
      dsimp [Q]
      rw [← xbN,inter_eq_left.mpr (hr.trans sdiff_subset)]
    rw [he]
    exact (hgood.2.1 k hk).2
  · exact hnon
  · exact le_rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
theorem xiu {g ℓ ω m τ ε δ r:ℝ}
    (hg:0 ≤ g) (hℓ:0 ≤ ℓ) (hτ:0 ≤ τ) (hε:0 ≤ ε)
    (hδ:0 < δ) (hδ1:δ ≤ 1/2) (hr:0 ≤ r) (hr1:r ≤ 1/2)
    (hω:g*r*ℓ ≤ ω) (hm:(g/2-ε)*ℓ ≤ m) :
    let t:=-Real.log (2*max δ (1/2-r))
    t*((g/2+τ)*ℓ-ω)+(Real.exp (-t)-1)*m ≤
      (-g*xbC (1/2-r)+g*δ+(-Real.log (2*δ))*τ+ε)*ℓ:=by
  let t:=-Real.log (2*max δ (1/2-r))
  obtain ⟨ht,htop,hrate⟩:=xee (u:=1/2-r) (by linarith)
    (by linarith) hδ hδ1
  change 0 ≤ t at ht
  change t ≤ -Real.log (2*δ) at htop
  change t*(1/2-r)+(Real.exp (-t)-1)/2 ≤ -xbC (1/2-r)+δ at hrate
  have he0:0 ≤ Real.exp (-t):=(Real.exp_pos _).le
  have he1:Real.exp (-t) ≤ 1:=by
    calc
      _ ≤ Real.exp 0:=Real.exp_le_exp.mpr (by linarith)
      _ = 1:=Real.exp_zero
  have hfirst:t*((g/2+τ)*ℓ-ω) ≤ t*(g*(1/2-r)*ℓ+τ*ℓ):=by
    apply mul_le_mul_of_nonneg_left _ ht
    nlinarith
  have hsecond:(Real.exp (-t)-1)*m ≤
      (Real.exp (-t)-1)*(g/2*ℓ)+ε*ℓ:=by
    have hh:=mul_le_mul_of_nonpos_left hm (sub_nonpos.mpr he1)
    have herr:=mul_nonneg (mul_nonneg he0 hε) hℓ
    nlinarith
  have hscale:=mul_le_mul_of_nonneg_right hrate (mul_nonneg hg hℓ)
  have hτbound:=mul_le_mul_of_nonneg_right htop (mul_nonneg hτ hℓ)
  change t*((g/2+τ)*ℓ-ω)+(Real.exp (-t)-1)*m ≤ _
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def xbQ (B:ℕ) (g:ℝ) (Z:Finset ℕ):ℝ:=
  min ((Z.card:ℝ)/(g*xab B)) (1/2)
theorem xfe
    (hM:PublishedInputs.xah)
    {L k:ℕ} (hk:k ∈ Icc 1 L) {τ δ ε:ℝ} (hτ:0 ≤ τ)
    (hδ:0 < δ) (hδ1:δ ≤ 1/2) (hε:0 < ε) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (A Z:Finset ℕ),
      A ⊆ xaa B → Z ⊆ xaa B \ A →
      (∏ p ∈ A,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) →
      (∏ p ∈ Z,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) →
      Z ⊆ primePrefix B ((k:ℝ)/L) Z →
      (∑ R ∈ (xaa B \ A).powerset,
        if Z ⊆ R ∧ xac B L τ C R then
          xae (xaa B \ A) (fun p => 1/(2*(p:ℝ)-1)) R else 0) ≤
        Real.exp 1*((1/2:ℝ)^Z.card/(∏ p ∈ Z,p:ℕ))*
          Real.exp ((-((k:ℝ)/L)*xbC
            (1/2-xbQ B ((k:ℝ)/L) Z)+((k:ℝ)/L)*δ+
              (-Real.log (2*δ))*τ+ε)*xab B):=by
  have hk1:1 ≤ k:=(mem_Icc.mp hk).1
  have hkL:k ≤ L:=(mem_Icc.mp hk).2
  have hL:0 < L:=by omega
  have hLr:(0:ℝ) < L:=by exact_mod_cast hL
  have hg:0 < (k:ℝ)/L:=div_pos (by exact_mod_cast (by omega:0 < k)) hLr
  have hg1:(k:ℝ)/L ≤ 1:=(div_le_one hLr).mpr (by exact_mod_cast hkL)
  filter_upwards [xjW hM (by norm_num:(0:ℝ) < 32/5) hg hg1 hε,
    xjY,xbq.eventually_gt_atTop 0] with B hmean hprod hℓ
  intro C A Z hA hZ hAsize hZsize hprefix
  have hZA:Disjoint A Z:=disjoint_left.mpr (fun p hpA hpZ => (Finset.mem_sdiff.mp (hZ hpZ)).2 hpA)
  have hAZ:A ∪ Z ⊆ xaa B:=union_subset hA (hZ.trans sdiff_subset)
  have hAZsize:(∏ p ∈ A ∪ Z,p:ℕ) ≤ Real.exp ((32/5:ℝ)*B):=by
    rw [prod_union hZA,Nat.cast_mul]
    calc
      _ ≤ Real.exp ((16/5:ℝ)*B)*Real.exp ((16/5:ℝ)*B):=
        mul_le_mul hAsize hZsize (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = _:=by rw [← Real.exp_add]; congr 1; ring
  have hm:=hmean (A ∪ Z) hAZ hAZsize
  have hs:(xaa B \ A) \ Z = xaa B \ (A ∪ Z):=by
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  let g:ℝ:=(k:ℝ)/L
  let r:=xbQ B g Z
  let m:=∑ p ∈ ((xaa B \ A) \ Z) ∩ primePrefix B g (xaa B),
    1/(2*(p:ℝ)-1)
  let t:=-Real.log (2*max δ (1/2-r))
  have hr:0 ≤ r:=le_min (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hg.le hℓ.le)) (by norm_num)
  have hr1:r ≤ 1/2:=min_le_right _ _
  have hω:g*r*xab B ≤ Z.card:=by
    have hh:r ≤ (Z.card:ℝ)/(g*xab B):=min_le_left _ _
    have hh':=(le_div_iff₀ (mul_pos hg hℓ)).mp hh
    nlinarith
  have hm' : (g/2-ε)*xab B ≤ m:=by
    have he:g/2-ε ≤ m/xab B:=by
      dsimp only [m,g]
      rw [hs]
      linarith [(abs_le.mp hm).1]
    exact (le_div_iff₀ hℓ).mp he
  have ht:0 ≤ t:=(xee (u:=1/2-r) (by linarith)
    (by linarith) hδ hδ1).1
  have hrate:=xiu hg.le hℓ.le hτ hε.le hδ hδ1 hr hr1 hω hm'
  have hprob:=xjV (τ:=τ) (C:=C) A Z hZ hk hprefix ht
  have hprod':=hprod Z (hZ.trans sdiff_subset) hZsize
  refine hprob.trans ?_
  exact mul_le_mul hprod' (Real.exp_le_exp.mpr hrate) (Real.exp_pos _).le
    (mul_nonneg (Real.exp_pos _).le (by positivity))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def xbp (B L:ℕ) (τ C:ℝ)
    (A:Finset ℕ) (F:Finset (Finset ℕ)):ℝ:=
  ∑ R ∈ (xaa B \ A).powerset,
    xae (xaa B \ A) (fun p => 1/(2*(p:ℝ)-1)) R *
      if xac B L τ C R then ((F.filter (fun Z => Z ⊆ R)).card:ℝ) else 0
theorem xfd (B L:ℕ) (τ C:ℝ)
    (A:Finset ℕ) (F:Finset (Finset ℕ)) :
    xbp B L τ C A F =
      ∑ Z ∈ F,∑ R ∈ (xaa B \ A).powerset,
        if Z ⊆ R ∧ xac B L τ C R then
          xae (xaa B \ A) (fun p => 1/(2*(p:ℝ)-1)) R else 0:=by
  unfold xbp
  rw [sum_comm]
  apply sum_congr rfl
  intro R _
  by_cases hR:xac B L τ C R
  · simp only [hR,ite_true,and_true,card_eq_sum_ones,Nat.cast_sum,sum_filter]
    rw [mul_sum]
    apply sum_congr rfl
    intro Z _
    by_cases hZ:Z ⊆ R <;> simp [hZ]
  · simp [hR]
noncomputable def xdc (B L k:ℕ) (τ C:ℝ)
    (A:Finset ℕ) (e j b d:ℕ) (W:ℝ):Finset (Finset ℕ):=
  (xbF B L τ C e j b d W).filter (fun Z =>
    Z ⊆ xaa B \ A ∧
    (∏ p ∈ Z,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) ∧
    Z ⊆ primePrefix B ((k:ℝ)/L) Z)
noncomputable def xaI (g Δ δ τ ε ℓ:ℝ) (d:ℕ):ℝ:=
  g*((1/2)*Real.binEntropy (2*min ((d:ℝ)/(g*ℓ)) (1/2))-1-xaD)+
    3*Δ+(1+g)*δ+(Real.log 2-Real.log (2*δ))*τ+2*ε
theorem xhR
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {L k:ℕ} (hk:k ∈ Icc 1 L) {g κ Δ δ τ ε:ℝ}
    (hkg:(k:ℝ)/L = g) (hg:0 < g) (hg1:g ≤ 1)
    (hκ:0 < κ) (hΔ:0 < Δ) (hgap:2*Δ < g)
    (hδ:0 < δ) (hδ1:δ ≤ 1/2) (hτ:0 ≤ τ) (hτ1:τ ≤ 1) (hε:0 < ε) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ (C:ℝ) (A:Finset ℕ) (e j b d:ℕ) (W:ℝ),
        A ⊆ xaa B → (∏ p ∈ A,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) →
        0 < e → 0 < b → 0 < j → j ≤ xad B → e.Coprime j →
        (e*b:ℕ) ≤ Real.exp (κ*B) → (j:ℝ) ≤ (B:ℝ)^2 →
        2*(j:ℝ) ≤ W → Real.exp ((B:ℝ)^(g-Δ))/4 ≤ W →
        xbp B L τ C A
          (xdc B L k τ C A e j b d W) ≤
          K/(j:ℝ)*Real.exp
            (xaI g Δ δ τ ε (xab B) d*xab B):=by
  obtain ⟨K,hK,hnumeric⟩:=xhZ hFord hM hk hkg hg hg1 hκ hΔ hgap hδ hδ1 hε
  refine ⟨Real.exp 1*K,by positivity,?_⟩
  filter_upwards [hnumeric,xfe hM hk hτ hδ hδ1 hε] with B hn hp
  intro C A e j b d W hA hAsize he hb hj hcut hej hsize hjB hW hWlarge
  let ℓ:=xab B
  let r:=min ((d:ℝ)/(g*ℓ)) (1/2)
  let E:=-g*xbC (1/2-r)+g*δ+(-Real.log (2*δ))*τ+ε
  let F:=xdc B L k τ C A e j b d W
  have hpoint (Z:Finset ℕ) (hZ:Z ∈ F) :
      (∑ R ∈ (xaa B \ A).powerset,
        if Z ⊆ R ∧ xac B L τ C R then
          xae (xaa B \ A) (fun p => 1/(2*(p:ℝ)-1)) R else 0) ≤
        (Real.exp 1*Real.exp (E*ℓ))*((1/2:ℝ)^d/(∏ p ∈ Z,p:ℕ)):=by
    obtain ⟨hZ,hsub,hprod,hpre⟩:=mem_filter.mp hZ
    have hd:=(xcj.mp hZ).2.1
    have hh:=hp C A Z hA hsub hAsize hprod hpre
    rw [hkg] at hh
    simp only [xbQ,hd] at hh
    convert! hh using 1; dsimp only [E,r,ℓ]; ring
  have hsub:F ⊆ xbF B L τ C e j b d W:=filter_subset _ _
  have hsum:xbp B L τ C A F ≤
      (Real.exp 1*Real.exp (E*ℓ))*
        ∑ Z ∈ xbF B L τ C e j b d W,
          (1/2:ℝ)^d/(∏ p ∈ Z,p:ℕ):=by
    rw [xfd]
    calc
      _ ≤ ∑ Z ∈ F,(Real.exp 1*Real.exp (E*ℓ))*((1/2:ℝ)^d/(∏ p ∈ Z,p:ℕ)):=
        sum_le_sum hpoint
      _ = (Real.exp 1*Real.exp (E*ℓ))*∑ Z ∈ F,(1/2:ℝ)^d/(∏ p ∈ Z,p:ℕ):=
        (mul_sum _ _ _).symm
      _ ≤ _:=mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)) (by positivity)
  have hnum:=hn τ C e j b d W hτ hτ1 he hb hj hcut hej hsize hjB hW hWlarge
  refine hsum.trans ((mul_le_mul_of_nonneg_left hnum (by positivity)).trans_eq ?_)
  have heq:E+xaR g Δ δ τ ε ℓ d =
      xaI g Δ δ τ ε ℓ d:=by
    have hh:=xeg r
    dsimp only [E,xaR,xaI,r] at *
    nlinarith
  calc
    _ = (Real.exp 1*K)/(j:ℝ)*
        Real.exp ((E+xaR g Δ δ τ ε ℓ d)*ℓ):=by
      have hexp:Real.exp ((E+xaR g Δ δ τ ε ℓ d)*ℓ) =
          Real.exp (E*ℓ)*Real.exp (xaR g Δ δ τ ε ℓ d*ℓ):=by
        rw [add_mul,Real.exp_add]
      rw [hexp]
      ring
    _ = _:=by rw [heq]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem xer {a:ℝ} (ha:0 < a) :
    ∀ᶠ B:ℕ in atTop,∀ (j:ℕ) (W:ℝ),(j:ℝ) ≤ (B:ℝ)^2 →
      Real.exp ((B:ℝ)^a)/4 ≤ W → 2*(j:ℝ) ≤ W:=by
  have ht:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2/a) 1 (by norm_num:(0:ℝ) < 1)).comp
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)
  have ht' : Tendsto (fun B:ℕ => 8*(B:ℝ)^2*Real.exp (-((B:ℝ)^a))) atTop (𝓝 0):=by
    have hh:=ht.const_mul 8
    norm_num only [mul_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with B hB
    have hB0:(0:ℝ) < B:=by exact_mod_cast hB
    dsimp
    rw [← Real.rpow_mul hB0.le,show a*(2/a) = 2 by field_simp]
    simp only [Real.rpow_two,neg_one_mul]
    ring
  filter_upwards [ht'.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1))] with B hsmall
  intro j W hj hW
  have hh:8*(B:ℝ)^2 ≤ Real.exp ((B:ℝ)^a):=by
    rw [Real.exp_neg,← div_eq_mul_inv] at hsmall
    exact (div_le_one (Real.exp_pos _)).mp hsmall
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def xbm (e b:ℕ):ℝ:=(b:ℝ)/(2*(e:ℝ))
noncomputable def xbI (B L k:ℕ) (τ C Δ:ℝ)
    (A:Finset ℕ) (e j b d:ℕ):Finset (Finset ℕ):=
  if (b:ℝ) ≤ Real.exp ((16/5:ℝ)*B) ∧
      Real.exp ((B:ℝ)^((k:ℝ)/L-Δ))/4 ≤ xbm e b then
    xdc B L k τ C A e j b d (xbm e b)
  else ∅
theorem xfi
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {L k:ℕ} (hk:k ∈ Icc 1 L) {g Δ δ τ ε:ℝ}
    (hkg:(k:ℝ)/L = g) (hg:0 < g) (hg1:g ≤ 1)
    (hΔ:0 < Δ) (hgap:2*Δ < g)
    (hδ:0 < δ) (hδ1:δ ≤ 1/2) (hτ:0 ≤ τ) (hτ1:τ ≤ 1) (hε:0 < ε) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ (C:ℝ) (A:Finset ℕ) (e j b d:ℕ),
        A ⊆ xaa B → (∏ p ∈ A,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) →
        0 < e → 0 < b → 0 < j → j ≤ xad B → e.Coprime j →
        (e:ℝ) ≤ Real.exp ((16/5:ℝ)*B) → (j:ℝ) ≤ (B:ℝ)^2 →
        xbp B L τ C A (xbI B L k τ C Δ A e j b d) ≤
          K/(j:ℝ)*Real.exp
            (xaI g Δ δ τ ε (xab B) d*xab B):=by
  obtain ⟨K,hK,hbound⟩:=xhR hFord hM hk hkg hg hg1
    (by norm_num:(0:ℝ) < 32/5) hΔ hgap hδ hδ1 hτ hτ1 hε
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,xer (by linarith:0 < g-Δ)] with B hB hwindow
  intro C A e j b d hA hAsize he hb hj hcut hej hesize hjB
  unfold xbI
  split_ifs with hactive
  · have hbsize:=hactive.1
    have hW:=hactive.2
    rw [hkg] at hW
    have hsize:(e*b:ℕ) ≤ Real.exp ((32/5:ℝ)*B):=by
      push_cast
      calc
        _ ≤ Real.exp ((16/5:ℝ)*B)*Real.exp ((16/5:ℝ)*B):=
          mul_le_mul hesize hbsize (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = _:=by rw [← Real.exp_add]; congr 1; ring
    exact hB C A e j b d (xbm e b) hA hAsize he hb hj hcut hej hsize hjB
      (hwindow j _ hjB hW) hW
  · simp only [xbp,filter_empty,card_empty,Nat.cast_zero,ite_self,mul_zero,sum_const_zero]
    exact mul_nonneg (div_nonneg hK.le (Nat.cast_nonneg _)) (Real.exp_pos _).le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xfb (P:Finset ℕ) (t:ℝ) :
    (∑ A ∈ P.powerset,Real.exp (-t*(A.card:ℝ))) = (1+Real.exp (-t))^P.card:=by
  have hh:=Finset.prod_add (s:=P) (f:=fun _ => Real.exp (-t)) (g:=fun _ => (1:ℝ))
  simp only [prod_const,one_pow,mul_one] at hh
  calc
    _ = ∑ A ∈ P.powerset,(Real.exp (-t))^A.card:=by
      apply sum_congr rfl
      intro A _
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ = _:=by rw [← hh]; simp [add_comm]
theorem xjG (P:Finset ℕ) {t:ℝ} (ht:0 ≤ t) (r:ℝ) :
    ((P.powerset.filter (fun A => (A.card:ℝ) ≤ r)).card:ℝ) ≤
      Real.exp (t*r)*(1+Real.exp (-t))^P.card:=by
  let I:=P.powerset.filter (fun A => (A.card:ℝ) ≤ r)
  have he:(I.card:ℝ)*Real.exp (-t*r) ≤ (1+Real.exp (-t))^P.card:=by
    calc
      _ = ∑ _A ∈ I,Real.exp (-t*r):=by simp
      _ ≤ ∑ A ∈ I,Real.exp (-t*(A.card:ℝ)):=by
        apply sum_le_sum
        intro A hA
        exact Real.exp_le_exp.mpr (by nlinarith [(mem_filter.mp hA).2])
      _ ≤ ∑ A ∈ P.powerset,Real.exp (-t*(A.card:ℝ)):=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ = _:=xfb P t
  have hm:=mul_le_mul_of_nonneg_left he (Real.exp_pos (t*r)).le
  have hc:Real.exp (t*r)*Real.exp (-t*r) = 1:=by
    rw [← Real.exp_add]
    simp
  rw [mul_left_comm (Real.exp (t*r)) (I.card:ℝ),hc,mul_one] at hm
  exact hm
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xjF (P:Finset ℕ) {θ m:ℝ}
    (hθ:0 < θ) (hθhalf:θ ≤ 1/2) (hcard:(P.card:ℝ) ≤ m) :
    ((P.powerset.filter (fun A => (A.card:ℝ) ≤ θ*m)).card:ℝ) ≤
      Real.exp (m*Real.binEntropy θ):=by
  have hθ1:θ < 1:=by linarith
  have h1θ:0 < 1-θ:=by linarith
  let t:=Real.log (1-θ)-Real.log θ
  have ht:0 ≤ t:=sub_nonneg.mpr (Real.log_le_log hθ (by linarith))
  have he:Real.exp (-t) = θ/(1-θ):=by
    dsimp [t]
    rw [neg_sub,Real.exp_sub,Real.exp_log hθ,Real.exp_log h1θ]
  have hb:1+Real.exp (-t) = (1-θ)⁻¹:=by rw [he]; field_simp; ring
  have hlog:Real.log (1+Real.exp (-t)) = -Real.log (1-θ):=by rw [hb,Real.log_inv]
  have hnon:0 ≤ Real.log (1+Real.exp (-t)):=
    Real.log_nonneg (by linarith [Real.exp_pos (-t)])
  have hp:(1+Real.exp (-t))^P.card =
      Real.exp ((P.card:ℝ)*Real.log (1+Real.exp (-t))):=by
    rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
  calc
    _ ≤ Real.exp (t*(θ*m))*(1+Real.exp (-t))^P.card:=xjG P ht _
    _ = Real.exp (t*(θ*m)+(P.card:ℝ)*Real.log (1+Real.exp (-t))):=by rw [hp,Real.exp_add]
    _ ≤ Real.exp (t*(θ*m)+m*Real.log (1+Real.exp (-t))):=
      Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hcard hnon])
    _ = _:=by
      rw [hlog]
      congr 1
      simp only [t,Real.binEntropy,Real.log_inv]
      ring
theorem xej (P:Finset ℕ) {τ ℓ:ℝ}
    (hτ:0 < τ) (hτsmall:τ ≤ 1/100) (_hℓ:0 ≤ ℓ)
    (hcard:(P.card:ℝ) ≤ (1/2+τ)*ℓ) :
    ((P.powerset.filter (fun A => (A.card:ℝ) ≤ 4*τ*ℓ)).card:ℝ) ≤
      Real.exp (((1/2+τ)*Real.binEntropy (4*τ/(1/2+τ)))*ℓ):=by
  have hd:0 < (1/2:ℝ)+τ:=by linarith
  have hθ:0 < 4*τ/((1/2:ℝ)+τ):=div_pos (by positivity) hd
  have hh:4*τ/((1/2:ℝ)+τ) ≤ 1/2:=(div_le_iff₀ hd).mpr (by linarith)
  have hb:=xjF P hθ hh hcard
  have he:4*τ/((1/2:ℝ)+τ)*(((1/2:ℝ)+τ)*ℓ) = 4*τ*ℓ:=by field_simp
  rw [he] at hb
  calc
    _ ≤ Real.exp (((1/2+τ)*ℓ)*Real.binEntropy (4*τ/(1/2+τ))):=hb
    _ = _:=by congr 1; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xax (B L k:ℕ) (τ C:ℝ)
    (A R:Finset ℕ):Finset (Finset ℕ):=
  (A ∪ R).powerset.filter (fun X => xac B L τ C X ∧
    X \ A ⊆ primePrefix B ((k:ℝ)/L) (X \ A))
theorem xeO {B L k:ℕ} {τ C:ℝ}
    {A R X:Finset ℕ} (hL:1 ≤ L) (hk:k ∈ Icc 1 L)
    (hA:xac B L τ C A)
    (hX:X ∈ xax B L k τ C A R) :
    (((A \ X) \ primePrefix B ((k:ℝ)/L) (A ∪ R)).card:ℝ) ≤
      4*τ*xab B:=by
  obtain ⟨hsub,hreg,hadd⟩:=mem_filter.mp hX
  have hsub':=mem_powerset.mp hsub
  let Q:=primePrefix B ((k:ℝ)/L) (A ∪ R)
  have hAQ:A ∩ Q = primePrefix B ((k:ℝ)/L) A:=by
    dsimp [Q]
    rw [← xbN,inter_eq_left.mpr subset_union_left]
  have hXQ:X ∩ Q = primePrefix B ((k:ℝ)/L) X:=by
    dsimp [Q]
    rw [← xbN,inter_eq_left.mpr hsub']
  have hcut:X \ A ⊆ Q:=hadd.trans (xbY B _ (sdiff_subset.trans hsub'))
  have he:=xiB A X Q hcut
  rw [hAQ,hXQ] at he
  have ha:=hA.total_upper hL
  have hx:=hreg.total_lower hL
  have hap:=(hA.1 k hk).1
  have hxp:=(hreg.1 k hk).2
  nlinarith
theorem xja {B L k:ℕ} {τ C:ℝ}
    (A R:Finset ℕ) (hL:1 ≤ L) (hk:k ∈ Icc 1 L)
    (hA:xac B L τ C A) :
    (xax B L k τ C A R).card ≤
      2^(primePrefix B ((k:ℝ)/L) (A ∪ R)).card *
        (((A \ primePrefix B ((k:ℝ)/L) (A ∪ R)).powerset).filter
          (fun U => (U.card:ℝ) ≤ 4*τ*xab B)).card:=by
  let Q:=primePrefix B ((k:ℝ)/L) (A ∪ R)
  let enc (X:Finset ℕ):=(X ∩ Q,(A \ X) \ Q)
  let target:=Q.powerset.product
    ((A \ Q).powerset.filter (fun U => (U.card:ℝ) ≤ 4*τ*xab B))
  have htarget (X:Finset ℕ) (hX:X ∈ xax B L k τ C A R) :
      enc X ∈ target:=by
    apply mem_product.mpr
    refine ⟨mem_powerset.mpr inter_subset_right,mem_filter.mpr ⟨?_,?_⟩⟩
    · exact mem_powerset.mpr (sdiff_subset_sdiff sdiff_subset subset_rfl)
    · exact xeO hL hk hA hX
  have hcut (X:Finset ℕ) (hX:X ∈ xax B L k τ C A R) :
      X \ A ⊆ Q:=by
    have h:=mem_filter.mp hX
    exact h.2.2.trans (xbY B _ (sdiff_subset.trans (mem_powerset.mp h.1)))
  have hinj:Set.InjOn enc (xax B L k τ C A R):=by
    intro X hX Y hY he
    have he₁:=congrArg Prod.fst he
    have he₂:=congrArg Prod.snd he
    change X ∩ Q = Y ∩ Q at he₁
    change (A \ X) \ Q = (A \ Y) \ Q at he₂
    ext p
    have h₁:=Finset.ext_iff.mp he₁ p
    have h₂:=Finset.ext_iff.mp he₂ p
    have hx:p ∈ X → p ∉ A → p ∈ Q:=fun hp ha => hcut X hX (Finset.mem_sdiff.mpr ⟨hp,ha⟩)
    have hy:p ∈ Y → p ∉ A → p ∈ Q:=fun hp ha => hcut Y hY (Finset.mem_sdiff.mpr ⟨hp,ha⟩)
    simp only [Finset.mem_inter,Finset.mem_sdiff] at h₁ h₂
    tauto
  have hc:=card_le_card_of_injOn enc htarget hinj
  simpa only [target,Finset.product_eq_sprod,card_product,card_powerset,Q] using hc
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xiC (A X Q:Finset ℕ) (hadd:X \ A ⊆ Q) :
    (((A \ X) ∩ Q).card:ℝ)-(X \ A).card = (A ∩ Q).card-(X ∩ Q).card:=by
  have he₁:(A ∩ Q) \ (X ∩ Q) = (A \ X) ∩ Q:=by
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have he₂:(X ∩ Q) \ (A ∩ Q) = X \ A:=by
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    constructor
    · tauto
    · intro h
      exact ⟨⟨h.1,hadd (Finset.mem_sdiff.mpr h)⟩,by tauto⟩
  have h₁:=card_sdiff_add_card_inter (A ∩ Q) (X ∩ Q)
  have h₂:=card_sdiff_add_card_inter (X ∩ Q) (A ∩ Q)
  rw [he₁] at h₁
  rw [he₂,inter_comm (X ∩ Q)] at h₂
  have hc₁:(((A \ X) ∩ Q).card:ℝ)+((A ∩ Q) ∩ (X ∩ Q)).card = (A ∩ Q).card:=by exact_mod_cast h₁
  have hc₂:((X \ A).card:ℝ)+((A ∩ Q) ∩ (X ∩ Q)).card = (X ∩ Q).card:=by exact_mod_cast h₂
  linarith
theorem xje {B L k:ℕ} {τ C:ℝ} {A U X:Finset ℕ}
    (hk:k ∈ Icc 1 L) (hA:xac B L τ C A)
    (hX:X ∈ xax B L k τ C A U) :
    |(((A \ X) ∩ primePrefix B ((k:ℝ)/L) (A ∪ U)).card:ℝ)-
      (X \ A).card| ≤ 2*τ*xab B:=by
  obtain ⟨hsub,hreg,hadd⟩:=mem_filter.mp hX
  have hsub':=mem_powerset.mp hsub
  let Q:=primePrefix B ((k:ℝ)/L) (A ∪ U)
  have hAQ:A ∩ Q = primePrefix B ((k:ℝ)/L) A:=by
    dsimp [Q]
    rw [← xbN,inter_eq_left.mpr subset_union_left]
  have hXQ:X ∩ Q = primePrefix B ((k:ℝ)/L) X:=by
    dsimp [Q]
    rw [← xbN,inter_eq_left.mpr hsub']
  have hcut:X \ A ⊆ Q:=hadd.trans (xbY B _ (sdiff_subset.trans hsub'))
  have he:=xiC A X Q hcut
  rw [hAQ,hXQ] at he
  have ha:=hA.1 k hk
  have hx:=hreg.1 k hk
  apply abs_le.mpr
  constructor <;> linarith [ha.1,ha.2,hx.1,hx.2]
theorem xjd {B L k:ℕ} {τ C:ℝ} {A U X:Finset ℕ}
    (hk:k ∈ Icc 1 L) (hτ:0 ≤ τ) (hℓ:0 < xab B)
    (hA:xac B L τ C A) (hU:xac B L τ C U)
    (hX:X ∈ xax B L k τ C A U) :
    |(((A \ X) ∩ primePrefix B ((k:ℝ)/L) (A ∪ U)).card:ℝ)/xab B-
      ((k:ℝ)/L)*xbQ B ((k:ℝ)/L) (X \ A)| ≤ 3*τ:=by
  let g:ℝ:=(k:ℝ)/L
  let Z:=X \ A
  let q:ℝ:=(((A \ X) ∩ primePrefix B g (A ∪ U)).card:ℝ)
  have hkpos:0 < k:=by have:=(mem_Icc.mp hk).1; omega
  have hLpos:0 < L:=by have:=(mem_Icc.mp hk).2; omega
  have hg:0 < g:=div_pos (by exact_mod_cast hkpos) (by exact_mod_cast hLpos)
  have hpre:=xje hk hA hX
  have h₁ : |q/xab B-(Z.card:ℝ)/xab B| ≤ 2*τ:=by
    rw [← sub_div,abs_div,abs_of_pos hℓ]
    exact (div_le_iff₀ hℓ).mpr (by simpa [q,Z,g] using hpre)
  have hZU:Z ⊆ U:=by
    intro p hp
    have hx:=(mem_powerset.mp (mem_filter.mp hX).1) (Finset.mem_sdiff.mp hp).1
    exact (mem_union.mp hx).resolve_left (Finset.mem_sdiff.mp hp).2
  have hZpre:=(mem_filter.mp hX).2.2
  have hZprefix:Z ⊆ primePrefix B g U:=hZpre.trans (xbY B g hZU)
  have hcount:(Z.card:ℝ) ≤ (g/2+τ)*xab B:=by
    exact (show (Z.card:ℝ) ≤ (primePrefix B g U).card by exact_mod_cast card_le_card hZprefix).trans
      (hU.1 k hk).2
  have hcount' : (Z.card:ℝ)/xab B ≤ g/2+τ:=(div_le_iff₀ hℓ).mpr hcount
  have h₂ : |(Z.card:ℝ)/xab B-g*xbQ B g Z| ≤ τ:=by
    unfold xbQ
    by_cases hs:(Z.card:ℝ)/(g*xab B) ≤ 1/2
    · rw [min_eq_left hs]
      have he:g*((Z.card:ℝ)/(g*xab B)) = (Z.card:ℝ)/xab B:=by
        field_simp
      rw [he,sub_self,abs_zero]
      exact hτ
    · rw [min_eq_right (le_of_not_ge hs)]
      have hlo:g/2 ≤ (Z.card:ℝ)/xab B:=by
        have hh:=(le_div_iff₀ (mul_pos hg hℓ)).mp (le_of_not_ge hs)
        exact (le_div_iff₀ hℓ).mpr (by nlinarith)
      apply abs_le.mpr
      constructor <;> linarith
  have htri:=abs_sub_le (q/xab B) ((Z.card:ℝ)/xab B)
    (g*xbQ B g Z)
  exact htri.trans (by linarith)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xjI (P:Finset ℕ) (k:ℕ) (t:ℝ) :
    ((P.powerset.filter (fun A => A.card = k)).card:ℝ) ≤
      Real.exp (t*k)*(1+Real.exp (-t))^P.card:=by
  let I:=P.powerset.filter (fun A => A.card = k)
  have he:(I.card:ℝ)*Real.exp (-t*k) ≤ (1+Real.exp (-t))^P.card:=by
    calc
      _ = ∑ _A ∈ I,Real.exp (-t*k):=by simp
      _ = ∑ A ∈ I,Real.exp (-t*(A.card:ℝ)):=by
        apply sum_congr rfl
        intro A hA
        rw [(mem_filter.mp hA).2]
      _ ≤ ∑ A ∈ P.powerset,Real.exp (-t*(A.card:ℝ)):=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ = _:=xfb P t
  have hm:=mul_le_mul_of_nonneg_left he (Real.exp_pos (t*k)).le
  have hc:Real.exp (t*k)*Real.exp (-t*k) = 1:=by
    rw [← Real.exp_add]
    simp
  rw [mul_left_comm (Real.exp (t*k)) (I.card:ℝ),hc,mul_one] at hm
  exact hm
theorem xjH (P:Finset ℕ) {k:ℕ} (hk:k ≤ P.card) :
    ((P.powerset.filter (fun A => A.card = k)).card:ℝ) ≤
      Real.exp ((P.card:ℝ)*Real.binEntropy ((k:ℝ)/P.card)):=by
  by_cases hk0:k = 0
  · subst k
    have hf:P.powerset.filter (fun A => A.card = 0) = {∅}:=by
      ext A
      simp only [mem_filter,mem_powerset,card_eq_zero,mem_singleton]
      exact ⟨fun h => h.2,fun h => ⟨by rw [h]; exact empty_subset _,h⟩⟩
    rw [hf]
    simp
  by_cases hkn:k = P.card
  · subst k
    have hf:P.powerset.filter (fun A => A.card = P.card) = {P}:=by
      ext A
      simp only [mem_filter,mem_powerset,mem_singleton]
      exact ⟨fun h => eq_of_subset_of_card_le h.1 h.2.ge,fun h => by subst A; simp⟩
    have hn:(P.card:ℝ) ≠ 0:=by exact_mod_cast hk0
    simp [hf,hn]
  have hn:0 < P.card:=lt_of_lt_of_le (Nat.pos_of_ne_zero hk0) hk
  have hnr:(0:ℝ) < P.card:=by exact_mod_cast hn
  have hkr:(0:ℝ) < k:=by exact_mod_cast Nat.pos_of_ne_zero hk0
  have hlt:(k:ℝ) < P.card:=by exact_mod_cast lt_of_le_of_ne hk hkn
  let θ:ℝ:=(k:ℝ)/P.card
  have hθ:0 < θ:=div_pos hkr hnr
  have hθ1:θ < 1:=(div_lt_one hnr).mpr hlt
  let t:=Real.log (1-θ)-Real.log θ
  have he:Real.exp (-t) = θ/(1-θ):=by
    dsimp [t]
    rw [neg_sub,Real.exp_sub,Real.exp_log hθ,Real.exp_log (by linarith)]
  have hb:1+Real.exp (-t) = (1-θ)⁻¹:=by
    rw [he]
    field_simp [ne_of_gt (show 0 < 1-θ by linarith)]
    ring
  have hlog:Real.log (1+Real.exp (-t)) = -Real.log (1-θ):=by rw [hb,Real.log_inv]
  have hp:(1+Real.exp (-t))^P.card =
      Real.exp ((P.card:ℝ)*Real.log (1+Real.exp (-t))):=by
    rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
  refine (xjI P k t).trans_eq ?_
  rw [hp,← Real.exp_add,hlog]
  congr 1
  have hθn:θ*(P.card:ℝ) = k:=div_mul_cancel₀ _ hnr.ne'
  change _ = (P.card:ℝ)*Real.binEntropy θ
  simp only [Real.binEntropy,Real.log_inv,t]
  rw [← hθn]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Set
theorem xhn {g ε:ℝ} (hg:0 < g) (hε:0 < ε) :
    ∃ τ₀:ℝ,0 < τ₀ ∧ ∀ (τ x y r:ℝ),0 ≤ τ → τ ≤ τ₀ →
      0 ≤ r → r ≤ 1/2 → |x-g/2| ≤ τ → |y-g*r| ≤ 3*τ →
      x*Real.binEntropy (y/x) ≤ (g/2)*Real.binEntropy (2*r)+ε:=by
  let D:Set (ℝ × ℝ):=(Icc (g/4) (2*g)) ×ˢ (Icc (-g) (2*g))
  let F:ℝ × ℝ → ℝ:=fun z => z.1*Real.binEntropy (z.2/z.1)
  have hcont:ContinuousOn F D:=by
    intro z hz
    have hzne:z.1 ≠ 0:=ne_of_gt (lt_of_lt_of_le (by linarith:0 < g/4) hz.1.1)
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_fst
    apply Real.binEntropy_continuous.continuousAt.comp
    exact continuousAt_snd.div continuousAt_fst hzne
  have hu:=(isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont
  obtain ⟨δ,hδ,hclose⟩:=Metric.uniformContinuousOn_iff.mp hu ε hε
  let τ₀:=min (g/4) (δ/4)
  have hτ₀:0 < τ₀:=lt_min (by positivity) (by positivity)
  refine ⟨τ₀,hτ₀,?_⟩
  intro τ x y r hτ hτsmall hr hr1 hx hy
  have hτg:τ ≤ g/4:=hτsmall.trans (min_le_left _ _)
  have hτδ:τ ≤ δ/4:=hτsmall.trans (min_le_right _ _)
  have hx':=abs_le.mp hx
  have hy':=abs_le.mp hy
  have hz:(x,y) ∈ D:=by
    change (g/4 ≤ x ∧ x ≤ 2*g) ∧ (-g ≤ y ∧ y ≤ 2*g)
    constructor
    · constructor <;> linarith
    · constructor <;> nlinarith
  have hw:(g/2,g*r) ∈ D:=by
    change (g/4 ≤ g/2 ∧ g/2 ≤ 2*g) ∧ (-g ≤ g*r ∧ g*r ≤ 2*g)
    constructor
    · constructor <;> linarith
    · constructor <;> nlinarith
  have hd:dist (x,y) (g/2,g*r) < δ:=by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_lt (by linarith) (by linarith)
  have he:=hclose (x,y) hz (g/2,g*r) hw hd
  have hratio:g*r/(g/2) = 2*r:=by field_simp
  change |x*Real.binEntropy (y/x)-(g/2)*Real.binEntropy (g*r/(g/2))| < ε at he
  rw [hratio] at he
  linarith [(abs_lt.mp he).2]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xck (P:Finset ℕ) (ℓ g r τ:ℝ):Finset (Finset ℕ):=
  P.powerset.filter (fun A => |(A.card:ℝ)/ℓ-g*r| ≤ 3*τ)
theorem xfa {g ε:ℝ} (hg:0 < g) (hε:0 < ε) :
    ∃ τ₀:ℝ,0 < τ₀ ∧ ∀ (P:Finset ℕ) (ℓ r τ:ℝ),
      0 < ℓ → 0 ≤ τ → τ ≤ τ₀ → 0 ≤ r → r ≤ 1/2 →
      |(P.card:ℝ)/ℓ-g/2| ≤ τ →
      ((xck P ℓ g r τ).card:ℝ) ≤
        ((P.card:ℝ)+1)*Real.exp (((g/2)*Real.binEntropy (2*r)+ε)*ℓ):=by
  obtain ⟨τ₁,hτ₁,hstab⟩:=xhn hg hε
  let τ₀:=min τ₁ (g/4)
  refine ⟨τ₀,lt_min hτ₁ (by positivity),?_⟩
  intro P ℓ r τ hℓ hτ hτsmall hr hr1 hP
  have hτ₁' : τ ≤ τ₁:=hτsmall.trans (min_le_left _ _)
  have hτg:τ ≤ g/4:=hτsmall.trans (min_le_right _ _)
  have hPpos:(0:ℝ) < P.card:=by
    have ha:=(abs_le.mp hP).1
    have hx:0 < (P.card:ℝ)/ℓ:=by linarith
    exact ((div_pos_iff.mp hx).resolve_right (by intro h; linarith)).1
  have hbound (k:ℕ) (hk:k ≤ P.card) (hwin : |(k:ℝ)/ℓ-g*r| ≤ 3*τ) :
      ((P.powerset.filter (fun A => A.card = k)).card:ℝ) ≤
        Real.exp (((g/2)*Real.binEntropy (2*r)+ε)*ℓ):=by
    have he:=hstab τ ((P.card:ℝ)/ℓ) ((k:ℝ)/ℓ) r hτ hτ₁' hr hr1 hP hwin
    have hd:((k:ℝ)/ℓ)/((P.card:ℝ)/ℓ) = (k:ℝ)/P.card:=by
      field_simp
    rw [hd] at he
    have hm:=mul_le_mul_of_nonneg_right he hℓ.le
    have hn:(P.card:ℝ)/ℓ*Real.binEntropy ((k:ℝ)/P.card)*ℓ =
        (P.card:ℝ)*Real.binEntropy ((k:ℝ)/P.card):=by field_simp
    rw [hn] at hm
    exact (xjH P hk).trans (Real.exp_le_exp.mpr hm)
  let F:=xck P ℓ g r τ
  have hcard:F.card = ∑ k ∈ range (P.card+1),(F.filter (fun A => A.card = k)).card:=by
    apply card_eq_sum_card_fiberwise
    intro A hA
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp (mem_filter.mp hA).1)))
  rw [hcard,Nat.cast_sum]
  calc
    _ ≤ ∑ _k ∈ range (P.card+1),Real.exp (((g/2)*Real.binEntropy (2*r)+ε)*ℓ):=by
      apply sum_le_sum
      intro k hk
      by_cases hwin : |(k:ℝ)/ℓ-g*r| ≤ 3*τ
      · have hsub:F.filter (fun A => A.card = k) ⊆ P.powerset.filter (fun A => A.card = k):=by
          intro A hA
          exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hA).1).1,(mem_filter.mp hA).2⟩
        exact (show ((F.filter (fun A => A.card = k)).card:ℝ) ≤
          (P.powerset.filter (fun A => A.card = k)).card by exact_mod_cast card_le_card hsub).trans
            (hbound k (Nat.le_of_lt_succ (mem_range.mp hk)) hwin)
      · have hf:F.filter (fun A => A.card = k) = ∅:=by
          apply eq_empty_iff_forall_notMem.mpr
          intro A hA
          have ha:=mem_filter.mp hA
          have hw:=(mem_filter.mp ha.1).2
          rw [ha.2] at hw
          exact hwin hw
        rw [hf,card_empty,Nat.cast_zero]
        exact (Real.exp_pos _).le
    _ = _:=by simp [Nat.cast_add,Nat.cast_one]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical Filter
open scoped Topology
noncomputable def xaQ (τ:ℝ):ℝ:=
  (1/2+τ)*Real.binEntropy (4*τ/(1/2+τ))
theorem xeh {τ:ℝ} (hτ:0 ≤ τ) (hsmall:τ ≤ 1/100) :
    0 ≤ xaQ τ:=by
  have hd:0 < (1/2:ℝ)+τ:=by linarith
  apply mul_nonneg (by linarith) (Real.binEntropy_nonneg (div_nonneg (by linarith) hd.le) ?_)
  exact (div_le_one hd).mpr (by linarith)
theorem xei :
    Tendsto xaQ (𝓝 0) (𝓝 0):=by
  have hc:ContinuousAt xaQ 0:=by
    unfold xaQ
    apply ContinuousAt.mul (by fun_prop)
    apply Real.binEntropy_continuous.continuousAt.comp
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    norm_num
  simpa [xaQ] using hc.tendsto
theorem xeN {B L k:ℕ} {τ C:ℝ}
    (A R:Finset ℕ) (hL:1 ≤ L) (hk:k ∈ Icc 1 L)
    (hτ:0 < τ) (hτsmall:τ ≤ 1/100) (hℓ:0 ≤ xab B)
    (hA:xac B L τ C A) (hR:xac B L τ C R) :
    ((xax B L k τ C A R).card:ℝ) ≤
      Real.exp (((((k:ℝ)/L+2*τ)*Real.log 2)+xaQ τ)*xab B):=by
  let Q:=primePrefix B ((k:ℝ)/L) (A ∪ R)
  have hQA:A ∩ Q = primePrefix B ((k:ℝ)/L) A:=by
    dsimp [Q]
    rw [← xbN,inter_eq_left.mpr subset_union_left]
  have hQR:R ∩ Q = primePrefix B ((k:ℝ)/L) R:=by
    dsimp [Q]
    rw [← xbN,inter_eq_left.mpr subset_union_right]
  have he:Q = (A ∩ Q) ∪ (R ∩ Q):=by
    have hsub:Q ⊆ A ∪ R:=by
      dsimp [Q,primePrefix]
      split_ifs
      · exact filter_subset _ _
      · exact subset_rfl
    rw [← union_inter_distrib_right,inter_eq_right.mpr hsub]
  have hQ:(Q.card:ℝ) ≤ ((k:ℝ)/L+2*τ)*xab B:=by
    have hh:(Q.card:ℝ) ≤ ((A ∩ Q).card:ℝ)+(R ∩ Q).card:=by
      have hc:((A ∩ Q ∪ R ∩ Q).card:ℝ) ≤ (A ∩ Q).card+(R ∩ Q).card:=by
        exact_mod_cast card_union_le (A ∩ Q) (R ∩ Q)
      rwa [← he] at hc
    rw [hQA,hQR] at hh
    have ha:=(hA.1 k hk).2
    have hr:=(hR.1 k hk).2
    nlinarith
  have hcount:((xax B L k τ C A R).card:ℝ) ≤
      (2:ℝ)^Q.card*
        (((A \ Q).powerset.filter (fun U => (U.card:ℝ) ≤ 4*τ*xab B)).card:ℝ):=by
    exact_mod_cast xja A R hL hk hA
  have hregion:((A \ Q).card:ℝ) ≤ (1/2+τ)*xab B:=
    (show ((A \ Q).card:ℝ) ≤ A.card by
      exact_mod_cast card_le_card (show A \ Q ⊆ A from sdiff_subset)).trans (hA.total_upper hL)
  have homit:=xej (A \ Q) hτ hτsmall hℓ hregion
  have hp:(2:ℝ)^Q.card ≤ Real.exp ((((k:ℝ)/L+2*τ)*xab B)*Real.log 2):=by
    calc
      _ = Real.exp ((Q.card:ℝ)*Real.log 2):=by
        rw [Real.exp_nat_mul,Real.exp_log (by norm_num:(0:ℝ) < 2)]
      _ ≤ _:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hQ (Real.log_nonneg (by norm_num)))
  refine hcount.trans ((mul_le_mul hp homit (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  dsimp [xaQ]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xau (B L k:ℕ) (τ:ℝ) (A:Finset ℕ) (d:ℕ):Finset (Finset ℕ):=
  let Q:=primePrefix B ((k:ℝ)/L) A
  let r:=min ((d:ℝ)/(((k:ℝ)/L)*xab B)) (1/2)
  A.powerset.filter (fun O =>
    |((O ∩ Q).card:ℝ)/xab B-((k:ℝ)/L)*r| ≤ 3*τ ∧
      ((O \ Q).card:ℝ) ≤ 4*τ*xab B)
theorem xcU {B L k:ℕ} {τ C:ℝ} {A U X:Finset ℕ}
    (hk:k ∈ Icc 1 L) (hτ:0 ≤ τ) (hℓ:0 < xab B)
    (hA:xac B L τ C A) (hU:xac B L τ C U)
    (hX:X ∈ xax B L k τ C A U) :
    A \ X ∈ xau B L k τ A (X \ A).card:=by
  let Q:=primePrefix B ((k:ℝ)/L) (A ∪ U)
  let P:=primePrefix B ((k:ℝ)/L) A
  have hi:(A \ X) ∩ Q = (A \ X) ∩ P:=by
    dsimp only [Q,P]
    rw [← xbN,← xbN,
      inter_eq_left.mpr (sdiff_subset.trans subset_union_left),inter_eq_left.mpr sdiff_subset]
  have hs:(A \ X) \ Q = (A \ X) \ P:=by
    ext p
    have hh:=Finset.ext_iff.mp hi p
    simp only [Finset.mem_inter,Finset.mem_sdiff] at *
    tauto
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr sdiff_subset,?_,?_⟩
  · have hh:=xjd hk hτ hℓ hA hU hX
    change |(((A \ X) ∩ Q).card:ℝ)/xab B-
      ((k:ℝ)/L)*xbQ B ((k:ℝ)/L) (X \ A)| ≤ 3*τ at hh
    rw [hi] at hh
    exact hh
  · have hh:=xeO
      ((mem_Icc.mp hk).1.trans (mem_Icc.mp hk).2) hk hA hX
    change (((A \ X) \ Q).card:ℝ) ≤ _ at hh
    rw [hs] at hh
    exact hh
theorem xiA (B L k:ℕ) (τ:ℝ) (A:Finset ℕ) (d:ℕ) :
    (xau B L k τ A d).card ≤
      (xck (primePrefix B ((k:ℝ)/L) A) (xab B) ((k:ℝ)/L)
        (min ((d:ℝ)/(((k:ℝ)/L)*xab B)) (1/2)) τ).card *
      (((A \ primePrefix B ((k:ℝ)/L) A).powerset).filter
        (fun O => (O.card:ℝ) ≤ 4*τ*xab B)).card:=by
  let Q:=primePrefix B ((k:ℝ)/L) A
  let r:=min ((d:ℝ)/(((k:ℝ)/L)*xab B)) (1/2)
  let target:=(xck Q (xab B) ((k:ℝ)/L) r τ).product
    (((A \ Q).powerset).filter (fun O => (O.card:ℝ) ≤ 4*τ*xab B))
  let enc:=fun O:Finset ℕ => (O ∩ Q,O \ Q)
  have hmap (O:Finset ℕ) (hO:O ∈ xau B L k τ A d):enc O ∈ target:=by
    obtain ⟨hO,hpre,hhigh⟩:=mem_filter.mp hO
    have hOA:=mem_powerset.mp hO
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,hpre⟩,
      mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff hOA subset_rfl),hhigh⟩⟩
  have hinj:Set.InjOn enc (xau B L k τ A d):=by
    intro O _ R _ he
    have h₁:=congrArg Prod.fst he
    have h₂:=congrArg Prod.snd he
    change O ∩ Q = R ∩ Q at h₁
    change O \ Q = R \ Q at h₂
    ext p
    have h₁:=Finset.ext_iff.mp h₁ p
    have h₂:=Finset.ext_iff.mp h₂ p
    simp only [Finset.mem_inter,Finset.mem_sdiff] at *
    tauto
  have hc:=card_le_card_of_injOn enc hmap hinj
  simpa only [target,Finset.product_eq_sprod,card_product,Q,r] using hc
theorem xeF {L k:ℕ} (hk:k ∈ Icc 1 L) {ε:ℝ} (hε:0 < ε) :
    ∃ τ₀:ℝ,0 < τ₀ ∧ ∀ (τ:ℝ),0 < τ → τ ≤ τ₀ →
      ∀ (B:ℕ) (C:ℝ) (A:Finset ℕ) (d:ℕ),0 < xab B →
        xac B L τ C A →
        ((xau B L k τ A d).card:ℝ) ≤
          ((A.card:ℝ)+1)*Real.exp
            (((((k:ℝ)/L)/2)*Real.binEntropy
              (2*min ((d:ℝ)/(((k:ℝ)/L)*xab B)) (1/2))+
                ε+xaQ τ)*xab B):=by
  have hL:1 ≤ L:=(mem_Icc.mp hk).1.trans (mem_Icc.mp hk).2
  have hg:0 < (k:ℝ)/L:=div_pos
    (by exact_mod_cast (by have:=(mem_Icc.mp hk).1; omega:0 < k))
    (by exact_mod_cast (by omega:0 < L))
  obtain ⟨τ₁,hτ₁,hwin⟩:=xfa hg hε
  refine ⟨min τ₁ (1/100),lt_min hτ₁ (by norm_num),?_⟩
  intro τ hτ hτsmall B C A d hℓ hA
  have hτ₁' : τ ≤ τ₁:=hτsmall.trans (min_le_left _ _)
  have hsmall:τ ≤ 1/100:=hτsmall.trans (min_le_right _ _)
  let Q:=primePrefix B ((k:ℝ)/L) A
  let r:=min ((d:ℝ)/(((k:ℝ)/L)*xab B)) (1/2)
  have hr:0 ≤ r:=le_min (div_nonneg (Nat.cast_nonneg _) (mul_pos hg hℓ).le) (by norm_num)
  have hr1:r ≤ 1/2:=min_le_right _ _
  have hP : |(Q.card:ℝ)/xab B-((k:ℝ)/L)/2| ≤ τ:=by
    have hlo:=(le_div_iff₀ hℓ).mpr (hA.1 k hk).1
    have hup:=(div_le_iff₀ hℓ).mpr (hA.1 k hk).2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hpre:=hwin Q (xab B) r τ hℓ hτ.le hτ₁' hr hr1 hP
  have hregion:((A \ Q).card:ℝ) ≤ (1/2+τ)*xab B:=
    (show ((A \ Q).card:ℝ) ≤ A.card by exact_mod_cast card_le_card sdiff_subset).trans (hA.total_upper hL)
  have hhigh:=xej (A \ Q) hτ hsmall hℓ.le hregion
  have hc:((xau B L k τ A d).card:ℝ) ≤
      (xck Q (xab B) ((k:ℝ)/L) r τ).card*
        (((A \ Q).powerset.filter (fun O => (O.card:ℝ) ≤ 4*τ*xab B)).card:ℝ):=by
    exact_mod_cast xiA B L k τ A d
  have hQsub:Q ⊆ A:=by
    dsimp only [Q,primePrefix]
    split_ifs
    · exact filter_subset _ _
    · exact subset_rfl
  have hcA:(Q.card:ℝ)+1 ≤ (A.card:ℝ)+1:=by
    have hh:(Q.card:ℝ) ≤ A.card:=by exact_mod_cast card_le_card hQsub
    linarith
  have hpre':=hpre.trans (mul_le_mul_of_nonneg_right hcA (Real.exp_pos _).le)
  refine hc.trans ((mul_le_mul hpre' hhigh (Nat.cast_nonneg _)
    (mul_nonneg (by positivity) (Real.exp_pos _).le)).trans_eq ?_)
  rw [mul_assoc,← Real.exp_add]
  congr 2
  dsimp [xaQ,r]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xbh (B L k:ℕ) (R:Finset ℕ) (d:ℕ):Finset (Finset ℕ):=
  (primePrefix B ((k:ℝ)/L) R).powerset.filter (fun Y => Y.card = d)
theorem xeM {L k:ℕ} (hk:k ∈ Icc 1 L)
    {ε:ℝ} (hε:0 < ε) :
    ∃ τ₀:ℝ,0 < τ₀ ∧ ∀ (τ:ℝ),0 ≤ τ → τ ≤ τ₀ →
      ∀ (B:ℕ) (C:ℝ) (R:Finset ℕ) (d:ℕ),0 < xab B →
        xac B L τ C R →
        ((xbh B L k R d).card:ℝ) ≤
          ((R.card:ℝ)+1)*Real.exp
            (((((k:ℝ)/L)/2)*Real.binEntropy
              (2*min ((d:ℝ)/(((k:ℝ)/L)*xab B)) (1/2))+ε)*xab B):=by
  have hg:0 < (k:ℝ)/L:=div_pos
    (by exact_mod_cast (by have:=(mem_Icc.mp hk).1; omega:0 < k))
    (by exact_mod_cast (by have:=(mem_Icc.mp hk).1; have:=(mem_Icc.mp hk).2; omega:0 < L))
  obtain ⟨τ₀,hτ₀,hwin⟩:=xfa hg hε
  refine ⟨τ₀,hτ₀,?_⟩
  intro τ hτ hτsmall B C R d hℓ hR
  let g:=(k:ℝ)/L
  let Q:=primePrefix B g R
  let r:=min ((d:ℝ)/(g*xab B)) (1/2)
  have hQsub:Q ⊆ R:=by
    dsimp only [Q,primePrefix]
    split_ifs
    · exact filter_subset _ _
    · exact subset_rfl
  have hQcard:=hR.1 k hk
  have hQnorm : |(Q.card:ℝ)/xab B-g/2| ≤ τ:=by
    have hl:=(le_div_iff₀ hℓ).mpr hQcard.1
    have hu:=(div_le_iff₀ hℓ).mpr hQcard.2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hr:0 ≤ r:=le_min (div_nonneg (Nat.cast_nonneg _) (mul_pos hg hℓ).le) (by norm_num)
  have hr1:r ≤ 1/2:=min_le_right _ _
  have hwindow:xbh B L k R d ⊆ xck Q (xab B) g r τ:=by
    intro Y hY
    obtain ⟨hY,hcard⟩:=mem_filter.mp hY
    have hsub:Y ⊆ Q:=mem_powerset.mp hY
    apply mem_filter.mpr
    refine ⟨hY,?_⟩
    rw [hcard]
    have hdc:(d:ℝ) ≤ Q.card:=by exact_mod_cast (hcard ▸ card_le_card hsub)
    have hdu:(d:ℝ) ≤ (g/2+τ)*xab B:=hdc.trans hQcard.2
    by_cases hd:(d:ℝ)/(g*xab B) ≤ 1/2
    · dsimp only [r]
      rw [min_eq_left hd]
      have he:(d:ℝ)/xab B-g*((d:ℝ)/(g*xab B)) = 0:=by
        field_simp [show g ≠ 0 from hg.ne',hℓ.ne']
        ring
      rw [he,abs_zero]
      linarith
    · dsimp only [r]
      rw [min_eq_right (le_of_not_ge hd)]
      have hlow:=(le_div_iff₀ (mul_pos hg hℓ)).mp (le_of_not_ge hd)
      have hhigh:=(div_le_iff₀ hℓ).mpr hdu
      rw [abs_of_nonneg (by
        have hh:g/2 ≤ (d:ℝ)/xab B:=
          (le_div_iff₀ hℓ).mpr (by nlinarith [hlow])
        nlinarith:0 ≤ (d:ℝ)/xab B-g*(1/2))]
      linarith
  have hcount:((xbh B L k R d).card:ℝ) ≤
      (xck Q (xab B) g r τ).card:=by exact_mod_cast card_le_card hwindow
  have hh:=hwin Q (xab B) r τ hℓ hτ hτsmall hr hr1 hQnorm
  have hcard:(Q.card:ℝ)+1 ≤ (R.card:ℝ)+1:=by
    have hc:(Q.card:ℝ) ≤ R.card:=by exact_mod_cast card_le_card hQsub
    linarith
  exact hcount.trans (hh.trans (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xbw (B L k j d f:ℕ) (τ C Δ:ℝ)
    (A U D V:Finset ℕ):Finset (Finset ℕ × Finset ℕ):=
  ((xax B L k τ C A U).product
    (xax B L k τ C D V)).filter (fun XY =>
      (XY.1 \ A).card = d ∧ (XY.2 \ D).card = f ∧
      Real.exp ((B:ℝ)^((k:ℝ)/L-Δ)) ≤ (∏ p ∈ XY.1 \ A,p:ℕ) ∧
      (∏ p ∈ XY.1,p:ℕ) ≤ 2*(∏ p ∈ XY.2,p:ℕ) ∧
      ((∏ p ∈ XY.1,p:ℕ):ℝ) ≤ Real.exp ((16/5:ℝ)*B) ∧
      ((∏ p ∈ XY.2,p:ℕ):ℝ) ≤ Real.exp ((16/5:ℝ)*B) ∧
      ∃ c:ℕ,0 < c ∧ (∏ p ∈ XY.1,p) = (∏ p ∈ XY.2,p)+j*c ∧
        xac B L τ C (xaH B c))
theorem xcW (A X:Finset ℕ) :
    (∏ p ∈ X,p:ℕ) = (∏ p ∈ A \ (A \ X),p)*(∏ p ∈ X \ A,p):=by
  have he:A \ (A \ X) ∪ (X \ A) = X:=by
    ext p
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  have hd:Disjoint (A \ (A \ X)) (X \ A):=by
    apply disjoint_left.mpr
    intro p hp hq
    exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_sdiff.mp hp).1
  rw [← prod_union hd,he]
theorem xcs {B L k:ℕ} {τ C:ℝ} {A U X:Finset ℕ}
    (hX:X ∈ xax B L k τ C A U):X \ A ⊆ U:=by
  intro p hp
  have h:=(mem_powerset.mp (mem_filter.mp hX).1) (Finset.mem_sdiff.mp hp).1
  exact (mem_union.mp h).resolve_left (Finset.mem_sdiff.mp hp).2
theorem xhM {B L k j d f:ℕ} {τ C Δ:ℝ}
    {A U D V X Y:Finset ℕ} (hk:k ∈ Icc 1 L)
    (hτ:0 ≤ τ) (hℓ:0 < xab B)
    (hA:A ⊆ xaa B) (hU:U ⊆ xaa B \ A)
    (hAr:xac B L τ C A) (hUr:xac B L τ C U)
    (hDr:xac B L τ C D) (hVr:xac B L τ C V)
    (hXY:(X,Y) ∈ xbw B L k j d f τ C Δ A U D V) :
    A \ X ∈ xau B L k τ A d ∧
    D \ Y ∈ xau B L k τ D f ∧
    Y \ D ∈ xbh B L k V f ∧
    X \ A ∈ (xbI B L k τ C Δ A
      (∏ p ∈ A \ (A \ X),p) j
      ((∏ p ∈ D \ (D \ Y),p)*(∏ p ∈ Y \ D,p)) d).filter (fun Z => Z ⊆ U):=by
  obtain ⟨hXY,hd,hf,hlarge,hsize,hXsize,hYsize,c,hc,hrel,hcr⟩:=mem_filter.mp hXY
  obtain ⟨hX,hY⟩:=mem_product.mp hXY
  have hZA:=xcs hX
  have hYV:=xcs hY
  have hZP:X \ A ⊆ xaa B:=hZA.trans (hU.trans sdiff_subset)
  have hXP:X ⊆ xaa B:=
    (mem_powerset.mp (mem_filter.mp hX).1).trans (union_subset hA (hU.trans sdiff_subset))
  have hepos:0 < (∏ p ∈ A \ (A \ X),p:ℕ):=
    prod_pos (fun p hp => (xan B p (hA ((Finset.mem_sdiff.mp hp).1))).pos)
  have her:(0:ℝ) < (∏ p ∈ A \ (A \ X),p:ℕ):=by exact_mod_cast hepos
  have hzpos:0 < (∏ p ∈ X \ A,p:ℕ):=
    prod_pos (fun p hp => (xan B p (hZP hp)).pos)
  have hdecomp:=xcW A X
  have hydecomp:=xcW D Y
  let e:=(∏ p ∈ A \ (A \ X),p:ℕ)
  let b:=(∏ p ∈ D \ (D \ Y),p:ℕ)*(∏ p ∈ Y \ D,p:ℕ)
  let z:=(∏ p ∈ X \ A,p:ℕ)
  have heq:e*z = b+j*c:=by
    dsimp only [e,b,z]
    rw [← hdecomp,← hydecomp]
    exact hrel
  have hbound:(e*z:ℕ) ≤ 2*b:=by
    dsimp only [e,b,z]
    rw [← hdecomp,← hydecomp]
    exact hsize
  have hlo:xbm e b ≤ (z:ℝ):=by
    apply (div_le_iff₀ (by positivity:(0:ℝ) < 2*e)).mpr
    have hrelr:(b:ℝ) ≤ e*z:=by exact_mod_cast (by omega:b ≤ e*z)
    change (b:ℝ) ≤ (z:ℝ)*(2*e)
    nlinarith [show (0:ℝ) ≤ e*z by positivity]
  have hhi:(z:ℝ) ≤ 4*xbm e b:=by
    have hr:(e:ℝ)*z ≤ 2*b:=by exact_mod_cast hbound
    calc
      _ ≤ (2*(b:ℝ))/(e:ℝ):=(le_div_iff₀ her).mpr (by nlinarith [hr])
      _ = _:=by unfold xbm; ring
  have hactive:(b:ℝ) ≤ Real.exp ((16/5:ℝ)*B) ∧
      Real.exp ((B:ℝ)^((k:ℝ)/L-Δ))/4 ≤ xbm e b:=by
    refine ⟨?_,?_⟩
    · dsimp only [b]
      rwa [← hydecomp]
    · have hl:Real.exp ((B:ℝ)^((k:ℝ)/L-Δ)) ≤ (z:ℝ):=hlarge
      linarith
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [hd] using xcU hk hτ hℓ hAr hUr hX
  · simpa only [hf] using xcU hk hτ hℓ hDr hVr hY
  · exact mem_filter.mpr ⟨mem_powerset.mpr
      ((mem_filter.mp hY).2.2.trans (xbY B _ hYV)),hf⟩
  · apply mem_filter.mpr
    refine ⟨?_,hZA⟩
    change X \ A ∈ xbI B L k τ C Δ A e j b d
    rw [xbI,if_pos hactive]
    apply mem_filter.mpr
    refine ⟨xcj.mpr ⟨hZP,hd,hlo,hhi,c,hc,heq,hcr⟩,
      hZA.trans hU,?_,(mem_filter.mp hX).2.2⟩
    have hdiv:z ∣ ∏ p ∈ X,p:=prod_dvd_prod_of_subset _ _ id sdiff_subset
    have hprodpos:0 < ∏ p ∈ X,p:=prod_pos (fun p hp => (xan B p (hXP hp)).pos)
    exact (show (z:ℝ) ≤ (∏ p ∈ X,p:ℕ) by exact_mod_cast Nat.le_of_dvd hprodpos hdiv).trans hXsize
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xhL {B L k j d f:ℕ} {τ C Δ:ℝ}
    (A U D V:Finset ℕ) (hk:k ∈ Icc 1 L)
    (hτ:0 ≤ τ) (hℓ:0 < xab B)
    (hA:A ⊆ xaa B) (hU:U ⊆ xaa B \ A)
    (hAr:xac B L τ C A) (hUr:xac B L τ C U)
    (hDr:xac B L τ C D) (hVr:xac B L τ C V) :
    (xbw B L k j d f τ C Δ A U D V).card ≤
      ∑ Oa ∈ xau B L k τ A d,
        ∑ Od ∈ xau B L k τ D f,
          ∑ Y ∈ xbh B L k V f,
            ((xbI B L k τ C Δ A (∏ p ∈ A \ Oa,p) j
              ((∏ p ∈ D \ Od,p)*(∏ p ∈ Y,p)) d).filter (fun Z => Z ⊆ U)).card:=by
  let E:=xau B L k τ A d
  let F:=xau B L k τ D f
  let P:=xbh B L k V f
  let target:=E.sigma (fun Oa => F.sigma (fun Od => P.sigma (fun Y =>
    (xbI B L k τ C Δ A (∏ p ∈ A \ Oa,p) j
      ((∏ p ∈ D \ Od,p)*(∏ p ∈ Y,p)) d).filter (fun Z => Z ⊆ U))))
  let enc:(Finset ℕ × Finset ℕ) → Σ _:Finset ℕ,Σ _:Finset ℕ,Σ _:Finset ℕ,Finset ℕ:=
    fun XY => ⟨A \ XY.1,⟨D \ XY.2,⟨XY.2 \ D,XY.1 \ A⟩⟩⟩
  have hmap (XY:Finset ℕ × Finset ℕ)
      (hXY:XY ∈ xbw B L k j d f τ C Δ A U D V):enc XY ∈ target:=by
    have hh:=xhM hk hτ hℓ hA hU hAr hUr hDr hVr hXY
    simpa only [target,enc,E,F,P,mem_sigma] using hh
  have hinj:Set.InjOn enc (xbw B L k j d f τ C Δ A U D V):=by
    intro XY _ ZW _ he
    have h₁:=congrArg (fun t:Σ _:Finset ℕ,Σ _:Finset ℕ,Σ _:Finset ℕ,Finset ℕ => t.1) he
    have h₂:=congrArg (fun t:Σ _:Finset ℕ,Σ _:Finset ℕ,Σ _:Finset ℕ,Finset ℕ => t.2.1) he
    have h₃:=congrArg (fun t:Σ _:Finset ℕ,Σ _:Finset ℕ,Σ _:Finset ℕ,Finset ℕ => t.2.2.1) he
    have h₄:=congrArg (fun t:Σ _:Finset ℕ,Σ _:Finset ℕ,Σ _:Finset ℕ,Finset ℕ => t.2.2.2) he
    change A \ XY.1 = A \ ZW.1 at h₁
    change D \ XY.2 = D \ ZW.2 at h₂
    change XY.2 \ D = ZW.2 \ D at h₃
    change XY.1 \ A = ZW.1 \ A at h₄
    apply Prod.ext
    · ext p
      have h₁:=Finset.ext_iff.mp h₁ p
      have h₄:=Finset.ext_iff.mp h₄ p
      simp only [Finset.mem_sdiff] at *
      tauto
    · ext p
      have h₂:=Finset.ext_iff.mp h₂ p
      have h₃:=Finset.ext_iff.mp h₃ p
      simp only [Finset.mem_sdiff] at *
      tauto
  have hc:=card_le_card_of_injOn enc hmap hinj
  simpa only [target,card_sigma,E,F,P] using hc
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xbK (B L k j:ℕ) (τ C Δ:ℝ)
    (A U D V:Finset ℕ):Finset (Finset ℕ × Finset ℕ):=
  ((xax B L k τ C A U).product
    (xax B L k τ C D V)).filter (fun XY =>
      Real.exp ((B:ℝ)^((k:ℝ)/L-Δ)) ≤ (∏ p ∈ XY.1 \ A,p:ℕ) ∧
      (∏ p ∈ XY.1,p:ℕ) ≤ 2*(∏ p ∈ XY.2,p:ℕ) ∧
      ((∏ p ∈ XY.1,p:ℕ):ℝ) ≤ Real.exp ((16/5:ℝ)*B) ∧
      ((∏ p ∈ XY.2,p:ℕ):ℝ) ≤ Real.exp ((16/5:ℝ)*B) ∧
      ∃ c:ℕ,0 < c ∧ (∏ p ∈ XY.1,p) = (∏ p ∈ XY.2,p)+j*c ∧
        xac B L τ C (xaH B c))
theorem xft (B L k j d f:ℕ) (τ C Δ:ℝ)
    (A U D V:Finset ℕ) :
    (xbK B L k j τ C Δ A U D V).filter
      (fun XY => ((XY.1 \ A).card,(XY.2 \ D).card) = (d,f)) =
        xbw B L k j d f τ C Δ A U D V:=by
  ext XY
  simp only [xbK,xbw,mem_filter,Prod.mk.injEq]
  tauto
theorem xcT {B L k:ℕ} {τ C:ℝ} {A U X:Finset ℕ}
    (hk:k ∈ Icc 1 L) (hτ:τ ≤ 1/2) (hℓ:0 ≤ xab B)
    (hU:xac B L τ C U) (hX:X ∈ xax B L k τ C A U) :
    ((X \ A).card:ℝ) ≤ xab B:=by
  have hkL:=(mem_Icc.mp hk).2
  have hL:(0:ℝ) < L:=by exact_mod_cast (by have:=(mem_Icc.mp hk).1; omega:0 < L)
  have hg:(k:ℝ)/L ≤ 1:=(div_le_one hL).mpr (by exact_mod_cast hkL)
  have hsub:=(mem_filter.mp hX).2.2.trans
    (xbY B _ (xcs hX))
  have hc:((X \ A).card:ℝ) ≤ (primePrefix B ((k:ℝ)/L) U).card:=by
    exact_mod_cast card_le_card hsub
  have hbound:=(hU.1 k hk).2
  have hh:=mul_le_mul_of_nonneg_right (show ((k:ℝ)/L)/2+τ ≤ 1 by linarith) hℓ
  linarith
theorem xfs {B L k j:ℕ} {τ C Δ:ℝ}
    (A U D V:Finset ℕ) (hk:k ∈ Icc 1 L)
    (hτ:τ ≤ 1/2) (hℓ:0 ≤ xab B)
    (hU:xac B L τ C U) (hV:xac B L τ C V) :
    (xbK B L k j τ C Δ A U D V).card =
      ∑ d ∈ range (⌊xab B⌋₊+1),∑ f ∈ range (⌊xab B⌋₊+1),
        (xbw B L k j d f τ C Δ A U D V).card:=by
  let N:=⌊xab B⌋₊+1
  have hmap (XY:Finset ℕ × Finset ℕ)
      (hXY:XY ∈ xbK B L k j τ C Δ A U D V) :
      ((XY.1 \ A).card,(XY.2 \ D).card) ∈ (range N).product (range N):=by
    obtain ⟨hX,hY⟩:=mem_product.mp (mem_filter.mp hXY).1
    apply mem_product.mpr
    constructor
    · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
        (xcT hk hτ hℓ hU hX)))
    · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
        (xcT hk hτ hℓ hV hY)))
  have hh:=card_eq_sum_card_fiberwise hmap
  rw [Finset.product_eq_sprod,sum_product] at hh
  simpa only [xft] using hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xdB {B:ℕ} {g:ℝ} {Z:Finset ℕ}
    (hg:g < 1) (hZ:Z ⊆ xaa B) (hnot : ¬ Z ⊆ primePrefix B g Z) :
    Real.exp ((B:ℝ)^g) ≤ (∏ p ∈ Z,p:ℕ):=by
  obtain ⟨p,hp,hout⟩:=Finset.not_subset.mp hnot
  have hprime:=xan B p (hZ hp)
  have hp0:(0:ℝ) < p:=by exact_mod_cast hprime.pos
  have hlog:(B:ℝ)^g < Real.log p:=by
    apply lt_of_not_ge
    intro hh
    exact hout (by simpa only [primePrefix,if_pos hg] using mem_filter.mpr ⟨hp,hh⟩)
  have hprodpos:0 < (∏ q ∈ Z,q:ℕ):=
    prod_pos (fun q hq => (xan B q (hZ hq)).pos)
  have hpProd:p ≤ ∏ q ∈ Z,q:=Nat.le_of_dvd hprodpos (dvd_prod_of_mem id hp)
  calc
    _ ≤ Real.exp (Real.log p):=(Real.exp_le_exp.mpr hlog.le)
    _ = (p:ℝ):=Real.exp_log hp0
    _ ≤ _:=by exact_mod_cast hpProd
theorem xfp {B L:ℕ} (hL:3 ≤ L) {Z Y:Finset ℕ}
    (hZ:Z ⊆ xaa B) (hY:Y ⊆ xaa B) :
    (Z ⊆ primePrefix B ((3:ℝ)/L) Z ∧ Y ⊆ primePrefix B ((3:ℝ)/L) Y) ∨
      ∃ k ∈ Icc 4 L,
        Z ⊆ primePrefix B ((k:ℝ)/L) Z ∧ Y ⊆ primePrefix B ((k:ℝ)/L) Y ∧
          (Real.exp ((B:ℝ)^(((k:ℝ)-1)/L)) ≤ (∏ p ∈ Z,p:ℕ) ∨
            Real.exp ((B:ℝ)^(((k:ℝ)-1)/L)) ≤ (∏ p ∈ Y,p:ℕ)):=by
  by_cases hsmall:Z ⊆ primePrefix B ((3:ℝ)/L) Z ∧ Y ⊆ primePrefix B ((3:ℝ)/L) Y
  · exact Or.inl hsmall
  · right
    have hL0:(L:ℝ) ≠ 0:=by exact_mod_cast (by omega:L ≠ 0)
    let P:=fun k:ℕ => 3 ≤ k ∧ k ≤ L ∧
      Z ⊆ primePrefix B ((k:ℝ)/L) Z ∧ Y ⊆ primePrefix B ((k:ℝ)/L) Y
    have hex : ∃ k,P k:=by
      refine ⟨L,hL,le_rfl,?_,?_⟩ <;> simp [primePrefix,div_self hL0]
    let k:=Nat.find hex
    have hk:=Nat.find_spec hex
    change 3 ≤ k ∧ k ≤ L ∧ Z ⊆ primePrefix B ((k:ℝ)/L) Z ∧
      Y ⊆ primePrefix B ((k:ℝ)/L) Y at hk
    have hk4:4 ≤ k:=by
      by_contra hn
      have hkeq:k = 3:=by omega
      rw [hkeq] at hk
      exact hsmall ⟨hk.2.2.1,hk.2.2.2⟩
    have hprev : ¬ (Z ⊆ primePrefix B (((k-1:ℕ):ℝ)/L) Z ∧
        Y ⊆ primePrefix B (((k-1:ℕ):ℝ)/L) Y):=by
      intro hh
      have hn:=Nat.find_min hex (show k-1 < k by omega)
      apply hn
      exact ⟨by omega,by omega,hh⟩
    have hprevlt:(((k-1:ℕ):ℝ)/L) < 1:=by
      have hLpos:(0:ℝ) < L:=by exact_mod_cast (by omega:0 < L)
      apply (div_lt_one hLpos).mpr
      exact_mod_cast (by omega:k-1 < L)
    refine ⟨k,mem_Icc.mpr ⟨hk4,hk.2.1⟩,hk.2.2.1,hk.2.2.2,?_⟩
    have heq:((k-1:ℕ):ℝ) = (k:ℝ)-1:=by
      rw [Nat.cast_sub (by omega:1 ≤ k)]
      norm_num
    by_cases hz:Z ⊆ primePrefix B (((k-1:ℕ):ℝ)/L) Z
    · right
      have hy : ¬ Y ⊆ primePrefix B (((k-1:ℕ):ℝ)/L) Y:=fun hh => hprev ⟨hz,hh⟩
      simpa only [heq] using xdB hprevlt hY hy
    · left
      simpa only [heq] using xdB hprevlt hZ hz
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xij {e j b z w c d:ℕ} (hej:e.Coprime j)
    (hz:e*z+j*c = b) (hw:e*w+j*d = b):Nat.ModEq j z w:=by
  have hez:(e*z)%j = b%j:=by simpa [Nat.add_mod] using congrArg (fun n => n%j) hz
  have hew:(e*w)%j = b%j:=by simpa [Nat.add_mod] using congrArg (fun n => n%j) hw
  exact Nat.ModEq.cancel_left_of_coprime hej.symm (hez.trans hew.symm)
theorem xik {e j b w d:ℕ} (hj:0 < j) (hej:e.Coprime j)
    (hw:e*w+j*d = b) :
    ∃ (z₀:ℕ) (c₀:ℤ),z₀ < j ∧
      (e:ℤ)*z₀+(j:ℤ)*c₀ = b ∧
      ∀ (z c:ℕ),e*z+j*c = b →
        z = z₀+j*(z/j) ∧ (c:ℤ) = c₀-(e:ℤ)*((z/j:ℕ):ℤ):=by
  let z₀:=w%j
  let c₀:ℤ:=(d:ℤ)+(e:ℤ)*((w/j:ℕ):ℤ)
  have hwdecomp:w = z₀+j*(w/j):=(Nat.mod_add_div w j).symm
  have hwInt:(e:ℤ)*w+(j:ℤ)*d = b:=by exact_mod_cast hw
  have hwdecInt:(w:ℤ) = z₀+(j:ℤ)*((w/j:ℕ):ℤ):=by exact_mod_cast hwdecomp
  have hbase:(e:ℤ)*z₀+(j:ℤ)*c₀ = b:=by
    dsimp only [c₀]
    simp only [Int.natCast_ediv] at hwdecInt ⊢
    linear_combination hwInt-(e:ℤ)*hwdecInt
  refine ⟨z₀,c₀,Nat.mod_lt _ hj,hbase,?_⟩
  intro z c hz
  have hmod:z%j = w%j:=xij hej hz hw
  have hzdec:z = z₀+j*(z/j):=by
    change z = w%j+j*(z/j)
    rw [← hmod]
    exact (Nat.mod_add_div z j).symm
  refine ⟨hzdec,?_⟩
  have hzInt:(e:ℤ)*z+(j:ℤ)*c = b:=by exact_mod_cast hz
  have hzdecInt:(z:ℤ) = z₀+(j:ℤ)*((z/j:ℕ):ℤ):=by exact_mod_cast hzdec
  apply mul_left_cancel₀ (show (j:ℤ) ≠ 0 by exact_mod_cast hj.ne')
  simp only [Int.natCast_ediv] at hzdecInt ⊢
  linear_combination hzInt-hbase-(e:ℤ)*hzdecInt
theorem xil {B e j b z₀:ℕ} {g:ℝ}
    (he:0 < e) (hb:0 < b) (hj:0 < j) (hcut:j ≤ xad B)
    {c:ℤ} (hbase:(e:ℤ)*z₀+(j:ℤ)*c = b) :
    ∀ p ∈ primePrefix B g (xaa B) \ xaT B e b,
      (j:ZMod p) ≠ 0 ∧ (-(e:ℤ):ZMod p) ≠ 0 ∧
        (z₀:ZMod p)*(-(e:ℤ):ZMod p)-(c:ZMod p)*j ≠ 0:=by
  have hbase' : (e:ℤ)*z₀ = b+(j:ℤ)*(-c):=by linarith
  intro p hp
  obtain ⟨hj,he,hd⟩:=xdC he hb hj hcut hbase' p hp
  refine ⟨hj,?_,?_⟩
  · simpa only [Int.cast_neg,Int.cast_natCast,neg_ne_zero] using he
  · have hid:(z₀:ZMod p)*(-(e:ℤ):ZMod p)-(c:ZMod p)*j =
        -((z₀:ZMod p)*e-((-c:ℤ):ZMod p)*j):=by
      simp only [Int.cast_neg,Int.cast_natCast]
      ring
    rw [hid]
    exact neg_ne_zero.mpr hd
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def xco (B:ℕ) (g:ℝ)
    (e j b z₀:ℕ) (c₀:ℤ) (q:ℝ) (n:ℕ):ℝ:=
  (∏ p ∈ primePrefix B g (xaa B) \ xaT B e b,
    xaf q 0 ((z₀:ZMod p)+j*n)*xaf (1/2) 0 ((c₀:ZMod p)-e*n))/
      ((z₀:ℝ)+(j:ℝ)*n)
theorem xii {B e j b z₀ n:ℕ} {g q:ℝ} {c₀:ℤ}
    (hq:0 ≤ q):0 ≤ xco B g e j b z₀ c₀ q n:=by
  apply div_nonneg _ (by positivity)
  exact prod_nonneg (fun _ _ => mul_nonneg (xbs _ _ hq)
    (xbs _ _ (by norm_num)))
theorem xim
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {κ g ε:ℝ} (hκ:0 < κ) (hg:0 < g) (hg1:g < 1) (hε:0 < ε) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ (e j b z₀:ℕ) (c₀:ℤ) (q W:ℝ),
        0 < e → 0 < b → 0 < j → j ≤ xad B →
        (e*b:ℕ) ≤ Real.exp (κ*B) → (e:ℤ)*z₀+(j:ℤ)*c₀ = b →
        0 ≤ q → q ≤ 1 → 2*(j:ℝ) ≤ W →
        (∑ n ∈ Ico (xaU W j) (xba W j),
          xco B g e j b z₀ c₀ q n) ≤
          K/(j:ℝ)*Real.exp ((-(3/2-q)*g+ε)*xab B)+
            4*(xaq B g+1:ℝ)*(xaq B g:ℝ)^2/W:=by
  obtain ⟨K,hK,hbound⟩:=xeB hFord hM hκ hg hg1 hε
  refine ⟨10*K,by positivity,?_⟩
  filter_upwards [hbound] with B hB
  intro e j b z₀ c₀ q W he hb hj hcut hsize hbase hq hq1 hW
  have hjr:(0:ℝ) < j:=by exact_mod_cast hj
  have hW0:0 < W:=by linarith
  have hWhalf:0 < W/2:=half_pos hW0
  have huv:=xdA (j:=j) hW0.le
  have hlen:=xdz hj (by linarith:(j:ℝ) ≤ W)
  have hprod:(∏ p ∈ xaT B e b,p:ℕ) ≤ Real.exp (κ*B):=
    (by exact_mod_cast xdv (B:=B) he hb :
      ((∏ p ∈ xaT B e b,p:ℕ):ℝ) ≤ (e*b:ℕ)).trans hsize
  have hh:=hB (xaT B e b) z₀ j c₀ (-e) q (W/2)
    (xaU W j) (xba W j)
    (xdw B e b) hprod hq hq1 hWhalf huv
    (fun p hp => by simpa only [Int.cast_neg,Int.cast_natCast] using
      (@xil B e j b z₀ g he hb hj hcut c₀ hbase p hp))
    (fun n hn => by simpa only [Int.cast_natCast] using xdy hj hW hn)
  have hcoef:K*((xba W j:ℝ)-xaU W j)/(W/2) ≤
      (10*K)/(j:ℝ):=by
    calc
      _ ≤ K*(5*W/j)/(W/2):=div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlen hK.le) hWhalf.le
      _ = _:=by field_simp; ring
  have herr:2*(xaq B g+1:ℝ)*(xaq B g:ℝ)^2/(W/2) =
      4*(xaq B g+1:ℝ)*(xaq B g:ℝ)^2/W:=by ring
  rw [herr] at hh
  have hfinal:=hh.trans (add_le_add (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le) le_rfl)
  simpa only [xco,Int.cast_natCast,Int.cast_neg,neg_mul,sub_eq_add_neg] using hfinal
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def xbE (B L:ℕ) (τ C:ℝ)
    (e j b d:ℕ) (W:ℝ):Finset (Finset ℕ):=
  (xaa B).powerset.filter (fun Z => Z.card = d ∧
    W ≤ (∏ p ∈ Z,p:ℕ) ∧ ((∏ p ∈ Z,p:ℕ):ℝ) ≤ 4*W ∧
    ∃ c:ℕ,0 < c ∧ e*(∏ p ∈ Z,p)+j*c = b ∧
      xac B L τ C (xaH B c))
theorem xci {B L e j b d:ℕ} {τ C W:ℝ} {Z:Finset ℕ} :
    Z ∈ xbE B L τ C e j b d W ↔
      Z ⊆ xaa B ∧ Z.card = d ∧
        W ≤ (∏ p ∈ Z,p:ℕ) ∧ ((∏ p ∈ Z,p:ℕ):ℝ) ≤ 4*W ∧
        ∃ c:ℕ,0 < c ∧ e*(∏ p ∈ Z,p)+j*c = b ∧
          xac B L τ C (xaH B c):=by
  simp only [xbE,mem_filter,mem_powerset]
theorem xio {B L k e j b d z₀:ℕ}
    {τ C W g q:ℝ} {c₀:ℤ}
    (hB:1 ≤ B) (hk:k ∈ Icc 1 L) (hg:g ≤ (k:ℝ)/L)
    (hq:0 < q) (hq1:q ≤ 1)
    (hprogress : ∀ z c:ℕ,e*z+j*c = b →
      z = z₀+j*(z/j) ∧ (c:ℤ) = c₀-(e:ℤ)*((z/j:ℕ):ℤ)) :
    (∑ Z ∈ xbE B L τ C e j b d W,
      (1/2:ℝ)^d/((∏ p ∈ Z,p:ℕ):ℝ)) ≤
      (((1/2:ℝ)/q)^d*Real.exp (((((k:ℝ)/L)/2+τ)*xab B)*Real.log 2))*
        ∑ n ∈ Ico (xaU W j) (xba W j),
          xco B g e j b z₀ c₀ q n:=by
  let A:=xbE B L τ C e j b d W
  let f:Finset ℕ → ℕ:=fun Z => (∏ p ∈ Z,p)/j
  let F:=xco B g e j b z₀ c₀ q
  let a:=((1/2:ℝ)/q)^d*Real.exp (((((k:ℝ)/L)/2+τ)*xab B)*Real.log 2)
  have ha:0 ≤ a:=by dsimp [a]; positivity
  have hf (Z:Finset ℕ) (hZ:Z ∈ A):f Z ∈
      Ico (xaU W j) (xba W j):=by
    obtain ⟨_,_,hlo,hhi,_⟩:=xci.mp hZ
    exact xdx hlo hhi
  have hinj:Set.InjOn f (↑A:Set (Finset ℕ)):=by
    intro Z hZ V hV heq
    obtain ⟨hZ,_,_,_,c,_,hc,_⟩:=xci.mp hZ
    obtain ⟨hV,_,_,_,a',_,ha',_⟩:=xci.mp hV
    have hz:=(hprogress _ _ hc).1
    have hv:=(hprogress _ _ ha').1
    apply xcC (xan B) hZ hV
    calc
      _ = z₀+j*f Z:=hz
      _ = z₀+j*f V:=by rw [heq]
      _ = _:=hv.symm
  have hpoint (Z:Finset ℕ) (hZ:Z ∈ A) :
      (1/2:ℝ)^d/((∏ p ∈ Z,p:ℕ):ℝ) ≤ a*F (f Z):=by
    obtain ⟨hZ,hd,_,_,c,hc0,hc,hreg⟩:=xci.mp hZ
    obtain ⟨hz,hcq⟩:=hprogress _ _ hc
    let P:=primePrefix B g (xaa B) \ xaT B e b
    have hP:P ⊆ primePrefix B ((k:ℝ)/L) (xaa B):=
      sdiff_subset.trans (xeH hB hg _)
    have hmajor:=xeR Z P hc0.ne' hk hreg hP
      (fun p hp => xan B p (hZ hp)) hq.le hq1
    rw [hd] at hmajor
    have hprod (p:ℕ):((∏ r ∈ Z,r:ℕ):ZMod p) =
        (z₀:ZMod p)+j*(f Z:ℕ):=by
      have ht:=congrArg (fun n:ℕ => (n:ZMod p)) hz
      simpa only [Nat.cast_add,Nat.cast_mul] using ht
    have hquot (p:ℕ):(c:ZMod p) = (c₀:ZMod p)-e*(f Z:ℕ):=by
      have ht:=congrArg (fun x:ℤ => (x:ZMod p)) hcq
      simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using ht
    have hden:((∏ p ∈ Z,p:ℕ):ℝ) = (z₀:ℝ)+(j:ℝ)*(f Z:ℕ):=by
      exact_mod_cast hz
    have heq:(1/2:ℝ)^d = ((1/2:ℝ)/q)^d*q^d:=by
      rw [← mul_pow,div_mul_cancel₀ _ hq.ne']
    rw [heq]
    have hmul:=mul_le_mul_of_nonneg_left hmajor (show 0 ≤ ((1/2:ℝ)/q)^d by positivity)
    have hdiv:=div_le_div_of_nonneg_right hmul (show 0 ≤ ((∏ p ∈ Z,p:ℕ):ℝ) by positivity)
    refine hdiv.trans_eq ?_
    dsimp only [a,F,xco]
    simp_rw [hprod,hquot]
    rw [hden]
    dsimp only [P]
    ring
  calc
    _ ≤ ∑ Z ∈ A,a*F (f Z):=sum_le_sum hpoint
    _ = a*∑ Z ∈ A,F (f Z):=(mul_sum _ _ _).symm
    _ = a*∑ n ∈ A.image f,F n:=by rw [sum_image hinj]
    _ ≤ _:=mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (by
        intro n hn
        obtain ⟨Z,hZ,rfl⟩:=mem_image.mp hn
        exact hf Z hZ) (fun _ _ _ => xii hq.le)) ha
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xin
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {κ g ε:ℝ} (hκ:0 < κ) (hg:0 < g) (hg1:g < 1) (hε:0 < ε) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ (L k:ℕ) (τ C:ℝ) (e j b d:ℕ) (q W:ℝ),
        k ∈ Icc 1 L → g ≤ (k:ℝ)/L →
        0 < e → 0 < b → 0 < j → j ≤ xad B → e.Coprime j →
        (e*b:ℕ) ≤ Real.exp (κ*B) → 0 < q → q ≤ 1 → 2*(j:ℝ) ≤ W →
        (∑ Z ∈ xbE B L τ C e j b d W,
          (1/2:ℝ)^d/((∏ p ∈ Z,p:ℕ):ℝ)) ≤
          (((1/2:ℝ)/q)^d*Real.exp (((((k:ℝ)/L)/2+τ)*xab B)*Real.log 2))*
            (K/(j:ℝ)*Real.exp ((-(3/2-q)*g+ε)*xab B)+
              4*(xaq B g+1:ℝ)*(xaq B g:ℝ)^2/W):=by
  obtain ⟨K,hK,hbound⟩:=xim hFord hM hκ hg hg1 hε
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 1] with B hB hB1
  intro L k τ C e j b d q W hk hgk he hb hj hcut hej hsize hq hq1 hW
  by_cases hne:(xbE B L τ C e j b d W).Nonempty
  · obtain ⟨Z,hZ⟩:=hne
    obtain ⟨_,_,_,_,c,_,hc,_⟩:=xci.mp hZ
    obtain ⟨z₀,c₀,_,hbase,hprogress⟩:=xik hj hej hc
    have hsum:=xio hB1 hk hgk hq hq1 hprogress
      (τ:=τ) (C:=C) (d:=d) (W:=W)
    refine hsum.trans (mul_le_mul_of_nonneg_left
      (hB e j b z₀ c₀ q W he hb hj hcut hsize hbase hq.le hq1 hW) ?_)
    positivity
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne,sum_empty]
    have hj0:(0:ℝ) < j:=by exact_mod_cast hj
    have hW0:0 < W:=by linarith
    positivity
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xhY
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {L k:ℕ} (hk:k ∈ Icc 1 L) {g κ Δ δ ε:ℝ}
    (hkg:(k:ℝ)/L = g) (hg:0 < g) (hg1:g ≤ 1)
    (hκ:0 < κ) (hΔ:0 < Δ) (hgap:2*Δ < g)
    (hδ:0 < δ) (hδ1:δ ≤ 1/2) (hε:0 < ε) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ (τ C:ℝ) (e j b d:ℕ) (W:ℝ),0 ≤ τ → τ ≤ 1 →
        0 < e → 0 < b → 0 < j → j ≤ xad B → e.Coprime j →
        (e*b:ℕ) ≤ Real.exp (κ*B) → (j:ℝ) ≤ (B:ℝ)^2 →
        2*(j:ℝ) ≤ W → Real.exp ((B:ℝ)^(g-Δ))/4 ≤ W →
        (∑ Z ∈ xbE B L τ C e j b d W,
          (1/2:ℝ)^d/((∏ p ∈ Z,p:ℕ):ℝ)) ≤
          K/(j:ℝ)*Real.exp
            (xaR g Δ δ τ ε (xab B) d*xab B):=by
  have hγ:0 < g-2*Δ:=by linarith
  have hγ1:g-2*Δ < 1:=by linarith
  have ha:0 < g-Δ:=by linarith
  have hγa:g-2*Δ < g-Δ:=by linarith
  obtain ⟨K,hK,hbound⟩:=xin hFord hM hκ hγ hγ1 hε
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [hbound,xeE ha hγa 10,
    xbq.eventually_gt_atTop 0,
    xcf,eventually_gt_atTop 1] with B hB herr hℓ hℓB hB1
  intro τ C e j b d W hτ hτ1 he hb hj hcut hej hsize hjB hW hWlarge
  let ℓ:=xab B
  let x:=(d:ℝ)/(g*ℓ)
  let r:=min x (1/2)
  let q:=max δ r
  let A:=xaR g Δ δ τ ε ℓ d
  let P:=((1/2:ℝ)/q)^d*Real.exp (((g/2+τ)*ℓ)*Real.log 2)
  have hjr:(0:ℝ) < j:=by exact_mod_cast hj
  have hBr:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hx:0 ≤ x:=div_nonneg (Nat.cast_nonneg _) (mul_pos hg hℓ).le
  have hr:0 ≤ r:=le_min hx (by norm_num)
  have hr1:r ≤ 1/2:=min_le_right _ _
  have hq:0 < q:=hδ.trans_le (le_max_left _ _)
  have hq1:q ≤ 1/2:=max_le hδ1 hr1
  have hP:0 ≤ P:=by dsimp [P]; positivity
  have hPsmall:P ≤ Real.exp (3*ℓ):=xeD hg hg1 hℓ hτ1 hδ hδ1
  have hclass:=hB L k τ C e j b d q W hk (by rw [hkg]; linarith)
    he hb hj hcut hej hsize hq (by linarith) hW
  rw [hkg] at hclass
  change (∑ Z ∈ xbE B L τ C e j b d W,
    (1/2:ℝ)^d/((∏ p ∈ Z,p:ℕ):ℝ)) ≤
      P*(K/(j:ℝ)*Real.exp ((-(3/2-q)*(g-2*Δ)+ε)*ℓ)+_) at hclass
  have hmain:P*Real.exp ((-(3/2-q)*(g-2*Δ)+ε)*ℓ) ≤ Real.exp (A*ℓ):=by
    have hpow:((1/2:ℝ)/q)^d = Real.exp ((d:ℝ)*Real.log ((1/2:ℝ)/q)):=by
      rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
    have hxid:g*ℓ*x = (d:ℝ):=by dsimp only [x]; field_simp [hg.ne',show ℓ ≠ 0 from hℓ.ne']
    have hexp:=xeC (τ:=τ) hg.le (by linarith:g-2*Δ ≤ g) hx hδ hδ1
    change -(3/2-q)*(g-2*Δ)+g*x*Real.log ((1/2)/q)+(g/2+τ)*Real.log 2 ≤ _ at hexp
    have hgδ:=mul_le_mul_of_nonneg_right hg1 hδ.le
    have hcoef : -(3/2-q)*(g-2*Δ)+g*x*Real.log ((1/2)/q)+(g/2+τ)*Real.log 2+ε ≤ A:=by
      dsimp only [A,xaR,r] at *
      nlinarith
    have hmul:=mul_le_mul_of_nonneg_right hcoef hℓ.le
    dsimp only [P]
    rw [hpow,← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hexact:(d:ℝ)*Real.log ((1/2)/q)+((g/2+τ)*ℓ)*Real.log 2+
        (-(3/2-q)*(g-2*Δ)+ε)*ℓ =
        (-(3/2-q)*(g-2*Δ)+g*x*Real.log ((1/2)/q)+(g/2+τ)*Real.log 2+ε)*ℓ:=by
      calc
        _ = (g*ℓ*x)*Real.log ((1/2)/q)+((g/2+τ)*ℓ)*Real.log 2+
          (-(3/2-q)*(g-2*Δ)+ε)*ℓ:=by rw [hxid]
        _ = _:=by ring
    rwa [hexact]
  have hA : -2 ≤ A:=by
    have hF:=xef hr hr1
    have hbase:xaD ≤ 1/2:=by
      unfold xaD
      have hlog:=Real.log_nonneg (by norm_num:(1:ℝ) ≤ 2)
      linarith
    have hlog:0 ≤ τ*Real.log 2:=mul_nonneg hτ (Real.log_nonneg (by norm_num))
    have hh : -2 ≤ g*(xaK r-1-xaD):=by
      have hp:=mul_nonneg hg.le hF
      have hb' : g*xaD ≤ g*(1/2):=mul_le_mul_of_nonneg_left hbase hg.le
      nlinarith
    dsimp only [A,xaR]
    change -2 ≤ g*(xaK r-1-xaD)+3*Δ+δ+τ*Real.log 2+ε
    linarith
  have hW0:0 < W:=by linarith
  have herr':=herr j W hj hjB hWlarge
  have herrfinal:P*(4*(xaq B (g-2*Δ)+1:ℝ)*
      (xaq B (g-2*Δ):ℝ)^2/W) ≤ Real.exp (A*ℓ)/(j:ℝ):=by
    calc
      _ ≤ Real.exp (3*ℓ)*((B:ℝ)^(-(10:ℝ))/(j:ℝ)):=
        mul_le_mul hPsmall herr' (by positivity) (Real.exp_pos _).le
      _ = Real.exp (3*ℓ-10*Real.log B)/(j:ℝ):=by
        rw [Real.rpow_def_of_pos hBr,← mul_div_assoc,← Real.exp_add]
        congr 2
        ring
      _ ≤ _:=by
        apply div_le_div_of_nonneg_right _ hjr.le
        apply Real.exp_le_exp.mpr
        have hmul:=mul_le_mul_of_nonneg_right hA hℓ.le
        have hupper:ℓ ≤ Real.log B:=hℓB.2
        linarith
  refine hclass.trans ?_
  rw [mul_add]
  calc
    _ = K/(j:ℝ)*(P*Real.exp ((-(3/2-q)*(g-2*Δ)+ε)*ℓ))+
        P*(4*(xaq B (g-2*Δ)+1:ℝ)*
          (xaq B (g-2*Δ):ℝ)^2/W):=by ring
    _ ≤ K/(j:ℝ)*Real.exp (A*ℓ)+Real.exp (A*ℓ)/(j:ℝ):=
      add_le_add (mul_le_mul_of_nonneg_left hmain (by positivity)) herrfinal
    _ = _:=by dsimp only [A,ℓ]; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def xdb (B L k:ℕ) (τ C:ℝ)
    (A:Finset ℕ) (e j b d:ℕ) (W:ℝ):Finset (Finset ℕ):=
  (xbE B L τ C e j b d W).filter (fun Z =>
    Z ⊆ xaa B \ A ∧
    (∏ p ∈ Z,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) ∧
    Z ⊆ primePrefix B ((k:ℝ)/L) Z)
theorem xhV
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {L k:ℕ} (hk:k ∈ Icc 1 L) {g κ Δ δ τ ε:ℝ}
    (hkg:(k:ℝ)/L = g) (hg:0 < g) (hg1:g ≤ 1)
    (hκ:0 < κ) (hΔ:0 < Δ) (hgap:2*Δ < g)
    (hδ:0 < δ) (hδ1:δ ≤ 1/2) (hτ:0 ≤ τ) (hτ1:τ ≤ 1) (hε:0 < ε) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ (C:ℝ) (A:Finset ℕ) (e j b d:ℕ) (W:ℝ),
        A ⊆ xaa B → (∏ p ∈ A,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) →
        0 < e → 0 < b → 0 < j → j ≤ xad B → e.Coprime j →
        (e*b:ℕ) ≤ Real.exp (κ*B) → (j:ℝ) ≤ (B:ℝ)^2 →
        2*(j:ℝ) ≤ W → Real.exp ((B:ℝ)^(g-Δ))/4 ≤ W →
        xbp B L τ C A
          (xdb B L k τ C A e j b d W) ≤
          K/(j:ℝ)*Real.exp
            (xaI g Δ δ τ ε (xab B) d*xab B):=by
  obtain ⟨K,hK,hnumeric⟩:=xhY hFord hM hk hkg hg hg1 hκ hΔ hgap hδ hδ1 hε
  refine ⟨Real.exp 1*K,by positivity,?_⟩
  filter_upwards [hnumeric,xfe hM hk hτ hδ hδ1 hε] with B hn hp
  intro C A e j b d W hA hAsize he hb hj hcut hej hsize hjB hW hWlarge
  let ℓ:=xab B
  let r:=min ((d:ℝ)/(g*ℓ)) (1/2)
  let E:=-g*xbC (1/2-r)+g*δ+(-Real.log (2*δ))*τ+ε
  let F:=xdb B L k τ C A e j b d W
  have hpoint (Z:Finset ℕ) (hZ:Z ∈ F) :
      (∑ R ∈ (xaa B \ A).powerset,
        if Z ⊆ R ∧ xac B L τ C R then
          xae (xaa B \ A) (fun p => 1/(2*(p:ℝ)-1)) R else 0) ≤
        (Real.exp 1*Real.exp (E*ℓ))*((1/2:ℝ)^d/(∏ p ∈ Z,p:ℕ)):=by
    obtain ⟨hZ,hsub,hprod,hpre⟩:=mem_filter.mp hZ
    have hd:=(xci.mp hZ).2.1
    have hh:=hp C A Z hA hsub hAsize hprod hpre
    rw [hkg] at hh
    simp only [xbQ,hd] at hh
    convert! hh using 1; dsimp only [E,r,ℓ]; ring
  have hsub:F ⊆ xbE B L τ C e j b d W:=filter_subset _ _
  have hsum:xbp B L τ C A F ≤
      (Real.exp 1*Real.exp (E*ℓ))*
        ∑ Z ∈ xbE B L τ C e j b d W,
          (1/2:ℝ)^d/(∏ p ∈ Z,p:ℕ):=by
    rw [xfd]
    calc
      _ ≤ ∑ Z ∈ F,(Real.exp 1*Real.exp (E*ℓ))*((1/2:ℝ)^d/(∏ p ∈ Z,p:ℕ)):=
        sum_le_sum hpoint
      _ = (Real.exp 1*Real.exp (E*ℓ))*∑ Z ∈ F,(1/2:ℝ)^d/(∏ p ∈ Z,p:ℕ):=
        (mul_sum _ _ _).symm
      _ ≤ _:=mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)) (by positivity)
  have hnum:=hn τ C e j b d W hτ hτ1 he hb hj hcut hej hsize hjB hW hWlarge
  refine hsum.trans ((mul_le_mul_of_nonneg_left hnum (by positivity)).trans_eq ?_)
  have heq:E+xaR g Δ δ τ ε ℓ d =
      xaI g Δ δ τ ε ℓ d:=by
    have hh:=xeg r
    dsimp only [E,xaR,xaI,r] at *
    nlinarith
  calc
    _ = (Real.exp 1*K)/(j:ℝ)*
        Real.exp ((E+xaR g Δ δ τ ε ℓ d)*ℓ):=by
      have hexp:Real.exp ((E+xaR g Δ δ τ ε ℓ d)*ℓ) =
          Real.exp (E*ℓ)*Real.exp (xaR g Δ δ τ ε ℓ d*ℓ):=by
        rw [add_mul,Real.exp_add]
      rw [hexp]
      ring
    _ = _:=by rw [heq]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def xbJ (B L k:ℕ) (τ C Δ:ℝ)
    (A:Finset ℕ) (e j b d:ℕ):Finset (Finset ℕ):=
  if (b:ℝ) ≤ Real.exp ((16/5:ℝ)*B) ∧
      Real.exp ((B:ℝ)^((k:ℝ)/L-Δ))/4 ≤ xbm e b then
    xdb B L k τ C A e j b d (xbm e b)
  else ∅
theorem xfj
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {L k:ℕ} (hk:k ∈ Icc 1 L) {g Δ δ τ ε:ℝ}
    (hkg:(k:ℝ)/L = g) (hg:0 < g) (hg1:g ≤ 1)
    (hΔ:0 < Δ) (hgap:2*Δ < g)
    (hδ:0 < δ) (hδ1:δ ≤ 1/2) (hτ:0 ≤ τ) (hτ1:τ ≤ 1) (hε:0 < ε) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ (C:ℝ) (A:Finset ℕ) (e j b d:ℕ),
        A ⊆ xaa B → (∏ p ∈ A,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) →
        0 < e → 0 < b → 0 < j → j ≤ xad B → e.Coprime j →
        (e:ℝ) ≤ Real.exp ((16/5:ℝ)*B) → (j:ℝ) ≤ (B:ℝ)^2 →
        xbp B L τ C A (xbJ B L k τ C Δ A e j b d) ≤
          K/(j:ℝ)*Real.exp
            (xaI g Δ δ τ ε (xab B) d*xab B):=by
  obtain ⟨K,hK,hbound⟩:=xhV hFord hM hk hkg hg hg1
    (by norm_num:(0:ℝ) < 32/5) hΔ hgap hδ hδ1 hτ hτ1 hε
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,xer (by linarith:0 < g-Δ)] with B hB hwindow
  intro C A e j b d hA hAsize he hb hj hcut hej hesize hjB
  unfold xbJ
  split_ifs with hactive
  · have hbsize:=hactive.1
    have hW:=hactive.2
    rw [hkg] at hW
    have hsize:(e*b:ℕ) ≤ Real.exp ((32/5:ℝ)*B):=by
      push_cast
      calc
        _ ≤ Real.exp ((16/5:ℝ)*B)*Real.exp ((16/5:ℝ)*B):=
          mul_le_mul hesize hbsize (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = _:=by rw [← Real.exp_add]; congr 1; ring
    exact hB C A e j b d (xbm e b) hA hAsize he hb hj hcut hej hsize hjB
      (hwindow j _ hjB hW) hW
  · simp only [xbp,filter_empty,card_empty,Nat.cast_zero,ite_self,mul_zero,sum_const_zero]
    exact mul_nonneg (div_nonneg hK.le (Nat.cast_nonneg _)) (Real.exp_pos _).le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xbx (B L k j d f:ℕ) (τ C Δ:ℝ)
    (A U D V:Finset ℕ):Finset (Finset ℕ × Finset ℕ):=
  ((xax B L k τ C A U).product
    (xax B L k τ C D V)).filter (fun XY =>
      (XY.1 \ A).card = d ∧ (XY.2 \ D).card = f ∧
      Real.exp ((B:ℝ)^((k:ℝ)/L-Δ)) ≤ (∏ p ∈ XY.1 \ A,p:ℕ) ∧
      (∏ p ∈ XY.2,p:ℕ) ≤ 2*(∏ p ∈ XY.1,p:ℕ) ∧
      ((∏ p ∈ XY.1,p:ℕ):ℝ) ≤ Real.exp ((16/5:ℝ)*B) ∧
      ((∏ p ∈ XY.2,p:ℕ):ℝ) ≤ Real.exp ((16/5:ℝ)*B) ∧
      ∃ c:ℕ,0 < c ∧ (∏ p ∈ XY.1,p)+j*c = (∏ p ∈ XY.2,p) ∧
        xac B L τ C (xaH B c))
theorem xhO {B L k j d f:ℕ} {τ C Δ:ℝ}
    {A U D V X Y:Finset ℕ} (hk:k ∈ Icc 1 L)
    (hτ:0 ≤ τ) (hℓ:0 < xab B)
    (hA:A ⊆ xaa B) (hU:U ⊆ xaa B \ A)
    (hAr:xac B L τ C A) (hUr:xac B L τ C U)
    (hDr:xac B L τ C D) (hVr:xac B L τ C V)
    (hXY:(X,Y) ∈ xbx B L k j d f τ C Δ A U D V) :
    A \ X ∈ xau B L k τ A d ∧
    D \ Y ∈ xau B L k τ D f ∧
    Y \ D ∈ xbh B L k V f ∧
    X \ A ∈ (xbJ B L k τ C Δ A
      (∏ p ∈ A \ (A \ X),p) j
      ((∏ p ∈ D \ (D \ Y),p)*(∏ p ∈ Y \ D,p)) d).filter (fun Z => Z ⊆ U):=by
  obtain ⟨hXY,hd,hf,hlarge,hsize,hXsize,hYsize,c,hc,hrel,hcr⟩:=mem_filter.mp hXY
  obtain ⟨hX,hY⟩:=mem_product.mp hXY
  have hZA:=xcs hX
  have hYV:=xcs hY
  have hZP:X \ A ⊆ xaa B:=hZA.trans (hU.trans sdiff_subset)
  have hXP:X ⊆ xaa B:=
    (mem_powerset.mp (mem_filter.mp hX).1).trans (union_subset hA (hU.trans sdiff_subset))
  have hepos:0 < (∏ p ∈ A \ (A \ X),p:ℕ):=
    prod_pos (fun p hp => (xan B p (hA ((Finset.mem_sdiff.mp hp).1))).pos)
  have her:(0:ℝ) < (∏ p ∈ A \ (A \ X),p:ℕ):=by exact_mod_cast hepos
  have hzpos:0 < (∏ p ∈ X \ A,p:ℕ):=
    prod_pos (fun p hp => (xan B p (hZP hp)).pos)
  have hdecomp:=xcW A X
  have hydecomp:=xcW D Y
  let e:=(∏ p ∈ A \ (A \ X),p:ℕ)
  let b:=(∏ p ∈ D \ (D \ Y),p:ℕ)*(∏ p ∈ Y \ D,p:ℕ)
  let z:=(∏ p ∈ X \ A,p:ℕ)
  have heq:e*z+j*c = b:=by
    dsimp only [e,b,z]
    rw [← hdecomp,← hydecomp]
    exact hrel
  have hbound:b ≤ 2*(e*z:ℕ):=by
    dsimp only [e,b,z]
    rw [← hdecomp,← hydecomp]
    exact hsize
  have hlo:xbm e b ≤ (z:ℝ):=by
    apply (div_le_iff₀ (by positivity:(0:ℝ) < 2*e)).mpr
    have hr:(b:ℝ) ≤ 2*((e:ℝ)*z):=by exact_mod_cast hbound
    change (b:ℝ) ≤ (z:ℝ)*(2*e)
    nlinarith
  have hhi:(z:ℝ) ≤ 4*xbm e b:=by
    have hr:(e:ℝ)*z ≤ b:=by exact_mod_cast (by omega:e*z ≤ b)
    calc
      _ ≤ (2*(b:ℝ))/(e:ℝ):=(le_div_iff₀ her).mpr (by nlinarith [hr,show (0:ℝ) ≤ b from Nat.cast_nonneg b])
      _ = _:=by unfold xbm; ring
  have hactive:(b:ℝ) ≤ Real.exp ((16/5:ℝ)*B) ∧
      Real.exp ((B:ℝ)^((k:ℝ)/L-Δ))/4 ≤ xbm e b:=by
    refine ⟨?_,?_⟩
    · dsimp only [b]
      rwa [← hydecomp]
    · have hl:Real.exp ((B:ℝ)^((k:ℝ)/L-Δ)) ≤ (z:ℝ):=hlarge
      linarith
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [hd] using xcU hk hτ hℓ hAr hUr hX
  · simpa only [hf] using xcU hk hτ hℓ hDr hVr hY
  · exact mem_filter.mpr ⟨mem_powerset.mpr
      ((mem_filter.mp hY).2.2.trans (xbY B _ hYV)),hf⟩
  · apply mem_filter.mpr
    refine ⟨?_,hZA⟩
    change X \ A ∈ xbJ B L k τ C Δ A e j b d
    rw [xbJ,if_pos hactive]
    apply mem_filter.mpr
    refine ⟨xci.mpr ⟨hZP,hd,hlo,hhi,c,hc,heq,hcr⟩,
      hZA.trans hU,?_,(mem_filter.mp hX).2.2⟩
    have hdiv:z ∣ ∏ p ∈ X,p:=prod_dvd_prod_of_subset _ _ id sdiff_subset
    have hprodpos:0 < ∏ p ∈ X,p:=prod_pos (fun p hp => (xan B p (hXP hp)).pos)
    exact (show (z:ℝ) ≤ (∏ p ∈ X,p:ℕ) by exact_mod_cast Nat.le_of_dvd hprodpos hdiv).trans hXsize
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xhN {B L k j d f:ℕ} {τ C Δ:ℝ}
    (A U D V:Finset ℕ) (hk:k ∈ Icc 1 L)
    (hτ:0 ≤ τ) (hℓ:0 < xab B)
    (hA:A ⊆ xaa B) (hU:U ⊆ xaa B \ A)
    (hAr:xac B L τ C A) (hUr:xac B L τ C U)
    (hDr:xac B L τ C D) (hVr:xac B L τ C V) :
    (xbx B L k j d f τ C Δ A U D V).card ≤
      ∑ Oa ∈ xau B L k τ A d,
        ∑ Od ∈ xau B L k τ D f,
          ∑ Y ∈ xbh B L k V f,
            ((xbJ B L k τ C Δ A (∏ p ∈ A \ Oa,p) j
              ((∏ p ∈ D \ Od,p)*(∏ p ∈ Y,p)) d).filter (fun Z => Z ⊆ U)).card:=by
  let E:=xau B L k τ A d
  let F:=xau B L k τ D f
  let P:=xbh B L k V f
  let target:=E.sigma (fun Oa => F.sigma (fun Od => P.sigma (fun Y =>
    (xbJ B L k τ C Δ A (∏ p ∈ A \ Oa,p) j
      ((∏ p ∈ D \ Od,p)*(∏ p ∈ Y,p)) d).filter (fun Z => Z ⊆ U))))
  let enc:(Finset ℕ × Finset ℕ) → Σ _:Finset ℕ,Σ _:Finset ℕ,Σ _:Finset ℕ,Finset ℕ:=
    fun XY => ⟨A \ XY.1,⟨D \ XY.2,⟨XY.2 \ D,XY.1 \ A⟩⟩⟩
  have hmap (XY:Finset ℕ × Finset ℕ)
      (hXY:XY ∈ xbx B L k j d f τ C Δ A U D V):enc XY ∈ target:=by
    have hh:=xhO hk hτ hℓ hA hU hAr hUr hDr hVr hXY
    simpa only [target,enc,E,F,P,mem_sigma] using hh
  have hinj:Set.InjOn enc (xbx B L k j d f τ C Δ A U D V):=by
    intro XY _ ZW _ he
    have h₁:=congrArg (fun t:Σ _:Finset ℕ,Σ _:Finset ℕ,Σ _:Finset ℕ,Finset ℕ => t.1) he
    have h₂:=congrArg (fun t:Σ _:Finset ℕ,Σ _:Finset ℕ,Σ _:Finset ℕ,Finset ℕ => t.2.1) he
    have h₃:=congrArg (fun t:Σ _:Finset ℕ,Σ _:Finset ℕ,Σ _:Finset ℕ,Finset ℕ => t.2.2.1) he
    have h₄:=congrArg (fun t:Σ _:Finset ℕ,Σ _:Finset ℕ,Σ _:Finset ℕ,Finset ℕ => t.2.2.2) he
    change A \ XY.1 = A \ ZW.1 at h₁
    change D \ XY.2 = D \ ZW.2 at h₂
    change XY.2 \ D = ZW.2 \ D at h₃
    change XY.1 \ A = ZW.1 \ A at h₄
    apply Prod.ext
    · ext p
      have h₁:=Finset.ext_iff.mp h₁ p
      have h₄:=Finset.ext_iff.mp h₄ p
      simp only [Finset.mem_sdiff] at *
      tauto
    · ext p
      have h₂:=Finset.ext_iff.mp h₂ p
      have h₃:=Finset.ext_iff.mp h₃ p
      simp only [Finset.mem_sdiff] at *
      tauto
  have hc:=card_le_card_of_injOn enc hmap hinj
  simpa only [target,card_sigma,E,F,P] using hc
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xbL (B L k j:ℕ) (τ C Δ:ℝ)
    (A U D V:Finset ℕ):Finset (Finset ℕ × Finset ℕ):=
  ((xax B L k τ C A U).product
    (xax B L k τ C D V)).filter (fun XY =>
      Real.exp ((B:ℝ)^((k:ℝ)/L-Δ)) ≤ (∏ p ∈ XY.1 \ A,p:ℕ) ∧
      (∏ p ∈ XY.2,p:ℕ) ≤ 2*(∏ p ∈ XY.1,p:ℕ) ∧
      ((∏ p ∈ XY.1,p:ℕ):ℝ) ≤ Real.exp ((16/5:ℝ)*B) ∧
      ((∏ p ∈ XY.2,p:ℕ):ℝ) ≤ Real.exp ((16/5:ℝ)*B) ∧
      ∃ c:ℕ,0 < c ∧ (∏ p ∈ XY.1,p)+j*c = (∏ p ∈ XY.2,p) ∧
        xac B L τ C (xaH B c))
theorem xfv (B L k j d f:ℕ) (τ C Δ:ℝ)
    (A U D V:Finset ℕ) :
    (xbL B L k j τ C Δ A U D V).filter
      (fun XY => ((XY.1 \ A).card,(XY.2 \ D).card) = (d,f)) =
        xbx B L k j d f τ C Δ A U D V:=by
  ext XY
  simp only [xbL,xbx,mem_filter,Prod.mk.injEq]
  tauto
theorem xfu {B L k j:ℕ} {τ C Δ:ℝ}
    (A U D V:Finset ℕ) (hk:k ∈ Icc 1 L)
    (hτ:τ ≤ 1/2) (hℓ:0 ≤ xab B)
    (hU:xac B L τ C U) (hV:xac B L τ C V) :
    (xbL B L k j τ C Δ A U D V).card =
      ∑ d ∈ range (⌊xab B⌋₊+1),∑ f ∈ range (⌊xab B⌋₊+1),
        (xbx B L k j d f τ C Δ A U D V).card:=by
  let N:=⌊xab B⌋₊+1
  have hmap (XY:Finset ℕ × Finset ℕ)
      (hXY:XY ∈ xbL B L k j τ C Δ A U D V) :
      ((XY.1 \ A).card,(XY.2 \ D).card) ∈ (range N).product (range N):=by
    obtain ⟨hX,hY⟩:=mem_product.mp (mem_filter.mp hXY).1
    apply mem_product.mpr
    constructor
    · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
        (xcT hk hτ hℓ hU hX)))
    · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
        (xcT hk hτ hℓ hV hY)))
  have hh:=card_eq_sum_card_fiberwise hmap
  rw [Finset.product_eq_sprod,sum_product] at hh
  simpa only [xfv] using hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xdk (B L T H M:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xag M → ℝ) (i k:Fin M) :
    xaL B L T H M τ C S χ i k =
      xaL B L T H M τ C S χ k i:=by
  unfold xaL xcy
  apply sum_congr rfl
  intro e _
  dsimp only
  split_ifs <;> simp_all
theorem xdj (B L T H M:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xag M → ℝ) (i:Fin M) :
    xaL B L T H M τ C S χ i i = 0:=by
  unfold xaL xcy
  apply sum_eq_zero
  intro e _
  have hord:=(xcO.mp e.property).2.1
  dsimp only
  by_cases hi:i = e.val.1.1 <;> by_cases hk:i = e.val.1.2
  · have hh:e.val.1.1 = e.val.1.2:=hi.symm.trans hk
    rw [hh] at hord
    exact False.elim (lt_irrefl _ hord)
  all_goals simp [hi,hk,ne_of_lt hord,Ne.symm (ne_of_lt hord)]
theorem xib (B L T H M:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xag M → ℝ)
    (hχ : ∀ e,0 ≤ χ e) (i k:Fin M) :
    0 ≤ xaL B L T H M τ C S χ i k:=by
  unfold xaL
  apply xgw
  intro e
  exact xgy B L τ C S χ hχ e.val
theorem xia {B L T H M:ℕ} {τ C:ℝ}
    (S R:Fin M → Finset ℕ) (χ:xag M → ℝ)
    (i k:Fin M) (hi:S i = R i) (hk:S k = R k) :
    xaL B L T H M τ C S χ i k =
      xaL B L T H M τ C R χ i k:=by
  have hf (i k:Fin M) (hik:i < k) (hi:S i = R i) (hk:S k = R k) :
      xaL B L T H M τ C S χ i k =
        xaL B L T H M τ C R χ i k:=by
    rw [xcM B L T H τ C S χ i k hik,
      xcM B L T H τ C R χ i k hik]
    simp_rw [xdg]
    rw [hi,hk]
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact hf i k hik hi hk
  · rw [xdj,xdj]
  · rw [xdk B L T H M τ C S χ,
      xdk B L T H M τ C R χ]
    exact hf k i hki hk hi
noncomputable def xaG (B L T H M:ℕ) (τ C:ℝ)
    (χ:xag M → ℝ) (i k:Fin M) (a b:Finset ℕ):ℝ:=
  xaL B L T H M τ C (Function.update (fun _ => a) k b) χ i k
theorem xcA (B L T H M:ℕ) (τ C:ℝ)
    (χ:xag M → ℝ) (i:Fin M) (a b:Finset ℕ) :
    xaG B L T H M τ C χ i i a b = 0:=
  xdj _ _ _ _ _ _ _ _ _ _
theorem xdh (B L T H M:ℕ) (τ C:ℝ)
    (χ:xag M → ℝ) (i k:Fin M) (a b:Finset ℕ) :
    xaG B L T H M τ C χ i k a b =
      xaG B L T H M τ C χ k i b a:=by
  by_cases h:i = k
  · subst k
    rw [xcA,xcA]
  · unfold xaG
    rw [xdk]
    apply xia <;> simp [h,Ne.symm h]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xgz
    (hM:PublishedInputs.xah)
    {L:ℕ} (hL:1 ≤ L) {τ:ℝ} (hτ:0 ≤ τ) (hτsmall:τ ≤ xaN) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (M:ℕ) (S:Fin M → Finset ℕ)
      (χ:xag M → ℝ),(∀ e,χ e ≤ 1) →
      ∀ e,xbd B L τ C S χ e ≤ (B:ℝ)^(-(22/100:ℝ)):=by
  let ε:=(1-5*xas τ-(22/100:ℝ))/12
  have hm:=(xkh hτsmall).2.2
  have hε:0 < ε:=by dsimp [ε]; linarith
  have hexp:5*(xas τ+ε)+ε-1 ≤ -(22/100:ℝ):=by
    dsimp [ε]
    linarith
  obtain ⟨K,hK,hroot⟩:=xek hM
  have hgrow:=((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K
  filter_upwards [xjh hL hτ hε,hroot,hgrow,eventually_gt_atTop 1]
    with B hcap hroot hgrow hB
  intro C M S χ hχ e
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  let Q:=(B:ℝ)^(xas τ+ε)
  have hQ:0 ≤ Q:=Real.rpow_nonneg (Nat.cast_nonneg B) _
  have hpair (n:ℕ) (R:Finset ℕ) :
      xav B L τ C n*xao B L τ C R ≤ Q*Q:=
    mul_le_mul ((hcap C).2 n) ((hcap C).1 R)
      (xca B L τ C R) hQ
  let W:=xav B L τ C (xbc e)*
      xao B L τ C (S e.1.1 \ e.2.1)*
      (xav B L τ C (xbb e)*
        xao B L τ C (S e.1.2 \ e.2.2))*
      xav B L τ C (xaw e)
  have hW:0 ≤ W:=by
    dsimp [W]
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (xaZ _ _ _ _ _) (xca _ _ _ _ _))
      (mul_nonneg (xaZ _ _ _ _ _) (xca _ _ _ _ _)))
      (xaZ _ _ _ _ _)
  have hcapW:W ≤ Q^5:=by
    have hh:=mul_le_mul (mul_le_mul (hpair (xbc e) (S e.1.1 \ e.2.1))
      (hpair (xbb e) (S e.1.2 \ e.2.2))
      (mul_nonneg (xaZ _ _ _ _ _) (xca _ _ _ _ _))
      (mul_nonneg hQ hQ)) ((hcap C).2 (xaw e))
      (xaZ _ _ _ _ _) (by positivity)
    exact hh.trans_eq (by ring)
  rw [xdg]
  change W/(B:ℝ)*χ e*xaY B L τ C ≤ _
  calc
    _ ≤ W/(B:ℝ)*xaY B L τ C:=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (div_nonneg hW hB0.le) (hχ e))
        (xcn _ _ _ _)
    _ ≤ (Q^5/(B:ℝ))*(B:ℝ)^ε:=
      mul_le_mul (div_le_div_of_nonneg_right hcapW hB0.le) ((hroot L τ C).trans hgrow)
        (xcn _ _ _ _) (by positivity)
    _ = (B:ℝ)^(5*(xas τ+ε)+ε-1):=by
      have hp:(B:ℝ)^(5*(xas τ+ε)+ε-1) =
          ((B:ℝ)^(xas τ+ε))^5*(B:ℝ)^ε/(B:ℝ):=by
        calc
          _ = (B:ℝ)^((xas τ+ε)*5+ε)/(B:ℝ):=by
            rw [Real.rpow_sub hB0,Real.rpow_one]
            congr 2
            ring
          _ = ((B:ℝ)^((xas τ+ε)*5)*(B:ℝ)^ε)/(B:ℝ):=by
            rw [Real.rpow_add hB0]
          _ = _:=by
            rw [Real.rpow_mul hB0.le]
            norm_num
      rw [hp]
      dsimp [Q]
      ring
    _ ≤ _:=Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hB.le) hexp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def xaV (B L T H:ℕ) (τ C:ℝ)
    {M:ℕ} (i k:Fin M) (S R:Finset ℕ):Finset (Finset ℕ × Finset ℕ):=
  ((xaX B L τ C S).product (xaX B L τ C R)).filter
    (fun ab => xaO B L T H τ C ((i,k),ab))
theorem xeu (B L T H M:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xag M → ℝ)
    (i k:Fin M) (hik:i < k) :
    xaL B L T H M τ C S χ i k =
      ∑ ab ∈ xaV B L T H τ C i k (S i) (S k),
        xbd B L τ C S χ ((i,k),ab):=by
  rw [xcM B L T H τ C S χ i k hik]
  simp only [xaV,Finset.sum_filter,Finset.product_eq_sprod,Finset.sum_product]
theorem xic
    (hM:PublishedInputs.xah)
    {L:ℕ} (hL:1 ≤ L) {τ:ℝ} (hτ:0 ≤ τ) (hτsmall:τ ≤ xaN) :
    ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M:ℕ) (S:Fin M → Finset ℕ)
      (χ:xag M → ℝ),(∀ e,0 ≤ χ e ∧ χ e ≤ 1) →
      ∀ i k:Fin M,i < k →
      (xaL B L T H M τ C S χ i k)^2 ≤
        (B:ℝ)^(-(22/100:ℝ))*
          (xaV B L T H τ C i k (S i) (S k)).card*
          xaL B L T H M τ C S χ i k:=by
  filter_upwards [xgz hM hL hτ hτsmall] with B hcap
  intro C T H M S χ hχ i k hik
  have hnn:=xib B L T H M τ C S χ (fun e => (hχ e).1) i k
  have hbound:xaL B L T H M τ C S χ i k ≤
      (B:ℝ)^(-(22/100:ℝ))*
        (xaV B L T H τ C i k (S i) (S k)).card:=by
    rw [xeu B L T H M τ C S χ i k hik]
    calc
      _ ≤ ∑ _ab ∈ xaV B L T H τ C i k (S i) (S k),
          (B:ℝ)^(-(22/100:ℝ)):=
        sum_le_sum (fun ab _ => hcap C M S χ (fun e => (hχ e).2) ((i,k),ab))
      _ = _:=by simp [mul_comm]
  nlinarith [mul_le_mul_of_nonneg_right hbound hnn]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def xbu (B L T H:ℕ) (τ C:ℝ)
    {M:ℕ} (i k:Fin M) (A D U V:Finset ℕ):Finset (Finset ℕ × Finset ℕ):=
  (xaV B L T H τ C i k (A ∪ U) (D ∪ V)).filter
    (fun ab => ab.1 \ A ⊆ primePrefix B ((3:ℝ)/L) (ab.1 \ A) ∧
      ab.2 \ D ⊆ primePrefix B ((3:ℝ)/L) (ab.2 \ D))
theorem xjC (B L T H:ℕ) (τ C:ℝ)
    {M:ℕ} (i k:Fin M) (A D U V:Finset ℕ) :
    xbu B L T H τ C i k A D U V ⊆
      (xax B L 3 τ C A U).product
        (xax B L 3 τ C D V):=by
  intro ab hab
  obtain ⟨hab,hadd⟩:=mem_filter.mp hab
  have hm:=mem_product.mp (mem_filter.mp hab).1
  have ha:=xbM.mp hm.1
  have hd:=xbM.mp hm.2
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ha.1,ha.2.1,hadd.1⟩,
    mem_filter.mpr ⟨mem_powerset.mpr hd.1,hd.2.1,hadd.2⟩⟩
noncomputable def xbO (L:ℕ) (τ:ℝ):ℝ:=
  ((6:ℝ)/L+4*τ)*Real.log 2+2*xaQ τ
theorem xjz {B L T H:ℕ} {τ C:ℝ}
    {M:ℕ} (i k:Fin M) (A D U V:Finset ℕ) (hL:3 ≤ L)
    (hτ:0 < τ) (hτsmall:τ ≤ 1/100) (hℓ:0 ≤ xab B)
    (hA:xac B L τ C A) (hD:xac B L τ C D)
    (hU:xac B L τ C U) (hV:xac B L τ C V) :
    ((xbu B L T H τ C i k A D U V).card:ℝ) ≤
      Real.exp (xbO L τ*xab B):=by
  have ha:=xeN (k:=3) A U (by omega) (by simp; omega) hτ hτsmall hℓ hA hU
  have hd:=xeN (k:=3) D V (by omega) (by simp; omega) hτ hτsmall hℓ hD hV
  have hc:((xbu B L T H τ C i k A D U V).card:ℝ) ≤
      (xax B L 3 τ C A U).card*
        (xax B L 3 τ C D V).card:=by
    exact_mod_cast (card_le_card (xjC B L T H τ C i k A D U V)).trans_eq
      (by rw [Finset.product_eq_sprod,card_product])
  refine hc.trans ((mul_le_mul ha hd (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  unfold xbO
  ring
theorem xjD {L:ℕ} {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ 1/100):0 ≤ xbO L τ:=by
  unfold xbO
  exact add_nonneg (mul_nonneg (add_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _))
    (mul_nonneg (by norm_num) hτ)) (Real.log_nonneg (by norm_num)))
    (mul_nonneg (by norm_num) (xeh hτ hτsmall))
theorem xjB {L:ℕ} (hL:3 ≤ L)
    {τ:ℝ} (hτ:0 < τ) (hτsmall:τ ≤ 1/100) :
    ∀ᶠ B:ℕ in atTop,∀ (T H M:ℕ) (C:ℝ) (i k:Fin M) (A D U V:Finset ℕ),
      xac B L τ C A → xac B L τ C D →
      xac B L τ C U → xac B L τ C V →
      ((xbu B L T H τ C i k A D U V).card:ℝ) ≤
        (B:ℝ)^(xbO L τ):=by
  filter_upwards [xcf,eventually_gt_atTop 0] with B hℓ hB
  intro T H M C i k A D U V hA hD hU hV
  have h:=xjz (T:=T) (H:=H) i k A D U V hL hτ hτsmall hℓ.1 hA hD hU hV
  refine h.trans ?_
  rw [Real.rpow_def_of_pos (by exact_mod_cast hB:(0:ℝ) < B)]
  exact Real.exp_le_exp.mpr (by
    nlinarith [mul_le_mul_of_nonneg_left hℓ.2 (xjD hτ.le hτsmall (L:=L))])
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
private theorem xdZ {B T c b:ℕ} (hB:5 ≤ B)
    (hT:(T:ℝ) ≤ Real.exp B) (hc:(c:ℝ) ≤ Real.exp (2*B))
    (hb:b ≤ 2*T*c):(b:ℝ) ≤ Real.exp ((16/5:ℝ)*B):=by
  have hB' : (5:ℝ) ≤ B:=by exact_mod_cast hB
  have htwo:(2:ℝ) ≤ Real.exp ((B:ℝ)/5):=by
    linarith [Real.add_one_le_exp ((B:ℝ)/5)]
  calc
    (b:ℝ) ≤ 2*T*c:=by exact_mod_cast hb
    _ ≤ 2*Real.exp (B:ℝ)*Real.exp (2*B):=
      mul_le_mul (mul_le_mul_of_nonneg_left hT (by norm_num)) hc
        (Nat.cast_nonneg _) (by positivity)
    _ = 2*Real.exp (3*(B:ℝ)):=by rw [mul_assoc,← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp ((B:ℝ)/5)*Real.exp (3*B):=
      mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
    _ = _:=by rw [← Real.exp_add]; congr 1; ring
theorem xgB
    {B L T H M:ℕ} {τ C:ℝ} (hB:5 ≤ B) (hL:3 ≤ L)
    (hT:(T:ℝ) ≤ Real.exp B) (i t:Fin M) (A D U V:Finset ℕ)
    (hA:A ⊆ xaa B) (hD:D ⊆ xaa B)
    (hU:U ⊆ xaa B) (hV:V ⊆ xaa B)
    {ab:Finset ℕ × Finset ℕ}
    (hab:ab ∈ xaV B L T H τ C i t (A ∪ U) (D ∪ V)) :
    ab ∈ xbu B L T H τ C i t A D U V ∨
      ∃ k ∈ Icc 4 L,
        ab ∈ xbL B L k (t.val-i.val) τ C (1/(L:ℝ)) A U D V ∨
        ab.swap ∈ xbK B L k (t.val-i.val) τ C (1/(L:ℝ)) D V A U:=by
  obtain ⟨hm,he⟩:=mem_filter.mp hab
  obtain ⟨ha,hd⟩:=mem_product.mp hm
  have ha':=xbM.mp ha
  have hd':=xbM.mp hd
  have hZ:ab.1 \ A ⊆ xaa B:=
    sdiff_subset.trans (ha'.1.trans (union_subset hA hU))
  have hY:ab.2 \ D ⊆ xaa B:=
    sdiff_subset.trans (hd'.1.trans (union_subset hD hV))
  rcases xfp hL hZ hY with hs | ⟨k,hk,hz,hy,hl⟩
  · exact Or.inl (mem_filter.mpr ⟨hab,hs⟩)
  · right
    let e:xag M:=((i,t),ab)
    have he' : xaO B L T H τ C e:=he
    have hcsize:=(xgP he').2
    obtain ⟨_,_,_,hc,hrel,_,_,_,_,hcr,_,_,hlo,hhi,hdlo,hdhi⟩:=he'
    have hsizea:=xdZ hB hT hcsize hhi
    have hsized:=xdZ hB hT hcsize hdhi
    have hratiod:xbb e ≤ 2*xbc e:=
      hdhi.trans (by simpa only [mul_assoc] using Nat.mul_le_mul_left 2 hlo)
    have hgeq:((k:ℝ)-1)/L = (k:ℝ)/L-1/(L:ℝ):=by ring
    rw [hgeq] at hl
    have haReg:ab.1 ∈ xax B L k τ C A U:=
      mem_filter.mpr ⟨mem_powerset.mpr ha'.1,ha'.2.1,hz⟩
    have hdReg:ab.2 ∈ xax B L k τ C D V:=
      mem_filter.mpr ⟨mem_powerset.mpr hd'.1,hd'.2.1,hy⟩
    dsimp only [e,xbc,xbb,xcx] at hrel hsizea hsized hratiod
    refine ⟨k,hk,?_⟩
    rcases hl with hl | hl
    · left
      exact mem_filter.mpr ⟨mem_product.mpr ⟨haReg,hdReg⟩,
        hl,hratiod,hsizea,hsized,xaw e,hc,hrel.symm,hcr⟩
    · right
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hdReg,haReg⟩,
        hl,hratiod,hsized,hsizea,xaw e,hc,hrel,hcr⟩
theorem xgC
    {B L T H M:ℕ} {τ C:ℝ} (hB:5 ≤ B) (hL:3 ≤ L)
    (hT:(T:ℝ) ≤ Real.exp B) (i t:Fin M) (A D U V:Finset ℕ)
    (hA:A ⊆ xaa B) (hD:D ⊆ xaa B)
    (hU:U ⊆ xaa B) (hV:V ⊆ xaa B) :
    (xaV B L T H τ C i t (A ∪ U) (D ∪ V)).card ≤
      (xbu B L T H τ C i t A D U V).card +
      ∑ k ∈ Icc 4 L,
        ((xbL B L k (t.val-i.val) τ C (1/(L:ℝ)) A U D V).card +
         (xbK B L k (t.val-i.val) τ C (1/(L:ℝ)) D V A U).card):=by
  let lo:=fun k => xbL B L k (t.val-i.val) τ C (1/(L:ℝ)) A U D V
  let hi:=fun k => xbK B L k (t.val-i.val) τ C (1/(L:ℝ)) D V A U
  have hsub:xaV B L T H τ C i t (A ∪ U) (D ∪ V) ⊆
      xbu B L T H τ C i t A D U V ∪
        (Icc 4 L).biUnion (fun k => lo k ∪ (hi k).image Prod.swap):=by
    intro ab hab
    rcases xgB hB hL hT i t A D U V hA hD hU hV hab with hs | ⟨k,hk,hh⟩
    · exact mem_union_left _ hs
    · apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨k,hk,?_⟩
      rcases hh with hl | hh
      · exact mem_union_left _ hl
      · exact mem_union_right _ (mem_image.mpr ⟨ab.swap,hh,Prod.swap_swap ab⟩)
  calc
    _ ≤ (xbu B L T H τ C i t A D U V ∪
        (Icc 4 L).biUnion (fun k => lo k ∪ (hi k).image Prod.swap)).card:=card_le_card hsub
    _ ≤ (xbu B L T H τ C i t A D U V).card +
        ((Icc 4 L).biUnion (fun k => lo k ∪ (hi k).image Prod.swap)).card:=card_union_le _ _
    _ ≤ (xbu B L T H τ C i t A D U V).card +
        ∑ k ∈ Icc 4 L,((lo k).card+(hi k).card):=by
      apply Nat.add_le_add_left
      exact card_biUnion_le.trans (sum_le_sum (fun k _ => (card_union_le _ _).trans
        (Nat.add_le_add_left card_image_le _)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xcV (B:ℕ) (A:Finset ℕ) :
    0 ≤ xaB B A:=by
  apply mul_nonneg (Real.rpow_nonneg (by unfold xaj; positivity) _)
  apply prod_nonneg
  intro p hp
  have hp2:(2:ℝ) ≤ p:=by
    exact_mod_cast (xan B p (Finset.mem_sdiff.mp hp).1).two_le
  exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xfh {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B) (F:Finset ℕ → ℝ) :
    (∑ S ∈ (xaa B).powerset,if A ⊆ S then
      xae (xaa B) (fun p => 1/(p:ℝ)) S*
        xar B (S \ A)*F S else 0) =
      xaB B A/(∏ p ∈ A,p:ℕ)*
        ∑ R ∈ (xaa B \ A).powerset,
          xae (xaa B \ A)
            (fun p => 1/(2*(p:ℝ)-1)) R*F (A ∪ R):=by
  have hh:=xkl hA (fun R => F (A ∪ R))
  rw [← hh]
  apply sum_congr rfl
  intro S _
  split_ifs with hs
  · rw [union_sdiff_of_subset hs]
  · rfl
theorem xki {B:ℕ} {A D:Finset ℕ}
    (hA:A ⊆ xaa B) (hD:D ⊆ xaa B)
    (F:Finset ℕ → Finset ℕ → ℝ) :
    (∑ S ∈ (xaa B).powerset,∑ R ∈ (xaa B).powerset,
      if A ⊆ S ∧ D ⊆ R then
        xae (xaa B) (fun p => 1/(p:ℝ)) S*
        xae (xaa B) (fun p => 1/(p:ℝ)) R*
        xar B (S \ A)*xar B (R \ D)*F S R else 0) =
      (xaB B A/(∏ p ∈ A,p:ℕ))*
      (xaB B D/(∏ p ∈ D,p:ℕ))*
        ∑ U ∈ (xaa B \ A).powerset,
          ∑ V ∈ (xaa B \ D).powerset,
            xae (xaa B \ A) (fun p => 1/(2*(p:ℝ)-1)) U*
            xae (xaa B \ D) (fun p => 1/(2*(p:ℝ)-1)) V*
            F (A ∪ U) (D ∪ V):=by
  let G (S:Finset ℕ):=∑ R ∈ (xaa B).powerset,if D ⊆ R then
    xae (xaa B) (fun p => 1/(p:ℝ)) R*
      xar B (R \ D)*F S R else 0
  have hfirst:(∑ S ∈ (xaa B).powerset,∑ R ∈ (xaa B).powerset,
      if A ⊆ S ∧ D ⊆ R then
        xae (xaa B) (fun p => 1/(p:ℝ)) S*
        xae (xaa B) (fun p => 1/(p:ℝ)) R*
        xar B (S \ A)*xar B (R \ D)*F S R else 0) =
      ∑ S ∈ (xaa B).powerset,if A ⊆ S then
        xae (xaa B) (fun p => 1/(p:ℝ)) S*
          xar B (S \ A)*G S else 0:=by
    apply sum_congr rfl
    intro S _
    by_cases hs:A ⊆ S
    · rw [if_pos hs]
      dsimp [G]
      rw [mul_sum]
      apply sum_congr rfl
      intro R _
      by_cases hr:D ⊆ R <;> simp only [hs,hr,and_self,true_and,ite_true,ite_false,mul_zero]
      ring
    · simp only [hs,false_and,ite_false,sum_const_zero]
  rw [hfirst,xfh hA G]
  have hsecond (S:Finset ℕ):G S =
      xaB B D/(∏ p ∈ D,p:ℕ)*
        ∑ V ∈ (xaa B \ D).powerset,
          xae (xaa B \ D) (fun p => 1/(2*(p:ℝ)-1)) V*
            F S (D ∪ V):=xfh hD (F S)
  simp_rw [hsecond,mul_sum]
  apply sum_congr rfl
  intro U _
  apply sum_congr rfl
  intro V _
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xal (B L:ℕ) (τ C:ℝ) (A:Finset ℕ)
    (F:Finset ℕ → ℝ):ℝ:=
  ∑ U ∈ (xaa B \ A).powerset,
    xae (xaa B \ A) (fun p => 1/(2*(p:ℝ)-1)) U *
      if xac B L τ C U then F U else 0
theorem xeT (B:ℕ) (A U:Finset ℕ)
    (hU:U ∈ (xaa B \ A).powerset) :
    0 ≤ xae (xaa B \ A) (fun p => 1/(2*(p:ℝ)-1)) U:=by
  apply xbv (mem_powerset.mp hU)
  intro p hp
  have hp2:(2:ℝ) ≤ p:=by
    exact_mod_cast (xan B p (Finset.mem_sdiff.mp hp).1).two_le
  exact ⟨div_nonneg (by norm_num) (by linarith),(div_le_one (by linarith:(0:ℝ) < 2*p-1)).mpr (by linarith)⟩
theorem xeQ {B L:ℕ} {τ C:ℝ} {A:Finset ℕ}
    {F G:Finset ℕ → ℝ}
    (h : ∀ U ∈ (xaa B \ A).powerset,
      xac B L τ C U → F U ≤ G U) :
    xal B L τ C A F ≤ xal B L τ C A G:=by
  apply sum_le_sum
  intro U hU
  apply mul_le_mul_of_nonneg_left _ (xeT B A U hU)
  split_ifs with hr
  · exact h U hU hr
  · rfl
theorem xcS {B L:ℕ} {τ C K:ℝ} {A:Finset ℕ}
    (hK:0 ≤ K) {F:Finset ℕ → ℝ}
    (h : ∀ U ∈ (xaa B \ A).powerset,
      xac B L τ C U → F U ≤ K) :
    xal B L τ C A F ≤ K:=by
  calc
    _ ≤ ∑ U ∈ (xaa B \ A).powerset,
        xae (xaa B \ A) (fun p => 1/(2*(p:ℝ)-1)) U*K:=by
      apply sum_le_sum
      intro U hU
      apply mul_le_mul_of_nonneg_left _ (xeT B A U hU)
      split_ifs with hr
      · exact h U hU hr
      · exact hK
    _ = K:=by rw [← sum_mul,xct,one_mul]
theorem xeP (B L:ℕ) (τ C:ℝ) (A:Finset ℕ)
    (F G:Finset ℕ → ℝ) :
    xal B L τ C A (fun U => F U+G U) =
      xal B L τ C A F+xal B L τ C A G:=by
  unfold xal
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro U _
  split_ifs <;> ring
theorem xjc {ι:Type*} (B L:ℕ) (τ C:ℝ) (A:Finset ℕ)
    (s:Finset ι) (F:ι → Finset ℕ → ℝ) :
    xal B L τ C A (fun U => ∑ i ∈ s,F i U) =
      ∑ i ∈ s,xal B L τ C A (F i):=by
  unfold xal
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  rw [← mul_sum]
  congr 1
  split_ifs <;> simp_all
theorem xjb (B L:ℕ) (τ C:ℝ) (A D:Finset ℕ)
    (F:Finset ℕ → Finset ℕ → ℝ) :
    xal B L τ C A (fun U => xal B L τ C D (F U)) =
      xal B L τ C D (fun V => xal B L τ C A (fun U => F U V)):=by
  unfold xal
  have he (A D:Finset ℕ) (F:Finset ℕ → Finset ℕ → ℝ) :
      (∑ U ∈ (xaa B \ A).powerset,
        xae (xaa B \ A) (fun p => 1/(2*(p:ℝ)-1)) U *
          if xac B L τ C U then
            ∑ V ∈ (xaa B \ D).powerset,
              xae (xaa B \ D) (fun p => 1/(2*(p:ℝ)-1)) V *
                if xac B L τ C V then F U V else 0
          else 0) =
      ∑ U ∈ (xaa B \ A).powerset,∑ V ∈ (xaa B \ D).powerset,
        xae (xaa B \ A) (fun p => 1/(2*(p:ℝ)-1)) U *
        xae (xaa B \ D) (fun p => 1/(2*(p:ℝ)-1)) V *
          if xac B L τ C U ∧ xac B L τ C V then F U V else 0:=by
    apply sum_congr rfl
    intro U _
    by_cases hU:xac B L τ C U
    · simp only [hU,ite_true,true_and,mul_sum]
      apply sum_congr rfl
      intro V _
      ring
    · simp [hU]
  rw [he,he,sum_comm]
  apply sum_congr rfl
  intro V _
  apply sum_congr rfl
  intro U _
  simp only [and_comm]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xcr (B L k j d f:ℕ) (τ C Δ:ℝ)
    (A D V:Finset ℕ):ℝ:=
  ∑ U ∈ (xaa B \ A).powerset,
    xae (xaa B \ A) (fun p => 1/(2*(p:ℝ)-1)) U *
      if xac B L τ C U then
        ((xbx B L k j d f τ C Δ A U D V).card:ℝ) else 0
theorem xjU {B L k j d f:ℕ} {τ C Δ:ℝ}
    (A D V:Finset ℕ) (hk:k ∈ Icc 1 L)
    (hτ:0 ≤ τ) (hℓ:0 < xab B)
    (hA:A ⊆ xaa B)
    (hAr:xac B L τ C A) (hDr:xac B L τ C D)
    (hVr:xac B L τ C V) :
    xcr B L k j d f τ C Δ A D V ≤
      ∑ Oa ∈ xau B L k τ A d,
        ∑ Od ∈ xau B L k τ D f,
          ∑ Y ∈ xbh B L k V f,
            xbp B L τ C A
              (xbJ B L k τ C Δ A (∏ p ∈ A \ Oa,p) j
                ((∏ p ∈ D \ Od,p)*(∏ p ∈ Y,p)) d):=by
  let μ:=fun U => xae (xaa B \ A) (fun p => 1/(2*(p:ℝ)-1)) U
  let E:=xau B L k τ A d
  let F:=xau B L k τ D f
  let P:=xbh B L k V f
  let G:=fun Oa Od Y => xbJ B L k τ C Δ A (∏ p ∈ A \ Oa,p) j
    ((∏ p ∈ D \ Od,p)*(∏ p ∈ Y,p)) d
  have hmass (U:Finset ℕ) (hU:U ∈ (xaa B \ A).powerset):0 ≤ μ U:=by
    apply xbv (mem_powerset.mp hU)
    intro p hp
    have hprime:=xan B p (Finset.mem_sdiff.mp hp).1
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast hprime.two_le
    constructor
    · apply div_nonneg (by norm_num)
      linarith
    · apply (div_le_one (by linarith:(0:ℝ) < 2*p-1)).mpr
      linarith
  have hpoint (U:Finset ℕ) (hU:U ∈ (xaa B \ A).powerset) :
      μ U*(if xac B L τ C U then
        ((xbx B L k j d f τ C Δ A U D V).card:ℝ) else 0) ≤
      ∑ Oa ∈ E,∑ Od ∈ F,∑ Y ∈ P,
        μ U*(if xac B L τ C U then (((G Oa Od Y).filter (fun Z => Z ⊆ U)).card:ℝ) else 0):=by
    by_cases hUr:xac B L τ C U
    · simp only [hUr,ite_true]
      have hc:((xbx B L k j d f τ C Δ A U D V).card:ℝ) ≤
          ∑ Oa ∈ E,∑ Od ∈ F,∑ Y ∈ P,(((G Oa Od Y).filter (fun Z => Z ⊆ U)).card:ℝ):=by
        exact_mod_cast xhN A U D V hk hτ hℓ hA (mem_powerset.mp hU) hAr hUr hDr hVr
      simpa only [mul_sum] using mul_le_mul_of_nonneg_left hc (hmass U hU)
    · simp [hUr]
  calc
    _ ≤ ∑ U ∈ (xaa B \ A).powerset,
        ∑ Oa ∈ E,∑ Od ∈ F,∑ Y ∈ P,
          μ U*(if xac B L τ C U then (((G Oa Od Y).filter (fun Z => Z ⊆ U)).card:ℝ) else 0):=
      sum_le_sum hpoint
    _ = _:=by
      rw [sum_comm]
      apply sum_congr rfl
      intro Oa _
      rw [sum_comm]
      apply sum_congr rfl
      intro Od _
      rw [sum_comm]
      rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xcd (B L k j:ℕ) (τ C Δ:ℝ)
    (A D V:Finset ℕ):ℝ:=
  ∑ U ∈ (xaa B \ A).powerset,
    xae (xaa B \ A) (fun p => 1/(2*(p:ℝ)-1)) U *
      if xac B L τ C U then
        ((xbL B L k j τ C Δ A U D V).card:ℝ) else 0
theorem xjQ {B L k j:ℕ} {τ C Δ:ℝ}
    (A D V:Finset ℕ) (hk:k ∈ Icc 1 L)
    (hτ:τ ≤ 1/2) (hℓ:0 ≤ xab B)
    (hV:xac B L τ C V) :
    xcd B L k j τ C Δ A D V =
      ∑ d ∈ range (⌊xab B⌋₊+1),∑ f ∈ range (⌊xab B⌋₊+1),
        xcr B L k j d f τ C Δ A D V:=by
  unfold xcd xcr
  calc
    _ = ∑ U ∈ (xaa B \ A).powerset,
        ∑ d ∈ range (⌊xab B⌋₊+1),∑ f ∈ range (⌊xab B⌋₊+1),
          xae (xaa B \ A) (fun p => 1/(2*(p:ℝ)-1)) U *
            if xac B L τ C U then
              ((xbx B L k j d f τ C Δ A U D V).card:ℝ) else 0:=by
      apply sum_congr rfl
      intro U _
      by_cases hU:xac B L τ C U
      · simp only [hU,ite_true,← mul_sum]
        have hc:((xbL B L k j τ C Δ A U D V).card:ℝ) =
            ∑ d ∈ range (⌊xab B⌋₊+1),∑ f ∈ range (⌊xab B⌋₊+1),
              ((xbx B L k j d f τ C Δ A U D V).card:ℝ):=by
          exact_mod_cast xfu A U D V hk hτ hℓ hU hV
        rw [hc]
      · simp [hU]
    _ = _:=by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xcq (B L k j d f:ℕ) (τ C Δ:ℝ)
    (A D V:Finset ℕ):ℝ:=
  ∑ U ∈ (xaa B \ A).powerset,
    xae (xaa B \ A) (fun p => 1/(2*(p:ℝ)-1)) U *
      if xac B L τ C U then
        ((xbw B L k j d f τ C Δ A U D V).card:ℝ) else 0
theorem xjT {B L k j d f:ℕ} {τ C Δ:ℝ}
    (A D V:Finset ℕ) (hk:k ∈ Icc 1 L)
    (hτ:0 ≤ τ) (hℓ:0 < xab B)
    (hA:A ⊆ xaa B)
    (hAr:xac B L τ C A) (hDr:xac B L τ C D)
    (hVr:xac B L τ C V) :
    xcq B L k j d f τ C Δ A D V ≤
      ∑ Oa ∈ xau B L k τ A d,
        ∑ Od ∈ xau B L k τ D f,
          ∑ Y ∈ xbh B L k V f,
            xbp B L τ C A
              (xbI B L k τ C Δ A (∏ p ∈ A \ Oa,p) j
                ((∏ p ∈ D \ Od,p)*(∏ p ∈ Y,p)) d):=by
  let μ:=fun U => xae (xaa B \ A) (fun p => 1/(2*(p:ℝ)-1)) U
  let E:=xau B L k τ A d
  let F:=xau B L k τ D f
  let P:=xbh B L k V f
  let G:=fun Oa Od Y => xbI B L k τ C Δ A (∏ p ∈ A \ Oa,p) j
    ((∏ p ∈ D \ Od,p)*(∏ p ∈ Y,p)) d
  have hmass (U:Finset ℕ) (hU:U ∈ (xaa B \ A).powerset):0 ≤ μ U:=by
    apply xbv (mem_powerset.mp hU)
    intro p hp
    have hprime:=xan B p (Finset.mem_sdiff.mp hp).1
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast hprime.two_le
    constructor
    · apply div_nonneg (by norm_num)
      linarith
    · apply (div_le_one (by linarith:(0:ℝ) < 2*p-1)).mpr
      linarith
  have hpoint (U:Finset ℕ) (hU:U ∈ (xaa B \ A).powerset) :
      μ U*(if xac B L τ C U then
        ((xbw B L k j d f τ C Δ A U D V).card:ℝ) else 0) ≤
      ∑ Oa ∈ E,∑ Od ∈ F,∑ Y ∈ P,
        μ U*(if xac B L τ C U then (((G Oa Od Y).filter (fun Z => Z ⊆ U)).card:ℝ) else 0):=by
    by_cases hUr:xac B L τ C U
    · simp only [hUr,ite_true]
      have hc:((xbw B L k j d f τ C Δ A U D V).card:ℝ) ≤
          ∑ Oa ∈ E,∑ Od ∈ F,∑ Y ∈ P,(((G Oa Od Y).filter (fun Z => Z ⊆ U)).card:ℝ):=by
        exact_mod_cast xhL A U D V hk hτ hℓ hA (mem_powerset.mp hU) hAr hUr hDr hVr
      simpa only [mul_sum] using mul_le_mul_of_nonneg_left hc (hmass U hU)
    · simp [hUr]
  calc
    _ ≤ ∑ U ∈ (xaa B \ A).powerset,
        ∑ Oa ∈ E,∑ Od ∈ F,∑ Y ∈ P,
          μ U*(if xac B L τ C U then (((G Oa Od Y).filter (fun Z => Z ⊆ U)).card:ℝ) else 0):=
      sum_le_sum hpoint
    _ = _:=by
      rw [sum_comm]
      apply sum_congr rfl
      intro Oa _
      rw [sum_comm]
      apply sum_congr rfl
      intro Od _
      rw [sum_comm]
      rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xcc (B L k j:ℕ) (τ C Δ:ℝ)
    (A D V:Finset ℕ):ℝ:=
  ∑ U ∈ (xaa B \ A).powerset,
    xae (xaa B \ A) (fun p => 1/(2*(p:ℝ)-1)) U *
      if xac B L τ C U then
        ((xbK B L k j τ C Δ A U D V).card:ℝ) else 0
theorem xjP {B L k j:ℕ} {τ C Δ:ℝ}
    (A D V:Finset ℕ) (hk:k ∈ Icc 1 L)
    (hτ:τ ≤ 1/2) (hℓ:0 ≤ xab B)
    (hV:xac B L τ C V) :
    xcc B L k j τ C Δ A D V =
      ∑ d ∈ range (⌊xab B⌋₊+1),∑ f ∈ range (⌊xab B⌋₊+1),
        xcq B L k j d f τ C Δ A D V:=by
  unfold xcc xcq
  calc
    _ = ∑ U ∈ (xaa B \ A).powerset,
        ∑ d ∈ range (⌊xab B⌋₊+1),∑ f ∈ range (⌊xab B⌋₊+1),
          xae (xaa B \ A) (fun p => 1/(2*(p:ℝ)-1)) U *
            if xac B L τ C U then
              ((xbw B L k j d f τ C Δ A U D V).card:ℝ) else 0:=by
      apply sum_congr rfl
      intro U _
      by_cases hU:xac B L τ C U
      · simp only [hU,ite_true,← mul_sum]
        have hc:((xbK B L k j τ C Δ A U D V).card:ℝ) =
            ∑ d ∈ range (⌊xab B⌋₊+1),∑ f ∈ range (⌊xab B⌋₊+1),
              ((xbw B L k j d f τ C Δ A U D V).card:ℝ):=by
          exact_mod_cast xfs A U D V hk hτ hℓ hU hV
        rw [hc]
      · simp [hU]
    _ = _:=by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xdu (B L T H:ℕ) (τ C:ℝ)
    {M:ℕ} (i t:Fin M) (A D:Finset ℕ):ℝ:=
  xal B L τ C A (fun U => xal B L τ C D (fun V =>
    ((xaV B L T H τ C i t (A ∪ U) (D ∪ V)).card:ℝ)))
theorem xjS
    {B L T H M:ℕ} {τ C K:ℝ} (hB:5 ≤ B) (hL:3 ≤ L)
    (hT:(T:ℝ) ≤ Real.exp B) (i t:Fin M) (A D:Finset ℕ)
    (hA:A ⊆ xaa B) (hD:D ⊆ xaa B) (hK:0 ≤ K)
    (hsmall : ∀ U V:Finset ℕ,xac B L τ C U → xac B L τ C V →
      ((xbu B L T H τ C i t A D U V).card:ℝ) ≤ K) :
    xdu B L T H τ C i t A D ≤ K +
      ∑ k ∈ Icc 4 L,
        (xal B L τ C D (fun V =>
          xcd B L k (t.val-i.val) τ C (1/(L:ℝ)) A D V) +
        xal B L τ C A (fun U =>
          xcc B L k (t.val-i.val) τ C (1/(L:ℝ)) D A U)):=by
  let small:=fun U V => ((xbu B L T H τ C i t A D U V).card:ℝ)
  let lo:=fun k U V => ((xbL B L k (t.val-i.val) τ C (1/(L:ℝ)) A U D V).card:ℝ)
  let hi:=fun k U V => ((xbK B L k (t.val-i.val) τ C (1/(L:ℝ)) D V A U).card:ℝ)
  have hpoint (U:Finset ℕ) (hU:U ∈ (xaa B \ A).powerset)
      (V:Finset ℕ) (hV:V ∈ (xaa B \ D).powerset) :
      ((xaV B L T H τ C i t (A ∪ U) (D ∪ V)).card:ℝ) ≤
        small U V+∑ k ∈ Icc 4 L,(lo k U V+hi k U V):=by
    dsimp only [small,lo,hi]
    exact_mod_cast xgC (H:=H) (τ:=τ) (C:=C) hB hL hT i t A D U V
      hA hD ((mem_powerset.mp hU).trans sdiff_subset) ((mem_powerset.mp hV).trans sdiff_subset)
  calc
    _ ≤ xal B L τ C A (fun U => xal B L τ C D
        (fun V => small U V+∑ k ∈ Icc 4 L,(lo k U V+hi k U V))):=by
      apply xeQ
      intro U hU _
      apply xeQ
      intro V hV _
      exact hpoint U hU V hV
    _ = xal B L τ C A (fun U => xal B L τ C D (small U)) +
        ∑ k ∈ Icc 4 L,
          (xal B L τ C A (fun U => xal B L τ C D (lo k U)) +
          xal B L τ C A (fun U => xal B L τ C D (hi k U))):=by
      simp_rw [xeP,xjc]
      simp_rw [xeP]
    _ ≤ K+∑ k ∈ Icc 4 L,
          (xal B L τ C A (fun U => xal B L τ C D (lo k U)) +
          xal B L τ C A (fun U => xal B L τ C D (hi k U))):=by
      apply add_le_add _ le_rfl
      apply xcS hK
      intro U _ hUr
      apply xcS hK
      intro V _ hVr
      exact hsmall U V hUr hVr
    _ = _:=by
      congr 1
      apply sum_congr rfl
      intro k _
      rw [xjb B L τ C A D (lo k)]
      rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
noncomputable def xbg:ℝ:=2*Real.log 2-1-xaD
noncomputable def xaE (Δ δ τ ε:ℝ):ℝ:=
  3*Δ+2*δ+(Real.log 2-Real.log (2*δ))*τ+5*ε+2*xaQ τ
theorem xch:0 < xbg ∧
    xbg < (233/1000:ℝ):=by
  unfold xbg xaD
  constructor <;> linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]
theorem xes {g Δ δ τ ε ℓ:ℝ} {d f:ℕ}
    (hg:0 ≤ g) (hg1:g ≤ 1) (hδ:0 ≤ δ) :
    xaI g Δ δ τ ε ℓ d+
      ((g/2)*Real.binEntropy (2*min ((d:ℝ)/(g*ℓ)) (1/2))+ε+xaQ τ)+
      ((g/2)*Real.binEntropy (2*min ((f:ℝ)/(g*ℓ)) (1/2))+ε+xaQ τ)+
      ((g/2)*Real.binEntropy (2*min ((f:ℝ)/(g*ℓ)) (1/2))+ε) ≤
        xbg+xaE Δ δ τ ε:=by
  have hd:=Real.binEntropy_le_log_two (p:=2*min ((d:ℝ)/(g*ℓ)) (1/2))
  have hf:=Real.binEntropy_le_log_two (p:=2*min ((f:ℝ)/(g*ℓ)) (1/2))
  have hsum:=mul_le_mul_of_nonneg_left (add_le_add hd hf) hg
  have hb:=mul_le_mul_of_nonneg_right hg1 xch.1.le
  have hδg:=mul_le_mul_of_nonneg_right hg1 hδ
  unfold xaI xbg xaE at *
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xhW
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {L k:ℕ} (hk:k ∈ Icc 1 L) {g Δ δ ε:ℝ}
    (hkg:(k:ℝ)/L = g) (hg:0 < g) (hg1:g ≤ 1)
    (hΔ:0 < Δ) (hgap:2*Δ < g)
    (hδ:0 < δ) (hδ1:δ ≤ 1/2) (hε:0 < ε) :
    ∃ τ₀:ℝ,0 < τ₀ ∧ ∀ τ:ℝ,0 < τ → τ ≤ τ₀ →
      ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
        ∀ (C:ℝ) (A D V:Finset ℕ) (j d f:ℕ),
          A ⊆ xaa B → D ⊆ xaa B → V ⊆ xaa B →
          xac B L τ C A → xac B L τ C D → xac B L τ C V →
          (∏ p ∈ A,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) →
          0 < j → j ≤ xad B → (j:ℝ) ≤ (B:ℝ)^2 →
          xcr B L k j d f τ C Δ A D V ≤
            K/(j:ℝ)*((A.card:ℝ)+1)*((D.card:ℝ)+1)*((V.card:ℝ)+1)*
              Real.exp ((xbg+xaE Δ δ τ ε)*xab B):=by
  obtain ⟨τa,hτa,henv⟩:=xeF hk hε
  obtain ⟨τb,hτb,hpre⟩:=xeM hk hε
  refine ⟨min τa (min τb 1),lt_min hτa (lt_min hτb (by norm_num)),?_⟩
  intro τ hτ hτsmall
  have hτa' : τ ≤ τa:=hτsmall.trans (min_le_left _ _)
  have hτb' : τ ≤ τb:=(hτsmall.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hτ1:τ ≤ 1:=(hτsmall.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨K,hK,hactive⟩:=xfj hFord hM hk hkg hg hg1 hΔ hgap hδ hδ1 hτ.le hτ1 hε
  refine ⟨K,hK,?_⟩
  filter_upwards [hactive,xbq.eventually_gt_atTop 0] with B hB hℓ
  intro C A D V j d f hA hD hV hAr hDr hVr hAsize hj hcut hjB
  let ℓ:=xab B
  let E:=xau B L k τ A d
  let F:=xau B L k τ D f
  let P:=xbh B L k V f
  let S:=K/(j:ℝ)*Real.exp (xaI g Δ δ τ ε ℓ d*ℓ)
  have hS:0 ≤ S:=by dsimp only [S]; positivity
  have hpoint (Oa:Finset ℕ) (_hOa:Oa ∈ E) (Od:Finset ℕ) (_hOd:Od ∈ F)
      (Y:Finset ℕ) (hY:Y ∈ P) :
      xbp B L τ C A (xbJ B L k τ C Δ A
        (∏ p ∈ A \ Oa,p) j ((∏ p ∈ D \ Od,p)*(∏ p ∈ Y,p)) d) ≤ S:=by
    have hYsub:Y ⊆ xaa B:=by
      have hy:=mem_powerset.mp (mem_filter.mp hY).1
      have hp:primePrefix B ((k:ℝ)/L) V ⊆ V:=by
        unfold primePrefix
        split_ifs
        · exact filter_subset _ _
        · exact subset_rfl
      exact (hy.trans hp).trans hV
    have he0:0 < (∏ p ∈ A \ Oa,p:ℕ):=
      prod_pos (fun p hp => (xan B p (hA (Finset.mem_sdiff.mp hp).1)).pos)
    have hb0:0 < (∏ p ∈ D \ Od,p:ℕ)*(∏ p ∈ Y,p):=mul_pos
      (prod_pos (fun p hp => (xan B p (hD (Finset.mem_sdiff.mp hp).1)).pos))
      (prod_pos (fun p hp => (xan B p (hYsub hp)).pos))
    have heA:(∏ p ∈ A \ Oa,p:ℕ) ≤ ∏ p ∈ A,p:=
      Nat.le_of_dvd (prod_pos (fun p hp => (xan B p (hA hp)).pos))
        (prod_dvd_prod_of_subset _ _ id sdiff_subset)
    exact hB C A _ j _ d hA hAsize he0 hb0 hj hcut
      (xdH (sdiff_subset.trans hA) hj hcut)
      ((show ((∏ p ∈ A \ Oa,p:ℕ):ℝ) ≤ (∏ p ∈ A,p:ℕ) by exact_mod_cast heA).trans hAsize) hjB
  have hcount:=xjU A D V hk hτ.le hℓ hA hAr hDr hVr
    (j:=j) (d:=d) (f:=f) (Δ:=Δ)
  have hcounts:xcr B L k j d f τ C Δ A D V ≤
      (E.card:ℝ)*F.card*P.card*S:=by
    refine hcount.trans ?_
    calc
      _ ≤ ∑ Oa ∈ E,∑ Od ∈ F,∑ Y ∈ P,S:=by
        apply sum_le_sum
        intro Oa hOa
        apply sum_le_sum
        intro Od hOd
        exact sum_le_sum (fun Y hY => hpoint Oa hOa Od hOd Y hY)
      _ = _:=by simp only [sum_const,nsmul_eq_mul]; ring
  let ea:=(g/2)*Real.binEntropy (2*min ((d:ℝ)/(g*ℓ)) (1/2))+ε+xaQ τ
  let eb:=(g/2)*Real.binEntropy (2*min ((f:ℝ)/(g*ℓ)) (1/2))+ε+xaQ τ
  let ec:=(g/2)*Real.binEntropy (2*min ((f:ℝ)/(g*ℓ)) (1/2))+ε
  have hca:(E.card:ℝ) ≤ ((A.card:ℝ)+1)*Real.exp (ea*ℓ):=by
    have hh:=henv τ hτ hτa' B C A d hℓ hAr
    rwa [hkg] at hh
  have hcb:(F.card:ℝ) ≤ ((D.card:ℝ)+1)*Real.exp (eb*ℓ):=by
    have hh:=henv τ hτ hτa' B C D f hℓ hDr
    rwa [hkg] at hh
  have hcc:(P.card:ℝ) ≤ ((V.card:ℝ)+1)*Real.exp (ec*ℓ):=by
    have hh:=hpre τ hτ.le hτb' B C V f hℓ hVr
    rwa [hkg] at hh
  have hexp:=xes (Δ:=Δ) (τ:=τ) (ε:=ε)
    (ℓ:=ℓ) (d:=d) (f:=f) hg.le hg1 hδ.le
  have hprod:=mul_le_mul (mul_le_mul hca hcb (Nat.cast_nonneg _)
    (mul_nonneg (by positivity) (Real.exp_pos _).le)) hcc (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
        (mul_nonneg (by positivity) (Real.exp_pos _).le))
  refine hcounts.trans ((mul_le_mul_of_nonneg_right hprod hS).trans ?_)
  have heq:Real.exp (ea*ℓ)*Real.exp (eb*ℓ)*Real.exp (ec*ℓ)*
      Real.exp (xaI g Δ δ τ ε ℓ d*ℓ) =
      Real.exp ((xaI g Δ δ τ ε ℓ d+ea+eb+ec)*ℓ):=by
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  calc
    _ = K/(j:ℝ)*((A.card:ℝ)+1)*((D.card:ℝ)+1)*((V.card:ℝ)+1)*
        (Real.exp (ea*ℓ)*Real.exp (eb*ℓ)*Real.exp (ec*ℓ)*
          Real.exp (xaI g Δ δ τ ε ℓ d*ℓ)):=by dsimp only [S]; ring
    _ = K/(j:ℝ)*((A.card:ℝ)+1)*((D.card:ℝ)+1)*((V.card:ℝ)+1)*
        Real.exp ((xaI g Δ δ τ ε ℓ d+ea+eb+ec)*ℓ):=by rw [heq]
    _ ≤ _:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hexp hℓ.le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xhT
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {L k:ℕ} (hk:k ∈ Icc 1 L) {g Δ δ ε:ℝ}
    (hkg:(k:ℝ)/L = g) (hg:0 < g) (hg1:g ≤ 1)
    (hΔ:0 < Δ) (hgap:2*Δ < g)
    (hδ:0 < δ) (hδ1:δ ≤ 1/2) (hε:0 < ε) :
    ∃ τ₀:ℝ,0 < τ₀ ∧ ∀ τ:ℝ,0 < τ → τ ≤ τ₀ →
      ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
        ∀ (C:ℝ) (A D V:Finset ℕ) (j d f:ℕ),
          A ⊆ xaa B → D ⊆ xaa B → V ⊆ xaa B →
          xac B L τ C A → xac B L τ C D → xac B L τ C V →
          (∏ p ∈ A,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) →
          0 < j → j ≤ xad B → (j:ℝ) ≤ (B:ℝ)^2 →
          xcq B L k j d f τ C Δ A D V ≤
            K/(j:ℝ)*((A.card:ℝ)+1)*((D.card:ℝ)+1)*((V.card:ℝ)+1)*
              Real.exp ((xbg+xaE Δ δ τ ε)*xab B):=by
  obtain ⟨τa,hτa,henv⟩:=xeF hk hε
  obtain ⟨τb,hτb,hpre⟩:=xeM hk hε
  refine ⟨min τa (min τb 1),lt_min hτa (lt_min hτb (by norm_num)),?_⟩
  intro τ hτ hτsmall
  have hτa' : τ ≤ τa:=hτsmall.trans (min_le_left _ _)
  have hτb' : τ ≤ τb:=(hτsmall.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hτ1:τ ≤ 1:=(hτsmall.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨K,hK,hactive⟩:=xfi hFord hM hk hkg hg hg1 hΔ hgap hδ hδ1 hτ.le hτ1 hε
  refine ⟨K,hK,?_⟩
  filter_upwards [hactive,xbq.eventually_gt_atTop 0] with B hB hℓ
  intro C A D V j d f hA hD hV hAr hDr hVr hAsize hj hcut hjB
  let ℓ:=xab B
  let E:=xau B L k τ A d
  let F:=xau B L k τ D f
  let P:=xbh B L k V f
  let S:=K/(j:ℝ)*Real.exp (xaI g Δ δ τ ε ℓ d*ℓ)
  have hS:0 ≤ S:=by dsimp only [S]; positivity
  have hpoint (Oa:Finset ℕ) (_hOa:Oa ∈ E) (Od:Finset ℕ) (_hOd:Od ∈ F)
      (Y:Finset ℕ) (hY:Y ∈ P) :
      xbp B L τ C A (xbI B L k τ C Δ A
        (∏ p ∈ A \ Oa,p) j ((∏ p ∈ D \ Od,p)*(∏ p ∈ Y,p)) d) ≤ S:=by
    have hYsub:Y ⊆ xaa B:=by
      have hy:=mem_powerset.mp (mem_filter.mp hY).1
      have hp:primePrefix B ((k:ℝ)/L) V ⊆ V:=by
        unfold primePrefix
        split_ifs
        · exact filter_subset _ _
        · exact subset_rfl
      exact (hy.trans hp).trans hV
    have he0:0 < (∏ p ∈ A \ Oa,p:ℕ):=
      prod_pos (fun p hp => (xan B p (hA (Finset.mem_sdiff.mp hp).1)).pos)
    have hb0:0 < (∏ p ∈ D \ Od,p:ℕ)*(∏ p ∈ Y,p):=mul_pos
      (prod_pos (fun p hp => (xan B p (hD (Finset.mem_sdiff.mp hp).1)).pos))
      (prod_pos (fun p hp => (xan B p (hYsub hp)).pos))
    have heA:(∏ p ∈ A \ Oa,p:ℕ) ≤ ∏ p ∈ A,p:=
      Nat.le_of_dvd (prod_pos (fun p hp => (xan B p (hA hp)).pos))
        (prod_dvd_prod_of_subset _ _ id sdiff_subset)
    exact hB C A _ j _ d hA hAsize he0 hb0 hj hcut
      (xdH (sdiff_subset.trans hA) hj hcut)
      ((show ((∏ p ∈ A \ Oa,p:ℕ):ℝ) ≤ (∏ p ∈ A,p:ℕ) by exact_mod_cast heA).trans hAsize) hjB
  have hcount:=xjT A D V hk hτ.le hℓ hA hAr hDr hVr
    (j:=j) (d:=d) (f:=f) (Δ:=Δ)
  have hcounts:xcq B L k j d f τ C Δ A D V ≤
      (E.card:ℝ)*F.card*P.card*S:=by
    refine hcount.trans ?_
    calc
      _ ≤ ∑ Oa ∈ E,∑ Od ∈ F,∑ Y ∈ P,S:=by
        apply sum_le_sum
        intro Oa hOa
        apply sum_le_sum
        intro Od hOd
        exact sum_le_sum (fun Y hY => hpoint Oa hOa Od hOd Y hY)
      _ = _:=by simp only [sum_const,nsmul_eq_mul]; ring
  let ea:=(g/2)*Real.binEntropy (2*min ((d:ℝ)/(g*ℓ)) (1/2))+ε+xaQ τ
  let eb:=(g/2)*Real.binEntropy (2*min ((f:ℝ)/(g*ℓ)) (1/2))+ε+xaQ τ
  let ec:=(g/2)*Real.binEntropy (2*min ((f:ℝ)/(g*ℓ)) (1/2))+ε
  have hca:(E.card:ℝ) ≤ ((A.card:ℝ)+1)*Real.exp (ea*ℓ):=by
    have hh:=henv τ hτ hτa' B C A d hℓ hAr
    rwa [hkg] at hh
  have hcb:(F.card:ℝ) ≤ ((D.card:ℝ)+1)*Real.exp (eb*ℓ):=by
    have hh:=henv τ hτ hτa' B C D f hℓ hDr
    rwa [hkg] at hh
  have hcc:(P.card:ℝ) ≤ ((V.card:ℝ)+1)*Real.exp (ec*ℓ):=by
    have hh:=hpre τ hτ.le hτb' B C V f hℓ hVr
    rwa [hkg] at hh
  have hexp:=xes (Δ:=Δ) (τ:=τ) (ε:=ε)
    (ℓ:=ℓ) (d:=d) (f:=f) hg.le hg1 hδ.le
  have hprod:=mul_le_mul (mul_le_mul hca hcb (Nat.cast_nonneg _)
    (mul_nonneg (by positivity) (Real.exp_pos _).le)) hcc (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
        (mul_nonneg (by positivity) (Real.exp_pos _).le))
  refine hcounts.trans ((mul_le_mul_of_nonneg_right hprod hS).trans ?_)
  have heq:Real.exp (ea*ℓ)*Real.exp (eb*ℓ)*Real.exp (ec*ℓ)*
      Real.exp (xaI g Δ δ τ ε ℓ d*ℓ) =
      Real.exp ((xaI g Δ δ τ ε ℓ d+ea+eb+ec)*ℓ):=by
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  calc
    _ = K/(j:ℝ)*((A.card:ℝ)+1)*((D.card:ℝ)+1)*((V.card:ℝ)+1)*
        (Real.exp (ea*ℓ)*Real.exp (eb*ℓ)*Real.exp (ec*ℓ)*
          Real.exp (xaI g Δ δ τ ε ℓ d*ℓ)):=by dsimp only [S]; ring
    _ = K/(j:ℝ)*((A.card:ℝ)+1)*((D.card:ℝ)+1)*((V.card:ℝ)+1)*
        Real.exp ((xaI g Δ δ τ ε ℓ d+ea+eb+ec)*ℓ):=by rw [heq]
    _ ≤ _:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hexp hℓ.le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem xjE (L:ℕ) :
    Tendsto (xbO L) (𝓝 0) (𝓝 ((6:ℝ)/L*Real.log 2)):=by
  change Tendsto (fun τ:ℝ => ((6:ℝ)/L+4*τ)*Real.log 2+2*xaQ τ) _ _
  have hh:=(((tendsto_const_nhds (x:=(6:ℝ)/L)).add (tendsto_id.const_mul (4:ℝ))).mul_const (Real.log 2)).add
    (xei.const_mul (2:ℝ))
  simpa [xbO] using hh
theorem xjA {L:ℕ} (hL:3 ≤ L)
    {τ:ℝ} (hτ:0 < τ) (hτsmall:τ ≤ xaN)
    (he:xbO L τ ≤ 8/1000) :
    ∀ᶠ B:ℕ in atTop,∀ (T H M:ℕ) (C:ℝ) (i k:Fin M) (A D U V:Finset ℕ),
      xac B L τ C A → xac B L τ C D →
      xac B L τ C U → xac B L τ C V →
      ((xbu B L T H τ C i k A D U V).card:ℝ) ≤
        (B:ℝ)^(8/1000:ℝ):=by
  have hsmall:τ ≤ 1/100:=hτsmall.trans (by norm_num [xaN])
  filter_upwards [xjB hL hτ hsmall,eventually_ge_atTop 1] with B hB hB1
  intro T H M C i k A D U V hA hD hU hV
  exact (hB T H M C i k A D U V hA hD hU hV).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hB1) he)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem xhP (Δ δ ε:ℝ) :
    Tendsto (fun τ:ℝ => xaE Δ δ τ ε) (𝓝 0) (𝓝 (3*Δ+2*δ+5*ε)):=by
  have h:=(((tendsto_const_nhds (x:=3*Δ+2*δ)).add
    (tendsto_id.const_mul (Real.log 2-Real.log (2*δ)))).add_const (5*ε)).add
      (xei.const_mul 2)
  simpa [xaE] using h
theorem xhp {L:ℕ} (hL:10000 ≤ L)
    {cap:ℝ} (hcap:0 < cap) :
    ∃ τ:ℝ,0 < τ ∧ τ ≤ cap ∧ τ ≤ xaN ∧
      xbO L τ < 8/1000 ∧
      xaE (1/(L:ℝ)) (1/200) τ (1/1000) < 4/100:=by
  have hLr:(10000:ℝ) ≤ L:=by exact_mod_cast hL
  have hlog:Real.log 2 ≤ 1:=by linarith [Real.log_two_lt_d9]
  have hsmall:(6:ℝ)/L*Real.log 2 < 8/1000:=by
    have hd:(6:ℝ)/L ≤ 6/10000:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) hLr
    have hp:0 ≤ (6:ℝ)/L:=div_nonneg (by norm_num) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hlog hp]
  have hlarge:3*(1/(L:ℝ))+2*(1/200:ℝ)+5*(1/1000) < 4/100:=by
    have hd:(1:ℝ)/L ≤ 1/10000:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) hLr
    linarith
  have hnear:=((xjE L).eventually (Iio_mem_nhds hsmall)).and
    ((xhP (1/(L:ℝ)) (1/200) (1/1000)).eventually (Iio_mem_nhds hlarge))
  obtain ⟨r,hr,hball⟩:=Metric.eventually_nhds_iff.mp hnear
  let τ:=min (r/2) (min cap xaN)
  have hτ:0 < τ:=lt_min (by positivity) (lt_min hcap xjt)
  have hτr:τ < r:=(min_le_left _ _).trans_lt (by linarith)
  have hp:=hball (show dist τ 0 < r by simpa only [Real.dist_eq,sub_zero,abs_of_pos hτ] using hτr)
  exact ⟨τ,hτ,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _),hp.1,hp.2⟩
theorem xig {c:ℝ} (hc:0 < c) :
    Tendsto (fun B:ℝ => (Real.log B+1)^3/B^c) atTop (𝓝 0):=by
  have ht:Tendsto (fun B:ℝ => 8*(Real.log B)^3/B^c) atTop (𝓝 0):=by
    simpa only [Real.rpow_natCast,mul_zero,mul_div_assoc] using
      (xdl (3:ℕ) hc).const_mul 8
  apply squeeze_zero' _ _ ht
  · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℝ)] with B hlog hB
    positivity
  · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℝ)] with B hlog hB
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hB.le _)
    have hh:Real.log B+1 ≤ 2*Real.log B:=by linarith
    have hp:=pow_le_pow_left₀ (by linarith:0 ≤ Real.log B+1) hh 3
    nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xep {Δ δ τ ε:ℝ}
    (hΔ:0 ≤ Δ) (hδ:0 < δ) (hδ1:δ ≤ 1/2)
    (hτ:0 ≤ τ) (hτ1:τ ≤ 1/100) (hε:0 ≤ ε) :
    0 ≤ xaE Δ δ τ ε:=by
  have hlog:Real.log (2*δ) ≤ 0:=Real.log_nonpos (by positivity) (by linarith)
  have hdiff:0 ≤ Real.log 2-Real.log (2*δ):=by
    have hh:=Real.log_nonneg (by norm_num:(1:ℝ) ≤ 2)
    linarith
  have hhigh:=xeh hτ hτ1
  unfold xaE
  positivity
noncomputable def xaJ (K η ν:ℝ) (B:ℕ):ℝ:=
  (K/η)*(Real.log B+1)^3/(B:ℝ)^((32/100:ℝ)-ν)
theorem xeo {K η ν:ℝ} (hν:ν < 32/100) :
    Tendsto (xaJ K η ν) atTop (𝓝 0):=by
  have hh:=((xig (sub_pos.mpr hν)).comp
    tendsto_natCast_atTop_atTop).const_mul (K/η)
  unfold xaJ
  simpa only [mul_zero,mul_div_assoc,Function.comp_apply] using hh
theorem xhU
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {L k:ℕ} (hk:k ∈ Icc 1 L) {g Δ δ ε η:ℝ}
    (hkg:(k:ℝ)/L = g) (hg:0 < g) (hg1:g ≤ 1)
    (hΔ:0 < Δ) (hgap:2*Δ < g)
    (hδ:0 < δ) (hδ1:δ ≤ 1/2) (hε:0 < ε) (hη:0 < η) :
    ∃ τ₀:ℝ,0 < τ₀ ∧ ∀ τ:ℝ,0 < τ → τ ≤ τ₀ →
      xaE Δ δ τ ε < 4/100 →
      ∃ K:ℝ,0 < K ∧
        Tendsto (xaJ K η (xbg+xaE Δ δ τ ε)) atTop (𝓝 0) ∧
        ∀ᶠ B:ℕ in atTop,
        ∀ (C:ℝ) (A D V:Finset ℕ) (j d f:ℕ),
          A ⊆ xaa B → D ⊆ xaa B → V ⊆ xaa B →
          xac B L τ C A → xac B L τ C D → xac B L τ C V →
          (∏ p ∈ A,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) →
          0 < j → j ≤ xad B → (j:ℝ) ≤ (B:ℝ)^2 →
          η*(B:ℝ)^(32/100:ℝ) ≤ j →
          xcq B L k j d f τ C Δ A D V ≤
            xaJ K η (xbg+xaE Δ δ τ ε) B:=by
  obtain ⟨τ₁,hτ₁,hbound⟩:=xhT hFord hM hk hkg hg hg1 hΔ hgap hδ hδ1 hε
  refine ⟨min τ₁ (1/1000),lt_min hτ₁ (by norm_num),?_⟩
  intro τ hτ hτsmall hloss
  have hτ₁' : τ ≤ τ₁:=hτsmall.trans (min_le_left _ _)
  have hτsmall' : τ ≤ 1/1000:=hτsmall.trans (min_le_right _ _)
  obtain ⟨K,hK,hestimate⟩:=hbound τ hτ hτ₁'
  let ν:=xbg+xaE Δ δ τ ε
  have hν:ν < 32/100:=by
    have hh:=xch.2
    dsimp only [ν]
    linarith
  have hν0:0 ≤ ν:=add_nonneg xch.1.le
    (xep hΔ.le hδ hδ1 hτ.le (by linarith) hε.le)
  refine ⟨K,hK,xeo hν,?_⟩
  filter_upwards [hestimate,xcf,eventually_gt_atTop 1] with B hB hℓB hB1
  intro C A D V j d f hA hD hV hAr hDr hVr hAsize hj hcut hjB hjlow
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hj0:(0:ℝ) < j:=by exact_mod_cast hj
  have hlog:0 ≤ Real.log B:=Real.log_nonneg (by exact_mod_cast hB1.le)
  have hL:1 ≤ L:=(mem_Icc.mp hk).1.trans (mem_Icc.mp hk).2
  have hcard (R:Finset ℕ) (hR:xac B L τ C R):(R.card:ℝ)+1 ≤ Real.log B+1:=by
    have hh:=hR.total_upper hL
    have hc:(1/2+τ)*xab B ≤ xab B:=by
      have hm:=mul_le_mul_of_nonneg_right (show 1/2+τ ≤ (1:ℝ) by linarith) hℓB.1
      simpa only [one_mul] using hm
    linarith [hh.trans hc,hℓB.2]
  have hprod:((A.card:ℝ)+1)*((D.card:ℝ)+1)*((V.card:ℝ)+1) ≤ (Real.log B+1)^3:=by
    have hp:=mul_le_mul (mul_le_mul (hcard A hAr) (hcard D hDr) (by positivity) (by positivity))
      (hcard V hVr) (by positivity) (by positivity)
    nlinarith
  have hexp:Real.exp (ν*xab B) ≤ (B:ℝ)^ν:=by
    rw [Real.rpow_def_of_pos hB0]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hℓB.2 hν0]
  have hjinv:K/(j:ℝ) ≤ K/(η*(B:ℝ)^(32/100:ℝ)):=
    div_le_div_of_nonneg_left hK.le (by positivity) hjlow
  have hh:=hB C A D V j d f hA hD hV hAr hDr hVr hAsize hj hcut hjB
  refine hh.trans ?_
  change K/(j:ℝ)*((A.card:ℝ)+1)*((D.card:ℝ)+1)*((V.card:ℝ)+1)*
    Real.exp (ν*xab B) ≤ _
  calc
    _ = (K/(j:ℝ))*(((A.card:ℝ)+1)*((D.card:ℝ)+1)*((V.card:ℝ)+1))*
        Real.exp (ν*xab B):=by ring
    _ ≤ (K/(η*(B:ℝ)^(32/100:ℝ)))*(Real.log B+1)^3*(B:ℝ)^ν:=
      mul_le_mul (mul_le_mul hjinv hprod (by positivity) (by positivity)) hexp
        (Real.exp_pos _).le (by positivity)
    _ = _:=by
      dsimp only [xaJ,ν]
      rw [Real.rpow_sub hB0]
      field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem xhX
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {L k:ℕ} (hk:k ∈ Icc 1 L) {g Δ δ ε η:ℝ}
    (hkg:(k:ℝ)/L = g) (hg:0 < g) (hg1:g ≤ 1)
    (hΔ:0 < Δ) (hgap:2*Δ < g)
    (hδ:0 < δ) (hδ1:δ ≤ 1/2) (hε:0 < ε) (hη:0 < η) :
    ∃ τ₀:ℝ,0 < τ₀ ∧ ∀ τ:ℝ,0 < τ → τ ≤ τ₀ →
      xaE Δ δ τ ε < 4/100 →
      ∃ K:ℝ,0 < K ∧
        Tendsto (xaJ K η (xbg+xaE Δ δ τ ε)) atTop (𝓝 0) ∧
        ∀ᶠ B:ℕ in atTop,
        ∀ (C:ℝ) (A D V:Finset ℕ) (j d f:ℕ),
          A ⊆ xaa B → D ⊆ xaa B → V ⊆ xaa B →
          xac B L τ C A → xac B L τ C D → xac B L τ C V →
          (∏ p ∈ A,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) →
          0 < j → j ≤ xad B → (j:ℝ) ≤ (B:ℝ)^2 →
          η*(B:ℝ)^(32/100:ℝ) ≤ j →
          xcr B L k j d f τ C Δ A D V ≤
            xaJ K η (xbg+xaE Δ δ τ ε) B:=by
  obtain ⟨τ₁,hτ₁,hbound⟩:=xhW hFord hM hk hkg hg hg1 hΔ hgap hδ hδ1 hε
  refine ⟨min τ₁ (1/1000),lt_min hτ₁ (by norm_num),?_⟩
  intro τ hτ hτsmall hloss
  have hτ₁' : τ ≤ τ₁:=hτsmall.trans (min_le_left _ _)
  have hτsmall' : τ ≤ 1/1000:=hτsmall.trans (min_le_right _ _)
  obtain ⟨K,hK,hestimate⟩:=hbound τ hτ hτ₁'
  let ν:=xbg+xaE Δ δ τ ε
  have hν:ν < 32/100:=by
    have hh:=xch.2
    dsimp only [ν]
    linarith
  have hν0:0 ≤ ν:=add_nonneg xch.1.le
    (xep hΔ.le hδ hδ1 hτ.le (by linarith) hε.le)
  refine ⟨K,hK,xeo hν,?_⟩
  filter_upwards [hestimate,xcf,eventually_gt_atTop 1] with B hB hℓB hB1
  intro C A D V j d f hA hD hV hAr hDr hVr hAsize hj hcut hjB hjlow
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hj0:(0:ℝ) < j:=by exact_mod_cast hj
  have hlog:0 ≤ Real.log B:=Real.log_nonneg (by exact_mod_cast hB1.le)
  have hL:1 ≤ L:=(mem_Icc.mp hk).1.trans (mem_Icc.mp hk).2
  have hcard (R:Finset ℕ) (hR:xac B L τ C R):(R.card:ℝ)+1 ≤ Real.log B+1:=by
    have hh:=hR.total_upper hL
    have hc:(1/2+τ)*xab B ≤ xab B:=by
      have hm:=mul_le_mul_of_nonneg_right (show 1/2+τ ≤ (1:ℝ) by linarith) hℓB.1
      simpa only [one_mul] using hm
    linarith [hh.trans hc,hℓB.2]
  have hprod:((A.card:ℝ)+1)*((D.card:ℝ)+1)*((V.card:ℝ)+1) ≤ (Real.log B+1)^3:=by
    have hp:=mul_le_mul (mul_le_mul (hcard A hAr) (hcard D hDr) (by positivity) (by positivity))
      (hcard V hVr) (by positivity) (by positivity)
    nlinarith
  have hexp:Real.exp (ν*xab B) ≤ (B:ℝ)^ν:=by
    rw [Real.rpow_def_of_pos hB0]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hℓB.2 hν0]
  have hjinv:K/(j:ℝ) ≤ K/(η*(B:ℝ)^(32/100:ℝ)):=
    div_le_div_of_nonneg_left hK.le (by positivity) hjlow
  have hh:=hB C A D V j d f hA hD hV hAr hDr hVr hAsize hj hcut hjB
  refine hh.trans ?_
  change K/(j:ℝ)*((A.card:ℝ)+1)*((D.card:ℝ)+1)*((V.card:ℝ)+1)*
    Real.exp (ν*xab B) ≤ _
  calc
    _ = (K/(j:ℝ))*(((A.card:ℝ)+1)*((D.card:ℝ)+1)*((V.card:ℝ)+1))*
        Real.exp (ν*xab B):=by ring
    _ ≤ (K/(η*(B:ℝ)^(32/100:ℝ)))*(Real.log B+1)^3*(B:ℝ)^ν:=
      mul_le_mul (mul_le_mul hjinv hprod (by positivity) (by positivity)) hexp
        (Real.exp_pos _).le (by positivity)
    _ = _:=by
      dsimp only [xaJ,ν]
      rw [Real.rpow_sub hB0]
      field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def xcl (K η ν:ℝ) (B:ℕ):ℝ:=
  (K/η)*(Real.log B+1)^5/(B:ℝ)^((32/100:ℝ)-ν)
theorem xih {c:ℝ} (hc:0 < c) :
    Tendsto (fun B:ℝ => (Real.log B+1)^5/B^c) atTop (𝓝 0):=by
  have ht:Tendsto (fun B:ℝ => 32*(Real.log B)^5/B^c) atTop (𝓝 0):=by
    simpa only [Real.rpow_natCast,mul_zero,mul_div_assoc] using
      (xdl (5:ℕ) hc).const_mul 32
  apply squeeze_zero' _ _ ht
  · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℝ)] with B hlog hB
    positivity
  · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℝ)] with B hlog hB
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hB.le _)
    have hh:Real.log B+1 ≤ 2*Real.log B:=by linarith
    have hp:=pow_le_pow_left₀ (by linarith:0 ≤ Real.log B+1) hh 5
    nlinarith
theorem xdD {K η ν:ℝ} (hν:ν < 32/100) :
    Tendsto (xcl K η ν) atTop (𝓝 0):=by
  have hh:=((xih (sub_pos.mpr hν)).comp
    tendsto_natCast_atTop_atTop).const_mul (K/η)
  unfold xcl
  simpa only [mul_zero,mul_div_assoc,Function.comp_apply] using hh
theorem xfw
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {L k:ℕ} (hk:k ∈ Icc 1 L) {g Δ δ ε η:ℝ}
    (hkg:(k:ℝ)/L = g) (hg:0 < g) (hg1:g ≤ 1)
    (hΔ:0 < Δ) (hgap:2*Δ < g)
    (hδ:0 < δ) (hδ1:δ ≤ 1/2) (hε:0 < ε) (hη:0 < η) :
    ∃ τ₀:ℝ,0 < τ₀ ∧ ∀ τ:ℝ,0 < τ → τ ≤ τ₀ →
      xaE Δ δ τ ε < 4/100 →
      ∃ E:ℕ → ℝ,Tendsto E atTop (𝓝 0) ∧ ∀ᶠ B:ℕ in atTop,
        ∀ (C:ℝ) (A D V:Finset ℕ) (j:ℕ),
          A ⊆ xaa B → D ⊆ xaa B → V ⊆ xaa B →
          xac B L τ C A → xac B L τ C D → xac B L τ C V →
          (∏ p ∈ A,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) →
          0 < j → j ≤ xad B → (j:ℝ) ≤ (B:ℝ)^2 →
          η*(B:ℝ)^(32/100:ℝ) ≤ j →
          xcc B L k j τ C Δ A D V ≤ E B:=by
  obtain ⟨τ₁,hτ₁,hbound⟩:=xhU hFord hM hk hkg hg hg1 hΔ hgap hδ hδ1 hε hη
  refine ⟨min τ₁ (1/2),lt_min hτ₁ (by norm_num),?_⟩
  intro τ hτ hτsmall hloss
  have hτ₁' : τ ≤ τ₁:=hτsmall.trans (min_le_left _ _)
  have hτhalf:τ ≤ 1/2:=hτsmall.trans (min_le_right _ _)
  obtain ⟨K,hK,_,hestimate⟩:=hbound τ hτ hτ₁' hloss
  let ν:=xbg+xaE Δ δ τ ε
  have hν:ν < 32/100:=by
    have hh:=xch.2
    dsimp only [ν]
    linarith
  refine ⟨xcl K η ν,xdD hν,?_⟩
  filter_upwards [hestimate,xcf,eventually_gt_atTop 1] with B hB hℓB hB1
  intro C A D V j hA hD hV hAr hDr hVr hAsize hj hcut hjB hjlow
  rw [xjP A D V hk hτhalf hℓB.1 hVr]
  let N:=⌊xab B⌋₊+1
  have hN:(N:ℝ) ≤ Real.log B+1:=by
    have hh:=Nat.floor_le hℓB.1
    dsimp only [N]
    push_cast
    linarith [hℓB.2]
  have hlog:0 ≤ Real.log B:=Real.log_nonneg (by exact_mod_cast hB1.le)
  have hE:0 ≤ xaJ K η ν B:=by
    unfold xaJ
    positivity
  calc
    _ ≤ ∑ d ∈ range N,∑ f ∈ range N,xaJ K η ν B:=by
      apply sum_le_sum
      intro d _
      apply sum_le_sum
      intro f _
      exact hB C A D V j d f hA hD hV hAr hDr hVr hAsize hj hcut hjB hjlow
    _ = (N:ℝ)^2*xaJ K η ν B:=by
      simp only [sum_const,card_range,nsmul_eq_mul]
      ring
    _ ≤ (Real.log B+1)^2*xaJ K η ν B:=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2) hE
    _ = _:=by unfold xaJ xcl; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem xfx
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {L k:ℕ} (hk:k ∈ Icc 1 L) {g Δ δ ε η:ℝ}
    (hkg:(k:ℝ)/L = g) (hg:0 < g) (hg1:g ≤ 1)
    (hΔ:0 < Δ) (hgap:2*Δ < g)
    (hδ:0 < δ) (hδ1:δ ≤ 1/2) (hε:0 < ε) (hη:0 < η) :
    ∃ τ₀:ℝ,0 < τ₀ ∧ ∀ τ:ℝ,0 < τ → τ ≤ τ₀ →
      xaE Δ δ τ ε < 4/100 →
      ∃ E:ℕ → ℝ,Tendsto E atTop (𝓝 0) ∧ ∀ᶠ B:ℕ in atTop,
        ∀ (C:ℝ) (A D V:Finset ℕ) (j:ℕ),
          A ⊆ xaa B → D ⊆ xaa B → V ⊆ xaa B →
          xac B L τ C A → xac B L τ C D → xac B L τ C V →
          (∏ p ∈ A,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) →
          0 < j → j ≤ xad B → (j:ℝ) ≤ (B:ℝ)^2 →
          η*(B:ℝ)^(32/100:ℝ) ≤ j →
          xcd B L k j τ C Δ A D V ≤ E B:=by
  obtain ⟨τ₁,hτ₁,hbound⟩:=xhX hFord hM hk hkg hg hg1 hΔ hgap hδ hδ1 hε hη
  refine ⟨min τ₁ (1/2),lt_min hτ₁ (by norm_num),?_⟩
  intro τ hτ hτsmall hloss
  have hτ₁' : τ ≤ τ₁:=hτsmall.trans (min_le_left _ _)
  have hτhalf:τ ≤ 1/2:=hτsmall.trans (min_le_right _ _)
  obtain ⟨K,hK,_,hestimate⟩:=hbound τ hτ hτ₁' hloss
  let ν:=xbg+xaE Δ δ τ ε
  have hν:ν < 32/100:=by
    have hh:=xch.2
    dsimp only [ν]
    linarith
  refine ⟨xcl K η ν,xdD hν,?_⟩
  filter_upwards [hestimate,xcf,eventually_gt_atTop 1] with B hB hℓB hB1
  intro C A D V j hA hD hV hAr hDr hVr hAsize hj hcut hjB hjlow
  rw [xjQ A D V hk hτhalf hℓB.1 hVr]
  let N:=⌊xab B⌋₊+1
  have hN:(N:ℝ) ≤ Real.log B+1:=by
    have hh:=Nat.floor_le hℓB.1
    dsimp only [N]
    push_cast
    linarith [hℓB.2]
  have hlog:0 ≤ Real.log B:=Real.log_nonneg (by exact_mod_cast hB1.le)
  have hE:0 ≤ xaJ K η ν B:=by
    unfold xaJ
    positivity
  calc
    _ ≤ ∑ d ∈ range N,∑ f ∈ range N,xaJ K η ν B:=by
      apply sum_le_sum
      intro d _
      apply sum_le_sum
      intro f _
      exact hB C A D V j d f hA hD hV hAr hDr hVr hAsize hj hcut hjB hjlow
    _ = (N:ℝ)^2*xaJ K η ν B:=by
      simp only [sum_const,card_range,nsmul_eq_mul]
      ring
    _ ≤ (Real.log B+1)^2*xaJ K η ν B:=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2) hE
    _ = _:=by unfold xaJ xcl; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
private theorem xhw {ι:Type*} (s:Finset ι) (f:ι → ℝ)
    (hf : ∀ i ∈ s,0 < f i) : ∃ t:ℝ,0 < t ∧ ∀ i ∈ s,t ≤ f i:=by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨t,ht,hbound⟩:=ih (fun i hi => hf i (mem_insert_of_mem hi))
    refine ⟨min (f a) t,lt_min (hf a (mem_insert_self _ _)) ht,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hbound i hi)
theorem xhq
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {L:ℕ} (hL:10000 ≤ L) {η cap:ℝ} (hη:0 < η) (hcap:0 < cap) :
    ∃ τ:ℝ,0 < τ ∧ τ ≤ cap ∧ τ ≤ xaN ∧
      xbO L τ < 8/1000 ∧
      ∃ E:ℕ → ℕ → ℝ,(∀ k B,0 ≤ E k B) ∧
        (∀ k ∈ Icc 4 L,Tendsto (E k) atTop (𝓝 0)) ∧
        ∀ᶠ B:ℕ in atTop,∀ k ∈ Icc 4 L,
          ∀ (C:ℝ) (A D V:Finset ℕ) (j:ℕ),
            A ⊆ xaa B → D ⊆ xaa B → V ⊆ xaa B →
            xac B L τ C A → xac B L τ C D → xac B L τ C V →
            (∏ p ∈ A,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) →
            0 < j → j ≤ xad B → (j:ℝ) ≤ (B:ℝ)^2 →
            η*(B:ℝ)^(32/100:ℝ) ≤ j →
            xcd B L k j τ C (1/(L:ℝ)) A D V ≤ E k B ∧
            xcc B L k j τ C (1/(L:ℝ)) A D V ≤ E k B:=by
  let I:=↥(Icc 4 L)
  let:Fintype I:=FinsetCoe.fintype _
  have hLpos:(0:ℝ) < L:=by exact_mod_cast (by omega:0 < L)
  have hg (k:I):0 < (k.val:ℝ)/L:=
    div_pos (by exact_mod_cast (show 0 < k.val from lt_of_lt_of_le (by norm_num) (mem_Icc.mp k.property).1)) hLpos
  have hg1 (k:I):(k.val:ℝ)/L ≤ 1:=
    (div_le_one hLpos).mpr (by exact_mod_cast (mem_Icc.mp k.property).2)
  have hgap (k:I):2*(1/(L:ℝ)) < (k.val:ℝ)/L:=by
    rw [mul_one_div]
    exact (div_lt_div_iff_of_pos_right hLpos).mpr
      (by exact_mod_cast (show 2 < k.val from lt_of_lt_of_le (by norm_num) (mem_Icc.mp k.property).1))
  have hk (k:I):k.val ∈ Icc 1 L:=mem_Icc.mpr ⟨by have:=(mem_Icc.mp k.property).1; omega,(mem_Icc.mp k.property).2⟩
  have hlo (k:I):=xfx hFord hM (hk k) rfl (hg k) (hg1 k)
    (show 0 < 1/(L:ℝ) by positivity) (hgap k)
    (by norm_num:(0:ℝ) < 1/200) (by norm_num) (by norm_num:(0:ℝ) < 1/1000) hη
  have hhi (k:I):=xfw hFord hM (hk k) rfl (hg k) (hg1 k)
    (show 0 < 1/(L:ℝ) by positivity) (hgap k)
    (by norm_num:(0:ℝ) < 1/200) (by norm_num) (by norm_num:(0:ℝ) < 1/1000) hη
  choose tlo htlo hlo using hlo
  choose thi hthi hhi using hhi
  obtain ⟨θ,hθ,hθle⟩:=xhw (univ:Finset I)
    (fun k => min (tlo k) (thi k)) (fun k _ => lt_min (htlo k) (hthi k))
  obtain ⟨τ,hτ,hτbound,hτsampling,hsmall,hloss⟩:=
    xhp hL (lt_min hcap hθ)
  have hτlo (k:I):τ ≤ tlo k:=
    hτbound.trans ((min_le_right _ _).trans ((hθle k (mem_univ k)).trans (min_le_left _ _)))
  have hτhi (k:I):τ ≤ thi k:=
    hτbound.trans ((min_le_right _ _).trans ((hθle k (mem_univ k)).trans (min_le_right _ _)))
  choose Elo hElolim hElobound using fun k => hlo k τ hτ (hτlo k) hloss
  choose Ehi hEhilim hEhibound using fun k => hhi k τ hτ (hτhi k) hloss
  let E:=fun k B => if hk:k ∈ Icc 4 L then |Elo ⟨k,hk⟩ B|+|Ehi ⟨k,hk⟩ B| else 0
  refine ⟨τ,hτ,hτbound.trans (min_le_left _ _),hτsampling,hsmall,E,?_,?_,?_⟩
  · intro k B
    dsimp only [E]
    split_ifs <;> positivity
  · intro k hk
    have hh:=(hElolim ⟨k,hk⟩).abs.add (hEhilim ⟨k,hk⟩).abs
    simpa only [E,dif_pos hk,abs_zero,add_zero] using hh
  · have hboth : ∀ᶠ B:ℕ in atTop,∀ k:I,
        (∀ (C:ℝ) (A D V:Finset ℕ) (j:ℕ),
          A ⊆ xaa B → D ⊆ xaa B → V ⊆ xaa B →
          xac B L τ C A → xac B L τ C D → xac B L τ C V →
          (∏ p ∈ A,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) →
          0 < j → j ≤ xad B → (j:ℝ) ≤ (B:ℝ)^2 →
          η*(B:ℝ)^(32/100:ℝ) ≤ j →
          xcd B L k.val j τ C (1/(L:ℝ)) A D V ≤ Elo k B) ∧
        (∀ (C:ℝ) (A D V:Finset ℕ) (j:ℕ),
          A ⊆ xaa B → D ⊆ xaa B → V ⊆ xaa B →
          xac B L τ C A → xac B L τ C D → xac B L τ C V →
          (∏ p ∈ A,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) →
          0 < j → j ≤ xad B → (j:ℝ) ≤ (B:ℝ)^2 →
          η*(B:ℝ)^(32/100:ℝ) ≤ j →
          xcc B L k.val j τ C (1/(L:ℝ)) A D V ≤ Ehi k B):=
      eventually_all.mpr (fun k => (hElobound k).and (hEhibound k))
    filter_upwards [hboth] with B hB
    intro k hk C A D V j hA hD hV hAr hDr hVr hsize hj hcut hjB hjlow
    have hlo:=(hB ⟨k,hk⟩).1 C A D V j hA hD hV hAr hDr hVr hsize hj hcut hjB hjlow
    have hhi:=(hB ⟨k,hk⟩).2 C A D V j hA hD hV hAr hDr hVr hsize hj hcut hjB hjlow
    dsimp only [E]
    rw [dif_pos hk]
    constructor
    · exact hlo.trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
    · exact hhi.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xjR
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {L:ℕ} (hL:10000 ≤ L) {η cap:ℝ} (hη:0 < η) (hcap:0 < cap) :
    ∃ τ:ℝ,0 < τ ∧ τ ≤ cap ∧ τ ≤ xaN ∧
      ∀ᶠ B:ℕ in atTop,∀ (T H M:ℕ) (C:ℝ) (i t:Fin M) (A D:Finset ℕ),
        (T:ℝ) ≤ Real.exp B →
        A ⊆ xaa B → D ⊆ xaa B →
        xac B L τ C A → xac B L τ C D →
        (∏ p ∈ A,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) →
        (∏ p ∈ D,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B) →
        0 < t.val-i.val → t.val-i.val ≤ xad B →
        ((t.val-i.val:ℕ):ℝ) ≤ (B:ℝ)^2 →
        η*(B:ℝ)^(32/100:ℝ) ≤ ((t.val-i.val:ℕ):ℝ) →
        xdu B L T H τ C i t A D ≤ 2*(B:ℝ)^(8/1000:ℝ):=by
  obtain ⟨τ,hτ,hτcap,hτsampling,hsmall,E,hEnn,hElim,hbound⟩:=
    xhq hFord hM hL hη hcap
  let Etot:=fun B => 2*∑ k ∈ Icc 4 L,E k B
  have hEtot:Tendsto Etot atTop (𝓝 0):=by
    have hh:=(tendsto_finsetSum (Icc 4 L) hElim).const_mul 2
    simpa only [sum_const_zero,mul_zero] using hh
  have hL3:3 ≤ L:=by omega
  refine ⟨τ,hτ,hτcap,hτsampling,?_⟩
  filter_upwards [hbound,xjA hL3 hτ hτsampling hsmall.le,
    hEtot.eventually (Iio_mem_nhds (by norm_num:(0:ℝ) < 1)),eventually_ge_atTop 5]
    with B hB hsmallB hE hB5
  intro T H M C i t A D hT hA hD hAr hDr hAsize hDsize hj hcut hjB hjlow
  have hp:(1:ℝ) ≤ (B:ℝ)^(8/1000:ℝ):=
    Real.one_le_rpow (by exact_mod_cast (by omega:1 ≤ B)) (by norm_num)
  calc
    _ ≤ (B:ℝ)^(8/1000:ℝ)+
        ∑ k ∈ Icc 4 L,
          (xal B L τ C D (fun V =>
            xcd B L k (t.val-i.val) τ C (1/(L:ℝ)) A D V) +
          xal B L τ C A (fun U =>
            xcc B L k (t.val-i.val) τ C (1/(L:ℝ)) D A U)):=
      xjS hB5 hL3 hT i t A D hA hD
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (fun U V hUr hVr => hsmallB T H M C i t A D U V hAr hDr hUr hVr)
    _ ≤ (B:ℝ)^(8/1000:ℝ)+Etot B:=by
      apply add_le_add le_rfl
      dsimp only [Etot]
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      have hlo:xal B L τ C D (fun V =>
          xcd B L k (t.val-i.val) τ C (1/(L:ℝ)) A D V) ≤ E k B:=by
        apply xcS (hEnn k B)
        intro V hV hVr
        exact (hB k hk C A D V (t.val-i.val) hA hD
          ((mem_powerset.mp hV).trans sdiff_subset) hAr hDr hVr hAsize hj hcut hjB hjlow).1
      have hhi:xal B L τ C A (fun U =>
          xcc B L k (t.val-i.val) τ C (1/(L:ℝ)) D A U) ≤ E k B:=by
        apply xcS (hEnn k B)
        intro U hU hUr
        exact (hB k hk C D A U (t.val-i.val) hD hA
          ((mem_powerset.mp hU).trans sdiff_subset) hDr hAr hUr hDsize hj hcut hjB hjlow).2
      linarith
    _ ≤ 2*(B:ℝ)^(8/1000:ℝ):=by linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xdX {B:ℕ} (hB:1 < B) {A:Finset ℕ}
    (hA:A ⊆ xaa B) :
    xak B (∏ p ∈ A,p)*(xaB B A/(∏ p ∈ A,p:ℕ)) =
      (B:ℝ)*xae (xaa B) (fun p => (1/2:ℝ)/p) A:=by
  rw [xgV hA]
  have hR:=xcg hB
  have hs:(xaj B)^(1/2:ℝ)*(xaj B)^(1/2:ℝ) = xaj B:=by
    rw [← Real.rpow_add hR]
    norm_num
  have hp:(1/2:ℝ)^A.card/(∏ p ∈ A,p:ℕ) = ∏ p ∈ A,(1/2:ℝ)/p:=by
    rw [prod_div_distrib,prod_const,Nat.cast_prod]
  unfold xar xaB xae xay
  calc
    _ = (xaj B^(1/2:ℝ)*xaj B^(1/2:ℝ))*
        Real.log (xad B)*((1/2:ℝ)^A.card/(∏ p ∈ A,p:ℕ))*
        ∏ p ∈ xaa B \ A,(1-(1/2:ℝ)/p):=by ring
    _ = _:=by rw [hs,xcF hB,hp]; ring
theorem xjf {B L:ℕ} {τ C:ℝ} {A D:Finset ℕ}
    (hA:A ⊆ xaa B) (hD:D ⊆ xaa B)
    (F:Finset ℕ → Finset ℕ → ℝ) :
    (∑ S ∈ (xaa B).powerset,∑ R ∈ (xaa B).powerset,
      if A ⊆ S ∧ D ⊆ R then
        xae (xaa B) (fun p => 1/(p:ℝ)) S*
        xae (xaa B) (fun p => 1/(p:ℝ)) R*
        xao B L τ C (S \ A)*xao B L τ C (R \ D)*F S R
      else 0) =
      (xaB B A/(∏ p ∈ A,p:ℕ))*
      (xaB B D/(∏ p ∈ D,p:ℕ))*
      xal B L τ C A (fun U => xal B L τ C D
        (fun V => F (A ∪ U) (D ∪ V))):=by
  let G:=fun S R => if xac B L τ C (S \ A) ∧ xac B L τ C (R \ D)
    then F S R else 0
  have hpoint (S R:Finset ℕ) :
      xao B L τ C (S \ A)*xao B L τ C (R \ D)*F S R =
        xar B (S \ A)*xar B (R \ D)*G S R:=by
    dsimp only [G]
    unfold xao
    split_ifs <;> simp_all
  have hpoint2 (S R:Finset ℕ) :
      xae (xaa B) (fun p => 1/(p:ℝ)) S*
        xae (xaa B) (fun p => 1/(p:ℝ)) R*
        xao B L τ C (S \ A)*xao B L τ C (R \ D)*F S R =
      xae (xaa B) (fun p => 1/(p:ℝ)) S*
        xae (xaa B) (fun p => 1/(p:ℝ)) R*
        xar B (S \ A)*xar B (R \ D)*G S R:=by
    have hh:=congrArg (fun x =>
      xae (xaa B) (fun p => 1/(p:ℝ)) S*
      xae (xaa B) (fun p => 1/(p:ℝ)) R*x) (hpoint S R)
    convert! hh using 1 <;> ring
  simp_rw [hpoint2]
  rw [xki hA hD G]
  congr 1
  unfold xal
  apply sum_congr rfl
  intro U hU
  have hu:(A ∪ U) \ A = U:=by
    ext p
    have hh:p ∈ U → p ∉ A:=fun hp => (Finset.mem_sdiff.mp (mem_powerset.mp hU hp)).2
    simp only [Finset.mem_sdiff,mem_union]
    tauto
  have hpoint' (V:Finset ℕ) (hV:V ∈ (xaa B \ D).powerset) :
      G (A ∪ U) (D ∪ V) = if xac B L τ C U then
        if xac B L τ C V then F (A ∪ U) (D ∪ V) else 0 else 0:=by
    have hv:(D ∪ V) \ D = V:=by
      ext p
      have hh:p ∈ V → p ∉ D:=fun hp => (Finset.mem_sdiff.mp (mem_powerset.mp hV hp)).2
      simp only [Finset.mem_sdiff,mem_union]
      tauto
    simp only [G,hu,hv]
    split_ifs <;> simp_all
  by_cases hr:xac B L τ C U
  · simp only [hr,ite_true]
    rw [mul_sum]
    apply sum_congr rfl
    intro V hV
    rw [hpoint' V hV,if_pos hr]
    ring
  · rw [if_neg hr,mul_zero]
    apply sum_eq_zero
    intro V hV
    rw [hpoint' V hV,if_neg hr,mul_zero]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xaP {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (χ:xag M → ℝ) (e:xag M):ℝ:=
  (xav B L τ C (xbc e)*
    xav B L τ C (xbb e)*
    xav B L τ C (xaw e))/(B:ℝ)*χ e*
      xaY B L τ C
theorem xgt {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (χ:xag M → ℝ) (e:xag M) (hχ:0 ≤ χ e) :
    0 ≤ xaP B L τ C χ e:=by
  unfold xaP
  exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg
    (mul_nonneg (xaZ _ _ _ _ _)
      (xaZ _ _ _ _ _))
    (xaZ _ _ _ _ _)) (Nat.cast_nonneg B)) hχ)
    (xcn _ _ _ _)
theorem xgx {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M → Finset ℕ) (χ:xag M → ℝ) (e:xag M) :
    xbd B L τ C S χ e =
      xaP B L τ C χ e*
        xao B L τ C (S e.1.1 \ e.2.1)*
        xao B L τ C (S e.1.2 \ e.2.2):=by
  rw [xdg]
  unfold xaP
  ring
theorem xdP {B L M:ℕ} {τ C:ℝ}
    (χ:xag M → ℝ) (i t:Fin M) {A D:Finset ℕ}
    (hA:A ⊆ xaa B) (hr : ¬ xac B L τ C A) :
    xaP B L τ C χ ((i,t),(A,D)) = 0:=by
  unfold xaP xbc
  rw [xav,xdV hA,if_neg hr]
  simp
theorem xdQ {B L M:ℕ} {τ C:ℝ}
    (χ:xag M → ℝ) (i t:Fin M) {A D:Finset ℕ}
    (hD:D ⊆ xaa B) (hr : ¬ xac B L τ C D) :
    xaP B L τ C χ ((i,t),(A,D)) = 0:=by
  have hz:xav B L τ C (xbb ((i,t),(A,D))) = 0:=by
    change xav B L τ C (∏ p ∈ D,p) = 0
    rw [xav,xdV hD,if_neg hr]
  simp only [xaP,hz,mul_zero,zero_div,zero_mul]
theorem xdR {B L T H M:ℕ} {τ C:ℝ}
    (χ:xag M → ℝ) (i t:Fin M) (hit:i < t) (S R:Finset ℕ) :
    xaG B L T H M τ C χ i t S R =
      ∑ ab ∈ xaV B L T H τ C i t S R,
        xaP B L τ C χ ((i,t),ab)*
          xao B L τ C (S \ ab.1)*xao B L τ C (R \ ab.2):=by
  unfold xaG
  rw [xeu B L T H M τ C _ χ i t hit]
  have hne:i ≠ t:=ne_of_lt hit
  simp only [Function.update_of_ne hne,Function.update_self]
  apply sum_congr rfl
  intro ab _
  rw [xgx]
  simp only [Function.update_of_ne hne,Function.update_self]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xgE {B L T H M:ℕ} {τ C:ℝ}
    (χ:xag M → ℝ) (i t:Fin M) (hit:i < t)
    (S R:Finset ℕ) (hS:S ⊆ xaa B) (hR:R ⊆ xaa B) :
    xaG B L T H M τ C χ i t S R =
      ∑ ab ∈ (xaa B).powerset.product (xaa B).powerset,
        if xaO B L T H τ C ((i,t),ab) ∧ ab.1 ⊆ S ∧ ab.2 ⊆ R then
          xaP B L τ C χ ((i,t),ab)*
            xao B L τ C (S \ ab.1)*xao B L τ C (R \ ab.2)
        else 0:=by
  rw [xdR χ i t hit S R]
  let J:=(xaa B).powerset.product (xaa B).powerset
  have hsub:xaV B L T H τ C i t S R ⊆ J:=by
    intro ab hab
    obtain ⟨ha,hd⟩:=mem_product.mp (mem_filter.mp hab).1
    exact mem_product.mpr ⟨mem_powerset.mpr ((xbM.mp ha).1.trans hS),
      mem_powerset.mpr ((xbM.mp hd).1.trans hR)⟩
  let w:=fun ab:Finset ℕ × Finset ℕ =>
    if xaO B L T H τ C ((i,t),ab) ∧ ab.1 ⊆ S ∧ ab.2 ⊆ R then
      xaP B L τ C χ ((i,t),ab)*
        xao B L τ C (S \ ab.1)*xao B L τ C (R \ ab.2)
    else 0
  calc
    _ = ∑ ab ∈ xaV B L T H τ C i t S R,w ab:=by
      apply sum_congr rfl
      intro ab hab
      obtain ⟨hp,he⟩:=mem_filter.mp hab
      obtain ⟨ha,hd⟩:=mem_product.mp hp
      exact (if_pos ⟨he,(xbM.mp ha).1,(xbM.mp hd).1⟩).symm
    _ = ∑ ab ∈ J,w ab:=by
      apply sum_subset hsub
      intro ab hab hnot
      dsimp only [w]
      split_ifs with hc
      · have hpair:=mem_product.mp hab
        have hA:=mem_powerset.mp hpair.1
        have hD:=mem_powerset.mp hpair.2
        by_cases ha:xac B L τ C ab.1
        · by_cases hd:xac B L τ C ab.2
          · by_cases hs:xac B L τ C (S \ ab.1)
            · by_cases hr:xac B L τ C (R \ ab.2)
              · exact False.elim (hnot (mem_filter.mpr ⟨mem_product.mpr
                  ⟨xbM.mpr ⟨hc.2.1,ha,hs⟩,
                   xbM.mpr ⟨hc.2.2,hd,hr⟩⟩,hc.1⟩))
              · simp only [xao,hr,ite_false,mul_zero]
            · simp only [xao,hs,ite_false,mul_zero,zero_mul]
          · rw [xdQ χ i t hD hd]
            simp
        · rw [xdP χ i t hA ha]
          simp
      · rfl
theorem xgF {B L T H M:ℕ} {τ C:ℝ}
    (χ:xag M → ℝ) (i t:Fin M) (hit:i < t)
    (F:Finset ℕ → Finset ℕ → ℝ) :
    (∑ S ∈ (xaa B).powerset,∑ R ∈ (xaa B).powerset,
      xae (xaa B) (fun p => 1/(p:ℝ)) S*
      xae (xaa B) (fun p => 1/(p:ℝ)) R*F S R*
        xaG B L T H M τ C χ i t S R) =
    ∑ ab ∈ (xaa B).powerset.product (xaa B).powerset,
      if xaO B L T H τ C ((i,t),ab) then
        xaP B L τ C χ ((i,t),ab)*
        (xaB B ab.1/(∏ p ∈ ab.1,p:ℕ))*
        (xaB B ab.2/(∏ p ∈ ab.2,p:ℕ))*
        xal B L τ C ab.1 (fun U => xal B L τ C ab.2
          (fun V => F (ab.1 ∪ U) (ab.2 ∪ V))) else 0:=by
  let J:=(xaa B).powerset.product (xaa B).powerset
  let W:=fun (ab:Finset ℕ × Finset ℕ) (S R:Finset ℕ) =>
    xae (xaa B) (fun p => 1/(p:ℝ)) S*
    xae (xaa B) (fun p => 1/(p:ℝ)) R*F S R*
      if xaO B L T H τ C ((i,t),ab) ∧ ab.1 ⊆ S ∧ ab.2 ⊆ R then
        xaP B L τ C χ ((i,t),ab)*
        xao B L τ C (S \ ab.1)*xao B L τ C (R \ ab.2)
      else 0
  have hexpand:(∑ S ∈ (xaa B).powerset,∑ R ∈ (xaa B).powerset,
      xae (xaa B) (fun p => 1/(p:ℝ)) S*
      xae (xaa B) (fun p => 1/(p:ℝ)) R*F S R*
        xaG B L T H M τ C χ i t S R) =
      ∑ S ∈ (xaa B).powerset,∑ R ∈ (xaa B).powerset,
        ∑ ab ∈ J,W ab S R:=by
    apply sum_congr rfl
    intro S hS
    apply sum_congr rfl
    intro R hR
    rw [xgE χ i t hit S R (mem_powerset.mp hS) (mem_powerset.mp hR),mul_sum]
  rw [hexpand]
  calc
    _ = ∑ ab ∈ J,∑ S ∈ (xaa B).powerset,∑ R ∈ (xaa B).powerset,
        W ab S R:=by
      simp_rw [sum_comm (s:=(xaa B).powerset) (t:=J)]
    _ = _:=by
      apply sum_congr rfl
      intro ab hab
      have hp:=mem_product.mp hab
      have hA:=mem_powerset.mp hp.1
      have hD:=mem_powerset.mp hp.2
      by_cases he:xaO B L T H τ C ((i,t),ab)
      · rw [if_pos he]
        have hpoint (S R:Finset ℕ):W ab S R =
            xaP B L τ C χ ((i,t),ab)*
              (if ab.1 ⊆ S ∧ ab.2 ⊆ R then
                xae (xaa B) (fun p => 1/(p:ℝ)) S*
                xae (xaa B) (fun p => 1/(p:ℝ)) R*
                xao B L τ C (S \ ab.1)*xao B L τ C (R \ ab.2)*F S R
              else 0):=by
          dsimp only [W]
          simp only [he,true_and]
          split_ifs <;> ring
        simp_rw [hpoint,← mul_sum]
        rw [xjf hA hD F]
        ring
      · simp only [W,he,false_and,ite_false,mul_zero,sum_const_zero]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xgG {B L T H M:ℕ} {τ C:ℝ}
    (χ:xag M → ℝ) (i k:Fin M) (a b:Finset ℕ)
    (hfar:T ≤ Nat.dist i.val k.val) :
    xaG B L T H M τ C χ i k a b = 0:=by
  rcases lt_trichotomy i k with hik | rfl | hki
  · rw [Nat.dist_eq_sub_of_le hik.le] at hfar
    exact xet _ _ _ _ hik hfar
  · exact xcA _ _ _ _ _ _ _ _ _ _ _
  · rw [xdh]
    rw [Nat.dist_eq_sub_of_le_right hki.le] at hfar
    exact xet _ _ _ _ hki hfar
theorem xfG {M:ℕ} (i:Fin M) (T:ℕ) :
    (∑ k:Fin M,if k < i ∧ i.val-k.val < T then xai 24 (i.val-k.val) else 0) ≤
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
    _ = ∑ k ∈ I,xai 24 (i.val-k.val):=(sum_filter _ _).symm
    _ = ∑ j ∈ I.image (fun k => i.val-k.val),xai 24 j:=(sum_image hinj).symm
    _ ≤ ∑ j ∈ Ioc 0 T,xai 24 j:=sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => zero_le_one.trans (xbT (by norm_num) j))
    _ ≤ _:=by
      simpa only [pow_one,Nat.cast_one,Nat.sub_self,pow_zero,one_mul,mul_one] using
        xeZ (by norm_num:(0:ℝ) ≤ 24) 1 T
theorem xhg {M:ℕ} (i:Fin M) (T:ℕ) :
    (∑ k:Fin M,if i ≠ k ∧ Nat.dist i.val k.val < T then
      xai 24 (Nat.dist i.val k.val) else 0) ≤ 2*Real.exp 24*(T:ℝ):=by
  have he (k:Fin M) :
      (if i ≠ k ∧ Nat.dist i.val k.val < T then xai 24 (Nat.dist i.val k.val) else 0) =
      (if i < k ∧ k.val-i.val < T then xai 24 (k.val-i.val) else 0) +
      (if k < i ∧ i.val-k.val < T then xai 24 (i.val-k.val) else 0):=by
    rcases lt_trichotomy i k with h | rfl | h
    · simp [h,ne_of_lt h,not_lt_of_ge h.le,Nat.dist_eq_sub_of_le h.le]
    · simp
    · simp [h,Ne.symm (ne_of_lt h),not_lt_of_ge h.le,Nat.dist_eq_sub_of_le_right h.le]
  simp_rw [he]
  rw [sum_add_distrib]
  have hf:=xhA i T
  have hb:=xfG i T
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def xcI (B L T H:ℕ) (τ C:ℝ)
    {M:ℕ} (χ:xag M → ℝ) (i t:Fin M):ℝ:=
  ∑ ab ∈ (xaa B).powerset.product (xaa B).powerset,
    if xaO B L T H τ C ((i,t),ab) then
      xaP B L τ C χ ((i,t),ab)*
      (xaB B ab.1/(∏ p ∈ ab.1,p:ℕ))*
      (xaB B ab.2/(∏ p ∈ ab.2,p:ℕ)) else 0
theorem xgv {B L T H M:ℕ} {τ C:ℝ}
    (hB:10 ≤ B) (hT:0 < T) (hTs:(T:ℝ) ≤ Real.exp ((1/10:ℝ)*B))
    (χ:xag M → ℝ) (i t:Fin M) (A D:Finset ℕ)
    (hA:A ⊆ xaa B) (hD:D ⊆ xaa B)
    (he:xaO B L T H τ C ((i,t),(A,D))) (hχ:χ ((i,t),(A,D)) ≤ 1) :
    xaP B L τ C χ ((i,t),(A,D))*
      (xaB B A/(∏ p ∈ A,p:ℕ))*
      (xaB B D/(∏ p ∈ D,p:ℕ)) ≤
    (B:ℝ)*xaY B L τ C*
      xae (xaa B) (fun p => (1/2:ℝ)/p) A*
      xae (xaa B) (fun p => (1/2:ℝ)/p) D*
      xby B T (∏ p ∈ A,p) (t.val-i.val) (∏ p ∈ D,p):=by
  let e:xag M:=((i,t),(A,D))
  let QA:=xaB B A/(∏ p ∈ A,p:ℕ)
  let QD:=xaB B D/(∏ p ∈ D,p:ℕ)
  have hQA:0 ≤ QA:=div_nonneg (xcV B A) (Nat.cast_nonneg _)
  have hQD:0 ≤ QD:=div_nonneg (xcV B D) (Nat.cast_nonneg _)
  have hroot:0 ≤ xaY B L τ C/(B:ℝ):=
    div_nonneg (xcn _ _ _ _) (Nat.cast_nonneg B)
  obtain ⟨_,_,_,hc,hrel,_,_,_,_,_,hclo,hchi,hblo,hbhi,_,hahi⟩:=he
  have htest:=(xdo B L τ C (xaw e)).trans
    (xjL hB hT hTs hc hclo hchi hblo hbhi hrel hahi)
  let W:=xaY B L τ C/(B:ℝ)*
    (xav B L τ C (∏ p ∈ A,p)*QA)*
    (xav B L τ C (∏ p ∈ D,p)*QD)
  have hW:0 ≤ W:=mul_nonneg (mul_nonneg hroot
    (mul_nonneg (xaZ _ _ _ _ _) hQA))
    (mul_nonneg (xaZ _ _ _ _ _) hQD)
  have hbase:W ≤ xaY B L τ C/(B:ℝ)*
      (xak B (∏ p ∈ A,p)*QA)*(xak B (∏ p ∈ D,p)*QD):=by
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (xdo _ _ _ _ _) hQA) hroot)
      (mul_le_mul_of_nonneg_right (xdo _ _ _ _ _) hQD)
      (mul_nonneg (xaZ _ _ _ _ _) hQD)
      (mul_nonneg hroot (mul_nonneg (xbl _ _) hQA))
  calc
    _ = W*xav B L τ C (xaw e)*χ e:=by
      dsimp only [W,QA,QD,e,xaP,xbc,xbb]
      ring
    _ ≤ W*xav B L τ C (xaw e):=
      mul_le_of_le_one_right (mul_nonneg hW (xaZ _ _ _ _ _)) hχ
    _ ≤ (xaY B L τ C/(B:ℝ)*
          (xak B (∏ p ∈ A,p)*QA)*(xak B (∏ p ∈ D,p)*QD))*
        xby B T (∏ p ∈ A,p) (t.val-i.val) (∏ p ∈ D,p):=by
      exact mul_le_mul hbase htest (xaZ _ _ _ _ _)
        (mul_nonneg (mul_nonneg hroot (mul_nonneg (xbl _ _) hQA))
          (mul_nonneg (xbl _ _) hQD))
    _ = _:=by
      dsimp only [QA,QD]
      rw [xdX (by omega) hA,xdX (by omega) hD]
      have hBr:(B:ℝ) ≠ 0:=by exact_mod_cast (by omega:B ≠ 0)
      field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xhF {B:ℕ} {A:Finset ℕ}
    (hA:A ∈ (xaa B).powerset) :
    0 ≤ xae (xaa B) (fun p => (1/2:ℝ)/p) A:=by
  apply xbv (mem_powerset.mp hA)
  intro p hp
  have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (xan B p hp).two_le
  exact ⟨div_nonneg (by norm_num) (by linarith),
    (div_le_one (by linarith:(0:ℝ) < p)).mpr (by linarith)⟩
theorem xjM
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (T b j:ℕ),
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) → j ≠ 0 →
      Disjoint b.primeFactors (Nat.primesLE (xad B)) →
      (∑ A ∈ (xaa B).powerset,
        xae (xaa B) (fun p => (1/2:ℝ)/p) A*
        xby B T b j (∏ p ∈ A,p)) ≤
        K/((B:ℝ)*T)*xai 24 j:=by
  obtain ⟨K,hK,hbound⟩:=xhj hFord hM
    (show (0:ℝ) < 1/2 by norm_num) (16/5)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 10] with B hmass hB
  intro T b j hT hTs hj hbrough
  by_cases hw:xce B T b
  · obtain ⟨c,hc,hlog,_,hlo,hhi⟩:=hw
    have hscale:=xdY (by omega) hT hc hlog hlo hhi
    have hsize:=xcK hB hTs
      (show xce B T b from ⟨c,hc,hlog,by assumption,hlo,hhi⟩)
    simp only [xby,show xce B T b from
      ⟨c,hc,hlog,by assumption,hlo,hhi⟩,ite_true,xhl]
    exact hmass T _ j b hT hscale.1 hscale.2.2 hj hsize hbrough
  · simp only [xby,hw,ite_false,mul_zero,sum_const_zero]
    exact mul_nonneg (div_nonneg hK.le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (zero_le_one.trans (xbT (by norm_num) j))
theorem xgu
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ (L T H M:ℕ) (τ C:ℝ),
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      ∀ (χ:xag M → ℝ),(∀ e,χ e ≤ 1) →
      ∀ (i t:Fin M),i < t →
        xcI B L T H τ C χ i t ≤ K/(T:ℝ)*xai 24 (t.val-i.val):=by
  obtain ⟨K,hK,hmass⟩:=xjM hFord hM
  obtain ⟨D,hD,hroot⟩:=xek hM
  refine ⟨D*K,by positivity,?_⟩
  filter_upwards [hmass,hroot,eventually_ge_atTop 10] with B hmass hroot hB
  intro L T H M τ C hT hTs χ hχ i t hit
  have hj:t.val-i.val ≠ 0:=Nat.ne_of_gt (Nat.sub_pos_of_lt hit)
  have hBr:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  let μ:=xae (xaa B) (fun p => (1/2:ℝ)/p)
  have hμ (A:Finset ℕ) (hA:A ∈ (xaa B).powerset):0 ≤ μ A:=xhF hA
  have hs:0 ≤ xai 24 (t.val-i.val):=
    zero_le_one.trans (xbT (by norm_num) _)
  have hfixed (A:Finset ℕ) (hA:A ∈ (xaa B).powerset) :
      (∑ E ∈ (xaa B).powerset,μ E*
        xby B T (∏ p ∈ A,p) (t.val-i.val) (∏ p ∈ E,p)) ≤
        K/((B:ℝ)*T)*xai 24 (t.val-i.val):=by
    apply hmass T _ _ hT hTs hj
    rw [Nat.primeFactors_prod (fun p hp => xan B p (mem_powerset.mp hA hp))]
    exact xdF (mem_powerset.mp hA)
  calc
    _ ≤ ∑ ab ∈ (xaa B).powerset.product (xaa B).powerset,
        (B:ℝ)*xaY B L τ C*μ ab.1*μ ab.2*
          xby B T (∏ p ∈ ab.1,p) (t.val-i.val) (∏ p ∈ ab.2,p):=by
      apply sum_le_sum
      intro ab hab
      have hp:=mem_product.mp hab
      split_ifs with he
      · exact xgv hB hT hTs χ i t ab.1 ab.2
          (mem_powerset.mp hp.1) (mem_powerset.mp hp.2) he (hχ _)
      · exact mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (xcn _ _ _ _))
          (hμ _ hp.1)) (hμ _ hp.2)) (xjN _ _ _ _ _)
    _ = (B:ℝ)*xaY B L τ C*
        ∑ A ∈ (xaa B).powerset,μ A*
          ∑ E ∈ (xaa B).powerset,μ E*
            xby B T (∏ p ∈ A,p) (t.val-i.val) (∏ p ∈ E,p):=by
      rw [Finset.product_eq_sprod,sum_product]
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro A _
      apply sum_congr rfl
      intro E _
      ring
    _ ≤ (B:ℝ)*xaY B L τ C*
        ∑ A ∈ (xaa B).powerset,μ A*
          (K/((B:ℝ)*T)*xai 24 (t.val-i.val)):=by
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (Nat.cast_nonneg B) (xcn _ _ _ _))
      apply sum_le_sum
      intro A hA
      exact mul_le_mul_of_nonneg_left (hfixed A hA) (hμ A hA)
    _ = xaY B L τ C*K/(T:ℝ)*xai 24 (t.val-i.val):=by
      rw [← sum_mul,xct,one_mul]
      field_simp
    _ ≤ _:=by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hroot L τ C) hK.le) hTr.le) hs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def xcz (B L T H:ℕ) (τ C:ℝ)
    {M:ℕ} (χ:xag M → ℝ) (i t:Fin M):ℝ:=
  ∑ S ∈ (xaa B).powerset,∑ R ∈ (xaa B).powerset,
    xae (xaa B) (fun p => 1/(p:ℝ)) S*
    xae (xaa B) (fun p => 1/(p:ℝ)) R*
    (xaV B L T H τ C i t S R).card*
    xaG B L T H M τ C χ i t S R
theorem xgA {B L T H M:ℕ} {τ C Q:ℝ}
    (χ:xag M → ℝ) (hχ : ∀ e,0 ≤ χ e)
    (i t:Fin M) (hit:i < t)
    (hcount : ∀ A ∈ (xaa B).powerset,∀ D ∈ (xaa B).powerset,
      xaO B L T H τ C ((i,t),(A,D)) →
      xac B L τ C A → xac B L τ C D →
      xdu B L T H τ C i t A D ≤ Q) :
    xcz B L T H τ C χ i t ≤
      Q*xcI B L T H τ C χ i t:=by
  unfold xcz
  rw [xgF χ i t hit]
  unfold xcI
  rw [mul_sum]
  apply sum_le_sum
  intro ab hab
  have hp:=mem_product.mp hab
  by_cases he:xaO B L T H τ C ((i,t),ab)
  · simp only [he,ite_true]
    by_cases ha:xac B L τ C ab.1
    · by_cases hd:xac B L τ C ab.2
      · have hc:=hcount ab.1 hp.1 ab.2 hp.2 he ha hd
        have hweight:0 ≤ xaP B L τ C χ ((i,t),ab)*
            (xaB B ab.1/(∏ p ∈ ab.1,p:ℕ))*
            (xaB B ab.2/(∏ p ∈ ab.2,p:ℕ)):=
          mul_nonneg (mul_nonneg (xgt _ _ _ _ _ _ (hχ _))
            (div_nonneg (xcV _ _) (Nat.cast_nonneg _)))
            (div_nonneg (xcV _ _) (Nat.cast_nonneg _))
        exact (mul_le_mul_of_nonneg_left hc hweight).trans_eq (mul_comm _ _)
      · rw [xdQ χ i t (mem_powerset.mp hp.2) hd]
        simp
    · rw [xdP χ i t (mem_powerset.mp hp.1) ha]
      simp
  · simp only [he,ite_false,mul_zero,le_refl]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def xbe (B L T H:ℕ) (τ C:ℝ)
    {M:ℕ} (χ:xag M → ℝ) (i t:Fin M):ℝ:=
  ∑ S ∈ (xaa B).powerset,∑ R ∈ (xaa B).powerset,
    xae (xaa B) (fun p => 1/(p:ℝ)) S*
    xae (xaa B) (fun p => 1/(p:ℝ)) R*
      (xaG B L T H M τ C χ i t S R)^2
theorem xel {B:ℕ} {S:Finset ℕ}
    (hS:S ∈ (xaa B).powerset) :
    0 ≤ xae (xaa B) (fun p => 1/(p:ℝ)) S:=
  xcL B ⟨S,hS⟩
theorem xgJ
    (hM:PublishedInputs.xah)
    {L:ℕ} (hL:1 ≤ L) {τ:ℝ} (hτ:0 ≤ τ) (hτsmall:τ ≤ xaN) :
    ∀ᶠ B:ℕ in atTop,∀ (T H M:ℕ) (C:ℝ)
      (χ:xag M → ℝ),(∀ e,0 ≤ χ e ∧ χ e ≤ 1) →
      ∀ (i t:Fin M),i < t →
        xbe B L T H τ C χ i t ≤
          (B:ℝ)^(-(22/100:ℝ))*xcz B L T H τ C χ i t:=by
  filter_upwards [xic hM hL hτ hτsmall] with B hB
  intro T H M C χ hχ i t hit
  have hpoint (S R:Finset ℕ):(xaG B L T H M τ C χ i t S R)^2 ≤
      (B:ℝ)^(-(22/100:ℝ))*(xaV B L T H τ C i t S R).card*
        xaG B L T H M τ C χ i t S R:=by
    have hh:=hB C T H M (Function.update (fun _ => S) t R) χ hχ i t hit
    change (xaG B L T H M τ C χ i t S R)^2 ≤
      (B:ℝ)^(-(22/100:ℝ))*
      (xaV B L T H τ C i t
        ((Function.update (fun _ => S) t R) i) ((Function.update (fun _ => S) t R) t)).card*
      xaG B L T H M τ C χ i t S R at hh
    simpa only [Function.update_of_ne (ne_of_lt hit),Function.update_self] using hh
  unfold xbe xcz
  rw [mul_sum]
  apply sum_le_sum
  intro S hS
  rw [mul_sum]
  apply sum_le_sum
  intro R hR
  have hh:=mul_le_mul_of_nonneg_left (hpoint S R)
    (mul_nonneg (xel hS) (xel hR))
  exact hh.trans_eq (by ring)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xgI
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {L:ℕ} (hL:10000 ≤ L) {η cap:ℝ} (hη:0 < η) (hcap:0 < cap) :
    ∃ τ K:ℝ,0 < τ ∧ τ ≤ cap ∧ τ ≤ xaN ∧ 0 < K ∧
      ∀ᶠ B:ℕ in atTop,∀ (T H M:ℕ) (C:ℝ),
        0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
        ∀ (χ:xag M → ℝ),(∀ e,0 ≤ χ e ∧ χ e ≤ 1) →
        ∀ (i t:Fin M),i < t → t.val-i.val ≤ xad B →
          ((t.val-i.val:ℕ):ℝ) ≤ (B:ℝ)^2 →
          η*(B:ℝ)^(32/100:ℝ) ≤ ((t.val-i.val:ℕ):ℝ) →
          xbe B L T H τ C χ i t ≤
            K/(T:ℝ)*(B:ℝ)^(-(21/100:ℝ))*xai 24 (t.val-i.val):=by
  obtain ⟨τ,hτ,hτcap,hτsampling,hcount⟩:=xjR hFord hM hL hη hcap
  obtain ⟨K,hK,hfirst⟩:=xgu hFord hM
  refine ⟨τ,2*K,hτ,hτcap,hτsampling,by positivity,?_⟩
  filter_upwards [hcount,hfirst,xgJ hM
    (show 1 ≤ L by omega) hτ.le hτsampling,eventually_ge_atTop 10]
    with B hcount hfirst hsquare hB
  intro T H M C hT hTs χ hχ i t hit hcut hjB hjlow
  have hTlarge:(T:ℝ) ≤ Real.exp B:=hTs.trans (Real.exp_le_exp.mpr (by
    nlinarith [show (0:ℝ) ≤ B from Nat.cast_nonneg B]))
  have hj:0 < t.val-i.val:=Nat.sub_pos_of_lt hit
  have hweighted:=xgA χ (fun e => (hχ e).1) i t hit
    (Q:=2*(B:ℝ)^(8/1000:ℝ)) (by
      intro A hA D hD he ha hd
      have hsizeA:(∏ p ∈ A,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B):=by
        obtain ⟨_,_,_,hc,_,_,_,_,_,_,hclo,hchi,hlo,hhi,_,_⟩:=he
        exact xcK hB hTs ⟨_,hc,hclo,hchi,hlo,hhi⟩
      have hsizeD:(∏ p ∈ D,p:ℕ) ≤ Real.exp ((16/5:ℝ)*B):=by
        obtain ⟨_,_,_,hc,_,_,_,_,_,_,hclo,hchi,_,_,hlo,hhi⟩:=he
        exact xcK hB hTs ⟨_,hc,hclo,hchi,hlo,hhi⟩
      exact hcount T H M C i t A D hTlarge (mem_powerset.mp hA) (mem_powerset.mp hD)
        ha hd hsizeA hsizeD hj hcut hjB hjlow)
  have hbpos:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hpower:(B:ℝ)^(-(22/100:ℝ))*(B:ℝ)^(8/1000:ℝ) ≤
      (B:ℝ)^(-(21/100:ℝ)):=by
    rw [← Real.rpow_add hbpos]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega:1 ≤ B))
    norm_num
  have hbase:0 ≤ 2*K/(T:ℝ)*xai 24 (t.val-i.val):=
    mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg T))
      (zero_le_one.trans (xbT (by norm_num) _))
  calc
    _ ≤ (B:ℝ)^(-(22/100:ℝ))*xcz B L T H τ C χ i t:=
      hsquare T H M C χ hχ i t hit
    _ ≤ (B:ℝ)^(-(22/100:ℝ))*(2*(B:ℝ)^(8/1000:ℝ)*xcI B L T H τ C χ i t):=
      mul_le_mul_of_nonneg_left hweighted (Real.rpow_nonneg hbpos.le _)
    _ ≤ (B:ℝ)^(-(22/100:ℝ))*(2*(B:ℝ)^(8/1000:ℝ)*
        (K/(T:ℝ)*xai 24 (t.val-i.val))):=by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hbpos.le _)
      exact mul_le_mul_of_nonneg_left (hfirst L T H M τ C hT hTs χ (fun e => (hχ e).2) i t hit)
        (by positivity)
    _ = (2*K/(T:ℝ)*xai 24 (t.val-i.val))*
        ((B:ℝ)^(-(22/100:ℝ))*(B:ℝ)^(8/1000:ℝ)):=by ring
    _ ≤ (2*K/(T:ℝ)*xai 24 (t.val-i.val))*(B:ℝ)^(-(21/100:ℝ)):=
      mul_le_mul_of_nonneg_left hpower hbase
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem xgL (B L T H:ℕ) (τ C:ℝ) {M:ℕ}
    (χ:xag M → ℝ) (i t:Fin M) :
    xbe B L T H τ C χ i t = xbe B L T H τ C χ t i:=by
  unfold xbe
  rw [sum_comm]
  apply sum_congr rfl
  intro R _
  apply sum_congr rfl
  intro S _
  rw [xdh]
  ring
theorem xgH {B L T H M:ℕ} {τ C:ℝ}
    (χ:xag M → ℝ) (i t:Fin M) (S R:Finset ℕ)
    (hshort:Nat.dist i.val t.val ≤ H) :
    xaG B L T H M τ C χ i t S R = 0:=by
  have hf (i t:Fin M) (hit:i < t) (S R:Finset ℕ)
      (hshort:t.val-i.val ≤ H):xaG B L T H M τ C χ i t S R = 0:=by
    rw [xdR χ i t hit]
    apply sum_eq_zero
    intro ab hab
    have he:=(mem_filter.mp hab).2
    have hlag:=he.2.1
    change H < t.val-i.val at hlag
    omega
  rcases lt_trichotomy i t with hit | rfl | hti
  · apply hf i t hit S R
    simpa only [Nat.dist_eq_sub_of_le hit.le] using hshort
  · exact xcA _ _ _ _ _ _ _ _ _ _ _
  · rw [xdh]
    apply hf t i hti R S
    simpa only [Nat.dist_eq_sub_of_le_right hti.le] using hshort
theorem xdS (B L T H:ℕ) (τ C:ℝ) {M:ℕ}
    (χ:xag M → ℝ) (i:Fin M) :
    xbe B L T H τ C χ i i = 0:=by
  unfold xbe
  simp only [xcA,zero_pow (by norm_num:2 ≠ 0),mul_zero,sum_const_zero]
theorem xgN {B L T H M:ℕ} {τ C:ℝ}
    (χ:xag M → ℝ) (i t:Fin M) (hshort:Nat.dist i.val t.val ≤ H) :
    xbe B L T H τ C χ i t = 0:=by
  unfold xbe
  simp only [xgH χ i t _ _ hshort,
    zero_pow (by norm_num:2 ≠ 0),mul_zero,sum_const_zero]
theorem xgM {B L T H M:ℕ} {τ C:ℝ}
    (χ:xag M → ℝ) (i t:Fin M) (hfar:T ≤ Nat.dist i.val t.val) :
    xbe B L T H τ C χ i t = 0:=by
  unfold xbe
  simp only [xgG χ i t _ _ hfar,
    zero_pow (by norm_num:2 ≠ 0),mul_zero,sum_const_zero]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xgK
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {L:ℕ} (hL:10000 ≤ L) {η cap:ℝ} (hη:0 < η) (hcap:0 < cap) :
    ∃ τ K:ℝ,0 < τ ∧ τ ≤ cap ∧ τ ≤ xaN ∧ 0 < K ∧
      ∀ᶠ B:ℕ in atTop,∀ (T H M:ℕ) (C:ℝ),
        0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
        T ≤ xad B → (T:ℝ) ≤ (B:ℝ)^2 →
        η*(B:ℝ)^(32/100:ℝ) ≤ H →
        ∀ (χ:xag M → ℝ),(∀ e,0 ≤ χ e ∧ χ e ≤ 1) →
        ∀ i:Fin M,(∑ t:Fin M,xbe B L T H τ C χ i t) ≤
          K*(B:ℝ)^(-(21/100:ℝ)):=by
  obtain ⟨τ,K,hτ,hτcap,hτsampling,hK,hbound⟩:=xgI hFord hM hL hη hcap
  refine ⟨τ,2*Real.exp 24*K,hτ,hτcap,hτsampling,by positivity,?_⟩
  filter_upwards [hbound] with B hB
  intro T H M C hT hTs hcut hT2 hH χ hχ i
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  let c:=K/(T:ℝ)*(B:ℝ)^(-(21/100:ℝ))
  have hc:0 ≤ c:=mul_nonneg (div_nonneg hK.le hTr.le) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hpoint (t:Fin M):xbe B L T H τ C χ i t ≤
      c*(if i ≠ t ∧ Nat.dist i.val t.val < T then xai 24 (Nat.dist i.val t.val) else 0):=by
    by_cases heq:i = t
    · subst t
      simp only [xdS,ne_eq,not_true_eq_false,false_and,ite_false,mul_zero,le_refl]
    by_cases hfar:T ≤ Nat.dist i.val t.val
    · rw [xgM χ i t hfar,if_neg (by omega),mul_zero]
    have hdist:Nat.dist i.val t.val < T:=Nat.lt_of_not_ge hfar
    rw [if_pos ⟨heq,hdist⟩]
    by_cases hshort:Nat.dist i.val t.val ≤ H
    · rw [xgN χ i t hshort]
      exact mul_nonneg hc (zero_le_one.trans (xbT (by norm_num) _))
    have hjcut:Nat.dist i.val t.val ≤ xad B:=hdist.le.trans hcut
    have hjB:(Nat.dist i.val t.val:ℝ) ≤ (B:ℝ)^2:=
      (show (Nat.dist i.val t.val:ℝ) ≤ T by exact_mod_cast hdist.le).trans hT2
    have hjlow:η*(B:ℝ)^(32/100:ℝ) ≤ (Nat.dist i.val t.val:ℝ):=
      hH.trans (by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hshort)))
    rcases lt_or_gt_of_ne heq with hit | hti
    · have hh:=hB T H M C hT hTs χ hχ i t hit
      simpa only [Nat.dist_eq_sub_of_le hit.le] using hh
        (by simpa only [Nat.dist_eq_sub_of_le hit.le] using hjcut)
        (by simpa only [Nat.dist_eq_sub_of_le hit.le] using hjB)
        (by simpa only [Nat.dist_eq_sub_of_le hit.le] using hjlow)
    · rw [xgL B L T H τ C χ i t]
      have hh:=hB T H M C hT hTs χ hχ t i hti
      simpa only [Nat.dist_eq_sub_of_le_right hti.le] using hh
        (by simpa only [Nat.dist_eq_sub_of_le_right hti.le] using hjcut)
        (by simpa only [Nat.dist_eq_sub_of_le_right hti.le] using hjB)
        (by simpa only [Nat.dist_eq_sub_of_le_right hti.le] using hjlow)
  calc
    _ ≤ ∑ t:Fin M,c*(if i ≠ t ∧ Nat.dist i.val t.val < T then
        xai 24 (Nat.dist i.val t.val) else 0):=sum_le_sum (fun t _ => hpoint t)
    _ = c*∑ t:Fin M,if i ≠ t ∧ Nat.dist i.val t.val < T then
        xai 24 (Nat.dist i.val t.val) else 0:=(mul_sum _ _ _).symm
    _ ≤ c*(2*Real.exp 24*T):=mul_le_mul_of_nonneg_left (xhg i T) hc
    _ = _:=by
      dsimp only [c]
      field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def xev (B L T H M:ℕ) (τ C:ℝ)
    (χ:xag M → ℝ) (i k:Fin M)
    (a b:(xaa B).powerset):ℝ:=
  xaG B L T H M τ C χ i k a.val b.val
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
theorem xhI (B:ℕ) (F:Finset ℕ → Finset ℕ → ℝ) :
    xaW (xbD B) (fun S =>
      xaW (xbD B) (fun R => F S.val R.val)) =
    ∑ S ∈ (xaa B).powerset,∑ R ∈ (xaa B).powerset,
      xae (xaa B) (fun p => 1/(p:ℝ)) S*
      xae (xaa B) (fun p => 1/(p:ℝ)) R*F S R:=by
  unfold xaW xbD
  calc
    _ = ∑ S ∈ (xaa B).powerset,
        xae (xaa B) (fun p => 1/(p:ℝ)) S*
          ∑ R:(xaa B).powerset,
            xae (xaa B) (fun p => 1/(p:ℝ)) R.val*F S R.val:=
      sum_coe_sort _ _
    _ = _:=by
      apply sum_congr rfl
      intro S _
      rw [sum_coe_sort (xaa B).powerset
        (fun R => xae (xaa B) (fun p => 1/(p:ℝ)) R*F S R),mul_sum]
      apply sum_congr rfl
      intro R _
      ring
theorem xid (B L T H M:ℕ) (τ C:ℝ)
    (χ:xag M → ℝ) (i:Fin M) :
    xds (fun _:Fin M => xbD B)
      (xev B L T H M τ C χ) i =
      ∑ t:Fin M,xbe B L T H τ C χ i t:=by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,xdS,zero_add]
  unfold xds
  rw [xhs]
  apply sum_congr rfl
  intro t _
  exact xhI B
    (fun S R => (xaG B L T H M τ C χ i t S R)^2)
theorem xie
    (hFord:PublishedInputs.xam)
    (hM:PublishedInputs.xah)
    {L:ℕ} (hL:10000 ≤ L) {η cap:ℝ} (hη:0 < η) (hcap:0 < cap) :
    ∃ τ K:ℝ,0 < τ ∧ τ ≤ cap ∧ τ ≤ xaN ∧ 0 < K ∧
      ∀ᶠ B:ℕ in atTop,∀ (T H M:ℕ) (C:ℝ),
        0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
        T ≤ xad B → (T:ℝ) ≤ (B:ℝ)^2 →
        η*(B:ℝ)^(32/100:ℝ) ≤ H →
        ∀ (χ:xag M → ℝ),(∀ e,0 ≤ χ e ∧ χ e ≤ 1) →
        ∀ i:Fin M,
          xds (fun _:Fin M => xbD B)
            (xev B L T H M τ C χ) i ≤ K*(B:ℝ)^(-(21/100:ℝ)):=by
  obtain ⟨τ,K,hτ,hτcap,hτsampling,hK,hbound⟩:=xgK hFord hM hL hη hcap
  refine ⟨τ,K,hτ,hτcap,hτsampling,hK,?_⟩
  filter_upwards [hbound] with B hB
  intro T H M C hT hTs hcut hT2 hH χ hχ i
  rw [xid]
  exact hB T H M C hT hTs hcut hT2 hH χ hχ i
end JointDickman
end OAI
open OAI.JointDickman OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H1_R1 OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem OMA.solution:OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1:=by
  intro hmr
  rw [row.choose_spec]
  intro L hL a b
  exact xie xhx hmr hL (η:=a) (cap:=b)
