import OMAReductions.R_erdos_928_R1_H3_R1_H4_R1
/-!
改编自 OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15（Apache-2.0），
使用平滑放大的一阶矩、二阶矩与算术图相关估计。
-/
namespace OAI
namespace JointDickman
open ArithmeticFunction Finset
noncomputable def Zbo (z:ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if Squarefree n then z^cardFactors n else 0,by simp⟩
noncomputable def Zbd (E:Finset ℕ) (z:ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if Disjoint n.primeFactors E then Zbo z n else 0,by simp⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def Zei (z Y:ℝ):ℝ:=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊,Zbo z n
noncomputable def Zej (z:ℝ):ℝ:=
  (∏' p : {p:ℕ // p.Prime},
    (1+z/(p.val:ℝ))*(1 - 1/(p.val:ℝ))^z)/Real.Gamma z
namespace PublishedInputs
def SquarefreeSelbergDelangeInput:Prop:=
  ∀ z:ℝ,z = 1/4 ∨ z = 1/2 →
    ∃ c:ℕ → ℝ,c 0 = Zej z ∧ 0 < c 0 ∧
      ∀ H:ℕ,∃ C:ℝ,0 ≤ C ∧ ∀ Y:ℝ,3 ≤ Y →
        |Zei z Y -
          Y * ∑ j ∈ range (H+1),c j*(Real.log Y)^(z - 1 - j)| ≤
            C*Y*(Real.log Y)^(z - 2 - H)
def PrimeReciprocalMertensInput:Prop:=
  ∃ M C:ℝ,0 ≤ C ∧ ∀ x:ℝ,2 ≤ x →
    |(∑ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ)) -
      Real.log (Real.log x) - M| ≤ C/Real.log x
def PrimeProductMertensInput:Prop:=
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
noncomputable def ZbK:ℝ:=(1 - Real.log 2)/2
noncomputable def Zao (τ:ℝ):ℝ:=ZbK+τ*Real.log 2
noncomputable def samplingTau:ℝ:=1/1000
theorem Zek:0 < ZbK:=by
  have h:=Real.log_two_lt_d9
  unfold ZbK
  linarith
theorem ZcZ:Monotone Zao:=by
  intro a b hab
  unfold Zao
  have hmul:=mul_le_mul_of_nonneg_right hab
    (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  linarith
theorem Zel :
    2*Zao samplingTau < (32/100:ℝ) ∧
      (7/100:ℝ) < 1 - 6*Zao samplingTau ∧
      (229/1000:ℝ) < 1 - 5*Zao samplingTau:=by
  have hlo:=Real.log_two_gt_d9
  have hhi:=Real.log_two_lt_d9
  unfold Zao ZbK samplingTau
  constructor
  · linarith
  constructor <;> linarith
theorem Zem {τ:ℝ} (hτ:τ ≤ samplingTau) :
    2*Zao τ < (32/100:ℝ) ∧
      (7/100:ℝ) < 1 - 6*Zao τ ∧
      (229/1000:ℝ) < 1 - 5*Zao τ:=by
  have hm:=ZcZ hτ
  obtain ⟨h₂,h₆,h₅⟩:=Zel
  constructor
  · linarith
  constructor <;> linarith
theorem Zda {a b:ℝ} (hab:a < b) :
    Tendsto (fun B:ℝ => B^a/B^b) atTop (𝓝 0):=by
  have h:=tendsto_rpow_neg_atTop (sub_pos.mpr hab)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
  rw [← Real.rpow_sub hB]
  congr 1
  ring
theorem Zen {k:ℕ} (hk:k < 1000) :
    Tendsto (fun B:ℝ => B^k/B^(1000:ℕ)) atTop (𝓝 0):=by
  have h:(k:ℝ) < (1000:ℝ):=by exact_mod_cast hk
  have hlim:=Zda h
  change Tendsto (fun B:ℝ => B^(k:ℝ)/B^((1000:ℕ):ℝ))
    atTop (𝓝 0) at hlim
  simpa only [Real.rpow_natCast] using hlim
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology BigOperators
noncomputable def largePrimeSet (N y:ℝ):Finset ℕ:=
  (Nat.primesLE ⌊N⌋₊).filter (fun p => y < (p:ℝ))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def Zbi (x:ℝ):ℝ:=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊,1/(p:ℝ)
theorem Zcw (N:ℕ) :
    Nat.primesLE N = (Icc 2 N).filter Nat.Prime:=by
  apply Finset.ext
  intro p
  simp only [Nat.mem_primesLE,mem_filter,mem_Icc]
  constructor
  · rintro ⟨hle,hp⟩
    exact ⟨⟨hp.two_le,hle⟩,hp⟩
  · rintro ⟨⟨_,hle⟩,hp⟩
    exact ⟨hle,hp⟩
theorem Zeo {N y:ℝ} (hy:0 ≤ y) :
    largePrimeSet N y = Nat.primesLE ⌊N⌋₊ \ Nat.primesLE ⌊y⌋₊:=by
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff]
  simp only [largePrimeSet,Finset.mem_filter,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpN,hp⟩,hpy⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    rintro ⟨hpy',_⟩
    exact (not_le_of_gt hpy) ((Nat.le_floor_iff hy).mp hpy')
  · rintro ⟨⟨hpN,hp⟩,hnot⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    by_contra h
    exact hnot ⟨Nat.le_floor (le_of_not_gt h),hp⟩
theorem Zep {N y:ℝ} (hy:0 ≤ y) (hyN:y ≤ N) :
    (∑ p ∈ largePrimeSet N y,1/(p:ℝ)) = Zbi N - Zbi y:=by
  have hsub:Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊N⌋₊:=by
    intro p hp
    obtain ⟨hpy,hp⟩:=Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpy.trans (Nat.floor_mono hyN),hp⟩
  rw [Zeo hy]
  exact eq_sub_of_add_eq (sum_sdiff hsub)
namespace PublishedInputs
end PublishedInputs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def Zak {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (S:Finset α):ℝ:=
  (∏ p ∈ S,q p) * ∏ p ∈ P \ S,(1 - q p)
theorem Zcg {α:Type*} [DecidableEq α]
    {P S:Finset α} {q:α → ℝ} (hS:S ⊆ P)
    (hq : ∀ p ∈ P,0 ≤ q p ∧ q p ≤ 1) :
    0 ≤ Zak P q S:=by
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun p hp => (hq p (hS hp)).1)
  · exact Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hq p
      (Finset.mem_sdiff.mp hp).1).2)
theorem Zcx {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) :
    ∑ S ∈ P.powerset,Zak P q S = 1:=by
  simp only [Zak]
  rw [← Finset.prod_add]
  simp
theorem Zcy {α:Type*} [DecidableEq α]
    (P:Finset α) (q v:α → ℝ) :
    ∑ S ∈ P.powerset,Zak P q S*(∏ p ∈ S,v p) =
      ∏ p ∈ P,(1 - q p+q p*v p):=by
  calc
    _ = ∑ S ∈ P.powerset,
        (∏ p ∈ S,q p*v p) * ∏ p ∈ P \ S,(1 - q p):=by
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.prod_mul_distrib]
      unfold Zak
      ring
    _ = _:=by rw [← Finset.prod_add]; congr 1; ext p; ring
theorem ZbY {P:Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    {S T:Finset ℕ} (hS:S ⊆ P) (hT:T ⊆ P)
    (heq:(∏ p ∈ S,p) = ∏ p ∈ T,p):S = T:=by
  have hSF:=Nat.primeFactors_prod (fun p hp => hP p (hS hp))
  have hTF:=Nat.primeFactors_prod (fun p hp => hP p (hT hp))
  rw [← hSF,← hTF,heq]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def Zbw {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    (a : ∀ i,Ω i → ℝ) (x : ∀ i,Ω i):ℝ:=∏ i,a i (x i)
theorem Zeq {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    (a : ∀ i,Ω i → ℝ) (ha : ∀ i x,0 ≤ a i x) (x : ∀ i,Ω i) :
    0 ≤ Zbw a x:=
  Finset.prod_nonneg (fun i _ => ha i (x i))
theorem Zer {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    [∀ i,Fintype (Ω i)] (a : ∀ i,Ω i → ℝ)
    (ha : ∀ i,∑ x,a i x = 1) : ∑ x,Zbw a x = 1:=by
  classical
  unfold Zbw
  rw [← Fintype.prod_sum]
  simp only [ha,Finset.prod_const_one]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem Zdb (Q:Finset ℕ) {N:ℕ} (hN:N ≠ 0)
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
theorem Zdc {x:ℝ} (hx:0 ≤ x) (hxhalf:x ≤ 1/2) :
    |Real.log (1 - x)+x| ≤ 2*x^2:=by
  have habs : |x| < 1:=by rw [abs_of_nonneg hx]; linarith
  have h:=Real.abs_log_sub_add_sum_range_le habs 1
  have hbase : |Real.log (1 - x)+x| ≤ x^2/(1 - x):=by
    simpa [abs_of_nonneg hx,add_comm] using h
  have hden:0 < 1 - x:=by linarith
  apply hbase.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith [sq_nonneg x,mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2*x by linarith)]
theorem Zes {ι:Type*} (P:Finset ι) (x:ι → ℝ)
    (hx : ∀ i ∈ P,0 ≤ x i ∧ x i ≤ 1/2) :
    |Real.log (∏ i ∈ P,(1 - x i)) + ∑ i ∈ P,x i| ≤ 2 * ∑ i ∈ P,(x i)^2:=by
  rw [Real.log_prod (fun i hi => by linarith [(hx i hi).2]),← sum_add_distrib]
  calc
    _ ≤ ∑ i ∈ P,|Real.log (1 - x i)+x i|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ P,2*(x i)^2:=sum_le_sum fun i hi =>
      Zdc (hx i hi).1 (hx i hi).2
    _ = _:=(mul_sum _ _ _).symm
theorem Zet (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) {N:ℕ} (hN:N ≠ 0)
    (hcut : ∀ p ∈ P,N < p) :
    |Real.log (∏ p ∈ P,(1 - z/(p:ℝ)))+z * ∑ p ∈ P,1/(p:ℝ)| ≤
      2*z^2/(N:ℝ):=by
  have hx (p:ℕ) (hp:p ∈ P):0 ≤ z/(p:ℝ) ∧ z/(p:ℝ) ≤ 1/2:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).pos
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hP p hp).two_le
    exact ⟨div_nonneg hz hp0.le,(div_le_iff₀ hp0).mpr (by linarith)⟩
  have h:=Zes P (fun p => z/(p:ℝ)) hx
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
        (mul_le_mul_of_nonneg_left (Zdb P hN hcut) (sq_nonneg z))
        (by norm_num)
    _ = _:=by ring
theorem Zdd {ι:Type*} (P:Finset ι) (x:ι → ℝ)
    (hx : ∀ i ∈ P,0 ≤ x i ∧ x i ≤ 1/2) :
    (∏ i ∈ P,(1 - x i)⁻¹) ≤ Real.exp (2 * ∑ i ∈ P,x i):=by
  have hpoint (i:ι) (hi:i ∈ P):(1 - x i)⁻¹ ≤ Real.exp (2*x i):=by
    have hpos:0 < 1 - x i:=by linarith [(hx i hi).2]
    have herr:=Zdc (hx i hi).1 (hx i hi).2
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
noncomputable def Zap (P:Finset ℕ) (z:ℝ):ℝ:=
  ∏ p ∈ P,(1 - z/(p:ℝ))
theorem Zde
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ X Y:ℝ,2 ≤ X → X ≤ Y →
      |(∑ p ∈ largePrimeSet Y X,1/(p:ℝ)) -
        (Real.log (Real.log Y) - Real.log (Real.log X))| ≤
        C/Real.log Y+C/Real.log X:=by
  obtain ⟨M,C,hC,hbound⟩:=hM
  refine ⟨C,hC,fun X Y hX hXY => ?_⟩
  have hY:2 ≤ Y:=hX.trans hXY
  have h₁ : |Zbi X - Real.log (Real.log X) - M| ≤ C/Real.log X:=by
    simpa [Zbi,Zcw] using hbound X hX
  have h₂ : |Zbi Y - Real.log (Real.log Y) - M| ≤ C/Real.log Y:=by
    simpa [Zbi,Zcw] using hbound Y hY
  rw [Zep (by linarith) hXY]
  calc
    _ = |(Zbi Y - Real.log (Real.log Y) - M) -
        (Zbi X - Real.log (Real.log X) - M)|:=by congr 1; ring
    _ ≤ |Zbi Y - Real.log (Real.log Y) - M| +
        |Zbi X - Real.log (Real.log X) - M|:=abs_sub _ _
    _ ≤ _:=add_le_add h₂ h₁
theorem Zeu
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ (N:ℕ) (Y z:ℝ),2 ≤ N → (N:ℝ) ≤ Y →
      0 ≤ z → z ≤ 1 →
      |Real.log (Zap (largePrimeSet Y N) z) +
        z*Real.log (Real.log Y/Real.log N)| ≤
        2*z^2/(N:ℝ)+z*(C/Real.log Y+C/Real.log N):=by
  obtain ⟨C,hC,hinterval⟩:=Zde hM
  refine ⟨C,hC,fun N Y z hN hNY hz hz1 => ?_⟩
  have hNreal:(2:ℝ) ≤ N:=by exact_mod_cast hN
  have hlogN:0 < Real.log N:=Real.log_pos (by linarith)
  have hlogY:0 < Real.log Y:=Real.log_pos (by linarith)
  have hP : ∀ p ∈ largePrimeSet Y (N:ℝ),p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hcut : ∀ p ∈ largePrimeSet Y (N:ℝ),N < p:=by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2
  have h₁:=Zet (largePrimeSet Y N) hP hz hz1
    (show N ≠ 0 by omega) hcut
  have h₂:=hinterval (N:ℝ) Y hNreal hNY
  have hlog:Real.log (Real.log Y/Real.log N) =
      Real.log (Real.log Y) - Real.log (Real.log N):=
    Real.log_div hlogY.ne' hlogN.ne'
  let S:=∑ p ∈ largePrimeSet Y (N:ℝ),1/(p:ℝ)
  change |Real.log (Zap (largePrimeSet Y N) z)+z*Real.log (Real.log Y/Real.log N)| ≤ _
  calc
    _ = |(Real.log (Zap (largePrimeSet Y N) z)+z*S) +
        z*(Real.log (Real.log Y/Real.log N) - S)|:=by congr 1; ring
    _ ≤ |Real.log (Zap (largePrimeSet Y N) z)+z*S| +
        |z*(Real.log (Real.log Y/Real.log N) - S)|:=abs_add_le _ _
    _ ≤ 2*z^2/(N:ℝ)+z*(C/Real.log Y+C/Real.log N):=by
      apply add_le_add h₁
      rw [abs_mul,abs_of_nonneg hz,abs_sub_comm,hlog]
      exact mul_le_mul_of_nonneg_left h₂ hz
theorem Zev
    (hM:PublishedInputs.PrimeReciprocalMertensInput)
    (N:ℕ → ℕ) (Y:ℕ → ℝ) (hN:Tendsto N atTop atTop)
    (hY:Tendsto Y atTop atTop) (hNY : ∀ᶠ B in atTop,(N B:ℝ) ≤ Y B)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) :
    Tendsto (fun B => Zap (largePrimeSet (Y B) (N B)) z *
      (Real.log (Y B)/Real.log (N B))^z) atTop (𝓝 1):=by
  obtain ⟨C,_,hbound⟩:=Zeu hM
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
  let E:=fun B => Real.log (Zap (largePrimeSet (Y B) (N B)) z) +
    z*Real.log (Real.log (Y B)/Real.log (N B))
  have hE:Tendsto E atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
    filter_upwards [hN.eventually (eventually_ge_atTop 2),hNY] with B hNB hNYB
    simpa [E,Real.norm_eq_abs] using hbound (N B) (Y B) z hNB hNYB hz hz1
  have hexp:=Real.continuous_exp.continuousAt.tendsto.comp hE
  have heq:(fun B => Real.exp (E B)) =ᶠ[atTop]
      (fun B => Zap (largePrimeSet (Y B) (N B)) z *
        (Real.log (Y B)/Real.log (N B))^z):=by
    filter_upwards [hN.eventually (eventually_ge_atTop 2),hNY] with B hNB hNYB
    have hN2:(2:ℝ) ≤ N B:=by exact_mod_cast hNB
    have hlogN:0 < Real.log (N B):=Real.log_pos (by linarith)
    have hlogY:0 < Real.log (Y B):=Real.log_pos (by linarith)
    have hprod:0 < Zap (largePrimeSet (Y B) (N B)) z:=by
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
open Finset ArithmeticFunction
theorem Zew (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
    Squarefree (∏ p ∈ S,p):=by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
  · exact fun p hp => (hS p hp).squarefree
theorem Zcz (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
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
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Asymptotics
open scoped Topology
def Zac (B:ℕ):ℕ:=B^1000
noncomputable def Zbp (B:ℕ):ℝ:=Real.exp (4*(B:ℝ))
noncomputable def Zae (B:ℕ):ℝ:=
  (B:ℝ)/(1000*Real.log B)
noncomputable def Zaa (B:ℕ):Finset ℕ:=
  largePrimeSet (Zbp B) (Zac B)
theorem ZcA:Tendsto Zac atTop atTop:=
  tendsto_pow_atTop (by norm_num:(1000:ℕ) ≠ 0)
theorem Zex:Tendsto Zbp atTop atTop:=
  Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:(0:ℝ) < 4))
theorem Zey :
    ∀ᶠ B in atTop,(Zac B:ℝ) ≤ Zbp B:=by
  have h:=(isLittleO_pow_exp_pos_mul_atTop 1000 (by norm_num:(0:ℝ) < 4)).def
    (by norm_num:(0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with B hB
  have hpow:(0:ℝ) ≤ (B:ℝ)^1000:=pow_nonneg (Nat.cast_nonneg B) _
  simpa only [Real.norm_eq_abs,abs_of_nonneg hpow,
    abs_of_pos (Real.exp_pos _),one_mul,Zac,Zbp,
    Nat.cast_pow] using hB
theorem ZbL {B:ℕ} (hB:1 < B):0 < Zae B:=by
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  exact div_pos (by linarith) (mul_pos (by norm_num) (Real.log_pos hBreal))
theorem Zez:Tendsto Zae atTop atTop:=by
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
  simp only [Zae,Pi.inv_apply,mul_inv_rev,inv_div]
  ring
theorem ZeA (B:ℕ) :
    Real.log (Zbp B)/Real.log (Zac B) =
      4*Zae B:=by
  simp only [Zbp,Real.log_exp,Zac,Nat.cast_pow,
    Real.log_pow,Zae]
  ring
theorem ZeB
    (hM:PublishedInputs.PrimeReciprocalMertensInput)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) :
    Tendsto (fun B => Zap (Zaa B) z *
      Zae B^z) atTop (𝓝 ((4:ℝ)^(-z))):=by
  have h:=Zev hM Zac Zbp
    ZcA Zex Zey hz hz1
  simp_rw [ZeA] at h
  have hdiv:=h.div_const ((4:ℝ)^z)
  have heq:(fun B => Zap (largePrimeSet (Zbp B)
      (Zac B)) z*(4*Zae B)^z/(4:ℝ)^z)
      =ᶠ[atTop] (fun B => Zap (Zaa B) z*Zae B^z):=by
    filter_upwards [eventually_gt_atTop 1] with B hB
    rw [Real.mul_rpow (by norm_num:(0:ℝ) ≤ 4) (ZbL hB).le]
    change _ = Zap (largePrimeSet (Zbp B) (Zac B)) z*_
    have hfour:(4:ℝ)^z ≠ 0:=(Real.rpow_pos_of_pos (by norm_num) z).ne'
    field_simp
  simpa [Real.rpow_neg (by norm_num:(0:ℝ) ≤ 4)] using hdiv.congr' heq
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem ZcB (E:Finset ℕ) (hE : ∀ p ∈ E,p.Prime)
    {z:ℝ} (hz:0 ≤ z) (hz1:z ≤ 1) :
    0 ≤ Zap E z ∧ Zap E z ≤ 1:=by
  have hlocal (p:ℕ) (hp:p ∈ E):0 ≤ 1 - z/(p:ℝ) ∧ 1 - z/(p:ℝ) ≤ 1:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hE p hp).pos
    have hp1:(1:ℝ) ≤ p:=by exact_mod_cast (hE p hp).one_le
    have hdiv:z/(p:ℝ) ≤ 1:=(div_le_one hp0).mpr (hz1.trans hp1)
    constructor
    · linarith
    · linarith [div_nonneg hz hp0.le]
  exact ⟨prod_nonneg (fun p hp => (hlocal p hp).1),
    prod_le_one (fun p hp => (hlocal p hp).1) (fun p hp => (hlocal p hp).2)⟩
theorem Zah (B:ℕ) : ∀ p ∈ Zaa B,p.Prime:=by
  intro p hp
  exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
theorem ZcC {B:ℕ} (hB:1 < B) :
    Zae B*Real.log (Zac B) = B:=by
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  have hlog:Real.log B ≠ 0:=(Real.log_pos hBreal).ne'
  simp only [Zae,Zac,Nat.cast_pow,Real.log_pow]
  norm_num
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def Zat (B:ℕ):ℝ:=
  Real.log (Zac B)*Zae B^(1/2:ℝ)
noncomputable def Zab (B n:ℕ):ℝ:=
  Zat B*Zbd (Nat.primesLE (Zac B)) (1/2) n
theorem Zbj (B:ℕ):0 ≤ Zat B:=by
  unfold Zat
  exact mul_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg
    (div_nonneg (Nat.cast_nonneg B) (mul_nonneg (by norm_num) (Real.log_natCast_nonneg B))) _)
theorem Zaq (B n:ℕ):0 ≤ Zab B n:=by
  have hs:=Zbj B
  unfold Zab Zbd Zbo
  simp only [ArithmeticFunction.coe_mk]
  split_ifs <;> positivity
theorem ZeC : ∀ᶠ B:ℕ in atTop,Zat B ≤ B:=by
  filter_upwards [Zez.eventually_ge_atTop 1,eventually_gt_atTop 1] with B hR hB
  have hp:Zae B^(1/2:ℝ) ≤ Zae B:=by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hR (by norm_num:(1/2:ℝ) ≤ 1))
  calc
    Zat B ≤ Real.log (Zac B)*Zae B:=
      mul_le_mul_of_nonneg_left hp (Real.log_natCast_nonneg _)
    _ = B:=by rw [mul_comm,ZcC hB]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
def sievePrimes (Z:ℕ):Finset ℕ:=(Nat.primesLE Z).filter (fun p => 6 ≤ p)
noncomputable def ZaP (P p:ℕ):ℝ:=if p ≤ P then 0 else 1/2
noncomputable def ZaB (P p:ℕ):ℝ:=(1 - ZaP P p)/p
theorem ZcD (P p:ℕ) :
    0 ≤ ZaP P p ∧ ZaP P p ≤ 1:=by
  unfold ZaP
  split_ifs <;> norm_num
theorem Zch (P p:ℕ) (hp:p.Prime) :
    0 ≤ ZaB P p ∧ ZaB P p ≤ 1/(p:ℝ) ∧
      ZaB P p ≤ 1:=by
  have hp1:(1:ℝ) ≤ p:=by exact_mod_cast hp.one_le
  have hp0:(0:ℝ) < p:=by linarith
  have hθ:=ZcD P p
  have hle:ZaB P p ≤ 1/(p:ℝ):=by
    unfold ZaB
    exact div_le_div_of_nonneg_right (by linarith) hp0.le
  exact ⟨div_nonneg (by linarith) hp0.le,hle,
    hle.trans ((div_le_one hp0).mpr hp1)⟩
theorem ZeD {P Z:ℕ} (hPZ:P ≤ Z) :
    (∑ p ∈ Nat.primesLE Z,ZaB P p) = (1/2:ℝ) *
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
  have heq (p:ℕ):ZaB P p = (1/2:ℝ)*(1/(p:ℝ)) +
      (1/2:ℝ)*(if p ≤ P then 1/(p:ℝ) else 0):=by
    unfold ZaB ZaP
    split_ifs <;> ring
  simp_rw [heq]
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,hfilter]
  ring
theorem ZeE (P Z:ℕ) :
    (∑ p ∈ Nat.primesLE Z,ZaB P p) ≤
      (∑ p ∈ sievePrimes Z,ZaB P p)+6:=by
  classical
  let S:=(Nat.primesLE Z).filter (fun p => ¬6 ≤ p)
  have hcard:S.card ≤ 6:=by
    apply le_trans (card_le_card (show S ⊆ range 6 from fun p hp =>
      mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp hp).2)))
    simp
  have hsum:(∑ p ∈ S,ZaB P p) ≤ 6:=by
    calc
      _ ≤ ∑ _p ∈ S,(1:ℝ):=sum_le_sum (fun p hp =>
        (Zch P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
      _ = S.card:=by simp
      _ ≤ 6:=by exact_mod_cast hcard
  have heq:=sum_filter_add_sum_filter_not (Nat.primesLE Z) (fun p => 6 ≤ p)
    (ZaB P)
  change (∑ p ∈ sievePrimes Z,ZaB P p)+(∑ p ∈ S,ZaB P p) = _ at heq
  linarith
noncomputable def Zbk (P Z:ℕ):ℝ:=
  ∏ p ∈ sievePrimes Z,(1 - ZaB P p)
theorem ZeF
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C:ℝ,0 < C ∧ ∀ P Z:ℕ,2 ≤ P → P ≤ Z →
      Zbk P Z^2*Real.log P*Real.log Z ≤ C:=by
  obtain ⟨M,A,hA,hMertens⟩:=hM
  let K:=M - A/Real.log 2
  have hlow (N:ℕ) (hN:2 ≤ N) :
      Real.log (Real.log N)+K ≤ ∑ p ∈ Nat.primesLE N,1/(p:ℝ):=by
    have hN2:(2:ℝ) ≤ N:=by exact_mod_cast hN
    have h:=(abs_le.mp (hMertens N hN2)).1
    rw [Nat.floor_natCast,← Zcw] at h
    have hdiv:=div_le_div_of_nonneg_left hA (Real.log_pos (by norm_num:(1:ℝ) < 2))
      (Real.log_le_log (by norm_num) hN2)
    dsimp [K]
    linarith
  refine ⟨Real.exp (12 - 2*K),Real.exp_pos _,?_⟩
  intro P Z hP hPZ
  have hZ:2 ≤ Z:=hP.trans hPZ
  have hlP:0 < Real.log P:=Real.log_pos (by exact_mod_cast (by omega:1 < P))
  have hlZ:0 < Real.log Z:=Real.log_pos (by exact_mod_cast (by omega:1 < Z))
  let S:=∑ p ∈ sievePrimes Z,ZaB P p
  have hS:(1/2:ℝ)*(Real.log (Real.log P)+Real.log (Real.log Z))+K - 6 ≤ S:=by
    have hrem:=ZeE P Z
    rw [ZeD hPZ] at hrem
    dsimp [S]
    linarith [hlow P hP,hlow Z hZ]
  have hd0:0 ≤ Zbk P Z:=prod_nonneg (fun p hp =>
    sub_nonneg.mpr (Zch P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
  have hd:Zbk P Z ≤ Real.exp (-S):=by
    calc
      _ ≤ ∏ p ∈ sievePrimes Z,Real.exp (-ZaB P p):=Finset.prod_le_prod
        (fun p hp => sub_nonneg.mpr
          (Zch P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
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
theorem ZeG {B:ℕ} (hB:1 < B) :
    Zat B^2 = (B:ℝ)*Real.log (Zac B):=by
  have hR:=ZbL hB
  have hpow:(Zae B^(1/2:ℝ))^2 = Zae B:=by
    rw [← Real.rpow_natCast,← Real.rpow_mul hR.le]
    norm_num
  rw [Zat,mul_pow,hpow]
  have hmul:=ZcC hB
  nlinarith
theorem Zdf (P Z:ℕ):0 ≤ Zbk P Z:=
  prod_nonneg (fun p hp => sub_nonneg.mpr
    (Zch P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
theorem ZeH
    (hM:PublishedInputs.PrimeReciprocalMertensInput) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C ∧ ∀ B Z:ℕ,1 < B → Zac B ≤ Z →
      δ*B ≤ Real.log Z →
      Zat B*Zbk (Zac B) Z ≤ C:=by
  obtain ⟨K,hK,hbound⟩:=ZeF hM
  refine ⟨Real.sqrt (K/δ),Real.sqrt_pos.mpr (div_pos hK hδ),?_⟩
  intro B Z hB hPZ hlog
  have hP:2 ≤ Zac B:=by
    exact one_lt_pow₀ hB (by decide:(1000:ℕ) ≠ 0)
  have hb:=hbound (Zac B) Z hP hPZ
  have hδmul:=mul_le_mul_of_nonneg_left hlog
    (mul_nonneg (sq_nonneg (Zbk (Zac B) Z))
      (Real.log_natCast_nonneg (Zac B)))
  have hsq:(Zat B*Zbk (Zac B) Z)^2 ≤ K/δ:=by
    apply (le_div_iff₀ hδ).mpr
    rw [mul_pow,ZeG hB]
    nlinarith
  apply (sq_le_sq₀ (mul_nonneg (Zbj B) (Zdf _ _))
    (Real.sqrt_nonneg _)).mp
  rwa [Real.sq_sqrt (div_pos hK hδ).le]
noncomputable def sieveCutoff (c:ℝ) (B:ℕ):ℕ:=⌊Real.exp (c*B)⌋₊
theorem Zdg {c:ℝ} (hc:0 < c) :
    ∀ᶠ B:ℕ in atTop,2 ≤ sieveCutoff c B ∧ Zac B ≤ sieveCutoff c B ∧
      (c/2)*B ≤ Real.log (sieveCutoff c B) ∧
      (sieveCutoff c B:ℝ) ≤ Real.exp (c*B):=by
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
  have hfloor:Real.exp ((c/2)*B) ≤ (sieveCutoff c B:ℝ):=by
    have heq:Real.exp (c*B) = Real.exp ((c/2)*B)^2:=by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h:=Nat.lt_floor_add_one (Real.exp (c*B))
    change Real.exp (c*B) < (sieveCutoff c B:ℝ)+1 at h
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
noncomputable def ZbZ {q:ℕ} (f:ZMod q → ℂ) (N:ℕ):ℂ:=
  (∑ n ∈ Finset.range N,f (n:ZMod q))/N
noncomputable def residueMean {q:ℕ} [NeZero q] (f:ZMod q → ℂ):ℂ:=
  (∑ a:ZMod q,f a)/q
private def residueEquiv (q:ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun i:=(i.val:ZMod q)
  invFun a:=⟨a.val,ZMod.val_lt a⟩
  left_inv i:=by ext; exact ZMod.val_natCast_of_lt i.isLt
  right_inv a:=ZMod.natCast_zmod_val a
theorem ZbH {q:ℕ} [NeZero q] (f:ZMod q → ℂ) :
    (∑ a:ZMod q,f a) = ∑ n ∈ Finset.range q,f (n:ZMod q):=by
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  exact Fintype.sum_equiv (residueEquiv q) _ _ (fun _ => rfl)
theorem Zdh {q:ℕ} (f:ZMod q → ℂ) (k r:ℕ) :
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
theorem Zdi {q:ℕ} (f:ZMod q → ℂ) (N:ℕ) :
    (∑ n ∈ Finset.range N,f (n:ZMod q)) =
      (N/q:ℕ)*(∑ n ∈ Finset.range q,f (n:ZMod q)) +
        ∑ n ∈ Finset.range (N % q),f (n:ZMod q):=by
  have hsplit:N/q*q+N % q = N:=by
    simpa only [Nat.mul_comm] using Nat.div_add_mod N q
  simpa only [hsplit] using Zdh f (N/q) (N % q)
private theorem ZeI {q r:ℕ} (hq:0 < q) (hr:r ≤ q)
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
theorem ZeJ {q:ℕ} [NeZero q] (f:ZMod q → ℂ)
    {N:ℕ} (hN:0 < N) :
    ‖ZbZ f N - residueMean f‖ ≤ (q:ℝ) * ‖f‖ / N:=by
  have hq:0 < q:=NeZero.pos q
  have hqC:(q:ℂ) ≠ 0:=by exact_mod_cast (NeZero.ne q)
  have hNC:(N:ℂ) ≠ 0:=by exact_mod_cast hN.ne'
  have hid:ZbZ f N - residueMean f =
      ((∑ i ∈ Finset.range (N % q),f (i:ZMod q)) -
        ((N % q:ℕ):ℂ)/q * ∑ i ∈ Finset.range q,f (i:ZMod q))/N:=by
    unfold ZbZ residueMean
    rw [ZbH,Zdi]
    have hdecomp:(N:ℂ) = ((N/q:ℕ):ℂ)*q+(N % q:ℕ):=by
      exact_mod_cast (by simpa only [Nat.mul_comm] using (Nat.div_add_mod N q).symm :
        N = N/q*q+N % q)
    field_simp
    linear_combination -(∑ i ∈ Finset.range q,f (i:ZMod q))*hdecomp
  rw [hid,norm_div]
  have hprefix:=ZeI hq (Nat.mod_lt N hq).le
    (fun i => f (i:ZMod q)) (fun i _ => norm_le_pi_norm f _)
  have hnormN : ‖(N:ℂ)‖ = (N:ℝ):=by simp
  rw [hnormN]
  exact div_le_div_of_nonneg_right hprefix (Nat.cast_nonneg _)
theorem ZeK {q:ℕ} [NeZero q] (f:ZMod q → ℂ) :
    Tendsto (ZbZ f) atTop (𝓝 (residueMean f)):=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim:Tendsto (fun N:ℕ => (q:ℝ) * ‖f‖ / N) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    ((eventually_gt_atTop 0).mono (fun N hN => ZeJ f hN)) hlim
theorem ZeL {m q:ℕ} [NeZero m] [NeZero q]
    (hmq:m.Coprime q) (f:ZMod m → ℂ) (g:ZMod q → ℂ) :
    residueMean (fun a:ZMod (m*q) =>
      f ((ZMod.chineseRemainder hmq) a).1*g ((ZMod.chineseRemainder hmq) a).2) =
      residueMean f*residueMean g:=by
  unfold residueMean
  have hsum:=Fintype.sum_equiv (ZMod.chineseRemainder hmq).toEquiv
    (fun a => f ((ZMod.chineseRemainder hmq) a).1*g ((ZMod.chineseRemainder hmq) a).2)
    (fun ab => f ab.1*g ab.2) (fun _ => rfl)
  rw [hsum,Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  push_cast
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
private theorem ZeM {q:ℕ} (f:ZMod q → ℝ) (N:ℕ) :
    (∑ n ∈ range N,f n) =
      (N/q:ℕ)*(∑ n ∈ range q,f n) + ∑ n ∈ range (N % q),f n:=by
  have h:=Zdi (fun a => (f a:ℂ)) N
  exact_mod_cast h
theorem Zdj {q:ℕ} (hq:0 < q)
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
  rw [ZeM]
  have hid:(N/q:ℕ)*(∑ n ∈ range q,f n) + ∑ n ∈ range (N % q),f n -
      (N:ℝ)/q * ∑ n ∈ range q,f n =
      (∑ n ∈ range (N % q),f n) -
        ((N % q:ℕ):ℝ)/q * ∑ n ∈ range q,f n:=by
    rw [hdecomp]
    field_simp
    ring
  rw [hid,abs_le]
  constructor <;> nlinarith
theorem Zdk {q:ℕ} (hq:0 < q)
    (f:ZMod q → ℝ) (hf : ∀ a,0 ≤ f a) {a b:ℕ} (hab:a ≤ b) :
    |(∑ n ∈ Ico a b,f n) - ((b:ℝ) - a)/q * ∑ n ∈ range q,f n| ≤
      2 * ∑ n ∈ range q,f n:=by
  have ha:=Zdj hq f hf a
  have hb:=Zdj hq f hf b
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
theorem ZcE {ι:Type*} [Fintype ι] [DecidableEq ι]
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
    have h:=ZbH (fun a:ZMod (∏ i,m i) =>
      ((∏ i,f i (e a i):ℝ):ℂ))
    have heval (n:ℕ):e (n:ZMod (∏ i,m i)) = (n : ∀ i,ZMod (m i)):=
      map_natCast e n
    simp only [heval,Pi.natCast_apply] at h
    exact_mod_cast h
  exact hperiod.symm.trans hsum
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ZeN {q:ℕ} (hq:0 < q)
    (F:ZMod q → ZMod q → ℝ) (hF : ∀ r s,0 ≤ F r s)
    {a b c d:ℕ} (hab:a ≤ b) (hcd:c ≤ d) :
    |(∑ m ∈ Ico a b,∑ n ∈ Ico c d,F m n) -
        (((b:ℝ) - a)*((d:ℝ) - c)/(q:ℝ)^2) *
          ∑ r ∈ range q,∑ s ∈ range q,F r s| ≤
      2*((((b:ℝ) - a)+((d:ℝ) - c))/q+2) *
        ∑ r ∈ range q,∑ s ∈ range q,F r s:=by
  let G:=fun r:ZMod q => ∑ s ∈ range q,F r s
  let M:=∑ r ∈ range q,G r
  let L₁:ℝ:=(b:ℝ) - a
  let L₂:ℝ:=(d:ℝ) - c
  have hL₁:0 ≤ L₁:=sub_nonneg.mpr (by exact_mod_cast hab)
  have hL₂:0 ≤ L₂:=sub_nonneg.mpr (by exact_mod_cast hcd)
  have hq0:(0:ℝ) < q:=by exact_mod_cast hq
  have hG (r:ZMod q):0 ≤ G r:=sum_nonneg (fun s _ => hF r s)
  have hmass:0 ≤ M:=sum_nonneg (fun r _ => hG r)
  have hrow (m:ℕ):=Zdk hq (F m) (hF m) hcd
  have houter:=Zdk hq G hG hab
  change |(∑ m ∈ Ico a b,G m) - L₁/q*M| ≤ 2*M at houter
  have hsumG:(∑ m ∈ Ico a b,G m) ≤ (L₁/q+2)*M:=by
    linarith [(abs_le.mp houter).2]
  have hsumrow : |(∑ m ∈ Ico a b,∑ n ∈ Ico c d,F m n) -
      L₂/q * ∑ m ∈ Ico a b,G m| ≤ 2 * ∑ m ∈ Ico a b,G m:=by
    rw [mul_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ m ∈ Ico a b,2*G m:=by
        apply sum_le_sum
        intro m _
        exact hrow m
      _ = _:=(mul_sum _ _ _).symm
  have hscaled : |L₂/q*((∑ m ∈ Ico a b,G m) - L₁/q*M)| ≤
      L₂/q*(2*M):=by
    rw [abs_mul,abs_of_nonneg (div_nonneg hL₂ hq0.le)]
    exact mul_le_mul_of_nonneg_left houter (div_nonneg hL₂ hq0.le)
  change |(∑ m ∈ Ico a b,∑ n ∈ Ico c d,F m n) -
    (L₁*L₂/(q:ℝ)^2)*M| ≤ 2*((L₁+L₂)/q+2)*M
  calc
    _ = |((∑ m ∈ Ico a b,∑ n ∈ Ico c d,F m n) -
        L₂/q * ∑ m ∈ Ico a b,G m) +
        L₂/q*((∑ m ∈ Ico a b,G m) - L₁/q*M)|:=by
      congr 1
      field_simp
      ring
    _ ≤ |(∑ m ∈ Ico a b,∑ n ∈ Ico c d,F m n) -
        L₂/q * ∑ m ∈ Ico a b,G m| +
        |L₂/q*((∑ m ∈ Ico a b,G m) - L₁/q*M)|:=abs_add_le _ _
    _ ≤ 2*(∑ m ∈ Ico a b,G m)+L₂/q*(2*M):=
      add_le_add hsumrow hscaled
    _ ≤ 2*((L₁/q+2)*M)+L₂/q*(2*M):=by linarith
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ZeO {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι → ℕ) [∀ i,NeZero (m i)] (hm : ∀ i,0 < m i)
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (F : ∀ i,ZMod (m i) → ZMod (m i) → ℝ) :
    (∑ r ∈ range (∏ i,m i),∑ s ∈ range (∏ i,m i),
      ∏ i,F i (r:ZMod (m i)) (s:ZMod (m i))) =
      ∏ i,∑ r:ZMod (m i),∑ s:ZMod (m i),F i r s:=by
  calc
    _ = ∑ r ∈ range (∏ i,m i),∏ i,∑ s:ZMod (m i),F i (r:ZMod (m i)) s:=by
      apply sum_congr rfl
      intro r _
      exact ZcE m hm hcop (fun i s => F i (r:ZMod (m i)) s)
    _ = _:=ZcE m hm hcop (fun i r => ∑ s:ZMod (m i),F i r s)
theorem ZeP {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι → ℕ) (hm : ∀ i,0 < m i)
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (A : ∀ i,Finset (ZMod (m i) × ZMod (m i))) :
    (∑ r ∈ range (∏ i,m i),∑ s ∈ range (∏ i,m i),
      if ∀ i,((r:ZMod (m i)),(s:ZMod (m i))) ∈ A i then (1:ℝ) else 0) =
      ∏ i,((A i).card:ℝ):=by
  classical
  let : ∀ i,NeZero (m i):=fun i => ⟨(hm i).ne'⟩
  have hind (r s:ℕ) :
      (∏ i,if ((r:ZMod (m i)),(s:ZMod (m i))) ∈ A i then (1:ℝ) else 0) =
        if ∀ i,((r:ZMod (m i)),(s:ZMod (m i))) ∈ A i then 1 else 0:=by
    split_ifs with h
    · exact prod_eq_one (fun i _ => if_pos (h i))
    · push Not at h
      obtain ⟨i,hi⟩:=h
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  simp_rw [← hind]
  rw [ZeO m hm hcop (fun i r s => if (r,s) ∈ A i then (1:ℝ) else 0)]
  apply prod_congr rfl
  intro i _
  rw [← Fintype.sum_prod_type (fun rs:ZMod (m i) × ZMod (m i) =>
    if rs ∈ A i then (1:ℝ) else 0)]
  simp
theorem ZeQ {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι → ℕ) (hm : ∀ i,0 < m i)
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (A : ∀ i,Finset (ZMod (m i) × ZMod (m i)))
    {a b c d:ℕ} (hab:a ≤ b) (hcd:c ≤ d) :
    |(∑ r ∈ Ico a b,∑ s ∈ Ico c d,
        if ∀ i,((r:ZMod (m i)),(s:ZMod (m i))) ∈ A i then (1:ℝ) else 0) -
      (((b:ℝ) - a)*((d:ℝ) - c)/(∏ i,(m i:ℝ))^2) *
        ∏ i,((A i).card:ℝ)| ≤
      2*((((b:ℝ) - a)+((d:ℝ) - c))/(∏ i,(m i:ℝ))+2) *
        ∏ i,((A i).card:ℝ):=by
  classical
  let : ∀ i,NeZero (m i):=fun i => ⟨(hm i).ne'⟩
  have hM:0 < ∏ i,m i:=prod_pos (fun i _ => hm i)
  let:NeZero (∏ i,m i):=⟨hM.ne'⟩
  let e:=ZMod.prodEquivPi m hcop
  let F:=fun r s:ZMod (∏ i,m i) => if ∀ i,(e r i,e s i) ∈ A i then (1:ℝ) else 0
  have hF (r s:ℕ):F r s =
      if ∀ i,((r:ZMod (m i)),(s:ZMod (m i))) ∈ A i then 1 else 0:=by
    have hr:e (r:ZMod (∏ i,m i)) = (r : ∀ i,ZMod (m i)):=map_natCast e r
    have hs:e (s:ZMod (∏ i,m i)) = (s : ∀ i,ZMod (m i)):=map_natCast e s
    simp [F,hr,hs]
  have hmass:(∑ r ∈ range (∏ i,m i),∑ s ∈ range (∏ i,m i),F r s) =
      ∏ i,((A i).card:ℝ):=by
    simp_rw [hF]
    exact ZeP m hm hcop A
  have h:=ZeN hM F
    (fun r s => by dsimp [F]; split_ifs <;> norm_num) hab hcd
  rw [hmass] at h
  simpa only [hF,Nat.cast_prod] using h
theorem ZeR (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (A : ∀ p:ℕ,Finset (ZMod p × ZMod p))
    {a b c d:ℕ} (hab:a ≤ b) (hcd:c ≤ d) :
    |(∑ r ∈ Ico a b,∑ s ∈ Ico c d,
        if ∀ p ∈ P,((r:ZMod p),(s:ZMod p)) ∈ A p then (1:ℝ) else 0) -
      ((b:ℝ) - a)*((d:ℝ) - c) *
        ∏ p ∈ P,((A p).card:ℝ)/(p:ℝ)^2| ≤
      2*((((b:ℝ) - a)+((d:ℝ) - c))/(∏ p ∈ P,(p:ℝ))+2) *
        ∏ p ∈ P,((A p).card:ℝ):=by
  have hcop:Pairwise (fun p q:P => (p:ℕ).Coprime (q:ℕ)):=by
    intro p q hpq
    exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  have h:=ZeQ (fun p:P => (p:ℕ))
    (fun p => (hP p p.property).pos) hcop (fun p => A p) hab hcd
  simp only [P.prod_coe_sort (fun p:ℕ => ((A p).card:ℝ)),
    P.prod_coe_sort (fun p:ℕ => (p:ℝ)),Subtype.forall] at h
  convert! h using 1
  congr 2
  rw [prod_div_distrib,← prod_pow]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def Zay {ι:Type*} [DecidableEq ι]
    (S E:Finset ι):ℝ:=if Disjoint S E then 1 else 0
private theorem ZeS {ι:Type*} [DecidableEq ι]
    (S E:Finset ι):Zay S E = ∏ i ∈ S,if i ∈ E then (0:ℝ) else 1:=by
  classical
  by_cases h:Disjoint S E
  · rw [Zay,if_pos h]
    symm
    apply prod_eq_one
    intro i hi
    have hn:i ∉ E:=fun he => Finset.disjoint_left.mp h hi he
    simp [hn]
  · rw [Zay,if_neg h]
    symm
    obtain ⟨i,hi,he⟩:=Finset.not_disjoint_iff.mp h
    exact prod_eq_zero hi (by simp [he])
theorem Zdl {ι:Type*} [DecidableEq ι]
    (P E:Finset ι) (hE:E ⊆ P) (θ:ι → ℝ) :
    (∑ S ∈ P.powerset,Zak P (fun i => 1 - θ i) S*Zay S E) =
      ∏ i ∈ E,θ i:=by
  simp_rw [ZeS]
  rw [Zcy]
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
theorem ZeT {ι X:Type*} [DecidableEq ι] [Fintype X]
    (P:Finset ι) (E:X → Finset ι) (hE : ∀ x,E x ⊆ P)
    (w:X → ℝ) (θ:ι → ℝ) :
    (∑ S ∈ P.powerset,Zak P (fun i => 1 - θ i) S *
      ∑ x,w x*Zay S (E x)) = ∑ x,w x * ∏ i ∈ E x,θ i:=by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  calc
    (∑ S ∈ P.powerset,Zak P (fun i => 1 - θ i) S *
        (w x*Zay S (E x))) =
      w x * ∑ S ∈ P.powerset,Zak P (fun i => 1 - θ i) S *
        Zay S (E x):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro S _
      ring
    _ = _:=by rw [Zdl P (E x) (hE x)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def Zci {X:Type*} [Fintype X]
    (E:X → Finset ℕ) (w:X → ℝ) (D:Finset ℕ):ℝ:=
  ∑ x,if D ⊆ E x then w x else 0
noncomputable def ZaK {X:Type*} [Fintype X]
    (E:X → Finset ℕ) (w:X → ℝ) (M:ℝ) (g:ℕ → ℝ)
    (D:Finset ℕ):ℝ:=Zci E w D - M * ∏ p ∈ D,g p
def SieveDimension (P:Finset ℕ) (g:ℕ → ℝ) (κ A z:ℝ):Prop:=
  ∀ y v:ℝ,2 ≤ y → y ≤ v → v ≤ z →
    (∏ p ∈ P.filter (fun p:ℕ => y ≤ (p:ℝ) ∧ (p:ℝ) ≤ v),(1 - g p)⁻¹) ≤
      (Real.log v/Real.log y)^κ*Real.exp (A/Real.log y)
namespace PublishedInputs
def FordUpperSieveInput:Prop:=
  ∀ κ A:ℝ,0 < κ → 0 ≤ A → ∃ C:ℝ,0 < C ∧
    ∀ (X:Type) [Fintype X] (P:Finset ℕ) (E:X → Finset ℕ)
      (w:X → ℝ) (M z:ℝ) (g:ℕ → ℝ),
      2 ≤ z → 0 ≤ M → (∀ x,0 ≤ w x) →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z) →
      (∀ p ∈ P,0 ≤ g p ∧ g p < 1) →
      SieveDimension P g κ A z →
      (∑ x,w x*Zay P (E x)) ≤
        C*M*(∏ p ∈ P,(1 - g p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ z),
            |ZaK E w M g D|
end PublishedInputs
theorem SieveDimension.subset {P S:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hd:SieveDimension P g κ A z) (hS:S ⊆ P)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) :
    SieveDimension S g κ A z:=by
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
theorem ZeU
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 ≤ K ∧ ∀ (P:Finset ℕ) (y v:ℝ),
      (∀ p ∈ P,p.Prime) → 2 ≤ y → y ≤ v →
      (∑ p ∈ P.filter (fun p:ℕ => y ≤ (p:ℝ) ∧ (p:ℝ) ≤ v),
        1/(p:ℝ)) ≤ Real.log (Real.log v/Real.log y)+K/Real.log y:=by
  obtain ⟨C,hC,hbound⟩:=Zde hM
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
  have hnot : ⌊y⌋₊ ∉ largePrimeSet v y:=by
    intro hn
    exact (not_lt_of_ge hnle) (mem_filter.mp hn).2
  have hsub:P.filter (fun p:ℕ => y ≤ (p:ℝ) ∧ (p:ℝ) ≤ v) ⊆
      insert ⌊y⌋₊ (largePrimeSet v y):=by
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
    _ ≤ ∑ p ∈ insert ⌊y⌋₊ (largePrimeSet v y),1/(p:ℝ):=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = 1/(⌊y⌋₊ : ℝ) + ∑ p ∈ largePrimeSet v y,1/(p:ℝ):=sum_insert hnot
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
theorem ZeV
    (hM:PublishedInputs.PrimeReciprocalMertensInput) {k:ℝ} (hk:0 < k) :
    ∃ A:ℝ,0 ≤ A ∧ ∀ (P:Finset ℕ) (g:ℕ → ℝ) (z:ℝ),
      (∀ p ∈ P,p.Prime) →
      (∀ p ∈ P,0 ≤ g p ∧ g p ≤ 1/2 ∧ g p ≤ k/(p:ℝ)) →
      SieveDimension P g (2*k) A z:=by
  obtain ⟨K,hK,hbound⟩:=ZeU hM
  refine ⟨2*k*K,by positivity,?_⟩
  intro P g z hP hg y v hy hyv _
  let S:=P.filter (fun p:ℕ => y ≤ (p:ℝ) ∧ (p:ℝ) ≤ v)
  have hsub:S ⊆ P:=filter_subset _ _
  have hsum:(∑ p ∈ S,g p) ≤ k * ∑ p ∈ S,1/(p:ℝ):=by
    rw [mul_sum]
    exact sum_le_sum (fun p hp => by simpa only [mul_one_div] using (hg p (hsub hp)).2.2)
  calc
    _ ≤ Real.exp (2 * ∑ p ∈ S,g p):=
      Zdd S g (fun p hp => ⟨(hg p (hsub hp)).1,(hg p (hsub hp)).2.1⟩)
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
theorem ZeW (hFord:PublishedInputs.FordUpperSieveInput)
    {κ A:ℝ} (hκ:0 < κ) (hA:0 ≤ A) :
    ∃ C:ℝ,0 < C ∧ ∀ (X:Type) [Fintype X]
      (P:Finset ℕ) (E:X → Finset ℕ) (w:X → ℝ) (M z:ℝ)
      (g θ:ℕ → ℝ),2 ≤ z → 0 ≤ M → (∀ x,0 ≤ w x) →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z) → (∀ x,E x ⊆ P) →
      (∀ p ∈ P,0 ≤ g p ∧ g p < 1) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p ≤ 1) → SieveDimension P g κ A z →
      (∑ x,w x * ∏ p ∈ E x,θ p) ≤
        C*M*(∏ p ∈ P,(1 - g p+g p*θ p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ z),
            |ZaK E w M g D|:=by
  classical
  obtain ⟨C,hC,hbound⟩:=hFord κ A hκ hA
  refine ⟨C,hC,?_⟩
  intro X _ P E w M z g θ hz hM hw hP hE hg hθ hd
  let R:=∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ z),
    |ZaK E w M g D|
  have hq : ∀ p ∈ P,0 ≤ 1 - θ p ∧ 1 - θ p ≤ 1:=by
    intro p hp
    constructor <;> linarith [(hθ p hp).1,(hθ p hp).2]
  have hupper (S:Finset ℕ) (hS:S ⊆ P) :
      (∑ x,w x*Zay S (E x)) ≤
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
    _ = ∑ S ∈ P.powerset,Zak P (fun p => 1 - θ p) S *
        ∑ x,w x*Zay S (E x):=
      (ZeT P E hE w θ).symm
    _ ≤ ∑ S ∈ P.powerset,Zak P (fun p => 1 - θ p) S *
        (C*M*(∏ p ∈ S,(1 - g p))+R):=by
      apply sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_left (hupper S (mem_powerset.mp hS))
        (Zcg (mem_powerset.mp hS) hq)
    _ = C*M*(∑ S ∈ P.powerset,
          Zak P (fun p => 1 - θ p) S * ∏ p ∈ S,(1 - g p)) +
        R*(∑ S ∈ P.powerset,Zak P (fun p => 1 - θ p) S):=by
      simp_rw [mul_add,sum_add_distrib,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro S _ <;> ring
    _ = C*M*(∏ p ∈ P,(1 - g p+g p*θ p))+R:=by
      rw [Zcy,Zcx,mul_one]
      congr 2
      apply prod_congr rfl
      intro p _
      ring
theorem ZeX
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput)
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
            |ZaK E w M g D|:=by
  obtain ⟨A,hA,hdim⟩:=ZeV hM hk
  obtain ⟨C,hC,hbound⟩:=ZeW hFord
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
theorem ZeY (D:Finset ℕ)
    (hD : ∀ p ∈ D,p.Prime) (k:ℕ) :
    k^D.card ≤ (∏ p ∈ D,p)^k:=by
  calc
    _ = ∏ _p ∈ D,k:=by simp
    _ ≤ ∏ p ∈ D,p^k:=Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
      k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (hD p hp).two_le k))
    _ = _:=prod_pow D k id
theorem ZeZ (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (k N:ℕ) :
    (∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p) ≤ N),k^D.card) ≤
      (N+1)*N^k:=by
  classical
  let S:=P.powerset.filter (fun D => (∏ p ∈ D,p) ≤ N)
  have hinj:Set.InjOn (fun D:Finset ℕ => ∏ p ∈ D,p) (↑S:Set (Finset ℕ)):=by
    intro D hD E hE heq
    exact ZbY hP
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
      exact ZeY D
        (fun p hp => hP p (mem_powerset.mp (mem_filter.mp hD).1 hp)) k
    _ = ∑ d ∈ S.image (fun D => ∏ p ∈ D,p),d^k:=(sum_image (f:=fun d:ℕ => d^k) hinj).symm
    _ ≤ ∑ d ∈ range (N+1),d^k:=sum_le_sum_of_subset hsub
    _ ≤ ∑ _d ∈ range (N+1),N^k:=by
      apply sum_le_sum
      intro d hd
      exact Nat.pow_le_pow_left (Nat.le_of_lt_succ (mem_range.mp hd)) k
    _ = _:=by simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def Zbq (P:Finset ℕ)
    (A : ∀ p:ℕ,Finset (ZMod p × ZMod p)) (r s:ℕ):Finset ℕ:=
  P.filter (fun p => ((r:ZMod p),(s:ZMod p)) ∈ A p)
theorem Zfa (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (A : ∀ p:ℕ,Finset (ZMod p × ZMod p))
    {a b c d:ℕ} (hab:a ≤ b) (hcd:c ≤ d)
    {D:Finset ℕ} (hD:D ⊆ P) :
    |ZaK
      (fun n:(Ico a b) × (Ico c d) => Zbq P A n.1 n.2)
      (fun _ => 1) (((b:ℝ) - a)*((d:ℝ) - c))
      (fun p => ((A p).card:ℝ)/(p:ℝ)^2) D| ≤
        2*((((b:ℝ) - a)+((d:ℝ) - c))/(∏ p ∈ D,(p:ℝ))+2) *
          ∏ p ∈ D,((A p).card:ℝ):=by
  classical
  have hcond (r s:ℕ):D ⊆ Zbq P A r s ↔
      ∀ p ∈ D,((r:ZMod p),(s:ZMod p)) ∈ A p:=by
    constructor
    · intro h p hp
      exact (mem_filter.mp (h hp)).2
    · intro h p hp
      exact mem_filter.mpr ⟨hD hp,h p hp⟩
  unfold ZaK Zci
  simp_rw [hcond]
  rw [Fintype.sum_prod_type]
  have hout:(∑ r:Ico a b,∑ s:Ico c d,
      if ∀ p ∈ D,((r.val:ZMod p),(s.val:ZMod p)) ∈ A p then (1:ℝ) else 0) =
      ∑ r ∈ Ico a b,∑ s ∈ Ico c d,
        if ∀ p ∈ D,((r:ZMod p),(s:ZMod p)) ∈ A p then (1:ℝ) else 0:=by
    apply Eq.trans _ ((Ico a b).sum_coe_sort (fun r:ℕ =>
      ∑ s ∈ Ico c d,if ∀ p ∈ D,((r:ZMod p),(s:ZMod p)) ∈ A p then (1:ℝ) else 0))
    apply sum_congr rfl
    intro r _
    exact (Ico c d).sum_coe_sort (fun s:ℕ =>
      if ∀ p ∈ D,((r.val:ZMod p),(s:ZMod p)) ∈ A p then (1:ℝ) else 0)
  rw [hout]
  exact ZeR D (fun p hp => hP p (hD hp)) A hab hcd
theorem Zfb (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (A : ∀ p:ℕ,Finset (ZMod p × ZMod p)) (k:ℕ)
    (hA : ∀ p ∈ P,(A p).card ≤ k*p)
    {a b c d:ℕ} (hab:a ≤ b) (hcd:c ≤ d)
    {D:Finset ℕ} (hD:D ⊆ P) :
    |ZaK
      (fun n:(Ico a b) × (Ico c d) => Zbq P A n.1 n.2)
      (fun _ => 1) (((b:ℝ) - a)*((d:ℝ) - c))
      (fun p => ((A p).card:ℝ)/(p:ℝ)^2) D| ≤
        2*(((b:ℝ) - a)+((d:ℝ) - c)+2 * ∏ p ∈ D,(p:ℝ)) *
          (k:ℝ)^D.card:=by
  have hprod:0 < ∏ p ∈ D,(p:ℝ):=prod_pos (fun p hp => by
    exact_mod_cast (hP p (hD hp)).pos)
  have hL:0 ≤ ((b:ℝ) - a)+((d:ℝ) - c):=add_nonneg
    (sub_nonneg.mpr (by exact_mod_cast hab)) (sub_nonneg.mpr (by exact_mod_cast hcd))
  have hcount:(∏ p ∈ D,((A p).card:ℝ)) ≤
      (k:ℝ)^D.card * ∏ p ∈ D,(p:ℝ):=by
    calc
      _ ≤ ∏ p ∈ D,(k:ℝ)*p:=Finset.prod_le_prod (by intros; positivity)
        (fun p hp => by exact_mod_cast hA p (hD hp))
      _ = _:=by rw [prod_mul_distrib]; simp
  apply (Zfa P hP A hab hcd hD).trans
  calc
    _ ≤ 2*((((b:ℝ) - a)+((d:ℝ) - c))/(∏ p ∈ D,(p:ℝ))+2) *
        ((k:ℝ)^D.card * ∏ p ∈ D,(p:ℝ)):=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _:=by field_simp
private theorem Zfc (a b c d:ℕ) (F:ℕ → ℕ → ℝ) :
    (∑ x:(Ico a b) × (Ico c d),F x.1 x.2) =
      ∑ r ∈ Ico a b,∑ s ∈ Ico c d,F r s:=by
  rw [Fintype.sum_prod_type]
  have hin (r:Ico a b):(∑ s:Ico c d,F r s) = ∑ s ∈ Ico c d,F r s:=
    (Ico c d).sum_coe_sort (fun s => F r s)
  simp_rw [hin]
  exact (Ico a b).sum_coe_sort (fun r => ∑ s ∈ Ico c d,F r s)
theorem Zfd
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ)
      (A : ∀ p:ℕ,Finset (ZMod p × ZMod p)) (θ:ℕ → ℝ)
      (a b c d Z:ℕ),a ≤ b → c ≤ d → 2 ≤ Z →
      (∀ p ∈ P,p.Prime ∧ p ≤ Z ∧ 2*k ≤ p) →
      (∀ p ∈ P,(A p).card ≤ k*p) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ r ∈ Ico a b,∑ s ∈ Ico c d,∏ p ∈ Zbq P A r s,θ p) ≤
        C*((b:ℝ) - a)*((d:ℝ) - c) *
          (∏ p ∈ P,(1 - ((A p).card:ℝ)/(p:ℝ)^2 +
            ((A p).card:ℝ)/(p:ℝ)^2*θ p)) +
        2*(((b:ℝ) - a)+((d:ℝ) - c)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^k:=by
  classical
  obtain ⟨C,hC,hbound⟩:=ZeX hFord hM
    (show (0:ℝ) < k by exact_mod_cast hk)
  refine ⟨C,hC,?_⟩
  intro P A θ a b c d Z hab hcd hZ hP hA hθ
  let E:=fun x:(Ico a b) × (Ico c d) => Zbq P A x.1 x.2
  let g:=fun p => ((A p).card:ℝ)/(p:ℝ)^2
  let L:=((b:ℝ) - a)+((d:ℝ) - c)
  have hL:0 ≤ L:=add_nonneg (sub_nonneg.mpr (by exact_mod_cast hab))
    (sub_nonneg.mpr (by exact_mod_cast hcd))
  have hg : ∀ p ∈ P,0 ≤ g p ∧ g p ≤ 1/2 ∧ g p ≤ (k:ℝ)/p:=by
    intro p hp
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).1.pos
    have hcard:((A p).card:ℝ) ≤ (k:ℝ)*p:=by exact_mod_cast hA p hp
    have hkp:2*(k:ℝ) ≤ p:=by exact_mod_cast (hP p hp).2.2
    have hsmall:g p ≤ (k:ℝ)/p:=by
      calc
        _ ≤ ((k:ℝ)*p)/(p:ℝ)^2:=
          div_le_div_of_nonneg_right hcard (sq_nonneg _)
        _ = _:=by field_simp
    refine ⟨by dsimp [g]; positivity,?_,hsmall⟩
    exact hsmall.trans ((div_le_iff₀ hp0).mpr (by linarith))
  have h:=hbound ((Ico a b) × (Ico c d)) P E (fun _ => 1)
    (((b:ℝ) - a)*((d:ℝ) - c)) Z g θ (by exact_mod_cast hZ)
    (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hab))
      (sub_nonneg.mpr (by exact_mod_cast hcd))) (by intros; norm_num)
    (fun p hp => ⟨(hP p hp).1,by exact_mod_cast (hP p hp).2.1⟩)
    (fun x => filter_subset _ _) hg hθ
  simp only [one_mul] at h
  have hleft:(∑ x:(Ico a b) × (Ico c d),∏ p ∈ E x,θ p) =
      ∑ r ∈ Ico a b,∑ s ∈ Ico c d,∏ p ∈ Zbq P A r s,θ p:=
    Zfc a b c d (fun r s => ∏ p ∈ Zbq P A r s,θ p)
  rw [hleft] at h
  have heq:P.powerset.filter (fun D => ((∏ p ∈ D,p:ℕ):ℝ) ≤ (Z:ℝ)) =
      P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ Z):=by
    ext D
    simp only [mem_filter,Nat.cast_le]
  rw [heq] at h
  have hrem:(∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ Z),
      |ZaK E (fun _ => 1) (((b:ℝ) - a)*((d:ℝ) - c)) g D|) ≤
      2*(L+2*Z)*(Z+1:ℝ)*(Z:ℝ)^k:=by
    calc
      _ ≤ ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ Z),
          2*(L+2*Z)*(k:ℝ)^D.card:=by
        apply sum_le_sum
        intro D hD
        have hDP:=mem_powerset.mp (mem_filter.mp hD).1
        have hdZ:(∏ p ∈ D,(p:ℝ)) ≤ Z:=by
          rw [← Nat.cast_prod]
          exact_mod_cast (mem_filter.mp hD).2
        apply (Zfb P (fun p hp => (hP p hp).1) A k hA hab hcd hDP).trans
        dsimp only [L]
        nlinarith [pow_nonneg (Nat.cast_nonneg (α:=ℝ) k) D.card]
      _ = 2*(L+2*Z) * ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ Z),
          (k:ℝ)^D.card:=(mul_sum _ _ _).symm
      _ ≤ 2*(L+2*Z)*((Z+1:ℝ)*(Z:ℝ)^k):=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast ZeZ P (fun p hp => (hP p hp).1) k Z
      _ = _:=by ring
  apply h.trans
  dsimp only [g,L] at hrem ⊢
  simpa only [mul_assoc] using add_le_add le_rfl hrem
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem Zdm {ι:Type*} [Fintype ι] [DecidableEq ι]
    {Ω:ι → Type*} [∀ i,Fintype (Ω i)] (μ F : ∀ i,Ω i → ℝ) :
    (∑ ω,Zbw μ ω * ∏ i,F i (ω i)) =
      ∏ i,∑ x,μ i x*F i x:=by
  simp_rw [Zbw,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => μ i x*F i x)).symm
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem Zfe
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ) (Ω:P → Type) [∀ p,Fintype (Ω p)]
      (μ : ∀ p,Ω p → ℝ) (A : ∀ p:P,Ω p → Finset (ZMod p.val × ZMod p.val))
      (a b c d Z:ℕ),a ≤ b → c ≤ d → 2 ≤ Z →
      (∀ p ∈ P,p.Prime ∧ p ≤ Z ∧ 2*k ≤ p) →
      (∀ p x,0 ≤ μ p x) → (∀ p,∑ x,μ p x = 1) →
      (∀ p x,(A p x).card ≤ k*p.val) →
      (∑ r ∈ Ico a b,∑ s ∈ Ico c d,∏ p:P,∑ x,μ p x *
        (if ((r:ZMod p.val),(s:ZMod p.val)) ∈ A p x then 0 else 1)) ≤
      C*((b:ℝ) - a)*((d:ℝ) - c)*(∏ p:P,∑ x,μ p x *
        (1 - ((A p x).card:ℝ)/(p.val:ℝ)^2)) +
      2*(((b:ℝ) - a)+((d:ℝ) - c)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^k:=by
  classical
  obtain ⟨C,hC,hbound⟩:=Zfd hFord hM hk
  refine ⟨C,hC,?_⟩
  intro P Ω _ μ A a b c d Z hab hcd hZ hP hμ hμ1 hA
  let R:=2*(((b:ℝ) - a)+((d:ℝ) - c)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^k
  let roots (ω : ∀ p,Ω p) (q:ℕ):Finset (ZMod q × ZMod q):=
    if hq:q ∈ P then A ⟨q,hq⟩ (ω ⟨q,hq⟩) else ∅
  have hroot (ω : ∀ p,Ω p) (p:P):roots ω p.val = A p (ω p):=by
    simp [roots,p.property]
  have hprod (ω : ∀ p,Ω p) (r s:ℕ) :
      (∏ p ∈ Zbq P (roots ω) r s,(0:ℝ)) =
        ∏ p:P,if ((r:ZMod p.val),(s:ZMod p.val)) ∈ A p (ω p) then 0 else 1:=by
    calc
      _ = ∏ p ∈ P,if ((r:ZMod p),(s:ZMod p)) ∈ roots ω p then (0:ℝ) else 1:=by
        simp only [Zbq,prod_filter]
      _ = ∏ p:P,if ((r:ZMod p.val),(s:ZMod p.val)) ∈ roots ω p.val then (0:ℝ) else 1:=
        (P.prod_coe_sort (fun p:ℕ =>
          if ((r:ZMod p),(s:ZMod p)) ∈ roots ω p then (0:ℝ) else 1)).symm
      _ = _:=by simp_rw [hroot]
  have hpoint (ω : ∀ p,Ω p) :
      (∑ r ∈ Ico a b,∑ s ∈ Ico c d,∏ p:P,
        if ((r:ZMod p.val),(s:ZMod p.val)) ∈ A p (ω p) then (0:ℝ) else 1) ≤
        C*((b:ℝ) - a)*((d:ℝ) - c) *
          (∏ p:P,(1 - ((A p (ω p)).card:ℝ)/(p.val:ℝ)^2))+R:=by
    have h:=hbound P (roots ω) (fun _ => 0) a b c d Z hab hcd hZ hP
      (fun p hp => by simpa [roots,hp] using hA ⟨p,hp⟩ (ω ⟨p,hp⟩))
      (by intros; norm_num)
    simp_rw [hprod] at h
    simpa only [mul_zero,add_zero,
      ← P.prod_coe_sort (fun p:ℕ => 1 - ((roots ω p).card:ℝ)/(p:ℝ)^2),hroot] using h
  calc
    _ = ∑ ω,Zbw μ ω *
        (∑ r ∈ Ico a b,∑ s ∈ Ico c d,∏ p:P,
          if ((r:ZMod p.val),(s:ZMod p.val)) ∈ A p (ω p) then (0:ℝ) else 1):=by
      symm
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      exact (Zdm μ
        (fun p x => if ((r:ZMod p.val),(s:ZMod p.val)) ∈ A p x then 0 else 1))
    _ ≤ ∑ ω,Zbw μ ω *
        (C*((b:ℝ) - a)*((d:ℝ) - c) *
          (∏ p:P,(1 - ((A p (ω p)).card:ℝ)/(p.val:ℝ)^2))+R):=by
      apply sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (hpoint ω) (Zeq μ hμ ω)
    _ = _:=by
      simp_rw [mul_add,sum_add_distrib]
      have hfirst:(∑ ω,Zbw μ ω *
          (C*((b:ℝ) - a)*((d:ℝ) - c) *
            ∏ p:P,(1 - ((A p (ω p)).card:ℝ)/(p.val:ℝ)^2))) =
          C*((b:ℝ) - a)*((d:ℝ) - c) * ∏ p:P,∑ x,μ p x *
            (1 - ((A p x).card:ℝ)/(p.val:ℝ)^2):=by
        rw [← Zdm,mul_sum]
        apply sum_congr rfl
        intro ω _
        ring
      rw [hfirst,← sum_mul,Zer μ hμ1,one_mul]
      dsimp [R]
      ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem Zff {α:Type*} [Fintype α] [DecidableEq α]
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
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem Zdn {ι α:Type*} [DecidableEq ι] [DecidableEq α]
    (I:Finset ι) (F:ι → Finset α) (θ:ι → ℝ) (x:α) :
    (∑ S ∈ I.powerset,Zak I (fun i => 1 - θ i) S *
      (if x ∈ S.biUnion F then 0 else 1)) =
      ∏ i ∈ I.filter (fun i => x ∈ F i),θ i:=by
  classical
  let E:=I.filter (fun i => x ∈ F i)
  have hid (S:Finset ι) (hS:S ⊆ I) :
      Zay S E = if x ∈ S.biUnion F then 0 else 1:=by
    have hiff:Disjoint S E ↔ x ∉ S.biUnion F:=by
      constructor
      · intro h hx
        obtain ⟨i,hiS,hi⟩:=mem_biUnion.mp hx
        exact disjoint_left.mp h hiS (mem_filter.mpr ⟨hS hiS,hi⟩)
      · intro h
        apply disjoint_left.mpr
        intro i hiS hiE
        exact h (mem_biUnion.mpr ⟨i,hiS,(mem_filter.mp hiE).2⟩)
    unfold Zay
    by_cases hx:x ∈ S.biUnion F
    · have hn : ¬ Disjoint S E:=fun h => (hiff.mp h) hx
      simp [hn,hx]
    · simp [hiff.mpr hx,hx]
  have h:=Zdl I E (filter_subset _ _) θ
  apply Eq.trans _ h
  apply sum_congr rfl
  intro S hS
  rw [hid S (mem_powerset.mp hS)]
theorem Zfg {ι α:Type*} [DecidableEq ι]
    [Fintype α] [DecidableEq α] (hα:0 < Fintype.card α)
    (I:Finset ι) (F:ι → Finset α) (θ:ι → ℝ) :
    (∑ S ∈ I.powerset,Zak I (fun i => 1 - θ i) S *
      (1 - ((S.biUnion F).card:ℝ)/Fintype.card α)) =
      (∑ x:α,∏ i ∈ I.filter (fun i => x ∈ F i),θ i)/Fintype.card α:=by
  simp_rw [← Zff hα,← mul_div_assoc]
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact Zdn I F θ x
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def Zbx {p:ℕ} [NeZero p] (a b c:ZMod p) :
    Finset (ZMod p × ZMod p):=univ.filter (fun x => a*x.1+b*x.2 = c)
theorem Zfh {p:ℕ} (hp:p.Prime)
    (a b c:ZMod p) (hproper:a ≠ 0 ∨ b ≠ 0) :
    letI:NeZero p:=⟨hp.ne_zero⟩
    (Zbx a b c).card ≤ p:=by
  let:Fact p.Prime:=⟨hp⟩
  let:NeZero p:=⟨hp.ne_zero⟩
  change (Zbx a b c).card ≤ p
  rcases hproper with ha | hb
  · have hinj:Set.InjOn Prod.snd (↑(Zbx a b c):Set (ZMod p × ZMod p)):=by
      intro x hx y hy hxy
      apply Prod.ext _ hxy
      have hx':=(mem_filter.mp hx).2
      have hy':=(mem_filter.mp hy).2
      rw [hxy] at hx'
      have heq:a*x.1 = a*y.1:=by linear_combination hx' - hy'
      exact mul_left_cancel₀ ha heq
    calc
      _ = ((Zbx a b c).image Prod.snd).card:=(card_image_iff.mpr hinj).symm
      _ ≤ (univ:Finset (ZMod p)).card:=card_le_card (subset_univ _)
      _ = p:=by simp
  · have hinj:Set.InjOn Prod.fst (↑(Zbx a b c):Set (ZMod p × ZMod p)):=by
      intro x hx y hy hxy
      apply Prod.ext hxy
      have hx':=(mem_filter.mp hx).2
      have hy':=(mem_filter.mp hy).2
      rw [hxy] at hx'
      have heq:b*x.2 = b*y.2:=by linear_combination hx' - hy'
      exact mul_left_cancel₀ hb heq
    calc
      _ = ((Zbx a b c).image Prod.fst).card:=(card_image_iff.mpr hinj).symm
      _ ≤ (univ:Finset (ZMod p)).card:=card_le_card (subset_univ _)
      _ = p:=by simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def formSetWeight {k:ℕ} {α:Type*} [DecidableEq α]
    (F:Fin k → Finset α) (θ:Fin k → ℝ) (x:α):ℝ:=
  ∏ i ∈ univ.filter (fun i => x ∈ F i),θ i
theorem Zfi
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ)
      (F : ∀ p:P,Fin k → Finset (ZMod p.val × ZMod p.val))
      (θ:P → Fin k → ℝ) (a b c d Z:ℕ),a ≤ b → c ≤ d → 2 ≤ Z →
      (∀ p ∈ P,p.Prime ∧ p ≤ Z ∧ 2*k ≤ p) →
      (∀ p i,(F p i).card ≤ p.val) → (∀ p i,0 ≤ θ p i ∧ θ p i ≤ 1) →
      (∑ r ∈ Ico a b,∑ s ∈ Ico c d,∏ p:P,
        formSetWeight (F p) (θ p) ((r:ZMod p.val),(s:ZMod p.val))) ≤
      C*((b:ℝ) - a)*((d:ℝ) - c) *
        (∏ p:P,(∑ r ∈ range p.val,∑ s ∈ range p.val,
          formSetWeight (F p) (θ p) ((r:ZMod p.val),(s:ZMod p.val)))/(p.val:ℝ)^2) +
      2*(((b:ℝ) - a)+((d:ℝ) - c)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^k:=by
  classical
  obtain ⟨C,hC,hbound⟩:=Zfe hFord hM hk
  refine ⟨C,hC,?_⟩
  intro P F θ a b c d Z hab hcd hZ hP hF hθ
  let I:Finset (Fin k):=univ
  let Ω:={S:Finset (Fin k) // S ∈ I.powerset}
  let μ (p:P) (S:Ω):=Zak I (fun i => 1 - θ p i) S.val
  let A (p:P) (S:Ω):=S.val.biUnion (F p)
  have hμ (p:P) (S:Ω):0 ≤ μ p S:=
    Zcg (mem_powerset.mp S.property) (by
      intro i _
      constructor <;> linarith [(hθ p i).1,(hθ p i).2])
  have hμ1 (p:P) : ∑ S:Ω,μ p S = 1:=by
    rw [I.powerset.sum_coe_sort (fun S => Zak I (fun i => 1 - θ p i) S)]
    exact Zcx I _
  have hA (p:P) (S:Ω):(A p S).card ≤ k*p.val:=by
    calc
      _ ≤ ∑ i ∈ S.val,(F p i).card:=card_biUnion_le
      _ ≤ ∑ _i ∈ S.val,p.val:=sum_le_sum (fun i _ => hF p i)
      _ = S.val.card*p.val:=by simp
      _ ≤ I.card*p.val:=Nat.mul_le_mul_right _ (card_le_card (mem_powerset.mp S.property))
      _ = _:=by simp [I]
  have hpoint (p:P) (r s:ℕ) :
      (∑ S:Ω,μ p S*(if ((r:ZMod p.val),(s:ZMod p.val)) ∈ A p S then 0 else 1)) =
        formSetWeight (F p) (θ p) ((r:ZMod p.val),(s:ZMod p.val)):=by
    change (∑ S:Ω,Zak I (fun i => 1 - θ p i) S.val *
      (if ((r:ZMod p.val),(s:ZMod p.val)) ∈ S.val.biUnion (F p) then 0 else 1)) = _
    rw [I.powerset.sum_coe_sort (fun S => Zak I (fun i => 1 - θ p i) S *
      (if ((r:ZMod p.val),(s:ZMod p.val)) ∈ S.biUnion (F p) then 0 else 1))]
    exact Zdn I (F p) (θ p) _
  have hdensity (p:P) :
      (∑ S:Ω,μ p S*(1 - ((A p S).card:ℝ)/(p.val:ℝ)^2)) =
        (∑ r ∈ range p.val,∑ s ∈ range p.val,
          formSetWeight (F p) (θ p) ((r:ZMod p.val),(s:ZMod p.val)))/(p.val:ℝ)^2:=by
    let:NeZero p.val:=⟨(hP p.val p.property).1.ne_zero⟩
    have h:=Zfg
      (show 0 < Fintype.card (ZMod p.val × ZMod p.val) by
        simp only [Fintype.card_prod,ZMod.card]
        exact Nat.mul_pos (hP p.val p.property).1.pos (hP p.val p.property).1.pos) I (F p) (θ p)
    simp only [Fintype.card_prod,ZMod.card,← pow_two,Nat.cast_pow] at h
    change (∑ S:Ω,Zak I (fun i => 1 - θ p i) S.val *
      (1 - ((S.val.biUnion (F p)).card:ℝ)/(p.val:ℝ)^2)) = _
    rw [I.powerset.sum_coe_sort (fun S => Zak I (fun i => 1 - θ p i) S *
      (1 - ((S.biUnion (F p)).card:ℝ)/(p.val:ℝ)^2)),h]
    congr 1
    have hres (f:ZMod p.val → ℝ):(∑ x,f x) = ∑ n ∈ range p.val,f n:=by
      exact_mod_cast ZbH (fun x => (f x:ℂ))
    rw [Fintype.sum_prod_type]
    simp_rw [hres]
    rfl
  have h:=hbound P (fun _ => Ω) μ A a b c d Z hab hcd hZ hP hμ hμ1 hA
  simpa only [hpoint,hdensity] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def ZbM {k p:ℕ} (a b c:Fin k → ZMod p)
    (θ:Fin k → ℝ) (r s:ZMod p):ℝ:=
  ∏ i,if a i*r+b i*s = c i then θ i else 1
theorem Zfj
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ)
      (a b c : ∀ p:P,Fin k → ZMod p.val) (θ:P → Fin k → ℝ)
      (u v w x Z:ℕ),u ≤ v → w ≤ x → 2 ≤ Z →
      (∀ p ∈ P,p.Prime ∧ p ≤ Z ∧ 2*k ≤ p) →
      (∀ p i,a p i ≠ 0 ∨ b p i ≠ 0) →
      (∀ p i,0 ≤ θ p i ∧ θ p i ≤ 1) →
      (∑ r ∈ Ico u v,∑ s ∈ Ico w x,∏ p:P,
        ZbM (a p) (b p) (c p) (θ p) (r:ZMod p.val) (s:ZMod p.val)) ≤
      C*((v:ℝ) - u)*((x:ℝ) - w) *
        (∏ p:P,(∑ r ∈ range p.val,∑ s ∈ range p.val,
          ZbM (a p) (b p) (c p) (θ p)
            (r:ZMod p.val) (s:ZMod p.val))/(p.val:ℝ)^2) +
      2*(((v:ℝ) - u)+((x:ℝ) - w)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^k:=by
  obtain ⟨C,hC,hbound⟩:=Zfi hFord hM hk
  refine ⟨C,hC,?_⟩
  intro P a b c θ u v w x Z huv hwx hZ hP hproper hθ
  classical
  let : ∀ p:P,NeZero p.val:=fun p => ⟨(hP p.val p.property).1.ne_zero⟩
  let F:=fun (p:P) (i:Fin k) => Zbx (a p i) (b p i) (c p i)
  have hF (p:P) (i:Fin k):(F p i).card ≤ p.val:=
    Zfh (hP p.val p.property).1 _ _ _ (hproper p i)
  have heq (p:P) (r s:ZMod p.val) :
      formSetWeight (F p) (θ p) (r,s) = ZbM (a p) (b p) (c p) (θ p) r s:=by
    simp [formSetWeight,F,Zbx,prod_filter,ZbM]
  simpa only [heq] using hbound P F θ u v w x Z huv hwx hZ hP hF hθ
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def residueWeight {α:Type*} (t:ℝ) (a x:α):ℝ:=
  if x = a then t else 1
open Classical in
theorem Zfk {α:Type*} [Fintype α] (t:ℝ) (a:α) :
    ∑ x:α,residueWeight t a x = (Fintype.card α:ℝ) - 1+t:=by
  have heq (x:α):residueWeight t a x = 1+(if x = a then t - 1 else 0):=by
    by_cases h:x = a <;> simp [residueWeight,h]
  simp_rw [heq]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  ring
open Classical in
theorem Zfl {α:Type*} [Fintype α] (t u:ℝ) (a b:α)
    (hab:a ≠ b) :
    ∑ x:α,residueWeight t a x*residueWeight u b x =
      (Fintype.card α:ℝ) - 2+t+u:=by
  have heq (x:α):residueWeight t a x*residueWeight u b x =
      1+(if x = a then t - 1 else 0)+(if x = b then u - 1 else 0):=by
    by_cases ha:x = a <;> by_cases hb:x = b
    · exact False.elim (hab (ha.symm.trans hb))
    all_goals simp [residueWeight,ha,hb,hab,Ne.symm hab]
  simp_rw [heq]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  ring
open Classical in
theorem Zfm {α:Type*} [Fintype α] (t:ℝ) (a:α) :
    ∑ x:α,residueWeight t a x^2 = (Fintype.card α:ℝ) - 1+t^2:=by
  have heq (x:α):residueWeight t a x^2 = residueWeight (t^2) a x:=by
    by_cases h:x = a <;> simp [residueWeight,h]
  simp_rw [heq]
  exact Zfk _ _
open Classical in
theorem Zfn {p:ℕ} [Fact p.Prime]
    (j:ZMod p) (hj:j ≠ 0) (t:ℝ) :
    (∑ b:ZMod p,∑ c:ZMod p,
      residueWeight t 0 b*residueWeight t 0 c*residueWeight t 0 (b+j*c)) =
      t*((p:ℝ) - 1+t^2)+((p:ℝ) - 1)*((p:ℝ) - 2+2*t):=by
  rw [sum_comm]
  have hinner (c:ZMod p):(∑ b:ZMod p,
      residueWeight t 0 b*residueWeight t 0 c*residueWeight t 0 (b+j*c)) =
      if c = 0 then t*((p:ℝ) - 1+t^2) else (p:ℝ) - 2+2*t:=by
    by_cases hc:c = 0
    · subst c
      simp only [mul_zero,add_zero,residueWeight,ite_true]
      have hs:=Zfm t (0:ZMod p)
      simp only [ZMod.card] at hs
      calc
        _ = t * ∑ b:ZMod p,residueWeight t 0 b^2:=by
          rw [mul_sum]
          apply sum_congr rfl
          intro b _
          by_cases hb:b = 0
          · simp [residueWeight,hb]
            ring
          · simp [residueWeight,hb]
        _ = _:=by rw [hs]
    · have hroot:(0:ZMod p) ≠ -(j*c):=by
        intro h
        have:j*c = 0:=neg_eq_zero.mp h.symm
        exact (mul_ne_zero hj hc) this
      have heq (b:ZMod p):residueWeight t 0 (b+j*c) = residueWeight t (-(j*c)) b:=by
        simp [residueWeight,add_eq_zero_iff_eq_neg]
      simp only [hc,residueWeight,ite_false,mul_one]
      change (∑ b:ZMod p,residueWeight t 0 b*residueWeight t 0 (b+j*c)) = _
      simp_rw [heq]
      simpa only [ZMod.card,two_mul,add_assoc] using
        Zfl t t (0:ZMod p) (-(j*c)) hroot
  simp_rw [hinner]
  have heq (c:ZMod p) :
      (if c = 0 then t*((p:ℝ) - 1+t^2) else (p:ℝ) - 2+2*t) =
      ((p:ℝ) - 2+2*t) +
        (if c = 0 then t*((p:ℝ) - 1+t^2) - ((p:ℝ) - 2+2*t) else 0):=by
    by_cases hc:c = 0 <;> simp [hc]
  simp_rw [heq]
  simp only [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',mem_univ,
    ite_true]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def ZbI {p:ℕ} [NeZero p] (j:ZMod p) (t:ℝ):ℝ:=
  (∑ b:ZMod p,∑ c:ZMod p,
    residueWeight t 0 b*residueWeight t 0 c*residueWeight t 0 (b+j*c))/(p:ℝ)^2
theorem Zbr {α:Type*} (a x:α) {t:ℝ} (ht:0 ≤ t) :
    0 ≤ residueWeight t a x:=by
  classical
  unfold residueWeight
  split_ifs <;> positivity
theorem ZcF {α:Type*} (a x:α) {t:ℝ} (ht:t ≤ 1) :
    residueWeight t a x ≤ 1:=by
  classical
  unfold residueWeight
  split_ifs <;> linarith
theorem Zfo {p:ℕ} [NeZero p] (j:ZMod p) {t:ℝ}
    (ht:0 ≤ t) (ht1:t ≤ 1):ZbI j t ≤ 1:=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  apply (div_le_one (sq_pos_of_pos hp0)).mpr
  calc
    _ ≤ ∑ _b:ZMod p,∑ _c:ZMod p,(1:ℝ):=by
      apply sum_le_sum
      intro b _
      apply sum_le_sum
      intro c _
      calc
        _ ≤ 1*1:=mul_le_mul
          (by
            have h:=mul_le_mul (ZcF (0:ZMod p) b ht1)
              (ZcF (0:ZMod p) c ht1)
              (Zbr (0:ZMod p) c ht) zero_le_one
            simpa only [mul_one] using h)
          (ZcF _ _ ht1) (Zbr _ _ ht) zero_le_one
        _ = 1:=mul_one _
    _ = _:=by simp [pow_two]
theorem Zfp {p:ℕ} [Fact p.Prime]
    (j:ZMod p) (hj:j ≠ 0) {t:ℝ} (_ht:0 ≤ t) (ht1:t ≤ 1) :
    ZbI j t ≤ (1 - (1 - t)/p)^3:=by
  have hp1:(1:ℝ) ≤ p:=by exact_mod_cast (Fact.out:p.Prime).one_le
  have hp0:(0:ℝ) < p:=by linarith
  have hidentity:ZbI j t = (1 - (1 - t)/p)^3 -
      (1 - t)^3*((p:ℝ) - 1)/(p:ℝ)^3:=by
    unfold ZbI
    rw [Zfn j hj]
    field_simp
    ring
  rw [hidentity]
  exact sub_le_self _ (by positivity)
theorem Zfq {x d:ℝ} (hx:0 ≤ x) (hxhalf:x ≤ 1/2)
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
theorem Zfr {p:ℕ} [Fact p.Prime]
    (j:ZMod p) {t:ℝ} (ht:0 ≤ t) (ht1:t ≤ 1) :
    ZbI j t ≤ (1 - (1 - t)/p)^3 *
      (if j = 0 then 1+24/(p:ℝ) else 1):=by
  by_cases hj:j = 0
  · rw [if_pos hj]
    refine (Zfo j ht ht1).trans ?_
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (Fact.out:p.Prime).two_le
    have hx:1/(p:ℝ) ≤ 1/2:=one_div_le_one_div_of_le (by norm_num) hp2
    simpa only [div_eq_mul_inv,one_mul] using Zfq
      (by positivity:(0:ℝ) ≤ 1/p) hx (by linarith:0 ≤ 1 - t)
      (by linarith:1 - t ≤ 1)
  · rw [if_neg hj,mul_one]
    exact Zfp j hj ht ht1
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem Zdo (D:Finset ℕ) (hD : ∀ p ∈ D,p.Prime) (n:ℕ) :
    (∏ p ∈ D,p) ∣ n ↔ ∀ p ∈ D,p ∣ n:=by
  refine ⟨fun h p hp => (dvd_prod_of_mem id hp).trans h,?_⟩
  intro h
  by_cases hn:n = 0
  · simp [hn]
  have hsub:D ⊆ n.primeFactors:=fun p hp => (hD p hp).mem_primeFactors (h p hp) hn
  exact (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)
open Classical in
theorem Zdp (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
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
  simp only [Zdo D (fun p hp => hP p (mem_powerset.mp hD hp))]
open Classical in
theorem Zfs (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (b:ℕ → ℝ) (hb : ∀ p ∈ P,0 ≤ b p) (U:ℕ) :
    (∑ n ∈ Ioc 0 U,∏ p ∈ P,if p ∣ n then 1+b p else 1) ≤
      (U:ℝ) * ∏ p ∈ P,(1+b p/p):=by
  simp_rw [Zdp P hP b]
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
noncomputable def Zag (C:ℝ) (j:ℕ):ℝ:=
  ∏ p ∈ j.primeFactors,(1+C/p)
theorem Zdq {C:ℝ} (hC:0 ≤ C) (j:ℕ) :
    1 ≤ Zag C j:=by
  exact Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (div_nonneg hC (Nat.cast_nonneg p)))
theorem Zdr {C:ℝ} (hC:0 ≤ C) (r:ℕ)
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
theorem Zft {C:ℝ} (hC:0 ≤ C) (r U:ℕ) :
    (∑ j ∈ Ioc 0 U,Zag C j^r) ≤
      Real.exp ((r:ℝ)*C*(1+C)^(r - 1))*U:=by
  let P:=Nat.primesLE U
  let b:=fun p:ℕ => (1+C/(p:ℝ))^r - 1
  let K:=(r:ℝ)*C*(1+C)^(r - 1)
  have hK:0 ≤ K:=by dsimp [K]; positivity
  have hP (p:ℕ) (hp:p ∈ P):p.Prime:=(Nat.mem_primesLE.mp hp).2
  have hb (p:ℕ) (hp:p ∈ P):0 ≤ b p:=
    (Zdr hC r (hP p hp).one_le).1
  have hbBound (p:ℕ) (hp:p ∈ P):b p/p ≤ K/(p:ℝ)^2:=by
    have h:=div_le_div_of_nonneg_right
      (Zdr hC r (hP p hp).one_le).2 (Nat.cast_nonneg p)
    simpa [b,K,div_div,pow_two] using h
  have hsum:(∑ p ∈ P,b p/p) ≤ K:=by
    calc
      _ ≤ ∑ p ∈ P,K/(p:ℝ)^2:=sum_le_sum hbBound
      _ = K * ∑ p ∈ P,1/(p:ℝ)^2:=by simp_rw [div_eq_mul_inv]; rw [mul_sum]; simp
      _ ≤ K*1:=mul_le_mul_of_nonneg_left
        (by
          simpa using Zdb P (by norm_num:(1:ℕ) ≠ 0)
            (fun p hp => (hP p hp).one_lt)) hK
      _ = K:=mul_one _
  have hprod:(∏ p ∈ P,(1+b p/p)) ≤ Real.exp K:=by
    calc
      _ ≤ ∏ p ∈ P,Real.exp (b p/p):=Finset.prod_le_prod
        (fun p hp => by have:=hb p hp; positivity)
        (fun p _ => by simpa [add_comm] using Real.add_one_le_exp (b p/p))
      _ = Real.exp (∑ p ∈ P,b p/p):=(Real.exp_sum _ _).symm
      _ ≤ _:=Real.exp_le_exp.mpr hsum
  have heq (j:ℕ) (hj:j ∈ Ioc 0 U):Zag C j^r =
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
    rw [Zag,hfac,← prod_pow,prod_filter]
    apply prod_congr rfl
    intro p _
    simp [b]
  calc
    _ = ∑ j ∈ Ioc 0 U,∏ p ∈ P,if p ∣ j then 1+b p else 1:=sum_congr rfl heq
    _ ≤ (U:ℝ) * ∏ p ∈ P,(1+b p/p):=Zfs P hP b hb U
    _ ≤ (U:ℝ)*Real.exp K:=mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg U)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem Zds {p:ℕ} [NeZero p] (f:ZMod p → ℝ) :
    (∑ r:ZMod p,f r) = ∑ n ∈ range p,f n:=by
  have h:=ZbH (fun r => (f r:ℂ))
  exact_mod_cast h
theorem Zfu {p:ℕ} [NeZero p]
    (f:ZMod p → ZMod p → ℝ) :
    (∑ r:ZMod p,∑ s:ZMod p,f r s) =
      ∑ m ∈ range p,∑ n ∈ range p,f m n:=by
  rw [Zds]
  apply sum_congr rfl
  intro m _
  exact Zds _
noncomputable def Zby (p j:ℕ) (t:ℝ):ℝ:=
  (∑ b ∈ range p,∑ c ∈ range p,
    residueWeight t 0 (b:ZMod p)*residueWeight t 0 (c:ZMod p) *
      residueWeight t 0 ((b:ZMod p)+j*c))/(p:ℝ)^2
theorem Zfv {p:ℕ} [NeZero p] (j:ℕ) (t:ℝ) :
    Zby p j t = ZbI (j:ZMod p) t:=by
  unfold Zby ZbI
  rw [Zfu]
theorem Zfw (p j:ℕ) {t:ℝ} (ht:0 ≤ t) :
    0 ≤ Zby p j t:=by
  unfold Zby
  exact div_nonneg (sum_nonneg (fun b _ => sum_nonneg (fun c _ =>
    mul_nonneg (mul_nonneg (Zbr _ _ ht) (Zbr _ _ ht))
      (Zbr _ _ ht)))) (sq_nonneg _)
open Classical in
theorem Zfx (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (θ:ℕ → ℝ) (hθ : ∀ p ∈ P,0 ≤ θ p ∧ θ p ≤ 1) {j:ℕ} (hj:j ≠ 0) :
    (∏ p ∈ P,Zby p j (θ p)) ≤
      (∏ p ∈ P,(1 - (1 - θ p)/p))^3*Zag 24 j:=by
  have hlocal (p:ℕ) (hp:p ∈ P):Zby p j (θ p) ≤
      (1 - (1 - θ p)/p)^3*(if p ∣ j then 1+24/(p:ℝ) else 1):=by
    let:Fact p.Prime:=⟨hP p hp⟩
    rw [Zfv]
    simpa only [ZMod.natCast_eq_zero_iff] using
      Zfr (j:ZMod p) (hθ p hp).1 (hθ p hp).2
  have hs (p:ℕ) (hp:p ∈ P):0 ≤ 1 - (1 - θ p)/p:=by
    have hp1:(1:ℝ) ≤ p:=by exact_mod_cast (hP p hp).one_le
    have hp0:(0:ℝ) < p:=by linarith
    apply sub_nonneg.mpr
    apply (div_le_one hp0).mpr
    linarith [(hθ p hp).1]
  have hexcept:(∏ p ∈ P,if p ∣ j then 1+24/(p:ℝ) else 1) ≤
      Zag 24 j:=by
    rw [← prod_filter]
    apply prod_le_prod_of_subset_of_one_le
    · intro p hp
      exact (hP p (mem_filter.mp hp).1).mem_primeFactors (mem_filter.mp hp).2 hj
    · intro p _
      positivity
    · intro p _ _
      exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ ∏ p ∈ P,(1 - (1 - θ p)/p)^3 *
        (if p ∣ j then 1+24/(p:ℝ) else 1):=
      Finset.prod_le_prod (fun p hp => Zfw p j (hθ p hp).1) hlocal
    _ = (∏ p ∈ P,(1 - (1 - θ p)/p))^3 *
        ∏ p ∈ P,if p ∣ j then 1+24/(p:ℝ) else 1:=by
      rw [prod_mul_distrib,prod_pow]
    _ ≤ _:=mul_le_mul_of_nonneg_left hexcept (pow_nonneg (prod_nonneg hs) _)
noncomputable def ZbN (P:Finset ℕ) (θ:ℕ → ℝ) (j b c:ℕ):ℝ:=
  ∏ p ∈ P,residueWeight (θ p) 0 (b:ZMod p)*residueWeight (θ p) 0 (c:ZMod p) *
    residueWeight (θ p) 0 ((b:ZMod p)+j*c)
theorem Zfy
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ) (θ:ℕ → ℝ)
      (j u v w x Z:ℕ),j ≠ 0 → u ≤ v → w ≤ x → 2 ≤ Z →
      (∀ p ∈ P,p.Prime ∧ p ≤ Z ∧ 6 ≤ p) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ b ∈ Ico u v,∑ c ∈ Ico w x,ZbN P θ j b c) ≤
        C*((v:ℝ) - u)*((x:ℝ) - w) *
          (∏ p ∈ P,(1 - (1 - θ p)/p))^3*Zag 24 j +
        2*(((v:ℝ) - u)+((x:ℝ) - w)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^3:=by
  obtain ⟨C,hC,hbound⟩:=Zfj hFord hM (by norm_num:0 < (3:ℕ))
  refine ⟨C,hC,?_⟩
  intro P θ j u v w x Z hj huv hwx hZ hP hθ
  classical
  let a:(p:P) → Fin 3 → ZMod p.val:=fun _ => ![1,0,1]
  let b:(p:P) → Fin 3 → ZMod p.val:=fun _ => ![0,1,j]
  let c:(p:P) → Fin 3 → ZMod p.val:=fun _ => ![0,0,0]
  let t:P → Fin 3 → ℝ:=fun p _ => θ p.val
  have hproper (p:P) (i:Fin 3):a p i ≠ 0 ∨ b p i ≠ 0:=by
    let:Fact p.val.Prime:=⟨(hP p.val p.property).1⟩
    fin_cases i <;> simp [a,b]
  have heq (p:P) (r s:ZMod p.val) :
      ZbM (a p) (b p) (c p) (t p) r s =
        residueWeight (θ p.val) 0 r*residueWeight (θ p.val) 0 s *
          residueWeight (θ p.val) 0 (r+j*s):=by
    simp [ZbM,a,b,c,t,Fin.prod_univ_succ,residueWeight,mul_assoc]
    split_ifs <;> rfl
  have hh:=hbound P a b c t u v w x Z huv hwx hZ hP hproper (fun p _ => hθ p.val p.property)
  simp_rw [heq] at hh
  have hweight (r s:ℕ):(∏ p:P,residueWeight (θ p.val) 0 (r:ZMod p.val) *
      residueWeight (θ p.val) 0 (s:ZMod p.val) *
        residueWeight (θ p.val) 0 ((r:ZMod p.val)+j*s)) = ZbN P θ j r s:=
    P.prod_coe_sort (fun p:ℕ => residueWeight (θ p) 0 (r:ZMod p) *
      residueWeight (θ p) 0 (s:ZMod p)*residueWeight (θ p) 0 ((r:ZMod p)+j*s))
  simp_rw [hweight] at hh
  change _ ≤ C*((v:ℝ) - u)*((x:ℝ) - w) *
    (∏ p:P,Zby p.val j (θ p.val))+_ at hh
  rw [P.prod_coe_sort (fun p:ℕ => Zby p j (θ p))] at hh
  refine hh.trans (add_le_add ?_ le_rfl)
  have hprod:=Zfx P (fun p hp => (hP p hp).1) θ hθ hj
  have harea:0 ≤ C*((v:ℝ) - u)*((x:ℝ) - w):=by
    apply mul_nonneg (mul_nonneg hC.le (sub_nonneg.mpr (by exact_mod_cast huv)))
      (sub_nonneg.mpr (by exact_mod_cast hwx))
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod harea
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def ZbO (P Z n:ℕ):ℝ:=
  ∏ p ∈ sievePrimes Z,residueWeight (ZaP P p) 0 (n:ZMod p)
theorem Zca (P Z n:ℕ):0 ≤ ZbO P Z n:=
  prod_nonneg (fun p _ => Zbr _ _ (ZcD P p).1)
theorem Zfz (P Z n:ℕ) :
    Zbd (Nat.primesLE P) (1/2) n ≤ ZbO P Z n:=by
  classical
  by_cases hd:Disjoint n.primeFactors (Nat.primesLE P)
  · by_cases hsq:Squarefree n
    · have hcard:ArithmeticFunction.cardFactors n = n.primeFactors.card:=by
        calc
          _ = ArithmeticFunction.cardFactors (∏ p ∈ n.primeFactors,p):=
            congrArg ArithmeticFunction.cardFactors (Nat.prod_primeFactors_of_squarefree hsq).symm
          _ = _:=Zcz _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
      have heq (p:ℕ) (hp:p ∈ sievePrimes Z) :
          residueWeight (ZaP P p) 0 (n:ZMod p) =
            if p ∣ n then (1/2:ℝ) else 1:=by
        have hpprime:=(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
        by_cases hpn:p ∣ n
        · have hpP : ¬ p ≤ P:=by
            intro h
            exact disjoint_left.mp hd (hpprime.mem_primeFactors hpn hsq.ne_zero)
              (Nat.mem_primesLE.mpr ⟨h,hpprime⟩)
          simp [residueWeight,ZMod.natCast_eq_zero_iff,hpn,ZaP,hpP]
        · simp [residueWeight,ZMod.natCast_eq_zero_iff,hpn]
      have hsub:(sievePrimes Z).filter (fun p => p ∣ n) ⊆ n.primeFactors:=by
        intro p hp
        have hmem:=mem_filter.mp hp
        exact (Nat.mem_primesLE.mp (mem_filter.mp hmem.1).1).2.mem_primeFactors hmem.2 hsq.ne_zero
      have hsieve:ZbO P Z n =
          (1/2:ℝ)^((sievePrimes Z).filter (fun p => p ∣ n)).card:=by
        unfold ZbO
        simp_rw [prod_congr rfl heq,← prod_filter]
        simp
      rw [Zbd,ArithmeticFunction.coe_mk,if_pos hd,
        Zbo,ArithmeticFunction.coe_mk,if_pos hsq,hcard,hsieve]
      exact pow_le_pow_of_le_one (by norm_num:(0:ℝ) ≤ 1/2)
        (by norm_num:(1/2:ℝ) ≤ 1) (card_le_card hsub)
    · simpa [Zbd,Zbo,hd,hsq] using Zca P Z n
  · simpa [Zbd,hd] using Zca P Z n
theorem ZcG (B Z n:ℕ) :
    Zab B n ≤ Zat B*ZbO (Zac B) Z n:=
  mul_le_mul_of_nonneg_left (Zfz _ _ _) (Zbj B)
theorem ZfA (B Z j b c:ℕ) :
    Zab B b*Zab B c*Zab B (b+j*c) ≤
      Zat B^3 *
        ZbN (sievePrimes Z) (ZaP (Zac B)) j b c:=by
  have h:=mul_le_mul
    (mul_le_mul (ZcG B Z b) (ZcG B Z c)
      (Zaq B c)
      (mul_nonneg (Zbj B) (Zca _ _ _)))
    (ZcG B Z (b+j*c)) (Zaq B (b+j*c))
    (mul_nonneg (mul_nonneg (Zbj B) (Zca _ _ _))
      (mul_nonneg (Zbj B) (Zca _ _ _)))
  apply h.trans_eq
  simp only [ZbO,ZbN,Nat.cast_add,Nat.cast_mul,
    prod_mul_distrib]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def Zcb (B:ℕ):ℝ:=Real.log (Zae B)
noncomputable def primePrefix (B:ℕ) (g:ℝ) (S:Finset ℕ):Finset ℕ:=
  if g < 1 then S.filter (fun p:ℕ => Real.log p ≤ (B:ℝ)^g) else S
noncomputable def Zdt (B i:ℕ):ℝ:=
  (2:ℝ)^i*Real.log (Zac B)
def RegularPrimeSet (B L:ℕ) (τ C:ℝ) (S:Finset ℕ):Prop:=
  (∀ i ∈ Icc 1 L,(((i:ℝ)/L)/2 - τ)*Zcb B ≤
      (primePrefix B ((i:ℝ)/L) S).card ∧
    ((primePrefix B ((i:ℝ)/L) S).card:ℝ) ≤
      (((i:ℝ)/L)/2+τ)*Zcb B) ∧
  (∀ i:ℕ,(2/5:ℝ)*Real.log ((B:ℝ)/Zdt B i) - C ≤
    ((S.filter (fun p:ℕ => Zdt B i < Real.log p)).card:ℝ))
noncomputable def ZaC (B n:ℕ):Finset ℕ:=
  (Zaa B).filter (fun p => p ∣ n)
noncomputable def ZaL (B:ℕ) (S:Finset ℕ):ℝ:=
  Zae B^(1/2:ℝ)*(1/2:ℝ)^S.card
open Classical in
noncomputable def ZaV (B L:ℕ) (τ C:ℝ) (S:Finset ℕ):ℝ:=
  if RegularPrimeSet B L τ C S then ZaL B S else 0
open Classical in
noncomputable def Zaf (B L:ℕ) (τ C:ℝ) (n:ℕ):ℝ:=
  if RegularPrimeSet B L τ C (ZaC B n) then Zab B n else 0
theorem RegularPrimeSet.total_lower {B L:ℕ} {τ C:ℝ} {S:Finset ℕ}
    (h:RegularPrimeSet B L τ C S) (hL:1 ≤ L) :
    (1/2 - τ)*Zcb B ≤ (S.card:ℝ):=by
  have hL0:(L:ℝ) ≠ 0:=by exact_mod_cast (by omega:L ≠ 0)
  simpa only [div_self hL0,primePrefix,lt_self_iff_false,ite_false] using
    (h.1 L (mem_Icc.mpr ⟨hL,le_rfl⟩)).1
theorem Zdu {B:ℕ} {τ:ℝ} {S:Finset ℕ}
    (hB:1 < B) (hS:(1/2 - τ)*Zcb B ≤ (S.card:ℝ)) :
    ZaL B S ≤ Zae B^Zao τ:=by
  have hR:=ZbL hB
  have hlog:Real.log (1/2:ℝ) = -Real.log 2:=by
    rw [one_div,Real.log_inv]
  have he:(1/2:ℝ)^S.card = Real.exp (-Real.log 2*(S.card:ℝ)):=by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num),hlog]
  rw [ZaL,he,Real.rpow_def_of_pos hR,← Real.exp_add,
    Real.rpow_def_of_pos hR]
  apply Real.exp_le_exp.mpr
  have hmul:=mul_le_mul_of_nonneg_left hS (Real.log_nonneg (by norm_num:(1:ℝ) ≤ 2))
  dsimp [Zcb,Zao,ZbK] at *
  nlinarith
theorem ZaW (B L:ℕ) (τ C:ℝ) (S:Finset ℕ) :
    0 ≤ ZaV B L τ C S:=by
  unfold ZaV ZaL
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (by unfold Zae; positivity) _) (by positivity)
  · rfl
theorem Zbl (B L:ℕ) (τ C:ℝ) (n:ℕ) :
    0 ≤ Zaf B L τ C n:=by
  unfold Zaf
  split_ifs
  · exact Zaq _ _
  · rfl
theorem ZfB {B n:ℕ} (hn:n ≠ 0) :
    Zab B n ≤ Real.log (Zac B)*ZaL B (ZaC B n):=by
  classical
  have hs0:0 ≤ Zat B:=Zbj B
  have hright:0 ≤ Real.log (Zac B)*ZaL B (ZaC B n):=by
    exact mul_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (Real.rpow_nonneg (by unfold Zae; positivity) _) (by positivity))
  by_cases hd:Disjoint n.primeFactors (Nat.primesLE (Zac B))
  · by_cases hsq:Squarefree n
    · have hcard:ArithmeticFunction.cardFactors n = n.primeFactors.card:=by
        calc
          _ = ArithmeticFunction.cardFactors (∏ p ∈ n.primeFactors,p):=
            congrArg ArithmeticFunction.cardFactors (Nat.prod_primeFactors_of_squarefree hsq).symm
          _ = _:=Zcz _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
      have hsub:ZaC B n ⊆ n.primeFactors:=by
        intro p hp
        obtain ⟨hpP,hpn⟩:=mem_filter.mp hp
        exact (Nat.mem_primesLE.mp (mem_filter.mp hpP).1).2.mem_primeFactors hpn hn
      have hpow:=pow_le_pow_of_le_one (by norm_num:(0:ℝ) ≤ 1/2)
        (by norm_num:(1/2:ℝ) ≤ 1) (card_le_card hsub)
      simpa only [Zab,Zbd,ArithmeticFunction.coe_mk,
        if_pos hd,Zbo,if_pos hsq,hcard,ZaL,
        Zat,mul_assoc] using mul_le_mul_of_nonneg_left hpow hs0
    · simpa [Zab,Zbd,Zbo,hd,hsq] using hright
  · simpa [Zab,Zbd,hd] using hright
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem ZfC {L H E F Z:ℝ} (hE:0 < E)
    (hEL:E ≤ L) (hEH:E ≤ H) (hZ1:1 ≤ Z) (hZF:Z ≤ F) (hFE:F ≤ E) :
    2*(L+H+2*Z)*(Z+1)*Z^3 ≤ 16*L*H*F^4/E:=by
  have hL:0 ≤ L:=hE.le.trans hEL
  have hH:0 ≤ H:=hE.le.trans hEH
  have hZ:0 ≤ Z:=by linarith
  have hF:0 ≤ F:=hZ.trans hZF
  have hELH:E*L ≤ L*H:=by nlinarith [mul_le_mul_of_nonneg_left hEH hL]
  have hEHL:E*H ≤ L*H:=mul_le_mul_of_nonneg_right hEL hH
  have hEZ:E*Z ≤ L*H:=mul_le_mul hEL ((hZF.trans hFE).trans hEH) hZ hL
  have hlength:L+H+2*Z ≤ 4*L*H/E:=by
    apply (le_div_iff₀ hE).mpr
    nlinarith
  have hZF2:Z+1 ≤ 2*F:=by linarith
  calc
    _ ≤ 2*(4*L*H/E)*(2*F)*F^3:=by gcongr
    _ = _:=by ring
theorem ZfD {δ:ℝ} (hδ:0 < δ) :
    ∀ᶠ B:ℕ in atTop,∀ L H:ℝ,
      Real.exp (δ*B) ≤ L → Real.exp (δ*B) ≤ H →
      Zat B^3 *
        (2*(L+H+2*sieveCutoff (δ/8) B) *
          (sieveCutoff (δ/8) B+1:ℝ)*(sieveCutoff (δ/8) B:ℝ)^3) ≤ L*H:=by
  have hlim:Tendsto (fun B:ℕ => 16*((B:ℝ)^3 /
      Real.exp ((δ/2)*B))) atTop (𝓝 0):=by
    have h:=(isLittleO_pow_exp_pos_mul_atTop 3 (by linarith:0 < δ/2)).tendsto_div_nhds_zero
    simpa only [Function.comp_def,mul_zero] using
      (h.comp tendsto_natCast_atTop_atTop).const_mul 16
  have hsmall:=hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1))
  filter_upwards [hsmall,ZeC,
    Zdg (by linarith:0 < δ/8)]
    with B hsmallB hscale hcut
  intro L H hL hH
  have hB0:(0:ℝ) ≤ B:=Nat.cast_nonneg B
  have hF:Real.exp ((δ/8)*B) ≤ Real.exp (δ*B):=by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hz1:(1:ℝ) ≤ sieveCutoff (δ/8) B:=by exact_mod_cast (by omega:1 ≤ sieveCutoff (δ/8) B)
  have hbound:=ZfC (Real.exp_pos _) hL hH hz1 hcut.2.2.2 hF
  have heq:Real.exp ((δ/8)*B)^4/Real.exp (δ*B) =
      (Real.exp ((δ/2)*B))⁻¹:=by
    rw [← Real.exp_nat_mul,← Real.exp_sub,← Real.exp_neg]
    congr 1
    ring
  have hLH:0 ≤ L*H:=mul_nonneg ((Real.exp_pos _).le.trans hL)
    ((Real.exp_pos _).le.trans hH)
  have hL0:0 ≤ L:=(Real.exp_pos _).le.trans hL
  have hH0:0 ≤ H:=(Real.exp_pos _).le.trans hH
  calc
    _ ≤ (B:ℝ)^3*(16*L*H*Real.exp ((δ/8)*B)^4/Real.exp (δ*B)):=
      mul_le_mul (pow_le_pow_left₀ (Zbj B) hscale 3) hbound
        (by positivity) (pow_nonneg hB0 _)
    _ = (16*((B:ℝ)^3/Real.exp ((δ/2)*B)))*(L*H):=by
      calc
        _ = 16*(B:ℝ)^3*(Real.exp ((δ/8)*B)^4/Real.exp (δ*B))*(L*H):=by ring
        _ = _:=by rw [heq]; ring
    _ ≤ 1*(L*H):=mul_le_mul_of_nonneg_right hsmallB hLH
    _ = _:=one_mul _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ZfE (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
    (S.card:ℝ)*Real.log 2 ≤ Real.log (∏ p ∈ S,p:ℕ):=by
  rw [Nat.cast_prod,Real.log_prod (fun p hp => by exact_mod_cast (hS p hp).ne_zero)]
  calc
    _ = ∑ _p ∈ S,Real.log 2:=by simp
    _ ≤ _:=sum_le_sum (fun p hp => Real.log_le_log (by norm_num)
      (by exact_mod_cast (hS p hp).two_le))
theorem ZfF {P z:ℝ} (hP:0 < P)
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
  exact (Zdd S (fun p => z/(p:ℝ)) hx).trans
    (Real.exp_le_exp.mpr (by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hsum (by norm_num:(0:ℝ) ≤ 2)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem ZfG {B:ℕ} (hB:1 < B) :
    Zat B*Zae B^(1/2:ℝ) = B:=by
  unfold Zat
  rw [mul_assoc,← Real.rpow_add (ZbL hB)]
  norm_num only [show (1/2:ℝ)+1/2 = 1 by norm_num,Real.rpow_one]
  rw [mul_comm,ZcC hB]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem Zdv (B L:ℕ) (τ C:ℝ) (n:ℕ) :
    Zaf B L τ C n ≤ Zab B n:=by
  unfold Zaf
  split_ifs
  · exact le_rfl
  · exact Zaq B n
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
def Zbs (T k:ℕ):Finset (ℕ × ℕ):=
  (Ico (T*2^k) (4*T*2^k)) ×ˢ (Ico (2^k) (2*2^k))
def ZcH (B T:ℕ):Finset (ℕ × ℕ):=
  (Ico B (4*B)).biUnion (Zbs T)
theorem ZfH (T:ℕ) {k l:ℕ} (hkl:k ≠ l) :
    Disjoint (Zbs T k) (Zbs T l):=by
  have hforward : ∀ k l:ℕ,k < l →
      Disjoint (Zbs T k) (Zbs T l):=by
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
noncomputable def Zbm (B T:ℕ):Finset (ℕ × ℕ):=
  (ZcH B T).filter fun ac =>
    Real.exp (B:ℝ) ≤ ac.2 ∧ (ac.2:ℝ) ≤ Real.exp (2*B) ∧
      T*ac.2 ≤ ac.1 ∧ ac.1 < 2*T*ac.2
theorem Zcj (k:ℕ) :
    ((2^k:ℕ):ℝ) = Real.exp ((k:ℝ)*Real.log 2):=by
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num:(0:ℝ) < 2)]
  norm_cast
theorem ZfI {B T a c:ℕ} (hB:0 < B)
    (hcl:Real.exp (B:ℝ) ≤ c) (hcu:(c:ℝ) ≤ Real.exp (2*B))
    (ha:T*c ≤ a) (ha' : a < 2*T*c) :
    (a,c) ∈ ZcH B T:=by
  have hc0:0 < c:=by exact_mod_cast (Real.exp_pos (B:ℝ)).trans_le hcl
  have hcne:c ≠ 0:=Nat.ne_of_gt hc0
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hlo:B ≤ Nat.log 2 c:=by
    apply (Nat.le_log_iff_pow_le (by norm_num) hcne).mpr
    have hpow:((2^B:ℕ):ℝ) ≤ c:=by
      rw [Zcj]
      apply le_trans (Real.exp_le_exp.mpr _) hcl
      nlinarith only [Real.log_two_lt_d9]
    exact_mod_cast hpow
  have hhi:Nat.log 2 c < 4*B:=by
    apply (Nat.log_lt_iff_lt_pow (by norm_num) hcne).mpr
    have hpow:(c:ℝ) < ((2^(4*B):ℕ):ℝ):=by
      rw [Zcj]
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
theorem ZfJ {B T a c:ℕ} (hB:0 < B) :
    (a,c) ∈ Zbm B T ↔
      Real.exp (B:ℝ) ≤ c ∧ (c:ℝ) ≤ Real.exp (2*B) ∧
        T*c ≤ a ∧ a < 2*T*c:=by
  classical
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    exact mem_filter.mpr ⟨ZfI hB h.1 h.2.1 h.2.2.1 h.2.2.2,h⟩
theorem Zdw :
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
    rw [Zcj]
    apply Real.exp_le_exp.mpr
    have hh:=mul_le_mul_of_nonneg_right hklo hlog0.le
    nlinarith only [hh,Real.log_two_gt_d9,hB0]
  have hhigh:((2^k:ℕ):ℝ) ≤ Real.exp ((14/5:ℝ)*B):=by
    rw [Zcj]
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
theorem ZfK :
    ∀ᶠ B:ℕ in atTop,∀ T a c:ℕ,0 < T →
      (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      (a,c) ∈ Zbm B T →
      (a:ℝ) ≤ Real.exp ((16/5:ℝ)*B) ∧
        (c:ℝ) ≤ Real.exp ((16/5:ℝ)*B):=by
  classical
  filter_upwards [Zdw] with B hs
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
open Finset
theorem ZfL {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ Zaa B):Disjoint A (Nat.primesLE (Zac B)):=by
  apply disjoint_left.mpr
  intro p hp hsmall
  have hp0:Zac B < p:=by exact_mod_cast (mem_filter.mp (hA hp)).2
  exact (not_lt_of_ge (Nat.mem_primesLE.mp hsmall).1) hp0
theorem ZfM {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ Zaa B) :
    Zab B (∏ p ∈ A,p) = Real.log (Zac B)*ZaL B A:=by
  have hp : ∀ p ∈ A,p.Prime:=fun p hp => Zah B p (hA hp)
  simp only [Zab,Zat,ZaL,
    Zbd,ArithmeticFunction.coe_mk,Nat.primeFactors_prod hp,
    ZfL hA,ite_true,Zbo,
    Zew A hp,Zcz A hp]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def Zaz (B L:ℕ) (τ C:ℝ)
    (w:ℕ → ℕ → ℝ) (n:ℕ):ℝ:=
  (1/(B:ℝ)) * ∑ A ∈ (Zaa B).powerset,∑ D ∈ (Zaa B).powerset,
    if (∏ p ∈ A,p) ∣ n ∧ (∏ p ∈ D,p) ∣ n+1 then
      (Zaf B L τ C (∏ p ∈ A,p) *
        ZaV B L τ C (ZaC B (n/(∏ p ∈ A,p)))) *
      (Zaf B L τ C (∏ p ∈ D,p) *
        ZaV B L τ C (ZaC B ((n+1)/(∏ p ∈ D,p)))) *
      w (∏ p ∈ A,p) (∏ p ∈ D,p) else 0
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ZfN {M:Type*} [AddCommMonoid M]
    {a:ℕ} (ha:0 < a) (N:ℕ) (F:ℕ → M) :
    (∑ n ∈ (range N).filter (fun n => a ∣ n),F n) =
      ∑ m ∈ (range N).filter (fun m => a*m < N),F (a*m):=by
  classical
  apply sum_bij (fun n _ => n/a)
  · intro n hn
    obtain ⟨hnN,hd⟩:=mem_filter.mp hn
    apply mem_filter.mpr
    constructor
    · exact mem_range.mpr ((Nat.div_le_self n a).trans_lt (mem_range.mp hnN))
    · simpa only [Nat.mul_div_cancel' hd] using mem_range.mp hnN
  · intro n hn k hk hnk
    have hd:=(mem_filter.mp hn).2
    have he:=(mem_filter.mp hk).2
    calc
      n = a*(n/a):=(Nat.mul_div_cancel' hd).symm
      _ = a*(k/a):=by rw [hnk]
      _ = k:=Nat.mul_div_cancel' he
  · intro m hm
    have ham:=(mem_filter.mp hm).2
    refine ⟨a*m,mem_filter.mpr ⟨mem_range.mpr ham,dvd_mul_right a m⟩,?_⟩
    exact Nat.mul_div_cancel_left m ha
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]
theorem ZfO {M:Type*} [AddCommMonoid M]
    {a:ℕ} (ha:0 < a) (N:ℕ) (F:ℕ → M) :
    (∑ n ∈ range N,if a ∣ n then F n else 0) =
      ∑ m ∈ range N,if a*m < N then F (a*m) else 0:=by
  classical
  simpa only [sum_filter] using ZfN ha N F
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def Zal (B L:ℕ) (τ C:ℝ) (n:ℕ):ℝ:=
  ZaV B L τ C (ZaC B n)
open Classical in
noncomputable def Zck (B L:ℕ) (τ C:ℝ)
    (w:ℕ → ℕ → ℝ) (H:ℕ → ℂ) (N:ℕ):ℂ:=
  ∑ A ∈ (Zaa B).powerset,∑ D ∈ (Zaa B).powerset,
    let a:=∏ p ∈ A,p
    let c:=∏ p ∈ D,p
    ∑ m ∈ range N,if a*m < N ∧ c ∣ a*m+1 then
      H (a*m)*(((Zaf B L τ C a*Zal B L τ C m) *
        (Zaf B L τ C c*Zal B L τ C ((a*m+1)/c)) *
        w a c:ℝ):ℂ) else 0
theorem ZfP {a c:ℕ} (ha:0 < a) (N:ℕ)
    (H:ℕ → ℂ) (F:ℕ → ℕ → ℂ) :
    (∑ n ∈ range N,if a ∣ n ∧ c ∣ n+1 then H n*F (n/a) ((n+1)/c) else 0) =
      ∑ m ∈ range N,if a*m < N ∧ c ∣ a*m+1 then H (a*m)*F m ((a*m+1)/c) else 0:=by
  classical
  have h:=ZfO ha N
    (fun n => if c ∣ n+1 then H n*F (n/a) ((n+1)/c) else 0)
  simpa only [ite_and,Nat.mul_div_cancel_left _ ha,ite_self] using h
theorem Zdx (B L:ℕ) (τ C:ℝ)
    (w:ℕ → ℕ → ℝ) (H:ℕ → ℂ) (N:ℕ) :
    (∑ n ∈ range N,H n*(Zaz B L τ C w n:ℂ)) =
      (1/(B:ℂ))*Zck B L τ C w H N:=by
  classical
  let F (n:ℕ) (A D:Finset ℕ):ℂ:=
    if (∏ p ∈ A,p) ∣ n ∧ (∏ p ∈ D,p) ∣ n+1 then
      H n*(((Zaf B L τ C (∏ p ∈ A,p) *
        Zal B L τ C (n/(∏ p ∈ A,p))) *
        (Zaf B L τ C (∏ p ∈ D,p) *
          Zal B L τ C ((n+1)/(∏ p ∈ D,p))) *
        w (∏ p ∈ A,p) (∏ p ∈ D,p):ℝ):ℂ) else 0
  have he (n:ℕ):H n*(Zaz B L τ C w n:ℂ) =
      (1/(B:ℂ)) * ∑ A ∈ (Zaa B).powerset,
        ∑ D ∈ (Zaa B).powerset,F n A D:=by
    unfold Zaz
    simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_natCast,Complex.ofReal_sum]
    rw [mul_left_comm,mul_sum]
    congr 1
    apply sum_congr rfl
    intro A _
    rw [mul_sum]
    apply sum_congr rfl
    intro D _
    dsimp only [F,Zal]
    split_ifs <;> simp only [Complex.ofReal_mul,Complex.ofReal_zero,mul_zero]
  simp_rw [he]
  rw [← mul_sum]
  congr 1
  rw [sum_comm]
  unfold Zck
  apply sum_congr rfl
  intro A hA
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  have ha:0 < ∏ p ∈ A,p:=prod_pos (fun p hp =>
    (Zah B p (mem_powerset.mp hA hp)).pos)
  exact ZfP ha N H
    (fun m l => (((Zaf B L τ C (∏ p ∈ A,p) *
      Zal B L τ C m) *
      (Zaf B L τ C (∏ p ∈ D,p)*Zal B L τ C l) *
      w (∏ p ∈ A,p) (∏ p ∈ D,p):ℝ):ℂ))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def Zar (B:ℕ):ℕ:=
  (∏ p ∈ Zaa B,p)^2
theorem Zdy (B:ℕ):0 < Zar B:=by
  unfold Zar
  exact pow_pos (prod_pos (fun p hp => (Zah B p hp).pos)) _
instance (B:ℕ):NeZero (Zar B):=
  ⟨(Zdy B).ne'⟩
theorem ZcI {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ Zaa B):(∏ p ∈ A,p) ∣ Zar B:=by
  exact (prod_dvd_prod_of_subset A (Zaa B) id hA).trans (dvd_pow_self _ (by omega))
theorem Zdz {B p:ℕ} {A:Finset ℕ}
    (hp:p ∈ Zaa B) (hA:A ⊆ Zaa B) :
    (∏ p ∈ A,p)*p ∣ Zar B:=by
  unfold Zar
  rw [pow_two]
  exact Nat.mul_dvd_mul (prod_dvd_prod_of_subset A (Zaa B) id hA)
    (dvd_prod_of_mem id hp)
theorem ZdA {B n m:ℕ} {A:Finset ℕ}
    (h:n ≡ m [MOD Zar B]) (hA:A ⊆ Zaa B)
    (ha:(∏ p ∈ A,p) ∣ n) (hb:(∏ p ∈ A,p) ∣ m) :
    ZaC B (n/(∏ p ∈ A,p)) =
      ZaC B (m/(∏ p ∈ A,p)):=by
  ext p
  simp only [ZaC,mem_filter]
  constructor
  · rintro ⟨hp,hn⟩
    refine ⟨hp,(Nat.dvd_div_iff_mul_dvd hb).mpr ?_⟩
    exact (h.dvd_iff (Zdz hp hA)).mp
      ((Nat.dvd_div_iff_mul_dvd ha).mp hn)
  · rintro ⟨hp,hm⟩
    refine ⟨hp,(Nat.dvd_div_iff_mul_dvd ha).mpr ?_⟩
    exact (h.dvd_iff (Zdz hp hA)).mpr
      ((Nat.dvd_div_iff_mul_dvd hb).mp hm)
open Classical in
theorem ZfQ {B L n m:ℕ} (τ C:ℝ)
    (w:ℕ → ℕ → ℝ) (h:n ≡ m [MOD Zar B]) :
    Zaz B L τ C w n =
      Zaz B L τ C w m:=by
  unfold Zaz
  congr 1
  apply sum_congr rfl
  intro A hA
  apply sum_congr rfl
  intro D hD
  have hAP:=mem_powerset.mp hA
  have hDP:=mem_powerset.mp hD
  have ha:=h.dvd_iff (ZcI hAP)
  have hd:=(h.add_right 1).dvd_iff (ZcI hDP)
  by_cases hn:(∏ p ∈ A,p) ∣ n ∧ (∏ p ∈ D,p) ∣ n+1
  · have hm:=And.intro (ha.mp hn.1) (hd.mp hn.2)
    rw [if_pos hn,if_pos hm,
      ZdA h hAP hn.1 hm.1,
      ZdA (h.add_right 1) hDP hn.2 hm.2]
  · have hm : ¬ ((∏ p ∈ A,p) ∣ m ∧ (∏ p ∈ D,p) ∣ m+1):=
      fun hm => hn ⟨ha.mpr hm.1,hd.mpr hm.2⟩
    rw [if_neg hn,if_neg hm]
open Classical in
noncomputable def Zbe (B L:ℕ) (τ C:ℝ) (w:ℕ → ℕ → ℝ)
    (a:ZMod (Zar B)):ℝ:=
  Zaz B L τ C w a.val
theorem ZdB (B L n:ℕ) (τ C:ℝ) (w:ℕ → ℕ → ℝ) :
    Zbe B L τ C w n = Zaz B L τ C w n:=by
  unfold Zbe
  rw [ZMod.val_natCast]
  exact ZfQ τ C w (Nat.mod_modEq _ _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ZfR {d q:ℕ} [NeZero d] (hq:0 < q)
    (hd:d ∣ q) (F:ZMod d → ℝ) :
    (∑ n ∈ range q,F n)/(q:ℝ) = (∑ a:ZMod d,F a)/(d:ℝ):=by
  obtain ⟨k,hk⟩:=hd
  have he:q = k*d:=hk.trans (Nat.mul_comm _ _)
  have hd0:(d:ℝ) ≠ 0:=by exact_mod_cast (NeZero.ne d)
  have hk0:(k:ℝ) ≠ 0:=by
    have:k ≠ 0:=by intro h; simp [h] at he; omega
    exact_mod_cast this
  have hs:=Zdh (fun a => (F a:ℂ)) k 0
  simp only [add_zero,sum_range_zero,add_zero] at hs
  have hs' : (∑ n ∈ range (k*d),F n) = (k:ℝ) * ∑ n ∈ range d,F n:=by
    exact_mod_cast hs
  have hf:=ZbH (fun a => (F a:ℂ))
  have hf' : (∑ a:ZMod d,F a) = ∑ n ∈ range d,F n:=by exact_mod_cast hf
  rw [he,hs',hf',Nat.cast_mul]
  field_simp
theorem ZdC {d q:ℕ} [NeZero d] [NeZero q]
    (hd:d ∣ q) (F:ZMod d → ℝ) :
    (∑ a:ZMod q,F (a.val:ZMod d))/(q:ℝ) =
      (∑ a:ZMod d,F a)/(d:ℝ):=by
  have hs:=ZbH (fun a:ZMod q => (F (a.val:ZMod d):ℂ))
  have hs' : (∑ a:ZMod q,F (a.val:ZMod d)) = ∑ n ∈ range q,F n:=by
    have hn (n:ℕ) (hn:n ∈ range q):(n:ZMod q).val = n:=
      ZMod.val_natCast_of_lt (mem_range.mp hn)
    have hr:(∑ n ∈ range q,F ((n:ZMod q).val:ZMod d)) =
        ∑ n ∈ range q,F n:=sum_congr rfl (fun n hn' => by rw [hn n hn'])
    exact (by exact_mod_cast hs:(∑ a:ZMod q,F (a.val:ZMod d)) =
      ∑ n ∈ range q,F ((n:ZMod q).val:ZMod d)).trans hr
  rw [hs']
  exact ZfR (NeZero.pos q) hd F
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ZfS {P:Finset ℕ} {q n m:ℕ}
    (hP : ∀ p ∈ P,p ∣ q) (h:n ≡ m [MOD q]) :
    P.filter (fun p => p ∣ n) = P.filter (fun p => p ∣ m):=by
  ext p
  simp only [mem_filter]
  exact and_congr_right (fun hp => h.dvd_iff (hP p hp))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def ZaD (B L:ℕ) (τ C:ℝ)
    (w:ℕ → ℕ → ℝ) (k:ℕ):ℝ:=
  (∑ a:ZMod (Zar B),
    (Zaz B L τ C w a.val)^k)/(Zar B:ℝ)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem Zcl {q:ℕ} [NeZero q] (f:ZMod q → ℝ) (k:ℕ) :
    Tendsto (fun N:ℕ => (∑ n ∈ range N,(f n)^k)/(N:ℝ))
      atTop (nhds ((∑ a:ZMod q,(f a)^k)/(q:ℝ))):=by
  have h:=ZeK (fun a => (((f a)^k:ℝ):ℂ))
  have hr:=Complex.continuous_re.continuousAt.tendsto.comp h
  simpa only [Function.comp_def,ZbZ,residueMean,
    Complex.div_natCast_re,Complex.re_sum,Complex.ofReal_re] using hr
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ZfT (B L:ℕ) (τ C:ℝ)
    (w:ℕ → ℕ → ℝ) (k:ℕ) :
    Tendsto (fun N:ℕ =>
      (∑ n ∈ range N,(Zaz B L τ C w n)^k)/(N:ℝ))
      atTop (nhds (ZaD B L τ C w k)):=by
  have h:=Zcl (q:=Zar B)
    (Zbe B L τ C w) k
  have he:(fun N:ℕ => (∑ n ∈ range N,
      (Zbe B L τ C w (n:ZMod (Zar B)))^k)/(N:ℝ)) =
      (fun N:ℕ => (∑ n ∈ range N,
        (Zaz B L τ C w n)^k)/(N:ℝ)):=by
    funext N
    congr 1
    apply sum_congr rfl
    intro n _
    rw [ZdB B L n τ C w]
  rw [he] at h
  exact h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def ZaX:ContDiffBump (11/8:ℝ) where
  rIn:=1/8
  rOut:=1/4
  rIn_pos:=by norm_num
  rIn_lt_rOut:=by norm_num
theorem Zbz (x:ℝ):0 ≤ ZaX x ∧ ZaX x ≤ 1:=
  ⟨ZaX.nonneg,ZaX.le_one⟩
theorem ZcJ {x:ℝ} (hx:x ≤ 1 ∨ 2 ≤ x):ZaX x = 0:=by
  apply ZaX.zero_of_le_dist
  change (1/4:ℝ) ≤ dist x (11/8:ℝ)
  rw [Real.dist_eq]
  rcases hx with h | h
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith
theorem Zcm {x:ℝ} (hx:ZaX x ≠ 0):1 < x ∧ x < 2:=by
  constructor
  · by_contra h
    exact hx (ZcJ (Or.inl (le_of_not_gt h)))
  · by_contra h
    exact hx (ZcJ (Or.inr (le_of_not_gt h)))
noncomputable def ZaA (B T a c:ℕ):ℝ:=
  ZaX (Real.log c/B)*ZaX ((a:ℝ)/((T:ℝ)*c))
open Classical in
theorem ZdD {B T:ℕ} (hB:0 < B) (hT:0 < T)
    (a c:ℕ) (h:(a,c) ∉ Zbm B T) :
    ZaA B T a c = 0:=by
  by_contra hn
  have hs:=mul_ne_zero_iff.mp hn
  obtain ⟨hcl,hcu⟩:=Zcm hs.1
  obtain ⟨hal,hau⟩:=Zcm hs.2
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
  apply (ZfJ hB).mpr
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
theorem ZfU (q:ℕ) (hq:0 < q) :
    ∀ᶠ B:ℕ in atTop,(Zar B).Coprime q:=by
  filter_upwards [ZcA.eventually_ge_atTop q] with B hB
  unfold Zar
  apply Nat.Coprime.pow_left
  apply Nat.Coprime.prod_left
  intro p hp
  apply (Zah B p hp).coprime_iff_not_dvd.mpr
  intro hd
  have hpq:=Nat.le_of_dvd hq hd
  have hcut:Zac B < p:=by exact_mod_cast (mem_filter.mp hp).2
  omega
theorem ZdE (B L:ℕ) (τ C:ℝ) (w:ℕ → ℕ → ℝ) :
    residueMean (fun a => (Zbe B L τ C w a:ℂ)) =
      (ZaD B L τ C w 1:ℂ):=by
  unfold residueMean ZaD Zbe
  simp only [pow_one,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def residueEnergy {q:ℕ} [NeZero q] (f:ZMod q → ℂ):ℝ:=
  (∑ a,‖f a‖ ^ 2)/(q:ℝ)
noncomputable def residueLift {d q:ℕ} (f:ZMod d → ℂ) (a:ZMod q):ℂ:=
  f (a.val:ZMod d)
theorem ZfV {q:ℕ} [NeZero q] (f:ZMod q → ℂ) :
    0 ≤ residueEnergy f:=div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
theorem ZdF {d q:ℕ} [NeZero d] [NeZero q]
    (hd:d ∣ q) (f:ZMod d → ℂ) :
    residueEnergy (residueLift (q:=q) f) = residueEnergy f:=
  ZdC hd (fun a => ‖f a‖ ^ 2)
theorem ZdG {q:ℕ} [NeZero q] (f g:ZMod q → ℂ) :
    ‖residueMean (fun a => f a*g a)‖ ^ 2 ≤ residueEnergy f*residueEnergy g:=by
  have hn:=norm_sum_le (univ:Finset (ZMod q)) (fun a => f a*g a)
  simp only [norm_mul] at hn
  have hs:=sum_mul_sq_le_sq_mul_sq (univ:Finset (ZMod q))
    (fun a => ‖f a‖) (fun a => ‖g a‖)
  have hsq : ‖∑ a,f a*g a‖ ^ 2 ≤
      (∑ a,‖f a‖ ^ 2)*(∑ a,‖g a‖ ^ 2):=
    (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hs
  unfold residueMean residueEnergy
  rw [norm_div,Complex.norm_natCast,div_pow,div_mul_div_comm]
  simpa only [pow_two] using div_le_div_of_nonneg_right hsq (sq_nonneg (q:ℝ))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ZfW {ι:Type*} (s:Finset ι)
    (w:ι → ℝ) (g F:ι → ℂ) (hw : ∀ i ∈ s,0 ≤ w i)
    (hg : ∀ i ∈ s,‖g i‖ ≤ 1) :
    ‖∑ i ∈ s,(w i:ℂ)*g i*F i‖ ^ 2 ≤
      (∑ i ∈ s,w i) * ∑ i ∈ s,w i * ‖F i‖ ^ 2:=by
  have hn : ‖∑ i ∈ s,(w i:ℂ)*g i*F i‖ ≤ ∑ i ∈ s,w i * ‖F i‖:=by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i hi
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i hi)]
    nlinarith [norm_nonneg (F i),mul_nonneg (hw i hi) (norm_nonneg (F i)),hg i hi]
  have hcs:=sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (f:=w) (g:=fun i => w i * ‖F i‖^2) (r:=fun i => w i * ‖F i‖)
    hw (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
    (fun i _ => by ring_nf; exact le_rfl)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hcs
theorem ZfX {ι:Type*} (s:Finset ι)
    (w:ι → ℝ) (g F:ι → ℂ) (hw : ∀ i ∈ s,0 ≤ w i)
    (hg : ∀ i ∈ s,‖g i‖ ≤ 1) {N:ℝ} (hN:0 ≤ N) :
    ‖(∑ i ∈ s,(w i:ℂ)*g i*F i)/(N:ℂ)‖ ^ 2 ≤
      ((∑ i ∈ s,w i)/N)*((∑ i ∈ s,w i * ‖F i‖ ^ 2)/N):=by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hN,
    div_pow,div_mul_div_comm,← pow_two]
  exact div_le_div_of_nonneg_right (ZfW s w g F hw hg) (sq_nonneg N)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def ZaQ (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (D:Finset ℕ) (m:ℕ):ℝ:=
  u (∏ p ∈ D,p)*Zaf B L τ C (∏ p ∈ D,p) *
    Zal B L τ C m
open Classical in
noncomputable def ZaY (B L:ℕ) (τ C:ℝ) (v:ℕ → ℕ → ℝ)
    (J:ℕ → ℂ) (N:ℕ) (D:Finset ℕ) (m:ℕ):ℂ:=
  ∑ A ∈ (Zaa B).powerset,
    let a:=∏ p ∈ A,p
    let c:=∏ p ∈ D,p
    if a*m < N ∧ c ∣ a*m+1 then
      ((Zaf B L τ C a *
        Zal B L τ C ((a*m+1)/c)*v a c:ℝ):ℂ)*J (a*m)
    else 0
noncomputable def Zbt (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ)
    (g J:ℕ → ℂ) (N:ℕ):ℂ:=
  (∑ i ∈ (Zaa B).powerset ×ˢ range N,
    (ZaQ B L τ C u i.1 i.2:ℂ)*star (g i.2) *
      ZaY B L τ C v J N i.1 i.2)/(N:ℂ)
noncomputable def Zbu (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ)
    (J:ℕ → ℂ) (N:ℕ):ℝ:=
  (∑ i ∈ (Zaa B).powerset ×ˢ range N,
    ZaQ B L τ C u i.1 i.2 * ‖ZaY B L τ C v J N i.1 i.2‖^2)/(N:ℝ)
theorem ZdH (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (g J:ℕ → ℂ) (N:ℕ)
    (hg : ∀ A ∈ (Zaa B).powerset,∀ m:ℕ,g ((∏ p ∈ A,p)*m) = g m) :
    Zck B L τ C (fun a c => u c*v a c)
      (fun n => star (g n)*J n) N/(N:ℂ) = Zbt B L τ C u v g J N:=by
  unfold Zck Zbt
  congr 1
  rw [sum_product,sum_comm]
  apply sum_congr rfl
  intro D _
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  unfold ZaY
  rw [mul_sum]
  apply sum_congr rfl
  intro A hA
  dsimp only
  by_cases h:(∏ p ∈ A,p)*m < N ∧ (∏ p ∈ D,p) ∣ (∏ p ∈ A,p)*m+1
  · rw [if_pos h,if_pos h,hg A hA m]
    unfold ZaQ
    push_cast
    ring
  · simp only [if_neg h,mul_zero]
theorem ZcK (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (hu : ∀ c,0 ≤ u c) (D:Finset ℕ) (m:ℕ) :
    0 ≤ ZaQ B L τ C u D m:=
  mul_nonneg (mul_nonneg (hu _) (Zbl B L τ C _))
    (ZaW B L τ C _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def Zbn (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (T N:ℕ) (D:Finset ℕ) (m:ℕ):ℝ:=
  if T*(∏ p ∈ D,p)*m < N then ZaQ B L τ C u D m else 0
noncomputable def ZbP (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ) (T N:ℕ):ℝ:=
  (∑ i ∈ (Zaa B).powerset ×ˢ range N,
    Zbn B L τ C u T N i.1 i.2)/(N:ℝ)
theorem ZdI (B L:ℕ) (τ C:ℝ)
    (v:ℕ → ℕ → ℝ) (J:ℕ → ℂ) (T N:ℕ)
    (hv : ∀ a c,v a c ≠ 0 → T*c ≤ a) (D:Finset ℕ) (m:ℕ)
    (hm : ¬ T*(∏ p ∈ D,p)*m < N):ZaY B L τ C v J N D m = 0:=by
  classical
  unfold ZaY
  apply sum_eq_zero
  intro A _
  dsimp only
  split_ifs with h
  · have hz:v (∏ p ∈ A,p) (∏ p ∈ D,p) = 0:=by
      by_contra hn
      have hle:=Nat.mul_le_mul_right m (hv _ _ hn)
      exact hm (hle.trans_lt h.1)
    simp only [hz,mul_zero,Complex.ofReal_zero,zero_mul]
  · rfl
theorem ZfY (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (hu : ∀ c,0 ≤ u c) (T N:ℕ) (D:Finset ℕ) (m:ℕ) :
    0 ≤ Zbn B L τ C u T N D m:=by
  unfold Zbn
  split_ifs
  · exact ZcK B L τ C u hu D m
  · rfl
theorem ZfZ (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (g J:ℕ → ℂ) (T N:ℕ)
    (hu : ∀ c,0 ≤ u c) (hg : ∀ m,‖g m‖ ≤ 1)
    (hv : ∀ a c,v a c ≠ 0 → T*c ≤ a) :
    ‖Zbt B L τ C u v g J N‖^2 ≤
      ZbP B L τ C u T N*Zbu B L τ C u v J N:=by
  classical
  have hp (D:Finset ℕ) (m:ℕ) :
      (Zbn B L τ C u T N D m:ℂ)*star (g m) *
        ZaY B L τ C v J N D m =
      (ZaQ B L τ C u D m:ℂ)*star (g m) *
        ZaY B L τ C v J N D m:=by
    unfold Zbn
    split_ifs with hm
    · rfl
    · rw [ZdI B L τ C v J T N hv D m hm]
      simp
  have he (D:Finset ℕ) (m:ℕ) :
      Zbn B L τ C u T N D m * ‖ZaY B L τ C v J N D m‖^2 =
      ZaQ B L τ C u D m * ‖ZaY B L τ C v J N D m‖^2:=by
    unfold Zbn
    split_ifs with hm
    · rfl
    · rw [ZdI B L τ C v J T N hv D m hm]
      simp
  have h:=ZfX (ι:=Finset ℕ × ℕ)
    ((Zaa B).powerset ×ˢ range N)
    (fun i => Zbn B L τ C u T N i.1 i.2) (fun i => star (g i.2))
    (fun i => ZaY B L τ C v J N i.1 i.2)
    (fun i _ => ZfY B L τ C u hu T N i.1 i.2)
    (fun i _ => by simpa only [norm_star] using hg i.2) (N:=(N:ℝ)) (Nat.cast_nonneg N)
  simpa only [hp,he,Zbt,ZbP,Zbu,
    Complex.ofReal_natCast] using h
theorem Zga (T a c:ℕ)
    (h:ZaX (((a:ℝ)/((T:ℝ)*c))) ≠ 0):T*c ≤ a:=by
  have hs:=(Zcm h).1
  by_cases hc:T*c = 0
  · omega
  have hc0:(0:ℝ) < (T:ℝ)*c:=by exact_mod_cast (Nat.pos_of_ne_zero hc)
  have ha:=(lt_div_iff₀ hc0).mp hs
  norm_num at ha
  exact_mod_cast ha.le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem Zgb {d q:ℕ} [NeZero d] [NeZero q] (hd:d ∣ q) :
    (∑ a:ZMod q,if d ∣ a.val then (1:ℝ) else 0)/(q:ℝ) = 1/(d:ℝ):=by
  have h:=ZdC hd (fun a:ZMod d => if a = 0 then (1:ℝ) else 0)
  simpa only [ZMod.natCast_eq_zero_iff,sum_ite_eq',mem_univ,ite_true] using h
open Classical in
theorem Zgc (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    {q:ℕ} [NeZero q] (hdiv:(∏ p ∈ P,p) ∣ q) (b:ℕ → ℝ) :
    (∑ a:ZMod q,∏ p ∈ P,if p ∣ a.val then 1+b p else 1)/(q:ℝ) =
      ∏ p ∈ P,(1+b p/(p:ℝ)):=by
  simp_rw [Zdp P hP b]
  rw [sum_comm,sum_div]
  rw [prod_one_add]
  apply sum_congr rfl
  intro D hD
  have hDP:=mem_powerset.mp hD
  have hd:(∏ p ∈ D,p) ∣ q:=(prod_dvd_prod_of_subset _ _ id hDP).trans hdiv
  let:NeZero (∏ p ∈ D,p):=⟨prod_ne_zero_iff.mpr (fun p hp => (hP p (hDP hp)).ne_zero)⟩
  have he:(∑ a:ZMod q,if (∏ p ∈ D,p) ∣ a.val then ∏ p ∈ D,b p else 0) =
      (∏ p ∈ D,b p) * ∑ a:ZMod q,if (∏ p ∈ D,p) ∣ a.val then (1:ℝ) else 0:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    split_ifs <;> simp
  rw [he,mul_div_assoc,Zgb hd,prod_div_distrib,Nat.cast_prod]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def Zam (B n:ℕ):ℝ:=
  ZaL B (ZaC B n)
noncomputable def ZbA (B:ℕ):ℝ:=
  Zae B^(1/2:ℝ)*Zap (Zaa B) (1/2)
theorem ZdJ (B n:ℕ) :
    Zam B n = Zae B^(1/2:ℝ) *
      ∏ p ∈ Zaa B,if p ∣ n then (1/2:ℝ) else 1:=by
  unfold Zam ZaL ZaC
  rw [← prod_const,prod_filter]
theorem Zgd (B:ℕ) :
    (∑ a:ZMod (Zar B),Zam B a.val) /
      (Zar B:ℝ) = ZbA B:=by
  have hd:(∏ p ∈ Zaa B,p) ∣ Zar B:=by
    unfold Zar
    exact dvd_pow_self _ (by norm_num:2 ≠ 0)
  have h:=Zgc (Zaa B) (Zah B) hd
    (fun _ => (-1/2:ℝ))
  simp only [show (1:ℝ) + -1/2 = 1/2 by norm_num] at h
  simp_rw [ZdJ]
  rw [← mul_sum,mul_div_assoc,h]
  unfold ZbA Zap
  congr 1
  apply prod_congr rfl
  intro p _
  ring
theorem Zge (B:ℕ) :
    (∑ D ∈ (Zaa B).powerset,
      Zab B (∏ p ∈ D,p)/(∏ p ∈ D,(p:ℝ))) =
      Zat B * ∏ p ∈ Zaa B,(1+(1/2:ℝ)/p):=by
  rw [prod_one_add,mul_sum]
  apply sum_congr rfl
  intro D hD
  rw [ZfM (mem_powerset.mp hD)]
  simp only [ZaL,Zat,prod_div_distrib,prod_const,one_div]
  ring
theorem Zgf {B:ℕ} (hB:1 < B) :
    (∑ D ∈ (Zaa B).powerset,
      Zab B (∏ p ∈ D,p)/(∏ p ∈ D,(p:ℝ))) *
      ZbA B ≤ B:=by
  rw [Zge,ZbA]
  have he:(Zat B * ∏ p ∈ Zaa B,(1+(1/2:ℝ)/p)) *
      (Zae B^(1/2:ℝ)*Zap (Zaa B) (1/2)) =
      (B:ℝ) * ∏ p ∈ Zaa B,(1 - ((1/2:ℝ)/p)^2):=by
    rw [mul_mul_mul_comm,ZfG hB]
    unfold Zap
    rw [← prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro p _
    ring
  rw [he]
  apply mul_le_of_le_one_right (Nat.cast_nonneg B)
  apply prod_le_one
  · intro p hp
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (Zah B p hp).two_le
    have hp0:(0:ℝ) < p:=by linarith
    have hd:(1/2:ℝ)/p ≤ 1:=(div_le_one hp0).mpr (by linarith)
    have hn:0 ≤ (1/2:ℝ)/p:=by positivity
    nlinarith
  · intro p _
    exact sub_le_self _ (sq_nonneg _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem Zgg {d:ℕ} (hd:0 < d) :
    Tendsto (fun N:ℕ => ((N/d+1:ℕ):ℝ)/(N:ℝ)) atTop (nhds (1/(d:ℝ))):=by
  have hd0:(0:ℝ) < d:=by exact_mod_cast hd
  have h:=(tendsto_nat_floor_mul_div_atTop (show 0 ≤ 1/(d:ℝ) by positivity)).comp
    tendsto_natCast_atTop_atTop
  have he:Tendsto (fun N:ℕ => ((N/d:ℕ):ℝ)/(N:ℝ)) atTop (nhds (1/(d:ℝ))):=by
    simpa only [Function.comp_def,one_div_mul_eq_div,Nat.floor_div_natCast,Nat.floor_natCast] using h
  have hh:=he.add (tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) 1)
  simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero] using hh
theorem Zgh {f:ℕ → ℝ} {μ:ℝ}
    (h:Tendsto (fun N => (∑ n ∈ range N,f n)/(N:ℝ)) atTop (nhds μ))
    {d:ℕ} (hd:0 < d) :
    Tendsto (fun N:ℕ => (∑ n ∈ range (N/d+1),f n)/(N:ℝ)) atTop (nhds (μ/(d:ℝ))):=by
  have he:Tendsto (fun N:ℕ => N/d+1) atTop atTop:=
    tendsto_atTop_mono (fun N => Nat.le_add_right (N/d) 1)
      (Nat.tendsto_div_const_atTop (ne_of_gt hd))
  have hm:=(h.comp he).mul (Zgg hd)
  have hid (N:ℕ):((∑ n ∈ range (N/d+1),f n)/((N/d+1:ℕ):ℝ)) *
      (((N/d+1:ℕ):ℝ)/(N:ℝ)) = (∑ n ∈ range (N/d+1),f n)/(N:ℝ):=by
    have hn:((N/d+1:ℕ):ℝ) ≠ 0:=by positivity
    field_simp
  simpa only [Function.comp_def,hid,mul_one_div] using hm
theorem Zgi (B n:ℕ) :
    Zam B (n:ZMod (Zar B)).val =
      Zam B n:=by
  unfold Zam
  have hp (p:ℕ) (hp:p ∈ Zaa B):p ∣ Zar B:=by
    simpa only [prod_singleton] using
      (ZcI (singleton_subset_iff.mpr hp))
  rw [ZMod.val_natCast]
  congr 1
  exact ZfS hp (Nat.mod_modEq n (Zar B))
theorem Zgj (B:ℕ) :
    Tendsto (fun N:ℕ => (∑ n ∈ range N,Zam B n)/(N:ℝ))
      atTop (nhds (ZbA B)):=by
  have h:=Zcl
    (fun a:ZMod (Zar B) => Zam B a.val) 1
  simpa only [pow_one,Zgi,Zgd] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def Zcn (B T N:ℕ):ℝ:=
  ∑ D ∈ (Zaa B).powerset,
    Zab B (∏ p ∈ D,p) *
      ((∑ m ∈ range (N/(T*(∏ p ∈ D,p))+1),Zam B m)/(N:ℝ))
theorem Zco (B n:ℕ):0 ≤ Zam B n:=by
  unfold Zam ZaL
  exact mul_nonneg (Real.rpow_nonneg (by unfold Zae; positivity) _) (by positivity)
theorem ZdK (B L:ℕ) (τ C:ℝ) (n:ℕ) :
    Zal B L τ C n ≤ Zam B n:=by
  unfold Zal ZaV Zam
  split_ifs
  · rfl
  · exact Zco B n
theorem Zgk (B L:ℕ) (τ C:ℝ) {d:ℕ} (hd:0 < d) (N:ℕ) :
    (∑ m ∈ range N,if d*m < N then Zal B L τ C m else 0) ≤
      ∑ m ∈ range (N/d+1),Zam B m:=by
  classical
  have hs:(range N).filter (fun m => d*m < N) ⊆ range (N/d+1):=by
    intro m hm
    have hmul:m*d ≤ N:=by simpa only [mul_comm] using (mem_filter.mp hm).2.le
    have hdiv:=(Nat.le_div_iff_mul_le hd).mpr hmul
    exact mem_range.mpr (by omega)
  rw [← sum_filter]
  calc
    _ ≤ ∑ m ∈ (range N).filter (fun m => d*m < N),Zam B m:=
      sum_le_sum (fun m _ => ZdK B L τ C m)
    _ ≤ _:=sum_le_sum_of_subset_of_nonneg hs (fun m _ _ => Zco B m)
theorem Zgl (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    {T:ℕ} (hT:0 < T) (N:ℕ) (hu : ∀ c,u c ∈ Set.Icc (0:ℝ) 1) :
    ZbP B L τ C u T N ≤ Zcn B T N:=by
  classical
  unfold ZbP Zcn
  rw [sum_product,sum_div]
  apply sum_le_sum
  intro D hD
  let c:=∏ p ∈ D,p
  have hcpos:0 < c:=prod_pos (fun p hp =>
    (Zah B p (mem_powerset.mp hD hp)).pos)
  have hs:=Zgk B L τ C (Nat.mul_pos hT hcpos) N
  have hc:u c*Zaf B L τ C c ≤ Zab B c:=
    (mul_le_of_le_one_left (Zbl B L τ C c) (hu c).2).trans
      (Zdv B L τ C c)
  have he:(∑ m ∈ range N,Zbn B L τ C u T N D m) =
      (u c*Zaf B L τ C c) *
        ∑ m ∈ range N,if T*c*m < N then Zal B L τ C m else 0:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro m _
    unfold Zbn ZaQ
    dsimp only [c]
    split_ifs <;> simp only [mul_zero]
  rw [he,mul_div_assoc]
  apply mul_le_mul hc (div_le_div_of_nonneg_right hs (Nat.cast_nonneg N))
  · apply div_nonneg _ (Nat.cast_nonneg N)
    apply sum_nonneg
    intro m _
    split_ifs
    · exact ZaW B L τ C _
    · rfl
  · exact Zaq B c
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem Zgm (B:ℕ) {T:ℕ} (hT:0 < T) :
    Tendsto (Zcn B T) atTop (nhds
      (((∑ D ∈ (Zaa B).powerset,
        Zab B (∏ p ∈ D,p)/(∏ p ∈ D,(p:ℝ)))*ZbA B)/(T:ℝ))):=by
  have hlim:Tendsto (Zcn B T) atTop (nhds
      (∑ D ∈ (Zaa B).powerset,Zab B (∏ p ∈ D,p) *
        (ZbA B/((T*(∏ p ∈ D,p):ℕ):ℝ)))):=by
    apply tendsto_finsetSum
    intro D hD
    have hd:0 < ∏ p ∈ D,p:=prod_pos (fun p hp =>
      (Zah B p (mem_powerset.mp hD hp)).pos)
    exact (Zgh (Zgj B) (Nat.mul_pos hT hd)).const_mul _
  convert! hlim using 1
  congr 1
  rw [sum_mul,sum_div]
  apply sum_congr rfl
  intro D hD
  have hd:(∏ p ∈ D,(p:ℝ)) ≠ 0:=prod_ne_zero_iff.mpr (fun p hp => by
    exact_mod_cast (Zah B p (mem_powerset.mp hD hp)).ne_zero)
  have ht:(T:ℝ) ≠ 0:=by exact_mod_cast (ne_of_gt hT)
  rw [Nat.cast_mul,Nat.cast_prod]
  field_simp
theorem Zgn {B:ℕ} (hB:1 < B) (L:ℕ) (τ C:ℝ)
    (u:ℕ → ℝ) {T:ℕ} (hT:0 < T) (hu : ∀ c,u c ∈ Set.Icc (0:ℝ) 1) :
    ∀ᶠ N:ℕ in atTop,ZbP B L τ C u T N ≤ 2*(B:ℝ)/(T:ℝ):=by
  have hBp:(0:ℝ) < B:=by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hTp:(0:ℝ) < T:=by exact_mod_cast hT
  have hb:=div_le_div_of_nonneg_right (Zgf hB) hTp.le
  have hstrict:((∑ D ∈ (Zaa B).powerset,
      Zab B (∏ p ∈ D,p)/(∏ p ∈ D,(p:ℝ)))*ZbA B)/(T:ℝ) <
      2*(B:ℝ)/(T:ℝ):=by
    apply lt_of_le_of_lt hb
    rw [mul_div_assoc]
    have:=div_pos hBp hTp
    linarith
  filter_upwards [(Zgm B hT).eventually (eventually_le_nhds hstrict)] with N hN
  exact (Zgl B L τ C u hT N hu).trans hN
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
structure ResidueProfile where
  value:(q:ℕ+) → ZMod (q:ℕ) → ℂ
  compatible : ∀ (d q:ℕ+) (_:(d:ℕ) ∣ (q:ℕ)) (g:ZMod (d:ℕ) → ℂ),
    residueMean (fun a => value q a*residueLift g a) =
      residueMean (fun a => value d a*g a)
  energy_bounded:BddAbove (Set.range fun q => residueEnergy (value q))
theorem ZdL {q:ℕ} [NeZero q] (f:ZMod q → ℂ) :
    (residueMean f).re = (∑ a,(f a).re)/(q:ℝ):=by
  have hq:(q:ℝ) ≠ 0:=by exact_mod_cast (NeZero.ne q)
  simp [residueMean,Complex.div_re,Complex.normSq]
  field_simp
theorem Zgo {q:ℕ} [NeZero q] (f:ZMod q → ℂ) :
    (residueMean (fun a => f a*star (f a))).re = residueEnergy f:=by
  rw [ZdL]
  unfold residueEnergy
  congr 1
  apply sum_congr rfl
  intro a _
  simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]
theorem Zgp {q:ℕ} [NeZero q] (f g:ZMod q → ℂ) :
    residueEnergy (fun a => f a - g a) = residueEnergy f+residueEnergy g -
      2*(residueMean (fun a => f a*star (g a))).re:=by
  have he (z w:ℂ) : ‖z-w‖^2 = ‖z‖^2 + ‖w‖^2 - 2*(z*star w).re:=by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
    ring
  simp only [residueEnergy,ZdL,he,sum_sub_distrib,sum_add_distrib]
  rw [← mul_sum]
  ring
namespace ResidueProfile
theorem Zgq (W:ResidueProfile) {d q:ℕ+} (hd:(d:ℕ) ∣ (q:ℕ)) :
    residueEnergy (fun a => W.value q a - residueLift (W.value d) a) =
      residueEnergy (W.value q) - residueEnergy (W.value d):=by
  rw [Zgp,ZdF hd]
  have hc:=W.compatible d q hd (fun a => star (W.value d a))
  have he:residueMean (fun a:ZMod (q:ℕ) =>
      W.value q a*star (residueLift (W.value d) a)) =
      residueMean (fun a => W.value d a*star (W.value d a)):=hc
  rw [he,Zgo]
  ring
theorem Zgr (W:ResidueProfile) {ε:ℝ} (hε:0 < ε) :
    ∃ d:ℕ+,∀ q:ℕ+,(d:ℕ) ∣ (q:ℕ) →
      residueEnergy (fun a => W.value q a - residueLift (W.value d) a) < ε:=by
  have hn:(Set.range fun q => residueEnergy (W.value q)).Nonempty:=
    Set.range_nonempty _
  obtain ⟨x,hx,hclose⟩:=exists_lt_of_lt_csSup hn
    (sub_lt_self (sSup (Set.range fun q => residueEnergy (W.value q))) hε)
  obtain ⟨d,rfl⟩:=hx
  refine ⟨d,fun q hd => ?_⟩
  rw [W.Zgq hd]
  have hq:=le_csSup W.energy_bounded (Set.mem_range_self q)
  linarith
end ResidueProfile
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
namespace ResidueProfile
noncomputable def mean (W:ResidueProfile):ℂ:=residueMean (W.value 1)
noncomputable def correlation (W:ResidueProfile) (q:ℕ+) (f:ZMod (q:ℕ) → ℂ):ℂ:=
  residueMean (fun a => W.value q a*f a)
theorem mean_eq (W:ResidueProfile) (q:ℕ+):residueMean (W.value q) = W.mean:=by
  have h:=W.compatible 1 q (one_dvd _) (fun _ => 1)
  simpa only [residueLift,mul_one,mean] using h
theorem Zgs (W:ResidueProfile) (d q:ℕ+) (f:ZMod (q:ℕ) → ℂ)
    (hcop:(d:ℕ).Coprime q) :
    W.correlation q f - W.mean*residueMean f =
      residueMean (fun a:ZMod ((d*q:ℕ+):ℕ) =>
        (W.value (d*q) a - residueLift (W.value d) a)*residueLift f a):=by
  have hc:=W.compatible q (d*q) (dvd_mul_left _ _) f
  have hi:=ZeL hcop (W.value d) f
  have he (a:ZMod ((d:ℕ)*(q:ℕ))) :
      (ZMod.chineseRemainder hcop) a = ((a.val:ZMod (d:ℕ)),(a.val:ZMod (q:ℕ))):=by
    calc
      _ = (ZMod.chineseRemainder hcop) (a.val:ZMod ((d:ℕ)*(q:ℕ))):=
        congrArg _ (ZMod.natCast_zmod_val a).symm
      _ = _:=by simp only [map_natCast]; rfl
  simp only [he] at hi
  rw [W.mean_eq d] at hi
  change residueMean (fun a => W.value q a*f a) - W.mean*residueMean f = _
  rw [← hc,← hi]
  simp only [residueMean,residueLift,sub_mul,sum_sub_distrib,sub_div,PNat.mul_coe]
  rfl
theorem preservation (W:ResidueProfile) (Q:ℕ → ℕ+)
    (f:(B:ℕ) → ZMod (Q B:ℕ) → ℂ)
    (hcop : ∀ d:ℕ+,∀ᶠ B:ℕ in atTop,(d:ℕ).Coprime (Q B))
    (hmoment : ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,residueEnergy (f B) ≤ K) :
    Tendsto (fun B => W.correlation (Q B) (f B) - W.mean*residueMean (f B))
      atTop (nhds 0):=by
  obtain ⟨K,hK,hb⟩:=hmoment
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd⟩:=W.Zgr (div_pos (sq_pos_of_pos hε) hK)
  filter_upwards [hcop d,hb] with B hcopB hB
  rw [dist_zero_right,W.Zgs d (Q B) (f B) hcopB]
  have hcs:=ZdG
    (fun a:ZMod ((d*Q B:ℕ+):ℕ) =>
      W.value (d*Q B) a - residueLift (W.value d) a)
    (residueLift (q:=((d*Q B:ℕ+):ℕ)) (f B))
  have hel:residueEnergy (residueLift (q:=((d*Q B:ℕ+):ℕ)) (f B)) =
      residueEnergy (f B):=ZdF (d:=(Q B:ℕ))
        (q:=((d*Q B:ℕ+):ℕ)) (dvd_mul_left _ _) (f B)
  rw [hel] at hcs
  have he:=hd (d*Q B) (dvd_mul_right _ _)
  have hm:=mul_le_mul_of_nonneg_left hB
    (ZfV (fun a => W.value (d*Q B) a - residueLift (W.value d) a))
  have hlt:=mul_lt_mul_of_pos_right he hK
  rw [div_mul_cancel₀ _ (ne_of_gt hK)] at hlt
  nlinarith [norm_nonneg (residueMean (fun a:ZMod ((d*Q B:ℕ+):ℕ) =>
    (W.value (d*Q B) a - residueLift (W.value d) a)*residueLift (f B) a))]
end ResidueProfile
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def Zbf (B:ℕ):ℕ+:=
  ⟨Zar B,Zdy B⟩
noncomputable def ZaZ (B L:ℕ) (τ C:ℝ) (T:ℕ) :
    ZMod (Zbf B:ℕ) → ℂ:=
  fun a => (Zbe B L τ C (ZaA B T) a:ℂ)
theorem Zgt (B L:ℕ) (τ C:ℝ) (T:ℕ) :
    residueEnergy (ZaZ B L τ C T) =
      ZaD B L τ C (ZaA B T) 2:=by
  unfold residueEnergy ZaZ ZaD
    Zbe Zbf
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl
theorem Zgu (B L:ℕ) (τ C:ℝ) (T:ℕ) :
    residueMean (ZaZ B L τ C T) =
      (ZaD B L τ C (ZaA B T) 1:ℂ):=
  ZdE B L τ C (ZaA B T)
def AmplifierMoments:Prop:=
  (∃ d:ℝ,0 < d ∧ ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ →
      ∃ C₀:ℝ,0 ≤ C₀ ∧ ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T:ℕ),C₀ ≤ C →
        0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
        d ≤ ZaD B L τ C (ZaA B T) 1) ∧
  (∀ (L:ℕ) (τ C:ℝ),∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ T:ℕ,0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
        ZaD B L τ C (ZaA B T) 2 ≤ K)
theorem Zgv [hMom:Fact AmplifierMoments]
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput)
    (W:ResidueProfile) (L:ℕ) (τ C:ℝ) (T:ℕ → ℕ)
    (hT : ∀ᶠ B:ℕ in atTop,0 < T B ∧ (T B:ℝ) ≤ Real.exp ((1/10:ℝ)*B)) :
    Tendsto (fun B => W.correlation (Zbf B)
      (ZaZ B L τ C (T B)) - W.mean *
        (ZaD B L τ C (ZaA B (T B)) 1:ℂ))
      atTop (nhds 0):=by
  have hcop (d:ℕ+) : ∀ᶠ B:ℕ in atTop,
      (d:ℕ).Coprime (Zbf B):=by
    filter_upwards [ZfU d d.pos] with B hB
    exact hB.symm
  obtain ⟨K,hK,hb⟩:=hMom.out.2 L τ C
  have hm : ∀ᶠ B:ℕ in atTop,
      residueEnergy (ZaZ B L τ C (T B)) ≤ K:=by
    filter_upwards [hb,hT] with B hB hTB
    rw [Zgt]
    exact hB (T B) hTB.1 hTB.2
  simpa only [Zgu] using
    W.preservation Zbf (fun B => ZaZ B L τ C (T B))
      hcop ⟨K,hK,hm⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def ZaR (H:ℕ → ℕ → ℂ) (N:ℕ)
    (q:ℕ+) (a:ZMod (q:ℕ)):ℂ:=
  (q:ℕ)*((∑ n ∈ range N,if (n:ZMod (q:ℕ)) = a then H N n else 0)/(N:ℂ))
noncomputable def ZbB (H:ℕ → ℕ → ℂ) (N:ℕ)
    {q:ℕ} (f:ZMod q → ℂ):ℂ:=
  (∑ n ∈ range N,H N n*f (n:ZMod q))/(N:ℂ)
theorem Zgw (H:ℕ → ℕ → ℂ) (N:ℕ)
    (q:ℕ+) (f:ZMod (q:ℕ) → ℂ) :
    residueMean (fun a => ZaR H N q a*f a) =
      ZbB H N f:=by
  classical
  have hq:((q:ℕ):ℂ) ≠ 0:=by exact_mod_cast q.ne_zero
  have hs:(∑ a:ZMod (q:ℕ),
      (∑ n ∈ range N,if (n:ZMod (q:ℕ)) = a then H N n else 0)*f a) =
      ∑ n ∈ range N,H N n*f (n:ZMod (q:ℕ)):=by
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    simp only [ite_mul,zero_mul]
    simp
  unfold residueMean ZaR ZbB
  have hf (a:ZMod (q:ℕ)) :
      (((q:ℕ):ℂ)*((∑ n ∈ range N,
        if (n:ZMod (q:ℕ)) = a then H N n else 0)/(N:ℂ)))*f a =
      (((q:ℕ):ℂ)/N)*((∑ n ∈ range N,
        if (n:ZMod (q:ℕ)) = a then H N n else 0)*f a):=by ring
  simp_rw [hf]
  rw [← mul_sum,hs]
  field_simp
theorem Zgx (H:ℕ → ℕ → ℂ) {C:ℝ}
    (hC:0 ≤ C) (hH : ∀ N n,‖H N n‖ ≤ C) (N:ℕ) (q:ℕ+)
    (a:ZMod (q:ℕ)) : ‖ZaR H N q a‖ ≤ (q:ℕ)*C:=by
  classical
  have hs : ‖∑ n ∈ range N,if (n:ZMod (q:ℕ)) = a then H N n else 0‖ ≤ (N:ℝ)*C:=by
    have h:=norm_sum_le_of_le (range N) (fun n _ => show
        ‖if (n:ZMod (q:ℕ)) = a then H N n else 0‖ ≤ C from by
      split_ifs
      · exact hH N n
      · simpa using hC)
    simpa using h
  by_cases hN:N = 0
  · simp [ZaR,hN,mul_nonneg (Nat.cast_nonneg _) hC]
  have hNpos:(0:ℝ) < N:=by exact_mod_cast (Nat.pos_of_ne_zero hN)
  unfold ZaR
  rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hNpos).mpr (by simpa only [mul_comm] using hs)) (Nat.cast_nonneg _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem Zgy (H:ℕ → ℕ → ℂ) {C:ℝ}
    (hH : ∀ N n,‖H N n‖ ≤ C) (N:ℕ) (q:ℕ+) (a:ZMod (q:ℕ)) :
    ‖ZaR H N q a‖ ≤
      (q:ℕ)*C*((∑ n ∈ range N,
        if (n:ZMod (q:ℕ)) = a then (1:ℝ) else 0)/(N:ℝ)):=by
  classical
  have hs:=norm_sum_le_of_le (range N) (fun n _ => show
      ‖if (n:ZMod (q:ℕ)) = a then H N n else 0‖ ≤
        C*(if (n:ZMod (q:ℕ)) = a then 1 else 0) from by
    split_ifs <;> simp_all)
  rw [← mul_sum] at hs
  unfold ZaR
  rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  calc
    _ ≤ (q:ℕ)*((C * ∑ n ∈ range N,
      if (n:ZMod (q:ℕ)) = a then (1:ℝ) else 0)/(N:ℝ)):=by
      gcongr
    _ = _:=by ring
theorem Zgz (H:ℕ → ℕ → ℂ) {C:ℝ}
    (hH : ∀ N n,‖H N n‖ ≤ C) {s:ℕ → ℕ} (hs:StrictMono s)
    {q:ℕ+} {a:ZMod (q:ℕ)} {z:ℂ}
    (hz:Tendsto (fun N => ZaR H (s N) q a) atTop (nhds z)) :
    ‖z‖ ≤ C:=by
  classical
  have hcnt:=Zcl
    (fun b:ZMod (q:ℕ) => if b = a then (1:ℝ) else 0) 1
  simp only [pow_one,sum_ite_eq',mem_univ,ite_true] at hcnt
  have hlim:Tendsto (fun N => ((q:ℕ):ℝ)*C *
      ((∑ n ∈ range (s N),if (n:ZMod (q:ℕ)) = a then (1:ℝ) else 0)/(s N:ℝ)))
      atTop (nhds (((q:ℕ):ℝ)*C*(1/((q:ℕ):ℝ)))):=
    tendsto_const_nhds.mul (hcnt.comp hs.tendsto_atTop)
  have hle:=le_of_tendsto_of_tendsto' hz.norm hlim
    (fun N => Zgy H hH (s N) q a)
  have hq:((q:ℕ):ℝ) ≠ 0:=by exact_mod_cast q.ne_zero
  convert! hle using 1; field_simp
theorem ZcL (H:ℕ → ℕ → ℂ) (s:ℕ → ℕ)
    (V:(q:ℕ+) → ZMod (q:ℕ) → ℂ)
    (hV : ∀ q a,Tendsto (fun N => ZaR H (s N) q a) atTop (nhds (V q a)))
    (q:ℕ+) (f:ZMod (q:ℕ) → ℂ) :
    Tendsto (fun N => ZbB H (s N) f) atTop
      (nhds (residueMean (fun a => V q a*f a))):=by
  have h:=(tendsto_finsetSum univ (fun a _ => (hV q a).mul_const (f a))).div_const
    (((q:ℕ):ℂ))
  change Tendsto (fun N => residueMean (fun a => ZaR H (s N) q a*f a))
    atTop (nhds (residueMean (fun a => V q a*f a))) at h
  simpa only [Zgw] using h
theorem ZgA {d q:ℕ} [NeZero d] [NeZero q] (hd:d ∣ q)
    (f:ZMod d → ℂ) (n:ℕ):residueLift (q:=q) f (n:ZMod q) = f (n:ZMod d):=by
  unfold residueLift
  congr 1
  rw [ZMod.val_natCast,ZMod.natCast_eq_natCast_iff',Nat.mod_mod_of_dvd n hd]
theorem ZgB (H:ℕ → ℕ → ℂ) (s:ℕ → ℕ)
    (V:(q:ℕ+) → ZMod (q:ℕ) → ℂ)
    (hV : ∀ q a,Tendsto (fun N => ZaR H (s N) q a) atTop (nhds (V q a)))
    (d q:ℕ+) (hd:(d:ℕ) ∣ (q:ℕ)) (f:ZMod (d:ℕ) → ℂ) :
    residueMean (fun a => V q a*residueLift f a) = residueMean (fun a => V d a*f a):=by
  have hq:=ZcL H s V hV q (residueLift f)
  have hd':=ZcL H s V hV d f
  have he (N:ℕ):ZbB H (s N) (residueLift (q:=(q:ℕ)) f) =
      ZbB H (s N) f:=by
    unfold ZbB
    simp only [ZgA hd]
  simp only [he] at hq
  exact tendsto_nhds_unique hq hd'
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ZgC {β:ℂ} (hβ:β ≠ 0) {d:ℝ} (hd:0 < d)
    (u:ℕ → ℂ) (m:ℕ → ℝ)
    (hm : ∀ᶠ B:ℕ in atTop,d ≤ m B)
    (he:Tendsto (fun B => u B - β*(m B:ℂ)) atTop (nhds 0)) :
    ∀ᶠ B:ℕ in atTop,d/2 * ‖β‖ ≤ ‖u B‖:=by
  have hpos:0 < d/2 * ‖β‖:=mul_pos (half_pos hd) (norm_pos_iff.mpr hβ)
  have he':=(Metric.tendsto_nhds.mp he) (d/2 * ‖β‖) hpos
  filter_upwards [hm,he'] with B hB heB
  rw [dist_zero_right] at heB
  have hm0:0 ≤ m B:=le_trans hd.le hB
  have ht:=norm_sub_le (u B) (u B - β*(m B:ℂ))
  have hid:u B - (u B - β*(m B:ℂ)) = β*(m B:ℂ):=by ring
  rw [hid,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm0] at ht
  nlinarith [mul_le_mul_of_nonneg_right hB (norm_nonneg β)]
theorem ZgD [hMom:Fact AmplifierMoments]
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput)
    (W:ResidueProfile) (hW:W.mean ≠ 0) :
    ∃ d:ℝ,0 < d ∧ ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ →
      ∃ C₀:ℝ,0 ≤ C₀ ∧ ∀ C:ℝ,C₀ ≤ C → ∀ T:ℕ → ℕ,
        (∀ᶠ B:ℕ in atTop,0 < T B ∧ (T B:ℝ) ≤ Real.exp ((1/10:ℝ)*B)) →
        ∀ᶠ B:ℕ in atTop,d * ‖W.mean‖ ≤
          ‖W.correlation (Zbf B) (ZaZ B L τ C (T B))‖:=by
  obtain ⟨d,hd,hl⟩:=hMom.out.1
  refine ⟨d/2,half_pos hd,?_⟩
  intro L τ hL hτ
  obtain ⟨C₀,hC₀,hb⟩:=hl L τ hL hτ
  refine ⟨C₀,hC₀,?_⟩
  intro C hC T hT
  apply ZgC hW hd
    (fun B => W.correlation (Zbf B) (ZaZ B L τ C (T B)))
    (fun B => ZaD B L τ C (ZaA B (T B)) 1)
  · filter_upwards [hb,hT] with B hB hTB
    exact hB C (T B) hC hTB.1 hTB.2
  · exact Zgv hFord hM W L τ C T hT
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def primeBin (x:ℝ) (J k:ℕ):Finset ℕ:=by
  classical
  exact (Finset.Ioc ⌊x^((k:ℝ)/J)⌋₊ ⌊x^(((k:ℝ)+1)/J)⌋₊).filter Nat.Prime
def binCount (E:Finset ℕ) (n:ℕ):ℕ:=∑ p ∈ E,n.factorization p
theorem binCount_mul (E:Finset ℕ) {m n:ℕ} (hm:m ≠ 0) (hn:n ≠ 0) :
    binCount E (m*n) = binCount E m+binCount E n:=by
  simp [binCount,Nat.factorization_mul hm hn,Finset.sum_add_distrib]
theorem ZgE (E:Finset ℕ) (n:ℕ)
    (h : ∀ p ∈ E,¬p ∣ n):binCount E n = 0:=by
  exact Finset.sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd (h p hp)
section Labels
variable {ι R:Type*} [Fintype ι] [CommMonoidWithZero R]
noncomputable def binLabel (E:ι → Finset ℕ) (z:ι → R):ArithmeticFunction R:=
  ⟨fun n => if n = 0 then 0 else ∏ i,z i^binCount (E i) n,by simp⟩
theorem Zcc {n:ℕ} (hn:n ≠ 0) (E:ι → Finset ℕ) (z:ι → R) :
    binLabel E z n = ∏ i,z i^binCount (E i) n:=by simp [binLabel,hn]
theorem binLabel_mul (E:ι → Finset ℕ) (z:ι → R) (m n:ℕ) :
    binLabel E z (m*n) = binLabel E z m*binLabel E z n:=by
  by_cases hm:m = 0
  · simp [hm]
  by_cases hn:n = 0
  · simp [hn]
  simp only [Zcc (mul_ne_zero hm hn),Zcc hm,
    Zcc hn,binCount_mul _ hm hn,pow_add,Finset.prod_mul_distrib]
theorem ZgF (E:ι → Finset ℕ) (z:ι → R)
    {u:ℕ} (hu:u ≠ 0) (h : ∀ i p,p ∈ E i → ¬p ∣ u) :
    binLabel E z u = 1:=by
  simp only [Zcc hu]
  apply Finset.prod_eq_one
  intro i _
  rw [ZgE _ _ (h i),pow_zero]
theorem ZgG (E:ι → Finset ℕ) (z:ι → R)
    {u:ℕ} (hu:u ≠ 0) (h : ∀ i p,p ∈ E i → ¬p ∣ u) (n:ℕ) :
    binLabel E z (u*n) = binLabel E z n:=by
  rw [binLabel_mul,ZgF E z hu h,one_mul]
end Labels
section Bounds
variable {ι:Type*} [Fintype ι] (E:ι → Finset ℕ)
theorem ZgH (z:ι → ℂ) (hz : ∀ i,‖z i‖ = 1)
    {n:ℕ} (hn:n ≠ 0) : ‖binLabel E z n‖ = 1:=by
  simp [Zcc hn,norm_prod,norm_pow,hz]
theorem Zcp (z:ι → ℂ) (hz : ∀ i,‖z i‖ = 1) (n:ℕ) :
    ‖binLabel E z n‖ ≤ 1:=by
  by_cases hn:n = 0
  · simp [hn]
  exact (ZgH E z hz hn).le
theorem ZcM (z:ι → ℂ) (hz : ∀ i,‖z i‖ = 1)
    (μ:ℂ) (hμ : ‖μ‖ ≤ 1) (n:ℕ) : ‖binLabel E z n - μ‖ ≤ 2:=by
  calc
    _ ≤ ‖binLabel E z n‖ + ‖μ‖:=norm_sub_le _ _
    _ ≤ 1+1:=add_le_add (Zcp E z hz n) hμ
    _ = 2:=by norm_num
end Bounds
theorem ZgI {ι:Type*} (J:ℕ) (hJ:0 < J)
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
theorem ZgJ {ι R:Type*} [Fintype ι] [CommMonoidWithZero R]
    (J:ℕ) (hJ:0 < J) (k:ι → ℕ) (hk : ∀ i,1 ≤ k i)
    (z:ι → R) {u:ℕ} (hu:u ≠ 0) :
    ∀ᶠ x:ℝ in Filter.atTop,∀ n:ℕ,
      binLabel (fun i => primeBin x J (k i)) z (u*n) =
        binLabel (fun i => primeBin x J (k i)) z n:=by
  filter_upwards [ZgI J hJ k hk hu] with x hx n
  exact ZgG _ z hu hx n
section Interpolation
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
end Interpolation
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ZdM {ι:Type*} [Fintype ι]
    (J:ℕ) (hJ:0 < J) (k:ι → ℕ) (hk : ∀ i,1 ≤ k i)
    (z:ι → ℂ) (B:ℕ) :
    ∀ᶠ x:ℝ in atTop,∀ A ∈ (Zaa B).powerset,∀ m:ℕ,
      binLabel (fun i => primeBin x J (k i)) z ((∏ p ∈ A,p)*m) =
        binLabel (fun i => primeBin x J (k i)) z m:=by
  apply (eventually_all_finset (Zaa B).powerset).mpr
  intro A hA
  have ha:0 < ∏ p ∈ A,p:=prod_pos (fun p hp =>
    (Zah B p (mem_powerset.mp hA hp)).pos)
  exact ZgJ J hJ k hk z (ne_of_gt ha)
theorem ZgK {ι:Type*} [Fintype ι]
    (J:ℕ) (hJ:0 < J) (k:ι → ℕ) (hk : ∀ i,1 ≤ k i) (z:ι → ℂ)
    (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ) (H:ℕ → ℕ → ℂ) :
    ∀ᶠ N:ℕ in atTop,
      (∑ n ∈ range N,(star (binLabel (fun i => primeBin (N:ℝ) J (k i)) z n)*H N n) *
        (Zaz B L τ C (fun a c => u c*v a c) n:ℂ))/(N:ℂ) =
      (1/(B:ℂ))*Zbt B L τ C u v
        (binLabel (fun i => primeBin (N:ℝ) J (k i)) z) (H N) N:=by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (ZdM J hJ k hk z B)] with N hN
  rw [Zdx]
  have h:=ZdH B L τ C u v
    (binLabel (fun i => primeBin (N:ℝ) J (k i)) z) (H N) N hN
  rw [mul_div_assoc,h]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def firstFormAtom (B L:ℕ) (τ C:ℝ) (v:ℕ → ℕ → ℝ)
    (J:ℕ → ℂ) (N:ℕ) (D:Finset ℕ) (m:ℕ) (A:Finset ℕ):ℂ:=
  let a:=∏ p ∈ A,p
  let c:=∏ p ∈ D,p
  if a*m < N ∧ c ∣ a*m+1 then
    ((Zaf B L τ C a *
      Zal B L τ C ((a*m+1)/c)*v a c:ℝ):ℂ)*J (a*m)
  else 0
noncomputable def ZbQ (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (J:ℕ → ℂ) (N:ℕ):ℝ:=
  (∑ i ∈ (Zaa B).powerset ×ˢ range N,
    ZaQ B L τ C u i.1 i.2 *
      ∑ A ∈ (Zaa B).powerset,‖firstFormAtom B L τ C v J N i.1 i.2 A‖^2)/(N:ℝ)
noncomputable def firstFormMass (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (φ:ℕ → ℝ) (N:ℕ):ℝ:=
  (Zbt B L τ C u v (fun _ => 1) (fun n => (φ n:ℂ)) N).re
theorem ZgL (B L:ℕ) (τ C:ℝ) (v:ℕ → ℕ → ℝ)
    (J:ℕ → ℂ) (φ:ℕ → ℝ) (N:ℕ) (Q:ℝ)
    (hv : ∀ a c,v a c ∈ Set.Icc (0:ℝ) 1)
    (hJ : ∀ n,‖J n‖^2 ≤ 4*φ n)
    (hcap : ∀ a m,Zaf B L τ C a*Zal B L τ C m ≤ Q)
    (D:Finset ℕ) (m:ℕ) (A:Finset ℕ) :
    ‖firstFormAtom B L τ C v J N D m A‖^2 ≤
      4*Q*(firstFormAtom B L τ C v (fun n => (φ n:ℂ)) N D m A).re:=by
  classical
  unfold firstFormAtom
  dsimp only
  split_ifs with h
  · let a:=∏ p ∈ A,p
    let c:=∏ p ∈ D,p
    let x:=Zaf B L τ C a*Zal B L τ C ((a*m+1)/c)
    have hx:0 ≤ x:=mul_nonneg (Zbl B L τ C _)
      (ZaW B L τ C _)
    have hv0:=(hv a c).1
    have hv1:=(hv a c).2
    have hcoef:x*v a c ≤ Q:=(mul_le_of_le_one_right hx hv1).trans (hcap a ((a*m+1)/c))
    have hz:0 ≤ x*v a c:=mul_nonneg hx hv0
    have hsq:(x*v a c)^2 ≤ Q*(x*v a c):=by nlinarith
    have hh:=mul_le_mul hsq (hJ (a*m)) (sq_nonneg _) (mul_nonneg (le_trans hz hcoef) hz)
    change ‖((x*v a c:ℝ):ℂ)*J (a*m)‖^2 ≤
      4*Q*(((x*v a c:ℝ):ℂ)*(φ (a*m):ℂ)).re
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    nlinarith
  · simp
theorem ZgM (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (J:ℕ → ℂ) (φ:ℕ → ℝ) (N:ℕ) (Q:ℝ)
    (hu : ∀ c,0 ≤ u c) (hv : ∀ a c,v a c ∈ Set.Icc (0:ℝ) 1)
    (hJ : ∀ n,‖J n‖^2 ≤ 4*φ n)
    (hcap : ∀ a m,Zaf B L τ C a*Zal B L τ C m ≤ Q) :
    ZbQ B L τ C u v J N ≤ 4*Q*firstFormMass B L τ C u v φ N:=by
  classical
  have hp (D:Finset ℕ) (m:ℕ) :
      ∑ A ∈ (Zaa B).powerset,‖firstFormAtom B L τ C v J N D m A‖^2 ≤
        4*Q*(ZaY B L τ C v (fun n => (φ n:ℂ)) N D m).re:=by
    unfold ZaY
    rw [Complex.re_sum,mul_sum]
    exact sum_le_sum fun A _ => ZgL B L τ C v J φ N Q hv hJ hcap D m A
  unfold ZbQ firstFormMass Zbt
  simp only [star_one,mul_one]
  simp only [Complex.div_natCast_re,Complex.re_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have h:=mul_le_mul_of_nonneg_left (hp i.1 i.2) (ZcK B L τ C u hu i.1 i.2)
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ZgN {B:ℕ} (hB:0 < B) (L:ℕ) (τ C:ℝ)
    (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ) (φ:ℕ → ℝ) (N:ℕ) :
    firstFormMass B L τ C u v φ N = (B:ℝ) *
      ((∑ n ∈ range N,φ n*Zaz B L τ C (fun a c => u c*v a c) n) /
        (N:ℝ)):=by
  have he:=Zdx B L τ C (fun a c => u c*v a c)
    (fun n => (φ n:ℂ)) N
  have hf:=ZdH B L τ C u v (fun _ => 1) (fun n => (φ n:ℂ)) N
    (fun _ _ _ => rfl)
  simp only [star_one,one_mul] at hf
  have hz:(∑ n ∈ range N,(φ n:ℂ) *
      (Zaz B L τ C (fun a c => u c*v a c) n:ℂ))/(N:ℂ) =
      (1/(B:ℂ))*Zbt B L τ C u v (fun _ => 1) (fun n => (φ n:ℂ)) N:=by
    rw [he,mul_div_assoc,hf]
  have hr:=congrArg Complex.re hz
  simp only [Complex.div_natCast_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_mul,sub_zero,Complex.one_re,Complex.one_im,zero_div,Complex.div_natCast_im] at hr
  change _ = (1/(B:ℝ))*firstFormMass B L τ C u v φ N at hr
  have hB0:(B:ℝ) ≠ 0:=by exact_mod_cast (ne_of_gt hB)
  have hh:=congrArg (fun x:ℝ => (B:ℝ)*x) hr
  have hc:(B:ℝ)*(1/(B:ℝ)*firstFormMass B L τ C u v φ N) =
      firstFormMass B L τ C u v φ N:=by field_simp
  rw [hc] at hh
  exact hh.symm
theorem ZgO (B L:ℕ) (τ C:ℝ) (w:ℕ → ℕ → ℝ) :
    (ZaD B L τ C w 1)^2 ≤ ZaD B L τ C w 2:=by
  have h:=ZdG
    (fun a => (Zbe B L τ C w a:ℂ)) (fun _ => 1)
  have hc:residueEnergy (fun _:ZMod (Zar B) => (1:ℂ)) = 1:=by
    simp [residueEnergy,NeZero.ne (Zar B)]
  have he:residueEnergy (fun a => (Zbe B L τ C w a:ℂ)) =
      ZaD B L τ C w 2:=by
    unfold residueEnergy Zbe ZaD
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simpa only [mul_one,hc,he,ZdE,Complex.norm_real,
    Real.norm_eq_abs,sq_abs] using h
theorem ZgP [hMom:Fact AmplifierMoments]
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) (L:ℕ) (τ C:ℝ) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      ZaD B L τ C (ZaA B T) 1 ≤ K:=by
  obtain ⟨K,hK,hb⟩:=hMom.out.2 L τ C
  refine ⟨K+1,by linarith,?_⟩
  filter_upwards [hb] with B hB
  intro T hT hTs
  have hsq:=ZgO B L τ C (ZaA B T)
  have h:=hB T hT hTs
  nlinarith [sq_nonneg K]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem ZgQ {τ ε:ℝ} (hτ:0 ≤ τ) (hε:0 < ε) :
    ∀ᶠ B:ℕ in atTop,
      Zae B^Zao τ ≤ (B:ℝ)^Zao τ ∧
      Real.log (Zac B)*Zae B^Zao τ ≤
        (B:ℝ)^(Zao τ+ε):=by
  have hh:0 ≤ Zao τ:=by
    have h:=ZcZ hτ
    have hz:Zao 0 = ZbK:=by simp [Zao]
    rw [hz] at h
    exact Zek.le.trans h
  have hlim:Tendsto (fun B:ℕ => 1000*(Real.log B/(B:ℝ)^ε)) atTop (𝓝 0):=by
    simpa only [mul_zero,Function.comp_def] using
      (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop |>.const_mul 1000
  have hloglarge : ∀ᶠ B:ℕ in atTop,1 ≤ Real.log (Zac B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ZcA)).eventually_ge_atTop 1
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    hloglarge,eventually_gt_atTop 1] with B hsmall hlog hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hR0:=(ZbL hB).le
  have hr:Zae B = (B:ℝ)/Real.log (Zac B):=by
    simp [Zae,Zac,Nat.cast_pow,Real.log_pow]
  have hRB:Zae B ≤ B:=by
    rw [hr]
    exact div_le_self hB0.le hlog
  have hpow:=Real.rpow_le_rpow hR0 hRB hh
  refine ⟨hpow,?_⟩
  have hlogsmall:Real.log (Zac B) ≤ (B:ℝ)^ε:=by
    have h:=(div_le_one (Real.rpow_pos_of_pos hB0 ε)).mp
      (show (1000*Real.log B)/(B:ℝ)^ε ≤ 1 by simpa only [mul_div_assoc] using hsmall)
    simpa only [Zac,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] using h
  calc
    _ ≤ (B:ℝ)^ε*(B:ℝ)^Zao τ:=
      mul_le_mul hlogsmall hpow (Real.rpow_nonneg hR0 _) (by positivity)
    _ = _:=by rw [← Real.rpow_add hB0]; congr 1; ring
theorem ZgR {L:ℕ} (hL:1 ≤ L) {τ ε:ℝ}
    (hτ:0 ≤ τ) (hε:0 < ε) :
    ∀ᶠ B:ℕ in atTop,∀ C:ℝ,
      (∀ S:Finset ℕ,ZaV B L τ C S ≤ (B:ℝ)^(Zao τ+ε)) ∧
      (∀ n:ℕ,Zaf B L τ C n ≤ (B:ℝ)^(Zao τ+ε)):=by
  filter_upwards [ZgQ hτ hε,eventually_gt_atTop 1] with B hcap hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  intro C
  constructor
  · intro S
    unfold ZaV
    split_ifs with hreg
    · have hbase:=Zdu hB (hreg.total_lower hL)
      have he:(B:ℝ)^Zao τ ≤ (B:ℝ)^(Zao τ+ε):=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega:1 ≤ B)) (by linarith)
      exact hbase.trans (hcap.1.trans he)
    · positivity
  · intro n
    unfold Zaf
    split_ifs with hreg
    · by_cases hn:n = 0
      · subst n
        simp [Zab,Zbd,Zbo]
        positivity
      · calc
          _ ≤ Real.log (Zac B)*ZaL B (ZaC B n):=
            ZfB hn
          _ ≤ Real.log (Zac B)*Zae B^Zao τ:=
            mul_le_mul_of_nonneg_left (Zdu hB (hreg.total_lower hL))
              (Real.log_natCast_nonneg _)
          _ ≤ _:=hcap.2
    · positivity
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
noncomputable def Zad (B:ℕ):ℕ:=⌊(B:ℝ)^(8/25:ℝ)⌋₊
theorem ZcN : ∀ᶠ B:ℕ in atTop,
    0 < Zad B ∧
      (B:ℝ)^(8/25:ℝ)/2 ≤ Zad B ∧
      (Zad B:ℝ) ≤ (B:ℝ)^(8/25:ℝ):=by
  have hp:=(tendsto_rpow_atTop (by norm_num:(0:ℝ) < 8/25)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [hp.eventually_ge_atTop 2] with B hB
  change 2 ≤ (B:ℝ)^(8/25:ℝ) at hB
  have hl:=Nat.lt_floor_add_one ((B:ℝ)^(8/25:ℝ))
  have hpos:0 < Zad B:=by
    apply Nat.floor_pos.mpr
    linarith
  exact ⟨hpos,by dsimp [Zad]; linarith,
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩
theorem Zcq : ∀ᶠ B:ℕ in atTop,
    0 < Zad B ∧
      (Zad B:ℝ) ≤ Real.exp ((1/10:ℝ)*B):=by
  have hlim:=((isLittleO_rpow_exp_pos_mul_atTop (8/25:ℝ)
    (by norm_num:(0:ℝ) < 1/10)).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  filter_upwards [ZcN,
    hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1))] with B hB he
  refine ⟨hB.1,hB.2.2.trans ?_⟩
  exact (div_le_one (Real.exp_pos _)).mp he
theorem ZgS {r:ℝ} (hr:r < 8/25) :
    Tendsto (fun B:ℕ => (B:ℝ)^r/Zad B) atTop (nhds 0):=by
  have hp:=(Zda hr).comp tendsto_natCast_atTop_atTop
  have hu : ∀ᶠ B:ℕ in atTop,
      (B:ℝ)^r/Zad B ≤ 2*((B:ℝ)^r/(B:ℝ)^(8/25:ℝ)):=by
    filter_upwards [ZcN,eventually_gt_atTop 0] with B hB hB0
    have hpow:0 < (B:ℝ)^(8/25:ℝ):=Real.rpow_pos_of_pos (by exact_mod_cast hB0) _
    have hT:(0:ℝ) < Zad B:=by exact_mod_cast hB.1
    apply (div_le_iff₀ hT).mpr
    have hnon:=Real.rpow_nonneg (Nat.cast_nonneg B) r
    calc
      _ = 2*((B:ℝ)^r/(B:ℝ)^(8/25:ℝ))*((B:ℝ)^(8/25:ℝ)/2):=by
        field_simp
      _ ≤ _:=mul_le_mul_of_nonneg_left hB.2.1 (by positivity)
  apply squeeze_zero' (Eventually.of_forall fun B => div_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)) hu
  simpa using hp.const_mul 2
theorem ZgT {L:ℕ} (hL:1 ≤ L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ ≤ samplingTau) :
    ∃ Q:ℕ → ℝ,
      Tendsto (fun B => Q B/Zad B) atTop (nhds 0) ∧
      ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (a:ℕ) (S:Finset ℕ),
        Zaf B L τ C a*ZaV B L τ C S ≤ Q B:=by
  let ε:ℝ:=((8/25:ℝ) - 2*Zao τ)/4
  have hm:=(Zem hτsmall).1
  have hε:0 < ε:=by dsimp [ε]; linarith
  have hr:2*(Zao τ+ε) < 8/25:=by dsimp [ε]; linarith
  refine ⟨fun B => (B:ℝ)^(2*(Zao τ+ε)),ZgS hr,?_⟩
  filter_upwards [ZgR hL hτ hε,eventually_gt_atTop 0] with B hB hB0
  intro C a S
  have hab:Zaf B L τ C a*ZaV B L τ C S ≤
      (B:ℝ)^(Zao τ+ε)*(B:ℝ)^(Zao τ+ε):=
    mul_le_mul ((hB C).2 a) ((hB C).1 S) (ZaW B L τ C S)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hBpos:(0:ℝ) < B:=by exact_mod_cast hB0
  rw [← Real.rpow_add hBpos] at hab
  convert! hab using 1
  congr 1
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def Zax (B c:ℕ):ℝ:=
  ZaX (Real.log c/B)
noncomputable def Zai (T a c:ℕ):ℝ:=
  ZaX ((a:ℝ)/((T:ℝ)*c))
theorem ZgU {B:ℕ} (hB:0 < B) (L:ℕ) (τ C:ℝ)
    (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ) (J:ℕ → ℂ) (N:ℕ) (Q:ℝ)
    (hu : ∀ c,0 ≤ u c) (hv : ∀ a c,v a c ∈ Set.Icc (0:ℝ) 1)
    (hJ : ∀ n,‖J n‖ ≤ 2)
    (hcap : ∀ a m,Zaf B L τ C a*Zal B L τ C m ≤ Q) :
    ZbQ B L τ C u v J N ≤ 4*Q*(B:ℝ)*
      ((∑ n ∈ range N,Zaz B L τ C (fun a c => u c*v a c) n)/(N:ℝ)):=by
  have h:=ZgM B L τ C u v J (fun _ => 1) N Q hu hv
    (fun n => by nlinarith [norm_nonneg (J n),hJ n]) hcap
  rw [ZgN hB] at h
  simpa only [one_mul,mul_assoc] using h
theorem ZgV [hMom:Fact AmplifierMoments]
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput)
    {L:ℕ} (hL:1 ≤ L) {τ:ℝ} (hτ:0 ≤ τ) (hτsmall:τ ≤ samplingTau)
    (C:ℝ) (J:ℕ → ℕ → ℂ) (hJ : ∀ N n,‖J N n‖ ≤ 2) :
    ∀ ε:ℝ,0 < ε → ∀ᶠ B:ℕ in atTop,∀ᶠ N:ℕ in atTop,
      ZbQ B L τ C (Zax B)
        (Zai (Zad B)) (J N) N /
        ((B:ℝ)*Zad B) ≤ ε:=by
  obtain ⟨Q,hQlim,hQbound⟩:=ZgT hL hτ hτsmall
  obtain ⟨K,hK,hKbound⟩:=ZgP hFord hM L τ C
  intro ε hε
  have hlim:=hQlim.const_mul (4*(K+1))
  simp only [mul_zero] at hlim
  have hsmall:=hlim.eventually (eventually_le_nhds hε)
  filter_upwards [hQbound,hKbound,Zcq,hsmall,eventually_gt_atTop 0]
    with B hcap hmoment hT hsmallB hB
  have hBT:(0:ℝ) < (B:ℝ)*Zad B:=
    mul_pos (by exact_mod_cast hB) (by exact_mod_cast hT.1)
  have hm:=hmoment (Zad B) hT.1 hT.2
  have hmean:=ZfT B L τ C
    (ZaA B (Zad B)) 1
  have havg : ∀ᶠ N:ℕ in atTop,
      (∑ n ∈ range N,Zaz B L τ C
        (ZaA B (Zad B)) n)/(N:ℝ) ≤ K+1:=by
    simpa only [pow_one] using hmean.eventually
      (eventually_le_nhds (lt_of_le_of_lt hm (by linarith)))
  filter_upwards [havg] with N havgN
  have hQ0:0 ≤ Q B:=(mul_nonneg (Zbl B L τ C 0)
    (ZaW B L τ C ∅)).trans (hcap C 0 ∅)
  have hd:=ZgU hB L τ C
    (Zax B) (Zai (Zad B))
    (J N) N (Q B) (fun c => (Zbz _).1)
    (fun a c => Zbz _) (hJ N)
    (fun a m => hcap C a (ZaC B m))
  have hratio:0 ≤ Q B/(Zad B:ℝ):=div_nonneg hQ0 (Nat.cast_nonneg _)
  have hquot:=div_le_div_of_nonneg_right hd hBT.le
  have he (A:ℝ):(4*Q B*(B:ℝ)*A)/((B:ℝ)*Zad B) =
      4*(Q B/(Zad B:ℝ))*A:=by
    have hb0:(B:ℝ) ≠ 0:=by exact_mod_cast (ne_of_gt hB)
    have ht0:(Zad B:ℝ) ≠ 0:=by exact_mod_cast (ne_of_gt hT.1)
    field_simp
  rw [he] at hquot
  have heq:(fun a c => Zax B c *
      Zai (Zad B) a c) =
      ZaA B (Zad B):=rfl
  rw [heq] at hquot
  calc
    _ ≤ _:=hquot
    _ ≤ 4*(Q B/(Zad B:ℝ))*(K+1):=
      mul_le_mul_of_nonneg_left havgN (mul_nonneg (by norm_num) hratio)
    _ ≤ ε:=by nlinarith [hsmallB]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ZgW (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (J:ℕ → ℂ) (N:ℕ) (hu : ∀ c,0 ≤ u c) :
    0 ≤ Zbu B L τ C u v J N:=by
  apply div_nonneg _ (Nat.cast_nonneg N)
  exact sum_nonneg (fun i _ => mul_nonneg (ZcK B L τ C u hu i.1 i.2)
    (sq_nonneg _))
theorem ZgX {B T δ E V r:ℝ} (hB:0 < B) (hT:0 < T)
    (hδ:0 ≤ δ) (hE:0 ≤ E) (hr:B*δ ≤ r) (hr0:0 ≤ r)
    (hC:r^2 ≤ V*E) (hV:V ≤ 2*B/T):δ^2/2 ≤ E/(B*T):=by
  have hs:(B*δ)^2 ≤ r^2:=(sq_le_sq₀ (mul_nonneg hB.le hδ) hr0).mpr hr
  have he:=hs.trans (hC.trans (mul_le_mul_of_nonneg_right hV hE))
  have het:=mul_le_mul_of_nonneg_right he hT.le
  have hid:(2*B/T*E)*T = B*(2*E):=by field_simp
  rw [hid] at het
  apply (div_le_div_iff₀ (by norm_num:(0:ℝ) < 2) (mul_pos hB hT)).mpr
  apply (mul_le_mul_iff_right₀ hB).mp
  nlinarith only [het]
theorem ZgY {B T:ℕ} (hB:0 < B) (hT:0 < T)
    (L:ℕ) (τ C:ℝ) (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ)
    (g J:ℕ → ℂ) (N:ℕ) {δ:ℝ} (hδ:0 ≤ δ)
    (hu : ∀ c,0 ≤ u c) (hg : ∀ m,‖g m‖ ≤ 1)
    (hv : ∀ a c,v a c ≠ 0 → T*c ≤ a)
    (hfirst:(B:ℝ)*δ ≤ ‖Zbt B L τ C u v g J N‖)
    (hvol:ZbP B L τ C u T N ≤ 2*(B:ℝ)/(T:ℝ)) :
    δ^2/2 ≤ Zbu B L τ C u v J N/((B:ℝ)*T):=by
  exact ZgX (by exact_mod_cast hB) (by exact_mod_cast hT) hδ
    (ZgW B L τ C u v J N hu) hfirst (norm_nonneg _)
    (ZfZ B L τ C u v g J T N hu hg hv) hvol
theorem ZgZ {f:ℕ → ℂ} {w:ℂ} {δ:ℝ}
    (hδ:0 < δ) (hw:2*δ ≤ ‖w‖) (hf:Tendsto f atTop (nhds w)) :
    ∀ᶠ n:ℕ in atTop,δ ≤ ‖f n‖:=by
  exact hf.norm.eventually (eventually_ge_nhds (by linarith))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def Zav {ι:Type*} [Fintype ι]
    (J:ℕ) (k:ι → ℕ) (z:ι → ℂ) (N n:ℕ):ℂ:=
  binLabel (fun i => primeBin (N:ℝ) J (k i)) z n
theorem Zha {ι:Type*} [Fintype ι]
    (J:ℕ) (hJ:0 < J) (k:ι → ℕ) (hk : ∀ i,1 ≤ k i)
    (z:ι → ℂ) (hz : ∀ i,‖z i‖ = 1)
    (H:ℕ → ℕ → ℂ) (s:ℕ → ℕ) (hs:StrictMono s)
    {B T:ℕ} (hB:1 < B) (hT:0 < T) (L:ℕ) (τ C:ℝ)
    {δ:ℝ} (hδ:0 < δ) {w:ℂ} (hw:2*δ ≤ ‖w‖)
    (hl:Tendsto (fun N => (∑ n ∈ range (s N),
      (star (Zav J k z (s N) n)*H (s N) n) *
        (Zaz B L τ C (ZaA B T) n:ℂ)) /
        (s N:ℂ)) atTop (nhds w)) :
    ∀ᶠ N:ℕ in atTop,δ^2/2 ≤
      Zbu B L τ C (Zax B)
        (Zai T) (H (s N)) (s N)/((B:ℝ)*T):=by
  have hv:=Zgn hB L τ C (Zax B) hT
    (fun c => Zbz _)
  have hf:=ZgK J hJ k hk z B L τ C
    (Zax B) (Zai T) H
  filter_upwards [ZgZ hδ hw hl,hs.tendsto_atTop.eventually hv,
    hs.tendsto_atTop.eventually hf] with N hlow hvol hform
  apply ZgY (Nat.zero_lt_of_lt hB) hT L τ C
    (Zax B) (Zai T)
    (Zav J k z (s N)) (H (s N)) (s N) hδ.le
    (fun c => (Zbz _).1)
    (fun m => Zcp _ z hz m)
    (fun a c h => Zga T a c h) _ hvol
  change δ ≤ ‖(∑ n ∈ range (s N),
    (star (binLabel (fun i => primeBin (s N:ℝ) J (k i)) z n)*H (s N) n) *
      (Zaz B L τ C
        (fun a c => Zax B c*Zai T a c) n:ℂ)) /
        (s N:ℂ)‖ at hlow
  rw [hform,norm_mul,norm_div,norm_one,Complex.norm_natCast,
    one_div_mul_eq_div] at hlow
  have hBr:(0:ℝ) < B:=by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hgfun:Zav J k z (s N) =
      (binLabel (fun i => primeBin (s N:ℝ) J (k i)) z:ℕ → ℂ):=by
    funext n
    rfl
  rw [hgfun]
  simpa only [mul_comm] using (le_div_iff₀ hBr).mp hlow
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ZdN (z:ℂ) : ‖z‖^2 = (star z*z).re:=by
  rw [Complex.sq_norm]
  change Complex.normSq z = ((starRingEnd ℂ) z*z).re
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.normSq_apply]
  ring
theorem Zhb {ι:Type*} (s:Finset ι) (f:ι → ℂ) :
    ‖∑ a ∈ s,f a‖^2 = ∑ a ∈ s,∑ b ∈ s,(star (f a)*f b).re:=by
  rw [ZdN,star_sum,sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum,Complex.re_sum]
theorem Zhc {ι:Type*} [DecidableEq ι] (s:Finset ι) (f:ι → ℂ) :
    ‖∑ a ∈ s,f a‖^2 = (∑ a ∈ s,‖f a‖^2) +
      ∑ a ∈ s,∑ b ∈ s,if a = b then 0 else (star (f a)*f b).re:=by
  rw [Zhb,← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  rw [ZdN]
  have hdiag:(star (f a)*f a).re =
      ∑ b ∈ s,if a = b then (star (f a)*f b).re else 0:=by simp [ha]
  rw [hdiag,← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  split_ifs <;> simp_all
open Classical in
noncomputable def ZbC (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (J:ℕ → ℂ) (N:ℕ):ℝ:=
  (∑ i ∈ (Zaa B).powerset ×ˢ range N,
    ZaQ B L τ C u i.1 i.2 *
      ∑ A ∈ (Zaa B).powerset,∑ D ∈ (Zaa B).powerset,
        if A = D then 0 else
          (star (firstFormAtom B L τ C v J N i.1 i.2 A) *
            firstFormAtom B L τ C v J N i.1 i.2 D).re)/(N:ℝ)
theorem Zhd (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (J:ℕ → ℂ) (N:ℕ) :
    Zbu B L τ C u v J N = ZbQ B L τ C u v J N +
      ZbC B L τ C u v J N:=by
  classical
  unfold Zbu ZbQ ZbC
  rw [← add_div,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← mul_add]
  congr 1
  exact Zhc (Zaa B).powerset
    (firstFormAtom B L τ C v J N i.1 i.2)
theorem Zhe [hMom:Fact AmplifierMoments]
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput)
    {L:ℕ} (hL:1 ≤ L) {τ:ℝ} (hτ:0 ≤ τ) (hτsmall:τ ≤ samplingTau)
    (C:ℝ) (J:ℕ → ℕ → ℂ) (hJ : ∀ N n,‖J N n‖ ≤ 2)
    (s:ℕ → ℕ) (hs:StrictMono s) {e:ℝ} (he:0 < e)
    (henergy : ∀ᶠ B:ℕ in atTop,∀ᶠ N:ℕ in atTop,
      e ≤ Zbu B L τ C (Zax B)
        (Zai (Zad B)) (J (s N)) (s N) /
          ((B:ℝ)*Zad B)) :
    ∀ᶠ B:ℕ in atTop,∀ᶠ N:ℕ in atTop,
      e/2 ≤ ZbC B L τ C (Zax B)
        (Zai (Zad B)) (J (s N)) (s N) /
          ((B:ℝ)*Zad B):=by
  have hd:=ZgV hFord hM hL hτ hτsmall C J hJ (e/2) (half_pos he)
  filter_upwards [henergy,hd] with B hE hD
  filter_upwards [hE,hs.tendsto_atTop.eventually hD] with N hEN hDN
  rw [Zhd,add_div] at hEN
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
theorem Zhf {a b c j m z:ℤ}
    (hcoeff:a - b = j*c) (hquot:c*z = a*m+1) :
    c*(z - j*m) = b*m+1 ∧
      b*z+j = a*(z - j*m):=by
  constructor
  · linear_combination hquot+m*hcoeff
  · linear_combination -z*hcoeff - j*hquot
theorem Zhg {a b c j z:ℤ}
    (hcoeff:a - b = j*c) (hcop:IsCoprime a j) :
    (∃ m:ℤ,c*z = a*m+1) ↔ a ∣ b*z+j:=by
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨z - j*m,(Zhf hcoeff hm).2⟩
  · rintro ⟨k,hk⟩
    have hdiv:a ∣ j*(c*z - 1):=by
      refine ⟨z - k,?_⟩
      linear_combination -z*hcoeff - hk
    obtain ⟨m,hm⟩:=hcop.dvd_of_dvd_mul_left hdiv
    exact ⟨m,by linarith⟩
theorem Zhh {a b c m:ℤ}
    (ha:c ∣ a*m+1) (hb:c ∣ b*m+1):c ∣ a - b:=by
  have hm:IsCoprime c m:=by
    obtain ⟨z,hz⟩:=ha
    refine ⟨z,-a,?_⟩
    linear_combination -hz
  apply hm.dvd_of_dvd_mul_right
  convert! dvd_sub ha hb using 1
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ZcO {a c m:ℕ} (h:c ∣ a*m+1) :
    a.Coprime c ∧ m.Coprime c:=by
  have ha:a.Coprime (a*m+1):=
    (Nat.coprime_mul_left_add_right a 1 m).mpr (Nat.coprime_one_right a)
  have hm:m.Coprime (a*m+1):=
    (Nat.coprime_mul_right_add_right m 1 a).mpr (Nat.coprime_one_right m)
  exact ⟨ha.coprime_dvd_right h,hm.coprime_dvd_right h⟩
theorem ZdO {T a c:ℕ}
    (h:Zai T a c ≠ 0) :
    T*c < a ∧ a < 2*(T*c):=by
  have hs:=Zcm h
  have hd:T*c ≠ 0:=by
    intro he
    have hz:(T:ℝ)*(c:ℝ) = 0:=by exact_mod_cast he
    simp only [Zai,hz,div_zero] at h
    exact h (ZcJ (Or.inl (by norm_num)))
  have hp:(0:ℝ) < (T:ℝ)*c:=by exact_mod_cast Nat.pos_of_ne_zero hd
  constructor
  · have hl:(T:ℝ)*c < a:=by simpa only [one_mul] using (lt_div_iff₀ hp).mp hs.1
    exact_mod_cast hl
  · exact_mod_cast (div_lt_iff₀ hp).mp hs.2
theorem Zhi {T a b c m:ℕ}
    (ha:c ∣ a*m+1) (hb:c ∣ b*m+1) (hab:a ≠ b)
    (hwa:T*c < a ∧ a < 2*(T*c)) (hwb:T*c < b ∧ b < 2*(T*c)) :
    ∃ j:ℤ,j ≠ 0 ∧ (a:ℤ)-b = j*c ∧ j.natAbs < T:=by
  have hc:0 < c:=by nlinarith [hwa.1,hwa.2]
  have hdiv:(c:ℤ) ∣ (a:ℤ)-b:=Zhh (m:=(m:ℤ))
    (by exact_mod_cast ha) (by exact_mod_cast hb)
  obtain ⟨j,hj⟩:=hdiv
  have he:(a:ℤ)-b = j*c:=by simpa only [mul_comm] using hj
  have hj0:j ≠ 0:=by
    intro hzero
    rw [hzero,zero_mul,sub_eq_zero] at he
    exact hab (by exact_mod_cast he)
  have hbnd : |(a:ℤ)-b| < (T:ℤ)*c:=by
    apply abs_lt.mpr
    constructor <;> omega
  rw [he,abs_mul,abs_of_nonneg (by positivity:(0:ℤ) ≤ c)] at hbnd
  have hjs : |j| < (T:ℤ):=(mul_lt_mul_iff_left₀ (by exact_mod_cast hc:(0:ℤ) < c)).mp
    (by simpa only [mul_comm] using hbnd)
  refine ⟨j,hj0,he,?_⟩
  rw [← Int.natCast_natAbs] at hjs
  exact_mod_cast hjs
theorem ZdP {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ Zaa B) {d:ℕ} (hd:0 < d)
    (hdsmall:d ≤ Zac B):(∏ p ∈ A,p).Coprime d:=by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpd
  have hpos:(∏ p ∈ A,p) ≠ 0:=prod_ne_zero_iff.mpr
    (fun q hq => (Zah B q (hA hq)).ne_zero)
  have hpA:=hp.mem_primeFactors hpa hpos
  rw [Nat.primeFactors_prod (fun q hq => Zah B q (hA hq))] at hpA
  have hpP:=hA hpA
  have hpgt:Zac B < p:=by
    exact_mod_cast (mem_filter.mp hpP).2
  exact (not_lt_of_ge ((Nat.le_of_dvd hd hpd).trans hdsmall)) hpgt
theorem ZdQ {a b c:ℕ} {j:ℤ}
    (hac:a.Coprime c) (haj:a.Coprime j.natAbs)
    (he:(a:ℤ)-b = j*c):a.Coprime b:=by
  apply Nat.coprime_of_dvd'
  intro p hp hpa hpb
  have hpjc:(p:ℤ) ∣ j*c:=by
    rw [← he]
    exact dvd_sub (by exact_mod_cast hpa) (by exact_mod_cast hpb)
  have hpjc' : p ∣ j.natAbs*c:=by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using Int.natCast_dvd.mp hpjc
  have hpj:p ∣ j.natAbs:=(hac.coprime_dvd_left hpa).dvd_mul_right.mp hpjc'
  exact Nat.dvd_one.mpr (Nat.eq_one_of_dvd_coprimes haj hpa hpj)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ZdR (B L T:ℕ) (τ C:ℝ) (J:ℕ → ℂ)
    (N:ℕ) (D A:Finset ℕ) (m:ℕ)
    (h:firstFormAtom B L τ C (Zai T) J N D m A ≠ 0) :
    (∏ p ∈ A,p)*m < N ∧ (∏ p ∈ D,p) ∣ (∏ p ∈ A,p)*m+1 ∧
      T*(∏ p ∈ D,p) < (∏ p ∈ A,p) ∧
      (∏ p ∈ A,p) < 2*(T*(∏ p ∈ D,p)):=by
  classical
  unfold firstFormAtom at h
  dsimp only at h
  split_ifs at h with hc
  · have hw:Zai T (∏ p ∈ A,p) (∏ p ∈ D,p) ≠ 0:=by
      intro he
      simp only [he,mul_zero,Complex.ofReal_zero,zero_mul,ne_eq,not_true_eq_false] at h
    exact ⟨hc.1,hc.2,ZdO hw⟩
  · exact False.elim (h rfl)
theorem Zhj {B L T:ℕ} (τ C:ℝ) (J:ℕ → ℂ)
    (N:ℕ) {D A E:Finset ℕ} (_hD:D ⊆ Zaa B)
    (hA:A ⊆ Zaa B) (hE:E ⊆ Zaa B) (hAE:A ≠ E)
    (hT:T ≤ Zac B) (m:ℕ)
    (ha:firstFormAtom B L τ C (Zai T) J N D m A ≠ 0)
    (hb:firstFormAtom B L τ C (Zai T) J N D m E ≠ 0) :
    ∃ j:ℤ,j ≠ 0 ∧ j.natAbs < T ∧
      ((∏ p ∈ A,p:ℕ):ℤ) - (∏ p ∈ E,p:ℕ) = j*(∏ p ∈ D,p:ℕ) ∧
      (∏ p ∈ A,p).Coprime (∏ p ∈ E,p) ∧
      (∏ p ∈ A,p).Coprime (∏ p ∈ D,p) ∧
      (∏ p ∈ E,p).Coprime (∏ p ∈ D,p) ∧
      (∏ p ∈ A,p).Coprime j.natAbs ∧ (∏ p ∈ E,p).Coprime j.natAbs:=by
  obtain ⟨haN,hac,hwa⟩:=ZdR B L T τ C J N D A m ha
  obtain ⟨hbN,hbc,hwb⟩:=ZdR B L T τ C J N D E m hb
  have hab:(∏ p ∈ A,p) ≠ ∏ p ∈ E,p:=
    fun he => hAE (ZbY (Zah B) hA hE he)
  obtain ⟨j,hj0,hj,hjs⟩:=Zhi hac hbc hab hwa hwb
  have haj:=ZdP hA (Int.natAbs_pos.mpr hj0) (hjs.le.trans hT)
  have hbj:=ZdP hE (Int.natAbs_pos.mpr hj0) (hjs.le.trans hT)
  have hac':=(ZcO hac).1
  have hbc':=(ZcO hbc).1
  exact ⟨j,hj0,hjs,hj,ZdQ hac' haj hj,hac',hbc',haj,hbj⟩
theorem ZdS : ∀ᶠ B:ℕ in atTop,
    Zad B ≤ Zac B:=by
  filter_upwards [ZcN,eventually_ge_atTop 1] with B hT hB
  have hBr:(1:ℝ) ≤ B:=by exact_mod_cast hB
  have hpow:(B:ℝ)^(8/25:ℝ) ≤ B:=by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hBr (by norm_num:(8/25:ℝ) ≤ 1)
  have hTB:Zad B ≤ B:=by exact_mod_cast hT.2.2.trans hpow
  have hbpow:B ≤ B^(1000:ℕ):=le_self_pow₀ hB (by decide:(1000:ℕ) ≠ 0)
  exact hTB.trans hbpow
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem Zcr {a b c m:ℕ} {j:ℤ}
    (hc:0 < c) (ha:c ∣ a*m+1) (hb:c ∣ b*m+1)
    (he:(a:ℤ)-b = j*c) :
    ((b*((a*m+1)/c):ℕ):ℤ)+j = ((a*((b*m+1)/c):ℕ):ℤ):=by
  have hqa:(c:ℤ)*((a*m+1)/c:ℕ) = (a:ℤ)*m+1:=by
    exact_mod_cast Nat.mul_div_cancel' ha
  have hqb:(c:ℤ)*((b*m+1)/c:ℕ) = (b:ℤ)*m+1:=by
    exact_mod_cast Nat.mul_div_cancel' hb
  change (b:ℤ)*(((a*m+1)/c:ℕ):ℤ)+j =
    (a:ℤ)*(((b*m+1)/c:ℕ):ℤ)
  apply mul_left_cancel₀ (show (c:ℤ) ≠ 0 by exact_mod_cast (ne_of_gt hc))
  linear_combination (b:ℤ)*hqa - (a:ℤ)*hqb - he
theorem Zhk {a b c n:ℕ} {j:ℤ}
    (ha:0 < a) (hc:0 < c) (hn:0 < n) (hb:b ∣ n)
    (he:(a:ℤ)-b = j*c) (hcop:a.Coprime j.natAbs)
    (hdiv:(a:ℤ) ∣ (n:ℤ)+j) :
    ∃! m:ℕ,c*(n/b) = a*m+1:=by
  have hb0:0 < b:=Nat.pos_of_dvd_of_pos hb hn
  have hnb:b*(n/b) = n:=Nat.mul_div_cancel' hb
  have hcop' : IsCoprime (a:ℤ) j:=by
    have h:=hcop.isCoprime
    exact h.of_isCoprime_of_dvd_right Int.dvd_natAbs_self
  have hd' : (a:ℤ) ∣ (b:ℤ)*((n/b:ℕ):ℤ)+j:=by
    have hid:(b:ℤ)*((n/b:ℕ):ℤ) = n:=by exact_mod_cast hnb
    rwa [hid]
  obtain ⟨m,hm⟩:=(Zhg he hcop').mpr hd'
  have hnq:0 < n/b:=Nat.div_pos (Nat.le_of_dvd hn hb) hb0
  have hmul:0 ≤ (a:ℤ)*m:=by
    have hcz:(1:ℤ) ≤ (c:ℤ)*((n/b:ℕ):ℤ):=by
      exact_mod_cast Nat.mul_pos hc hnq
    linarith
  have hm0:0 ≤ m:=nonneg_of_mul_nonneg_right hmul (by exact_mod_cast ha)
  refine ⟨m.toNat,?_,?_⟩
  · have heq:(c:ℤ)*((n/b:ℕ):ℤ) = (a:ℤ)*(m.toNat:ℤ)+1:=by
      simpa only [Int.toNat_of_nonneg hm0] using hm
    exact_mod_cast heq
  · intro m' hm'
    apply Nat.eq_of_mul_eq_mul_left ha
    have hmnat:c*(n/b) = a*m.toNat+1:=by
      have heq:(c:ℤ)*((n/b:ℕ):ℤ) = (a:ℤ)*(m.toNat:ℤ)+1:=by
        simpa only [Int.toNat_of_nonneg hm0] using hm
      exact_mod_cast heq
    omega
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def Zaj (a b c n:ℕ):ℕ:=(c*(n/b)-1)/a
noncomputable def ZbR (a b c N:ℕ):Finset ℕ:=
  (range N).filter (fun m => a*m < N ∧ b*m < N ∧ c ∣ a*m+1 ∧ c ∣ b*m+1)
noncomputable def ZaG (a b c N:ℕ) (j:ℤ):Finset ℕ:=
  (Icc 1 (b*N)).filter (fun n => b ∣ n ∧ (a:ℤ) ∣ (n:ℤ)+j ∧
    a*Zaj a b c n < N ∧ b*Zaj a b c n < N)
theorem ZdT {a b c n m:ℕ} (ha:0 < a)
    (h:c*(n/b) = a*m+1):Zaj a b c n = m:=by
  unfold Zaj
  rw [h,Nat.add_sub_cancel,Nat.mul_div_cancel_left m ha]
theorem Zcs {a b c N:ℕ} {j:ℤ}
    (ha:0 < a) (hb:0 < b) (hc:0 < c)
    (he:(a:ℤ)-b = j*c) {m:ℕ} (hm:m ∈ ZbR a b c N) :
    b*((a*m+1)/c) ∈ ZaG a b c N j ∧
      Zaj a b c (b*((a*m+1)/c)) = m:=by
  classical
  obtain ⟨_,ham,hbm,hca,hcb⟩:=mem_filter.mp hm
  let z:=(a*m+1)/c
  have hcz:c*z = a*m+1:=Nat.mul_div_cancel' hca
  have hz:0 < z:=by nlinarith
  have hdiv:b ∣ b*z:=dvd_mul_right b z
  have hnb:(b*z)/b = z:=Nat.mul_div_cancel_left z hb
  have hinv:Zaj a b c (b*z) = m:=
    ZdT ha (by rw [hnb]; exact hcz)
  refine ⟨?_,hinv⟩
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hb hz,?_⟩,hdiv,?_,?_,?_⟩
  · have hzN:z ≤ N:=(Nat.div_le_self _ _).trans (by omega)
    exact Nat.mul_le_mul_left b hzN
  · have hends:=Zcr hc hca hcb he
    rw [hends]
    exact_mod_cast (dvd_mul_right a ((b*m+1)/c))
  · change a*Zaj a b c (b*z) < N
    rwa [hinv]
  · change b*Zaj a b c (b*z) < N
    rwa [hinv]
theorem ZbS {a b c N:ℕ} {j:ℤ}
    (ha:0 < a) (hc:0 < c) (he:(a:ℤ)-b = j*c)
    (hcop:a.Coprime j.natAbs) {n:ℕ} (hn:n ∈ ZaG a b c N j) :
    Zaj a b c n ∈ ZbR a b c N ∧
      b*((a*Zaj a b c n+1)/c) = n:=by
  classical
  obtain ⟨hnrange,hbn,hd,ham,hbm⟩:=mem_filter.mp hn
  have hn0:0 < n:=(mem_Icc.mp hnrange).1
  obtain ⟨m,hm,_⟩:=Zhk ha hc hn0 hbn he hcop hd
  have hinv:Zaj a b c n = m:=ZdT ha hm
  have hca:c ∣ a*m+1:=by rw [← hm]; exact dvd_mul_right c (n/b)
  have hcb:c ∣ b*m+1:=by
    have hdiff:(c:ℤ) ∣ (a:ℤ)-b:=⟨j,by simpa only [mul_comm] using he⟩
    have hx:(c:ℤ) ∣ (a:ℤ)*m+1:=by exact_mod_cast hca
    have hy:=dvd_sub hx (dvd_mul_of_dvd_left hdiff (m:ℤ))
    have hz:(a:ℤ)*m+1-((a:ℤ)-b)*m = (b:ℤ)*m+1:=by ring
    rw [hz] at hy
    exact_mod_cast hy
  have hmN:m < N:=by
    rw [hinv] at ham
    exact (Nat.le_mul_of_pos_left m ha).trans_lt ham
  rw [hinv]
  refine ⟨mem_filter.mpr ⟨mem_range.mpr hmN,?_,?_,?_,?_⟩,?_⟩
  · simpa only [hinv] using ham
  · simpa only [hinv] using hbm
  · simpa only [hinv] using hca
  · simpa only [hinv] using hcb
  · rw [← hm,Nat.mul_div_cancel_left _ hc]
    exact Nat.mul_div_cancel' hbn
theorem Zhl {M:Type*} [AddCommMonoid M]
    {a b c:ℕ} (ha:0 < a) (hb:0 < b) (hc:0 < c)
    {j:ℤ} (he:(a:ℤ)-b = j*c) (hcop:a.Coprime j.natAbs)
    (N:ℕ) (F:ℕ → M) :
    (∑ m ∈ ZbR a b c N,F m) =
      ∑ n ∈ ZaG a b c N j,F (Zaj a b c n):=by
  classical
  apply sum_bij (fun m _ => b*((a*m+1)/c))
  · intro m hm
    exact (Zcs ha hb hc he hm).1
  · intro m hm k hk heq
    have hm':=(Zcs ha hb hc he hm).2
    have hk':=(Zcs ha hb hc he hk).2
    rw [← hm',← hk',heq]
  · intro n hn
    have h:=ZbS ha hc he hcop hn
    exact ⟨_,h.1,h.2⟩
  · intro m hm
    rw [(Zcs ha hb hc he hm).2]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem Zhm {a b c:ℕ}
    (ha:0 < a) (hb:0 < b) (hc:0 < c) {j:ℤ}
    (he:(a:ℤ)-b = j*c) (hcop:a.Coprime j.natAbs)
    (N:ℕ) (w:ℕ → ℝ) (F:ℕ → ℂ)
    (hFa : ∀ n,F (a*n) = F n) (hFb : ∀ n,F (b*n) = F n)
    (hFc : ∀ n,F (c*n) = F n) :
    (∑ m ∈ ZbR a b c N,
      w m*(star (F (a*m+1))*F (b*m+1)).re) =
    ∑ n ∈ ZaG a b c N j,
      w (Zaj a b c n)*(star (F n)*F ((n:ℤ)+j).toNat).re:=by
  rw [Zhl ha hb hc he hcop]
  apply sum_congr rfl
  intro n hn
  let m:=Zaj a b c n
  obtain ⟨hm,hback⟩:=ZbS ha hc he hcop hn
  obtain ⟨_,_,_,hca,hcb⟩:=mem_filter.mp hm
  have hfirst:F (a*m+1) = F n:=by
    have hq:c*((a*m+1)/c) = a*m+1:=Nat.mul_div_cancel' hca
    calc
      _ = F ((a*m+1)/c):=by
        have ht:=hFc ((a*m+1)/c)
        rwa [hq] at ht
      _ = F (b*((a*m+1)/c)):=(hFb _).symm
      _ = F n:=by rw [hback]
  have hend:(n:ℤ)+j = ((a*((b*m+1)/c):ℕ):ℤ):=by
    rw [← hback]
    exact Zcr hc hca hcb he
  have hsecond:F (b*m+1) = F ((n:ℤ)+j).toNat:=by
    have hq:c*((b*m+1)/c) = b*m+1:=Nat.mul_div_cancel' hcb
    rw [hend,Int.toNat_natCast,hFa]
    have ht:=hFc ((b*m+1)/c)
    rwa [hq] at ht
  change w m*(star (F (a*m+1))*F (b*m+1)).re = _
  rw [hfirst,hsecond]
theorem Zhn {ι:Type*} [Fintype ι]
    (J:ℕ) (hJ:0 < J) (k:ι → ℕ) (hk : ∀ i,1 ≤ k i)
    (z:ι → ℂ) (μ:ℂ) (B:ℕ) :
    ∀ᶠ N:ℕ in atTop,∀ A ∈ (Zaa B).powerset,∀ n,
      Zav J k z N ((∏ p ∈ A,p)*n)-μ = Zav J k z N n-μ:=by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (ZdM J hJ k hk z B)] with N hN A hA n
  exact congrArg (fun v:ℂ => v-μ) (hN A hA n)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def Zcd (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (D A E:Finset ℕ) (m:ℕ):ℝ:=
  ZaQ B L τ C u D m *
    (Zaf B L τ C (∏ p ∈ A,p) *
      Zal B L τ C (((∏ p ∈ A,p)*m+1)/(∏ p ∈ D,p)) *
        v (∏ p ∈ A,p) (∏ p ∈ D,p)) *
    (Zaf B L τ C (∏ p ∈ E,p) *
      Zal B L τ C (((∏ p ∈ E,p)*m+1)/(∏ p ∈ D,p)) *
        v (∏ p ∈ E,p) (∏ p ∈ D,p))
noncomputable def ZbT (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (J:ℕ → ℂ) (N:ℕ) (D A E:Finset ℕ):ℝ:=
  ∑ m ∈ range N,ZaQ B L τ C u D m *
    (star (firstFormAtom B L τ C v J N D m A)*firstFormAtom B L τ C v J N D m E).re
theorem Zho (r s:ℝ) (z w:ℂ) :
    (star ((r:ℂ)*z)*((s:ℂ)*w)).re = r*s*(star z*w).re:=by
  simp only [Complex.star_def,map_mul,Complex.conj_ofReal,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.conj_re,Complex.conj_im]
  ring
theorem Zhp (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (J:ℕ → ℂ) (N:ℕ) (D A E:Finset ℕ) :
    ZbT B L τ C u v J N D A E =
      ∑ m ∈ ZbR (∏ p ∈ A,p) (∏ p ∈ E,p) (∏ p ∈ D,p) N,
        Zcd B L τ C u v D A E m *
          (star (J ((∏ p ∈ A,p)*m))*J ((∏ p ∈ E,p)*m)).re:=by
  classical
  unfold ZbT ZbR
  rw [sum_filter]
  apply sum_congr rfl
  intro m _
  unfold firstFormAtom
  dsimp only
  by_cases ha:(∏ p ∈ A,p)*m < N ∧ (∏ p ∈ D,p) ∣ (∏ p ∈ A,p)*m+1
  · by_cases hb:(∏ p ∈ E,p)*m < N ∧ (∏ p ∈ D,p) ∣ (∏ p ∈ E,p)*m+1
    · rw [if_pos ha,if_pos hb,if_pos ⟨ha.1,hb.1,ha.2,hb.2⟩,Zho]
      unfold Zcd
      ring
    · have hh : ¬ ((∏ p ∈ A,p)*m < N ∧ (∏ p ∈ E,p)*m < N ∧
        (∏ p ∈ D,p) ∣ (∏ p ∈ A,p)*m+1 ∧ (∏ p ∈ D,p) ∣ (∏ p ∈ E,p)*m+1):=
        fun h => hb ⟨h.2.1,h.2.2.2⟩
      simp only [if_neg hb,if_neg hh,mul_zero,Complex.zero_re]
  · have hh : ¬ ((∏ p ∈ A,p)*m < N ∧ (∏ p ∈ E,p)*m < N ∧
        (∏ p ∈ D,p) ∣ (∏ p ∈ A,p)*m+1 ∧ (∏ p ∈ D,p) ∣ (∏ p ∈ E,p)*m+1):=
        fun h => ha ⟨h.1,h.2.2.1⟩
    simp only [if_neg ha,if_neg hh,star_zero,zero_mul,Complex.zero_re,mul_zero]
theorem Zhq (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (J:ℕ → ℂ) (N:ℕ) :
    ZbC B L τ C u v J N =
      (∑ D ∈ (Zaa B).powerset,∑ A ∈ (Zaa B).powerset,
        ∑ E ∈ (Zaa B).powerset,
          if A = E then 0 else ZbT B L τ C u v J N D A E)/(N:ℝ):=by
  classical
  unfold ZbC ZbT
  congr 1
  rw [sum_product]
  apply sum_congr rfl
  intro D _
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  rw [sum_comm]
  apply sum_congr rfl
  intro E _
  by_cases h:A = E <;> simp only [h,ite_true,ite_false,mul_zero,sum_const_zero]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def ZaE (B L:ℕ) (τ C:ℝ)
    (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ) (a b c:ℕ) (j:ℤ) (n:ℕ):ℝ:=
  (u c*Zaf B L τ C c *
    Zal B L τ C (Zaj a b c n)) *
  (Zaf B L τ C a*Zal B L τ C (n/b)*v a c) *
  (Zaf B L τ C b *
    Zal B L τ C (((n:ℤ)+j).toNat/a)*v b c)
theorem ZdU {a b c N:ℕ} {j:ℤ}
    (ha:0 < a) (hb:0 < b) (hc:0 < c)
    (he:(a:ℤ)-b = j*c) (hcop:a.Coprime j.natAbs)
    {n:ℕ} (hn:n ∈ ZaG a b c N j) :
    (a*Zaj a b c n+1)/c = n/b ∧
      (b*Zaj a b c n+1)/c = ((n:ℤ)+j).toNat/a:=by
  obtain ⟨hm,hback⟩:=ZbS ha hc he hcop hn
  obtain ⟨_,_,_,hca,hcb⟩:=mem_filter.mp hm
  constructor
  · calc
      _ = (b*((a*Zaj a b c n+1)/c))/b:=
        (Nat.mul_div_cancel_left _ hb).symm
      _ = n/b:=congrArg (fun t => t/b) hback
  · have hend:(n:ℤ)+j = ((a*((b*Zaj a b c n+1)/c):ℕ):ℤ):=by
      have h:=Zcr hc hca hcb he
      rwa [hback] at h
    rw [hend,Int.toNat_natCast,Nat.mul_div_cancel_left _ ha]
theorem Zhr {B L:ℕ} (τ C:ℝ)
    (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ) {D A E:Finset ℕ} {N:ℕ} {j:ℤ}
    (ha:0 < ∏ p ∈ A,p) (hb:0 < ∏ p ∈ E,p) (hc:0 < ∏ p ∈ D,p)
    (he:((∏ p ∈ A,p:ℕ):ℤ)-(∏ p ∈ E,p:ℕ) = j*(∏ p ∈ D,p:ℕ))
    (hcop:(∏ p ∈ A,p).Coprime j.natAbs) {n:ℕ}
    (hn:n ∈ ZaG (∏ p ∈ A,p) (∏ p ∈ E,p) (∏ p ∈ D,p) N j) :
    Zcd B L τ C u v D A E
        (Zaj (∏ p ∈ A,p) (∏ p ∈ E,p) (∏ p ∈ D,p) n) =
      ZaE B L τ C u v
        (∏ p ∈ A,p) (∏ p ∈ E,p) (∏ p ∈ D,p) j n:=by
  obtain ⟨hqa,hqb⟩:=ZdU ha hb hc he hcop hn
  unfold Zcd ZaE ZaQ
  rw [hqa,hqb]
theorem Zhs {B L:ℕ} (τ C:ℝ)
    (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ) {D A E:Finset ℕ} {j:ℤ}
    (ha:0 < ∏ p ∈ A,p) (hb:0 < ∏ p ∈ E,p) (hc:0 < ∏ p ∈ D,p)
    (he:((∏ p ∈ A,p:ℕ):ℤ)-(∏ p ∈ E,p:ℕ) = j*(∏ p ∈ D,p:ℕ))
    (hcop:(∏ p ∈ A,p).Coprime j.natAbs) (N:ℕ) (F:ℕ → ℂ)
    (hFa : ∀ n,F ((∏ p ∈ A,p)*n) = F n)
    (hFb : ∀ n,F ((∏ p ∈ E,p)*n) = F n)
    (hFc : ∀ n,F ((∏ p ∈ D,p)*n) = F n) :
    ZbT B L τ C u v (fun m => F (m+1)) N D A E =
      ∑ n ∈ ZaG (∏ p ∈ A,p) (∏ p ∈ E,p) (∏ p ∈ D,p) N j,
        ZaE B L τ C u v
          (∏ p ∈ A,p) (∏ p ∈ E,p) (∏ p ∈ D,p) j n *
          (star (F n)*F ((n:ℤ)+j).toNat).re:=by
  rw [Zhp,
    Zhm ha hb hc he hcop N
      (Zcd B L τ C u v D A E) F hFa hFb hFc]
  apply sum_congr rfl
  intro n hn
  rw [Zhr τ C u v ha hb hc he hcop hn]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def Zba (D A E:Finset ℕ):ℤ:=
  (((∏ p ∈ A,p:ℕ):ℤ)-(∏ p ∈ E,p:ℕ))/(∏ p ∈ D,p:ℕ)
abbrev GraphCoefficientAdmissible (T:ℕ) (D A E:Finset ℕ):Prop:=
  A ≠ E ∧ Zba D A E ≠ 0 ∧ (Zba D A E).natAbs < T ∧
    ((∏ p ∈ A,p:ℕ):ℤ)-(∏ p ∈ E,p:ℕ) = Zba D A E*(∏ p ∈ D,p:ℕ) ∧
    (∏ p ∈ A,p).Coprime (Zba D A E).natAbs
theorem Zht {B L T:ℕ} (τ C:ℝ) (u:ℕ → ℝ)
    (J:ℕ → ℂ) (N:ℕ) {D A E:Finset ℕ}
    (hD:D ⊆ Zaa B) (hA:A ⊆ Zaa B)
    (hE:E ⊆ Zaa B) (hAE:A ≠ E) (hT:T ≤ Zac B)
    (h:ZbT B L τ C u (Zai T) J N D A E ≠ 0) :
    GraphCoefficientAdmissible T D A E:=by
  obtain ⟨m,_,hm⟩:=exists_ne_zero_of_sum_ne_zero h
  have hr:=(mul_ne_zero_iff.mp hm).2
  have hp:star (firstFormAtom B L τ C (Zai T) J N D m A) *
      firstFormAtom B L τ C (Zai T) J N D m E ≠ 0:=by
    intro he
    exact hr (by rw [he]; rfl)
  have ha:firstFormAtom B L τ C (Zai T) J N D m A ≠ 0:=by
    intro he
    apply hp
    rw [he,star_zero,zero_mul]
  have hb:=(mul_ne_zero_iff.mp hp).2
  obtain ⟨j,hj0,hjT,hj,_,_,_,haj,_⟩:=
    Zhj τ C J N hD hA hE hAE hT m ha hb
  have hc:(∏ p ∈ D,p:ℕ) ≠ 0:=prod_ne_zero_iff.mpr
    (fun p hp => (Zah B p (hD hp)).ne_zero)
  have hlag:Zba D A E = j:=by
    unfold Zba
    rw [hj,Int.mul_ediv_cancel _ (by exact_mod_cast hc)]
  exact ⟨hAE,by rwa [hlag],by rwa [hlag],by rwa [hlag],by rwa [hlag]⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
noncomputable def ZaH (B L:ℕ) (τ C:ℝ)
    (T N:ℕ) (F:ℕ → ℂ):ℝ:=
  (∑ D ∈ (Zaa B).powerset,∑ A ∈ (Zaa B).powerset,
    ∑ E ∈ (Zaa B).powerset,if GraphCoefficientAdmissible T D A E then
      ∑ n ∈ ZaG (∏ p ∈ A,p) (∏ p ∈ E,p) (∏ p ∈ D,p) N (Zba D A E),
        ZaE B L τ C (Zax B) (Zai T)
          (∏ p ∈ A,p) (∏ p ∈ E,p) (∏ p ∈ D,p) (Zba D A E) n *
          (star (F n)*F ((n:ℤ)+Zba D A E).toNat).re
      else 0)/(N:ℝ)
theorem Zhu (B L:ℕ) (τ C:ℝ) (T N:ℕ)
    (hT:T ≤ Zac B) (F:ℕ → ℂ)
    (hF : ∀ A ∈ (Zaa B).powerset,∀ n,F ((∏ p ∈ A,p)*n) = F n) :
    ZbC B L τ C (Zax B) (Zai T)
      (fun m => F (m+1)) N = ZaH B L τ C T N F:=by
  classical
  rw [Zhq]
  unfold ZaH
  congr 1
  apply sum_congr rfl
  intro D hD
  apply sum_congr rfl
  intro A hA
  apply sum_congr rfl
  intro E hE
  have hp (S:Finset ℕ) (hS:S ∈ (Zaa B).powerset):0 < ∏ p ∈ S,p:=
    prod_pos (fun p hp => (Zah B p (mem_powerset.mp hS hp)).pos)
  by_cases hg:GraphCoefficientAdmissible T D A E
  · rw [if_pos hg,if_neg hg.1]
    exact Zhs τ C (Zax B) (Zai T)
      (hp A hA) (hp E hE) (hp D hD) hg.2.2.2.1 hg.2.2.2.2 N F (hF A hA) (hF E hE) (hF D hD)
  · rw [if_neg hg]
    by_cases hAE:A = E
    · rw [if_pos hAE]
    · rw [if_neg hAE]
      by_contra hn
      exact hg (Zht τ C (Zax B)
        (fun m => F (m+1)) N (mem_powerset.mp hD) (mem_powerset.mp hA) (mem_powerset.mp hE) hAE hT hn)
theorem Zhv {ι:Type*} [Fintype ι]
    (J:ℕ) (hJ:0 < J) (k:ι → ℕ) (hk : ∀ i,1 ≤ k i)
    (z:ι → ℂ) (μ:ℂ) (B L:ℕ) (τ C:ℝ) (T:ℕ) (hT:T ≤ Zac B) :
    ∀ᶠ N:ℕ in atTop,
      ZbC B L τ C (Zax B) (Zai T)
        (fun m => Zav J k z N (m+1)-μ) N =
      ZaH B L τ C T N (fun n => Zav J k z N n-μ):=by
  filter_upwards [Zhn J hJ k hk z μ B] with N hN
  exact Zhu B L τ C T N hT
    (fun n => Zav J k z N n-μ) hN
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem Zhw {ι κ ν:Type*} [DecidableEq κ] [DecidableEq ν]
    (s:Finset ι) (t:Finset κ) (v:Finset ν) (lag:ι → κ)
    (edge:ι → Finset ν) (w:ι → ν → ℝ) (h:κ → ν → ℝ)
    (hlag : ∀ i ∈ s,lag i ∈ t) (hedge : ∀ i ∈ s,edge i ⊆ v) :
    (∑ i ∈ s,∑ n ∈ edge i,w i n*h (lag i) n) =
      ∑ n ∈ v,∑ j ∈ t,(∑ i ∈ s,if lag i = j ∧ n ∈ edge i then w i n else 0)*h j n:=by
  symm
  simp_rw [sum_mul]
  calc
    _ = ∑ n ∈ v,∑ i ∈ s,∑ j ∈ t,
        (if lag i = j ∧ n ∈ edge i then w i n else 0)*h j n:=by
      apply sum_congr rfl
      intro n _
      rw [sum_comm]
    _ = ∑ i ∈ s,∑ n ∈ v,∑ j ∈ t,
        (if lag i = j ∧ n ∈ edge i then w i n else 0)*h j n:=by rw [sum_comm]
    _ = ∑ i ∈ s,∑ n ∈ v,if n ∈ edge i then w i n*h (lag i) n else 0:=by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro n _
      by_cases hn:n ∈ edge i
      · simp only [hn,and_true,ite_mul,zero_mul]
        simp [hlag i hi]
      · simp [hn]
    _ = _:=by
      apply sum_congr rfl
      intro i hi
      calc
        _ = ∑ n ∈ edge i,if n ∈ edge i then w i n*h (lag i) n else 0:=by
          apply (sum_subset (hedge i hi) _).symm
          intro n _ hn
          simp [hn]
        _ = _:=sum_congr rfl (fun n hn => by simp [hn])
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
abbrev GraphCoefficientTriple:=Finset ℕ × (Finset ℕ × Finset ℕ)
open Classical in
noncomputable def ZaI (B T:ℕ):Finset GraphCoefficientTriple:=
  ((Zaa B).powerset ×ˢ
    ((Zaa B).powerset ×ˢ (Zaa B).powerset)).filter
      (fun i => GraphCoefficientAdmissible T i.1 i.2.1 i.2.2)
noncomputable def ZaS (B N:ℕ):ℕ:=
  (∏ p ∈ Zaa B,p)*N
noncomputable def Zan (i:GraphCoefficientTriple):ℤ:=
  Zba i.1 i.2.1 i.2.2
noncomputable def Zbb (N:ℕ) (i:GraphCoefficientTriple):Finset ℕ:=
  ZaG (∏ p ∈ i.2.1,p) (∏ p ∈ i.2.2,p) (∏ p ∈ i.1,p) N (Zan i)
noncomputable def Zbg (B L:ℕ) (τ C:ℝ) (T:ℕ)
    (i:GraphCoefficientTriple) (n:ℕ):ℝ:=
  ZaE B L τ C (Zax B) (Zai T)
    (∏ p ∈ i.2.1,p) (∏ p ∈ i.2.2,p) (∏ p ∈ i.1,p) (Zan i) n
open Classical in
noncomputable def Zbc (B L:ℕ) (τ C:ℝ) (T N:ℕ)
    (j:ℤ) (n:ℕ):ℝ:=
  ∑ i ∈ ZaI B T,
    if Zan i = j ∧ n ∈ Zbb N i then Zbg B L τ C T i n else 0
theorem Zhx {B T:ℕ} {i:GraphCoefficientTriple}
    (hi:i ∈ ZaI B T):Zan i ∈ Icc (-(T:ℤ)) T:=by
  classical
  have hg:=(mem_filter.mp hi).2
  have hlt : |Zan i| < (T:ℤ):=by
    change |Zba i.1 i.2.1 i.2.2| < (T:ℤ)
    rw [← Int.natCast_natAbs]
    exact_mod_cast hg.2.2.1
  exact mem_Icc.mpr ⟨(abs_lt.mp hlt).1.le,(abs_lt.mp hlt).2.le⟩
theorem ZdV {B T N:ℕ} {i:GraphCoefficientTriple}
    (hi:i ∈ ZaI B T) :
    Zbb N i ⊆ Icc 1 (ZaS B N):=by
  classical
  intro n hn
  have hE:=mem_powerset.mp (mem_product.mp (mem_product.mp (mem_filter.mp hi).1).2).2
  have hb:(∏ p ∈ i.2.2,p) ∣ ∏ p ∈ Zaa B,p:=
    prod_dvd_prod_of_subset _ _ id hE
  have hp:0 < ∏ p ∈ Zaa B,p:=
    prod_pos (fun p hp => (Zah B p hp).pos)
  have hb_le:=Nat.le_of_dvd hp hb
  have hn':=mem_Icc.mp (mem_filter.mp hn).1
  exact mem_Icc.mpr ⟨hn'.1,hn'.2.trans (Nat.mul_le_mul_right N hb_le)⟩
theorem Zhy (B L:ℕ) (τ C:ℝ)
    (T N:ℕ) (F:ℕ → ℂ) :
    ZaH B L τ C T N F =
      (∑ i ∈ ZaI B T,∑ n ∈ Zbb N i,
        Zbg B L τ C T i n*(star (F n)*F ((n:ℤ)+Zan i).toNat).re)/(N:ℝ):=by
  classical
  unfold ZaH ZaI
  rw [sum_filter,sum_product]
  congr 1
  apply sum_congr rfl
  intro D _
  rw [sum_product]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro E _
  rfl
theorem Zhz (B L:ℕ) (τ C:ℝ)
    (T N:ℕ) (F:ℕ → ℂ) :
    ZaH B L τ C T N F =
      (∑ n ∈ Icc 1 (ZaS B N),∑ j ∈ Icc (-(T:ℤ)) T,
        Zbc B L τ C T N j n*(star (F n)*F ((n:ℤ)+j).toNat).re)/(N:ℝ):=by
  rw [Zhy]
  congr 1
  exact Zhw (ZaI B T) (Icc (-(T:ℤ)) T)
    (Icc 1 (ZaS B N)) Zan (Zbb N)
    (Zbg B L τ C T) (fun j n => (star (F n)*F ((n:ℤ)+j).toNat).re)
    (fun _ hi => Zhx hi) (fun _ hi => ZdV hi)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ZhA (B L:ℕ) (τ C:ℝ)
    (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ) (hu : ∀ c,0 ≤ u c)
    (hv : ∀ a c,0 ≤ v a c) (a b c:ℕ) (j:ℤ) (n:ℕ) :
    0 ≤ ZaE B L τ C u v a b c j n:=by
  have hA (d l:ℕ):0 ≤ Zaf B L τ C d *
      Zal B L τ C l*v d c:=
    mul_nonneg (mul_nonneg (Zbl B L τ C d)
      (ZaW B L τ C _)) (hv d c)
  have hC:0 ≤ u c*Zaf B L τ C c *
      Zal B L τ C (Zaj a b c n):=
    mul_nonneg (mul_nonneg (hu c) (Zbl B L τ C c))
      (ZaW B L τ C _)
  exact mul_nonneg (mul_nonneg hC (hA a (n/b))) (hA b (((n:ℤ)+j).toNat/a))
theorem ZdW (B L:ℕ) (τ C:ℝ)
    (T N:ℕ) (j:ℤ) (n:ℕ):0 ≤ Zbc B L τ C T N j n:=by
  classical
  apply sum_nonneg
  intro i _
  split_ifs
  · exact ZhA B L τ C (Zax B)
      (Zai T) (fun _ => (Zbz _).1)
      (fun _ _ => (Zbz _).1) _ _ _ _ _
  · rfl
theorem ZhB (B L:ℕ) (τ C:ℝ) (T N n:ℕ) :
    Zbc B L τ C T N 0 n = 0:=by
  classical
  apply sum_eq_zero
  intro i hi
  have hne:=(mem_filter.mp hi).2.2.1
  change Zba i.1 i.2.1 i.2.2 ≠ 0 at hne
  have hn : ¬ (Zan i = 0 ∧ n ∈ Zbb N i):=fun h => hne h.1
  exact if_neg hn
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem ZhC {α:Type*} [DecidableEq α]
    (P A:Finset α) (q:α → ℝ) (hA:A ⊆ P) :
    (∑ S ∈ P.powerset,if A ⊆ S then Zak P q S else 0) =
      ∏ p ∈ A,q p:=by
  have hm {S:Finset α} (hS:S ⊆ P) (hAS:A ⊆ S) :
      Zak P q S =
        (∏ p ∈ A,q p)*Zak (P \ A) q (S \ A):=by
    have he:(P \ A) \ (S \ A) = P \ S:=by
      ext p
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hp,ha⟩,hs⟩
        exact ⟨hp,fun h => hs ⟨h,ha⟩⟩
      · rintro ⟨hp,hs⟩
        exact ⟨⟨hp,fun h => hs (hAS h)⟩,fun h => hs h.1⟩
    unfold Zak
    rw [he,← prod_sdiff hAS]
    ring
  calc
    _ = ∑ S ∈ P.powerset.filter (fun S => A ⊆ S),Zak P q S:=by
      rw [sum_filter]
    _ = ∑ T ∈ (P \ A).powerset,(∏ p ∈ A,q p)*Zak (P \ A) q T:=by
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
    _ = _:=by rw [← mul_sum,Zcx,mul_one]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem ZhD {α:Type*} [Fintype α]
    (t u v:ℝ) (a b c:α) (hab:a ≠ b) (hac:a ≠ c) (hbc:b ≠ c) :
    ∑ x:α,residueWeight t a x*residueWeight u b x*residueWeight v c x =
      (Fintype.card α:ℝ) - 3+t+u+v:=by
  have he (x:α) :
      residueWeight t a x*residueWeight u b x*residueWeight v c x =
        1+(if x = a then t-1 else 0)+(if x = b then u-1 else 0) +
          (if x = c then v-1 else 0):=by
    by_cases ha:x = a
    · subst x
      simp [residueWeight,hab,hac]
    · by_cases hb:x = b
      · subst x
        simp [residueWeight,Ne.symm hab,hbc]
      · by_cases hc:x = c
        · subst x
          simp [residueWeight,Ne.symm hac,Ne.symm hbc]
        · simp [residueWeight,ha,hb,hc]
  simp_rw [he]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true]
  ring
theorem ZhE {p:ℕ} [NeZero p] (a b c:ZMod p)
    (hab:a ≠ b) (hac:a ≠ c) (hbc:b ≠ c) :
    (∑ x:ZMod p,residueWeight (1/2) a x*residueWeight (1/2) b x *
      residueWeight (1/2) c x)/(p:ℝ) = 1 - 3/(2*(p:ℝ)):=by
  rw [ZhD _ _ _ a b c hab hac hbc,ZMod.card]
  have hp:(p:ℝ) ≠ 0:=by exact_mod_cast (NeZero.ne p)
  field_simp
  ring
theorem ZhF {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι → ℕ) [∀ i,NeZero (m i)]
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (f : ∀ i,ZMod (m i) → ℝ) :
    (∑ n ∈ range (∏ i,m i),∏ i,f i (n:ZMod (m i))) /
      (∏ i,(m i:ℝ)) = ∏ i,(∑ x:ZMod (m i),f i x)/(m i:ℝ):=by
  rw [ZcE m (fun i => NeZero.pos (m i)) hcop f,prod_div_distrib]
theorem ZhG {p:ℕ} [Fact p.Prime]
    (a b c j:ZMod p) (ha:a ≠ 0) (hb:b ≠ 0) (hc:c ≠ 0)
    (hj:j ≠ 0) (he:a = b+j*c) :
    (0:ZMod p) ≠ -j ∧ (0:ZMod p) ≠ b/c ∧ -j ≠ b/c:=by
  refine ⟨by simpa using hj,Ne.symm (div_ne_zero hb hc),?_⟩
  intro h
  have hmul : -j*c = b:=(eq_div_iff hc).mp h
  apply ha
  rw [he,← hmul]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ZhH {d q:ℕ} [NeZero d] [NeZero q]
    (hdq:d.Coprime q) (f:ZMod d → ℝ) (g:ZMod q → ℝ) :
    (∑ x:ZMod (d*q),f (x.val:ZMod d)*g (x.val:ZMod q)) /
        ((d:ℝ)*q) =
      ((∑ x:ZMod d,f x)/d)*((∑ x:ZMod q,g x)/q):=by
  let e:=ZMod.chineseRemainder hdq
  have he (x:ZMod (d*q)):e x = ((x.val:ZMod d),(x.val:ZMod q)):=by
    have h:=map_natCast e x.val
    rw [ZMod.natCast_zmod_val] at h
    exact h
  have hs:=e.toEquiv.sum_comp (fun y:ZMod d × ZMod q => f y.1*g y.2)
  change (∑ x,f (e x).1*g (e x).2) = _ at hs
  simp only [he,Fintype.sum_prod_type,← mul_sum,← sum_mul] at hs
  rw [hs]
  ring
theorem ZhI (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    [∀ p:P,NeZero p.val] [NeZero (∏ p ∈ P,p)]
    (f : ∀ p:P,ZMod p.val → ℝ) :
    (∑ x:ZMod (∏ p ∈ P,p),∏ p:P,f p (x.val:ZMod p.val)) /
      (∏ p ∈ P,(p:ℝ)) = ∏ p:P,(∑ y:ZMod p.val,f p y)/(p.val:ℝ):=by
  classical
  let : ∀ p:P,NeZero p.val:=fun p => ⟨(hP p p.property).ne_zero⟩
  let:NeZero (∏ p ∈ P,p):=⟨prod_ne_zero_iff.mpr (fun p hp => (hP p hp).ne_zero)⟩
  have hpq:Pairwise (fun p q:P => p.val.Coprime q.val):=by
    intro p q hpq
    exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  have hr:=ZbH
    (fun x:ZMod (∏ p ∈ P,p) => ((∏ p:P,f p (x.val:ZMod p.val):ℝ):ℂ))
  have hsum:(∑ x:ZMod (∏ p ∈ P,p),∏ p:P,f p (x.val:ZMod p.val)) =
      ∑ n ∈ range (∏ p ∈ P,p),∏ p:P,f p (n:ZMod p.val):=by
    have hn (n:ℕ) (hn:n ∈ range (∏ p ∈ P,p)) :
        (n:ZMod (∏ p ∈ P,p)).val = n:=
      ZMod.val_natCast_of_lt (mem_range.mp hn)
    have hr' : (∑ x:ZMod (∏ p ∈ P,p),∏ p:P,f p (x.val:ZMod p.val)) =
      ∑ n ∈ range (∏ p ∈ P,p),∏ p:P,
        f p ((n:ZMod (∏ p ∈ P,p)).val:ZMod p.val):=by exact_mod_cast hr
    rw [hr']
    exact sum_congr rfl (fun n hn' => by rw [hn n hn'])
  rw [hsum,← P.prod_coe_sort (fun p:ℕ => p),
    ← P.prod_coe_sort (fun p:ℕ => (p:ℝ))]
  exact ZhF (fun p:P => p.val) hpq f
open Classical in
theorem ZhJ (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    {d:ℕ} [NeZero d] [NeZero (∏ p ∈ P,p)] [∀ p:P,NeZero p.val]
    (hcop:d.Coprime (∏ p ∈ P,p)) (r:ZMod d)
    (a b c : ∀ p:P,ZMod p.val)
    (hab : ∀ p,a p ≠ b p) (hac : ∀ p,a p ≠ c p) (hbc : ∀ p,b p ≠ c p) :
    (∑ x:ZMod (d * ∏ p ∈ P,p),
      (if (x.val:ZMod d) = r then (1:ℝ) else 0) *
      ∏ p:P,residueWeight (1/2) (a p) (x.val:ZMod p.val) *
        residueWeight (1/2) (b p) (x.val:ZMod p.val) *
        residueWeight (1/2) (c p) (x.val:ZMod p.val)) /
        ((d:ℝ) * ∏ p ∈ P,(p:ℝ)) =
      (1/(d:ℝ)) * ∏ p ∈ P,(1 - 3/(2*(p:ℝ))):=by
  let q:=∏ p ∈ P,p
  let:NeZero q:=⟨prod_ne_zero_iff.mpr (fun p hp => (hP p hp).ne_zero)⟩
  let : ∀ p:P,NeZero p.val:=fun p => ⟨(hP p p.property).ne_zero⟩
  let f (p:P) (x:ZMod p.val):=
    residueWeight (1/2) (a p) x*residueWeight (1/2) (b p) x *
      residueWeight (1/2) (c p) x
  have hred (x:ZMod (d*q)) (p:P) :
      (((x.val:ZMod q).val:ℕ):ZMod p.val) = (x.val:ZMod p.val):=by
    have hd:p.val ∣ q:=dvd_prod_of_mem id p.property
    rw [ZMod.val_natCast]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    exact Nat.mod_mod_of_dvd x.val hd
  have hprod (x:ZMod (d*q)) :
      (∏ p:P,f p (((x.val:ZMod q).val:ℕ):ZMod p.val)) =
        ∏ p:P,f p (x.val:ZMod p.val):=by
    apply prod_congr rfl
    intro p _
    rw [hred]
  have h:=ZhH hcop
    (fun x:ZMod d => if x = r then (1:ℝ) else 0)
    (fun x:ZMod q => ∏ p:P,f p (x.val:ZMod p.val))
  simp only [hprod,sum_ite_eq',mem_univ,ite_true] at h
  have hp:=ZhI P hP f
  simp only [f,ZhE _ _ _ (hab _) (hac _) (hbc _)] at hp
  simp only [f,q,Nat.cast_prod] at h
  rw [hp] at h
  rw [P.prod_coe_sort (fun p:ℕ => 1 - 3/(2*(p:ℝ)))] at h
  simpa only [f,q,Nat.cast_prod] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ZhK {K:Type*} [Field K]
    (a b c j m l₁ l₂ n:K) (ha:a ≠ 0) (hb:b ≠ 0) (hc:c ≠ 0)
    (hn:n = b*l₁) (hj:n+j = a*l₂) (hm:c*n = a*b*m+b) :
    residueWeight (1/2) 0 m*residueWeight (1/2) 0 l₁*residueWeight (1/2) 0 l₂ =
      residueWeight (1/2) 0 n*residueWeight (1/2) (-j) n *
        residueWeight (1/2) (b/c) n:=by
  classical
  have h₁:l₁ = 0 ↔ n = 0:=by
    rw [hn,mul_eq_zero]
    simp [hb]
  have h₂:l₂ = 0 ↔ n = -j:=by
    rw [← add_eq_zero_iff_eq_neg,hj,mul_eq_zero]
    simp [ha]
  have h₃:m = 0 ↔ n = b/c:=by
    rw [eq_div_iff hc]
    constructor
    · intro h
      rw [h,mul_zero,zero_add] at hm
      simpa only [mul_comm] using hm
    · intro h
      have hz:a*b*m = 0:=by linear_combination -hm+h
      exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero ha hb)
  simp only [residueWeight,h₁,h₂,h₃]
  ring
open Classical in
theorem ZhL (B:ℕ) (G:Finset ℕ)
    (hG:G ⊆ Zaa B) (m l₁ l₂:ℕ) :
    Zam B m*Zam B l₁ *
      Zam B l₂ ≤
    (Zae B^(1/2:ℝ))^3 *
      ∏ p ∈ G,(if p ∣ m then (1/2:ℝ) else 1) *
        (if p ∣ l₁ then (1/2:ℝ) else 1) *
        (if p ∣ l₂ then (1/2:ℝ) else 1):=by
  let f (p:ℕ):=(if p ∣ m then (1/2:ℝ) else 1) *
    (if p ∣ l₁ then (1/2:ℝ) else 1)*(if p ∣ l₂ then (1/2:ℝ) else 1)
  have hf0 (p:ℕ):0 ≤ f p:=by dsimp [f]; positivity
  have hf1 (p:ℕ):f p ≤ 1:=by
    dsimp [f]
    split_ifs <;> norm_num
  have he:Zam B m*Zam B l₁ *
      Zam B l₂ =
      (Zae B^(1/2:ℝ))^3 * ∏ p ∈ Zaa B,f p:=by
    simp only [ZdJ,f,prod_mul_distrib]
    ring
  rw [he]
  have hR:0 ≤ Zae B:=by unfold Zae; positivity
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Real.rpow_nonneg hR _) _)
  exact prod_le_prod_of_subset_of_le_one hG (fun p _ => hf0 p) (fun p _ _ => hf1 p)
open Classical in
theorem ZhM (B:ℕ) (G:Finset ℕ)
    (hG:G ⊆ Zaa B) (a b c m l₁ l₂ n:ℕ) (j:ℤ)
    (ha : ∀ p ∈ G,¬ p ∣ a) (hb : ∀ p ∈ G,¬ p ∣ b) (hc : ∀ p ∈ G,¬ p ∣ c)
    (hn:n = b*l₁) (hj:(n:ℤ)+j = a*l₂) (hm:c*n = a*b*m+b) :
    Zam B m*Zam B l₁ *
      Zam B l₂ ≤
      (Zae B^(1/2:ℝ))^3 * ∏ p ∈ G,
        residueWeight (1/2) (0:ZMod p) (n:ZMod p) *
        residueWeight (1/2) (-(j:ZMod p)) (n:ZMod p) *
        residueWeight (1/2) ((b:ZMod p)*(c:ZMod p)⁻¹) (n:ZMod p):=by
  apply (ZhL B G hG m l₁ l₂).trans_eq
  congr 1
  apply prod_congr rfl
  intro p hp
  let:Fact p.Prime:=⟨Zah B p (hG hp)⟩
  have hne (x:ℕ) (hx : ¬ p ∣ x):(x:ZMod p) ≠ 0:=by
    exact fun h => hx ((ZMod.natCast_eq_zero_iff x p).mp h)
  have hn' : (n:ZMod p) = (b:ZMod p)*(l₁:ZMod p):=by
    simpa only [Nat.cast_mul] using congrArg (fun x:ℕ => (x:ZMod p)) hn
  have hj' : (n:ZMod p)+(j:ZMod p) = (a:ZMod p)*(l₂:ZMod p):=by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast] using
      congrArg (fun x:ℤ => (x:ZMod p)) hj
  have hm' : (c:ZMod p)*(n:ZMod p) =
      (a:ZMod p)*(b:ZMod p)*(m:ZMod p)+(b:ZMod p):=by
    simpa only [Nat.cast_mul,Nat.cast_add] using congrArg (fun x:ℕ => (x:ZMod p)) hm
  have h:=ZhK (a:ZMod p) b c j m l₁ l₂ n
    (hne a (ha p hp)) (hne b (hb p hp)) (hne c (hc p hp)) hn' hj' hm'
  simpa only [residueWeight,ZMod.natCast_eq_zero_iff,div_eq_mul_inv] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ZhN :
    ∀ᶠ B:ℕ in atTop,∀ S:Finset ℕ,S ⊆ Zaa B →
      (∏ p ∈ S,p:ℕ) ≤ Real.exp (10*(B:ℝ)) →
      (∏ p ∈ S,(1-(1/2:ℝ)/p)⁻¹) ≤ Real.exp 1:=by
  have ht:Tendsto (fun B:ℕ => (20/Real.log 2)*
      ((B:ℝ)/(Zac B:ℝ))) atTop (𝓝 0):=by
    have h:=((Zen (k:=1) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (20/Real.log 2)
    simpa only [Function.comp_def,Zac,Nat.cast_pow,pow_one,mul_zero] using h
  filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 1] with B hsmall hB
  intro S hS hn
  have hP:(0:ℝ) < Zac B:=by
    exact_mod_cast (pow_pos (Nat.zero_lt_of_lt hB) 1000)
  have hprime : ∀ p ∈ S,p.Prime:=fun p hp => Zah B p (hS hp)
  have hcut : ∀ p ∈ S,(Zac B:ℝ) ≤ p:=
    fun p hp => (mem_filter.mp (hS hp)).2.le
  have hlog2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hcard:(S.card:ℝ) ≤ 10*B/Real.log 2:=by
    apply (le_div_iff₀ hlog2).mpr
    refine (ZfE S hprime).trans ?_
    have hn0:(0:ℝ) < (∏ p ∈ S,p:ℕ):=by
      exact_mod_cast prod_pos (fun p hp => (hprime p hp).pos)
    simpa only [Real.log_exp] using Real.log_le_log hn0 hn
  apply (ZfF hP (by norm_num) (by norm_num) S hprime hcut).trans
  apply Real.exp_le_exp.mpr
  calc
    2*(S.card:ℝ)/Zac B ≤ 2*(10*B/Real.log 2)/Zac B:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) hP.le
    _ = (20/Real.log 2)*((B:ℝ)/Zac B):=by ring
    _ ≤ 1:=hsmall.le
theorem ZhO (G:Finset ℕ)
    (hG : ∀ p ∈ G,p.Prime) :
    (∏ p ∈ G,(1-3/(2*(p:ℝ)))) ≤ (Zap G (1/2))^3:=by
  unfold Zap
  rw [← prod_pow]
  apply Finset.prod_le_prod
  · intro p hp
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hG p hp).two_le
    have hp0:(0:ℝ) < p:=by linarith
    have h:(3:ℝ)/(2*p) ≤ 1:=(div_le_one (by positivity)).mpr (by linarith)
    linarith
  · intro p hp
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hG p hp).two_le
    have hx:0 ≤ (1/2:ℝ)/p:=by positivity
    have hx1:(1/2:ℝ)/p ≤ 1:=(div_le_one (by linarith)).mpr (by linarith)
    have hh:=mul_nonneg (sq_nonneg ((1/2:ℝ)/p)) (show 0 ≤ 3-(1/2:ℝ)/p by linarith)
    have he:(3:ℝ)/(2*p) = 3*((1/2:ℝ)/p):=by ring
    rw [he]
    nlinarith
theorem ZhP {P S:Finset ℕ} (hS:S ⊆ P)
    (hP : ∀ p ∈ P,p.Prime) :
    Zap (P\S) (1/2) = Zap P (1/2) *
      ∏ p ∈ S,(1-(1/2:ℝ)/p)⁻¹:=by
  have hp (p:ℕ) (hp:p ∈ S):(1-(1/2:ℝ)/p) ≠ 0:=by
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hP p (hS hp)).two_le
    have hd:(1/2:ℝ)/p < 1:=(div_lt_one (by linarith)).mpr (by linarith)
    linarith
  unfold Zap
  rw [← prod_sdiff hS (f:=fun p:ℕ => 1-(1/2:ℝ)/p),prod_inv_distrib]
  rw [mul_assoc,mul_inv_cancel₀ (prod_ne_zero_iff.mpr hp),mul_one]
theorem ZhQ
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ S:Finset ℕ,S ⊆ Zaa B →
      (∏ p ∈ S,p:ℕ) ≤ Real.exp (10*(B:ℝ)) →
      (Zae B^(1/2:ℝ))^3 *
        (∏ p ∈ Zaa B\S,(1-3/(2*(p:ℝ)))) ≤ K:=by
  let C:ℝ:=(4:ℝ)^(-(1/2:ℝ))+1
  have hC:0 < C:=by unfold C; positivity
  refine ⟨(C*Real.exp 1)^3,by positivity,?_⟩
  have ht:=ZeB hM (z:=1/2) (by norm_num) (by norm_num)
  filter_upwards [ZhN,
    ht.eventually (Iio_mem_nhds (show (4:ℝ)^(-(1/2:ℝ)) < C by dsimp [C]; linarith)),
    eventually_gt_atTop 1] with B hS hnorm hB
  intro S hSP hprod
  have hR:=(ZbL hB).le
  have hq:=(ZcB (Zaa B) (Zah B)
    (by norm_num:(0:ℝ) ≤ 1/2) (by norm_num:(1/2:ℝ) ≤ 1)).1
  have hsmall:Zap (Zaa B\S) (1/2) *
      Zae B^(1/2:ℝ) ≤ C*Real.exp 1:=by
    rw [ZhP hSP (Zah B),mul_right_comm]
    exact mul_le_mul hnorm.le (hS S hSP hprod)
      (prod_nonneg (fun p hp => by
        have hp0:=(ZcB {p} (by simpa using Zah B p (hSP hp))
          (by norm_num:(0:ℝ) ≤ 1/2) (by norm_num:(1/2:ℝ) ≤ 1)).1
        simpa only [Zap,prod_singleton] using inv_nonneg.mpr hp0)) hC.le
  calc
    _ ≤ (Zae B^(1/2:ℝ))^3 *
        (Zap (Zaa B\S) (1/2))^3:=
      mul_le_mul_of_nonneg_left (ZhO _
        (fun p hp => Zah B p (Finset.mem_sdiff.mp hp).1)) (by positivity)
    _ = (Zap (Zaa B\S) (1/2)*
        Zae B^(1/2:ℝ))^3:=by ring
    _ ≤ (C*Real.exp 1)^3:=pow_le_pow_left₀
      (mul_nonneg (ZcB _
        (fun p hp => Zah B p (Finset.mem_sdiff.mp hp).1)
        (by norm_num:(0:ℝ) ≤ 1/2) (by norm_num:(1/2:ℝ) ≤ 1)).1
        (Real.rpow_nonneg hR _)) hsmall 3
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def ZaF (B a b c:ℕ):Finset ℕ:=
  (Zaa B).filter (fun p => ¬p ∣ a ∧ ¬p ∣ b ∧ ¬p ∣ c)
noncomputable def ZbJ (B a b c:ℕ) (j:ℤ) (n:ℕ):ℝ:=
  (Zae B^(1/2:ℝ))^3 * ∏ p ∈ ZaF B a b c,
    residueWeight (1/2) (0:ZMod p) (n:ZMod p) *
    residueWeight (1/2) (-(j:ZMod p)) (n:ZMod p) *
    residueWeight (1/2) ((b:ZMod p)*(c:ZMod p)⁻¹) (n:ZMod p)
theorem ZhR {a b c N:ℕ} {j:ℤ}
    (B:ℕ) (ha:0 < a) (hb:0 < b) (hc:0 < c)
    (he:(a:ℤ)-b = j*c) (hcop:a.Coprime j.natAbs)
    {n:ℕ} (hn:n ∈ ZaG a b c N j) :
    Zam B (Zaj a b c n) *
      Zam B (n/b) *
      Zam B (((n:ℤ)+j).toNat/a) ≤
      ZbJ B a b c j n:=by
  obtain ⟨hm,hback⟩:=ZbS ha hc he hcop hn
  obtain ⟨_,_,_,hca,hcb⟩:=mem_filter.mp hm
  obtain ⟨hqa,hqb⟩:=ZdU ha hb hc he hcop hn
  have hnb:n = b*(n/b):=(Nat.mul_div_cancel' (mem_filter.mp hn).2.1).symm
  have hend:(n:ℤ)+j = ((a*((b*Zaj a b c n+1)/c):ℕ):ℤ):=by
    have h:=Zcr hc hca hcb he
    rwa [hback] at h
  have hcn:c*n = a*b*Zaj a b c n+b:=by
    calc
      c*n = c*(b*((a*Zaj a b c n+1)/c)):=
        congrArg (fun x:ℕ => c*x) hback.symm
      _ = b*(c*((a*Zaj a b c n+1)/c)):=by ring
      _ = b*(a*Zaj a b c n+1):=by rw [Nat.mul_div_cancel' hca]
      _ = _:=by ring
  have hend' : (n:ℤ)+j = (a:ℤ)*(((n:ℤ)+j).toNat/a:ℕ):=by
    rw [← hqb]
    exact hend
  exact ZhM B (ZaF B a b c)
    (filter_subset _ _) a b c _ _ _ n j
    (fun p hp => (mem_filter.mp hp).2.1)
    (fun p hp => (mem_filter.mp hp).2.2.1)
    (fun p hp => (mem_filter.mp hp).2.2.2) hnb hend' hcn
theorem ZhS (B L:ℕ) (τ C:ℝ)
    (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ)
    (hu : ∀ c,u c ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ a c,v a c ∈ Set.Icc (0:ℝ) 1)
    (a b c:ℕ) (j:ℤ) (n:ℕ) :
    ZaE B L τ C u v a b c j n ≤
      (Zab B c*Zab B a*Zab B b) *
        (Zam B (Zaj a b c n) *
          Zam B (n/b) *
          Zam B (((n:ℤ)+j).toNat/a)):=by
  have hfac (d l:ℕ) (w:ℝ) (hw:w ≤ 1) :
      (Zaf B L τ C d*Zal B L τ C l)*w ≤
        Zab B d*Zam B l:=by
    apply (mul_le_of_le_one_right (mul_nonneg (Zbl B L τ C d)
      (ZaW B L τ C _)) hw).trans
    exact mul_le_mul (Zdv B L τ C d)
      (ZdK B L τ C l)
      (ZaW B L τ C _) (Zaq B d)
  have hC:=hfac c (Zaj a b c n) (u c) (hu c).2
  have hA:=hfac a (n/b) (v a c) (hv a c).2
  have hB:=hfac b (((n:ℤ)+j).toNat/a) (v b c) (hv b c).2
  have hleft:0 ≤ (u c*Zaf B L τ C c *
      Zal B L τ C (Zaj a b c n)) *
      (Zaf B L τ C a*Zal B L τ C (n/b)*v a c):=
    mul_nonneg (mul_nonneg (mul_nonneg (hu c).1 (Zbl B L τ C c))
      (ZaW B L τ C _))
      (mul_nonneg (mul_nonneg (Zbl B L τ C a)
        (ZaW B L τ C _)) (hv a c).1)
  have hA0:=mul_nonneg (mul_nonneg (Zbl B L τ C a)
    (ZaW B L τ C (ZaC B (n/b)))) (hv a c).1
  have hC0:=mul_nonneg (Zaq B c)
    (Zco B (Zaj a b c n))
  have hB0:=mul_nonneg (Zaq B b)
    (Zco B (((n:ℤ)+j).toNat/a))
  have hCA:=mul_le_mul hC hA hA0 hC0
  have hCAB:=mul_le_mul_of_nonneg_right hCA hB0
  unfold ZaE
  calc
    _ ≤ ((Zaf B L τ C c *
        Zal B L τ C (Zaj a b c n))*u c) *
      (Zaf B L τ C a*Zal B L τ C (n/b)*v a c) *
        (Zab B b*Zam B (((n:ℤ)+j).toNat/a)):=by
      have hh:=mul_le_mul_of_nonneg_left hB hleft
      exact hh.trans_eq (by ring)
    _ ≤ _:=by exact hCAB.trans_eq (by ring)
theorem ZhT {B L a b c N:ℕ} (τ C:ℝ)
    (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ)
    (hu : ∀ c,u c ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ a c,v a c ∈ Set.Icc (0:ℝ) 1)
    {j:ℤ} (ha:0 < a) (hb:0 < b) (hc:0 < c)
    (he:(a:ℤ)-b = j*c) (hcop:a.Coprime j.natAbs)
    {n:ℕ} (hn:n ∈ ZaG a b c N j) :
    ZaE B L τ C u v a b c j n ≤
      (Zab B c*Zab B a*Zab B b) *
        ZbJ B a b c j n:=
  (ZhS B L τ C u v hu hv a b c j n).trans
    (mul_le_mul_of_nonneg_left (ZhR B ha hb hc he hcop hn)
      (mul_nonneg (mul_nonneg (Zaq B c) (Zaq B a))
        (Zaq B b)))
theorem ZhU {a b c T N:ℕ} {j:ℤ}
    (ha:0 < a) (hc:0 < c) (he:(a:ℤ)-b = j*c)
    (hcop:a.Coprime j.natAbs) (hbT:b < 2*(T*c))
    {n:ℕ} (hn:n ∈ ZaG a b c N j):n < 2*T*N:=by
  obtain ⟨hm,hback⟩:=ZbS ha hc he hcop hn
  obtain ⟨hmN,ham,_,hca,_⟩:=mem_filter.mp hm
  have hN:0 < N:=Nat.pos_of_ne_zero (by intro h; simp [h] at hmN)
  have hcn:c*n = b*(a*Zaj a b c n+1):=by
    calc
      c*n = c*(b*((a*Zaj a b c n+1)/c)):=
        congrArg (fun x:ℕ => c*x) hback.symm
      _ = b*(c*((a*Zaj a b c n+1)/c)):=by ring
      _ = _:=by rw [Nat.mul_div_cancel' hca]
  have h1:c*n ≤ b*N:=by rw [hcn]; exact Nat.mul_le_mul_left b (by omega)
  have h2:b*N < (2*(T*c))*N:=Nat.mul_lt_mul_of_pos_right hbT hN
  have hh:c*n < c*(2*T*N):=by nlinarith [h1.trans_lt h2]
  exact Nat.lt_of_mul_lt_mul_left hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def ZcP (a b:ℕ) (j:ℤ) (hab:a.Coprime b) :
    ZMod (a*b):=
  (ZMod.chineseRemainder hab).symm (-(j:ZMod a),0)
theorem ZcQ {a b:ℕ} [NeZero a] [NeZero b]
    (hab:a.Coprime b) (j:ℤ) (n:ℕ) :
    (b ∣ n ∧ (a:ℤ) ∣ (n:ℤ)+j) ↔
      (n:ZMod (a*b)) = ZcP a b j hab:=by
  have hn:(ZMod.chineseRemainder hab) (n:ZMod (a*b)) =
      ((n:ZMod a),(n:ZMod b)):=map_natCast _ _
  rw [ZcP,← (ZMod.chineseRemainder hab).apply_eq_iff_eq]
  change _ ↔ (ZMod.chineseRemainder hab) (n:ZMod (a*b)) =
    (ZMod.chineseRemainder hab) ((ZMod.chineseRemainder hab).symm (-(j:ZMod a),0))
  rw [(ZMod.chineseRemainder hab).apply_symm_apply,hn,Prod.mk.injEq]
  rw [ZMod.natCast_eq_zero_iff,← add_eq_zero_iff_eq_neg]
  have he:(n:ZMod a)+(j:ZMod a) = ((n:ℤ)+j:ℤ):=by
    simp only [Int.cast_add,Int.cast_natCast]
  rw [he,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact and_comm
open Classical in
theorem ZhV {a b c:ℕ} [NeZero a] [NeZero b]
    (hab:a.Coprime b) (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    [NeZero (∏ p ∈ P,p)] [∀ p:P,NeZero p.val]
    (hcop:(a*b).Coprime (∏ p ∈ P,p)) (j:ℤ)
    (ha : ∀ p ∈ P,¬p ∣ a) (hb : ∀ p ∈ P,¬p ∣ b) (hc : ∀ p ∈ P,¬p ∣ c)
    (hj : ∀ p ∈ P,(j:ZMod p) ≠ 0) (he:(a:ℤ) = b+j*c) :
    (∑ x:ZMod (a*b*∏ p ∈ P,p),
      (if b ∣ x.val ∧ (a:ℤ) ∣ (x.val:ℤ)+j then (1:ℝ) else 0) *
      ∏ p:P,residueWeight (1/2) (0:ZMod p.val) (x.val:ZMod p.val) *
        residueWeight (1/2) (-(j:ZMod p.val)) (x.val:ZMod p.val) *
        residueWeight (1/2) ((b:ZMod p.val)*(c:ZMod p.val)⁻¹) (x.val:ZMod p.val)) /
        ((a:ℝ)*b*∏ p ∈ P,(p:ℝ)) =
      (1/((a:ℝ)*b)) * ∏ p ∈ P,(1-3/(2*(p:ℝ))):=by
  have hdist (p:P) :
      (0:ZMod p.val) ≠ -(j:ZMod p.val) ∧
      (0:ZMod p.val) ≠ (b:ZMod p.val)*(c:ZMod p.val)⁻¹ ∧
      -(j:ZMod p.val) ≠ (b:ZMod p.val)*(c:ZMod p.val)⁻¹:=by
    let:Fact p.val.Prime:=⟨hP p p.property⟩
    have hne (x:ℕ) (hx : ¬p.val ∣ x):(x:ZMod p.val) ≠ 0:=
      fun h => hx ((ZMod.natCast_eq_zero_iff x p.val).mp h)
    have he' : (a:ZMod p.val) = (b:ZMod p.val)+(j:ZMod p.val)*(c:ZMod p.val):=by
      simpa only [Int.cast_natCast,Int.cast_add,Int.cast_mul] using
        congrArg (fun x:ℤ => (x:ZMod p.val)) he
    simpa only [div_eq_mul_inv] using ZhG (a:ZMod p.val) b c j
      (hne a (ha p p.property)) (hne b (hb p p.property)) (hne c (hc p p.property))
      (hj p p.property) he'
  have h:=ZhJ P hP hcop (ZcP a b j hab)
    (fun p => (0:ZMod p.val)) (fun p => -(j:ZMod p.val))
    (fun p => (b:ZMod p.val)*(c:ZMod p.val)⁻¹)
    (fun p => (hdist p).1) (fun p => (hdist p).2.1) (fun p => (hdist p).2.2)
  simp_rw [← ZcQ hab j] at h
  simpa only [Nat.cast_mul] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
noncomputable def ZaT (B a b c:ℕ) (j:ℤ) (n:ℕ):ℝ:=
  if b ∣ n ∧ (a:ℤ) ∣ (n:ℤ)+j then ZbJ B a b c j n else 0
noncomputable def ZaM (B a b c:ℕ):ℕ:=
  a*b*∏ p ∈ ZaF B a b c,p
noncomputable def graphEdgeMean (B a b c:ℕ):ℝ:=
  (Zae B^(1/2:ℝ))^3 *
    ((1/((a:ℝ)*b)) * ∏ p ∈ ZaF B a b c,(1-3/(2*(p:ℝ))))
theorem ZdX {d q:ℕ} [NeZero q] (hd:d ∣ q) (n:ℕ) :
    (((n:ZMod q).val:ℕ):ZMod d) = (n:ZMod d):=by
  rw [ZMod.val_natCast]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  exact Nat.mod_mod_of_dvd n hd
theorem ZcR {a b:ℕ} (ha:0 < a) (hb:0 < b) (B c:ℕ) :
    0 < ZaM B a b c:=by
  unfold ZaM
  exact Nat.mul_pos (Nat.mul_pos ha hb)
    (prod_pos (fun p hp => (Zah B p (mem_filter.mp hp).1).pos))
theorem ZhW (B a b c:ℕ) :
    (a*b).Coprime (∏ p ∈ ZaF B a b c,p):=by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  have h:=(mem_filter.mp hp).2
  have hprime:=Zah B p (mem_filter.mp hp).1
  exact Nat.Coprime.mul_left (hprime.coprime_iff_not_dvd.mpr h.1).symm
    (hprime.coprime_iff_not_dvd.mpr h.2.1).symm
theorem ZhX {a b:ℕ} [NeZero a] [NeZero b]
    (hab:a.Coprime b) (B c:ℕ) (j:ℤ) (n:ℕ) :
    ZaT B a b c j (n:ZMod (ZaM B a b c)).val =
      ZaT B a b c j n:=by
  classical
  let:NeZero (ZaM B a b c):=
    ⟨(ZcR (NeZero.pos a) (NeZero.pos b) B c).ne'⟩
  have habd:a*b ∣ ZaM B a b c:=dvd_mul_right _ _
  have hind:=ZdX habd n
  have hiff:(b ∣ (n:ZMod (ZaM B a b c)).val ∧
      (a:ℤ) ∣ ((n:ZMod (ZaM B a b c)).val:ℤ)+j) ↔
      (b ∣ n ∧ (a:ℤ) ∣ (n:ℤ)+j):=by
    rw [ZcQ hab,ZcQ hab,hind]
  unfold ZaT
  rw [if_congr hiff rfl rfl]
  split_ifs
  · unfold ZbJ
    congr 1
    apply prod_congr rfl
    intro p hp
    have hpd:p ∣ ZaM B a b c:=
      (dvd_prod_of_mem id hp).trans (dvd_mul_left _ _)
    rw [ZdX hpd]
  · rfl
theorem ZhY {a b:ℕ} [NeZero a] [NeZero b]
    (hab:a.Coprime b) (B c:ℕ) (j:ℤ)
    (hj : ∀ p ∈ ZaF B a b c,(j:ZMod p) ≠ 0)
    (he:(a:ℤ) = b+j*c) :
    letI:NeZero (ZaM B a b c):=
      ⟨(ZcR (NeZero.pos a) (NeZero.pos b) B c).ne'⟩
    (∑ x:ZMod (ZaM B a b c),ZaT B a b c j x.val) /
      (ZaM B a b c:ℝ) = graphEdgeMean B a b c:=by
  classical
  let G:=ZaF B a b c
  have hG : ∀ p ∈ G,p.Prime:=fun p hp => Zah B p (mem_filter.mp hp).1
  let:NeZero (∏ p ∈ G,p):=⟨prod_ne_zero_iff.mpr (fun p hp => (hG p hp).ne_zero)⟩
  let : ∀ p:G,NeZero p.val:=fun p => ⟨(hG p p.property).ne_zero⟩
  have hm:=ZhV hab G hG (ZhW B a b c) j
    (fun p hp => (mem_filter.mp hp).2.1)
    (fun p hp => (mem_filter.mp hp).2.2.1)
    (fun p hp => (mem_filter.mp hp).2.2.2) hj he
  have hprod (n:ℕ) :
      (∏ p:G,residueWeight (1/2) (0:ZMod p.val) (n:ZMod p.val) *
        residueWeight (1/2) (-(j:ZMod p.val)) (n:ZMod p.val) *
        residueWeight (1/2) ((b:ZMod p.val)*(c:ZMod p.val)⁻¹) (n:ZMod p.val)) =
      ∏ p ∈ G,residueWeight (1/2) (0:ZMod p) (n:ZMod p) *
        residueWeight (1/2) (-(j:ZMod p)) (n:ZMod p) *
        residueWeight (1/2) ((b:ZMod p)*(c:ZMod p)⁻¹) (n:ZMod p):=
    G.prod_coe_sort (fun p:ℕ => residueWeight (1/2) (0:ZMod p) (n:ZMod p) *
      residueWeight (1/2) (-(j:ZMod p)) (n:ZMod p) *
      residueWeight (1/2) ((b:ZMod p)*(c:ZMod p)⁻¹) (n:ZMod p))
  simp_rw [hprod] at hm
  unfold ZaT ZbJ ZaM graphEdgeMean
  have hid (n:ℕ) :
      (if b ∣ n ∧ (a:ℤ) ∣ (n:ℤ)+j then
        (Zae B^(1/2:ℝ))^3 *
          ∏ p ∈ G,residueWeight (1/2) (0:ZMod p) (n:ZMod p) *
            residueWeight (1/2) (-(j:ZMod p)) (n:ZMod p) *
            residueWeight (1/2) ((b:ZMod p)*(c:ZMod p)⁻¹) (n:ZMod p)
        else 0) =
      (Zae B^(1/2:ℝ))^3 *
        ((if b ∣ n ∧ (a:ℤ) ∣ (n:ℤ)+j then (1:ℝ) else 0) *
          ∏ p ∈ G,residueWeight (1/2) (0:ZMod p) (n:ZMod p) *
            residueWeight (1/2) (-(j:ZMod p)) (n:ZMod p) *
            residueWeight (1/2) ((b:ZMod p)*(c:ZMod p)⁻¹) (n:ZMod p)):=by
    split_ifs <;> simp
  simp_rw [show ZaF B a b c = G from rfl,hid]
  rw [← mul_sum,mul_div_assoc]
  simpa only [Nat.cast_mul,Nat.cast_prod] using congrArg
    (fun t:ℝ => (Zae B^(1/2:ℝ))^3*t) hm
theorem ZhZ {a b:ℕ} [NeZero a] [NeZero b]
    (hab:a.Coprime b) (B c:ℕ) (j:ℤ)
    (hj : ∀ p ∈ ZaF B a b c,(j:ZMod p) ≠ 0)
    (he:(a:ℤ) = b+j*c) :
    Tendsto (fun N:ℕ => (∑ n ∈ range N,ZaT B a b c j n)/(N:ℝ))
      atTop (𝓝 (graphEdgeMean B a b c)):=by
  let:NeZero (ZaM B a b c):=
    ⟨(ZcR (NeZero.pos a) (NeZero.pos b) B c).ne'⟩
  have h:=Zcl
    (fun x:ZMod (ZaM B a b c) => ZaT B a b c j x.val) 1
  simpa only [pow_one,ZhX hab,
    ZhY hab B c j hj he] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem Zia {B a b c:ℕ} {j:ℤ}
    (hj:j ≠ 0) (hsmall:j.natAbs ≤ Zac B) :
    ∀ p ∈ ZaF B a b c,(j:ZMod p) ≠ 0:=by
  intro p hp hz
  have hdiv:=(ZMod.intCast_zmod_eq_zero_iff_dvd j p).mp hz
  have hnat:p ∣ j.natAbs:=Int.natCast_dvd.mp hdiv
  have hle:=Nat.le_of_dvd (Int.natAbs_pos.mpr hj) hnat
  have hpgt:Zac B < p:=by
    exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2
  omega
theorem Zib {B a b c:ℕ}
    (ha:0 < a) (hb:0 < b) (hc:0 < c) :
    (∏ p ∈ Zaa B\ZaF B a b c,p) ≤ a*b*c:=by
  have hprime : ∀ p ∈ Zaa B\ZaF B a b c,p.Prime:=
    fun p hp => Zah B p (Finset.mem_sdiff.mp hp).1
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos ha hb) hc)
  apply (Zdo _ hprime _).mpr
  intro p hp
  have hnot:=(Finset.mem_sdiff.mp hp).2
  by_cases hpa:p ∣ a
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpa b) c
  by_cases hpb:p ∣ b
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpb a) c
  by_cases hpc:p ∣ c
  · exact dvd_mul_of_dvd_right hpc (a*b)
  exact False.elim (hnot (mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,hpa,hpb,hpc⟩))
theorem Zic (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ a b c:ℕ,0 < a → 0 < b → 0 < c →
      (a:ℝ)*b*c ≤ Real.exp (10*(B:ℝ)) →
        graphEdgeMean B a b c ≤ K/((a:ℝ)*b):=by
  obtain ⟨K,hK,hbound⟩:=ZhQ hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with B hB
  intro a b c ha hb hc hsize
  let S:=Zaa B\ZaF B a b c
  have hS:S ⊆ Zaa B:=sdiff_subset
  have hprod:(∏ p ∈ S,p:ℕ) ≤ Real.exp (10*(B:ℝ)):=by
    have h:=Zib (B:=B) ha hb hc
    have h' : ((∏ p ∈ S,p:ℕ):ℝ) ≤ (a:ℝ)*b*c:=by exact_mod_cast h
    exact h'.trans hsize
  have hSG:Zaa B\S = ZaF B a b c:=
    Finset.sdiff_sdiff_eq_self (filter_subset _ _)
  have h:=hB S hS hprod
  rw [hSG] at h
  unfold graphEdgeMean
  calc
    _ = ((Zae B^(1/2:ℝ))^3 *
        ∏ p ∈ ZaF B a b c,(1-3/(2*(p:ℝ))))/((a:ℝ)*b):=by ring
    _ ≤ K/((a:ℝ)*b):=div_le_div_of_nonneg_right h (by positivity)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem Zid
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C ∧ ∀ B Z j u v w x:ℕ,1 < B → 2 ≤ Z →
      Zac B ≤ Z → δ*B ≤ Real.log Z → j ≠ 0 → u ≤ v → w ≤ x →
      (∑ b ∈ Ico u v,∑ c ∈ Ico w x,
        Zab B b*Zab B c*Zab B (b+j*c)) ≤
      C*((v:ℝ) - u)*((x:ℝ) - w)*Zag 24 j +
        Zat B^3 *
          (2*(((v:ℝ) - u)+((x:ℝ) - w)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^3):=by
  obtain ⟨C,hC,hsieve⟩:=Zfy hFord hM
  obtain ⟨M,hM0,hnorm⟩:=ZeH hM hδ
  refine ⟨C*M^3,by positivity,?_⟩
  intro B Z j u v w x hB hZ hPZ hlog hj huv hwx
  have hnormal:=hnorm B Z hB hPZ hlog
  have hpow:=pow_le_pow_left₀
    (mul_nonneg (Zbj B) (Zdf _ _)) hnormal 3
  have hP (p:ℕ) (hp:p ∈ sievePrimes Z):p.Prime ∧ p ≤ Z ∧ 6 ≤ p:=by
    obtain ⟨hpZ,hp6⟩:=mem_filter.mp hp
    obtain ⟨hpZ,hpp⟩:=Nat.mem_primesLE.mp hpZ
    exact ⟨hpp,hpZ,hp6⟩
  have hs:=hsieve (sievePrimes Z) (ZaP (Zac B)) j u v w x Z hj
    huv hwx hZ hP (fun p _ => ZcD _ p)
  have hprod:(∏ p ∈ sievePrimes Z,(1 - (1 - ZaP (Zac B) p)/p)) =
      Zbk (Zac B) Z:=rfl
  rw [hprod] at hs
  have harea:0 ≤ ((v:ℝ) - u)*((x:ℝ) - w)*Zag 24 j:=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast huv))
      (sub_nonneg.mpr (by exact_mod_cast hwx)))
      (zero_le_one.trans (Zdq (by norm_num) j))
  calc
    _ ≤ ∑ b ∈ Ico u v,∑ c ∈ Ico w x,
        Zat B^3 *
          ZbN (sievePrimes Z) (ZaP (Zac B)) j b c:=
      sum_le_sum (fun b _ => sum_le_sum (fun c _ => ZfA B Z j b c))
    _ = Zat B^3 *
        (∑ b ∈ Ico u v,∑ c ∈ Ico w x,
          ZbN (sievePrimes Z) (ZaP (Zac B)) j b c):=by
      simp_rw [mul_sum]
    _ ≤ Zat B^3 *
        (C*((v:ℝ) - u)*((x:ℝ) - w) *
          Zbk (Zac B) Z^3*Zag 24 j +
          2*(((v:ℝ) - u)+((x:ℝ) - w)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^3):=
      mul_le_mul_of_nonneg_left hs (pow_nonneg (Zbj B) _)
    _ ≤ _:=by
      rw [mul_add]
      apply add_le_add (b:=C*M^3*((v:ℝ) - u)*((x:ℝ) - w)*Zag 24 j) ?_ le_rfl
      calc
        _ = C*(Zat B*Zbk (Zac B) Z)^3 *
            (((v:ℝ) - u)*((x:ℝ) - w)*Zag 24 j):=by ring
        _ ≤ C*M^3*(((v:ℝ) - u)*((x:ℝ) - w)*Zag 24 j):=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) harea
        _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem Zie
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,∀ j u v w x:ℕ,
      j ≠ 0 → u ≤ v → w ≤ x →
      Real.exp (δ*B) ≤ (v:ℝ) - u → Real.exp (δ*B) ≤ (x:ℝ) - w →
      (∑ b ∈ Ico u v,∑ c ∈ Ico w x,
        Zab B b*Zab B c*Zab B (b+j*c)) ≤
        C*((v:ℝ) - u)*((x:ℝ) - w)*Zag 24 j:=by
  obtain ⟨C,hC,hbound⟩:=Zid hFord hM
    (by linarith:0 < (δ/8)/2)
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [Zdg (by linarith:0 < δ/8),
    ZfD hδ,eventually_gt_atTop 1] with B hcut herror hB
  intro j u v w x hj huv hwx hL hH
  have h:=hbound B (sieveCutoff (δ/8) B) j u v w x hB hcut.1 hcut.2.1 hcut.2.2.1 hj huv hwx
  have herr:=herror ((v:ℝ) - u) ((x:ℝ) - w) hL hH
  have harea:0 ≤ ((v:ℝ) - u)*((x:ℝ) - w):=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast huv)) (sub_nonneg.mpr (by exact_mod_cast hwx))
  calc
    _ ≤ C*((v:ℝ) - u)*((x:ℝ) - w)*Zag 24 j +
        ((v:ℝ) - u)*((x:ℝ) - w):=h.trans (add_le_add le_rfl herr)
    _ ≤ C*((v:ℝ) - u)*((x:ℝ) - w)*Zag 24 j +
        (((v:ℝ) - u)*((x:ℝ) - w))*Zag 24 j:=
      add_le_add le_rfl (le_mul_of_one_le_right harea (Zdq (by norm_num) j))
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def Zbv (B j:ℕ) (bc:ℕ × ℕ):ℝ:=
  (Zab B bc.1*Zab B bc.2 *
    Zab B (bc.1+j*bc.2))/((bc.1:ℝ)*(bc.1+j*bc.2))
theorem ZdY (B j:ℕ) (bc:ℕ × ℕ) :
    0 ≤ Zbv B j bc:=
  div_nonneg (mul_nonneg (mul_nonneg (Zaq B bc.1)
    (Zaq B bc.2)) (Zaq B (bc.1+j*bc.2)))
    (by positivity)
theorem Zif
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,
      ∀ T k j:ℕ,0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      k ∈ Ico B (4*B) → j ≠ 0 →
      (∑ bc ∈ Zbs T k,Zbv B j bc) ≤
        (3*C/(T:ℝ))*Zag 24 j:=by
  obtain ⟨C,hC,hbound⟩:=Zie hFord hM (δ:=1/2) (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,Zdw] with B hB hscale
  intro T k j hT hTsize hk hj
  let q:ℕ:=2^k
  have hq:0 < q:=by dsimp [q]; positivity
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hqr:(0:ℝ) < q:=by exact_mod_cast hq
  have hlow:Real.exp ((1/2:ℝ)*B) ≤ (q:ℝ):=(hscale T k hTsize hk).1
  have huv:T*q ≤ 4*T*q:=by nlinarith
  have hwx:q ≤ 2*q:=by omega
  have hlong₁:Real.exp ((1/2:ℝ)*B) ≤ (4*T*q:ℕ) - (T*q:ℝ):=by
    push_cast
    have hT1:(1:ℝ) ≤ T:=by exact_mod_cast hT
    nlinarith
  have hlong₂:Real.exp ((1/2:ℝ)*B) ≤ (2*q:ℕ) - (q:ℝ):=by
    push_cast
    linarith
  have hb:=hB j (T*q) (4*T*q) q (2*q) hj huv hwx (by simpa only [Nat.cast_mul] using hlong₁) hlong₂
  have hD:(0:ℝ) < (T*q:ℝ)^2:=sq_pos_of_pos (mul_pos hTr hqr)
  calc
    _ ≤ (∑ bc ∈ Zbs T k,
        Zab B bc.1*Zab B bc.2 *
          Zab B (bc.1+j*bc.2))/(T*q:ℝ)^2:=by
      rw [sum_div]
      apply sum_le_sum
      intro bc hbc
      have hbc':=mem_Ico.mp (mem_product.mp hbc).1
      have hlo:(T*q:ℝ) ≤ bc.1:=by exact_mod_cast hbc'.1
      have hhi:(T*q:ℝ) ≤ (bc.1+j*bc.2:ℕ):=by
        exact_mod_cast (hbc'.1.trans (Nat.le_add_right _ _))
      have hden:(T*q:ℝ)^2 ≤ (bc.1:ℝ)*(bc.1+j*bc.2:ℕ):=by
        simpa only [pow_two] using mul_le_mul hlo hhi (mul_pos hTr hqr).le
          (by positivity:(0:ℝ) ≤ bc.1)
      simp only [Nat.cast_add,Nat.cast_mul] at hden
      exact div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg (Zaq B bc.1)
          (Zaq B bc.2)) (Zaq B (bc.1+j*bc.2))) hD hden
    _ ≤ (C*((4*T*q:ℕ)-(T*q:ℝ))*((2*q:ℕ)-(q:ℝ))*Zag 24 j) /
        (T*q:ℝ)^2:=by
      apply div_le_div_of_nonneg_right _ hD.le
      simpa only [Zbs,q,sum_product,Nat.cast_mul,Nat.cast_ofNat] using hb
    _ = (3*C/(T:ℝ))*Zag 24 j:=by
      push_cast
      field_simp
      ring
theorem Zig
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,
      ∀ T j:ℕ,0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) → j ≠ 0 →
      (∑ bc ∈ Zbm B T,Zbv B j bc) ≤
        C*(B:ℝ)/(T:ℝ)*Zag 24 j:=by
  obtain ⟨C,hC,hbox⟩:=Zif hFord hM
  refine ⟨9*C,by positivity,?_⟩
  filter_upwards [hbox] with B hB
  intro T j hT hTsize hj
  calc
    _ ≤ ∑ bc ∈ ZcH B T,Zbv B j bc:=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun bc _ _ => ZdY B j bc)
    _ = ∑ k ∈ Ico B (4*B),
        ∑ bc ∈ Zbs T k,Zbv B j bc:=by
      apply sum_biUnion
      intro k hk l hl hkl
      exact ZfH T hkl
    _ ≤ ∑ _k ∈ Ico B (4*B),(3*C/(T:ℝ))*Zag 24 j:=
      sum_le_sum (fun k hk => hB T k j hT hTsize hk hj)
    _ = (9*C)*(B:ℝ)/(T:ℝ)*Zag 24 j:=by
      have hcard:(Ico B (4*B)).card = 3*B:=by simp; omega
      rw [sum_const,hcard,nsmul_eq_mul]
      push_cast
      ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem Zih (B a b c:ℕ) (j:ℤ) (n:ℕ) :
    0 ≤ ZbJ B a b c j n:=by
  unfold ZbJ
  apply mul_nonneg
  · have hR:0 ≤ Zae B:=by unfold Zae; positivity
    exact pow_nonneg (Real.rpow_nonneg hR _) _
  · exact prod_nonneg (fun p _ => mul_nonneg
      (mul_nonneg (Zbr _ _ (by norm_num))
        (Zbr _ _ (by norm_num))) (Zbr _ _ (by norm_num)))
theorem Zii (B a b c:ℕ) (j:ℤ) (n:ℕ) :
    0 ≤ ZaT B a b c j n:=by
  classical
  unfold ZaT
  split_ifs
  · exact Zih B a b c j n
  · rfl
theorem Zij {B L T a b c:ℕ} (τ C:ℝ)
    (u:ℕ → ℝ) (hu : ∀ d,u d ∈ Set.Icc (0:ℝ) 1)
    {j:ℤ} (ha:0 < a) (hb:0 < b) (hc:0 < c)
    (he:(a:ℤ)-b = j*c) (hcop:a.Coprime j.natAbs) (N:ℕ) :
    (∑ n ∈ ZaG a b c N j,
      ZaE B L τ C u (Zai T) a b c j n) ≤
    (Zab B c*Zab B a*Zab B b) *
      ∑ n ∈ range (2*T*N),ZaT B a b c j n:=by
  classical
  let w:=ZaE B L τ C u (Zai T) a b c j
  let E:=ZaG a b c N j
  have hsupport (n:ℕ) (hn:n ∈ E) (hw:w n ≠ 0):n < 2*T*N:=by
    have hv:Zai T b c ≠ 0:=by
      intro hv
      apply hw
      simp only [w,ZaE,hv,mul_zero]
    exact ZhU ha hc he hcop (ZdO hv).2 hn
  have hfilter:(∑ n ∈ E,w n) = ∑ n ∈ E.filter (fun n => n < 2*T*N),w n:=by
    rw [sum_filter]
    apply sum_congr rfl
    intro n hn
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (hsupport n hn hne)
  rw [show (∑ n ∈ ZaG a b c N j,
      ZaE B L τ C u (Zai T) a b c j n) =
      ∑ n ∈ E.filter (fun n => n < 2*T*N),w n from hfilter]
  rw [mul_sum]
  apply (sum_le_sum (fun n hn => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg (fun n hn => mem_range.mpr (mem_filter.mp hn).2)
      (fun n _ _ => mul_nonneg (mul_nonneg (mul_nonneg (Zaq B c)
        (Zaq B a)) (Zaq B b))
        (Zii B a b c j n)))
  have hn':=(mem_filter.mp hn).1
  have hbnd:=ZhT (B:=B) (L:=L) τ C u (Zai T)
    hu (fun _ _ => Zbz _) ha hb hc he hcop hn'
  have hcong:=(mem_filter.mp hn').2
  have hcong' : b ∣ n ∧ (a:ℤ) ∣ (n:ℤ)+j:=⟨hcong.1,hcong.2.1⟩
  simpa only [w,ZaT,if_pos hcong'] using hbnd
theorem Zik {f:ℕ → ℝ} {μ:ℝ}
    (h:Tendsto (fun N => (∑ n ∈ range N,f n)/(N:ℝ)) atTop (𝓝 μ))
    {k:ℕ} (hk:0 < k) :
    Tendsto (fun N => (∑ n ∈ range (k*N),f n)/(N:ℝ)) atTop (𝓝 ((k:ℝ)*μ)):=by
  have htop:Tendsto (fun N:ℕ => k*N) atTop atTop:=
    tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N hk) tendsto_id
  have ht:=(h.comp htop).const_mul (k:ℝ)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  dsimp only [Function.comp_def]
  have hkr:(k:ℝ) ≠ 0:=by exact_mod_cast hk.ne'
  have hNr:(N:ℝ) ≠ 0:=by exact_mod_cast hN.ne'
  push_cast
  field_simp
theorem Zil {a b T:ℕ} [NeZero a] [NeZero b]
    (hT:0 < T) (hab:a.Coprime b) (B c:ℕ) (j:ℤ)
    (hj : ∀ p ∈ ZaF B a b c,(j:ZMod p) ≠ 0)
    (he:(a:ℤ) = b+j*c) :
    Tendsto (fun N:ℕ =>
      (Zab B c*Zab B a*Zab B b) *
        (∑ n ∈ range (2*T*N),ZaT B a b c j n)/(N:ℝ))
      atTop (𝓝 ((Zab B c*Zab B a*Zab B b) *
        (2*(T:ℝ))*graphEdgeMean B a b c)):=by
  have h:=(Zik (ZhZ hab B c j hj he)
    (Nat.mul_pos (by norm_num:0 < 2) hT)).const_mul
      (Zab B c*Zab B a*Zab B b)
  simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc,mul_assoc] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def ZbU (i:GraphCoefficientTriple):ℕ × ℕ:=
  (∏ p ∈ i.2.2,p,∏ p ∈ i.1,p)
open Classical in
noncomputable def ZaJ (B T:ℕ) (j:ℤ):Finset GraphCoefficientTriple:=
  (ZaI B T).filter (fun i => Zan i = j ∧
    (∏ p ∈ i.2.1,p,∏ p ∈ i.1,p) ∈ Zbm B T ∧
    ZbU i ∈ Zbm B T)
theorem ZbD {B T:ℕ} {i:GraphCoefficientTriple}
    (hi:i ∈ ZaI B T) :
    i.1 ⊆ Zaa B ∧ i.2.1 ⊆ Zaa B ∧ i.2.2 ⊆ Zaa B:=by
  classical
  have h:=mem_product.mp (mem_filter.mp hi).1
  exact ⟨mem_powerset.mp h.1,mem_powerset.mp (mem_product.mp h.2).1,
    mem_powerset.mp (mem_product.mp h.2).2⟩
theorem Zim {B T j:ℕ} {i:GraphCoefficientTriple}
    (hi:i ∈ ZaJ B T (j:ℤ)) :
    (∏ p ∈ i.2.1,p) = (∏ p ∈ i.2.2,p)+j*(∏ p ∈ i.1,p):=by
  classical
  have h:=(mem_filter.mp (mem_filter.mp hi).1).2.2.2.2.1
  change ((∏ p ∈ i.2.1,p:ℕ):ℤ)-(∏ p ∈ i.2.2,p:ℕ) =
    Zan i*(∏ p ∈ i.1,p:ℕ) at h
  rw [(mem_filter.mp hi).2.1] at h
  have h' : ((∏ p ∈ i.2.1,p:ℕ):ℤ) =
      (∏ p ∈ i.2.2,p:ℕ)+(j:ℤ)*(∏ p ∈ i.1,p:ℕ):=by linarith
  exact_mod_cast h'
theorem Zin {B T:ℕ} (j:ℤ) :
    Set.InjOn ZbU (ZaJ B T j:Set GraphCoefficientTriple):=by
  classical
  intro i hi k hk hik
  have hi':=(mem_filter.mp hi).1
  have hk':=(mem_filter.mp hk).1
  have his:=ZbD hi'
  have hks:=ZbD hk'
  have hD:(∏ p ∈ i.1,p) = ∏ p ∈ k.1,p:=congrArg Prod.snd hik
  have hE:(∏ p ∈ i.2.2,p) = ∏ p ∈ k.2.2,p:=congrArg Prod.fst hik
  have hei:=(mem_filter.mp hi').2.2.2.2.1
  have hek:=(mem_filter.mp hk').2.2.2.2.1
  change ((∏ p ∈ i.2.1,p:ℕ):ℤ)-(∏ p ∈ i.2.2,p:ℕ) =
    Zan i*(∏ p ∈ i.1,p:ℕ) at hei
  change ((∏ p ∈ k.2.1,p:ℕ):ℤ)-(∏ p ∈ k.2.2,p:ℕ) =
    Zan k*(∏ p ∈ k.1,p:ℕ) at hek
  rw [(mem_filter.mp hi).2.1,hD,hE] at hei
  rw [(mem_filter.mp hk).2.1] at hek
  have hA:(∏ p ∈ i.2.1,p) = ∏ p ∈ k.2.1,p:=by
    have h:((∏ p ∈ i.2.1,p:ℕ):ℤ) = (∏ p ∈ k.2.1,p:ℕ):=by linarith
    exact_mod_cast h
  apply Prod.ext
  · exact ZbY (Zah B) his.1 hks.1 hD
  · exact Prod.ext (ZbY (Zah B) his.2.1 hks.2.1 hA)
      (ZbY (Zah B) his.2.2 hks.2.2 hE)
theorem Zio {B T j:ℕ} :
    (∑ i ∈ ZaJ B T (j:ℤ),
      (Zab B (∏ p ∈ i.1,p)*Zab B (∏ p ∈ i.2.1,p) *
        Zab B (∏ p ∈ i.2.2,p)) /
          (((∏ p ∈ i.2.1,p:ℕ):ℝ)*(∏ p ∈ i.2.2,p:ℕ))) ≤
      ∑ bc ∈ Zbm B T,Zbv B j bc:=by
  classical
  have hinj:=Zin (B:=B) (T:=T) (j:ℤ)
  have hsub:(ZaJ B T (j:ℤ)).image ZbU ⊆
      Zbm B T:=by
    intro bc hbc
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hbc
    exact (mem_filter.mp hi).2.2.2
  calc
    _ = ∑ i ∈ ZaJ B T (j:ℤ),
        Zbv B j (ZbU i):=by
      apply sum_congr rfl
      intro i hi
      rw [Zim hi]
      unfold Zbv ZbU
      push_cast
      ring
    _ = ∑ bc ∈ (ZaJ B T (j:ℤ)).image ZbU,
        Zbv B j bc:=(sum_image hinj).symm
    _ ≤ _:=sum_le_sum_of_subset_of_nonneg hsub
      (fun bc _ _ => ZdY B j bc)
theorem Zip
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,
      ∀ T j:ℕ,0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) → j ≠ 0 →
      (∑ i ∈ ZaJ B T (j:ℤ),
        (Zab B (∏ p ∈ i.1,p)*Zab B (∏ p ∈ i.2.1,p) *
          Zab B (∏ p ∈ i.2.2,p)) /
            (((∏ p ∈ i.2.1,p:ℕ):ℝ)*(∏ p ∈ i.2.2,p:ℕ))) ≤
        C*(B:ℝ)/(T:ℝ)*Zag 24 j:=by
  obtain ⟨C,hC,hbound⟩:=Zig hFord hM
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with B hB
  intro T j hT hTs hj
  exact Zio.trans (hB T j hT hTs hj)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem Ziq {B L T:ℕ} (hB:0 < B) (hT:0 < T)
    (τ C:ℝ) {i:GraphCoefficientTriple} {j:ℤ}
    (hi:i ∈ ZaI B T) (hlag:Zan i = j)
    {n:ℕ} (hw:Zbg B L τ C T i n ≠ 0) :
    i ∈ ZaJ B T j:=by
  classical
  let a:=∏ p ∈ i.2.1,p
  let b:=∏ p ∈ i.2.2,p
  let c:=∏ p ∈ i.1,p
  have hzero (hu:Zax B c = 0):False:=by
    apply hw
    simp only [Zbg,ZaE]
    change (Zax B c*_*_)*_*_ = 0
    rw [hu,zero_mul,zero_mul,zero_mul,zero_mul]
  have hza (hu:Zai T a c = 0):False:=by
    apply hw
    simp only [Zbg,ZaE]
    change _*(_*_*Zai T a c)*_ = 0
    rw [hu,mul_zero,mul_zero,zero_mul]
  have hzb (hu:Zai T b c = 0):False:=by
    apply hw
    simp only [Zbg,ZaE]
    change _*(_*_*Zai T b c) = 0
    rw [hu,mul_zero,mul_zero]
  have hpa:(a,c) ∈ Zbm B T:=by
    by_contra hn
    have hs:=ZdD hB hT a c hn
    exact (mul_ne_zero hzero hza) hs
  have hpb:(b,c) ∈ Zbm B T:=by
    by_contra hn
    have hs:=ZdD hB hT b c hn
    exact (mul_ne_zero hzero hzb) hs
  exact mem_filter.mpr ⟨hi,hlag,hpa,hpb⟩
theorem Zir {B T N:ℕ} {i:GraphCoefficientTriple}
    (hi:i ∈ ZaI B T) {n:ℕ} (hn:n ∈ Zbb N i) :
    (∏ p ∈ i.2.1,p).Coprime (∏ p ∈ i.1,p):=by
  classical
  have hs:=ZbD hi
  have ha:0 < ∏ p ∈ i.2.1,p:=
    prod_pos (fun p hp => (Zah B p (hs.2.1 hp)).pos)
  have hc:0 < ∏ p ∈ i.1,p:=
    prod_pos (fun p hp => (Zah B p (hs.1 hp)).pos)
  have hg:=(mem_filter.mp hi).2
  have hm:=(ZbS ha hc hg.2.2.2.1 hg.2.2.2.2 hn).1
  exact (ZcO (mem_filter.mp hm).2.2.2.1).1
open Classical in
noncomputable def ZbE (B T:ℕ) (j:ℤ):Finset GraphCoefficientTriple:=
  (ZaJ B T j).filter fun i =>
    (∏ p ∈ i.2.1,p).Coprime (∏ p ∈ i.1,p)
theorem Zis :
    ∀ᶠ B:ℕ in atTop,∀ T:ℕ,0 < T →
      (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) → ∀ j:ℤ,
      ∀ i ∈ ZaJ B T j,
        ((∏ p ∈ i.2.1,p:ℕ):ℝ)*(∏ p ∈ i.2.2,p:ℕ)*(∏ p ∈ i.1,p:ℕ) ≤
          Real.exp (10*(B:ℝ)):=by
  filter_upwards [ZfK] with B hB
  intro T hT hTs j i hi
  have h:=(mem_filter.mp hi).2
  have ha:=hB T _ _ hT hTs h.2.1
  have hb:=hB T _ _ hT hTs h.2.2
  calc
    _ ≤ Real.exp ((16/5:ℝ)*B)*Real.exp ((16/5:ℝ)*B)*Real.exp ((16/5:ℝ)*B):=by
      gcongr
      exacts [ha.1,hb.1,ha.2]
    _ = Real.exp ((48/5:ℝ)*B):=by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (10*(B:ℝ)):=Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) B])
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def ZaN (S:Finset ℕ) (m:ℕ):ℝ:=
  ∑ D ∈ S.powerset.filter (fun D => D.card ≤ m),(-1:ℝ)^D.card
theorem Zit (S:Finset ℕ) (m:ℕ) :
    ZaN S m = ∑ k ∈ range (m+1),(-1:ℝ)^k*(S.card.choose k):=by
  classical
  have hf:=sum_fiberwise_of_maps_to (g:=Finset.card)
    (s:=S.powerset.filter (fun D => D.card ≤ m)) (t:=range (m+1))
    (fun D hD => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hD).2))
    (fun D => (-1:ℝ)^D.card)
  rw [ZaN,← hf]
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
theorem ZcS (S:Finset ℕ) (r:ℕ) :
    ZaN S (2*r) = if S = ∅ then 1 else ((S.card-1).choose (2*r):ℝ):=by
  classical
  rw [Zit]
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
theorem ZdZ (S:Finset ℕ) (r:ℕ):0 ≤ ZaN S (2*r):=by
  rw [ZcS]
  split_ifs <;> positivity
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem Ziu (S:Finset ℕ) (r:ℕ) :
    ZaN S (2*r) ≤ (if S = ∅ then 1 else 0)+(4:ℝ)^S.card/(4:ℝ)^r:=by
  classical
  rw [ZcS]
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
  ∑ E ∈ P.powerset,Zak P g E*ZaN E (2*r)
theorem brunMean_le (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p ≤ 1) {B:ℝ} (hB : ∑ p ∈ P,g p ≤ B) :
    brunMean P g r ≤ (∏ p ∈ P,(1-g p))+Real.exp (3*B)/(4:ℝ)^r:=by
  classical
  have he:(∑ E ∈ P.powerset,Zak P g E*(if E = ∅ then 1 else 0)) =
      ∏ p ∈ P,(1-g p):=by
    rw [sum_eq_single ∅]
    · simp [Zak]
    · intro E _ hE
      simp [hE]
    · simp
  have hm:(∑ E ∈ P.powerset,Zak P g E*(4:ℝ)^E.card) =
      ∏ p ∈ P,(1+3*g p):=by
    simpa only [prod_const,show ∀ p,1-g p+g p*4 = 1+3*g p by intro p; ring] using
      Zcy P g (fun _ => 4)
  have hp:(∏ p ∈ P,(1+3*g p)) ≤ Real.exp (3*B):=by
    calc
      _ ≤ ∏ p ∈ P,Real.exp (3*g p):=Finset.prod_le_prod
        (fun p hp => by linarith [(hg p hp).1])
        (fun p _ => by simpa only [add_comm] using Real.add_one_le_exp (3*g p))
      _ = Real.exp (3*∑ p ∈ P,g p):=by rw [mul_sum,Real.exp_sum]
      _ ≤ _:=Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ ∑ E ∈ P.powerset,Zak P g E *
        ((if E = ∅ then 1 else 0)+(4:ℝ)^E.card/(4:ℝ)^r):=by
      apply sum_le_sum
      intro E hE
      exact mul_le_mul_of_nonneg_left (Ziu E r)
        (Zcg (mem_powerset.mp hE) hg)
    _ = (∏ p ∈ P,(1-g p))+(∏ p ∈ P,(1+3*g p))/(4:ℝ)^r:=by
      simp only [mul_add,← mul_div_assoc,sum_add_distrib,← sum_div,he,hm]
    _ ≤ _:=add_le_add le_rfl (div_le_div_of_nonneg_right hp (pow_nonneg (by norm_num:(0:ℝ) ≤ 4) r))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem Zea (P E:Finset ℕ) (m:ℕ) :
    ZaN (P ∩ E) m = ∑ D ∈ P.powerset.filter (fun D => D.card ≤ m),
      if D ⊆ E then (-1:ℝ)^D.card else 0:=by
  classical
  rw [ZaN,← sum_filter]
  apply sum_congr
  · ext D
    simp only [mem_filter,mem_powerset,subset_inter_iff]
    tauto
  · intros; rfl
theorem brunMean_eq (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ) :
    brunMean P g r = ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2*r),
      (-1:ℝ)^D.card * ∏ p ∈ D,g p:=by
  classical
  have he (E:Finset ℕ) (hE:E ∈ P.powerset):E = P ∩ E:=by
    symm
    exact inter_eq_right.mpr (mem_powerset.mp hE)
  have hexp (E:Finset ℕ) (hE:E ∈ P.powerset):ZaN E (2*r) =
      ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2*r),
        if D ⊆ E then (-1:ℝ)^D.card else 0:=
    (congrArg (fun T => ZaN T (2*r)) (he E hE)).trans (Zea P E (2*r))
  unfold brunMean
  rw [sum_congr rfl (fun E hE => congrArg (fun t => Zak P g E*t) (hexp E hE))]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  calc
    _ = (-1:ℝ)^D.card * ∑ E ∈ P.powerset,
        if D ⊆ E then Zak P g E else 0:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro E _
      split_ifs <;> ring
    _ = _:=by rw [ZhC P D g (mem_powerset.mp (mem_filter.mp hD).1)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def ZaU {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (r:ι → ℕ):Finset (ι → Finset ℕ):=by
  classical
  exact Fintype.piFinset (fun i => (P i).powerset.filter (fun D => D.card ≤ 2*r i))
noncomputable def Zau {ι:Type*} [Fintype ι] (D:ι → Finset ℕ):Finset ℕ:=
  univ.biUnion D
noncomputable def brunBlockSign {ι:Type*} [Fintype ι] (D:ι → Finset ℕ):ℝ:=
  ∏ i,(-1:ℝ)^(D i).card
theorem Zce {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (D:ι → Finset ℕ):D ∈ ZaU P r ↔ ∀ i,D i ⊆ P i ∧ (D i).card ≤ 2*r i:=by
  classical
  simp only [ZaU,Fintype.mem_piFinset,mem_filter,mem_powerset]
theorem Ziv {ι:Type*} [Fintype ι] (D:ι → Finset ℕ) : |brunBlockSign D| = 1:=by
  simp [brunBlockSign,abs_prod,abs_pow]
theorem Zeb {ι:Type*} [Fintype ι] (P D:ι → Finset ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (hD : ∀ i,D i ⊆ P i) (i:ι) :
    Zau D ∩ P i = D i:=by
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
theorem Ziw {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) :
    Set.InjOn Zau (ZaU P r:Set (ι → Finset ℕ)):=by
  intro D hD F hF he
  funext i
  rw [← Zeb P D hP (fun i => (Zce P r D).mp hD i |>.1),
    ← Zeb P F hP (fun i => (Zce P r F).mp hF i |>.1),he]
theorem Zix {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (E:Finset ℕ):Zay (Zau P) E ≤
      ∏ i,ZaN (P i ∩ E) (2*r i):=by
  classical
  by_cases hd:Disjoint (Zau P) E
  · have he (i:ι):P i ∩ E = ∅:=by
      apply disjoint_iff_inter_eq_empty.mp
      apply disjoint_left.mpr
      intro p hp hpe
      exact disjoint_left.mp hd (mem_biUnion.mpr ⟨i,mem_univ i,hp⟩) hpe
    simp [Zay,hd,he,ZcS]
  · simp only [Zay,hd,ite_false]
    exact prod_nonneg (fun i _ => ZdZ _ _)
theorem Ziy {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (E:Finset ℕ) :
    (∏ i,ZaN (P i ∩ E) (2*r i)) =
      ∑ D ∈ ZaU P r,if Zau D ⊆ E then brunBlockSign D else 0:=by
  classical
  simp_rw [Zea]
  rw [prod_univ_sum]
  unfold ZaU
  apply sum_congr rfl
  intro D _
  rw [Fintype.prod_ite_zero]
  have he:(∀ i,D i ⊆ E) ↔ Zau D ⊆ E:=by
    simp only [Zau,biUnion_subset,mem_univ,forall_true_left]
  simp only [he,brunBlockSign]
theorem Ziz {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (g:ℕ → ℝ) :
    (∑ D ∈ ZaU P r,brunBlockSign D * ∏ p ∈ Zau D,g p) =
      ∏ i,brunMean (P i) g (r i):=by
  classical
  simp_rw [brunMean_eq]
  rw [prod_univ_sum]
  unfold ZaU
  apply sum_congr rfl
  intro D hD
  have hDP (i:ι):D i ⊆ P i:=((Zce P r D).mp hD i).1
  have hd:(↑(univ:Finset ι):Set ι).PairwiseDisjoint D:=by
    intro i _ j _ hij
    exact (hP hij).mono (hDP i) (hDP j)
  rw [Zau,prod_biUnion hd,brunBlockSign,← prod_mul_distrib]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ZiA {P Q E:Finset ℕ} (hQP:Q ⊆ P) :
    Zay P E ≤ Zay Q E:=by
  classical
  by_cases h:Disjoint P E
  · simp [Zay,h,h.mono_left hQP]
  · simp only [Zay,h,ite_false]
    split_ifs <;> norm_num
theorem ZiB {X ι:Type*} [Fintype X] [Fintype ι]
    (P:ι → Finset ℕ) (r:ι → ℕ) (E:X → Finset ℕ) (w:X → ℝ) :
    (∑ x,w x * ∏ i,ZaN (P i ∩ E x) (2*r i)) =
      ∑ D ∈ ZaU P r,brunBlockSign D*Zci E w (Zau D):=by
  classical
  simp_rw [Ziy,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [Zci,mul_sum]
  apply sum_congr rfl
  intro x _
  split_ifs <;> ring
theorem ZiC {X ι:Type*} [Fintype X] [Fintype ι]
    (Q:Finset ℕ) (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (hPQ : ∀ i,P i ⊆ Q)
    (E:X → Finset ℕ) (w:X → ℝ) (hw : ∀ x,0 ≤ w x)
    (M z:ℝ) (g:ℕ → ℝ)
    (hcut : ∀ D ∈ ZaU P r,(∏ p ∈ Zau D,p:ℕ) ≤ z) :
    (∑ x,w x*Zay Q (E x)) ≤
      M*(∏ i,brunMean (P i) g (r i)) +
      ∑ D ∈ Q.powerset.filter (fun D => (∏ p ∈ D,p:ℕ) ≤ z),|ZaK E w M g D|:=by
  classical
  have hUQ:Zau P ⊆ Q:=by
    intro p hp
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
    exact hPQ i hi
  calc
    _ ≤ ∑ x,w x * ∏ i,ZaN (P i ∩ E x) (2*r i):=by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      exact (ZiA hUQ).trans (Zix P r (E x))
    _ = M*(∏ i,brunMean (P i) g (r i)) +
        ∑ D ∈ ZaU P r,brunBlockSign D*ZaK E w M g (Zau D):=by
      rw [ZiB,← Ziz P r hP,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro D _
      rw [ZaK]
      ring
    _ ≤ M*(∏ i,brunMean (P i) g (r i)) +
        ∑ D ∈ ZaU P r,|ZaK E w M g (Zau D)|:=by
      apply add_le_add le_rfl
      apply sum_le_sum
      intro D _
      calc
        _ ≤ |brunBlockSign D*ZaK E w M g (Zau D)|:=le_abs_self _
        _ = _:=by rw [abs_mul,Ziv,one_mul]
    _ ≤ _:=by
      apply add_le_add le_rfl
      refine le_trans (b:=∑ D ∈ (ZaU P r).image Zau,
        |ZaK E w M g D|) ?_ ?_
      · rw [Finset.sum_image (Ziw P r hP)]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro F hF
        obtain ⟨D,hD,rfl⟩:=mem_image.mp hF
        apply mem_filter.mpr
        refine ⟨mem_powerset.mpr ?_,hcut D hD⟩
        intro p hp
        obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
        exact hPQ i (((Zce P r D).mp hD i).1 hi)
      · intro D _ _
        exact abs_nonneg _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ZiD (P:Finset ℕ) (g:ℕ → ℝ)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) :
    (∑ p ∈ P,g p) ≤ Real.log (∏ p ∈ P,(1-g p)⁻¹):=by
  rw [Real.log_prod (fun p hp => inv_ne_zero (by linarith [(hg p hp).2]))]
  apply sum_le_sum
  intro p hp
  rw [Real.log_inv]
  have h:=Real.log_le_sub_one_of_pos (show 0 < 1-g p by linarith [(hg p hp).2])
  linarith
theorem ZiE (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p ≤ 1):0 ≤ brunMean P g r:=by
  classical
  apply sum_nonneg
  intro E hE
  exact mul_nonneg (Zcg (mem_powerset.mp hE) hg)
    (ZdZ E r)
theorem ZiF (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) {B:ℝ}
    (hB:(∏ p ∈ P,(1-g p)⁻¹) ≤ Real.exp B) :
    brunMean P g r ≤ (∏ p ∈ P,(1-g p))*(1+Real.exp (4*B)/(4:ℝ)^r):=by
  have hpos:0 < ∏ p ∈ P,(1-g p):=prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hsum:(∑ p ∈ P,g p) ≤ B:=by
    apply (ZiD P g hg).trans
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
      brunMean_le P g r (fun p hp => ⟨(hg p hp).1,(hg p hp).2.le⟩) hsum
    _ ≤ (∏ p ∈ P,(1-g p))+((∏ p ∈ P,(1-g p))*Real.exp (4*B))/(4:ℝ)^r:=
      add_le_add le_rfl (div_le_div_of_nonneg_right he (by positivity))
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ZiG (N:ℕ) :
    (∑ j ∈ range N,((j:ℝ)+1)/(2:ℝ)^j) = 4-2*((N:ℝ)+2)/(2:ℝ)^N:=by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    push_cast
    field_simp
    ring
theorem ZiH (N:ℕ) :
    (∑ j ∈ range N,((j:ℝ)+1)/(2:ℝ)^j) ≤ 4:=by
  rw [ZiG]
  have:0 ≤ 2*((N:ℝ)+2)/(2:ℝ)^N:=by positivity
  linarith
theorem ZiI (N:ℕ) :
    (∑ j ∈ range N,1/(4:ℝ)^(j+1)) = (1-1/(4:ℝ)^N)/3:=by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    field_simp
    ring
theorem ZiJ (N:ℕ):(∑ j ∈ range N,1/(4:ℝ)^(j+1)) ≤ 1:=by
  rw [ZiI]
  have:0 ≤ 1/(4:ℝ)^N:=by positivity
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ZiK {ι:Type*} [Fintype ι] (e:ι → ℝ)
    (he : ∀ i,0 ≤ e i):(∏ i,(1+e i)) ≤ Real.exp (∑ i,e i):=by
  calc
    _ ≤ ∏ i,Real.exp (e i):=Finset.prod_le_prod (fun i _ => by linarith [he i])
      (fun i _ => by simpa only [add_comm] using Real.add_one_le_exp (e i))
    _ = _:=(Real.exp_sum _ _).symm
theorem ZiL (N:ℕ):(∑ i:Fin N,1/(4:ℝ)^(i.val+1)) ≤ 1:=by
  rw [Fin.sum_univ_eq_sum_range (fun j:ℕ => 1/(4:ℝ)^(j+1)) N]
  exact ZiJ N
theorem ZiM (N:ℕ) (B:ℝ) :
    (∏ i:Fin N,(1+Real.exp (4*B)/(4:ℝ)^(i.val+1))) ≤ Real.exp (Real.exp (4*B)):=by
  have hs:(∑ i:Fin N,Real.exp (4*B)/(4:ℝ)^(i.val+1)) ≤ Real.exp (4*B):=by
    calc
      _ = Real.exp (4*B)*(∑ i:Fin N,1/(4:ℝ)^(i.val+1)):=by rw [mul_sum]; simp only [mul_one_div]
      _ ≤ _:=mul_le_of_le_one_right (Real.exp_pos _).le (ZiL N)
  exact (ZiK (fun i:Fin N => Real.exp (4*B)/(4:ℝ)^(i.val+1))
    (fun i => by positivity)).trans (Real.exp_le_exp.mpr hs)
theorem ZiN {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (g:ℕ → ℝ) (hg : ∀ i p,p ∈ P i → g p ≤ 1) :
    0 ≤ ∏ i,∏ p ∈ P i,(1-g p):=by
  apply prod_nonneg
  intro i _
  exact prod_nonneg (fun p hp => sub_nonneg.mpr (hg i p hp))
theorem ZiO {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (g:ℕ → ℝ) (r:ι → ℕ) {B:ℝ}
    (hg : ∀ i p,p ∈ P i → 0 ≤ g p ∧ g p < 1)
    (hB : ∀ i,(∏ p ∈ P i,(1-g p)⁻¹) ≤ Real.exp B) :
    (∏ i,brunMean (P i) g (r i)) ≤
      (∏ i,∏ p ∈ P i,(1-g p)) * ∏ i,(1+Real.exp (4*B)/(4:ℝ)^(r i)):=by
  rw [← prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _
    exact ZiE (P i) g (r i) (fun p hp => ⟨(hg i p hp).1,(hg i p hp).2.le⟩)
  · intro i _
    exact ZiF (P i) g (r i) (hg i) (hB i)
theorem ZiP (N:ℕ) (P:Fin N → Finset ℕ) (g:ℕ → ℝ) {B:ℝ}
    (hg : ∀ i p,p ∈ P i → 0 ≤ g p ∧ g p < 1)
    (hB : ∀ i,(∏ p ∈ P i,(1-g p)⁻¹) ≤ Real.exp B) :
    (∏ i,brunMean (P i) g (i.val+1)) ≤
      (∏ i,∏ p ∈ P i,(1-g p))*Real.exp (Real.exp (4*B)):=by
  exact (ZiO P g (fun i => i.val+1) hg hB).trans
    (mul_le_mul_of_nonneg_left (ZiM N B)
      (ZiN P g (fun i p hp => (hg i p hp).2.le)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem Zec {P Q:Finset ℕ} {g:ℕ → ℝ} {κ A z a b R:ℝ}
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1)
    (hp : ∀ p ∈ P,0 < (p:ℝ)) (hκ:0 ≤ κ) (hA:0 ≤ A)
    (hd:SieveDimension P g κ A z) (hQP:Q ⊆ P)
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
noncomputable def ZaO (P:Finset ℕ) (L:ℝ) (j:ℕ):Finset ℕ:=
  P.filter (fun p => L/(2:ℝ)^(j+1) < Real.log p ∧ Real.log p ≤ L/(2:ℝ)^j)
theorem Zct (P:Finset ℕ) (L:ℝ) (j:ℕ):ZaO P L j ⊆ P:=
  filter_subset _ _
theorem Zcf {L:ℝ} (hL:0 ≤ L) {i j:ℕ} (hij:i ≤ j) :
    L/(2:ℝ)^j ≤ L/(2:ℝ)^i:=by
  exact div_le_div_of_nonneg_left hL (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij)
theorem ZiQ (P:Finset ℕ) {L:ℝ} (hL:0 ≤ L) :
    Pairwise (fun i j:ℕ => Disjoint (ZaO P L i) (ZaO P L j)):=by
  intro i j hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi:=(mem_filter.mp hpi).2
  have hj:=(mem_filter.mp hpj).2
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (not_lt_of_ge (hj.2.trans (Zcf hL hlt))) hi.1
  · exact (not_lt_of_ge (hi.2.trans (Zcf hL hgt))) hj.1
theorem ZcT (P:Finset ℕ) {L:ℝ} (hL:0 ≤ L) (N:ℕ) :
    Pairwise (fun i j:Fin N => Disjoint (ZaO P L i.val) (ZaO P L j.val)):=by
  intro i j hij
  exact ZiQ P hL (fun h => hij (Fin.ext h))
theorem ZiR (P:Finset ℕ) {L:ℝ} (hL:0 ≤ L) (N:ℕ)
    (hN : ∀ p ∈ P,L/(2:ℝ)^N < Real.log p) :
    Zau (fun j:Fin N => ZaO P L j.val) =
      P.filter (fun p:ℕ => Real.log p ≤ L):=by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
    obtain ⟨hp,hlo,hhi⟩:=mem_filter.mp hi
    exact mem_filter.mpr ⟨hp,hhi.trans (by simpa using Zcf hL (Nat.zero_le i.val))⟩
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
theorem ZiS (L:ℝ) : ∃ N:ℕ,L/(2:ℝ)^N < Real.log 2:=by
  have hlog:0 < Real.log 2:=Real.log_pos (by norm_num)
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt (L/Real.log 2) (by norm_num:(1:ℝ)<2)
  refine ⟨N,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  exact (div_lt_iff₀ hlog).mp hN |>.trans_eq (mul_comm _ _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ZcU {p:ℕ} (hp:p.Prime):Real.log 2 ≤ Real.log p:=
  Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
theorem ZiT {P:Finset ℕ} {g:ℕ → ℝ} {κ A z L:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0 ≤ A)
    (hd:SieveDimension P g κ A z) (hz:2 ≤ z) (hL:0 ≤ L) (hLz:L ≤ Real.log z)
    (j:ℕ) :
    (∏ p ∈ ZaO P L j,(1-g p)⁻¹) ≤ Real.exp (κ*Real.log 2+A/Real.log 2):=by
  let a:=max (Real.log 2) (L/(2:ℝ)^(j+1))
  let b:=max (Real.log 2) (L/(2:ℝ)^j)
  have ha0:0 ≤ a:=(Real.log_pos (by norm_num:(1:ℝ)<2)).le.trans (le_max_left _ _)
  have hb:b ≤ Real.log z:=max_le
    (Real.log_le_log (by norm_num) hz)
    ((Zcf hL (Nat.zero_le j)).trans (by simpa using hLz))
  have hba:b ≤ 2*a:=by
    apply max_le
    · have:=le_max_left (Real.log 2) (L/(2:ℝ)^(j+1))
      dsimp [a] at ha0 ⊢
      linarith
    · have hh:L/(2:ℝ)^j = 2*(L/(2:ℝ)^(j+1)):=by rw [pow_succ]; field_simp
      rw [hh]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  apply Zec hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd (Zct P L j) (le_max_left _ _)
    (max_le_max le_rfl (Zcf hL (Nat.le_succ j))) hb (by linarith) _ (by norm_num) hba
  intro p hp
  have hh:=mem_filter.mp hp
  exact ⟨max_le (ZcU (hP p hh.1).1) hh.2.1.le,hh.2.2.trans (le_max_right _ _)⟩
theorem ZiU {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0 ≤ A)
    (hd:SieveDimension P g κ A z) (hz:2 ≤ z) :
    (∏ p ∈ P \ P.filter (fun p:ℕ => Real.log p ≤ Real.log z/8),(1-g p)⁻¹) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2):=by
  have hz0:0 < z:=by linarith
  have hlz:0 ≤ Real.log z:=Real.log_nonneg (by linarith)
  apply Zec (a:=max (Real.log 2) (Real.log z/8)) (b:=Real.log z) (R:=8)
    hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd sdiff_subset (le_max_left _ _)
    (max_le (Real.log_le_log (by norm_num) hz) (by linarith)) le_rfl hz0 _ (by norm_num) _
  · intro p hp
    have hh:=Finset.mem_sdiff.mp hp
    have hlo:Real.log z/8 ≤ Real.log p:=by
      have hn : ¬ Real.log p ≤ Real.log z/8:=fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩)
      linarith
    exact ⟨max_le (ZcU (hP p hh.1).1) hlo,
      Real.log_le_log (by exact_mod_cast (hP p hh.1).1.pos) (hP p hh.1).2⟩
  · have hh:=le_max_right (Real.log 2) (Real.log z/8)
    linarith
theorem ZiV {P Q:Finset ℕ} {g:ℕ → ℝ} {C:ℝ}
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
theorem ZiW (P:Finset ℕ) {L z:ℝ} (hL:0 ≤ L)
    (hscale:8*L ≤ Real.log z) (hz:0 < z) (hp : ∀ p ∈ P,0 < (p:ℝ)) (N:ℕ)
    (D:Fin N → Finset ℕ)
    (hD:D ∈ ZaU (fun j:Fin N => ZaO P L j.val) (fun j => j.val+1)) :
    (∏ p ∈ Zau D,p:ℕ) ≤ z:=by
  classical
  have hchoice:=(Zce _ _ D).mp hD
  have hd:(↑(univ:Finset (Fin N)):Set (Fin N)).PairwiseDisjoint D:=by
    intro i _ j _ hij
    exact (ZcT P hL N hij).mono (hchoice i).1 (hchoice j).1
  have hDP (p:ℕ) (hpu:p ∈ Zau D):p ∈ P:=by
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hpu
    exact Zct P L i.val ((hchoice i).1 hi)
  have hpos:0 < (∏ p ∈ Zau D,(p:ℝ)):=prod_pos (fun p hpu => hp p (hDP p hpu))
  have heq:((∏ p ∈ Zau D,p:ℕ):ℝ) = ∏ p ∈ Zau D,(p:ℝ):=by simp only [Nat.cast_prod]
  rw [heq]
  apply (Real.log_le_log_iff hpos hz).mp
  calc
    _ = ∑ i:Fin N,∑ p ∈ D i,Real.log p:=by
      rw [Real.log_prod (fun p hpu => (hp p (hDP p hpu)).ne'),Zau,sum_biUnion hd]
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
    _ ≤ 2*L*4:=mul_le_mul_of_nonneg_left (ZiH N) (by positivity)
    _ ≤ Real.log z:=by linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def Zcu (κ A:ℝ):ℝ:=
  Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))+(κ*Real.log 8+A/Real.log 2))
theorem ZiX {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0 ≤ A)
    (hd:SieveDimension P g κ A z) (hz:2 ≤ z) (N:ℕ)
    (hN : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i:Fin N,∏ p ∈ ZaO P (Real.log z/8) i.val,(1-g p)) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p ∈ P,(1-g p)):=by
  have hL:0 ≤ Real.log z/8:=div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have hdj:(↑(univ:Finset (Fin N)):Set (Fin N)).PairwiseDisjoint
      (fun i:Fin N => ZaO P (Real.log z/8) i.val):=by
    intro i _ j _ hij
    exact ZcT P hL N hij
  rw [← prod_biUnion hdj]
  change (∏ p ∈ Zau (fun i:Fin N => ZaO P (Real.log z/8) i.val),(1-g p)) ≤ _
  rw [ZiR P hL N hN]
  exact ZiV (filter_subset _ _) hg (ZiU hP hg hκ hA hd hz)
theorem ZiY {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P,0 ≤ g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0 ≤ A)
    (hd:SieveDimension P g κ A z) (hz:2 ≤ z) (N:ℕ)
    (hN : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i:Fin N,brunMean (ZaO P (Real.log z/8) i.val) g (i.val+1)) ≤
      Zcu κ A*(∏ p ∈ P,(1-g p)):=by
  have hlog:0 ≤ Real.log z:=Real.log_nonneg (by linarith)
  have hL:0 ≤ Real.log z/8:=by positivity
  have hLz:Real.log z/8 ≤ Real.log z:=by linarith
  calc
    _ ≤ (∏ i:Fin N,∏ p ∈ ZaO P (Real.log z/8) i.val,(1-g p))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))):=by
      apply ZiP
      · intro i p hp
        exact hg p (Zct _ _ _ hp)
      · intro i
        exact ZiT hP hg hκ hA hd hz hL hLz i.val
    _ ≤ (Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p ∈ P,(1-g p)))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))):=
      mul_le_mul_of_nonneg_right (ZiX hP hg hκ hA hd hz N hN) (Real.exp_pos _).le
    _ = _:=by
      conv_rhs => rw [Zcu,Real.exp_add]
      ring
theorem ZiZ:PublishedInputs.FordUpperSieveInput:=by
  intro κ A hκ hA
  refine ⟨Zcu κ A,Real.exp_pos _,?_⟩
  intro X _ P E w M z g hz hM hw hP hg hd
  have hlog:0 ≤ Real.log z:=Real.log_nonneg (by linarith)
  have hL:0 ≤ Real.log z/8:=by positivity
  obtain ⟨N,hN⟩:=ZiS (Real.log z/8)
  have hNP : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p:=
    fun p hp => hN.trans_le (ZcU (hP p hp).1)
  have hpop:=ZiC P (fun i:Fin N => ZaO P (Real.log z/8) i.val)
    (fun i => i.val+1) (ZcT P hL N)
    (fun i => Zct _ _ _) E w hw M z g
    (fun D hD => ZiW P hL (by linarith) (by linarith)
      (fun p hp => by exact_mod_cast (hP p hp).1.pos) N D hD)
  apply hpop.trans
  apply add_le_add _ le_rfl
  calc
    _ ≤ M*(Zcu κ A*(∏ p ∈ P,(1-g p))):=
      mul_le_mul_of_nonneg_left (ZiY hP hg hκ.le hA hd hz N hNP) hM
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
noncomputable def ZbV (B L:ℕ) (τ C:ℝ) (T N:ℕ) (j:ℤ):ℝ:=
  (∑ i ∈ ZaI B T,if Zan i = j then
    ∑ n ∈ Zbb N i,Zbg B L τ C T i n else 0)/(N:ℝ)
noncomputable def ZcV (B T N:ℕ) (j:ℤ):ℝ:=
  (∑ i ∈ ZbE B T j,
    (Zab B (∏ p ∈ i.1,p)*Zab B (∏ p ∈ i.2.1,p) *
      Zab B (∏ p ∈ i.2.2,p)) *
    ∑ n ∈ range (2*T*N),ZaT B (∏ p ∈ i.2.1,p)
      (∏ p ∈ i.2.2,p) (∏ p ∈ i.1,p) j n)/(N:ℝ)
theorem Zja {B L T:ℕ} (hB:0 < B) (hT:0 < T)
    (τ C:ℝ) (N:ℕ) (j:ℤ) :
    ZbV B L τ C T N j =
      (∑ i ∈ ZbE B T j,∑ n ∈ Zbb N i,
        Zbg B L τ C T i n)/(N:ℝ):=by
  classical
  unfold ZbV
  congr 1
  have hsub:ZbE B T j ⊆ ZaI B T:=
    (filter_subset _ _).trans (filter_subset _ _)
  calc
    _ = ∑ i ∈ ZbE B T j,if Zan i = j then
        ∑ n ∈ Zbb N i,Zbg B L τ C T i n else 0:=by
      symm
      apply sum_subset hsub
      intro i hi hni
      by_cases hj:Zan i = j
      · rw [if_pos hj]
        apply sum_eq_zero
        intro n hn
        by_contra hw
        exact hni (mem_filter.mpr ⟨Ziq hB hT τ C hi hj hw,
          Zir hi hn⟩)
      · exact if_neg hj
    _ = _:=by
      apply sum_congr rfl
      intro i hi
      exact if_pos (mem_filter.mp (mem_filter.mp hi).1).2.1
theorem Zjb {B L T:ℕ} (hB:0 < B) (hT:0 < T)
    (τ C:ℝ) (N:ℕ) (j:ℤ) :
    ZbV B L τ C T N j ≤ ZcV B T N j:=by
  classical
  rw [Zja hB hT]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply sum_le_sum
  intro i hi
  have hi':=(mem_filter.mp (mem_filter.mp hi).1).1
  have hlag:=(mem_filter.mp (mem_filter.mp hi).1).2.1
  have hs:=ZbD hi'
  have hp (D:Finset ℕ) (hD:D ⊆ Zaa B):0 < ∏ p ∈ D,p:=
    prod_pos (fun p hp => (Zah B p (hD hp)).pos)
  have hg:=(mem_filter.mp hi').2
  have he:=hg.2.2.2.1
  have hcop:=hg.2.2.2.2
  change ((∏ p ∈ i.2.1,p:ℕ):ℤ)-(∏ p ∈ i.2.2,p:ℕ) =
    Zan i*(∏ p ∈ i.1,p:ℕ) at he
  change (∏ p ∈ i.2.1,p).Coprime (Zan i).natAbs at hcop
  rw [hlag] at he hcop
  have h:=Zij (B:=B) (L:=L) (T:=T) τ C
    (Zax B) (fun _ => Zbz _)
    (hp _ hs.2.1) (hp _ hs.2.2) (hp _ hs.1) he hcop N
  simpa only [Zbg,Zbb,hlag] using h
noncomputable def graphLagMean (B T:ℕ) (j:ℤ):ℝ:=
  ∑ i ∈ ZbE B T j,
    (Zab B (∏ p ∈ i.1,p)*Zab B (∏ p ∈ i.2.1,p) *
      Zab B (∏ p ∈ i.2.2,p))*(2*(T:ℝ)) *
    graphEdgeMean B (∏ p ∈ i.2.1,p) (∏ p ∈ i.2.2,p) (∏ p ∈ i.1,p)
theorem Zjc {B T:ℕ} (hT:0 < T) {j:ℤ}
    (hj:j ≠ 0) (hsmall:j.natAbs ≤ Zac B) :
    Tendsto (fun N => ZcV B T N j) atTop (𝓝 (graphLagMean B T j)):=by
  classical
  simp only [ZcV,sum_div,graphLagMean]
  apply tendsto_finsetSum
  intro i hi
  have hi':=(mem_filter.mp (mem_filter.mp hi).1).1
  have hlag:=(mem_filter.mp (mem_filter.mp hi).1).2.1
  have hs:=ZbD hi'
  have hp (D:Finset ℕ) (hD:D ⊆ Zaa B):0 < ∏ p ∈ D,p:=
    prod_pos (fun p hp => (Zah B p (hD hp)).pos)
  let:NeZero (∏ p ∈ i.2.1,p):=⟨(hp _ hs.2.1).ne'⟩
  let:NeZero (∏ p ∈ i.2.2,p):=⟨(hp _ hs.2.2).ne'⟩
  have hg:=(mem_filter.mp hi').2
  have he:=hg.2.2.2.1
  have hcop:=hg.2.2.2.2
  change ((∏ p ∈ i.2.1,p:ℕ):ℤ)-(∏ p ∈ i.2.2,p:ℕ) =
    Zan i*(∏ p ∈ i.1,p:ℕ) at he
  change (∏ p ∈ i.2.1,p).Coprime (Zan i).natAbs at hcop
  rw [hlag] at he hcop
  have hab:=ZdQ (mem_filter.mp hi).2 hcop he
  have he' : ((∏ p ∈ i.2.1,p:ℕ):ℤ) =
      (∏ p ∈ i.2.2,p:ℕ)+j*(∏ p ∈ i.1,p:ℕ):=by linarith
  exact Zil hT hab B _ j (Zia hj hsmall) he'
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
def Zbh (i:GraphCoefficientTriple):GraphCoefficientTriple:=
  (i.1,i.2.2,i.2.1)
theorem Zed:Function.Involutive Zbh:=fun _ => rfl
theorem Zjd {a b c:ℕ} {j:ℤ}
    (he:(a:ℤ)-b = j*c) (ha:a.Coprime j.natAbs):b.Coprime j.natAbs:=by
  apply Nat.coprime_of_dvd'
  intro p _ hpb hpj
  have hpj' : (p:ℤ) ∣ j:=Int.natCast_dvd.mpr hpj
  have hpb' : (p:ℤ) ∣ (b:ℤ):=by exact_mod_cast hpb
  have hd:=dvd_add hpb' (dvd_mul_of_dvd_left hpj' (c:ℤ))
  have hpa' : (p:ℤ) ∣ (a:ℤ):=by
    have hae:(a:ℤ) = b+j*c:=by linarith
    rwa [← hae] at hd
  have hpa:p ∣ a:=by exact_mod_cast hpa'
  exact Nat.dvd_one.mpr (Nat.eq_one_of_dvd_coprimes ha hpa hpj)
theorem Zee {B T:ℕ} {i:GraphCoefficientTriple}
    (hi:i ∈ ZaI B T) :
    Zan (Zbh i) = -Zan i:=by
  classical
  have hs:=ZbD hi
  have hc:(∏ p ∈ i.1,p:ℕ) ≠ 0:=prod_ne_zero_iff.mpr
    (fun p hp => (Zah B p (hs.1 hp)).ne_zero)
  have he:=(mem_filter.mp hi).2.2.2.2.1
  change ((∏ p ∈ i.2.1,p:ℕ):ℤ)-(∏ p ∈ i.2.2,p:ℕ) =
    Zan i*(∏ p ∈ i.1,p:ℕ) at he
  have hflip:((∏ p ∈ i.2.2,p:ℕ):ℤ)-(∏ p ∈ i.2.1,p:ℕ) =
      (-Zan i)*(∏ p ∈ i.1,p:ℕ):=by linarith
  change (((∏ p ∈ i.2.2,p:ℕ):ℤ)-(∏ p ∈ i.2.1,p:ℕ)) /
      (∏ p ∈ i.1,p:ℕ) = -Zan i
  rw [hflip,Int.mul_ediv_cancel _ (by exact_mod_cast hc)]
theorem Zje {B T:ℕ} {i:GraphCoefficientTriple}
    (hi:i ∈ ZaI B T):Zbh i ∈ ZaI B T:=by
  classical
  have hs:=ZbD hi
  have hg:=(mem_filter.mp hi).2
  have hlag:=Zee hi
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨mem_powerset.mpr hs.1,
    mem_product.mpr ⟨mem_powerset.mpr hs.2.2,mem_powerset.mpr hs.2.1⟩⟩,?_⟩
  change i.2.2 ≠ i.2.1 ∧ Zan (Zbh i) ≠ 0 ∧
    (Zan (Zbh i)).natAbs < T ∧
    ((∏ p ∈ i.2.2,p:ℕ):ℤ)-(∏ p ∈ i.2.1,p:ℕ) =
      Zan (Zbh i)*(∏ p ∈ i.1,p:ℕ) ∧
    (∏ p ∈ i.2.2,p).Coprime (Zan (Zbh i)).natAbs
  rw [hlag,Int.natAbs_neg,neg_ne_zero]
  refine ⟨Ne.symm hg.1,hg.2.1,hg.2.2.1,?_,?_⟩
  · have he:=hg.2.2.2.1
    change ((∏ p ∈ i.2.1,p:ℕ):ℤ)-(∏ p ∈ i.2.2,p:ℕ) =
      Zan i*(∏ p ∈ i.1,p:ℕ) at he
    linarith
  · exact Zjd hg.2.2.2.1 hg.2.2.2.2
theorem Zef {B T:ℕ} {i:GraphCoefficientTriple} {j:ℤ}
    (hi:i ∈ ZaJ B T j) :
    Zbh i ∈ ZaJ B T (-j):=by
  classical
  have h:=mem_filter.mp hi
  apply mem_filter.mpr
  refine ⟨Zje h.1,?_,h.2.2.2,h.2.2.1⟩
  rw [Zee h.1,h.2.1]
theorem Zjf (B T:ℕ) (j:ℤ) :
    (∑ i ∈ ZaJ B T (-j),
      (Zab B (∏ p ∈ i.1,p)*Zab B (∏ p ∈ i.2.1,p) *
        Zab B (∏ p ∈ i.2.2,p)) /
          (((∏ p ∈ i.2.1,p:ℕ):ℝ)*(∏ p ∈ i.2.2,p:ℕ))) =
    (∑ i ∈ ZaJ B T j,
      (Zab B (∏ p ∈ i.1,p)*Zab B (∏ p ∈ i.2.1,p) *
        Zab B (∏ p ∈ i.2.2,p)) /
          (((∏ p ∈ i.2.1,p:ℕ):ℝ)*(∏ p ∈ i.2.2,p:ℕ))):=by
  classical
  apply sum_bij (fun i _ => Zbh i)
  · intro i hi
    simpa only [neg_neg] using Zef hi
  · intro i _ k _ hik
    exact Zed.injective hik
  · intro i hi
    exact ⟨Zbh i,Zef hi,Zed i⟩
  · intro i _
    simp only [Zbh]
    ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem Zjg
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,
      ∀ T:ℕ,∀ j:ℤ,0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) → j ≠ 0 →
      (∑ i ∈ ZaJ B T j,
        (Zab B (∏ p ∈ i.1,p)*Zab B (∏ p ∈ i.2.1,p) *
          Zab B (∏ p ∈ i.2.2,p)) /
            (((∏ p ∈ i.2.1,p:ℕ):ℝ)*(∏ p ∈ i.2.2,p:ℕ))) ≤
        C*(B:ℝ)/(T:ℝ)*Zag 24 j.natAbs:=by
  obtain ⟨C,hC,hbound⟩:=Zip hFord hM
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with B hB
  intro T j hT hTs hj
  have h:=hB T j.natAbs hT hTs (Int.natAbs_ne_zero.mpr hj)
  by_cases hj0:0 ≤ j
  · have he:(j.natAbs:ℤ) = j:=by rw [Int.natCast_natAbs,abs_of_nonneg hj0]
    simpa only [he] using h
  · have he : -(j.natAbs:ℤ) = j:=by
      rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hj0),neg_neg]
    simpa only [he] using (Zjf B T (j.natAbs:ℤ)).trans_le h
theorem Zjh
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,∀ j:ℤ,
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) → j ≠ 0 →
      graphLagMean B T j ≤ K*(B:ℝ)*Zag 24 j.natAbs:=by
  obtain ⟨K₁,hK₁,hmean⟩:=Zic hM
  obtain ⟨K₂,hK₂,hcoeff⟩:=Zjg hFord hM
  refine ⟨2*K₁*K₂,by positivity,?_⟩
  filter_upwards [hmean,hcoeff,Zis] with B hB hC hsize
  intro T j hT hTs hj
  let w (i:GraphCoefficientTriple):=
    (Zab B (∏ p ∈ i.1,p)*Zab B (∏ p ∈ i.2.1,p) *
      Zab B (∏ p ∈ i.2.2,p)) /
        (((∏ p ∈ i.2.1,p:ℕ):ℝ)*(∏ p ∈ i.2.2,p:ℕ))
  have hw (i:GraphCoefficientTriple):0 ≤ w i:=by
    dsimp [w]
    exact div_nonneg (mul_nonneg (mul_nonneg (Zaq B _)
      (Zaq B _)) (Zaq B _)) (by positivity)
  have hsum:(∑ i ∈ ZbE B T j,w i) ≤
      K₂*(B:ℝ)/(T:ℝ)*Zag 24 j.natAbs:=by
    apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hw i)).trans
    exact hC T j hT hTs hj
  calc
    _ ≤ ∑ i ∈ ZbE B T j,(2*(T:ℝ)*K₁)*w i:=by
      apply sum_le_sum
      intro i hi
      have his:=(mem_filter.mp hi).1
      have hs:=ZbD (mem_filter.mp his).1
      have hp (D:Finset ℕ) (hD:D ⊆ Zaa B):0 < ∏ p ∈ D,p:=
        prod_pos (fun p hp => (Zah B p (hD hp)).pos)
      have he:=hB _ _ _ (hp _ hs.2.1) (hp _ hs.2.2) (hp _ hs.1)
        (hsize T hT hTs j i his)
      have hmul:=mul_le_mul_of_nonneg_left he
        (show 0 ≤ (Zab B (∏ p ∈ i.1,p) *
          Zab B (∏ p ∈ i.2.1,p)*Zab B (∏ p ∈ i.2.2,p)) *
            (2*(T:ℝ)) from mul_nonneg
              (mul_nonneg (mul_nonneg (Zaq B _)
                (Zaq B _)) (Zaq B _)) (by positivity))
      convert! hmul using 1; dsimp [w]; ring
    _ = (2*(T:ℝ)*K₁) * ∑ i ∈ ZbE B T j,w i:=(mul_sum _ _ _).symm
    _ ≤ (2*(T:ℝ)*K₁)*(K₂*(B:ℝ)/(T:ℝ)*Zag 24 j.natAbs):=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2*K₁*K₂)*(B:ℝ)*Zag 24 j.natAbs:=by
      have hTr:(T:ℝ) ≠ 0:=by exact_mod_cast hT.ne'
      field_simp
theorem Zji
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,∀ j:ℤ,
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) → j ≠ 0 →
      j.natAbs ≤ Zac B → ∀ ε:ℝ,0 < ε →
      ∀ᶠ N:ℕ in atTop,∀ L:ℕ,∀ τ C:ℝ,
        ZbV B L τ C T N j ≤
          K*(B:ℝ)*Zag 24 j.natAbs+ε:=by
  obtain ⟨K,hK,hmean⟩:=Zjh hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hmean,eventually_gt_atTop 0] with B hB hB0
  intro T j hT hTs hj hjB ε hε
  have ht:=Zjc (B:=B) hT
    hj hjB
  have hb:=hB T j hT hTs hj
  filter_upwards [ht.eventually (Iio_mem_nhds (show graphLagMean B T j <
    K*(B:ℝ)*Zag 24 j.natAbs+ε by linarith))] with N hN
  intro L τ C
  exact (Zjb hB0 hT τ C N j).trans hN.le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem Zjj (B L:ℕ) (τ C:ℝ) (T N:ℕ) (j:ℤ) :
    ZbV B L τ C T N j =
      (∑ n ∈ Icc 1 (ZaS B N),
        Zbc B L τ C T N j n)/(N:ℝ):=by
  classical
  unfold ZbV Zbc
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  by_cases hj:Zan i = j
  · simp only [hj,true_and,ite_true]
    rw [← sum_filter]
    have hfilter:(Icc 1 (ZaS B N)).filter
        (fun n => n ∈ Zbb N i) = Zbb N i:=by
      ext n
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hn => ZdV hi hn)
    rw [hfilter]
  · simp only [hj,false_and,ite_false,sum_const_zero]
theorem Zjk
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,∀ j:ℤ,
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) → j ≠ 0 →
      j.natAbs ≤ Zac B → ∀ ε:ℝ,0 < ε →
      ∀ᶠ N:ℕ in atTop,∀ L:ℕ,∀ τ C:ℝ,
        (∑ n ∈ Icc 1 (ZaS B N),
          Zbc B L τ C T N j n)/((B:ℝ)*T*N) ≤
          K*Zag 24 j.natAbs/(T:ℝ)+ε:=by
  obtain ⟨K,hK,hbound⟩:=Zji hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_gt_atTop 0] with B hB hB0
  intro T j hT hTs hj hjB ε hε
  have hBr:(0:ℝ) < B:=by exact_mod_cast hB0
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  filter_upwards [hB T j hT hTs hj hjB (ε*((B:ℝ)*T)) (by positivity)] with N hN
  intro L τ C
  have h:=hN L τ C
  rw [Zjj] at h
  have hh:=div_le_div_of_nonneg_right h (mul_pos hBr hTr).le
  refine le_trans ?_ (hh.trans_eq ?_)
  · exact le_of_eq (by ring)
  · field_simp <;> ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def ZcW (B L:ℕ) (τ C:ℝ) (T N:ℕ) (j:ℤ):ℝ:=
  (∑ n ∈ Icc 1 (ZaS B N),
    Zbc B L τ C T N j n)/((B:ℝ)*T*N)
noncomputable def Zaw (B L:ℕ) (τ C:ℝ) (T N:ℕ)
    (j:ℤ) (F:ℕ → ℂ):ℝ:=
  (∑ n ∈ Icc 1 (ZaS B N),
    Zbc B L τ C T N j n*(star (F n)*F ((n:ℤ)+j).toNat).re) /
      ((B:ℝ)*T*N)
theorem Zjl (B L:ℕ) (τ C:ℝ) (T N:ℕ)
    (j:ℤ) (F:ℕ → ℂ) (hF : ∀ n,‖F n‖ ≤ 2) :
    |Zaw B L τ C T N j F| ≤ 4*ZcW B L τ C T N j:=by
  have hpair (n:ℕ) : |(star (F n)*F ((n:ℤ)+j).toNat).re| ≤ 4:=by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,norm_star]
    have h:=mul_le_mul (hF n) (hF ((n:ℤ)+j).toNat) (norm_nonneg _) (by norm_num)
    norm_num at h
    exact h
  have hs : |∑ n ∈ Icc 1 (ZaS B N),
      Zbc B L τ C T N j n*(star (F n)*F ((n:ℤ)+j).toNat).re| ≤
      4*∑ n ∈ Icc 1 (ZaS B N),Zbc B L τ C T N j n:=by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro n _
    rw [abs_mul,abs_of_nonneg (ZdW B L τ C T N j n)]
    exact (mul_le_mul_of_nonneg_left (hpair n)
      (ZdW B L τ C T N j n)).trans_eq (mul_comm _ _)
  unfold Zaw ZcW
  rw [abs_div,abs_of_nonneg (by positivity:0 ≤ (B:ℝ)*T*N)]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hs (by positivity)
theorem Zeg
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      ∀ J:Finset ℤ,(∀ j ∈ J,j ≠ 0 ∧ j.natAbs ≤ Zac B) →
      ∀ ε:ℝ,0 < ε → ∀ᶠ N:ℕ in atTop,
      ∀ L:ℕ,∀ τ C:ℝ,∀ F:ℕ → ℂ,(∀ n,‖F n‖ ≤ 2) →
        (∑ j ∈ J,|Zaw B L τ C T N j F|) ≤
          (4*K/(T:ℝ))*(∑ j ∈ J,Zag 24 j.natAbs)+ε:=by
  classical
  obtain ⟨K,hK,hbound⟩:=Zjk hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with B hB
  intro T hT hTs J hJ ε hε
  let δ:ℝ:=ε/(4*((J.card:ℝ)+1))
  have hδ:0 < δ:=by dsimp [δ]; positivity
  have hall : ∀ᶠ N:ℕ in atTop,∀ j ∈ J,∀ L:ℕ,∀ τ C:ℝ,
      ZcW B L τ C T N j ≤ K*Zag 24 j.natAbs/(T:ℝ)+δ:=by
    apply (eventually_all_finset J).mpr
    intro j hj
    exact hB T j hT hTs (hJ j hj).1 (hJ j hj).2 δ hδ
  filter_upwards [hall] with N hN
  intro L τ C F hF
  have herr:4*(J.card:ℝ)*δ ≤ ε:=by
    have hc:(J.card:ℝ) ≤ (J.card:ℝ)+1:=by linarith
    calc
      _ ≤ 4*((J.card:ℝ)+1)*δ:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by norm_num)) hδ.le
      _ = ε:=by dsimp [δ]; field_simp
  calc
    _ ≤ ∑ j ∈ J,4*(K*Zag 24 j.natAbs/(T:ℝ)+δ):=by
      apply sum_le_sum
      intro j hj
      exact (Zjl B L τ C T N j F hF).trans
        (mul_le_mul_of_nonneg_left (hN j hj L τ C) (by norm_num))
    _ = (4*K/(T:ℝ))*(∑ j ∈ J,Zag 24 j.natAbs)+4*(J.card:ℝ)*δ:=by
      simp only [mul_add,sum_add_distrib,sum_const,nsmul_eq_mul]
      rw [mul_sum]
      congr 1
      · apply sum_congr rfl
        intro j _
        ring
      · ring
    _ ≤ _:=by linarith only [herr]
theorem Zjm
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      ∀ J:Finset ℤ,(∀ j ∈ J,j ≠ 0 ∧ j.natAbs ≤ Zac B) →
      ∀ ε:ℝ,0 < ε → ∀ᶠ N:ℕ in atTop,
      ∀ L:ℕ,∀ τ C:ℝ,∀ F:ℕ → ℂ,(∀ n,‖F n‖ ≤ 2) →
        |∑ j ∈ J,Zaw B L τ C T N j F| ≤
          (4*K/(T:ℝ))*(∑ j ∈ J,Zag 24 j.natAbs)+ε:=by
  obtain ⟨K,hK,hbound⟩:=Zeg hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with B hB
  intro T hT hTs J hJ ε hε
  filter_upwards [hB T hT hTs J hJ ε hε] with N hN
  intro L τ C F hF
  exact (abs_sum_le_sum_abs _ _).trans (hN L τ C F hF)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def Zas (H:ℕ):Finset ℤ:=(Icc (-(H:ℤ)) H).erase 0
theorem ZbW {H:ℕ} {j:ℤ} :
    j ∈ Zas H ↔ j ≠ 0 ∧ j.natAbs ≤ H:=by
  simp only [Zas,mem_erase,mem_Icc]
  constructor
  · rintro ⟨hj,hl,hu⟩
    refine ⟨hj,?_⟩
    have h : |j| ≤ (H:ℤ):=abs_le.mpr ⟨hl,hu⟩
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  · rintro ⟨hj,h⟩
    have h' : |j| ≤ (H:ℤ):=by rw [← Int.natCast_natAbs]; exact_mod_cast h
    exact ⟨hj,(abs_le.mp h').1,(abs_le.mp h').2⟩
theorem Zjn (H:ℕ) :
    Zas H = (Ioc 0 H).image (fun n:ℕ => (n:ℤ)) ∪
      (Ioc 0 H).image (fun n:ℕ => -(n:ℤ)):=by
  ext j
  rw [ZbW,mem_union]
  constructor
  · rintro ⟨hj,hjH⟩
    have hn:j.natAbs ∈ Ioc 0 H:=mem_Ioc.mpr ⟨Int.natAbs_pos.mpr hj,hjH⟩
    by_cases h:0 ≤ j
    · exact Or.inl (mem_image.mpr ⟨j.natAbs,hn,by rw [Int.natCast_natAbs,abs_of_nonneg h]⟩)
    · exact Or.inr (mem_image.mpr ⟨j.natAbs,hn,by
        rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge h),neg_neg]⟩)
  · intro hj
    rcases hj with hj | hj
    · obtain ⟨n,hn,rfl⟩:=mem_image.mp hj
      simp only [Int.natAbs_natCast]
      exact ⟨by exact_mod_cast (mem_Ioc.mp hn).1.ne',(mem_Ioc.mp hn).2⟩
    · obtain ⟨n,hn,rfl⟩:=mem_image.mp hj
      simp only [Int.natAbs_neg,Int.natAbs_natCast,neg_ne_zero]
      exact ⟨by exact_mod_cast (mem_Ioc.mp hn).1.ne',(mem_Ioc.mp hn).2⟩
theorem Zjo (H:ℕ) (f:ℕ → ℝ) :
    (∑ j ∈ Zas H,f j.natAbs) = 2*∑ n ∈ Ioc 0 H,f n:=by
  classical
  have hd:Disjoint ((Ioc 0 H).image (fun n:ℕ => (n:ℤ)))
      ((Ioc 0 H).image (fun n:ℕ => -(n:ℤ))):=by
    apply disjoint_left.mpr
    intro j hj hk
    obtain ⟨n,hn,hnj⟩:=mem_image.mp hj
    obtain ⟨m,hm,hmj⟩:=mem_image.mp hk
    have hn0:=(mem_Ioc.mp hn).1
    have hm0:=(mem_Ioc.mp hm).1
    omega
  rw [Zjn,sum_union hd,sum_image,sum_image]
  · simp only [Int.natAbs_natCast,Int.natAbs_neg]
    ring
  · intro a _ b _ hab
    exact Int.ofNat_inj.mp (neg_injective hab)
  · intro a _ b _ hab
    exact Int.ofNat_inj.mp hab
theorem Zeh (H:ℕ) :
    (∑ j ∈ Zas H,Zag 24 j.natAbs) ≤
      (2*Real.exp 24)*(H:ℝ):=by
  rw [Zjo]
  have h:=Zft (by norm_num:(0:ℝ) ≤ 24) 1 H
  simp only [pow_one,Nat.cast_one,Nat.sub_self,pow_zero,one_mul,mul_one] at h
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem Zjp
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      ∀ H:ℕ,H ≤ Zac B → ∀ ε:ℝ,0 < ε →
      ∀ᶠ N:ℕ in atTop,∀ L:ℕ,∀ τ C:ℝ,∀ F:ℕ → ℂ,
      (∀ n,‖F n‖ ≤ 2) →
      |∑ j ∈ Zas H,Zaw B L τ C T N j F| ≤
        K*(H:ℝ)/(T:ℝ)+ε:=by
  obtain ⟨K,hK,hbound⟩:=Zjm hFord hM
  refine ⟨8*K*Real.exp 24,by positivity,?_⟩
  filter_upwards [hbound] with B hB
  intro T hT hTs H hH ε hε
  have hJ : ∀ j ∈ Zas H,j ≠ 0 ∧ j.natAbs ≤ Zac B:=by
    intro j hj
    have h:=ZbW.mp hj
    exact ⟨h.1,h.2.trans hH⟩
  filter_upwards [hB T hT hTs (Zas H) hJ ε hε] with N hN
  intro L τ C F hF
  apply (hN L τ C F hF).trans
  have h:=mul_le_mul_of_nonneg_left (Zeh H)
    (show 0 ≤ 4*K/(T:ℝ) by positivity)
  have he:(4*K/(T:ℝ))*((2*Real.exp 24)*(H:ℝ)) =
      (8*K*Real.exp 24)*(H:ℝ)/(T:ℝ):=by ring
  rw [he] at h
  linarith only [h]
theorem Zjq (B L:ℕ) (τ C:ℝ)
    (T N:ℕ) (F:ℕ → ℂ) :
    ZaH B L τ C T N F/((B:ℝ)*T) =
      ∑ j ∈ Icc (-(T:ℤ)) T,Zaw B L τ C T N j F:=by
  rw [Zhz,sum_comm]
  unfold Zaw
  rw [← sum_div]
  ring
noncomputable def ZbF (B L:ℕ) (τ C:ℝ)
    (T N H:ℕ) (F:ℕ → ℂ):ℝ:=
  ∑ j ∈ Icc (-(T:ℤ)) T\Zas H,Zaw B L τ C T N j F
theorem Zjr (B L:ℕ) (τ C:ℝ)
    (T N H:ℕ) (hH:H ≤ T) (F:ℕ → ℂ) :
    ZaH B L τ C T N F/((B:ℝ)*T) -
      ZbF B L τ C T N H F =
        ∑ j ∈ Zas H,Zaw B L τ C T N j F:=by
  have hsub:Zas H ⊆ Icc (-(T:ℤ)) T:=by
    intro j hj
    have hh:=(ZbW.mp hj).2.trans hH
    have hab : |j| ≤ (T:ℤ):=by rw [← Int.natCast_natAbs]; exact_mod_cast hh
    exact mem_Icc.mpr (abs_le.mp hab)
  have hs:=sum_sdiff hsub (f:=fun j => Zaw B L τ C T N j F)
  rw [Zjq]
  unfold ZbF
  linarith
theorem Zjs
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      ∀ H:ℕ,H ≤ T → H ≤ Zac B → ∀ ε:ℝ,0 < ε →
      ∀ᶠ N:ℕ in atTop,∀ L:ℕ,∀ τ C:ℝ,∀ F:ℕ → ℂ,
      (∀ n,‖F n‖ ≤ 2) →
      |ZaH B L τ C T N F/((B:ℝ)*T) -
        ZbF B L τ C T N H F| ≤ K*(H:ℝ)/(T:ℝ)+ε:=by
  obtain ⟨K,hK,hbound⟩:=Zjp hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with B hB
  intro T hT hTs H hHT hHB ε hε
  filter_upwards [hB T hT hTs H hHB ε hε] with N hN
  intro L τ C F hF
  rw [Zjr B L τ C T N H hHT F]
  exact hN L τ C F hF
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem Zjt (B L:ℕ) (τ C:ℝ) (T N:ℕ)
    (F:ℕ → ℂ):Zaw B L τ C T N 0 F = 0:=by
  simp [Zaw,ZhB]
theorem Zju (B L:ℕ) (τ C:ℝ)
    (T N H:ℕ) (F:ℕ → ℂ) :
    ZbF B L τ C T N H F =
      ∑ j ∈ Zas T \ Zas H,
        Zaw B L τ C T N j F:=by
  classical
  unfold ZbF Zas
  have he:(Icc (-(T:ℤ)) T \ (Icc (-(H:ℤ)) H).erase 0).erase 0 =
      (Icc (-(T:ℤ)) T).erase 0 \ (Icc (-(H:ℤ)) H).erase 0:=by
    ext j
    simp only [Finset.mem_erase,Finset.mem_sdiff]
    tauto
  rw [← he,sum_erase_eq_sub]
  · simp [Zjt]
  · simp
noncomputable def ZbX (B L:ℕ) (τ C:ℝ)
    (T N H M:ℕ) (F:ℕ → ℂ):ℝ:=
  ∑ j ∈ Zas T \ Zas H,
    (1-(j.natAbs:ℝ)/M)*Zaw B L τ C T N j F
theorem Zjv (B L:ℕ) (τ C:ℝ)
    (T N H M:ℕ) (F:ℕ → ℂ) :
    |ZbF B L τ C T N H F -
      ZbX B L τ C T N H M F| ≤
        ((T:ℝ)/M)*(∑ j ∈ Zas T,
          |Zaw B L τ C T N j F|):=by
  rw [Zju]
  unfold ZbX
  rw [← sum_sub_distrib]
  have he (j:ℤ):Zaw B L τ C T N j F -
      (1-(j.natAbs:ℝ)/M)*Zaw B L τ C T N j F =
      ((j.natAbs:ℝ)/M)*Zaw B L τ C T N j F:=by ring
  simp_rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ Zas T \ Zas H,
        ((T:ℝ)/M)*|Zaw B L τ C T N j F|:=by
      apply sum_le_sum
      intro j hj
      rw [abs_mul,abs_of_nonneg (by positivity:0 ≤ (j.natAbs:ℝ)/M)]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
      exact_mod_cast (ZbW.mp (Finset.mem_sdiff.mp hj).1).2
    _ ≤ ∑ j ∈ Zas T,
        ((T:ℝ)/M)*|Zaw B L τ C T N j F|:=by
      apply sum_le_sum_of_subset_of_nonneg sdiff_subset
      intro j _ _
      positivity
    _ = _:=(mul_sum ..).symm
theorem Zjw
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hMertens:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      T ≤ Zac B → ∀ M:ℕ,T ≤ M →
      ∀ ε:ℝ,0 < ε → ∀ᶠ N:ℕ in atTop,
      ∀ H L:ℕ,∀ τ C:ℝ,∀ F:ℕ → ℂ,(∀ n,‖F n‖ ≤ 2) →
      |ZbF B L τ C T N H F -
        ZbX B L τ C T N H M F| ≤ K*T/M+ε:=by
  obtain ⟨K,hK,hbound⟩:=Zeg hFord hMertens
  refine ⟨8*K*Real.exp 24,by positivity,?_⟩
  filter_upwards [hbound] with B hB
  intro T hT hTs hTc M hTM ε hε
  have hJ : ∀ j ∈ Zas T,j ≠ 0 ∧ j.natAbs ≤ Zac B:=by
    intro j hj
    have h:=ZbW.mp hj
    exact ⟨h.1,h.2.trans hTc⟩
  filter_upwards [hB T hT hTs (Zas T) hJ ε hε] with N hN
  intro H L τ C F hF
  have hmass:=hN L τ C F hF
  have hs:=mul_le_mul_of_nonneg_left (Zeh T)
    (show 0 ≤ 4*K/(T:ℝ) by positivity)
  have he:(4*K/(T:ℝ))*((2*Real.exp 24)*(T:ℝ)) = 8*K*Real.exp 24:=by
    field_simp
    ring
  rw [he] at hs
  have hmass' : (∑ j ∈ Zas T,
      |Zaw B L τ C T N j F|) ≤ 8*K*Real.exp 24+ε:=by
    linarith only [hmass,hs]
  have hratio:(T:ℝ)/M ≤ 1:=by
    apply (div_le_one (by exact_mod_cast hT.trans_le hTM:(0:ℝ) < M)).mpr
    exact_mod_cast hTM
  calc
    _ ≤ ((T:ℝ)/M)*(∑ j ∈ Zas T,
        |Zaw B L τ C T N j F|):=Zjv ..
    _ ≤ ((T:ℝ)/M)*(8*K*Real.exp 24+ε):=
      mul_le_mul_of_nonneg_left hmass' (by positivity)
    _ ≤ (8*K*Real.exp 24)*T/M+ε:=by
      have hh:=mul_le_mul_of_nonneg_right hratio hε.le
      calc
        _ = (8*K*Real.exp 24)*T/M+((T:ℝ)/M)*ε:=by ring
        _ ≤ _:=by linarith only [hh]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def blockOverlap (M:ℕ) (j:ℤ):Finset ℤ:=
  (Icc 1 (M:ℤ)).filter (fun i => i+j ∈ Icc 1 (M:ℤ))
theorem Zjx (M:ℕ) (j:ℤ) (hj:j.natAbs ≤ M) :
    (blockOverlap M j).card = M-j.natAbs:=by
  have hab : |j| ≤ (M:ℤ):=by rw [← Int.natCast_natAbs]; exact_mod_cast hj
  by_cases hsign:0 ≤ j
  · have he:blockOverlap M j = Icc 1 ((M:ℤ)-j):=by
      ext i
      simp only [blockOverlap,mem_filter,mem_Icc]
      omega
    rw [he,Int.card_Icc]
    have ha:(j.natAbs:ℤ) = j:=by rw [Int.natCast_natAbs,abs_of_nonneg hsign]
    omega
  · have he:blockOverlap M j = Icc (1-j) (M:ℤ):=by
      ext i
      simp only [blockOverlap,mem_filter,mem_Icc]
      omega
    rw [he,Int.card_Icc]
    have ha:(j.natAbs:ℤ) = -j:=by
      rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hsign)]
    omega
noncomputable def blockOrigins (M V:ℕ):Finset ℤ:=Icc (1-(M:ℤ)) V
theorem Zjy (M V:ℕ) (i:ℤ) (hi:i ∈ Icc 1 (M:ℤ))
    (f:ℤ → ℝ) :
    (∑ s ∈ blockOrigins M V,if s+i ∈ Icc 1 (V:ℤ) then f (s+i) else 0) =
      ∑ n ∈ Icc 1 (V:ℤ),f n:=by
  classical
  have he:(blockOrigins M V).filter (fun s => s+i ∈ Icc 1 (V:ℤ)) =
      (Icc 1 (V:ℤ)).image (fun n => n-i):=by
    ext s
    simp only [mem_filter,blockOrigins,mem_Icc,mem_image]
    constructor
    · rintro ⟨hs,hn⟩
      exact ⟨s+i,hn,by omega⟩
    · rintro ⟨n,hn,he⟩
      have h:=mem_Icc.mp hi
      constructor <;> omega
  rw [← sum_filter,he,sum_image]
  · simp
  · intro a _ b _ hab
    dsimp at hab
    omega
theorem Zjz (M V:ℕ) (j:ℤ) (hj:j.natAbs ≤ M)
    (f:ℤ → ℝ) :
    (∑ s ∈ blockOrigins M V,∑ i ∈ blockOverlap M j,
      if s+i ∈ Icc 1 (V:ℤ) then f (s+i) else 0) =
        ((M-j.natAbs:ℕ):ℝ)*(∑ n ∈ Icc 1 (V:ℤ),f n):=by
  rw [sum_comm]
  have he (i:ℤ) (hi:i ∈ blockOverlap M j):=
    Zjy M V i (mem_filter.mp hi).1 f
  simp_rw [sum_congr rfl he]
  simp only [sum_const,nsmul_eq_mul,Zjx M j hj]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def ZcX (M V:ℕ) (J:Finset ℤ)
    (K:ℤ → ℤ → ℝ):ℝ:=
  (∑ s ∈ blockOrigins M V,∑ j ∈ J,∑ i ∈ blockOverlap M j,
    if s+i ∈ Icc 1 (V:ℤ) then K j (s+i) else 0)/(M:ℝ)
theorem ZjA (M V:ℕ) (hM:0 < M)
    (J:Finset ℤ) (hJ : ∀ j ∈ J,j.natAbs ≤ M) (K:ℤ → ℤ → ℝ) :
    ZcX M V J K =
      ∑ j ∈ J,(1-(j.natAbs:ℝ)/M)*(∑ n ∈ Icc 1 (V:ℤ),K j n):=by
  unfold ZcX
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro j hj
  rw [Zjz M V j (hJ j hj),Nat.cast_sub (hJ j hj)]
  have hMr:(M:ℝ) ≠ 0:=by exact_mod_cast hM.ne'
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ZjB (V:ℕ) (f:ℕ → ℝ) :
    (∑ n ∈ Icc 1 (V:ℤ),f n.toNat) = ∑ n ∈ Icc 1 V,f n:=by
  apply sum_bij (fun n _ => n.toNat)
  · intro n hn
    have h:=mem_Icc.mp hn
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro n hn m hm he
    have hn':=mem_Icc.mp hn
    have hm':=mem_Icc.mp hm
    omega
  · intro n hn
    refine ⟨(n:ℤ),?_,by simp⟩
    have h:=mem_Icc.mp hn
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro n _
    rfl
noncomputable def ZcY (B L:ℕ) (τ C:ℝ)
    (T N:ℕ) (F:ℕ → ℂ) (j n:ℤ):ℝ:=
  (Zbc B L τ C T N j n.toNat *
    (star (F n.toNat)*F ((n.toNat:ℤ)+j).toNat).re)/((B:ℝ)*T*N)
theorem ZjC (B L:ℕ) (τ C:ℝ)
    (T N:ℕ) (F:ℕ → ℂ) (j:ℤ) :
    (∑ n ∈ Icc 1 (ZaS B N:ℤ),
      ZcY B L τ C T N F j n) =
        Zaw B L τ C T N j F:=by
  unfold ZcY
  rw [ZjB (ZaS B N) (fun n:ℕ =>
    (Zbc B L τ C T N j n *
      (star (F n)*F ((n:ℤ)+j).toNat).re)/((B:ℝ)*T*N)),← sum_div]
  rfl
noncomputable def ZbG (B L:ℕ) (τ C:ℝ)
    (T N H M:ℕ) (F:ℕ → ℂ):ℝ:=
  ZcX M (ZaS B N)
    (Zas T \ Zas H)
    (ZcY B L τ C T N F)
theorem ZjD (B L:ℕ) (τ C:ℝ)
    (T N H M:ℕ) (hM:0 < M) (hTM:T ≤ M) (F:ℕ → ℂ) :
    ZbG B L τ C T N H M F =
      ZbX B L τ C T N H M F:=by
  unfold ZbG ZbX
  rw [ZjA M _ hM]
  · simp_rw [ZjC]
  · intro j hj
    exact ((ZbW.mp (Finset.mem_sdiff.mp hj).1).2).trans hTM
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ZjE
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hMertens:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) →
      T ≤ Zac B → ∀ H M:ℕ,H ≤ T → T ≤ M →
      ∀ ε:ℝ,0 < ε → ∀ᶠ N:ℕ in atTop,
      ∀ L:ℕ,∀ τ C:ℝ,∀ F:ℕ → ℂ,(∀ n,‖F n‖ ≤ 2) →
      |ZaH B L τ C T N F/((B:ℝ)*T) -
        ZbG B L τ C T N H M F| ≤
          K*((H:ℝ)/T+(T:ℝ)/M)+ε:=by
  obtain ⟨Ks,hKs,hshort⟩:=Zjs hFord hMertens
  obtain ⟨Kb,hKb,hblock⟩:=Zjw hFord hMertens
  refine ⟨Ks+Kb,add_pos hKs hKb,?_⟩
  filter_upwards [hshort,hblock] with B hBshort hBblock
  intro T hT hTs hTc H M hHT hTM ε hε
  filter_upwards [hBshort T hT hTs H hHT (hHT.trans hTc) (ε/2) (half_pos hε),
    hBblock T hT hTs hTc M hTM (ε/2) (half_pos hε)] with N hNs hNb
  intro L τ C F hF
  rw [ZjD B L τ C T N H M (hT.trans_le hTM) hTM F]
  have h1:=hNs L τ C F hF
  have h2:=hNb H L τ C F hF
  have hab:=abs_sub_le (ZaH B L τ C T N F/((B:ℝ)*T))
    (ZbF B L τ C T N H F)
    (ZbX B L τ C T N H M F)
  have hcross1:0 ≤ Kb*((H:ℝ)/T):=by positivity
  have hcross2:0 ≤ Ks*((T:ℝ)/M):=by positivity
  have hsum:Ks*(H:ℝ)/T+ε/2+(Kb*(T:ℝ)/M+ε/2) ≤
      (Ks+Kb)*((H:ℝ)/T+(T:ℝ)/M)+ε:=by
    calc
      _ ≤ Ks*(H:ℝ)/T+ε/2+(Kb*(T:ℝ)/M+ε/2)+
          (Kb*((H:ℝ)/T)+Ks*((T:ℝ)/M)):=by linarith only [hcross1,hcross2]
      _ = _:=by ring
  exact hab.trans ((add_le_add h1 h2).trans hsum)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ZjF (H:ℕ → ℕ → ℂ) {C:ℝ}
    (hC:0 ≤ C) (hH : ∀ N n,‖H N n‖ ≤ C) (r:ℕ → ℕ) :
    ∃ (s:ℕ → ℕ),StrictMono s ∧ ∃ V:(q:ℕ+) → ZMod (q:ℕ) → ℂ,
      ∀ q a,Tendsto (fun N => ZaR H (r (s N)) q a)
        atTop (nhds (V q a)):=by
  let K:Set ((q:ℕ+) → ZMod (q:ℕ) → ℂ):=
    {V | ∀ (q:ℕ+) (a:ZMod (q:ℕ)),V q a ∈ Metric.closedBall 0 ((q:ℕ)*C)}
  have hK:IsCompact K:=isCompact_pi_infinite fun (q:ℕ+) =>
    isCompact_pi_infinite fun (_:ZMod (q:ℕ)) => isCompact_closedBall 0 ((q:ℕ)*C)
  have hx (N:ℕ):ZaR H (r N) ∈ K:=by
    intro q a
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Zgx H hC hH (r N) q a
  obtain ⟨V,_,s,hs,hlim⟩:=hK.tendsto_subseq hx
  exact ⟨s,hs,V,fun q a => (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim q)) a⟩
theorem ZjG (H:ℕ → ℕ → ℂ) {C:ℝ}
    (hC:0 ≤ C) (hH : ∀ N n,‖H N n‖ ≤ C) (r:ℕ → ℕ) (hr:StrictMono r)
    {β:ℂ} (hmean:Tendsto (fun N => (∑ n ∈ range (r N),H (r N) n)/(r N:ℂ))
      atTop (nhds β)) :
    ∃ (s:ℕ → ℕ),StrictMono s ∧ ∃ W:ResidueProfile,W.mean = β ∧
      ∀ (B L:ℕ) (τ C' : ℝ) (T:ℕ),
        Tendsto (fun N => (∑ n ∈ range (r (s N)),H (r (s N)) n *
          (Zaz B L τ C' (ZaA B T) n:ℂ)) /
            (r (s N):ℂ)) atTop
          (nhds (W.correlation (Zbf B) (ZaZ B L τ C' T))):=by
  obtain ⟨s,hs,V,hV⟩:=ZjF H hC hH r
  let t:ℕ → ℕ:=r ∘ s
  have ht:StrictMono t:=hr.comp hs
  have hbound (q:ℕ+) (a:ZMod (q:ℕ)) : ‖V q a‖ ≤ C:=
    Zgz H hH ht (hV q a)
  have henergy (q:ℕ+):residueEnergy (V q) ≤ C^2:=by
    unfold residueEnergy
    have hq:(0:ℝ) < (q:ℕ):=by exact_mod_cast q.pos
    apply (div_le_iff₀ hq).mpr
    calc
      _ ≤ ∑ _a:ZMod (q:ℕ),C^2:=sum_le_sum fun a _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hbound q a) 2
      _ = _:=by simp [mul_comm]
  let W:ResidueProfile:={
    value:=V
    compatible:=ZgB H t V hV
    energy_bounded:=⟨C^2,by rintro _ ⟨q,rfl⟩; exact henergy q⟩ }
  have hW (q:ℕ+) (f:ZMod (q:ℕ) → ℂ):=ZcL H t V hV q f
  have hm:=hW 1 (fun _ => 1)
  simp only [ZbB,mul_one] at hm
  have hβ:W.mean = β:=tendsto_nhds_unique hm (hmean.comp hs.tendsto_atTop)
  refine ⟨s,hs,W,hβ,?_⟩
  intro B L τ C' T
  have h:=hW (Zbf B) (ZaZ B L τ C' T)
  have he (n:ℕ):ZaZ B L τ C' T (n:ZMod (Zbf B:ℕ)) =
      (Zaz B L τ C' (ZaA B T) n:ℂ):=by
    exact congrArg (fun x:ℝ => (x:ℂ))
      (ZdB B L n τ C' (ZaA B T))
  simpa only [ZbB,he,ResidueProfile.correlation,t,Function.comp_def] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ZjH [hMom:Fact AmplifierMoments]
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput)
    {ι:Type*} [Fintype ι]
    (J:ℕ) (hJ:0 < J) (k:ι → ℕ) (hk : ∀ i,1 ≤ k i)
    (z:ι → ℂ) (hz : ∀ i,‖z i‖ = 1)
    (H:ℕ → ℕ → ℂ) (hH : ∀ N n,‖H N n‖ ≤ 2)
    (r:ℕ → ℕ) (hr:StrictMono r) {β:ℂ} (hβ:β ≠ 0)
    (hmean:Tendsto (fun N => (∑ n ∈ range (r N),
      star (Zav J k z (r N) n)*H (r N) n)/(r N:ℂ)) atTop (nhds β)) :
    ∃ (s:ℕ → ℕ),StrictMono s ∧ ∃ e:ℝ,0 < e ∧
      ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ → ∃ C₀:ℝ,0 ≤ C₀ ∧
        ∀ C:ℝ,C₀ ≤ C → ∀ᶠ B:ℕ in atTop,∀ᶠ N:ℕ in atTop,
          e ≤ Zbu B L τ C (Zax B)
            (Zai (Zad B)) (H (r (s N))) (r (s N)) /
              ((B:ℝ)*Zad B):=by
  let A:ℕ → ℕ → ℂ:=fun N n => star (Zav J k z N n)*H N n
  have hA : ∀ N n,‖A N n‖ ≤ 2:=by
    intro N n
    dsimp only [A]
    rw [norm_mul,norm_star]
    have hg:=Zcp (fun i => primeBin (N:ℝ) J (k i)) z hz n
    exact (mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans (by simpa using hH N n)
  obtain ⟨s,hs,W,hW,hl⟩:=ZjG A (by norm_num) hA r hr hmean
  obtain ⟨d,hd,hdB⟩:=ZgD hFord hM W (by rwa [hW])
  let δ:ℝ:=d*‖β‖/2
  have hδ:0 < δ:=div_pos (mul_pos hd (norm_pos_iff.mpr hβ)) (by norm_num)
  refine ⟨s,hs,δ^2/2,div_pos (sq_pos_of_pos hδ) (by norm_num),?_⟩
  intro L τ hL hτ
  obtain ⟨C₀,hC₀,hCb⟩:=hdB L τ hL hτ
  refine ⟨C₀,hC₀,?_⟩
  intro C hC
  filter_upwards [hCb C hC Zad Zcq,
    Zcq,eventually_gt_atTop 1] with B hBW hTB hB
  apply Zha J hJ k hk z hz H (r ∘ s) (hr.comp hs) hB hTB.1 L τ C hδ
    (w:=W.correlation (Zbf B)
      (ZaZ B L τ C (Zad B)))
  · rw [hW] at hBW
    dsimp only [δ]
    linarith
  · exact hl B L τ C (Zad B)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ZjI [hMom:Fact AmplifierMoments]
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput)
    {ι κ:Type*} [Fintype ι] [Fintype κ]
    (J₁:ℕ) (hJ₁:0 < J₁) (k₁:ι → ℕ) (hk₁ : ∀ i,1 ≤ k₁ i)
    (z₁:ι → ℂ) (hz₁ : ∀ i,‖z₁ i‖ = 1)
    (J₂:ℕ) (hJ₂:0 < J₂) (k₂:κ → ℕ) (hk₂ : ∀ i,1 ≤ k₂ i)
    (z₂:κ → ℂ) (hz₂ : ∀ i,‖z₂ i‖ = 1) (μ:ℂ) (hμ : ‖μ‖ ≤ 1)
    (r:ℕ → ℕ) (hr:StrictMono r) {β:ℂ} (hβ:β ≠ 0)
    (hmean:Tendsto (fun N => (∑ n ∈ range (r N),
      star (Zav J₁ k₁ z₁ (r N) n)*(Zav J₂ k₂ z₂ (r N) (n+1)-μ)) /
        (r N:ℂ)) atTop (nhds β)) :
    ∃ (s:ℕ → ℕ),StrictMono s ∧ ∃ e:ℝ,0 < e ∧
      ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ → τ ≤ samplingTau →
        ∃ C₀:ℝ,0 ≤ C₀ ∧ ∀ C:ℝ,C₀ ≤ C →
          ∀ᶠ B:ℕ in atTop,∀ᶠ N:ℕ in atTop,
            e ≤ ZaH B L τ C (Zad B) (r (s N))
              (fun n => Zav J₂ k₂ z₂ (r (s N)) n-μ) /
                ((B:ℝ)*Zad B):=by
  let H:ℕ → ℕ → ℂ:=fun N n => Zav J₂ k₂ z₂ N (n+1)-μ
  have hH : ∀ N n,‖H N n‖ ≤ 2:=fun N n =>
    ZcM (fun i => primeBin (N:ℝ) J₂ (k₂ i)) z₂ hz₂ μ hμ (n+1)
  obtain ⟨s,hs,e,he,hE⟩:=ZjH
    hFord hM J₁ hJ₁ k₁ hk₁ z₁ hz₁ H hH r hr hβ hmean
  refine ⟨s,hs,e/2,half_pos he,?_⟩
  intro L τ hL hτ hτsmall
  obtain ⟨C₀,hC₀,hC⟩:=hE L τ hL hτ
  refine ⟨C₀,hC₀,?_⟩
  intro C hCC
  have hOff:=Zhe hFord hM hL hτ.le hτsmall C H hH (r ∘ s) (hr.comp hs) he (hC C hCC)
  filter_upwards [hOff,ZdS] with B hB hT
  have hgraph:=Zhv J₂ hJ₂ k₂ hk₂ z₂ μ B L τ C
    (Zad B) hT
  filter_upwards [hB,(hr.comp hs).tendsto_atTop.eventually hgraph] with N hN hGN
  simp only [Function.comp_apply] at hGN
  change e/2 ≤ ZbC B L τ C (Zax B)
    (Zai (Zad B))
    (fun m => Zav J₂ k₂ z₂ (r (s N)) (m+1)-μ) (r (s N))/_ at hN
  rwa [hGN] at hN
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem ZjJ (A T:ℕ) (hT:0 < T) :
    (((T/A:ℕ):ℝ)/(T:ℝ)+(T:ℝ)/(A*T:ℕ)) ≤ 2/(A:ℝ):=by
  have hT' : (T:ℝ) ≠ 0:=by exact_mod_cast hT.ne'
  have hfloor:=div_le_div_of_nonneg_right
    (Nat.cast_div_le (m:=T) (n:=A):((T/A:ℕ):ℝ) ≤ (T:ℝ)/A)
    (Nat.cast_nonneg T)
  have he1:((T:ℝ)/A)/T = 1/(A:ℝ):=by field_simp
  have he2:(T:ℝ)/(A*T:ℕ) = 1/(A:ℝ):=by push_cast; field_simp
  rw [he1] at hfloor
  rw [he2]
  rw [show (2:ℝ)/(A:ℝ) = 1/(A:ℝ)+1/(A:ℝ) by ring]
  linarith only [hfloor]
theorem ZjK
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hMertens:PublishedInputs.PrimeReciprocalMertensInput)
    {e:ℝ} (he:0 < e) :
    ∃ A:ℕ,0 < A ∧ ∀ (L:ℕ) (τ C:ℝ) (r:ℕ → ℕ),StrictMono r →
      ∀ F:ℕ → ℕ → ℂ,(∀ N n,‖F N n‖ ≤ 2) →
      (∀ᶠ B:ℕ in atTop,∀ᶠ N:ℕ in atTop,
        e ≤ ZaH B L τ C (Zad B) (r N) (F (r N)) /
          ((B:ℝ)*Zad B)) →
      ∀ᶠ B:ℕ in atTop,∀ᶠ N:ℕ in atTop,
        e/2 ≤ ZbG B L τ C (Zad B) (r N)
          (Zad B/A) (A*Zad B) (F (r N)):=by
  obtain ⟨K,hK,happrox⟩:=ZjE hFord hMertens
  obtain ⟨A,hA⟩:=exists_nat_gt (max (1:ℝ) (8*K/e))
  have hA1:(1:ℝ) < A:=lt_of_le_of_lt (le_max_left _ _) hA
  have hApos:0 < A:=by exact_mod_cast (lt_trans (by norm_num:(0:ℝ) < 1) hA1)
  have hAlarge:8*K/e < (A:ℝ):=lt_of_le_of_lt (le_max_right _ _) hA
  have herror:K*(2/(A:ℝ)) < e/4:=by
    have hAreal:(0:ℝ) < A:=by exact_mod_cast hApos
    have hprod:=(div_lt_iff₀ he).mp hAlarge
    have hh:8*K/(A:ℝ) < e:=(div_lt_iff₀ hAreal).mpr (by nlinarith only [hprod])
    calc
      _ = (8*K/(A:ℝ))/4:=by ring
      _ < e/4:=div_lt_div_of_pos_right hh (by norm_num)
  refine ⟨A,hApos,?_⟩
  intro L τ C r hr F hF hgraph
  filter_upwards [happrox,hgraph,Zcq,
    ZdS] with B hB hGraph hT hTc
  let T:=Zad B
  have hTM:T ≤ A*T:=by nlinarith [hApos]
  have happ:=hB T hT.1 hT.2 hTc (T/A) (A*T) (Nat.div_le_self _ _) hTM
    (e/4) (by positivity)
  filter_upwards [hr.tendsto_atTop.eventually happ,hGraph] with N hN hGN
  have hbound:=hN L τ C (F (r N)) (hF (r N))
  have hscale:=mul_le_mul_of_nonneg_left (ZjJ A T hT.1) hK.le
  have hdiff:=(le_abs_self
    (ZaH B L τ C T (r N) (F (r N))/((B:ℝ)*T) -
      ZbG B L τ C T (r N) (T/A) (A*T) (F (r N)))).trans hbound
  change e ≤ ZaH B L τ C T (r N) (F (r N))/((B:ℝ)*T) at hGN
  linarith only [hdiff,hGN,hscale,herror]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ZjL [hMom:Fact AmplifierMoments]
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput)
    {ι κ:Type*} [Fintype ι] [Fintype κ]
    (J₁:ℕ) (hJ₁:0 < J₁) (k₁:ι → ℕ) (hk₁ : ∀ i,1 ≤ k₁ i)
    (z₁:ι → ℂ) (hz₁ : ∀ i,‖z₁ i‖ = 1)
    (J₂:ℕ) (hJ₂:0 < J₂) (k₂:κ → ℕ) (hk₂ : ∀ i,1 ≤ k₂ i)
    (z₂:κ → ℂ) (hz₂ : ∀ i,‖z₂ i‖ = 1) (μ:ℂ) (hμ : ‖μ‖ ≤ 1)
    (r:ℕ → ℕ) (hr:StrictMono r) {β:ℂ} (hβ:β ≠ 0)
    (hmean:Tendsto (fun N => (∑ n ∈ range (r N),
      star (Zav J₁ k₁ z₁ (r N) n)*(Zav J₂ k₂ z₂ (r N) (n+1)-μ)) /
        (r N:ℂ)) atTop (nhds β)) :
    ∃ (s:ℕ → ℕ),StrictMono s ∧ ∃ (e:ℝ) (A:ℕ),0 < e ∧ 0 < A ∧
      ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ → τ ≤ samplingTau →
        ∃ C₀:ℝ,0 ≤ C₀ ∧ ∀ C:ℝ,C₀ ≤ C →
          ∀ᶠ B:ℕ in atTop,∀ᶠ N:ℕ in atTop,
            e ≤ ZbG B L τ C (Zad B) (r (s N))
              (Zad B/A) (A*Zad B)
              (fun n => Zav J₂ k₂ z₂ (r (s N)) n-μ):=by
  obtain ⟨s,hs,e,he,hgraph⟩:=ZjI
    hFord hM J₁ hJ₁ k₁ hk₁ z₁ hz₁ J₂ hJ₂ k₂ hk₂ z₂ hz₂ μ hμ r hr hβ hmean
  obtain ⟨A,hA,hblocks⟩:=ZjK hFord hM he
  refine ⟨s,hs,e/2,A,half_pos he,hA,?_⟩
  intro L τ hL hτ hτsmall
  obtain ⟨C₀,hC₀,hC⟩:=hgraph L τ hL hτ hτsmall
  refine ⟨C₀,hC₀,?_⟩
  intro C hCC
  exact hblocks L τ C (r ∘ s) (hr.comp hs)
    (fun N n => Zav J₂ k₂ z₂ N n-μ)
    (fun N n => ZcM
      (fun i => primeBin (N:ℝ) J₂ (k₂ i)) z₂ hz₂ μ hμ n) (hC C hCC)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology
noncomputable def Zcv {ι:Type*} [Fintype ι]
    (J₁:ℕ) (k₁:ι → ℕ) (z₁:ι → ℂ) (J₂:ℕ)
    (z₂:Fin (J₂-1) → ℂ) (μ:ℂ) (N:ℕ):ℂ:=
  (∑ n ∈ range N,star (Zav J₁ k₁ z₁ N n) *
    (Zav J₂ (fun i:Fin (J₂-1) => i.val+1) z₂ N (n+1)-μ))/(N:ℂ)
theorem ZjM {ι:Type*} [Fintype ι]
    (J₁:ℕ) (k₁:ι → ℕ) (z₁:ι → ℂ) (hz₁ : ∀ i,‖z₁ i‖ = 1)
    (J₂:ℕ) (z₂:Fin (J₂-1) → ℂ) (hz₂ : ∀ i,‖z₂ i‖ = 1)
    (μ:ℂ) (hμ : ‖μ‖ ≤ 1) (N:ℕ) :
    ‖Zcv J₁ k₁ z₁ J₂ z₂ μ N‖ ≤ 2:=by
  have hterm (n:ℕ) : ‖star (Zav J₁ k₁ z₁ N n) *
      (Zav J₂ (fun i:Fin (J₂-1) => i.val+1) z₂ N (n+1)-μ)‖ ≤ 2:=by
    rw [norm_mul,norm_star]
    have h₁:=Zcp (fun i => primeBin (N:ℝ) J₁ (k₁ i)) z₁ hz₁ n
    have h₂:=ZcM (fun i:Fin (J₂-1) => primeBin (N:ℝ) J₂ (i.val+1))
      z₂ hz₂ μ hμ (n+1)
    exact (mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  unfold Zcv
  rw [norm_div,Complex.norm_natCast]
  by_cases hN:N = 0
  · simp [hN]
  have hs:=norm_sum_le_of_le (range N) (fun n _ => hterm n)
  simp only [sum_const,nsmul_eq_mul,Finset.card_range] at hs
  exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hN:(0:ℝ) < N)).mpr (by simpa only [mul_comm] using hs)
end JointDickman
end OAI
open OAI.JointDickman Filter Topology Finset OMA.R_erdos_928_R1_H3_R1_H4_R1

set_option maxHeartbeats 600000 in
private theorem moment_ident :
    moments.choose = fun B L t C T =>
      ZaD B L t C (ZaA B T):=
  moments.choose_spec
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
open ArithmeticFunction (cardFactors) in
open scoped Classical in
open Real in
private theorem graph_ident (B N A:ℕ) (t C:ℝ) (f:ℕ → ℂ) :
    graphMean.choose B t C N A f =
    ZbG B 10000 t C (Zad B) N
      (Zad B/A) (A*Zad B) f:=by
  rw [graphMean.choose_spec]
  change
    let T:=⌊(B:ℝ)^(8/25:ℝ)⌋₊;let M:=A*T;let y:=B^1000
    let r:=(B:ℝ)/(1000*log B)
    let P:=(Nat.primesLE ⌊exp (4*(B:ℝ))⌋₊).filter fun p:ℕ↦(y:ℝ)<p
    let V:=(∏p∈P,p)*N;let S:=fun n:ℕ↦P.filter fun p↦p∣n
    let e:=fun i:ℕ↦(2:ℝ)^i*log y
    let R:=fun n:ℕ↦(∀i∈Icc 1 (10000:ℕ),let g:=(i:ℝ)/(10000:ℕ);let u:ℝ:=(if g<1 then (S n).filter fun p:ℕ↦log p≤(B:ℝ)^g else S n).card;(g/2-t)*log r≤u∧u≤(g/2+t)*log r)∧∀i,2/5*log (B/e i)-C≤(((S n).filter fun p:ℕ↦e i<log p).card:ℝ)
    let w:=fun n:ℕ↦if R n then r^(1/2:ℝ)*(1/2)^(S n).card else 0
    let v:=fun n:ℕ↦if R n then log y*r^(1/2:ℝ)*(if Disjoint n.primeFactors (Nat.primesLE y)then if Squarefree n then (1/2:ℝ)^cardFactors n else 0 else 0)else 0
    let h:ContDiffBump (11/8:ℝ):=⟨1/8,1/4,by norm_num,by norm_num⟩
    let U:=P.powerset;let p:=fun z:Finset ℕ↦∏i∈z,i
    let d:=fun z:Finset ℕ×Finset ℕ×Finset ℕ↦((p z.2.1:ℤ)-p z.2.2)/p z.1
    let G:=(U×ˢ U×ˢ U).filter fun z↦z.2.1≠z.2.2∧d z≠0∧(d z).natAbs<T∧(p z.2.1:ℤ)-p z.2.2=d z*p z.1∧(p z.2.1).Coprime (d z).natAbs
    let J:=fun x:ℕ↦(Icc (-(x:ℤ)) x).erase 0
    (∑s∈Icc (1-(M:ℤ)) V,∑j∈J T \ J (T/A),∑i∈(Icc 1 (M:ℤ)).filter (fun i↦i+j∈Icc 1 (M:ℤ)),if s+i∈Icc 1 (V:ℤ)then let n:=(s+i).toNat;(∑z∈G,let a:=p z.2.1;let b:=p z.2.2;let c:=p z.1;let m:=(c*(n/b)-1)/a;if d z=j∧n∈((Icc 1 (b*N)).filter fun x↦let l:=(c*(x/b)-1)/a;b∣x∧(a:ℤ)∣(x:ℤ)+d z∧a*l<N∧b*l<N) then h (log c/B)*v c*w m*(v a*w (n/b)*h (a/((T:ℝ)*c)))*(v b*w (((n:ℤ)+d z).toNat/a)*h (b/((T:ℝ)*c)))else 0)*(star (f n)*f ((n:ℤ)+j).toNat).re/((B:ℝ)*T*N)else 0)/(M:ℝ) =
       ZbG B 10000 t C (Zad B) N
         (Zad B/A) (A*Zad B) f
  intro T M y r P V S e good w v h U p d G J
  have hw:w = Zal B 10000 t C:=by
    funext n
    have hg:good n ↔ RegularPrimeSet B 10000 t C (ZaC B n):=by rfl
    by_cases hn:good n
    · simp only [w,Zal,ZaV,if_pos hn,if_pos (hg.mp hn)] <;> rfl
    · simp only [w,Zal,ZaV,if_neg hn,if_neg (mt hg.mpr hn)]
  have hv:v = Zaf B 10000 t C:=by
    funext n
    have hg:good n ↔ RegularPrimeSet B 10000 t C (ZaC B n):=by rfl
    by_cases hn:good n
    · simp only [v,Zaf,if_pos hn,if_pos (hg.mp hn)] <;> rfl
    · simp only [v,Zaf,if_neg hn,if_neg (mt hg.mpr hn)]
  rw [hw,hv]
  rfl


set_option maxHeartbeats 1400000 in
theorem OMA.solution:OMA.R_erdos_928_R1_H3_R1_H4_R1.H2:=by
  intro hmr momentsBound upper
  rw [moment_ident] at momentsBound
  letI:Fact AmplifierMoments:=⟨momentsBound⟩
  intro J hJ L z w hz hw u hu hcenter
  let k:=fun i:Fin (J-1) => i.val+1
  have hk (i:Fin (J-1)):1 ≤ k i:=Nat.succ_pos _
  change Tendsto (Zcv J k z J w u) atTop (𝓝 0)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨r,hr,hnr⟩:=strictMono_subseq_of_tendsto_atTop hns
  have hbound (n:ℕ):Zcv J k z J w u (ns (r n)) ∈
      Metric.closedBall (0:ℂ) 2:=by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact ZjM J k z hz J w hw u hu _
  obtain ⟨β,_,s,hs,hlim⟩:=(isCompact_closedBall (0:ℂ) 2).tendsto_subseq hbound
  have hzero:β = 0:=by
    by_contra hβ
    obtain ⟨l,hl,e,A,he,hA,hpos⟩:=ZjL
      ZiZ hmr J hJ k hk z hz J hJ k hk w hw u hu
      (ns ∘ r ∘ s) (hnr.comp hs) hβ hlim
    obtain ⟨t,ht,ht',hneg⟩:=upper J hJ w hw u hu hcenter A hA
    obtain ⟨c,_,hp⟩:=hpos 10000 t (by norm_num) ht ht'
    obtain ⟨C,hc,hC⟩:=((eventually_ge_atTop c).and (hneg e he)).exists
    obtain ⟨B,hB,hB'⟩:=((hp C hc).and hC).exists
    have hsub:=((hnr.comp hs).comp hl).tendsto_atTop.eventually hB'
    obtain ⟨N,hN,hN'⟩:=(hB.and hsub).exists
    rw [graph_ident] at hN'
    exact (not_lt_of_ge hN) hN'
  exact ⟨r ∘ s,by simpa only [hzero,Function.comp_def] using hlim⟩
