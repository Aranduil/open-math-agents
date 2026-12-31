import OMAReductions.R_erdos_371_R1_H2_R2_H2_R1_H4_R1
/-!
改编自 OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15（Apache-2.0），
使用平滑放大的一阶矩、二阶矩与算术图相关估计。
-/
namespace OAI
namespace JointDickman
open ArithmeticFunction Finset
noncomputable def zbI (z:ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if Squarefree n then z^cardFactors n else 0,by simp⟩
noncomputable def zbr (E:Finset ℕ) (z:ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if Disjoint n.primeFactors E then zbI z n else 0,by simp⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def zjI (z Y:ℝ):ℝ:=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊,zbI z n
noncomputable def zjH (z:ℝ):ℝ:=
  (∏' p : {p:ℕ // p.Prime},
    (1+z/(p.val:ℝ))*(1 - 1/(p.val:ℝ))^z)/Real.Gamma z
namespace PublishedInputs
def zko:Prop:=
  ∀ z:ℝ,z=1/4 ∨ z=1/2 →
    ∃ c:ℕ → ℝ,c 0=zjH z ∧ 0 < c 0 ∧
      ∀ H:ℕ,∃ C:ℝ,0≤C ∧ ∀ Y:ℝ,3≤Y →
        |zjI z Y -
          Y * ∑ j ∈ range (H+1),c j*(Real.log Y)^(z - 1 - j)| ≤
            C*Y*(Real.log Y)^(z - 2 - H)
def PrimeReciprocalMertensInput:Prop:=
  ∃ M C:ℝ,0≤C ∧ ∀ x:ℝ,2≤x →
    |(∑ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ)) -
      Real.log (Real.log x) - M| ≤ C/Real.log x
def zkn:Prop:=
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
noncomputable def zcp:ℝ:=(1 - Real.log 2)/2
noncomputable def zar (τ:ℝ):ℝ:=zcp+τ*Real.log 2
noncomputable def zby:ℝ:=1/1000
theorem zkh:0 < zcp:=by
  have h:=Real.log_two_lt_d9
  unfold zcp
  linarith
theorem zeC:Monotone zar:=by
  intro a b hab
  unfold zar
  have hmul:=mul_le_mul_of_nonneg_right hab
    (Real.log_nonneg (show (1:ℝ)≤2 by norm_num))
  linarith
theorem zjv :
    2*zar zby < (32/100:ℝ) ∧
      (7/100:ℝ) < 1 - 6*zar zby ∧
      (229/1000:ℝ) < 1 - 5*zar zby:=by
  have hlo:=Real.log_two_gt_d9
  have hhi:=Real.log_two_lt_d9
  unfold zar zcp zby
  constructor
  · linarith
  constructor <;> linarith
theorem zki {τ:ℝ} (hτ:τ≤zby) :
    2*zar τ < (32/100:ℝ) ∧
      (7/100:ℝ) < 1 - 6*zar τ ∧
      (229/1000:ℝ) < 1 - 5*zar τ:=by
  have hm:=zeC hτ
  obtain ⟨h₂,h₆,h₅⟩:=zjv
  constructor
  · linarith
  constructor <;> linarith
theorem zei {a b:ℝ} (hab:a < b) :
    Tendsto (fun B:ℝ => B^a/B^b) atTop (𝓝 0):=by
  have h:=tendsto_rpow_neg_atTop (sub_pos.mpr hab)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
  rw [← Real.rpow_sub hB]
  congr 1
  ring
theorem ziG {k:ℕ} (hk:k < 1000) :
    Tendsto (fun B:ℝ => B^k/B^(1000:ℕ)) atTop (𝓝 0):=by
  have h:(k:ℝ) < (1000:ℝ):=by exact_mod_cast hk
  have hlim:=zei h
  change Tendsto (fun B:ℝ => B^(k:ℝ)/B^((1000:ℕ):ℝ))
    atTop (𝓝 0) at hlim
  simpa only [Real.rpow_natCast] using hlim
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology BigOperators
noncomputable def zaz (N y:ℝ):Finset ℕ:=
  (Nat.primesLE ⌊N⌋₊).filter (fun p => y < (p:ℝ))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def zbv (x:ℝ):ℝ:=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊,1/(p:ℝ)
theorem zdr (N:ℕ) :
    Nat.primesLE N=(Icc 2 N).filter Nat.Prime:=by
  apply Finset.ext
  intro p
  simp only [Nat.mem_primesLE,mem_filter,mem_Icc]
  constructor
  · rintro ⟨hle,hp⟩
    exact ⟨⟨hp.two_le,hle⟩,hp⟩
  · rintro ⟨⟨_,hle⟩,hp⟩
    exact ⟨hle,hp⟩
theorem zig {N y:ℝ} (hy:0≤y) :
    zaz N y=Nat.primesLE ⌊N⌋₊ \ Nat.primesLE ⌊y⌋₊:=by
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff]
  simp only [zaz,Finset.mem_filter,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpN,hp⟩,hpy⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    rintro ⟨hpy',_⟩
    exact (not_le_of_gt hpy) ((Nat.le_floor_iff hy).mp hpy')
  · rintro ⟨⟨hpN,hp⟩,hnot⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    by_contra h
    exact hnot ⟨Nat.le_floor (le_of_not_gt h),hp⟩
theorem zih {N y:ℝ} (hy:0≤y) (hyN:y≤N) :
    (∑ p ∈ zaz N y,1/(p:ℝ))=zbv N - zbv y:=by
  have hsub:Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊N⌋₊:=by
    intro p hp
    obtain ⟨hpy,hp⟩:=Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpy.trans (Nat.floor_mono hyN),hp⟩
  rw [zig hy]
  exact eq_sub_of_add_eq (sum_sdiff hsub)
namespace PublishedInputs
end PublishedInputs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def zam {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (S:Finset α):ℝ:=
  (∏ p ∈ S,q p) * ∏ p ∈ P \ S,(1 - q p)
theorem zcF {α:Type*} [DecidableEq α]
    {P S:Finset α} {q:α → ℝ} (hS:S ⊆ P)
    (hq : ∀ p ∈ P,0≤q p ∧ q p≤1) :
    0≤zam P q S:=by
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun p hp => (hq p (hS hp)).1)
  · exact Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hq p
      (Finset.mem_sdiff.mp hp).1).2)
theorem zcY {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) :
    ∑ S ∈ P.powerset,zam P q S=1:=by
  simp only [zam]
  rw [← Finset.prod_add]
  simp
theorem zcZ {α:Type*} [DecidableEq α]
    (P:Finset α) (q v:α → ℝ) :
    ∑ S ∈ P.powerset,zam P q S*(∏ p ∈ S,v p) =
      ∏ p ∈ P,(1 - q p+q p*v p):=by
  calc
    _ = ∑ S ∈ P.powerset,
        (∏ p ∈ S,q p*v p) * ∏ p ∈ P \ S,(1 - q p):=by
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.prod_mul_distrib]
      unfold zam
      ring
    _ = _:=by rw [← Finset.prod_add]; congr 1; ext p; ring
theorem zcx {P:Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    {S T:Finset ℕ} (hS:S ⊆ P) (hT:T ⊆ P)
    (heq:(∏ p ∈ S,p) = ∏ p ∈ T,p):S=T:=by
  have hSF:=Nat.primeFactors_prod (fun p hp => hP p (hS hp))
  have hTF:=Nat.primeFactors_prod (fun p hp => hP p (hT hp))
  rw [← hSF,← hTF,heq]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def zbQ {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    (a : ∀ i,Ω i → ℝ) (x : ∀ i,Ω i):ℝ:=∏ i,a i (x i)
theorem zgX {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    (a : ∀ i,Ω i → ℝ) (ha : ∀ i x,0≤a i x) (x : ∀ i,Ω i) :
    0≤zbQ a x:=
  Finset.prod_nonneg (fun i _ => ha i (x i))
theorem zgY {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι → Type*}
    [∀ i,Fintype (Ω i)] (a : ∀ i,Ω i → ℝ)
    (ha : ∀ i,∑ x,a i x=1) : ∑ x,zbQ a x=1:=by
  classical
  unfold zbQ
  rw [← Fintype.prod_sum]
  simp only [ha,Finset.prod_const_one]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zeB (Q:Finset ℕ) {N:ℕ} (hN:N ≠ 0)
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
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zed {x:ℝ} (hx:0≤x) (hxhalf:x≤1/2) :
    |Real.log (1 - x)+x| ≤ 2*x^2:=by
  have habs : |x| < 1:=by rw [abs_of_nonneg hx]; linarith
  have h:=Real.abs_log_sub_add_sum_range_le habs 1
  have hbase : |Real.log (1 - x)+x| ≤ x^2/(1 - x):=by
    simpa [abs_of_nonneg hx,add_comm] using h
  have hden:0 < 1 - x:=by linarith
  apply hbase.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith [sq_nonneg x,mul_nonneg (sq_nonneg x) (show 0≤1 - 2*x by linarith)]
theorem zhb {ι:Type*} (P:Finset ι) (x:ι → ℝ)
    (hx : ∀ i ∈ P,0≤x i ∧ x i≤1/2) :
    |Real.log (∏ i ∈ P,(1 - x i)) + ∑ i ∈ P,x i| ≤ 2 * ∑ i ∈ P,(x i)^2:=by
  rw [Real.log_prod (fun i hi => by linarith [(hx i hi).2]),← sum_add_distrib]
  calc
    _ ≤ ∑ i ∈ P,|Real.log (1 - x i)+x i|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ P,2*(x i)^2:=sum_le_sum fun i hi =>
      zed (hx i hi).1 (hx i hi).2
    _ = _:=(mul_sum _ _ _).symm
theorem ziS (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    {z:ℝ} (hz:0≤z) (hz1:z≤1) {N:ℕ} (hN:N ≠ 0)
    (hcut : ∀ p ∈ P,N < p) :
    |Real.log (∏ p ∈ P,(1 - z/(p:ℝ)))+z * ∑ p ∈ P,1/(p:ℝ)| ≤
      2*z^2/(N:ℝ):=by
  have hx (p:ℕ) (hp:p ∈ P):0≤z/(p:ℝ) ∧ z/(p:ℝ)≤1/2:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).pos
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (hP p hp).two_le
    exact ⟨div_nonneg hz hp0.le,(div_le_iff₀ hp0).mpr (by linarith)⟩
  have h:=zhb P (fun p => z/(p:ℝ)) hx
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
        (mul_le_mul_of_nonneg_left (zeB P hN hcut) (sq_nonneg z))
        (by norm_num)
    _ = _:=by ring
theorem zeb {ι:Type*} (P:Finset ι) (x:ι → ℝ)
    (hx : ∀ i ∈ P,0≤x i ∧ x i≤1/2) :
    (∏ i ∈ P,(1 - x i)⁻¹)≤Real.exp (2 * ∑ i ∈ P,x i):=by
  have hpoint (i:ι) (hi:i ∈ P):(1 - x i)⁻¹≤Real.exp (2*x i):=by
    have hpos:0 < 1 - x i:=by linarith [(hx i hi).2]
    have herr:=zed (hx i hi).1 (hx i hi).2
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
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def zas (P:Finset ℕ) (z:ℝ):ℝ:=
  ∏ p ∈ P,(1 - z/(p:ℝ))
theorem zel
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C:ℝ,0≤C ∧ ∀ X Y:ℝ,2≤X → X≤Y →
      |(∑ p ∈ zaz Y X,1/(p:ℝ)) -
        (Real.log (Real.log Y) - Real.log (Real.log X))| ≤
        C/Real.log Y+C/Real.log X:=by
  obtain ⟨M,C,hC,hbound⟩:=hM
  refine ⟨C,hC,fun X Y hX hXY => ?_⟩
  have hY:2≤Y:=hX.trans hXY
  have h₁ : |zbv X - Real.log (Real.log X) - M| ≤ C/Real.log X:=by
    simpa [zbv,zdr] using hbound X hX
  have h₂ : |zbv Y - Real.log (Real.log Y) - M| ≤ C/Real.log Y:=by
    simpa [zbv,zdr] using hbound Y hY
  rw [zih (by linarith) hXY]
  calc
    _ = |(zbv Y - Real.log (Real.log Y) - M) -
        (zbv X - Real.log (Real.log X) - M)|:=by congr 1; ring
    _ ≤ |zbv Y - Real.log (Real.log Y) - M| +
        |zbv X - Real.log (Real.log X) - M|:=abs_sub _ _
    _ ≤ _:=add_le_add h₂ h₁
theorem ziM
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C:ℝ,0≤C ∧ ∀ (N:ℕ) (Y z:ℝ),2≤N → (N:ℝ)≤Y →
      0≤z → z≤1 →
      |Real.log (zas (zaz Y N) z) +
        z*Real.log (Real.log Y/Real.log N)| ≤
        2*z^2/(N:ℝ)+z*(C/Real.log Y+C/Real.log N):=by
  obtain ⟨C,hC,hinterval⟩:=zel hM
  refine ⟨C,hC,fun N Y z hN hNY hz hz1 => ?_⟩
  have hNreal:(2:ℝ)≤N:=by exact_mod_cast hN
  have hlogN:0 < Real.log N:=Real.log_pos (by linarith)
  have hlogY:0 < Real.log Y:=Real.log_pos (by linarith)
  have hP : ∀ p ∈ zaz Y (N:ℝ),p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hcut : ∀ p ∈ zaz Y (N:ℝ),N < p:=by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2
  have h₁:=ziS (zaz Y N) hP hz hz1
    (show N ≠ 0 by omega) hcut
  have h₂:=hinterval (N:ℝ) Y hNreal hNY
  have hlog:Real.log (Real.log Y/Real.log N) =
      Real.log (Real.log Y) - Real.log (Real.log N):=
    Real.log_div hlogY.ne' hlogN.ne'
  let S:=∑ p ∈ zaz Y (N:ℝ),1/(p:ℝ)
  change |Real.log (zas (zaz Y N) z)+z*Real.log (Real.log Y/Real.log N)| ≤ _
  calc
    _ = |(Real.log (zas (zaz Y N) z)+z*S) +
        z*(Real.log (Real.log Y/Real.log N) - S)|:=by congr 1; ring
    _ ≤ |Real.log (zas (zaz Y N) z)+z*S| +
        |z*(Real.log (Real.log Y/Real.log N) - S)|:=abs_add_le _ _
    _≤2*z^2/(N:ℝ)+z*(C/Real.log Y+C/Real.log N):=by
      apply add_le_add h₁
      rw [abs_mul,abs_of_nonneg hz,abs_sub_comm,hlog]
      exact mul_le_mul_of_nonneg_left h₂ hz
theorem ziN
    (hM:PublishedInputs.PrimeReciprocalMertensInput)
    (N:ℕ → ℕ) (Y:ℕ → ℝ) (hN:Tendsto N atTop atTop)
    (hY:Tendsto Y atTop atTop) (hNY : ∀ᶠ B in atTop,(N B:ℝ)≤Y B)
    {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    Tendsto (fun B => zas (zaz (Y B) (N B)) z *
      (Real.log (Y B)/Real.log (N B))^z) atTop (𝓝 1):=by
  obtain ⟨C,_,hbound⟩:=ziM hM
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
  let E:=fun B => Real.log (zas (zaz (Y B) (N B)) z) +
    z*Real.log (Real.log (Y B)/Real.log (N B))
  have hE:Tendsto E atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
    filter_upwards [hN.eventually (eventually_ge_atTop 2),hNY] with B hNB hNYB
    simpa [E,Real.norm_eq_abs] using hbound (N B) (Y B) z hNB hNYB hz hz1
  have hexp:=Real.continuous_exp.continuousAt.tendsto.comp hE
  have heq:(fun B => Real.exp (E B)) =ᶠ[atTop]
      (fun B => zas (zaz (Y B) (N B)) z *
        (Real.log (Y B)/Real.log (N B))^z):=by
    filter_upwards [hN.eventually (eventually_ge_atTop 2),hNY] with B hNB hNYB
    have hN2:(2:ℝ)≤N B:=by exact_mod_cast hNB
    have hlogN:0 < Real.log (N B):=Real.log_pos (by linarith)
    have hlogY:0 < Real.log (Y B):=Real.log_pos (by linarith)
    have hprod:0 < zas (zaz (Y B) (N B)) z:=by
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
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset ArithmeticFunction
theorem ziP (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
    Squarefree (∏ p ∈ S,p):=by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
  · exact fun p hp => (hS p hp).squarefree
theorem zdp (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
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
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Asymptotics
open scoped Topology
def zad (B:ℕ):ℕ:=B^1000
noncomputable def zbA (B:ℕ):ℝ:=Real.exp (4*(B:ℝ))
noncomputable def zaf (B:ℕ):ℝ:=
  (B:ℝ)/(1000*Real.log B)
noncomputable def zab (B:ℕ):Finset ℕ:=
  zaz (zbA B) (zad B)
theorem zcV:Tendsto zad atTop atTop:=
  tendsto_pow_atTop (by norm_num:(1000:ℕ) ≠ 0)
theorem zfk:Tendsto zbA atTop atTop:=
  Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:(0:ℝ) < 4))
theorem zfg :
    ∀ᶠ B in atTop,(zad B:ℝ)≤zbA B:=by
  have h:=(isLittleO_pow_exp_pos_mul_atTop 1000 (by norm_num:(0:ℝ) < 4)).def
    (by norm_num:(0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with B hB
  have hpow:(0:ℝ)≤(B:ℝ)^1000:=pow_nonneg (Nat.cast_nonneg B) _
  simpa only [Real.norm_eq_abs,abs_of_nonneg hpow,
    abs_of_pos (Real.exp_pos _),one_mul,zad,zbA,
    Nat.cast_pow] using hB
theorem zcd {B:ℕ} (hB:1 < B):0 < zaf B:=by
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  exact div_pos (by linarith) (mul_pos (by norm_num) (Real.log_pos hBreal))
theorem zfh:Tendsto zaf atTop atTop:=by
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
  simp only [zaf,Pi.inv_apply,mul_inv_rev,inv_div]
  ring
theorem zfl (B:ℕ) :
    Real.log (zbA B)/Real.log (zad B) =
      4*zaf B:=by
  simp only [zbA,Real.log_exp,zad,Nat.cast_pow,
    Real.log_pow,zaf]
  ring
theorem zfm
    (hM:PublishedInputs.PrimeReciprocalMertensInput)
    {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    Tendsto (fun B => zas (zab B) z *
      zaf B^z) atTop (𝓝 ((4:ℝ)^(-z))):=by
  have h:=ziN hM zad zbA
    zcV zfk zfg hz hz1
  simp_rw [zfl] at h
  have hdiv:=h.div_const ((4:ℝ)^z)
  have heq:(fun B => zas (zaz (zbA B)
      (zad B)) z*(4*zaf B)^z/(4:ℝ)^z)
      =ᶠ[atTop] (fun B => zas (zab B) z*zaf B^z):=by
    filter_upwards [eventually_gt_atTop 1] with B hB
    rw [Real.mul_rpow (by norm_num:(0:ℝ)≤4) (zcd hB).le]
    change _=zas (zaz (zbA B) (zad B)) z*_
    have hfour:(4:ℝ)^z ≠ 0:=(Real.rpow_pos_of_pos (by norm_num) z).ne'
    field_simp
  simpa [Real.rpow_neg (by norm_num:(0:ℝ)≤4)] using hdiv.congr' heq
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem zdn (E:Finset ℕ) (hE : ∀ p ∈ E,p.Prime)
    {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    0≤zas E z ∧ zas E z≤1:=by
  have hlocal (p:ℕ) (hp:p ∈ E):0≤1 - z/(p:ℝ) ∧ 1 - z/(p:ℝ)≤1:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hE p hp).pos
    have hp1:(1:ℝ)≤p:=by exact_mod_cast (hE p hp).one_le
    have hdiv:z/(p:ℝ)≤1:=(div_le_one hp0).mpr (hz1.trans hp1)
    constructor
    · linarith
    · linarith [div_nonneg hz hp0.le]
  exact ⟨prod_nonneg (fun p hp => (hlocal p hp).1),
    prod_le_one (fun p hp => (hlocal p hp).1) (fun p hp => (hlocal p hp).2)⟩
theorem zak (B:ℕ) : ∀ p ∈ zab B,p.Prime:=by
  intro p hp
  exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
theorem zcX {B:ℕ} (hB:1 < B) :
    zaf B*Real.log (zad B)=B:=by
  have hBreal:(1:ℝ) < B:=by exact_mod_cast hB
  have hlog:Real.log B ≠ 0:=(Real.log_pos hBreal).ne'
  simp only [zaf,zad,Nat.cast_pow,Real.log_pow]
  norm_num
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def zaw (B:ℕ):ℝ:=
  Real.log (zad B)*zaf B^(1/2:ℝ)
noncomputable def zac (B n:ℕ):ℝ:=
  zaw B*zbr (Nat.primesLE (zad B)) (1/2) n
theorem zbu (B:ℕ):0≤zaw B:=by
  unfold zaw
  exact mul_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg
    (div_nonneg (Nat.cast_nonneg B) (mul_nonneg (by norm_num) (Real.log_natCast_nonneg B))) _)
theorem zau (B n:ℕ):0≤zac B n:=by
  have hs:=zbu B
  unfold zac zbr zbI
  simp only [ArithmeticFunction.coe_mk]
  split_ifs <;> positivity
theorem zgq : ∀ᶠ B:ℕ in atTop,zaw B≤B:=by
  filter_upwards [zfh.eventually_ge_atTop 1,eventually_gt_atTop 1] with B hR hB
  have hp:zaf B^(1/2:ℝ)≤zaf B:=by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hR (by norm_num:(1/2:ℝ)≤1))
  calc
    zaw B≤Real.log (zad B)*zaf B:=
      mul_le_mul_of_nonneg_left hp (Real.log_natCast_nonneg _)
    _=B:=by rw [mul_comm,zcX hB]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
def zaQ (Z:ℕ):Finset ℕ:=(Nat.primesLE Z).filter (fun p => 6≤p)
noncomputable def zbc (P p:ℕ):ℝ:=if p≤P then 0 else 1/2
noncomputable def zaJ (P p:ℕ):ℝ:=(1 - zbc P p)/p
theorem zdu (P p:ℕ) :
    0≤zbc P p ∧ zbc P p≤1:=by
  unfold zbc
  split_ifs <;> norm_num
theorem zcP (P p:ℕ) (hp:p.Prime) :
    0≤zaJ P p ∧ zaJ P p≤1/(p:ℝ) ∧
      zaJ P p≤1:=by
  have hp1:(1:ℝ)≤p:=by exact_mod_cast hp.one_le
  have hp0:(0:ℝ) < p:=by linarith
  have hθ:=zdu P p
  have hle:zaJ P p≤1/(p:ℝ):=by
    unfold zaJ
    exact div_le_div_of_nonneg_right (by linarith) hp0.le
  exact ⟨div_nonneg (by linarith) hp0.le,hle,
    hle.trans ((div_le_one hp0).mpr hp1)⟩
theorem zjt {P Z:ℕ} (hPZ:P≤Z) :
    (∑ p ∈ Nat.primesLE Z,zaJ P p)=(1/2:ℝ) *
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
  have heq (p:ℕ):zaJ P p=(1/2:ℝ)*(1/(p:ℝ)) +
      (1/2:ℝ)*(if p≤P then 1/(p:ℝ) else 0):=by
    unfold zaJ zbc
    split_ifs <;> ring
  simp_rw [heq]
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,hfilter]
  ring
theorem zjs (P Z:ℕ) :
    (∑ p ∈ Nat.primesLE Z,zaJ P p) ≤
      (∑ p ∈ zaQ Z,zaJ P p)+6:=by
  classical
  let S:=(Nat.primesLE Z).filter (fun p => ¬6≤p)
  have hcard:S.card≤6:=by
    apply le_trans (card_le_card (show S ⊆ range 6 from fun p hp =>
      mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp hp).2)))
    simp
  have hsum:(∑ p ∈ S,zaJ P p)≤6:=by
    calc
      _ ≤ ∑ _p ∈ S,(1:ℝ):=sum_le_sum (fun p hp =>
        (zcP P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
      _=S.card:=by simp
      _≤6:=by exact_mod_cast hcard
  have heq:=sum_filter_add_sum_filter_not (Nat.primesLE Z) (fun p => 6≤p)
    (zaJ P)
  change (∑ p ∈ zaQ Z,zaJ P p)+(∑ p ∈ S,zaJ P p) = _ at heq
  linarith
noncomputable def zbx (P Z:ℕ):ℝ:=
  ∏ p ∈ zaQ Z,(1 - zaJ P p)
theorem zjr
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C:ℝ,0 < C ∧ ∀ P Z:ℕ,2≤P → P≤Z →
      zbx P Z^2*Real.log P*Real.log Z≤C:=by
  obtain ⟨M,A,hA,hMertens⟩:=hM
  let K:=M - A/Real.log 2
  have hlow (N:ℕ) (hN:2≤N) :
      Real.log (Real.log N)+K ≤ ∑ p ∈ Nat.primesLE N,1/(p:ℝ):=by
    have hN2:(2:ℝ)≤N:=by exact_mod_cast hN
    have h:=(abs_le.mp (hMertens N hN2)).1
    rw [Nat.floor_natCast,← zdr] at h
    have hdiv:=div_le_div_of_nonneg_left hA (Real.log_pos (by norm_num:(1:ℝ) < 2))
      (Real.log_le_log (by norm_num) hN2)
    dsimp [K]
    linarith
  refine ⟨Real.exp (12 - 2*K),Real.exp_pos _,?_⟩
  intro P Z hP hPZ
  have hZ:2≤Z:=hP.trans hPZ
  have hlP:0 < Real.log P:=Real.log_pos (by exact_mod_cast (by omega:1 < P))
  have hlZ:0 < Real.log Z:=Real.log_pos (by exact_mod_cast (by omega:1 < Z))
  let S:=∑ p ∈ zaQ Z,zaJ P p
  have hS:(1/2:ℝ)*(Real.log (Real.log P)+Real.log (Real.log Z))+K - 6≤S:=by
    have hrem:=zjs P Z
    rw [zjt hPZ] at hrem
    dsimp [S]
    linarith [hlow P hP,hlow Z hZ]
  have hd0:0≤zbx P Z:=prod_nonneg (fun p hp =>
    sub_nonneg.mpr (zcP P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
  have hd:zbx P Z≤Real.exp (-S):=by
    calc
      _ ≤ ∏ p ∈ zaQ Z,Real.exp (-zaJ P p):=Finset.prod_le_prod
        (fun p hp => sub_nonneg.mpr
          (zcP P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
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
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem zgs {B:ℕ} (hB:1 < B) :
    zaw B^2=(B:ℝ)*Real.log (zad B):=by
  have hR:=zcd hB
  have hpow:(zaf B^(1/2:ℝ))^2=zaf B:=by
    rw [← Real.rpow_natCast,← Real.rpow_mul hR.le]
    norm_num
  rw [zaw,mul_pow,hpow]
  have hmul:=zcX hB
  nlinarith
theorem zew (P Z:ℕ):0≤zbx P Z:=
  prod_nonneg (fun p hp => sub_nonneg.mpr
    (zcP P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
theorem zgy
    (hM:PublishedInputs.PrimeReciprocalMertensInput) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C ∧ ∀ B Z:ℕ,1 < B → zad B≤Z →
      δ*B≤Real.log Z →
      zaw B*zbx (zad B) Z≤C:=by
  obtain ⟨K,hK,hbound⟩:=zjr hM
  refine ⟨Real.sqrt (K/δ),Real.sqrt_pos.mpr (div_pos hK hδ),?_⟩
  intro B Z hB hPZ hlog
  have hP:2≤zad B:=by
    exact one_lt_pow₀ hB (by decide:(1000:ℕ) ≠ 0)
  have hb:=hbound (zad B) Z hP hPZ
  have hδmul:=mul_le_mul_of_nonneg_left hlog
    (mul_nonneg (sq_nonneg (zbx (zad B) Z))
      (Real.log_natCast_nonneg (zad B)))
  have hsq:(zaw B*zbx (zad B) Z)^2≤K/δ:=by
    apply (le_div_iff₀ hδ).mpr
    rw [mul_pow,zgs hB]
    nlinarith
  apply (sq_le_sq₀ (mul_nonneg (zbu B) (zew _ _))
    (Real.sqrt_nonneg _)).mp
  rwa [Real.sq_sqrt (div_pos hK hδ).le]
noncomputable def zbk (c:ℝ) (B:ℕ):ℕ:=⌊Real.exp (c*B)⌋₊
theorem zey {c:ℝ} (hc:0 < c) :
    ∀ᶠ B:ℕ in atTop,2≤zbk c B ∧ zad B≤zbk c B ∧
      (c/2)*B≤Real.log (zbk c B) ∧
      (zbk c B:ℝ)≤Real.exp (c*B):=by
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
  have hfloor:Real.exp ((c/2)*B)≤(zbk c B:ℝ):=by
    have heq:Real.exp (c*B)=Real.exp ((c/2)*B)^2:=by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h:=Nat.lt_floor_add_one (Real.exp (c*B))
    change Real.exp (c*B) < (zbk c B:ℝ)+1 at h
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
noncomputable def zcw {q:ℕ} (f:ZMod q → ℂ) (N:ℕ):ℂ:=
  (∑ n ∈ Finset.range N,f (n:ZMod q))/N
noncomputable def zah {q:ℕ} [NeZero q] (f:ZMod q → ℂ):ℂ:=
  (∑ a:ZMod q,f a)/q
private def zjk (q:ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun i:=(i.val:ZMod q)
  invFun a:=⟨a.val,ZMod.val_lt a⟩
  left_inv i:=by ext; exact ZMod.val_natCast_of_lt i.isLt
  right_inv a:=ZMod.natCast_zmod_val a
theorem zbX {q:ℕ} [NeZero q] (f:ZMod q → ℂ) :
    (∑ a:ZMod q,f a) = ∑ n ∈ Finset.range q,f (n:ZMod q):=by
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  exact Fintype.sum_equiv (zjk q) _ _ (fun _ => rfl)
theorem zeg {q:ℕ} (f:ZMod q → ℂ) (k r:ℕ) :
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
theorem zeh {q:ℕ} (f:ZMod q → ℂ) (N:ℕ) :
    (∑ n ∈ Finset.range N,f (n:ZMod q)) =
      (N/q:ℕ)*(∑ n ∈ Finset.range q,f (n:ZMod q)) +
        ∑ n ∈ Finset.range (N % q),f (n:ZMod q):=by
  have hsplit:N/q*q+N % q=N:=by
    simpa only [Nat.mul_comm] using Nat.div_add_mod N q
  simpa only [hsplit] using zeg f (N/q) (N % q)
private theorem ziK {q r:ℕ} (hq:0 < q) (hr:r≤q)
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
  have hquot0:0≤(r:ℝ)/q:=div_nonneg (Nat.cast_nonneg _) hqR.le
  have hquot1:(r:ℝ)/q≤1:=(div_le_one hqR).mpr (by exact_mod_cast hr)
  calc
    _ ≤ ∑ i ∈ Finset.range q,M:=by
      apply Finset.sum_le_sum
      intro i hi
      have hcoef : ‖(if i < r then (1:ℂ) else 0) - (r:ℂ)/q‖ ≤ 1:=by
        have hcast:(r:ℂ)/q=(((r:ℝ)/q:ℝ):ℂ):=by push_cast; rfl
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
    _=q*M:=by simp
theorem ziD {q:ℕ} [NeZero q] (f:ZMod q → ℂ)
    {N:ℕ} (hN:0 < N) :
    ‖zcw f N - zah f‖ ≤ (q:ℝ) * ‖f‖ / N:=by
  have hq:0 < q:=NeZero.pos q
  have hqC:(q:ℂ) ≠ 0:=by exact_mod_cast (NeZero.ne q)
  have hNC:(N:ℂ) ≠ 0:=by exact_mod_cast hN.ne'
  have hid:zcw f N - zah f =
      ((∑ i ∈ Finset.range (N % q),f (i:ZMod q)) -
        ((N % q:ℕ):ℂ)/q * ∑ i ∈ Finset.range q,f (i:ZMod q))/N:=by
    unfold zcw zah
    rw [zbX,zeh]
    have hdecomp:(N:ℂ)=((N/q:ℕ):ℂ)*q+(N % q:ℕ):=by
      exact_mod_cast (by simpa only [Nat.mul_comm] using (Nat.div_add_mod N q).symm :
        N=N/q*q+N % q)
    field_simp
    linear_combination -(∑ i ∈ Finset.range q,f (i:ZMod q))*hdecomp
  rw [hid,norm_div]
  have hprefix:=ziK hq (Nat.mod_lt N hq).le
    (fun i => f (i:ZMod q)) (fun i _ => norm_le_pi_norm f _)
  have hnormN : ‖(N:ℂ)‖ = (N:ℝ):=by simp
  rw [hnormN]
  exact div_le_div_of_nonneg_right hprefix (Nat.cast_nonneg _)
theorem ziE {q:ℕ} [NeZero q] (f:ZMod q → ℂ) :
    Tendsto (zcw f) atTop (𝓝 (zah f)):=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim:Tendsto (fun N:ℕ => (q:ℝ) * ‖f‖ / N) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    ((eventually_gt_atTop 0).mono (fun N hN => ziD f hN)) hlim
theorem zjm {m q:ℕ} [NeZero m] [NeZero q]
    (hmq:m.Coprime q) (f:ZMod m → ℂ) (g:ZMod q → ℂ) :
    zah (fun a:ZMod (m*q) =>
      f ((ZMod.chineseRemainder hmq) a).1*g ((ZMod.chineseRemainder hmq) a).2) =
      zah f*zah g:=by
  unfold zah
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
private theorem ziZ {q:ℕ} (f:ZMod q → ℝ) (N:ℕ) :
    (∑ n ∈ range N,f n) =
      (N/q:ℕ)*(∑ n ∈ range q,f n) + ∑ n ∈ range (N % q),f n:=by
  have h:=zeh (fun a => (f a:ℂ)) N
  exact_mod_cast h
theorem zef {q:ℕ} (hq:0 < q)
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
  rw [ziZ]
  have hid:(N/q:ℕ)*(∑ n ∈ range q,f n) + ∑ n ∈ range (N % q),f n -
      (N:ℝ)/q * ∑ n ∈ range q,f n =
      (∑ n ∈ range (N % q),f n) -
        ((N % q:ℕ):ℝ)/q * ∑ n ∈ range q,f n:=by
    rw [hdecomp]
    field_simp
    ring
  rw [hid,abs_le]
  constructor <;> nlinarith
theorem zee {q:ℕ} (hq:0 < q)
    (f:ZMod q → ℝ) (hf : ∀ a,0≤f a) {a b:ℕ} (hab:a≤b) :
    |(∑ n ∈ Ico a b,f n) - ((b:ℝ) - a)/q * ∑ n ∈ range q,f n| ≤
      2 * ∑ n ∈ range q,f n:=by
  have ha:=zef hq f hf a
  have hb:=zef hq f hf b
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
theorem zdf {ι:Type*} [Fintype ι] [DecidableEq ι]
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
    have h:=zbX (fun a:ZMod (∏ i,m i) =>
      ((∏ i,f i (e a i):ℝ):ℂ))
    have heval (n:ℕ):e (n:ZMod (∏ i,m i))=(n : ∀ i,ZMod (m i)):=
      map_natCast e n
    simp only [heval,Pi.natCast_apply] at h
    exact_mod_cast h
  exact hperiod.symm.trans hsum
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zin {q:ℕ} (hq:0 < q)
    (F:ZMod q → ZMod q → ℝ) (hF : ∀ r s,0≤F r s)
    {a b c d:ℕ} (hab:a≤b) (hcd:c≤d) :
    |(∑ m ∈ Ico a b,∑ n ∈ Ico c d,F m n) -
        (((b:ℝ) - a)*((d:ℝ) - c)/(q:ℝ)^2) *
          ∑ r ∈ range q,∑ s ∈ range q,F r s| ≤
      2*((((b:ℝ) - a)+((d:ℝ) - c))/q+2) *
        ∑ r ∈ range q,∑ s ∈ range q,F r s:=by
  let G:=fun r:ZMod q => ∑ s ∈ range q,F r s
  let M:=∑ r ∈ range q,G r
  let L₁:ℝ:=(b:ℝ) - a
  let L₂:ℝ:=(d:ℝ) - c
  have hL₁:0≤L₁:=sub_nonneg.mpr (by exact_mod_cast hab)
  have hL₂:0≤L₂:=sub_nonneg.mpr (by exact_mod_cast hcd)
  have hq0:(0:ℝ) < q:=by exact_mod_cast hq
  have hG (r:ZMod q):0≤G r:=sum_nonneg (fun s _ => hF r s)
  have hmass:0≤M:=sum_nonneg (fun r _ => hG r)
  have hrow (m:ℕ):=zee hq (F m) (hF m) hcd
  have houter:=zee hq G hG hab
  change |(∑ m ∈ Ico a b,G m) - L₁/q*M| ≤ 2*M at houter
  have hsumG:(∑ m ∈ Ico a b,G m)≤(L₁/q+2)*M:=by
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
    _≤2*(∑ m ∈ Ico a b,G m)+L₂/q*(2*M):=
      add_le_add hsumrow hscaled
    _≤2*((L₁/q+2)*M)+L₂/q*(2*M):=by linarith
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zgI {ι:Type*} [Fintype ι] [DecidableEq ι]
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
      exact zdf m hm hcop (fun i s => F i (r:ZMod (m i)) s)
    _ = _:=zdf m hm hcop (fun i r => ∑ s:ZMod (m i),F i r s)
theorem zgF {ι:Type*} [Fintype ι] [DecidableEq ι]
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
  rw [zgI m hm hcop (fun i r s => if (r,s) ∈ A i then (1:ℝ) else 0)]
  apply prod_congr rfl
  intro i _
  rw [← Fintype.sum_prod_type (fun rs:ZMod (m i) × ZMod (m i) =>
    if rs ∈ A i then (1:ℝ) else 0)]
  simp
theorem zgG {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι → ℕ) (hm : ∀ i,0 < m i)
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (A : ∀ i,Finset (ZMod (m i) × ZMod (m i)))
    {a b c d:ℕ} (hab:a≤b) (hcd:c≤d) :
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
    have hr:e (r:ZMod (∏ i,m i))=(r : ∀ i,ZMod (m i)):=map_natCast e r
    have hs:e (s:ZMod (∏ i,m i))=(s : ∀ i,ZMod (m i)):=map_natCast e s
    simp [F,hr,hs]
  have hmass:(∑ r ∈ range (∏ i,m i),∑ s ∈ range (∏ i,m i),F r s) =
      ∏ i,((A i).card:ℝ):=by
    simp_rw [hF]
    exact zgF m hm hcop A
  have h:=zin hM F
    (fun r s => by dsimp [F]; split_ifs <;> norm_num) hab hcd
  rw [hmass] at h
  simpa only [hF,Nat.cast_prod] using h
theorem ziT (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (A : ∀ p:ℕ,Finset (ZMod p × ZMod p))
    {a b c d:ℕ} (hab:a≤b) (hcd:c≤d) :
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
  have h:=zgG (fun p:P => (p:ℕ))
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
noncomputable def zaE {ι:Type*} [DecidableEq ι]
    (S E:Finset ι):ℝ:=if Disjoint S E then 1 else 0
private theorem zfo {ι:Type*} [DecidableEq ι]
    (S E:Finset ι):zaE S E = ∏ i ∈ S,if i ∈ E then (0:ℝ) else 1:=by
  classical
  by_cases h:Disjoint S E
  · rw [zaE,if_pos h]
    symm
    apply prod_eq_one
    intro i hi
    have hn:i ∉ E:=fun he => Finset.disjoint_left.mp h hi he
    simp [hn]
  · rw [zaE,if_neg h]
    symm
    obtain ⟨i,hi,he⟩:=Finset.not_disjoint_iff.mp h
    exact prod_eq_zero hi (by simp [he])
theorem zdF {ι:Type*} [DecidableEq ι]
    (P E:Finset ι) (hE:E ⊆ P) (θ:ι → ℝ) :
    (∑ S ∈ P.powerset,zam P (fun i => 1 - θ i) S*zaE S E) =
      ∏ i ∈ E,θ i:=by
  simp_rw [zfo]
  rw [zcZ]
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
theorem ziX {ι X:Type*} [DecidableEq ι] [Fintype X]
    (P:Finset ι) (E:X → Finset ι) (hE : ∀ x,E x ⊆ P)
    (w:X → ℝ) (θ:ι → ℝ) :
    (∑ S ∈ P.powerset,zam P (fun i => 1 - θ i) S *
      ∑ x,w x*zaE S (E x)) = ∑ x,w x * ∏ i ∈ E x,θ i:=by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  calc
    (∑ S ∈ P.powerset,zam P (fun i => 1 - θ i) S *
        (w x*zaE S (E x))) =
      w x * ∑ S ∈ P.powerset,zam P (fun i => 1 - θ i) S *
        zaE S (E x):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro S _
      ring
    _ = _:=by rw [zdF P (E x) (hE x)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zcQ {X:Type*} [Fintype X]
    (E:X → Finset ℕ) (w:X → ℝ) (D:Finset ℕ):ℝ:=
  ∑ x,if D ⊆ E x then w x else 0
noncomputable def zaW {X:Type*} [Fintype X]
    (E:X → Finset ℕ) (w:X → ℝ) (M:ℝ) (g:ℕ → ℝ)
    (D:Finset ℕ):ℝ:=zcQ E w D - M * ∏ p ∈ D,g p
def zbm (P:Finset ℕ) (g:ℕ → ℝ) (κ A z:ℝ):Prop:=
  ∀ y v:ℝ,2≤y → y≤v → v≤z →
    (∏ p ∈ P.filter (fun p:ℕ => y≤(p:ℝ) ∧ (p:ℝ)≤v),(1 - g p)⁻¹) ≤
      (Real.log v/Real.log y)^κ*Real.exp (A/Real.log y)
namespace PublishedInputs
def FordUpperSieveInput:Prop:=
  ∀ κ A:ℝ,0 < κ → 0≤A → ∃ C:ℝ,0 < C ∧
    ∀ (X:Type) [Fintype X] (P:Finset ℕ) (E:X → Finset ℕ)
      (w:X → ℝ) (M z:ℝ) (g:ℕ → ℝ),
      2≤z → 0≤M → (∀ x,0≤w x) →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ)≤z) →
      (∀ p ∈ P,0≤g p ∧ g p < 1) →
      zbm P g κ A z →
      (∑ x,w x*zaE P (E x)) ≤
        C*M*(∏ p ∈ P,(1 - g p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤z),
            |zaW E w M g D|
end PublishedInputs
theorem zbm.subset {P S:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hd:zbm P g κ A z) (hS:S ⊆ P)
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1) :
    zbm S g κ A z:=by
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
theorem zgn
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0≤K ∧ ∀ (P:Finset ℕ) (y v:ℝ),
      (∀ p ∈ P,p.Prime) → 2≤y → y≤v →
      (∑ p ∈ P.filter (fun p:ℕ => y≤(p:ℝ) ∧ (p:ℝ)≤v),
        1/(p:ℝ))≤Real.log (Real.log v/Real.log y)+K/Real.log y:=by
  obtain ⟨C,hC,hbound⟩:=zel hM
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
  have hnot : ⌊y⌋₊ ∉ zaz v y:=by
    intro hn
    exact (not_lt_of_ge hnle) (mem_filter.mp hn).2
  have hsub:P.filter (fun p:ℕ => y≤(p:ℝ) ∧ (p:ℝ)≤v) ⊆
      insert ⌊y⌋₊ (zaz v y):=by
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
    _ ≤ ∑ p ∈ insert ⌊y⌋₊ (zaz v y),1/(p:ℝ):=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _=1/(⌊y⌋₊ : ℝ) + ∑ p ∈ zaz v y,1/(p:ℝ):=sum_insert hnot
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
theorem zjx
    (hM:PublishedInputs.PrimeReciprocalMertensInput) {k:ℝ} (hk:0 < k) :
    ∃ A:ℝ,0≤A ∧ ∀ (P:Finset ℕ) (g:ℕ → ℝ) (z:ℝ),
      (∀ p ∈ P,p.Prime) →
      (∀ p ∈ P,0≤g p ∧ g p≤1/2 ∧ g p≤k/(p:ℝ)) →
      zbm P g (2*k) A z:=by
  obtain ⟨K,hK,hbound⟩:=zgn hM
  refine ⟨2*k*K,by positivity,?_⟩
  intro P g z hP hg y v hy hyv _
  let S:=P.filter (fun p:ℕ => y≤(p:ℝ) ∧ (p:ℝ)≤v)
  have hsub:S ⊆ P:=filter_subset _ _
  have hsum:(∑ p ∈ S,g p)≤k * ∑ p ∈ S,1/(p:ℝ):=by
    rw [mul_sum]
    exact sum_le_sum (fun p hp => by simpa only [mul_one_div] using (hg p (hsub hp)).2.2)
  calc
    _≤Real.exp (2 * ∑ p ∈ S,g p):=
      zeb S g (fun p hp => ⟨(hg p (hsub hp)).1,(hg p (hsub hp)).2.1⟩)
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
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zhq (hFord:PublishedInputs.FordUpperSieveInput)
    {κ A:ℝ} (hκ:0 < κ) (hA:0≤A) :
    ∃ C:ℝ,0 < C ∧ ∀ (X:Type) [Fintype X]
      (P:Finset ℕ) (E:X → Finset ℕ) (w:X → ℝ) (M z:ℝ)
      (g θ:ℕ → ℝ),2≤z → 0≤M → (∀ x,0≤w x) →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ)≤z) → (∀ x,E x ⊆ P) →
      (∀ p ∈ P,0≤g p ∧ g p < 1) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p≤1) → zbm P g κ A z →
      (∑ x,w x * ∏ p ∈ E x,θ p) ≤
        C*M*(∏ p ∈ P,(1 - g p+g p*θ p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤z),
            |zaW E w M g D|:=by
  classical
  obtain ⟨C,hC,hbound⟩:=hFord κ A hκ hA
  refine ⟨C,hC,?_⟩
  intro X _ P E w M z g θ hz hM hw hP hE hg hθ hd
  let R:=∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤z),
    |zaW E w M g D|
  have hq : ∀ p ∈ P,0≤1 - θ p ∧ 1 - θ p≤1:=by
    intro p hp
    constructor <;> linarith [(hθ p hp).1,(hθ p hp).2]
  have hupper (S:Finset ℕ) (hS:S ⊆ P) :
      (∑ x,w x*zaE S (E x)) ≤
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
    _ = ∑ S ∈ P.powerset,zam P (fun p => 1 - θ p) S *
        ∑ x,w x*zaE S (E x):=
      (ziX P E hE w θ).symm
    _ ≤ ∑ S ∈ P.powerset,zam P (fun p => 1 - θ p) S *
        (C*M*(∏ p ∈ S,(1 - g p))+R):=by
      apply sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_left (hupper S (mem_powerset.mp hS))
        (zcF (mem_powerset.mp hS) hq)
    _=C*M*(∑ S ∈ P.powerset,
          zam P (fun p => 1 - θ p) S * ∏ p ∈ S,(1 - g p)) +
        R*(∑ S ∈ P.powerset,zam P (fun p => 1 - θ p) S):=by
      simp_rw [mul_add,sum_add_distrib,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro S _ <;> ring
    _=C*M*(∏ p ∈ P,(1 - g p+g p*θ p))+R:=by
      rw [zcZ,zcY,mul_one]
      congr 2
      apply prod_congr rfl
      intro p _
      ring
theorem zkm
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput)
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
            |zaW E w M g D|:=by
  obtain ⟨A,hA,hdim⟩:=zjx hM hk
  obtain ⟨C,hC,hbound⟩:=zhq hFord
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
theorem ziR (D:Finset ℕ)
    (hD : ∀ p ∈ D,p.Prime) (k:ℕ) :
    k^D.card≤(∏ p ∈ D,p)^k:=by
  calc
    _ = ∏ _p ∈ D,k:=by simp
    _ ≤ ∏ p ∈ D,p^k:=Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
      k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (hD p hp).two_le k))
    _ = _:=prod_pow D k id
theorem zjy (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (k N:ℕ) :
    (∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p)≤N),k^D.card) ≤
      (N+1)*N^k:=by
  classical
  let S:=P.powerset.filter (fun D => (∏ p ∈ D,p)≤N)
  have hinj:Set.InjOn (fun D:Finset ℕ => ∏ p ∈ D,p) (↑S:Set (Finset ℕ)):=by
    intro D hD E hE heq
    exact zcx hP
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
      exact ziR D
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
noncomputable def zbG (P:Finset ℕ)
    (A : ∀ p:ℕ,Finset (ZMod p × ZMod p)) (r s:ℕ):Finset ℕ:=
  P.filter (fun p => ((r:ZMod p),(s:ZMod p)) ∈ A p)
theorem ziB (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (A : ∀ p:ℕ,Finset (ZMod p × ZMod p))
    {a b c d:ℕ} (hab:a≤b) (hcd:c≤d)
    {D:Finset ℕ} (hD:D ⊆ P) :
    |zaW
      (fun n:(Ico a b) × (Ico c d) => zbG P A n.1 n.2)
      (fun _ => 1) (((b:ℝ) - a)*((d:ℝ) - c))
      (fun p => ((A p).card:ℝ)/(p:ℝ)^2) D| ≤
        2*((((b:ℝ) - a)+((d:ℝ) - c))/(∏ p ∈ D,(p:ℝ))+2) *
          ∏ p ∈ D,((A p).card:ℝ):=by
  classical
  have hcond (r s:ℕ):D ⊆ zbG P A r s ↔
      ∀ p ∈ D,((r:ZMod p),(s:ZMod p)) ∈ A p:=by
    constructor
    · intro h p hp
      exact (mem_filter.mp (h hp)).2
    · intro h p hp
      exact mem_filter.mpr ⟨hD hp,h p hp⟩
  unfold zaW zcQ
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
  exact ziT D (fun p hp => hP p (hD hp)) A hab hcd
theorem ziC (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (A : ∀ p:ℕ,Finset (ZMod p × ZMod p)) (k:ℕ)
    (hA : ∀ p ∈ P,(A p).card≤k*p)
    {a b c d:ℕ} (hab:a≤b) (hcd:c≤d)
    {D:Finset ℕ} (hD:D ⊆ P) :
    |zaW
      (fun n:(Ico a b) × (Ico c d) => zbG P A n.1 n.2)
      (fun _ => 1) (((b:ℝ) - a)*((d:ℝ) - c))
      (fun p => ((A p).card:ℝ)/(p:ℝ)^2) D| ≤
        2*(((b:ℝ) - a)+((d:ℝ) - c)+2 * ∏ p ∈ D,(p:ℝ)) *
          (k:ℝ)^D.card:=by
  have hprod:0 < ∏ p ∈ D,(p:ℝ):=prod_pos (fun p hp => by
    exact_mod_cast (hP p (hD hp)).pos)
  have hL:0≤((b:ℝ) - a)+((d:ℝ) - c):=add_nonneg
    (sub_nonneg.mpr (by exact_mod_cast hab)) (sub_nonneg.mpr (by exact_mod_cast hcd))
  have hcount:(∏ p ∈ D,((A p).card:ℝ)) ≤
      (k:ℝ)^D.card * ∏ p ∈ D,(p:ℝ):=by
    calc
      _ ≤ ∏ p ∈ D,(k:ℝ)*p:=Finset.prod_le_prod (by intros; positivity)
        (fun p hp => by exact_mod_cast hA p (hD hp))
      _ = _:=by rw [prod_mul_distrib]; simp
  apply (ziB P hP A hab hcd hD).trans
  calc
    _≤2*((((b:ℝ) - a)+((d:ℝ) - c))/(∏ p ∈ D,(p:ℝ))+2) *
        ((k:ℝ)^D.card * ∏ p ∈ D,(p:ℝ)):=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _:=by field_simp
private theorem zjR (a b c d:ℕ) (F:ℕ → ℕ → ℝ) :
    (∑ x:(Ico a b) × (Ico c d),F x.1 x.2) =
      ∑ r ∈ Ico a b,∑ s ∈ Ico c d,F r s:=by
  rw [Fintype.sum_prod_type]
  have hin (r:Ico a b):(∑ s:Ico c d,F r s) = ∑ s ∈ Ico c d,F r s:=
    (Ico c d).sum_coe_sort (fun s => F r s)
  simp_rw [hin]
  exact (Ico a b).sum_coe_sort (fun r => ∑ s ∈ Ico c d,F r s)
theorem zkl
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ)
      (A : ∀ p:ℕ,Finset (ZMod p × ZMod p)) (θ:ℕ → ℝ)
      (a b c d Z:ℕ),a≤b → c≤d → 2≤Z →
      (∀ p ∈ P,p.Prime ∧ p≤Z ∧ 2*k≤p) →
      (∀ p ∈ P,(A p).card≤k*p) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p≤1) →
      (∑ r ∈ Ico a b,∑ s ∈ Ico c d,∏ p ∈ zbG P A r s,θ p) ≤
        C*((b:ℝ) - a)*((d:ℝ) - c) *
          (∏ p ∈ P,(1 - ((A p).card:ℝ)/(p:ℝ)^2 +
            ((A p).card:ℝ)/(p:ℝ)^2*θ p)) +
        2*(((b:ℝ) - a)+((d:ℝ) - c)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^k:=by
  classical
  obtain ⟨C,hC,hbound⟩:=zkm hFord hM
    (show (0:ℝ) < k by exact_mod_cast hk)
  refine ⟨C,hC,?_⟩
  intro P A θ a b c d Z hab hcd hZ hP hA hθ
  let E:=fun x:(Ico a b) × (Ico c d) => zbG P A x.1 x.2
  let g:=fun p => ((A p).card:ℝ)/(p:ℝ)^2
  let L:=((b:ℝ) - a)+((d:ℝ) - c)
  have hL:0≤L:=add_nonneg (sub_nonneg.mpr (by exact_mod_cast hab))
    (sub_nonneg.mpr (by exact_mod_cast hcd))
  have hg : ∀ p ∈ P,0≤g p ∧ g p≤1/2 ∧ g p≤(k:ℝ)/p:=by
    intro p hp
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).1.pos
    have hcard:((A p).card:ℝ)≤(k:ℝ)*p:=by exact_mod_cast hA p hp
    have hkp:2*(k:ℝ)≤p:=by exact_mod_cast (hP p hp).2.2
    have hsmall:g p≤(k:ℝ)/p:=by
      calc
        _≤((k:ℝ)*p)/(p:ℝ)^2:=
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
      ∑ r ∈ Ico a b,∑ s ∈ Ico c d,∏ p ∈ zbG P A r s,θ p:=
    zjR a b c d (fun r s => ∏ p ∈ zbG P A r s,θ p)
  rw [hleft] at h
  have heq:P.powerset.filter (fun D => ((∏ p ∈ D,p:ℕ):ℝ)≤(Z:ℝ)) =
      P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤Z):=by
    ext D
    simp only [mem_filter,Nat.cast_le]
  rw [heq] at h
  have hrem:(∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤Z),
      |zaW E (fun _ => 1) (((b:ℝ) - a)*((d:ℝ) - c)) g D|) ≤
      2*(L+2*Z)*(Z+1:ℝ)*(Z:ℝ)^k:=by
    calc
      _ ≤ ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤Z),
          2*(L+2*Z)*(k:ℝ)^D.card:=by
        apply sum_le_sum
        intro D hD
        have hDP:=mem_powerset.mp (mem_filter.mp hD).1
        have hdZ:(∏ p ∈ D,(p:ℝ))≤Z:=by
          rw [← Nat.cast_prod]
          exact_mod_cast (mem_filter.mp hD).2
        apply (ziC P (fun p hp => (hP p hp).1) A k hA hab hcd hDP).trans
        dsimp only [L]
        nlinarith [pow_nonneg (Nat.cast_nonneg (α:=ℝ) k) D.card]
      _=2*(L+2*Z) * ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤Z),
          (k:ℝ)^D.card:=(mul_sum _ _ _).symm
      _≤2*(L+2*Z)*((Z+1:ℝ)*(Z:ℝ)^k):=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast zjy P (fun p hp => (hP p hp).1) k Z
      _ = _:=by ring
  apply h.trans
  dsimp only [g,L] at hrem ⊢
  simpa only [mul_assoc] using add_le_add le_rfl hrem
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zdS {ι:Type*} [Fintype ι] [DecidableEq ι]
    {Ω:ι → Type*} [∀ i,Fintype (Ω i)] (μ F : ∀ i,Ω i → ℝ) :
    (∑ ω,zbQ μ ω * ∏ i,F i (ω i)) =
      ∏ i,∑ x,μ i x*F i x:=by
  simp_rw [zbQ,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => μ i x*F i x)).symm
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ziW
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ) (Ω:P → Type) [∀ p,Fintype (Ω p)]
      (μ : ∀ p,Ω p → ℝ) (A : ∀ p:P,Ω p → Finset (ZMod p.val × ZMod p.val))
      (a b c d Z:ℕ),a≤b → c≤d → 2≤Z →
      (∀ p ∈ P,p.Prime ∧ p≤Z ∧ 2*k≤p) →
      (∀ p x,0 ≤ μ p x) → (∀ p,∑ x,μ p x=1) →
      (∀ p x,(A p x).card≤k*p.val) →
      (∑ r ∈ Ico a b,∑ s ∈ Ico c d,∏ p:P,∑ x,μ p x *
        (if ((r:ZMod p.val),(s:ZMod p.val)) ∈ A p x then 0 else 1)) ≤
      C*((b:ℝ) - a)*((d:ℝ) - c)*(∏ p:P,∑ x,μ p x *
        (1 - ((A p x).card:ℝ)/(p.val:ℝ)^2)) +
      2*(((b:ℝ) - a)+((d:ℝ) - c)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^k:=by
  classical
  obtain ⟨C,hC,hbound⟩:=zkl hFord hM hk
  refine ⟨C,hC,?_⟩
  intro P Ω _ μ A a b c d Z hab hcd hZ hP hμ hμ1 hA
  let R:=2*(((b:ℝ) - a)+((d:ℝ) - c)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^k
  let roots (ω : ∀ p,Ω p) (q:ℕ):Finset (ZMod q × ZMod q):=
    if hq:q ∈ P then A ⟨q,hq⟩ (ω ⟨q,hq⟩) else ∅
  have hroot (ω : ∀ p,Ω p) (p:P):roots ω p.val=A p (ω p):=by
    simp [roots,p.property]
  have hprod (ω : ∀ p,Ω p) (r s:ℕ) :
      (∏ p ∈ zbG P (roots ω) r s,(0:ℝ)) =
        ∏ p:P,if ((r:ZMod p.val),(s:ZMod p.val)) ∈ A p (ω p) then 0 else 1:=by
    calc
      _ = ∏ p ∈ P,if ((r:ZMod p),(s:ZMod p)) ∈ roots ω p then (0:ℝ) else 1:=by
        simp only [zbG,prod_filter]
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
    _ = ∑ ω,zbQ μ ω *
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
      exact (zdS μ
        (fun p x => if ((r:ZMod p.val),(s:ZMod p.val)) ∈ A p x then 0 else 1))
    _ ≤ ∑ ω,zbQ μ ω *
        (C*((b:ℝ) - a)*((d:ℝ) - c) *
          (∏ p:P,(1 - ((A p (ω p)).card:ℝ)/(p.val:ℝ)^2))+R):=by
      apply sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (hpoint ω) (zgX μ hμ ω)
    _ = _:=by
      simp_rw [mul_add,sum_add_distrib]
      have hfirst:(∑ ω,zbQ μ ω *
          (C*((b:ℝ) - a)*((d:ℝ) - c) *
            ∏ p:P,(1 - ((A p (ω p)).card:ℝ)/(p.val:ℝ)^2))) =
          C*((b:ℝ) - a)*((d:ℝ) - c) * ∏ p:P,∑ x,μ p x *
            (1 - ((A p x).card:ℝ)/(p.val:ℝ)^2):=by
        rw [← zdS,mul_sum]
        apply sum_congr rfl
        intro ω _
        ring
      rw [hfirst,← sum_mul,zgY μ hμ1,one_mul]
      dsimp [R]
      ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zjq {α:Type*} [Fintype α] [DecidableEq α]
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
theorem zdG {ι α:Type*} [DecidableEq ι] [DecidableEq α]
    (I:Finset ι) (F:ι → Finset α) (θ:ι → ℝ) (x:α) :
    (∑ S ∈ I.powerset,zam I (fun i => 1 - θ i) S *
      (if x ∈ S.biUnion F then 0 else 1)) =
      ∏ i ∈ I.filter (fun i => x ∈ F i),θ i:=by
  classical
  let E:=I.filter (fun i => x ∈ F i)
  have hid (S:Finset ι) (hS:S ⊆ I) :
      zaE S E=if x ∈ S.biUnion F then 0 else 1:=by
    have hiff:Disjoint S E ↔ x ∉ S.biUnion F:=by
      constructor
      · intro h hx
        obtain ⟨i,hiS,hi⟩:=mem_biUnion.mp hx
        exact disjoint_left.mp h hiS (mem_filter.mpr ⟨hS hiS,hi⟩)
      · intro h
        apply disjoint_left.mpr
        intro i hiS hiE
        exact h (mem_biUnion.mpr ⟨i,hiS,(mem_filter.mp hiE).2⟩)
    unfold zaE
    by_cases hx:x ∈ S.biUnion F
    · have hn : ¬ Disjoint S E:=fun h => (hiff.mp h) hx
      simp [hn,hx]
    · simp [hiff.mpr hx,hx]
  have h:=zdF I E (filter_subset _ _) θ
  apply Eq.trans _ h
  apply sum_congr rfl
  intro S hS
  rw [hid S (mem_powerset.mp hS)]
theorem zfu {ι α:Type*} [DecidableEq ι]
    [Fintype α] [DecidableEq α] (hα:0 < Fintype.card α)
    (I:Finset ι) (F:ι → Finset α) (θ:ι → ℝ) :
    (∑ S ∈ I.powerset,zam I (fun i => 1 - θ i) S *
      (1 - ((S.biUnion F).card:ℝ)/Fintype.card α)) =
      (∑ x:α,∏ i ∈ I.filter (fun i => x ∈ F i),θ i)/Fintype.card α:=by
  simp_rw [← zjq hα,← mul_div_assoc]
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact zdG I F θ x
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zbJ {p:ℕ} [NeZero p] (a b c:ZMod p) :
    Finset (ZMod p × ZMod p):=univ.filter (fun x => a*x.1+b*x.2=c)
theorem zeJ {p:ℕ} (hp:p.Prime)
    (a b c:ZMod p) (hproper:a ≠ 0 ∨ b ≠ 0) :
    letI:NeZero p:=⟨hp.ne_zero⟩
    (zbJ a b c).card≤p:=by
  let:Fact p.Prime:=⟨hp⟩
  let:NeZero p:=⟨hp.ne_zero⟩
  change (zbJ a b c).card≤p
  rcases hproper with ha | hb
  · have hinj:Set.InjOn Prod.snd (↑(zbJ a b c):Set (ZMod p × ZMod p)):=by
      intro x hx y hy hxy
      apply Prod.ext _ hxy
      have hx':=(mem_filter.mp hx).2
      have hy':=(mem_filter.mp hy).2
      rw [hxy] at hx'
      have heq:a*x.1=a*y.1:=by linear_combination hx' - hy'
      exact mul_left_cancel₀ ha heq
    calc
      _=((zbJ a b c).image Prod.snd).card:=(card_image_iff.mpr hinj).symm
      _≤(univ:Finset (ZMod p)).card:=card_le_card (subset_univ _)
      _=p:=by simp
  · have hinj:Set.InjOn Prod.fst (↑(zbJ a b c):Set (ZMod p × ZMod p)):=by
      intro x hx y hy hxy
      apply Prod.ext hxy
      have hx':=(mem_filter.mp hx).2
      have hy':=(mem_filter.mp hy).2
      rw [hxy] at hx'
      have heq:b*x.2=b*y.2:=by linear_combination hx' - hy'
      exact mul_left_cancel₀ hb heq
    calc
      _=((zbJ a b c).image Prod.fst).card:=(card_image_iff.mpr hinj).symm
      _≤(univ:Finset (ZMod p)).card:=card_le_card (subset_univ _)
      _=p:=by simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zck {k:ℕ} {α:Type*} [DecidableEq α]
    (F:Fin k → Finset α) (θ:Fin k → ℝ) (x:α):ℝ:=
  ∏ i ∈ univ.filter (fun i => x ∈ F i),θ i
theorem zhr
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ)
      (F : ∀ p:P,Fin k → Finset (ZMod p.val × ZMod p.val))
      (θ:P → Fin k → ℝ) (a b c d Z:ℕ),a≤b → c≤d → 2≤Z →
      (∀ p ∈ P,p.Prime ∧ p≤Z ∧ 2*k≤p) →
      (∀ p i,(F p i).card≤p.val) → (∀ p i,0 ≤ θ p i ∧ θ p i≤1) →
      (∑ r ∈ Ico a b,∑ s ∈ Ico c d,∏ p:P,
        zck (F p) (θ p) ((r:ZMod p.val),(s:ZMod p.val))) ≤
      C*((b:ℝ) - a)*((d:ℝ) - c) *
        (∏ p:P,(∑ r ∈ range p.val,∑ s ∈ range p.val,
          zck (F p) (θ p) ((r:ZMod p.val),(s:ZMod p.val)))/(p.val:ℝ)^2) +
      2*(((b:ℝ) - a)+((d:ℝ) - c)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^k:=by
  classical
  obtain ⟨C,hC,hbound⟩:=ziW hFord hM hk
  refine ⟨C,hC,?_⟩
  intro P F θ a b c d Z hab hcd hZ hP hF hθ
  let I:Finset (Fin k):=univ
  let Ω:={S:Finset (Fin k) // S ∈ I.powerset}
  let μ (p:P) (S:Ω):=zam I (fun i => 1 - θ p i) S.val
  let A (p:P) (S:Ω):=S.val.biUnion (F p)
  have hμ (p:P) (S:Ω):0 ≤ μ p S:=
    zcF (mem_powerset.mp S.property) (by
      intro i _
      constructor <;> linarith [(hθ p i).1,(hθ p i).2])
  have hμ1 (p:P) : ∑ S:Ω,μ p S=1:=by
    rw [I.powerset.sum_coe_sort (fun S => zam I (fun i => 1 - θ p i) S)]
    exact zcY I _
  have hA (p:P) (S:Ω):(A p S).card≤k*p.val:=by
    calc
      _ ≤ ∑ i ∈ S.val,(F p i).card:=card_biUnion_le
      _ ≤ ∑ _i ∈ S.val,p.val:=sum_le_sum (fun i _ => hF p i)
      _=S.val.card*p.val:=by simp
      _≤I.card*p.val:=Nat.mul_le_mul_right _ (card_le_card (mem_powerset.mp S.property))
      _ = _:=by simp [I]
  have hpoint (p:P) (r s:ℕ) :
      (∑ S:Ω,μ p S*(if ((r:ZMod p.val),(s:ZMod p.val)) ∈ A p S then 0 else 1)) =
        zck (F p) (θ p) ((r:ZMod p.val),(s:ZMod p.val)):=by
    change (∑ S:Ω,zam I (fun i => 1 - θ p i) S.val *
      (if ((r:ZMod p.val),(s:ZMod p.val)) ∈ S.val.biUnion (F p) then 0 else 1)) = _
    rw [I.powerset.sum_coe_sort (fun S => zam I (fun i => 1 - θ p i) S *
      (if ((r:ZMod p.val),(s:ZMod p.val)) ∈ S.biUnion (F p) then 0 else 1))]
    exact zdG I (F p) (θ p) _
  have hdensity (p:P) :
      (∑ S:Ω,μ p S*(1 - ((A p S).card:ℝ)/(p.val:ℝ)^2)) =
        (∑ r ∈ range p.val,∑ s ∈ range p.val,
          zck (F p) (θ p) ((r:ZMod p.val),(s:ZMod p.val)))/(p.val:ℝ)^2:=by
    let:NeZero p.val:=⟨(hP p.val p.property).1.ne_zero⟩
    have h:=zfu
      (show 0 < Fintype.card (ZMod p.val × ZMod p.val) by
        simp only [Fintype.card_prod,ZMod.card]
        exact Nat.mul_pos (hP p.val p.property).1.pos (hP p.val p.property).1.pos) I (F p) (θ p)
    simp only [Fintype.card_prod,ZMod.card,← pow_two,Nat.cast_pow] at h
    change (∑ S:Ω,zam I (fun i => 1 - θ p i) S.val *
      (1 - ((S.val.biUnion (F p)).card:ℝ)/(p.val:ℝ)^2)) = _
    rw [I.powerset.sum_coe_sort (fun S => zam I (fun i => 1 - θ p i) S *
      (1 - ((S.biUnion (F p)).card:ℝ)/(p.val:ℝ)^2)),h]
    congr 1
    have hres (f:ZMod p.val → ℝ):(∑ x,f x) = ∑ n ∈ range p.val,f n:=by
      exact_mod_cast zbX (fun x => (f x:ℂ))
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
noncomputable def zcb {k p:ℕ} (a b c:Fin k → ZMod p)
    (θ:Fin k → ℝ) (r s:ZMod p):ℝ:=
  ∏ i,if a i*r+b i*s=c i then θ i else 1
theorem zeK
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ)
      (a b c : ∀ p:P,Fin k → ZMod p.val) (θ:P → Fin k → ℝ)
      (u v w x Z:ℕ),u≤v → w≤x → 2≤Z →
      (∀ p ∈ P,p.Prime ∧ p≤Z ∧ 2*k≤p) →
      (∀ p i,a p i ≠ 0 ∨ b p i ≠ 0) →
      (∀ p i,0 ≤ θ p i ∧ θ p i≤1) →
      (∑ r ∈ Ico u v,∑ s ∈ Ico w x,∏ p:P,
        zcb (a p) (b p) (c p) (θ p) (r:ZMod p.val) (s:ZMod p.val)) ≤
      C*((v:ℝ) - u)*((x:ℝ) - w) *
        (∏ p:P,(∑ r ∈ range p.val,∑ s ∈ range p.val,
          zcb (a p) (b p) (c p) (θ p)
            (r:ZMod p.val) (s:ZMod p.val))/(p.val:ℝ)^2) +
      2*(((v:ℝ) - u)+((x:ℝ) - w)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^k:=by
  obtain ⟨C,hC,hbound⟩:=zhr hFord hM hk
  refine ⟨C,hC,?_⟩
  intro P a b c θ u v w x Z huv hwx hZ hP hproper hθ
  classical
  let : ∀ p:P,NeZero p.val:=fun p => ⟨(hP p.val p.property).1.ne_zero⟩
  let F:=fun (p:P) (i:Fin k) => zbJ (a p i) (b p i) (c p i)
  have hF (p:P) (i:Fin k):(F p i).card≤p.val:=
    zeJ (hP p.val p.property).1 _ _ _ (hproper p i)
  have heq (p:P) (r s:ZMod p.val) :
      zck (F p) (θ p) (r,s)=zcb (a p) (b p) (c p) (θ p) r s:=by
    simp [zck,F,zbJ,prod_filter,zcb]
  simpa only [heq] using hbound P F θ u v w x Z huv hwx hZ hP hF hθ
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def zaa {α:Type*} (t:ℝ) (a x:α):ℝ:=
  if x=a then t else 1
open Classical in
theorem zjS {α:Type*} [Fintype α] (t:ℝ) (a:α) :
    ∑ x:α,zaa t a x=(Fintype.card α:ℝ) - 1+t:=by
  have heq (x:α):zaa t a x=1+(if x=a then t - 1 else 0):=by
    by_cases h:x=a <;> simp [zaa,h]
  simp_rw [heq]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  ring
open Classical in
theorem zjX {α:Type*} [Fintype α] (t u:ℝ) (a b:α)
    (hab:a ≠ b) :
    ∑ x:α,zaa t a x*zaa u b x =
      (Fintype.card α:ℝ) - 2+t+u:=by
  have heq (x:α):zaa t a x*zaa u b x =
      1+(if x=a then t - 1 else 0)+(if x=b then u - 1 else 0):=by
    by_cases ha:x=a <;> by_cases hb:x=b
    · exact False.elim (hab (ha.symm.trans hb))
    all_goals simp [zaa,ha,hb,hab,Ne.symm hab]
  simp_rw [heq]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  ring
open Classical in
theorem zjU {α:Type*} [Fintype α] (t:ℝ) (a:α) :
    ∑ x:α,zaa t a x^2=(Fintype.card α:ℝ) - 1+t^2:=by
  have heq (x:α):zaa t a x^2=zaa (t^2) a x:=by
    by_cases h:x=a <;> simp [zaa,h]
  simp_rw [heq]
  exact zjS _ _
open Classical in
theorem zkd {p:ℕ} [Fact p.Prime]
    (j:ZMod p) (hj:j ≠ 0) (t:ℝ) :
    (∑ b:ZMod p,∑ c:ZMod p,
      zaa t 0 b*zaa t 0 c*zaa t 0 (b+j*c)) =
      t*((p:ℝ) - 1+t^2)+((p:ℝ) - 1)*((p:ℝ) - 2+2*t):=by
  rw [sum_comm]
  have hinner (c:ZMod p):(∑ b:ZMod p,
      zaa t 0 b*zaa t 0 c*zaa t 0 (b+j*c)) =
      if c=0 then t*((p:ℝ) - 1+t^2) else (p:ℝ) - 2+2*t:=by
    by_cases hc:c=0
    · subst c
      simp only [mul_zero,add_zero,zaa,ite_true]
      have hs:=zjU t (0:ZMod p)
      simp only [ZMod.card] at hs
      calc
        _=t * ∑ b:ZMod p,zaa t 0 b^2:=by
          rw [mul_sum]
          apply sum_congr rfl
          intro b _
          by_cases hb:b=0
          · simp [zaa,hb]
            ring
          · simp [zaa,hb]
        _ = _:=by rw [hs]
    · have hroot:(0:ZMod p) ≠ -(j*c):=by
        intro h
        have:j*c=0:=neg_eq_zero.mp h.symm
        exact (mul_ne_zero hj hc) this
      have heq (b:ZMod p):zaa t 0 (b+j*c)=zaa t (-(j*c)) b:=by
        simp [zaa,add_eq_zero_iff_eq_neg]
      simp only [hc,zaa,ite_false,mul_one]
      change (∑ b:ZMod p,zaa t 0 b*zaa t 0 (b+j*c)) = _
      simp_rw [heq]
      simpa only [ZMod.card,two_mul,add_assoc] using
        zjX t t (0:ZMod p) (-(j*c)) hroot
  simp_rw [hinner]
  have heq (c:ZMod p) :
      (if c=0 then t*((p:ℝ) - 1+t^2) else (p:ℝ) - 2+2*t) =
      ((p:ℝ) - 2+2*t) +
        (if c=0 then t*((p:ℝ) - 1+t^2) - ((p:ℝ) - 2+2*t) else 0):=by
    by_cases hc:c=0 <;> simp [hc]
  simp_rw [heq]
  simp only [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',mem_univ,
    ite_true]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zbY {p:ℕ} [NeZero p] (j:ZMod p) (t:ℝ):ℝ:=
  (∑ b:ZMod p,∑ c:ZMod p,
    zaa t 0 b*zaa t 0 c*zaa t 0 (b+j*c))/(p:ℝ)^2
theorem zbH {α:Type*} (a x:α) {t:ℝ} (ht:0≤t) :
    0≤zaa t a x:=by
  classical
  unfold zaa
  split_ifs <;> positivity
theorem zdt {α:Type*} (a x:α) {t:ℝ} (ht:t≤1) :
    zaa t a x≤1:=by
  classical
  unfold zaa
  split_ifs <;> linarith
theorem zkb {p:ℕ} [NeZero p] (j:ZMod p) {t:ℝ}
    (ht:0≤t) (ht1:t≤1):zbY j t≤1:=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  apply (div_le_one (sq_pos_of_pos hp0)).mpr
  calc
    _ ≤ ∑ _b:ZMod p,∑ _c:ZMod p,(1:ℝ):=by
      apply sum_le_sum
      intro b _
      apply sum_le_sum
      intro c _
      calc
        _≤1*1:=mul_le_mul
          (by
            have h:=mul_le_mul (zdt (0:ZMod p) b ht1)
              (zdt (0:ZMod p) c ht1)
              (zbH (0:ZMod p) c ht) zero_le_one
            simpa only [mul_one] using h)
          (zdt _ _ ht1) (zbH _ _ ht) zero_le_one
        _=1:=mul_one _
    _ = _:=by simp [pow_two]
theorem zkc {p:ℕ} [Fact p.Prime]
    (j:ZMod p) (hj:j ≠ 0) {t:ℝ} (_ht:0≤t) (ht1:t≤1) :
    zbY j t≤(1 - (1 - t)/p)^3:=by
  have hp1:(1:ℝ)≤p:=by exact_mod_cast (Fact.out:p.Prime).one_le
  have hp0:(0:ℝ) < p:=by linarith
  have hidentity:zbY j t=(1 - (1 - t)/p)^3 -
      (1 - t)^3*((p:ℝ) - 1)/(p:ℝ)^3:=by
    unfold zbY
    rw [zkd j hj]
    field_simp
    ring
  rw [hidentity]
  exact sub_le_self _ (by positivity)
theorem ziA {x d:ℝ} (hx:0≤x) (hxhalf:x≤1/2)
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
theorem zka {p:ℕ} [Fact p.Prime]
    (j:ZMod p) {t:ℝ} (ht:0≤t) (ht1:t≤1) :
    zbY j t≤(1 - (1 - t)/p)^3 *
      (if j=0 then 1+24/(p:ℝ) else 1):=by
  by_cases hj:j=0
  · rw [if_pos hj]
    refine (zkb j ht ht1).trans ?_
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (Fact.out:p.Prime).two_le
    have hx:1/(p:ℝ)≤1/2:=one_div_le_one_div_of_le (by norm_num) hp2
    simpa only [div_eq_mul_inv,one_mul] using ziA
      (by positivity:(0:ℝ)≤1/p) hx (by linarith:0≤1 - t)
      (by linarith:1 - t≤1)
  · rw [if_neg hj,mul_one]
    exact zkc j hj ht ht1
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zej (D:Finset ℕ) (hD : ∀ p ∈ D,p.Prime) (n:ℕ) :
    (∏ p ∈ D,p) ∣ n ↔ ∀ p ∈ D,p ∣ n:=by
  refine ⟨fun h p hp => (dvd_prod_of_mem id hp).trans h,?_⟩
  intro h
  by_cases hn:n=0
  · simp [hn]
  have hsub:D ⊆ n.primeFactors:=fun p hp => (hD p hp).mem_primeFactors (h p hp) hn
  exact (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)
open Classical in
theorem zdR (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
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
  simp only [zej D (fun p hp => hP p (mem_powerset.mp hD hp))]
open Classical in
theorem zgP (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (b:ℕ → ℝ) (hb : ∀ p ∈ P,0≤b p) (U:ℕ) :
    (∑ n ∈ Ioc 0 U,∏ p ∈ P,if p ∣ n then 1+b p else 1) ≤
      (U:ℝ) * ∏ p ∈ P,(1+b p/p):=by
  simp_rw [zdR P hP b]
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
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zai (C:ℝ) (j:ℕ):ℝ:=
  ∏ p ∈ j.primeFactors,(1+C/p)
theorem zeA {C:ℝ} (hC:0≤C) (j:ℕ) :
    1≤zai C j:=by
  exact Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (div_nonneg hC (Nat.cast_nonneg p)))
theorem zec {C:ℝ} (hC:0≤C) (r:ℕ)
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
theorem zjA {C:ℝ} (hC:0≤C) (r U:ℕ) :
    (∑ j ∈ Ioc 0 U,zai C j^r) ≤
      Real.exp ((r:ℝ)*C*(1+C)^(r - 1))*U:=by
  let P:=Nat.primesLE U
  let b:=fun p:ℕ => (1+C/(p:ℝ))^r - 1
  let K:=(r:ℝ)*C*(1+C)^(r - 1)
  have hK:0≤K:=by dsimp [K]; positivity
  have hP (p:ℕ) (hp:p ∈ P):p.Prime:=(Nat.mem_primesLE.mp hp).2
  have hb (p:ℕ) (hp:p ∈ P):0≤b p:=
    (zec hC r (hP p hp).one_le).1
  have hbBound (p:ℕ) (hp:p ∈ P):b p/p≤K/(p:ℝ)^2:=by
    have h:=div_le_div_of_nonneg_right
      (zec hC r (hP p hp).one_le).2 (Nat.cast_nonneg p)
    simpa [b,K,div_div,pow_two] using h
  have hsum:(∑ p ∈ P,b p/p)≤K:=by
    calc
      _ ≤ ∑ p ∈ P,K/(p:ℝ)^2:=sum_le_sum hbBound
      _=K * ∑ p ∈ P,1/(p:ℝ)^2:=by simp_rw [div_eq_mul_inv]; rw [mul_sum]; simp
      _≤K*1:=mul_le_mul_of_nonneg_left
        (by
          simpa using zeB P (by norm_num:(1:ℕ) ≠ 0)
            (fun p hp => (hP p hp).one_lt)) hK
      _=K:=mul_one _
  have hprod:(∏ p ∈ P,(1+b p/p))≤Real.exp K:=by
    calc
      _ ≤ ∏ p ∈ P,Real.exp (b p/p):=Finset.prod_le_prod
        (fun p hp => by have:=hb p hp; positivity)
        (fun p _ => by simpa [add_comm] using Real.add_one_le_exp (b p/p))
      _=Real.exp (∑ p ∈ P,b p/p):=(Real.exp_sum _ _).symm
      _ ≤ _:=Real.exp_le_exp.mpr hsum
  have heq (j:ℕ) (hj:j ∈ Ioc 0 U):zai C j^r =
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
    rw [zai,hfac,← prod_pow,prod_filter]
    apply prod_congr rfl
    intro p _
    simp [b]
  calc
    _ = ∑ j ∈ Ioc 0 U,∏ p ∈ P,if p ∣ j then 1+b p else 1:=sum_congr rfl heq
    _≤(U:ℝ) * ∏ p ∈ P,(1+b p/p):=zgP P hP b hb U
    _≤(U:ℝ)*Real.exp K:=mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg U)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zen {p:ℕ} [NeZero p] (f:ZMod p → ℝ) :
    (∑ r:ZMod p,f r) = ∑ n ∈ range p,f n:=by
  have h:=zbX (fun r => (f r:ℂ))
  exact_mod_cast h
theorem zja {p:ℕ} [NeZero p]
    (f:ZMod p → ZMod p → ℝ) :
    (∑ r:ZMod p,∑ s:ZMod p,f r s) =
      ∑ m ∈ range p,∑ n ∈ range p,f m n:=by
  rw [zen]
  apply sum_congr rfl
  intro m _
  exact zen _
noncomputable def zbU (p j:ℕ) (t:ℝ):ℝ:=
  (∑ b ∈ range p,∑ c ∈ range p,
    zaa t 0 (b:ZMod p)*zaa t 0 (c:ZMod p) *
      zaa t 0 ((b:ZMod p)+j*c))/(p:ℝ)^2
theorem zjY {p:ℕ} [NeZero p] (j:ℕ) (t:ℝ) :
    zbU p j t=zbY (j:ZMod p) t:=by
  unfold zbU zbY
  rw [zja]
theorem zjZ (p j:ℕ) {t:ℝ} (ht:0≤t) :
    0≤zbU p j t:=by
  unfold zbU
  exact div_nonneg (sum_nonneg (fun b _ => sum_nonneg (fun c _ =>
    mul_nonneg (mul_nonneg (zbH _ _ ht) (zbH _ _ ht))
      (zbH _ _ ht)))) (sq_nonneg _)
open Classical in
theorem zke (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (θ:ℕ → ℝ) (hθ : ∀ p ∈ P,0 ≤ θ p ∧ θ p≤1) {j:ℕ} (hj:j ≠ 0) :
    (∏ p ∈ P,zbU p j (θ p)) ≤
      (∏ p ∈ P,(1 - (1 - θ p)/p))^3*zai 24 j:=by
  have hlocal (p:ℕ) (hp:p ∈ P):zbU p j (θ p) ≤
      (1 - (1 - θ p)/p)^3*(if p ∣ j then 1+24/(p:ℝ) else 1):=by
    let:Fact p.Prime:=⟨hP p hp⟩
    rw [zjY]
    simpa only [ZMod.natCast_eq_zero_iff] using
      zka (j:ZMod p) (hθ p hp).1 (hθ p hp).2
  have hs (p:ℕ) (hp:p ∈ P):0≤1 - (1 - θ p)/p:=by
    have hp1:(1:ℝ)≤p:=by exact_mod_cast (hP p hp).one_le
    have hp0:(0:ℝ) < p:=by linarith
    apply sub_nonneg.mpr
    apply (div_le_one hp0).mpr
    linarith [(hθ p hp).1]
  have hexcept:(∏ p ∈ P,if p ∣ j then 1+24/(p:ℝ) else 1) ≤
      zai 24 j:=by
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
      Finset.prod_le_prod (fun p hp => zjZ p j (hθ p hp).1) hlocal
    _=(∏ p ∈ P,(1 - (1 - θ p)/p))^3 *
        ∏ p ∈ P,if p ∣ j then 1+24/(p:ℝ) else 1:=by
      rw [prod_mul_distrib,prod_pow]
    _ ≤ _:=mul_le_mul_of_nonneg_left hexcept (pow_nonneg (prod_nonneg hs) _)
noncomputable def zco (P:Finset ℕ) (θ:ℕ → ℝ) (j b c:ℕ):ℝ:=
  ∏ p ∈ P,zaa (θ p) 0 (b:ZMod p)*zaa (θ p) 0 (c:ZMod p) *
    zaa (θ p) 0 ((b:ZMod p)+j*c)
theorem zkf
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C:ℝ,0 < C ∧ ∀ (P:Finset ℕ) (θ:ℕ → ℝ)
      (j u v w x Z:ℕ),j ≠ 0 → u≤v → w≤x → 2≤Z →
      (∀ p ∈ P,p.Prime ∧ p≤Z ∧ 6≤p) →
      (∀ p ∈ P,0 ≤ θ p ∧ θ p≤1) →
      (∑ b ∈ Ico u v,∑ c ∈ Ico w x,zco P θ j b c) ≤
        C*((v:ℝ) - u)*((x:ℝ) - w) *
          (∏ p ∈ P,(1 - (1 - θ p)/p))^3*zai 24 j +
        2*(((v:ℝ) - u)+((x:ℝ) - w)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^3:=by
  obtain ⟨C,hC,hbound⟩:=zeK hFord hM (by norm_num:0 < (3:ℕ))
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
      zcb (a p) (b p) (c p) (t p) r s =
        zaa (θ p.val) 0 r*zaa (θ p.val) 0 s *
          zaa (θ p.val) 0 (r+j*s):=by
    simp [zcb,a,b,c,t,Fin.prod_univ_succ,zaa,mul_assoc]
    split_ifs <;> rfl
  have hh:=hbound P a b c t u v w x Z huv hwx hZ hP hproper (fun p _ => hθ p.val p.property)
  simp_rw [heq] at hh
  have hweight (r s:ℕ):(∏ p:P,zaa (θ p.val) 0 (r:ZMod p.val) *
      zaa (θ p.val) 0 (s:ZMod p.val) *
        zaa (θ p.val) 0 ((r:ZMod p.val)+j*s))=zco P θ j r s:=
    P.prod_coe_sort (fun p:ℕ => zaa (θ p) 0 (r:ZMod p) *
      zaa (θ p) 0 (s:ZMod p)*zaa (θ p) 0 ((r:ZMod p)+j*s))
  simp_rw [hweight] at hh
  change _≤C*((v:ℝ) - u)*((x:ℝ) - w) *
    (∏ p:P,zbU p.val j (θ p.val))+_ at hh
  rw [P.prod_coe_sort (fun p:ℕ => zbU p j (θ p))] at hh
  refine hh.trans (add_le_add ?_ le_rfl)
  have hprod:=zke P (fun p hp => (hP p hp).1) θ hθ hj
  have harea:0≤C*((v:ℝ) - u)*((x:ℝ) - w):=by
    apply mul_nonneg (mul_nonneg hC.le (sub_nonneg.mpr (by exact_mod_cast huv)))
      (sub_nonneg.mpr (by exact_mod_cast hwx))
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod harea
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zcn (P Z n:ℕ):ℝ:=
  ∏ p ∈ zaQ Z,zaa (zbc P p) 0 (n:ZMod p)
theorem zcy (P Z n:ℕ):0≤zcn P Z n:=
  prod_nonneg (fun p _ => zbH _ _ (zdu P p).1)
theorem zju (P Z n:ℕ) :
    zbr (Nat.primesLE P) (1/2) n≤zcn P Z n:=by
  classical
  by_cases hd:Disjoint n.primeFactors (Nat.primesLE P)
  · by_cases hsq:Squarefree n
    · have hcard:ArithmeticFunction.cardFactors n=n.primeFactors.card:=by
        calc
          _=ArithmeticFunction.cardFactors (∏ p ∈ n.primeFactors,p):=
            congrArg ArithmeticFunction.cardFactors (Nat.prod_primeFactors_of_squarefree hsq).symm
          _ = _:=zdp _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
      have heq (p:ℕ) (hp:p ∈ zaQ Z) :
          zaa (zbc P p) 0 (n:ZMod p) =
            if p ∣ n then (1/2:ℝ) else 1:=by
        have hpprime:=(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
        by_cases hpn:p ∣ n
        · have hpP : ¬ p≤P:=by
            intro h
            exact disjoint_left.mp hd (hpprime.mem_primeFactors hpn hsq.ne_zero)
              (Nat.mem_primesLE.mpr ⟨h,hpprime⟩)
          simp [zaa,ZMod.natCast_eq_zero_iff,hpn,zbc,hpP]
        · simp [zaa,ZMod.natCast_eq_zero_iff,hpn]
      have hsub:(zaQ Z).filter (fun p => p ∣ n) ⊆ n.primeFactors:=by
        intro p hp
        have hmem:=mem_filter.mp hp
        exact (Nat.mem_primesLE.mp (mem_filter.mp hmem.1).1).2.mem_primeFactors hmem.2 hsq.ne_zero
      have hsieve:zcn P Z n =
          (1/2:ℝ)^((zaQ Z).filter (fun p => p ∣ n)).card:=by
        unfold zcn
        simp_rw [prod_congr rfl heq,← prod_filter]
        simp
      rw [zbr,ArithmeticFunction.coe_mk,if_pos hd,
        zbI,ArithmeticFunction.coe_mk,if_pos hsq,hcard,hsieve]
      exact pow_le_pow_of_le_one (by norm_num:(0:ℝ)≤1/2)
        (by norm_num:(1/2:ℝ)≤1) (card_le_card hsub)
    · simpa [zbr,zbI,hd,hsq] using zcy P Z n
  · simpa [zbr,hd] using zcy P Z n
theorem zdd (B Z n:ℕ) :
    zac B n≤zaw B*zcn (zad B) Z n:=
  mul_le_mul_of_nonneg_left (zju _ _ _) (zbu B)
theorem zgB (B Z j b c:ℕ) :
    zac B b*zac B c*zac B (b+j*c) ≤
      zaw B^3 *
        zco (zaQ Z) (zbc (zad B)) j b c:=by
  have h:=mul_le_mul
    (mul_le_mul (zdd B Z b) (zdd B Z c)
      (zau B c)
      (mul_nonneg (zbu B) (zcy _ _ _)))
    (zdd B Z (b+j*c)) (zau B (b+j*c))
    (mul_nonneg (mul_nonneg (zbu B) (zcy _ _ _))
      (mul_nonneg (zbu B) (zcy _ _ _)))
  apply h.trans_eq
  simp only [zcn,zco,Nat.cast_add,Nat.cast_mul,
    prod_mul_distrib]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def zcq (B:ℕ):ℝ:=Real.log (zaf B)
noncomputable def zdo (B:ℕ) (g:ℝ) (S:Finset ℕ):Finset ℕ:=
  if g < 1 then S.filter (fun p:ℕ => Real.log p≤(B:ℝ)^g) else S
noncomputable def zek (B i:ℕ):ℝ:=
  (2:ℝ)^i*Real.log (zad B)
def zbZ (B L:ℕ) (τ C:ℝ) (S:Finset ℕ):Prop:=
  (∀ i ∈ Icc 1 L,(((i:ℝ)/L)/2 - τ)*zcq B ≤
      (zdo B ((i:ℝ)/L) S).card ∧
    ((zdo B ((i:ℝ)/L) S).card:ℝ) ≤
      (((i:ℝ)/L)/2+τ)*zcq B) ∧
  (∀ i:ℕ,(2/5:ℝ)*Real.log ((B:ℝ)/zek B i) - C ≤
    ((S.filter (fun p:ℕ => zek B i < Real.log p)).card:ℝ))
noncomputable def zaI (B n:ℕ):Finset ℕ:=
  (zab B).filter (fun p => p ∣ n)
noncomputable def zaV (B:ℕ) (S:Finset ℕ):ℝ:=
  zaf B^(1/2:ℝ)*(1/2:ℝ)^S.card
open Classical in
noncomputable def zbi (B L:ℕ) (τ C:ℝ) (S:Finset ℕ):ℝ:=
  if zbZ B L τ C S then zaV B S else 0
open Classical in
noncomputable def zag (B L:ℕ) (τ C:ℝ) (n:ℕ):ℝ:=
  if zbZ B L τ C (zaI B n) then zac B n else 0
theorem zbZ.total_lower {B L:ℕ} {τ C:ℝ} {S:Finset ℕ}
    (h:zbZ B L τ C S) (hL:1≤L) :
    (1/2 - τ)*zcq B≤(S.card:ℝ):=by
  have hL0:(L:ℝ) ≠ 0:=by exact_mod_cast (by omega:L ≠ 0)
  simpa only [div_self hL0,zdo,lt_self_iff_false,ite_false] using
    (h.1 L (mem_Icc.mpr ⟨hL,le_rfl⟩)).1
theorem zer {B:ℕ} {τ:ℝ} {S:Finset ℕ}
    (hB:1 < B) (hS:(1/2 - τ)*zcq B≤(S.card:ℝ)) :
    zaV B S≤zaf B^zar τ:=by
  have hR:=zcd hB
  have hlog:Real.log (1/2:ℝ) = -Real.log 2:=by
    rw [one_div,Real.log_inv]
  have he:(1/2:ℝ)^S.card=Real.exp (-Real.log 2*(S.card:ℝ)):=by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num),hlog]
  rw [zaV,he,Real.rpow_def_of_pos hR,← Real.exp_add,
    Real.rpow_def_of_pos hR]
  apply Real.exp_le_exp.mpr
  have hmul:=mul_le_mul_of_nonneg_left hS (Real.log_nonneg (by norm_num:(1:ℝ)≤2))
  dsimp [zcq,zar,zcp] at *
  nlinarith
theorem zbj (B L:ℕ) (τ C:ℝ) (S:Finset ℕ) :
    0≤zbi B L τ C S:=by
  unfold zbi zaV
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (by unfold zaf; positivity) _) (by positivity)
  · rfl
theorem zbw (B L:ℕ) (τ C:ℝ) (n:ℕ) :
    0≤zag B L τ C n:=by
  unfold zag
  split_ifs
  · exact zau _ _
  · rfl
theorem zgt {B n:ℕ} (hn:n ≠ 0) :
    zac B n≤Real.log (zad B)*zaV B (zaI B n):=by
  classical
  have hs0:0≤zaw B:=zbu B
  have hright:0≤Real.log (zad B)*zaV B (zaI B n):=by
    exact mul_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (Real.rpow_nonneg (by unfold zaf; positivity) _) (by positivity))
  by_cases hd:Disjoint n.primeFactors (Nat.primesLE (zad B))
  · by_cases hsq:Squarefree n
    · have hcard:ArithmeticFunction.cardFactors n=n.primeFactors.card:=by
        calc
          _=ArithmeticFunction.cardFactors (∏ p ∈ n.primeFactors,p):=
            congrArg ArithmeticFunction.cardFactors (Nat.prod_primeFactors_of_squarefree hsq).symm
          _ = _:=zdp _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
      have hsub:zaI B n ⊆ n.primeFactors:=by
        intro p hp
        obtain ⟨hpP,hpn⟩:=mem_filter.mp hp
        exact (Nat.mem_primesLE.mp (mem_filter.mp hpP).1).2.mem_primeFactors hpn hn
      have hpow:=pow_le_pow_of_le_one (by norm_num:(0:ℝ)≤1/2)
        (by norm_num:(1/2:ℝ)≤1) (card_le_card hsub)
      simpa only [zac,zbr,ArithmeticFunction.coe_mk,
        if_pos hd,zbI,if_pos hsq,hcard,zaV,
        zaw,mul_assoc] using mul_le_mul_of_nonneg_left hpow hs0
    · simpa [zac,zbr,zbI,hd,hsq] using hright
  · simpa [zac,zbr,hd] using hright
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem zjc {L H E F Z:ℝ} (hE:0 < E)
    (hEL:E≤L) (hEH:E≤H) (hZ1:1≤Z) (hZF:Z≤F) (hFE:F≤E) :
    2*(L+H+2*Z)*(Z+1)*Z^3≤16*L*H*F^4/E:=by
  have hL:0≤L:=hE.le.trans hEL
  have hH:0≤H:=hE.le.trans hEH
  have hZ:0≤Z:=by linarith
  have hF:0≤F:=hZ.trans hZF
  have hELH:E*L≤L*H:=by nlinarith [mul_le_mul_of_nonneg_left hEH hL]
  have hEHL:E*H≤L*H:=mul_le_mul_of_nonneg_right hEL hH
  have hEZ:E*Z≤L*H:=mul_le_mul hEL ((hZF.trans hFE).trans hEH) hZ hL
  have hlength:L+H+2*Z≤4*L*H/E:=by
    apply (le_div_iff₀ hE).mpr
    nlinarith
  have hZF2:Z+1≤2*F:=by linarith
  calc
    _≤2*(4*L*H/E)*(2*F)*F^3:=by gcongr
    _ = _:=by ring
theorem zgx {δ:ℝ} (hδ:0 < δ) :
    ∀ᶠ B:ℕ in atTop,∀ L H:ℝ,
      Real.exp (δ*B)≤L → Real.exp (δ*B)≤H →
      zaw B^3 *
        (2*(L+H+2*zbk (δ/8) B) *
          (zbk (δ/8) B+1:ℝ)*(zbk (δ/8) B:ℝ)^3)≤L*H:=by
  have hlim:Tendsto (fun B:ℕ => 16*((B:ℝ)^3 /
      Real.exp ((δ/2)*B))) atTop (𝓝 0):=by
    have h:=(isLittleO_pow_exp_pos_mul_atTop 3 (by linarith:0 < δ/2)).tendsto_div_nhds_zero
    simpa only [Function.comp_def,mul_zero] using
      (h.comp tendsto_natCast_atTop_atTop).const_mul 16
  have hsmall:=hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1))
  filter_upwards [hsmall,zgq,
    zey (by linarith:0 < δ/8)]
    with B hsmallB hscale hcut
  intro L H hL hH
  have hB0:(0:ℝ)≤B:=Nat.cast_nonneg B
  have hF:Real.exp ((δ/8)*B)≤Real.exp (δ*B):=by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hz1:(1:ℝ)≤zbk (δ/8) B:=by exact_mod_cast (by omega:1≤zbk (δ/8) B)
  have hbound:=zjc (Real.exp_pos _) hL hH hz1 hcut.2.2.2 hF
  have heq:Real.exp ((δ/8)*B)^4/Real.exp (δ*B) =
      (Real.exp ((δ/2)*B))⁻¹:=by
    rw [← Real.exp_nat_mul,← Real.exp_sub,← Real.exp_neg]
    congr 1
    ring
  have hLH:0≤L*H:=mul_nonneg ((Real.exp_pos _).le.trans hL)
    ((Real.exp_pos _).le.trans hH)
  have hL0:0≤L:=(Real.exp_pos _).le.trans hL
  have hH0:0≤H:=(Real.exp_pos _).le.trans hH
  calc
    _≤(B:ℝ)^3*(16*L*H*Real.exp ((δ/8)*B)^4/Real.exp (δ*B)):=
      mul_le_mul (pow_le_pow_left₀ (zbu B) hscale 3) hbound
        (by positivity) (pow_nonneg hB0 _)
    _=(16*((B:ℝ)^3/Real.exp ((δ/2)*B)))*(L*H):=by
      calc
        _=16*(B:ℝ)^3*(Real.exp ((δ/8)*B)^4/Real.exp (δ*B))*(L*H):=by ring
        _ = _:=by rw [heq]; ring
    _≤1*(L*H):=mul_le_mul_of_nonneg_right hsmallB hLH
    _ = _:=one_mul _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zjw (S:Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
    (S.card:ℝ)*Real.log 2≤Real.log (∏ p ∈ S,p:ℕ):=by
  rw [Nat.cast_prod,Real.log_prod (fun p hp => by exact_mod_cast (hS p hp).ne_zero)]
  calc
    _ = ∑ _p ∈ S,Real.log 2:=by simp
    _ ≤ _:=sum_le_sum (fun p hp => Real.log_le_log (by norm_num)
      (by exact_mod_cast (hS p hp).two_le))
theorem zid {P z:ℝ} (hP:0 < P)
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
  exact (zeb S (fun p => z/(p:ℝ)) hx).trans
    (Real.exp_le_exp.mpr (by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hsum (by norm_num:(0:ℝ)≤2)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem zgr {B:ℕ} (hB:1 < B) :
    zaw B*zaf B^(1/2:ℝ)=B:=by
  unfold zaw
  rw [mul_assoc,← Real.rpow_add (zcd hB)]
  norm_num only [show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]
  rw [mul_comm,zcX hB]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem zeo (B L:ℕ) (τ C:ℝ) (n:ℕ) :
    zag B L τ C n≤zac B n:=by
  unfold zag
  split_ifs
  · exact le_rfl
  · exact zau B n
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
def zbC (T k:ℕ):Finset (ℕ × ℕ):=
  (Ico (T*2^k) (4*T*2^k)) ×ˢ (Ico (2^k) (2*2^k))
def zdc (B T:ℕ):Finset (ℕ × ℕ):=
  (Ico B (4*B)).biUnion (zbC T)
theorem zgo (T:ℕ) {k l:ℕ} (hkl:k ≠ l) :
    Disjoint (zbC T k) (zbC T l):=by
  have hforward : ∀ k l:ℕ,k < l →
      Disjoint (zbC T k) (zbC T l):=by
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
noncomputable def zbt (B T:ℕ):Finset (ℕ × ℕ):=
  (zdc B T).filter fun ac =>
    Real.exp (B:ℝ)≤ac.2 ∧ (ac.2:ℝ)≤Real.exp (2*B) ∧
      T*ac.2≤ac.1 ∧ ac.1 < 2*T*ac.2
theorem zcL (k:ℕ) :
    ((2^k:ℕ):ℝ)=Real.exp ((k:ℝ)*Real.log 2):=by
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num:(0:ℝ) < 2)]
  norm_cast
theorem zgp {B T a c:ℕ} (hB:0 < B)
    (hcl:Real.exp (B:ℝ)≤c) (hcu:(c:ℝ)≤Real.exp (2*B))
    (ha:T*c≤a) (ha' : a < 2*T*c) :
    (a,c) ∈ zdc B T:=by
  have hc0:0 < c:=by exact_mod_cast (Real.exp_pos (B:ℝ)).trans_le hcl
  have hcne:c ≠ 0:=Nat.ne_of_gt hc0
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hlo:B≤Nat.log 2 c:=by
    apply (Nat.le_log_iff_pow_le (by norm_num) hcne).mpr
    have hpow:((2^B:ℕ):ℝ)≤c:=by
      rw [zcL]
      apply le_trans (Real.exp_le_exp.mpr _) hcl
      nlinarith only [Real.log_two_lt_d9]
    exact_mod_cast hpow
  have hhi:Nat.log 2 c < 4*B:=by
    apply (Nat.log_lt_iff_lt_pow (by norm_num) hcne).mpr
    have hpow:(c:ℝ) < ((2^(4*B):ℕ):ℝ):=by
      rw [zcL]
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
theorem zik {B T a c:ℕ} (hB:0 < B) :
    (a,c) ∈ zbt B T ↔
      Real.exp (B:ℝ)≤c ∧ (c:ℝ)≤Real.exp (2*B) ∧
        T*c≤a ∧ a < 2*T*c:=by
  classical
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    exact mem_filter.mpr ⟨zgp hB h.1 h.2.1 h.2.2.1 h.2.2.2,h⟩
theorem zdL :
    ∀ᶠ B:ℕ in atTop,∀ T k:ℕ,(T:ℝ)≤Real.exp ((1/10:ℝ)*B) →
      k ∈ Ico B (4*B) →
      Real.exp ((1/2:ℝ)*B)≤((2^k:ℕ):ℝ) ∧
        (4*T*(2^k:ℕ):ℝ)≤Real.exp ((16/5:ℝ)*B):=by
  have hexp : ∀ᶠ B:ℕ in atTop,(4:ℝ)≤Real.exp ((1/10:ℝ)*B):=
    (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:(0:ℝ) < 1/10))).eventually_ge_atTop 4
  filter_upwards [hexp,eventually_gt_atTop 0] with B h4 hB
  intro T k hT hk
  have hk':=mem_Ico.mp hk
  have hklo:(B:ℝ)≤k:=by exact_mod_cast hk'.1
  have hkhi:(k:ℝ)≤4*B:=by exact_mod_cast hk'.2.le
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hlog0:(0:ℝ) < Real.log 2:=Real.log_pos (by norm_num)
  have hlow:Real.exp ((1/2:ℝ)*B)≤((2^k:ℕ):ℝ):=by
    rw [zcL]
    apply Real.exp_le_exp.mpr
    have hh:=mul_le_mul_of_nonneg_right hklo hlog0.le
    nlinarith only [hh,Real.log_two_gt_d9,hB0]
  have hhigh:((2^k:ℕ):ℝ)≤Real.exp ((14/5:ℝ)*B):=by
    rw [zcL]
    apply Real.exp_le_exp.mpr
    have hh:=mul_le_mul_of_nonneg_right hkhi hlog0.le
    nlinarith only [hh,Real.log_two_lt_d9,hB0]
  refine ⟨hlow,?_⟩
  calc
    (4*T*(2^k:ℕ):ℝ) ≤
        Real.exp ((1/10:ℝ)*B)*Real.exp ((1/10:ℝ)*B)*Real.exp ((14/5:ℝ)*B):=by
      gcongr
    _=Real.exp (3*(B:ℝ)):=by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    _≤Real.exp ((16/5:ℝ)*B):=Real.exp_le_exp.mpr (by linarith only [hB0])
theorem zeM :
    ∀ᶠ B:ℕ in atTop,∀ T a c:ℕ,0 < T →
      (T:ℝ)≤Real.exp ((1/10:ℝ)*B) →
      (a,c) ∈ zbt B T →
      (a:ℝ)≤Real.exp ((16/5:ℝ)*B) ∧
        (c:ℝ)≤Real.exp ((16/5:ℝ)*B):=by
  classical
  filter_upwards [zdL] with B hs
  intro T a c hT hTsize hac
  obtain ⟨k,hk,hbox⟩:=mem_biUnion.mp (mem_filter.mp hac).1
  have hscale:=(hs T k hTsize hk).2
  obtain ⟨ha,hc⟩:=mem_product.mp hbox
  have ha' : (a:ℝ)≤4*T*(2^k:ℕ):=by exact_mod_cast (mem_Ico.mp ha).2.le
  have hc' : (c:ℝ)≤2*(2^k:ℕ):=by exact_mod_cast (mem_Ico.mp hc).2.le
  have hT1:(1:ℝ)≤T:=by exact_mod_cast hT
  refine ⟨ha'.trans hscale,hc'.trans (le_trans ?_ hscale)⟩
  have hh:=mul_le_mul_of_nonneg_right hT1 (by positivity:(0:ℝ)≤(2^k:ℕ))
  nlinarith only [hh,show (0:ℝ)≤(2^k:ℕ) by positivity]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zfj {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ zab B):Disjoint A (Nat.primesLE (zad B)):=by
  apply disjoint_left.mpr
  intro p hp hsmall
  have hp0:zad B < p:=by exact_mod_cast (mem_filter.mp (hA hp)).2
  exact (not_lt_of_ge (Nat.mem_primesLE.mp hsmall).1) hp0
theorem zgu {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ zab B) :
    zac B (∏ p ∈ A,p)=Real.log (zad B)*zaV B A:=by
  have hp : ∀ p ∈ A,p.Prime:=fun p hp => zak B p (hA hp)
  simp only [zac,zaw,zaV,
    zbr,ArithmeticFunction.coe_mk,Nat.primeFactors_prod hp,
    zfj hA,ite_true,zbI,
    ziP A hp,zdp A hp]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def zaD (B L:ℕ) (τ C:ℝ)
    (w:ℕ → ℕ → ℝ) (n:ℕ):ℝ:=
  (1/(B:ℝ)) * ∑ A ∈ (zab B).powerset,∑ D ∈ (zab B).powerset,
    if (∏ p ∈ A,p) ∣ n ∧ (∏ p ∈ D,p) ∣ n+1 then
      (zag B L τ C (∏ p ∈ A,p) *
        zbi B L τ C (zaI B (n/(∏ p ∈ A,p)))) *
      (zag B L τ C (∏ p ∈ D,p) *
        zbi B L τ C (zaI B ((n+1)/(∏ p ∈ D,p)))) *
      w (∏ p ∈ A,p) (∏ p ∈ D,p) else 0
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zjN {M:Type*} [AddCommMonoid M]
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
      n=a*(n/a):=(Nat.mul_div_cancel' hd).symm
      _=a*(k/a):=by rw [hnk]
      _=k:=Nat.mul_div_cancel' he
  · intro m hm
    have ham:=(mem_filter.mp hm).2
    refine ⟨a*m,mem_filter.mpr ⟨mem_range.mpr ham,dvd_mul_right a m⟩,?_⟩
    exact Nat.mul_div_cancel_left m ha
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]
theorem zjO {M:Type*} [AddCommMonoid M]
    {a:ℕ} (ha:0 < a) (N:ℕ) (F:ℕ → M) :
    (∑ n ∈ range N,if a ∣ n then F n else 0) =
      ∑ m ∈ range N,if a*m < N then F (a*m) else 0:=by
  classical
  simpa only [sum_filter] using zjN ha N F
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zan (B L:ℕ) (τ C:ℝ) (n:ℕ):ℝ:=
  zbi B L τ C (zaI B n)
open Classical in
noncomputable def zcC (B L:ℕ) (τ C:ℝ)
    (w:ℕ → ℕ → ℝ) (H:ℕ → ℂ) (N:ℕ):ℂ:=
  ∑ A ∈ (zab B).powerset,∑ D ∈ (zab B).powerset,
    let a:=∏ p ∈ A,p
    let c:=∏ p ∈ D,p
    ∑ m ∈ range N,if a*m < N ∧ c ∣ a*m+1 then
      H (a*m)*(((zag B L τ C a*zan B L τ C m) *
        (zag B L τ C c*zan B L τ C ((a*m+1)/c)) *
        w a c:ℝ):ℂ) else 0
theorem zjW {a c:ℕ} (ha:0 < a) (N:ℕ)
    (H:ℕ → ℂ) (F:ℕ → ℕ → ℂ) :
    (∑ n ∈ range N,if a ∣ n ∧ c ∣ n+1 then H n*F (n/a) ((n+1)/c) else 0) =
      ∑ m ∈ range N,if a*m < N ∧ c ∣ a*m+1 then H (a*m)*F m ((a*m+1)/c) else 0:=by
  classical
  have h:=zjO ha N
    (fun n => if c ∣ n+1 then H n*F (n/a) ((n+1)/c) else 0)
  simpa only [ite_and,Nat.mul_div_cancel_left _ ha,ite_self] using h
theorem zdz (B L:ℕ) (τ C:ℝ)
    (w:ℕ → ℕ → ℝ) (H:ℕ → ℂ) (N:ℕ) :
    (∑ n ∈ range N,H n*(zaD B L τ C w n:ℂ)) =
      (1/(B:ℂ))*zcC B L τ C w H N:=by
  classical
  let F (n:ℕ) (A D:Finset ℕ):ℂ:=
    if (∏ p ∈ A,p) ∣ n ∧ (∏ p ∈ D,p) ∣ n+1 then
      H n*(((zag B L τ C (∏ p ∈ A,p) *
        zan B L τ C (n/(∏ p ∈ A,p))) *
        (zag B L τ C (∏ p ∈ D,p) *
          zan B L τ C ((n+1)/(∏ p ∈ D,p))) *
        w (∏ p ∈ A,p) (∏ p ∈ D,p):ℝ):ℂ) else 0
  have he (n:ℕ):H n*(zaD B L τ C w n:ℂ) =
      (1/(B:ℂ)) * ∑ A ∈ (zab B).powerset,
        ∑ D ∈ (zab B).powerset,F n A D:=by
    unfold zaD
    simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_natCast,Complex.ofReal_sum]
    rw [mul_left_comm,mul_sum]
    congr 1
    apply sum_congr rfl
    intro A _
    rw [mul_sum]
    apply sum_congr rfl
    intro D _
    dsimp only [F,zan]
    split_ifs <;> simp only [Complex.ofReal_mul,Complex.ofReal_zero,mul_zero]
  simp_rw [he]
  rw [← mul_sum]
  congr 1
  rw [sum_comm]
  unfold zcC
  apply sum_congr rfl
  intro A hA
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  have ha:0 < ∏ p ∈ A,p:=prod_pos (fun p hp =>
    (zak B p (mem_powerset.mp hA hp)).pos)
  exact zjW ha N H
    (fun m l => (((zag B L τ C (∏ p ∈ A,p) *
      zan B L τ C m) *
      (zag B L τ C (∏ p ∈ D,p)*zan B L τ C l) *
      w (∏ p ∈ A,p) (∏ p ∈ D,p):ℝ):ℂ))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zat (B:ℕ):ℕ:=
  (∏ p ∈ zab B,p)^2
theorem zdD (B:ℕ):0 < zat B:=by
  unfold zat
  exact pow_pos (prod_pos (fun p hp => (zak B p hp).pos)) _
instance (B:ℕ):NeZero (zat B):=
  ⟨(zdD B).ne'⟩
theorem zcW {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ zab B):(∏ p ∈ A,p) ∣ zat B:=by
  exact (prod_dvd_prod_of_subset A (zab B) id hA).trans (dvd_pow_self _ (by omega))
theorem zdC {B p:ℕ} {A:Finset ℕ}
    (hp:p ∈ zab B) (hA:A ⊆ zab B) :
    (∏ p ∈ A,p)*p ∣ zat B:=by
  unfold zat
  rw [pow_two]
  exact Nat.mul_dvd_mul (prod_dvd_prod_of_subset A (zab B) id hA)
    (dvd_prod_of_mem id hp)
theorem zdM {B n m:ℕ} {A:Finset ℕ}
    (h:n ≡ m [MOD zat B]) (hA:A ⊆ zab B)
    (ha:(∏ p ∈ A,p) ∣ n) (hb:(∏ p ∈ A,p) ∣ m) :
    zaI B (n/(∏ p ∈ A,p)) =
      zaI B (m/(∏ p ∈ A,p)):=by
  ext p
  simp only [zaI,mem_filter]
  constructor
  · rintro ⟨hp,hn⟩
    refine ⟨hp,(Nat.dvd_div_iff_mul_dvd hb).mpr ?_⟩
    exact (h.dvd_iff (zdC hp hA)).mp
      ((Nat.dvd_div_iff_mul_dvd ha).mp hn)
  · rintro ⟨hp,hm⟩
    refine ⟨hp,(Nat.dvd_div_iff_mul_dvd ha).mpr ?_⟩
    exact (h.dvd_iff (zdC hp hA)).mpr
      ((Nat.dvd_div_iff_mul_dvd hb).mp hm)
open Classical in
theorem zfb {B L n m:ℕ} (τ C:ℝ)
    (w:ℕ → ℕ → ℝ) (h:n ≡ m [MOD zat B]) :
    zaD B L τ C w n =
      zaD B L τ C w m:=by
  unfold zaD
  congr 1
  apply sum_congr rfl
  intro A hA
  apply sum_congr rfl
  intro D hD
  have hAP:=mem_powerset.mp hA
  have hDP:=mem_powerset.mp hD
  have ha:=h.dvd_iff (zcW hAP)
  have hd:=(h.add_right 1).dvd_iff (zcW hDP)
  by_cases hn:(∏ p ∈ A,p) ∣ n ∧ (∏ p ∈ D,p) ∣ n+1
  · have hm:=And.intro (ha.mp hn.1) (hd.mp hn.2)
    rw [if_pos hn,if_pos hm,
      zdM h hAP hn.1 hm.1,
      zdM (h.add_right 1) hDP hn.2 hm.2]
  · have hm : ¬ ((∏ p ∈ A,p) ∣ m ∧ (∏ p ∈ D,p) ∣ m+1):=
      fun hm => hn ⟨ha.mpr hm.1,hd.mpr hm.2⟩
    rw [if_neg hn,if_neg hm]
open Classical in
noncomputable def zbq (B L:ℕ) (τ C:ℝ) (w:ℕ → ℕ → ℝ)
    (a:ZMod (zat B)):ℝ:=
  zaD B L τ C w a.val
theorem zeq (B L n:ℕ) (τ C:ℝ) (w:ℕ → ℕ → ℝ) :
    zbq B L τ C w n=zaD B L τ C w n:=by
  unfold zbq
  rw [ZMod.val_natCast]
  exact zfb τ C w (Nat.mod_modEq _ _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ziF {d q:ℕ} [NeZero d] (hq:0 < q)
    (hd:d ∣ q) (F:ZMod d → ℝ) :
    (∑ n ∈ range q,F n)/(q:ℝ)=(∑ a:ZMod d,F a)/(d:ℝ):=by
  obtain ⟨k,hk⟩:=hd
  have he:q=k*d:=hk.trans (Nat.mul_comm _ _)
  have hd0:(d:ℝ) ≠ 0:=by exact_mod_cast (NeZero.ne d)
  have hk0:(k:ℝ) ≠ 0:=by
    have:k ≠ 0:=by intro h; simp [h] at he; omega
    exact_mod_cast this
  have hs:=zeg (fun a => (F a:ℂ)) k 0
  simp only [add_zero,sum_range_zero,add_zero] at hs
  have hs' : (∑ n ∈ range (k*d),F n)=(k:ℝ) * ∑ n ∈ range d,F n:=by
    exact_mod_cast hs
  have hf:=zbX (fun a => (F a:ℂ))
  have hf' : (∑ a:ZMod d,F a) = ∑ n ∈ range d,F n:=by exact_mod_cast hf
  rw [he,hs',hf',Nat.cast_mul]
  field_simp
theorem zev {d q:ℕ} [NeZero d] [NeZero q]
    (hd:d ∣ q) (F:ZMod d → ℝ) :
    (∑ a:ZMod q,F (a.val:ZMod d))/(q:ℝ) =
      (∑ a:ZMod d,F a)/(d:ℝ):=by
  have hs:=zbX (fun a:ZMod q => (F (a.val:ZMod d):ℂ))
  have hs' : (∑ a:ZMod q,F (a.val:ZMod d)) = ∑ n ∈ range q,F n:=by
    have hn (n:ℕ) (hn:n ∈ range q):(n:ZMod q).val=n:=
      ZMod.val_natCast_of_lt (mem_range.mp hn)
    have hr:(∑ n ∈ range q,F ((n:ZMod q).val:ZMod d)) =
        ∑ n ∈ range q,F n:=sum_congr rfl (fun n hn' => by rw [hn n hn'])
    exact (by exact_mod_cast hs:(∑ a:ZMod q,F (a.val:ZMod d)) =
      ∑ n ∈ range q,F ((n:ZMod q).val:ZMod d)).trans hr
  rw [hs']
  exact ziF (NeZero.pos q) hd F
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ziQ {P:Finset ℕ} {q n m:ℕ}
    (hP : ∀ p ∈ P,p ∣ q) (h:n ≡ m [MOD q]) :
    P.filter (fun p => p ∣ n)=P.filter (fun p => p ∣ m):=by
  ext p
  simp only [mem_filter]
  exact and_congr_right (fun hp => h.dvd_iff (hP p hp))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zaK (B L:ℕ) (τ C:ℝ)
    (w:ℕ → ℕ → ℝ) (k:ℕ):ℝ:=
  (∑ a:ZMod (zat B),
    (zaD B L τ C w a.val)^k)/(zat B:ℝ)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zcO {q:ℕ} [NeZero q] (f:ZMod q → ℝ) (k:ℕ) :
    Tendsto (fun N:ℕ => (∑ n ∈ range N,(f n)^k)/(N:ℝ))
      atTop (nhds ((∑ a:ZMod q,(f a)^k)/(q:ℝ))):=by
  have h:=ziE (fun a => (((f a)^k:ℝ):ℂ))
  have hr:=Complex.continuous_re.continuousAt.tendsto.comp h
  simpa only [Function.comp_def,zcw,zah,
    Complex.div_natCast_re,Complex.re_sum,Complex.ofReal_re] using hr
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zeO (B L:ℕ) (τ C:ℝ)
    (w:ℕ → ℕ → ℝ) (k:ℕ) :
    Tendsto (fun N:ℕ =>
      (∑ n ∈ range N,(zaD B L τ C w n)^k)/(N:ℝ))
      atTop (nhds (zaK B L τ C w k)):=by
  have h:=zcO (q:=zat B)
    (zbq B L τ C w) k
  have he:(fun N:ℕ => (∑ n ∈ range N,
      (zbq B L τ C w (n:ZMod (zat B)))^k)/(N:ℝ)) =
      (fun N:ℕ => (∑ n ∈ range N,
        (zaD B L τ C w n)^k)/(N:ℝ)):=by
    funext N
    congr 1
    apply sum_congr rfl
    intro n _
    rw [zeq B L n τ C w]
  rw [he] at h
  exact h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zbd:ContDiffBump (11/8:ℝ) where
  rIn:=1/8
  rOut:=1/4
  rIn_pos:=by norm_num
  rIn_lt_rOut:=by norm_num
theorem zbK (x:ℝ):0≤zbd x ∧ zbd x≤1:=
  ⟨zbd.nonneg,zbd.le_one⟩
theorem zcR {x:ℝ} (hx:x≤1 ∨ 2≤x):zbd x=0:=by
  apply zbd.zero_of_le_dist
  change (1/4:ℝ)≤dist x (11/8:ℝ)
  rw [Real.dist_eq]
  rcases hx with h | h
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith
theorem zcB {x:ℝ} (hx:zbd x ≠ 0):1 < x ∧ x < 2:=by
  constructor
  · by_contra h
    exact hx (zcR (Or.inl (le_of_not_gt h)))
  · by_contra h
    exact hx (zcR (Or.inr (le_of_not_gt h)))
noncomputable def zaG (B T a c:ℕ):ℝ:=
  zbd (Real.log c/B)*zbd ((a:ℝ)/((T:ℝ)*c))
open Classical in
theorem zdx {B T:ℕ} (hB:0 < B) (hT:0 < T)
    (a c:ℕ) (h:(a,c) ∉ zbt B T) :
    zaG B T a c=0:=by
  by_contra hn
  have hs:=mul_ne_zero_iff.mp hn
  obtain ⟨hcl,hcu⟩:=zcB hs.1
  obtain ⟨hal,hau⟩:=zcB hs.2
  have hc:0 < c:=by
    by_contra hc
    have hz:c=0:=by omega
    subst c
    norm_num at hcl
  have hc0:(0:ℝ) < c:=by exact_mod_cast hc
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hT0:(0:ℝ) < T:=by exact_mod_cast hT
  have hTC0:=mul_pos hT0 hc0
  apply h
  apply (zik hB).mpr
  have hcl' : (B:ℝ) < Real.log c:=by
    have hh:=(lt_div_iff₀ hB0).mp hcl
    simpa only [one_mul] using hh
  have hcu':=(div_lt_iff₀ hB0).mp hcu
  have hal':=(lt_div_iff₀ hTC0).mp hal
  have hau':=(div_lt_iff₀ hTC0).mp hau
  refine ⟨?_,?_,?_,?_⟩
  · exact (Real.exp_le_exp.mpr hcl'.le).trans_eq (Real.exp_log hc0)
  · exact (Real.exp_log hc0).symm.trans_le (Real.exp_le_exp.mpr hcu'.le)
  · exact_mod_cast (by simpa only [one_mul] using hal'.le:(T:ℝ)*c≤a)
  · have hh:(a:ℝ) < (2*T*c:ℕ):=by push_cast; nlinarith only [hau']
    exact_mod_cast hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zfi (q:ℕ) (hq:0 < q) :
    ∀ᶠ B:ℕ in atTop,(zat B).Coprime q:=by
  filter_upwards [zcV.eventually_ge_atTop q] with B hB
  unfold zat
  apply Nat.Coprime.pow_left
  apply Nat.Coprime.prod_left
  intro p hp
  apply (zak B p hp).coprime_iff_not_dvd.mpr
  intro hd
  have hpq:=Nat.le_of_dvd hq hd
  have hcut:zad B < p:=by exact_mod_cast (mem_filter.mp hp).2
  omega
theorem zep (B L:ℕ) (τ C:ℝ) (w:ℕ → ℕ → ℝ) :
    zah (fun a => (zbq B L τ C w a:ℂ)) =
      (zaK B L τ C w 1:ℂ):=by
  unfold zah zaK zbq
  simp only [pow_one,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zaq {q:ℕ} [NeZero q] (f:ZMod q → ℂ):ℝ:=
  (∑ a,‖f a‖ ^ 2)/(q:ℝ)
noncomputable def zaF {d q:ℕ} (f:ZMod d → ℂ) (a:ZMod q):ℂ:=
  f (a.val:ZMod d)
theorem zji {q:ℕ} [NeZero q] (f:ZMod q → ℂ) :
    0≤zaq f:=div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
theorem zes {d q:ℕ} [NeZero d] [NeZero q]
    (hd:d ∣ q) (f:ZMod d → ℂ) :
    zaq (zaF (q:=q) f)=zaq f:=
  zev hd (fun a => ‖f a‖ ^ 2)
theorem zet {q:ℕ} [NeZero q] (f g:ZMod q → ℂ) :
    ‖zah (fun a => f a*g a)‖ ^ 2≤zaq f*zaq g:=by
  have hn:=norm_sum_le (univ:Finset (ZMod q)) (fun a => f a*g a)
  simp only [norm_mul] at hn
  have hs:=sum_mul_sq_le_sq_mul_sq (univ:Finset (ZMod q))
    (fun a => ‖f a‖) (fun a => ‖g a‖)
  have hsq : ‖∑ a,f a*g a‖ ^ 2 ≤
      (∑ a,‖f a‖ ^ 2)*(∑ a,‖g a‖ ^ 2):=
    (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hs
  unfold zah zaq
  rw [norm_div,Complex.norm_natCast,div_pow,div_mul_div_comm]
  simpa only [pow_two] using div_le_div_of_nonneg_right hsq (sq_nonneg (q:ℝ))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zkj {ι:Type*} (s:Finset ι)
    (w:ι → ℝ) (g F:ι → ℂ) (hw : ∀ i ∈ s,0≤w i)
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
theorem ziz {ι:Type*} (s:Finset ι)
    (w:ι → ℝ) (g F:ι → ℂ) (hw : ∀ i ∈ s,0≤w i)
    (hg : ∀ i ∈ s,‖g i‖ ≤ 1) {N:ℝ} (hN:0≤N) :
    ‖(∑ i ∈ s,(w i:ℂ)*g i*F i)/(N:ℂ)‖ ^ 2 ≤
      ((∑ i ∈ s,w i)/N)*((∑ i ∈ s,w i * ‖F i‖ ^ 2)/N):=by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hN,
    div_pow,div_mul_div_comm,← pow_two]
  exact div_le_div_of_nonneg_right (zkj s w g F hw hg) (sq_nonneg N)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zba (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (D:Finset ℕ) (m:ℕ):ℝ:=
  u (∏ p ∈ D,p)*zag B L τ C (∏ p ∈ D,p) *
    zan B L τ C m
open Classical in
noncomputable def zbf (B L:ℕ) (τ C:ℝ) (v:ℕ → ℕ → ℝ)
    (J:ℕ → ℂ) (N:ℕ) (D:Finset ℕ) (m:ℕ):ℂ:=
  ∑ A ∈ (zab B).powerset,
    let a:=∏ p ∈ A,p
    let c:=∏ p ∈ D,p
    if a*m < N ∧ c ∣ a*m+1 then
      ((zag B L τ C a *
        zan B L τ C ((a*m+1)/c)*v a c:ℝ):ℂ)*J (a*m)
    else 0
noncomputable def zbD (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ)
    (g J:ℕ → ℂ) (N:ℕ):ℂ:=
  (∑ i ∈ (zab B).powerset ×ˢ range N,
    (zba B L τ C u i.1 i.2:ℂ)*star (g i.2) *
      zbf B L τ C v J N i.1 i.2)/(N:ℂ)
noncomputable def zbE (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ)
    (J:ℕ → ℂ) (N:ℕ):ℝ:=
  (∑ i ∈ (zab B).powerset ×ˢ range N,
    zba B L τ C u i.1 i.2 * ‖zbf B L τ C v J N i.1 i.2‖^2)/(N:ℝ)
theorem zdy (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (g J:ℕ → ℂ) (N:ℕ)
    (hg : ∀ A ∈ (zab B).powerset,∀ m:ℕ,g ((∏ p ∈ A,p)*m)=g m) :
    zcC B L τ C (fun a c => u c*v a c)
      (fun n => star (g n)*J n) N/(N:ℂ)=zbD B L τ C u v g J N:=by
  unfold zcC zbD
  congr 1
  rw [sum_product,sum_comm]
  apply sum_congr rfl
  intro D _
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  unfold zbf
  rw [mul_sum]
  apply sum_congr rfl
  intro A hA
  dsimp only
  by_cases h:(∏ p ∈ A,p)*m < N ∧ (∏ p ∈ D,p) ∣ (∏ p ∈ A,p)*m+1
  · rw [if_pos h,if_pos h,hg A hA m]
    unfold zba
    push_cast
    ring
  · simp only [if_neg h,mul_zero]
theorem zdh (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (hu : ∀ c,0≤u c) (D:Finset ℕ) (m:ℕ) :
    0≤zba B L τ C u D m:=
  mul_nonneg (mul_nonneg (hu _) (zbw B L τ C _))
    (zbj B L τ C _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zbs (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (T N:ℕ) (D:Finset ℕ) (m:ℕ):ℝ:=
  if T*(∏ p ∈ D,p)*m < N then zba B L τ C u D m else 0
noncomputable def zca (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ) (T N:ℕ):ℝ:=
  (∑ i ∈ (zab B).powerset ×ˢ range N,
    zbs B L τ C u T N i.1 i.2)/(N:ℝ)
theorem zdV (B L:ℕ) (τ C:ℝ)
    (v:ℕ → ℕ → ℝ) (J:ℕ → ℂ) (T N:ℕ)
    (hv : ∀ a c,v a c ≠ 0 → T*c≤a) (D:Finset ℕ) (m:ℕ)
    (hm : ¬ T*(∏ p ∈ D,p)*m < N):zbf B L τ C v J N D m=0:=by
  classical
  unfold zbf
  apply sum_eq_zero
  intro A _
  dsimp only
  split_ifs with h
  · have hz:v (∏ p ∈ A,p) (∏ p ∈ D,p)=0:=by
      by_contra hn
      have hle:=Nat.mul_le_mul_right m (hv _ _ hn)
      exact hm (hle.trans_lt h.1)
    simp only [hz,mul_zero,Complex.ofReal_zero,zero_mul]
  · rfl
theorem zeG (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (hu : ∀ c,0≤u c) (T N:ℕ) (D:Finset ℕ) (m:ℕ) :
    0≤zbs B L τ C u T N D m:=by
  unfold zbs
  split_ifs
  · exact zdh B L τ C u hu D m
  · rfl
theorem zhc (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (g J:ℕ → ℂ) (T N:ℕ)
    (hu : ∀ c,0≤u c) (hg : ∀ m,‖g m‖ ≤ 1)
    (hv : ∀ a c,v a c ≠ 0 → T*c≤a) :
    ‖zbD B L τ C u v g J N‖^2 ≤
      zca B L τ C u T N*zbE B L τ C u v J N:=by
  classical
  have hp (D:Finset ℕ) (m:ℕ) :
      (zbs B L τ C u T N D m:ℂ)*star (g m) *
        zbf B L τ C v J N D m =
      (zba B L τ C u D m:ℂ)*star (g m) *
        zbf B L τ C v J N D m:=by
    unfold zbs
    split_ifs with hm
    · rfl
    · rw [zdV B L τ C v J T N hv D m hm]
      simp
  have he (D:Finset ℕ) (m:ℕ) :
      zbs B L τ C u T N D m * ‖zbf B L τ C v J N D m‖^2 =
      zba B L τ C u D m * ‖zbf B L τ C v J N D m‖^2:=by
    unfold zbs
    split_ifs with hm
    · rfl
    · rw [zdV B L τ C v J T N hv D m hm]
      simp
  have h:=ziz (ι:=Finset ℕ × ℕ)
    ((zab B).powerset ×ˢ range N)
    (fun i => zbs B L τ C u T N i.1 i.2) (fun i => star (g i.2))
    (fun i => zbf B L τ C v J N i.1 i.2)
    (fun i _ => zeG B L τ C u hu T N i.1 i.2)
    (fun i _ => by simpa only [norm_star] using hg i.2) (N:=(N:ℝ)) (Nat.cast_nonneg N)
  simpa only [hp,he,zbD,zca,zbE,
    Complex.ofReal_natCast] using h
theorem zeL (T a c:ℕ)
    (h:zbd (((a:ℝ)/((T:ℝ)*c))) ≠ 0):T*c≤a:=by
  have hs:=(zcB h).1
  by_cases hc:T*c=0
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
theorem zjo {d q:ℕ} [NeZero d] [NeZero q] (hd:d ∣ q) :
    (∑ a:ZMod q,if d ∣ a.val then (1:ℝ) else 0)/(q:ℝ)=1/(d:ℝ):=by
  have h:=zev hd (fun a:ZMod d => if a=0 then (1:ℝ) else 0)
  simpa only [ZMod.natCast_eq_zero_iff,sum_ite_eq',mem_univ,ite_true] using h
open Classical in
theorem zjp (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    {q:ℕ} [NeZero q] (hdiv:(∏ p ∈ P,p) ∣ q) (b:ℕ → ℝ) :
    (∑ a:ZMod q,∏ p ∈ P,if p ∣ a.val then 1+b p else 1)/(q:ℝ) =
      ∏ p ∈ P,(1+b p/(p:ℝ)):=by
  simp_rw [zdR P hP b]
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
  rw [he,mul_div_assoc,zjo hd,prod_div_distrib,Nat.cast_prod]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zao (B n:ℕ):ℝ:=
  zaV B (zaI B n)
noncomputable def zbM (B:ℕ):ℝ:=
  zaf B^(1/2:ℝ)*zas (zab B) (1/2)
theorem zdE (B n:ℕ) :
    zao B n=zaf B^(1/2:ℝ) *
      ∏ p ∈ zab B,if p ∣ n then (1/2:ℝ) else 1:=by
  unfold zao zaV zaI
  rw [← prod_const,prod_filter]
theorem zfp (B:ℕ) :
    (∑ a:ZMod (zat B),zao B a.val) /
      (zat B:ℝ)=zbM B:=by
  have hd:(∏ p ∈ zab B,p) ∣ zat B:=by
    unfold zat
    exact dvd_pow_self _ (by norm_num:2 ≠ 0)
  have h:=zjp (zab B) (zak B) hd
    (fun _ => (-1/2:ℝ))
  simp only [show (1:ℝ) + -1/2=1/2 by norm_num] at h
  simp_rw [zdE]
  rw [← mul_sum,mul_div_assoc,h]
  unfold zbM zas
  congr 1
  apply prod_congr rfl
  intro p _
  ring
theorem zgw (B:ℕ) :
    (∑ D ∈ (zab B).powerset,
      zac B (∏ p ∈ D,p)/(∏ p ∈ D,(p:ℝ))) =
      zaw B * ∏ p ∈ zab B,(1+(1/2:ℝ)/p):=by
  rw [prod_one_add,mul_sum]
  apply sum_congr rfl
  intro D hD
  rw [zgu (mem_powerset.mp hD)]
  simp only [zaV,zaw,prod_div_distrib,prod_const,one_div]
  ring
theorem zgv {B:ℕ} (hB:1 < B) :
    (∑ D ∈ (zab B).powerset,
      zac B (∏ p ∈ D,p)/(∏ p ∈ D,(p:ℝ))) *
      zbM B≤B:=by
  rw [zgw,zbM]
  have he:(zaw B * ∏ p ∈ zab B,(1+(1/2:ℝ)/p)) *
      (zaf B^(1/2:ℝ)*zas (zab B) (1/2)) =
      (B:ℝ) * ∏ p ∈ zab B,(1 - ((1/2:ℝ)/p)^2):=by
    rw [mul_mul_mul_comm,zgr hB]
    unfold zas
    rw [← prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro p _
    ring
  rw [he]
  apply mul_le_of_le_one_right (Nat.cast_nonneg B)
  apply prod_le_one
  · intro p hp
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (zak B p hp).two_le
    have hp0:(0:ℝ) < p:=by linarith
    have hd:(1/2:ℝ)/p≤1:=(div_le_one hp0).mpr (by linarith)
    have hn:0≤(1/2:ℝ)/p:=by positivity
    nlinarith
  · intro p _
    exact sub_le_self _ (sq_nonneg _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem ziV {d:ℕ} (hd:0 < d) :
    Tendsto (fun N:ℕ => ((N/d+1:ℕ):ℝ)/(N:ℝ)) atTop (nhds (1/(d:ℝ))):=by
  have hd0:(0:ℝ) < d:=by exact_mod_cast hd
  have h:=(tendsto_nat_floor_mul_div_atTop (show 0≤1/(d:ℝ) by positivity)).comp
    tendsto_natCast_atTop_atTop
  have he:Tendsto (fun N:ℕ => ((N/d:ℕ):ℝ)/(N:ℝ)) atTop (nhds (1/(d:ℝ))):=by
    simpa only [Function.comp_def,one_div_mul_eq_div,Nat.floor_div_natCast,Nat.floor_natCast] using h
  have hh:=he.add (tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) 1)
  simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero] using hh
theorem zij {f:ℕ → ℝ} {μ:ℝ}
    (h:Tendsto (fun N => (∑ n ∈ range N,f n)/(N:ℝ)) atTop (nhds μ))
    {d:ℕ} (hd:0 < d) :
    Tendsto (fun N:ℕ => (∑ n ∈ range (N/d+1),f n)/(N:ℝ)) atTop (nhds (μ/(d:ℝ))):=by
  have he:Tendsto (fun N:ℕ => N/d+1) atTop atTop:=
    tendsto_atTop_mono (fun N => Nat.le_add_right (N/d) 1)
      (Nat.tendsto_div_const_atTop (ne_of_gt hd))
  have hm:=(h.comp he).mul (ziV hd)
  have hid (N:ℕ):((∑ n ∈ range (N/d+1),f n)/((N/d+1:ℕ):ℝ)) *
      (((N/d+1:ℕ):ℝ)/(N:ℝ))=(∑ n ∈ range (N/d+1),f n)/(N:ℝ):=by
    have hn:((N/d+1:ℕ):ℝ) ≠ 0:=by positivity
    field_simp
  simpa only [Function.comp_def,hid,mul_one_div] using hm
theorem zfr (B n:ℕ) :
    zao B (n:ZMod (zat B)).val =
      zao B n:=by
  unfold zao
  have hp (p:ℕ) (hp:p ∈ zab B):p ∣ zat B:=by
    simpa only [prod_singleton] using
      (zcW (singleton_subset_iff.mpr hp))
  rw [ZMod.val_natCast]
  congr 1
  exact ziQ hp (Nat.mod_modEq n (zat B))
theorem zfq (B:ℕ) :
    Tendsto (fun N:ℕ => (∑ n ∈ range N,zao B n)/(N:ℝ))
      atTop (nhds (zbM B)):=by
  have h:=zcO
    (fun a:ZMod (zat B) => zao B a.val) 1
  simpa only [pow_one,zfr,zfp] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zcA (B T N:ℕ):ℝ:=
  ∑ D ∈ (zab B).powerset,
    zac B (∏ p ∈ D,p) *
      ((∑ m ∈ range (N/(T*(∏ p ∈ D,p))+1),zao B m)/(N:ℝ))
theorem zcE (B n:ℕ):0≤zao B n:=by
  unfold zao zaV
  exact mul_nonneg (Real.rpow_nonneg (by unfold zaf; positivity) _) (by positivity)
theorem zdA (B L:ℕ) (τ C:ℝ) (n:ℕ) :
    zan B L τ C n≤zao B n:=by
  unfold zan zbi zao
  split_ifs
  · rfl
  · exact zcE B n
theorem zeI (B L:ℕ) (τ C:ℝ) {d:ℕ} (hd:0 < d) (N:ℕ) :
    (∑ m ∈ range N,if d*m < N then zan B L τ C m else 0) ≤
      ∑ m ∈ range (N/d+1),zao B m:=by
  classical
  have hs:(range N).filter (fun m => d*m < N) ⊆ range (N/d+1):=by
    intro m hm
    have hmul:m*d≤N:=by simpa only [mul_comm] using (mem_filter.mp hm).2.le
    have hdiv:=(Nat.le_div_iff_mul_le hd).mpr hmul
    exact mem_range.mpr (by omega)
  rw [← sum_filter]
  calc
    _ ≤ ∑ m ∈ (range N).filter (fun m => d*m < N),zao B m:=
      sum_le_sum (fun m _ => zdA B L τ C m)
    _ ≤ _:=sum_le_sum_of_subset_of_nonneg hs (fun m _ _ => zcE B m)
theorem zeF (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    {T:ℕ} (hT:0 < T) (N:ℕ) (hu : ∀ c,u c ∈ Set.Icc (0:ℝ) 1) :
    zca B L τ C u T N≤zcA B T N:=by
  classical
  unfold zca zcA
  rw [sum_product,sum_div]
  apply sum_le_sum
  intro D hD
  let c:=∏ p ∈ D,p
  have hcpos:0 < c:=prod_pos (fun p hp =>
    (zak B p (mem_powerset.mp hD hp)).pos)
  have hs:=zeI B L τ C (Nat.mul_pos hT hcpos) N
  have hc:u c*zag B L τ C c≤zac B c:=
    (mul_le_of_le_one_left (zbw B L τ C c) (hu c).2).trans
      (zeo B L τ C c)
  have he:(∑ m ∈ range N,zbs B L τ C u T N D m) =
      (u c*zag B L τ C c) *
        ∑ m ∈ range N,if T*c*m < N then zan B L τ C m else 0:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro m _
    unfold zbs zba
    dsimp only [c]
    split_ifs <;> simp only [mul_zero]
  rw [he,mul_div_assoc]
  apply mul_le_mul hc (div_le_div_of_nonneg_right hs (Nat.cast_nonneg N))
  · apply div_nonneg _ (Nat.cast_nonneg N)
    apply sum_nonneg
    intro m _
    split_ifs
    · exact zbj B L τ C _
    · rfl
  · exact zau B c
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem zeH (B:ℕ) {T:ℕ} (hT:0 < T) :
    Tendsto (zcA B T) atTop (nhds
      (((∑ D ∈ (zab B).powerset,
        zac B (∏ p ∈ D,p)/(∏ p ∈ D,(p:ℝ)))*zbM B)/(T:ℝ))):=by
  have hlim:Tendsto (zcA B T) atTop (nhds
      (∑ D ∈ (zab B).powerset,zac B (∏ p ∈ D,p) *
        (zbM B/((T*(∏ p ∈ D,p):ℕ):ℝ)))):=by
    apply tendsto_finsetSum
    intro D hD
    have hd:0 < ∏ p ∈ D,p:=prod_pos (fun p hp =>
      (zak B p (mem_powerset.mp hD hp)).pos)
    exact (zij (zfq B) (Nat.mul_pos hT hd)).const_mul _
  convert! hlim using 1
  congr 1
  rw [sum_mul,sum_div]
  apply sum_congr rfl
  intro D hD
  have hd:(∏ p ∈ D,(p:ℝ)) ≠ 0:=prod_ne_zero_iff.mpr (fun p hp => by
    exact_mod_cast (zak B p (mem_powerset.mp hD hp)).ne_zero)
  have ht:(T:ℝ) ≠ 0:=by exact_mod_cast (ne_of_gt hT)
  rw [Nat.cast_mul,Nat.cast_prod]
  field_simp
theorem zeE {B:ℕ} (hB:1 < B) (L:ℕ) (τ C:ℝ)
    (u:ℕ → ℝ) {T:ℕ} (hT:0 < T) (hu : ∀ c,u c ∈ Set.Icc (0:ℝ) 1) :
    ∀ᶠ N:ℕ in atTop,zca B L τ C u T N≤2*(B:ℝ)/(T:ℝ):=by
  have hBp:(0:ℝ) < B:=by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hTp:(0:ℝ) < T:=by exact_mod_cast hT
  have hb:=div_le_div_of_nonneg_right (zgv hB) hTp.le
  have hstrict:((∑ D ∈ (zab B).powerset,
      zac B (∏ p ∈ D,p)/(∏ p ∈ D,(p:ℝ)))*zbM B)/(T:ℝ) <
      2*(B:ℝ)/(T:ℝ):=by
    apply lt_of_le_of_lt hb
    rw [mul_div_assoc]
    have:=div_pos hBp hTp
    linarith
  filter_upwards [(zeH B hT).eventually (eventually_le_nhds hstrict)] with N hN
  exact (zeF B L τ C u hT N hu).trans hN
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
structure ResidueProfile where
  value:(q:ℕ+) → ZMod (q:ℕ) → ℂ
  compatible : ∀ (d q:ℕ+) (_:(d:ℕ) ∣ (q:ℕ)) (g:ZMod (d:ℕ) → ℂ),
    zah (fun a => value q a*zaF g a) =
      zah (fun a => value d a*g a)
  energy_bounded:BddAbove (Set.range fun q => zaq (value q))
theorem zeu {q:ℕ} [NeZero q] (f:ZMod q → ℂ) :
    (zah f).re=(∑ a,(f a).re)/(q:ℝ):=by
  have hq:(q:ℝ) ≠ 0:=by exact_mod_cast (NeZero.ne q)
  simp [zah,Complex.div_re,Complex.normSq]
  field_simp
theorem zjn {q:ℕ} [NeZero q] (f:ZMod q → ℂ) :
    (zah (fun a => f a*star (f a))).re=zaq f:=by
  rw [zeu]
  unfold zaq
  congr 1
  apply sum_congr rfl
  intro a _
  simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]
theorem zjj {q:ℕ} [NeZero q] (f g:ZMod q → ℂ) :
    zaq (fun a => f a - g a)=zaq f+zaq g -
      2*(zah (fun a => f a*star (g a))).re:=by
  have he (z w:ℂ) : ‖z-w‖^2 = ‖z‖^2 + ‖w‖^2 - 2*(z*star w).re:=by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
    ring
  simp only [zaq,zeu,he,sum_sub_distrib,sum_add_distrib]
  rw [← mul_sum]
  ring
namespace ResidueProfile
theorem refinement_energy (W:ResidueProfile) {d q:ℕ+} (hd:(d:ℕ) ∣ (q:ℕ)) :
    zaq (fun a => W.value q a - zaF (W.value d) a) =
      zaq (W.value q) - zaq (W.value d):=by
  rw [zjj,zes hd]
  have hc:=W.compatible d q hd (fun a => star (W.value d a))
  have he:zah (fun a:ZMod (q:ℕ) =>
      W.value q a*star (zaF (W.value d) a)) =
      zah (fun a => W.value d a*star (W.value d a)):=hc
  rw [he,zjn]
  ring
theorem exists_approximation (W:ResidueProfile) {ε:ℝ} (hε:0 < ε) :
    ∃ d:ℕ+,∀ q:ℕ+,(d:ℕ) ∣ (q:ℕ) →
      zaq (fun a => W.value q a - zaF (W.value d) a) < ε:=by
  have hn:(Set.range fun q => zaq (W.value q)).Nonempty:=
    Set.range_nonempty _
  obtain ⟨x,hx,hclose⟩:=exists_lt_of_lt_csSup hn
    (sub_lt_self (sSup (Set.range fun q => zaq (W.value q))) hε)
  obtain ⟨d,rfl⟩:=hx
  refine ⟨d,fun q hd => ?_⟩
  rw [W.refinement_energy hd]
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
noncomputable def mean (W:ResidueProfile):ℂ:=zah (W.value 1)
noncomputable def correlation (W:ResidueProfile) (q:ℕ+) (f:ZMod (q:ℕ) → ℂ):ℂ:=
  zah (fun a => W.value q a*f a)
theorem mean_eq (W:ResidueProfile) (q:ℕ+):zah (W.value q)=W.mean:=by
  have h:=W.compatible 1 q (one_dvd _) (fun _ => 1)
  simpa only [zaF,mul_one,mean] using h
theorem correlation_error (W:ResidueProfile) (d q:ℕ+) (f:ZMod (q:ℕ) → ℂ)
    (hcop:(d:ℕ).Coprime q) :
    W.correlation q f - W.mean*zah f =
      zah (fun a:ZMod ((d*q:ℕ+):ℕ) =>
        (W.value (d*q) a - zaF (W.value d) a)*zaF f a):=by
  have hc:=W.compatible q (d*q) (dvd_mul_left _ _) f
  have hi:=zjm hcop (W.value d) f
  have he (a:ZMod ((d:ℕ)*(q:ℕ))) :
      (ZMod.chineseRemainder hcop) a=((a.val:ZMod (d:ℕ)),(a.val:ZMod (q:ℕ))):=by
    calc
      _=(ZMod.chineseRemainder hcop) (a.val:ZMod ((d:ℕ)*(q:ℕ))):=
        congrArg _ (ZMod.natCast_zmod_val a).symm
      _ = _:=by simp only [map_natCast]; rfl
  simp only [he] at hi
  rw [W.mean_eq d] at hi
  change zah (fun a => W.value q a*f a) - W.mean*zah f = _
  rw [← hc,← hi]
  simp only [zah,zaF,sub_mul,sum_sub_distrib,sub_div,PNat.mul_coe]
  rfl
theorem preservation (W:ResidueProfile) (Q:ℕ → ℕ+)
    (f:(B:ℕ) → ZMod (Q B:ℕ) → ℂ)
    (hcop : ∀ d:ℕ+,∀ᶠ B:ℕ in atTop,(d:ℕ).Coprime (Q B))
    (hmoment : ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,zaq (f B)≤K) :
    Tendsto (fun B => W.correlation (Q B) (f B) - W.mean*zah (f B))
      atTop (nhds 0):=by
  obtain ⟨K,hK,hb⟩:=hmoment
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd⟩:=W.exists_approximation (div_pos (sq_pos_of_pos hε) hK)
  filter_upwards [hcop d,hb] with B hcopB hB
  rw [dist_zero_right,W.correlation_error d (Q B) (f B) hcopB]
  have hcs:=zet
    (fun a:ZMod ((d*Q B:ℕ+):ℕ) =>
      W.value (d*Q B) a - zaF (W.value d) a)
    (zaF (q:=((d*Q B:ℕ+):ℕ)) (f B))
  have hel:zaq (zaF (q:=((d*Q B:ℕ+):ℕ)) (f B)) =
      zaq (f B):=zes (d:=(Q B:ℕ))
        (q:=((d*Q B:ℕ+):ℕ)) (dvd_mul_left _ _) (f B)
  rw [hel] at hcs
  have he:=hd (d*Q B) (dvd_mul_right _ _)
  have hm:=mul_le_mul_of_nonneg_left hB
    (zji (fun a => W.value (d*Q B) a - zaF (W.value d) a))
  have hlt:=mul_lt_mul_of_pos_right he hK
  rw [div_mul_cancel₀ _ (ne_of_gt hK)] at hlt
  nlinarith [norm_nonneg (zah (fun a:ZMod ((d*Q B:ℕ+):ℕ) =>
    (W.value (d*Q B) a - zaF (W.value d) a)*zaF (f B) a))]
end ResidueProfile
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def zbn (B:ℕ):ℕ+:=
  ⟨zat B,zdD B⟩
noncomputable def zbl (B L:ℕ) (τ C:ℝ) (T:ℕ) :
    ZMod (zbn B:ℕ) → ℂ:=
  fun a => (zbq B L τ C (zaG B T) a:ℂ)
theorem zjB (B L:ℕ) (τ C:ℝ) (T:ℕ) :
    zaq (zbl B L τ C T) =
      zaK B L τ C (zaG B T) 2:=by
  unfold zaq zbl zaK
    zbq zbn
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl
theorem zjC (B L:ℕ) (τ C:ℝ) (T:ℕ) :
    zah (zbl B L τ C T) =
      (zaK B L τ C (zaG B T) 1:ℂ):=
  zep B L τ C (zaG B T)
def zbz:Prop:=
  (∃ d:ℝ,0 < d ∧ ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ →
      ∃ C₀:ℝ,0≤C₀ ∧ ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T:ℕ),C₀≤C →
        0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) →
        d≤zaK B L τ C (zaG B T) 1) ∧
  (∀ (L:ℕ) (τ C:ℝ),∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ T:ℕ,0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) →
        zaK B L τ C (zaG B T) 2≤K)
theorem zjF [hMom:Fact zbz]
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput)
    (W:ResidueProfile) (L:ℕ) (τ C:ℝ) (T:ℕ → ℕ)
    (hT : ∀ᶠ B:ℕ in atTop,0 < T B ∧ (T B:ℝ)≤Real.exp ((1/10:ℝ)*B)) :
    Tendsto (fun B => W.correlation (zbn B)
      (zbl B L τ C (T B)) - W.mean *
        (zaK B L τ C (zaG B (T B)) 1:ℂ))
      atTop (nhds 0):=by
  have hcop (d:ℕ+) : ∀ᶠ B:ℕ in atTop,
      (d:ℕ).Coprime (zbn B):=by
    filter_upwards [zfi d d.pos] with B hB
    exact hB.symm
  obtain ⟨K,hK,hb⟩:=hMom.out.2 L τ C
  have hm : ∀ᶠ B:ℕ in atTop,
      zaq (zbl B L τ C (T B))≤K:=by
    filter_upwards [hb,hT] with B hB hTB
    rw [zjB]
    exact hB (T B) hTB.1 hTB.2
  simpa only [zjC] using
    W.preservation zbn (fun B => zbl B L τ C (T B))
      hcop ⟨K,hK,hm⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def zaZ (H:ℕ → ℕ → ℂ) (N:ℕ)
    (q:ℕ+) (a:ZMod (q:ℕ)):ℂ:=
  (q:ℕ)*((∑ n ∈ range N,if (n:ZMod (q:ℕ))=a then H N n else 0)/(N:ℂ))
noncomputable def zbP (H:ℕ → ℕ → ℂ) (N:ℕ)
    {q:ℕ} (f:ZMod q → ℂ):ℂ:=
  (∑ n ∈ range N,H N n*f (n:ZMod q))/(N:ℂ)
theorem zgT (H:ℕ → ℕ → ℂ) (N:ℕ)
    (q:ℕ+) (f:ZMod (q:ℕ) → ℂ) :
    zah (fun a => zaZ H N q a*f a) =
      zbP H N f:=by
  classical
  have hq:((q:ℕ):ℂ) ≠ 0:=by exact_mod_cast q.ne_zero
  have hs:(∑ a:ZMod (q:ℕ),
      (∑ n ∈ range N,if (n:ZMod (q:ℕ))=a then H N n else 0)*f a) =
      ∑ n ∈ range N,H N n*f (n:ZMod (q:ℕ)):=by
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    simp only [ite_mul,zero_mul]
    simp
  unfold zah zaZ zbP
  have hf (a:ZMod (q:ℕ)) :
      (((q:ℕ):ℂ)*((∑ n ∈ range N,
        if (n:ZMod (q:ℕ))=a then H N n else 0)/(N:ℂ)))*f a =
      (((q:ℕ):ℂ)/N)*((∑ n ∈ range N,
        if (n:ZMod (q:ℕ))=a then H N n else 0)*f a):=by ring
  simp_rw [hf]
  rw [← mul_sum,hs]
  field_simp
theorem zgR (H:ℕ → ℕ → ℂ) {C:ℝ}
    (hC:0≤C) (hH : ∀ N n,‖H N n‖ ≤ C) (N:ℕ) (q:ℕ+)
    (a:ZMod (q:ℕ)) : ‖zaZ H N q a‖ ≤ (q:ℕ)*C:=by
  classical
  have hs : ‖∑ n ∈ range N,if (n:ZMod (q:ℕ))=a then H N n else 0‖ ≤ (N:ℝ)*C:=by
    have h:=norm_sum_le_of_le (range N) (fun n _ => show
        ‖if (n:ZMod (q:ℕ))=a then H N n else 0‖ ≤ C from by
      split_ifs
      · exact hH N n
      · simpa using hC)
    simpa using h
  by_cases hN:N=0
  · simp [zaZ,hN,mul_nonneg (Nat.cast_nonneg _) hC]
  have hNpos:(0:ℝ) < N:=by exact_mod_cast (Nat.pos_of_ne_zero hN)
  unfold zaZ
  rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hNpos).mpr (by simpa only [mul_comm] using hs)) (Nat.cast_nonneg _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zgQ (H:ℕ → ℕ → ℂ) {C:ℝ}
    (hH : ∀ N n,‖H N n‖ ≤ C) (N:ℕ) (q:ℕ+) (a:ZMod (q:ℕ)) :
    ‖zaZ H N q a‖ ≤
      (q:ℕ)*C*((∑ n ∈ range N,
        if (n:ZMod (q:ℕ))=a then (1:ℝ) else 0)/(N:ℝ)):=by
  classical
  have hs:=norm_sum_le_of_le (range N) (fun n _ => show
      ‖if (n:ZMod (q:ℕ))=a then H N n else 0‖ ≤
        C*(if (n:ZMod (q:ℕ))=a then 1 else 0) from by
    split_ifs <;> simp_all)
  rw [← mul_sum] at hs
  unfold zaZ
  rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  calc
    _≤(q:ℕ)*((C * ∑ n ∈ range N,
      if (n:ZMod (q:ℕ))=a then (1:ℝ) else 0)/(N:ℝ)):=by
      gcongr
    _ = _:=by ring
theorem zjg (H:ℕ → ℕ → ℂ) {C:ℝ}
    (hH : ∀ N n,‖H N n‖ ≤ C) {s:ℕ → ℕ} (hs:StrictMono s)
    {q:ℕ+} {a:ZMod (q:ℕ)} {z:ℂ}
    (hz:Tendsto (fun N => zaZ H (s N) q a) atTop (nhds z)) :
    ‖z‖ ≤ C:=by
  classical
  have hcnt:=zcO
    (fun b:ZMod (q:ℕ) => if b=a then (1:ℝ) else 0) 1
  simp only [pow_one,sum_ite_eq',mem_univ,ite_true] at hcnt
  have hlim:Tendsto (fun N => ((q:ℕ):ℝ)*C *
      ((∑ n ∈ range (s N),if (n:ZMod (q:ℕ))=a then (1:ℝ) else 0)/(s N:ℝ)))
      atTop (nhds (((q:ℕ):ℝ)*C*(1/((q:ℕ):ℝ)))):=
    tendsto_const_nhds.mul (hcnt.comp hs.tendsto_atTop)
  have hle:=le_of_tendsto_of_tendsto' hz.norm hlim
    (fun N => zgQ H hH (s N) q a)
  have hq:((q:ℕ):ℝ) ≠ 0:=by exact_mod_cast q.ne_zero
  convert! hle using 1; field_simp
theorem zds (H:ℕ → ℕ → ℂ) (s:ℕ → ℕ)
    (V:(q:ℕ+) → ZMod (q:ℕ) → ℂ)
    (hV : ∀ q a,Tendsto (fun N => zaZ H (s N) q a) atTop (nhds (V q a)))
    (q:ℕ+) (f:ZMod (q:ℕ) → ℂ) :
    Tendsto (fun N => zbP H (s N) f) atTop
      (nhds (zah (fun a => V q a*f a))):=by
  have h:=(tendsto_finsetSum univ (fun a _ => (hV q a).mul_const (f a))).div_const
    (((q:ℕ):ℂ))
  change Tendsto (fun N => zah (fun a => zaZ H (s N) q a*f a))
    atTop (nhds (zah (fun a => V q a*f a))) at h
  simpa only [zgT] using h
theorem zjl {d q:ℕ} [NeZero d] [NeZero q] (hd:d ∣ q)
    (f:ZMod d → ℂ) (n:ℕ):zaF (q:=q) f (n:ZMod q)=f (n:ZMod d):=by
  unfold zaF
  congr 1
  rw [ZMod.val_natCast,ZMod.natCast_eq_natCast_iff',Nat.mod_mod_of_dvd n hd]
theorem zjh (H:ℕ → ℕ → ℂ) (s:ℕ → ℕ)
    (V:(q:ℕ+) → ZMod (q:ℕ) → ℂ)
    (hV : ∀ q a,Tendsto (fun N => zaZ H (s N) q a) atTop (nhds (V q a)))
    (d q:ℕ+) (hd:(d:ℕ) ∣ (q:ℕ)) (f:ZMod (d:ℕ) → ℂ) :
    zah (fun a => V q a*zaF f a)=zah (fun a => V d a*f a):=by
  have hq:=zds H s V hV q (zaF f)
  have hd':=zds H s V hV d f
  have he (N:ℕ):zbP H (s N) (zaF (q:=(q:ℕ)) f) =
      zbP H (s N) f:=by
    unfold zbP
    simp only [zjl hd]
  simp only [he] at hq
  exact tendsto_nhds_unique hq hd'
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zeN {β:ℂ} (hβ:β ≠ 0) {d:ℝ} (hd:0 < d)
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
theorem zjD [hMom:Fact zbz]
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput)
    (W:ResidueProfile) (hW:W.mean ≠ 0) :
    ∃ d:ℝ,0 < d ∧ ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ →
      ∃ C₀:ℝ,0≤C₀ ∧ ∀ C:ℝ,C₀≤C → ∀ T:ℕ → ℕ,
        (∀ᶠ B:ℕ in atTop,0 < T B ∧ (T B:ℝ)≤Real.exp ((1/10:ℝ)*B)) →
        ∀ᶠ B:ℕ in atTop,d * ‖W.mean‖ ≤
          ‖W.correlation (zbn B) (zbl B L τ C (T B))‖:=by
  obtain ⟨d,hd,hl⟩:=hMom.out.1
  refine ⟨d/2,half_pos hd,?_⟩
  intro L τ hL hτ
  obtain ⟨C₀,hC₀,hb⟩:=hl L τ hL hτ
  refine ⟨C₀,hC₀,?_⟩
  intro C hC T hT
  apply zeN hW hd
    (fun B => W.correlation (zbn B) (zbl B L τ C (T B)))
    (fun B => zaK B L τ C (zaG B (T B)) 1)
  · filter_upwards [hb,hT] with B hB hTB
    exact hB C (T B) hC hTB.1 hTB.2
  · exact zjF hFord hM W L τ C T hT
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def primeBin (x:ℝ) (J k:ℕ):Finset ℕ:=by
  classical
  exact (Finset.Ioc ⌊x^((k:ℝ)/J)⌋₊ ⌊x^(((k:ℝ)+1)/J)⌋₊).filter Nat.Prime
def binCount (E:Finset ℕ) (n:ℕ):ℕ:=∑ p ∈ E,n.factorization p
theorem zfw (E:Finset ℕ) {m n:ℕ} (hm:m ≠ 0) (hn:n ≠ 0) :
    binCount E (m*n)=binCount E m+binCount E n:=by
  simp [binCount,Nat.factorization_mul hm hn,Finset.sum_add_distrib]
theorem zfv (E:Finset ℕ) (n:ℕ)
    (h : ∀ p ∈ E,¬p ∣ n):binCount E n=0:=by
  exact Finset.sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd (h p hp)
section Labels
variable {ι R:Type*} [Fintype ι] [CommMonoidWithZero R]
noncomputable def binLabel (E:ι → Finset ℕ) (z:ι → R):ArithmeticFunction R:=
  ⟨fun n => if n=0 then 0 else ∏ i,z i^binCount (E i) n,by simp⟩
theorem zcr {n:ℕ} (hn:n ≠ 0) (E:ι → Finset ℕ) (z:ι → R) :
    binLabel E z n = ∏ i,z i^binCount (E i) n:=by simp [binLabel,hn]
theorem zfB (E:ι → Finset ℕ) (z:ι → R) (m n:ℕ) :
    binLabel E z (m*n)=binLabel E z m*binLabel E z n:=by
  by_cases hm:m=0
  · simp [hm]
  by_cases hn:n=0
  · simp [hn]
  simp only [zcr (mul_ne_zero hm hn),zcr hm,
    zcr hn,zfw _ hm hn,pow_add,Finset.prod_mul_distrib]
theorem zfz (E:ι → Finset ℕ) (z:ι → R)
    {u:ℕ} (hu:u ≠ 0) (h : ∀ i p,p ∈ E i → ¬p ∣ u) :
    binLabel E z u=1:=by
  simp only [zcr hu]
  apply Finset.prod_eq_one
  intro i _
  rw [zfv _ _ (h i),pow_zero]
theorem zfC (E:ι → Finset ℕ) (z:ι → R)
    {u:ℕ} (hu:u ≠ 0) (h : ∀ i p,p ∈ E i → ¬p ∣ u) (n:ℕ) :
    binLabel E z (u*n)=binLabel E z n:=by
  rw [zfB,zfz E z hu h,one_mul]
end Labels
section Bounds
variable {ι:Type*} [Fintype ι] (E:ι → Finset ℕ)
theorem ziu (z:ι → ℂ) (hz : ∀ i,‖z i‖ = 1)
    {n:ℕ} (hn:n ≠ 0) : ‖binLabel E z n‖ = 1:=by
  simp [zcr hn,norm_prod,norm_pow,hz]
theorem zcN (z:ι → ℂ) (hz : ∀ i,‖z i‖ = 1) (n:ℕ) :
    ‖binLabel E z n‖ ≤ 1:=by
  by_cases hn:n=0
  · simp [hn]
  exact (ziu E z hz hn).le
theorem zdm (z:ι → ℂ) (hz : ∀ i,‖z i‖ = 1)
    (μ:ℂ) (hμ : ‖μ‖ ≤ 1) (n:ℕ) : ‖binLabel E z n - μ‖ ≤ 2:=by
  calc
    _ ≤ ‖binLabel E z n‖ + ‖μ‖:=norm_sub_le _ _
    _≤1+1:=add_le_add (zcN E z hz n) hμ
    _=2:=by norm_num
end Bounds
theorem ziL {ι:Type*} (J:ℕ) (hJ:0 < J)
    (k:ι → ℕ) (hk : ∀ i,1≤k i) {u:ℕ} (hu:u ≠ 0) :
    ∀ᶠ x:ℝ in Filter.atTop,∀ i p,p ∈ primeBin x J (k i) → ¬p ∣ u:=by
  have hJreal:(0:ℝ) < J:=by exact_mod_cast hJ
  have hlarge:=(tendsto_rpow_atTop (div_pos zero_lt_one hJreal)).eventually
    (Filter.eventually_ge_atTop (u:ℝ))
  filter_upwards [hlarge,Filter.eventually_ge_atTop (1:ℝ)] with x hx hxone
  intro i p hp hpdiv
  have hplower:x^((k i:ℝ)/J) < (p:ℝ):=
    Nat.lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hexp:(1:ℝ)/J≤(k i:ℝ)/J:=
    div_le_div_of_nonneg_right (by exact_mod_cast hk i) hJreal.le
  have hpower:=Real.rpow_le_rpow_of_exponent_le hxone hexp
  have hpupper:(p:ℝ)≤u:=by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hu) hpdiv
  linarith
theorem zfA {ι R:Type*} [Fintype ι] [CommMonoidWithZero R]
    (J:ℕ) (hJ:0 < J) (k:ι → ℕ) (hk : ∀ i,1≤k i)
    (z:ι → R) {u:ℕ} (hu:u ≠ 0) :
    ∀ᶠ x:ℝ in Filter.atTop,∀ n:ℕ,
      binLabel (fun i => primeBin x J (k i)) z (u*n) =
        binLabel (fun i => primeBin x J (k i)) z n:=by
  filter_upwards [ziL J hJ k hk hu] with x hx n
  exact zfC _ z hu hx n
section Interpolation
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
end Interpolation
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zdH {ι:Type*} [Fintype ι]
    (J:ℕ) (hJ:0 < J) (k:ι → ℕ) (hk : ∀ i,1≤k i)
    (z:ι → ℂ) (B:ℕ) :
    ∀ᶠ x:ℝ in atTop,∀ A ∈ (zab B).powerset,∀ m:ℕ,
      binLabel (fun i => primeBin x J (k i)) z ((∏ p ∈ A,p)*m) =
        binLabel (fun i => primeBin x J (k i)) z m:=by
  apply (eventually_all_finset (zab B).powerset).mpr
  intro A hA
  have ha:0 < ∏ p ∈ A,p:=prod_pos (fun p hp =>
    (zak B p (mem_powerset.mp hA hp)).pos)
  exact zfA J hJ k hk z (ne_of_gt ha)
theorem zfx {ι:Type*} [Fintype ι]
    (J:ℕ) (hJ:0 < J) (k:ι → ℕ) (hk : ∀ i,1≤k i) (z:ι → ℂ)
    (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ) (H:ℕ → ℕ → ℂ) :
    ∀ᶠ N:ℕ in atTop,
      (∑ n ∈ range N,(star (binLabel (fun i => primeBin (N:ℝ) J (k i)) z n)*H N n) *
        (zaD B L τ C (fun a c => u c*v a c) n:ℂ))/(N:ℂ) =
      (1/(B:ℂ))*zbD B L τ C u v
        (binLabel (fun i => primeBin (N:ℝ) J (k i)) z) (H N) N:=by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (zdH J hJ k hk z B)] with N hN
  rw [zdz]
  have h:=zdy B L τ C u v
    (binLabel (fun i => primeBin (N:ℝ) J (k i)) z) (H N) N hN
  rw [mul_div_assoc,h]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
noncomputable def zaH (B L:ℕ) (τ C:ℝ) (v:ℕ → ℕ → ℝ)
    (J:ℕ → ℂ) (N:ℕ) (D:Finset ℕ) (m:ℕ) (A:Finset ℕ):ℂ:=
  let a:=∏ p ∈ A,p
  let c:=∏ p ∈ D,p
  if a*m < N ∧ c ∣ a*m+1 then
    ((zag B L τ C a *
      zan B L τ C ((a*m+1)/c)*v a c:ℝ):ℂ)*J (a*m)
  else 0
noncomputable def zch (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (J:ℕ → ℂ) (N:ℕ):ℝ:=
  (∑ i ∈ (zab B).powerset ×ˢ range N,
    zba B L τ C u i.1 i.2 *
      ∑ A ∈ (zab B).powerset,‖zaH B L τ C v J N i.1 i.2 A‖^2)/(N:ℝ)
noncomputable def zci (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (φ:ℕ → ℝ) (N:ℕ):ℝ:=
  (zbD B L τ C u v (fun _ => 1) (fun n => (φ n:ℂ)) N).re
theorem zhd (B L:ℕ) (τ C:ℝ) (v:ℕ → ℕ → ℝ)
    (J:ℕ → ℂ) (φ:ℕ → ℝ) (N:ℕ) (Q:ℝ)
    (hv : ∀ a c,v a c ∈ Set.Icc (0:ℝ) 1)
    (hJ : ∀ n,‖J n‖^2≤4*φ n)
    (hcap : ∀ a m,zag B L τ C a*zan B L τ C m≤Q)
    (D:Finset ℕ) (m:ℕ) (A:Finset ℕ) :
    ‖zaH B L τ C v J N D m A‖^2 ≤
      4*Q*(zaH B L τ C v (fun n => (φ n:ℂ)) N D m A).re:=by
  classical
  unfold zaH
  dsimp only
  split_ifs with h
  · let a:=∏ p ∈ A,p
    let c:=∏ p ∈ D,p
    let x:=zag B L τ C a*zan B L τ C ((a*m+1)/c)
    have hx:0≤x:=mul_nonneg (zbw B L τ C _)
      (zbj B L τ C _)
    have hv0:=(hv a c).1
    have hv1:=(hv a c).2
    have hcoef:x*v a c≤Q:=(mul_le_of_le_one_right hx hv1).trans (hcap a ((a*m+1)/c))
    have hz:0≤x*v a c:=mul_nonneg hx hv0
    have hsq:(x*v a c)^2≤Q*(x*v a c):=by nlinarith
    have hh:=mul_le_mul hsq (hJ (a*m)) (sq_nonneg _) (mul_nonneg (le_trans hz hcoef) hz)
    change ‖((x*v a c:ℝ):ℂ)*J (a*m)‖^2 ≤
      4*Q*(((x*v a c:ℝ):ℂ)*(φ (a*m):ℂ)).re
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    nlinarith
  · simp
theorem zhf (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (J:ℕ → ℂ) (φ:ℕ → ℝ) (N:ℕ) (Q:ℝ)
    (hu : ∀ c,0≤u c) (hv : ∀ a c,v a c ∈ Set.Icc (0:ℝ) 1)
    (hJ : ∀ n,‖J n‖^2≤4*φ n)
    (hcap : ∀ a m,zag B L τ C a*zan B L τ C m≤Q) :
    zch B L τ C u v J N≤4*Q*zci B L τ C u v φ N:=by
  classical
  have hp (D:Finset ℕ) (m:ℕ) :
      ∑ A ∈ (zab B).powerset,‖zaH B L τ C v J N D m A‖^2 ≤
        4*Q*(zbf B L τ C v (fun n => (φ n:ℂ)) N D m).re:=by
    unfold zbf
    rw [Complex.re_sum,mul_sum]
    exact sum_le_sum fun A _ => zhd B L τ C v J φ N Q hv hJ hcap D m A
  unfold zch zci zbD
  simp only [star_one,mul_one]
  simp only [Complex.div_natCast_re,Complex.re_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have h:=mul_le_mul_of_nonneg_left (hp i.1 i.2) (zdh B L τ C u hu i.1 i.2)
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zhj {B:ℕ} (hB:0 < B) (L:ℕ) (τ C:ℝ)
    (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ) (φ:ℕ → ℝ) (N:ℕ) :
    zci B L τ C u v φ N=(B:ℝ) *
      ((∑ n ∈ range N,φ n*zaD B L τ C (fun a c => u c*v a c) n) /
        (N:ℝ)):=by
  have he:=zdz B L τ C (fun a c => u c*v a c)
    (fun n => (φ n:ℂ)) N
  have hf:=zdy B L τ C u v (fun _ => 1) (fun n => (φ n:ℂ)) N
    (fun _ _ _ => rfl)
  simp only [star_one,one_mul] at hf
  have hz:(∑ n ∈ range N,(φ n:ℂ) *
      (zaD B L τ C (fun a c => u c*v a c) n:ℂ))/(N:ℂ) =
      (1/(B:ℂ))*zbD B L τ C u v (fun _ => 1) (fun n => (φ n:ℂ)) N:=by
    rw [he,mul_div_assoc,hf]
  have hr:=congrArg Complex.re hz
  simp only [Complex.div_natCast_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_mul,sub_zero,Complex.one_re,Complex.one_im,zero_div,Complex.div_natCast_im] at hr
  change _=(1/(B:ℝ))*zci B L τ C u v φ N at hr
  have hB0:(B:ℝ) ≠ 0:=by exact_mod_cast (ne_of_gt hB)
  have hh:=congrArg (fun x:ℝ => (B:ℝ)*x) hr
  have hc:(B:ℝ)*(1/(B:ℝ)*zci B L τ C u v φ N) =
      zci B L τ C u v φ N:=by field_simp
  rw [hc] at hh
  exact hh.symm
theorem zeY (B L:ℕ) (τ C:ℝ) (w:ℕ → ℕ → ℝ) :
    (zaK B L τ C w 1)^2≤zaK B L τ C w 2:=by
  have h:=zet
    (fun a => (zbq B L τ C w a:ℂ)) (fun _ => 1)
  have hc:zaq (fun _:ZMod (zat B) => (1:ℂ))=1:=by
    simp [zaq,NeZero.ne (zat B)]
  have he:zaq (fun a => (zbq B L τ C w a:ℂ)) =
      zaK B L τ C w 2:=by
    unfold zaq zbq zaK
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simpa only [mul_one,hc,he,zep,Complex.norm_real,
    Real.norm_eq_abs,sq_abs] using h
theorem zjE [hMom:Fact zbz]
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) (L:ℕ) (τ C:ℝ) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,
      0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) →
      zaK B L τ C (zaG B T) 1≤K:=by
  obtain ⟨K,hK,hb⟩:=hMom.out.2 L τ C
  refine ⟨K+1,by linarith,?_⟩
  filter_upwards [hb] with B hB
  intro T hT hTs
  have hsq:=zeY B L τ C (zaG B T)
  have h:=hB T hT hTs
  nlinarith [sq_nonneg K]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem zje {τ ε:ℝ} (hτ:0 ≤ τ) (hε:0 < ε) :
    ∀ᶠ B:ℕ in atTop,
      zaf B^zar τ≤(B:ℝ)^zar τ ∧
      Real.log (zad B)*zaf B^zar τ ≤
        (B:ℝ)^(zar τ+ε):=by
  have hh:0≤zar τ:=by
    have h:=zeC hτ
    have hz:zar 0=zcp:=by simp [zar]
    rw [hz] at h
    exact zkh.le.trans h
  have hlim:Tendsto (fun B:ℕ => 1000*(Real.log B/(B:ℝ)^ε)) atTop (𝓝 0):=by
    simpa only [mul_zero,Function.comp_def] using
      (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop |>.const_mul 1000
  have hloglarge : ∀ᶠ B:ℕ in atTop,1≤Real.log (zad B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp zcV)).eventually_ge_atTop 1
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    hloglarge,eventually_gt_atTop 1] with B hsmall hlog hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hR0:=(zcd hB).le
  have hr:zaf B=(B:ℝ)/Real.log (zad B):=by
    simp [zaf,zad,Nat.cast_pow,Real.log_pow]
  have hRB:zaf B≤B:=by
    rw [hr]
    exact div_le_self hB0.le hlog
  have hpow:=Real.rpow_le_rpow hR0 hRB hh
  refine ⟨hpow,?_⟩
  have hlogsmall:Real.log (zad B)≤(B:ℝ)^ε:=by
    have h:=(div_le_one (Real.rpow_pos_of_pos hB0 ε)).mp
      (show (1000*Real.log B)/(B:ℝ)^ε≤1 by simpa only [mul_div_assoc] using hsmall)
    simpa only [zad,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] using h
  calc
    _≤(B:ℝ)^ε*(B:ℝ)^zar τ:=
      mul_le_mul hlogsmall hpow (Real.rpow_nonneg hR0 _) (by positivity)
    _ = _:=by rw [← Real.rpow_add hB0]; congr 1; ring
theorem zjf {L:ℕ} (hL:1≤L) {τ ε:ℝ}
    (hτ:0 ≤ τ) (hε:0 < ε) :
    ∀ᶠ B:ℕ in atTop,∀ C:ℝ,
      (∀ S:Finset ℕ,zbi B L τ C S≤(B:ℝ)^(zar τ+ε)) ∧
      (∀ n:ℕ,zag B L τ C n≤(B:ℝ)^(zar τ+ε)):=by
  filter_upwards [zje hτ hε,eventually_gt_atTop 1] with B hcap hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  intro C
  constructor
  · intro S
    unfold zbi
    split_ifs with hreg
    · have hbase:=zer hB (hreg.total_lower hL)
      have he:(B:ℝ)^zar τ≤(B:ℝ)^(zar τ+ε):=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega:1≤B)) (by linarith)
      exact hbase.trans (hcap.1.trans he)
    · positivity
  · intro n
    unfold zag
    split_ifs with hreg
    · by_cases hn:n=0
      · subst n
        simp [zac,zbr,zbI]
        positivity
      · calc
          _≤Real.log (zad B)*zaV B (zaI B n):=
            zgt hn
          _≤Real.log (zad B)*zaf B^zar τ:=
            mul_le_mul_of_nonneg_left (zer hB (hreg.total_lower hL))
              (Real.log_natCast_nonneg _)
          _ ≤ _:=hcap.2
    · positivity
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
noncomputable def zae (B:ℕ):ℕ:=⌊(B:ℝ)^(8/25:ℝ)⌋₊
theorem zcS : ∀ᶠ B:ℕ in atTop,
    0 < zae B ∧
      (B:ℝ)^(8/25:ℝ)/2≤zae B ∧
      (zae B:ℝ)≤(B:ℝ)^(8/25:ℝ):=by
  have hp:=(tendsto_rpow_atTop (by norm_num:(0:ℝ) < 8/25)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [hp.eventually_ge_atTop 2] with B hB
  change 2≤(B:ℝ)^(8/25:ℝ) at hB
  have hl:=Nat.lt_floor_add_one ((B:ℝ)^(8/25:ℝ))
  have hpos:0 < zae B:=by
    apply Nat.floor_pos.mpr
    linarith
  exact ⟨hpos,by dsimp [zae]; linarith,
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩
theorem zcD : ∀ᶠ B:ℕ in atTop,
    0 < zae B ∧
      (zae B:ℝ)≤Real.exp ((1/10:ℝ)*B):=by
  have hlim:=((isLittleO_rpow_exp_pos_mul_atTop (8/25:ℝ)
    (by norm_num:(0:ℝ) < 1/10)).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  filter_upwards [zcS,
    hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1))] with B hB he
  refine ⟨hB.1,hB.2.2.trans ?_⟩
  exact (div_le_one (Real.exp_pos _)).mp he
theorem ziJ {r:ℝ} (hr:r < 8/25) :
    Tendsto (fun B:ℕ => (B:ℝ)^r/zae B) atTop (nhds 0):=by
  have hp:=(zei hr).comp tendsto_natCast_atTop_atTop
  have hu : ∀ᶠ B:ℕ in atTop,
      (B:ℝ)^r/zae B≤2*((B:ℝ)^r/(B:ℝ)^(8/25:ℝ)):=by
    filter_upwards [zcS,eventually_gt_atTop 0] with B hB hB0
    have hpow:0 < (B:ℝ)^(8/25:ℝ):=Real.rpow_pos_of_pos (by exact_mod_cast hB0) _
    have hT:(0:ℝ) < zae B:=by exact_mod_cast hB.1
    apply (div_le_iff₀ hT).mpr
    have hnon:=Real.rpow_nonneg (Nat.cast_nonneg B) r
    calc
      _=2*((B:ℝ)^r/(B:ℝ)^(8/25:ℝ))*((B:ℝ)^(8/25:ℝ)/2):=by
        field_simp
      _ ≤ _:=mul_le_mul_of_nonneg_left hB.2.1 (by positivity)
  apply squeeze_zero' (Eventually.of_forall fun B => div_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)) hu
  simpa using hp.const_mul 2
theorem zjd {L:ℕ} (hL:1≤L) {τ:ℝ}
    (hτ:0 ≤ τ) (hτsmall:τ≤zby) :
    ∃ Q:ℕ → ℝ,
      Tendsto (fun B => Q B/zae B) atTop (nhds 0) ∧
      ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (a:ℕ) (S:Finset ℕ),
        zag B L τ C a*zbi B L τ C S≤Q B:=by
  let ε:ℝ:=((8/25:ℝ) - 2*zar τ)/4
  have hm:=(zki hτsmall).1
  have hε:0 < ε:=by dsimp [ε]; linarith
  have hr:2*(zar τ+ε) < 8/25:=by dsimp [ε]; linarith
  refine ⟨fun B => (B:ℝ)^(2*(zar τ+ε)),ziJ hr,?_⟩
  filter_upwards [zjf hL hτ hε,eventually_gt_atTop 0] with B hB hB0
  intro C a S
  have hab:zag B L τ C a*zbi B L τ C S ≤
      (B:ℝ)^(zar τ+ε)*(B:ℝ)^(zar τ+ε):=
    mul_le_mul ((hB C).2 a) ((hB C).1 S) (zbj B L τ C S)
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
noncomputable def zaB (B c:ℕ):ℝ:=
  zbd (Real.log c/B)
noncomputable def zaj (T a c:ℕ):ℝ:=
  zbd ((a:ℝ)/((T:ℝ)*c))
theorem zhe {B:ℕ} (hB:0 < B) (L:ℕ) (τ C:ℝ)
    (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ) (J:ℕ → ℂ) (N:ℕ) (Q:ℝ)
    (hu : ∀ c,0≤u c) (hv : ∀ a c,v a c ∈ Set.Icc (0:ℝ) 1)
    (hJ : ∀ n,‖J n‖ ≤ 2)
    (hcap : ∀ a m,zag B L τ C a*zan B L τ C m≤Q) :
    zch B L τ C u v J N≤4*Q*(B:ℝ)*
      ((∑ n ∈ range N,zaD B L τ C (fun a c => u c*v a c) n)/(N:ℝ)):=by
  have h:=zhf B L τ C u v J (fun _ => 1) N Q hu hv
    (fun n => by nlinarith [norm_nonneg (J n),hJ n]) hcap
  rw [zhj hB] at h
  simpa only [one_mul,mul_assoc] using h
theorem zjG [hMom:Fact zbz]
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput)
    {L:ℕ} (hL:1≤L) {τ:ℝ} (hτ:0 ≤ τ) (hτsmall:τ≤zby)
    (C:ℝ) (J:ℕ → ℕ → ℂ) (hJ : ∀ N n,‖J N n‖ ≤ 2) :
    ∀ ε:ℝ,0 < ε → ∀ᶠ B:ℕ in atTop,∀ᶠ N:ℕ in atTop,
      zch B L τ C (zaB B)
        (zaj (zae B)) (J N) N /
        ((B:ℝ)*zae B) ≤ ε:=by
  obtain ⟨Q,hQlim,hQbound⟩:=zjd hL hτ hτsmall
  obtain ⟨K,hK,hKbound⟩:=zjE hFord hM L τ C
  intro ε hε
  have hlim:=hQlim.const_mul (4*(K+1))
  simp only [mul_zero] at hlim
  have hsmall:=hlim.eventually (eventually_le_nhds hε)
  filter_upwards [hQbound,hKbound,zcD,hsmall,eventually_gt_atTop 0]
    with B hcap hmoment hT hsmallB hB
  have hBT:(0:ℝ) < (B:ℝ)*zae B:=
    mul_pos (by exact_mod_cast hB) (by exact_mod_cast hT.1)
  have hm:=hmoment (zae B) hT.1 hT.2
  have hmean:=zeO B L τ C
    (zaG B (zae B)) 1
  have havg : ∀ᶠ N:ℕ in atTop,
      (∑ n ∈ range N,zaD B L τ C
        (zaG B (zae B)) n)/(N:ℝ)≤K+1:=by
    simpa only [pow_one] using hmean.eventually
      (eventually_le_nhds (lt_of_le_of_lt hm (by linarith)))
  filter_upwards [havg] with N havgN
  have hQ0:0≤Q B:=(mul_nonneg (zbw B L τ C 0)
    (zbj B L τ C ∅)).trans (hcap C 0 ∅)
  have hd:=zhe hB L τ C
    (zaB B) (zaj (zae B))
    (J N) N (Q B) (fun c => (zbK _).1)
    (fun a c => zbK _) (hJ N)
    (fun a m => hcap C a (zaI B m))
  have hratio:0≤Q B/(zae B:ℝ):=div_nonneg hQ0 (Nat.cast_nonneg _)
  have hquot:=div_le_div_of_nonneg_right hd hBT.le
  have he (A:ℝ):(4*Q B*(B:ℝ)*A)/((B:ℝ)*zae B) =
      4*(Q B/(zae B:ℝ))*A:=by
    have hb0:(B:ℝ) ≠ 0:=by exact_mod_cast (ne_of_gt hB)
    have ht0:(zae B:ℝ) ≠ 0:=by exact_mod_cast (ne_of_gt hT.1)
    field_simp
  rw [he] at hquot
  have heq:(fun a c => zaB B c *
      zaj (zae B) a c) =
      zaG B (zae B):=rfl
  rw [heq] at hquot
  calc
    _ ≤ _:=hquot
    _≤4*(Q B/(zae B:ℝ))*(K+1):=
      mul_le_mul_of_nonneg_left havgN (mul_nonneg (by norm_num) hratio)
    _ ≤ ε:=by nlinarith [hsmallB]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zhi (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (J:ℕ → ℂ) (N:ℕ) (hu : ∀ c,0≤u c) :
    0≤zbE B L τ C u v J N:=by
  apply div_nonneg _ (Nat.cast_nonneg N)
  exact sum_nonneg (fun i _ => mul_nonneg (zdh B L τ C u hu i.1 i.2)
    (sq_nonneg _))
theorem ziy {B T δ E V r:ℝ} (hB:0 < B) (hT:0 < T)
    (hδ:0 ≤ δ) (hE:0≤E) (hr:B*δ≤r) (hr0:0≤r)
    (hC:r^2≤V*E) (hV:V≤2*B/T):δ^2/2≤E/(B*T):=by
  have hs:(B*δ)^2≤r^2:=(sq_le_sq₀ (mul_nonneg hB.le hδ) hr0).mpr hr
  have he:=hs.trans (hC.trans (mul_le_mul_of_nonneg_right hV hE))
  have het:=mul_le_mul_of_nonneg_right he hT.le
  have hid:(2*B/T*E)*T=B*(2*E):=by field_simp
  rw [hid] at het
  apply (div_le_div_iff₀ (by norm_num:(0:ℝ) < 2) (mul_pos hB hT)).mpr
  apply (mul_le_mul_iff_right₀ hB).mp
  nlinarith only [het]
theorem zhh {B T:ℕ} (hB:0 < B) (hT:0 < T)
    (L:ℕ) (τ C:ℝ) (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ)
    (g J:ℕ → ℂ) (N:ℕ) {δ:ℝ} (hδ:0 ≤ δ)
    (hu : ∀ c,0≤u c) (hg : ∀ m,‖g m‖ ≤ 1)
    (hv : ∀ a c,v a c ≠ 0 → T*c≤a)
    (hfirst:(B:ℝ)*δ ≤ ‖zbD B L τ C u v g J N‖)
    (hvol:zca B L τ C u T N≤2*(B:ℝ)/(T:ℝ)) :
    δ^2/2≤zbE B L τ C u v J N/((B:ℝ)*T):=by
  exact ziy (by exact_mod_cast hB) (by exact_mod_cast hT) hδ
    (zhi B L τ C u v J N hu) hfirst (norm_nonneg _)
    (zhc B L τ C u v g J T N hu hg hv) hvol
theorem ziv {f:ℕ → ℂ} {w:ℂ} {δ:ℝ}
    (hδ:0 < δ) (hw:2*δ ≤ ‖w‖) (hf:Tendsto f atTop (nhds w)) :
    ∀ᶠ n:ℕ in atTop,δ ≤ ‖f n‖:=by
  exact hf.norm.eventually (eventually_ge_nhds (by linarith))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def zaA {ι:Type*} [Fintype ι]
    (J:ℕ) (k:ι → ℕ) (z:ι → ℂ) (N n:ℕ):ℂ:=
  binLabel (fun i => primeBin (N:ℝ) J (k i)) z n
theorem zfy {ι:Type*} [Fintype ι]
    (J:ℕ) (hJ:0 < J) (k:ι → ℕ) (hk : ∀ i,1≤k i)
    (z:ι → ℂ) (hz : ∀ i,‖z i‖ = 1)
    (H:ℕ → ℕ → ℂ) (s:ℕ → ℕ) (hs:StrictMono s)
    {B T:ℕ} (hB:1 < B) (hT:0 < T) (L:ℕ) (τ C:ℝ)
    {δ:ℝ} (hδ:0 < δ) {w:ℂ} (hw:2*δ ≤ ‖w‖)
    (hl:Tendsto (fun N => (∑ n ∈ range (s N),
      (star (zaA J k z (s N) n)*H (s N) n) *
        (zaD B L τ C (zaG B T) n:ℂ)) /
        (s N:ℂ)) atTop (nhds w)) :
    ∀ᶠ N:ℕ in atTop,δ^2/2 ≤
      zbE B L τ C (zaB B)
        (zaj T) (H (s N)) (s N)/((B:ℝ)*T):=by
  have hv:=zeE hB L τ C (zaB B) hT
    (fun c => zbK _)
  have hf:=zfx J hJ k hk z B L τ C
    (zaB B) (zaj T) H
  filter_upwards [ziv hδ hw hl,hs.tendsto_atTop.eventually hv,
    hs.tendsto_atTop.eventually hf] with N hlow hvol hform
  apply zhh (Nat.zero_lt_of_lt hB) hT L τ C
    (zaB B) (zaj T)
    (zaA J k z (s N)) (H (s N)) (s N) hδ.le
    (fun c => (zbK _).1)
    (fun m => zcN _ z hz m)
    (fun a c h => zeL T a c h) _ hvol
  change δ ≤ ‖(∑ n ∈ range (s N),
    (star (binLabel (fun i => primeBin (s N:ℝ) J (k i)) z n)*H (s N) n) *
      (zaD B L τ C
        (fun a c => zaB B c*zaj T a c) n:ℂ)) /
        (s N:ℂ)‖ at hlow
  rw [hform,norm_mul,norm_div,norm_one,Complex.norm_natCast,
    one_div_mul_eq_div] at hlow
  have hBr:(0:ℝ) < B:=by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hgfun:zaA J k z (s N) =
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
theorem zdN (z:ℂ) : ‖z‖^2=(star z*z).re:=by
  rw [Complex.sq_norm]
  change Complex.normSq z=((starRingEnd ℂ) z*z).re
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.normSq_apply]
  ring
theorem ziw {ι:Type*} (s:Finset ι) (f:ι → ℂ) :
    ‖∑ a ∈ s,f a‖^2 = ∑ a ∈ s,∑ b ∈ s,(star (f a)*f b).re:=by
  rw [zdN,star_sum,sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum,Complex.re_sum]
theorem zix {ι:Type*} [DecidableEq ι] (s:Finset ι) (f:ι → ℂ) :
    ‖∑ a ∈ s,f a‖^2=(∑ a ∈ s,‖f a‖^2) +
      ∑ a ∈ s,∑ b ∈ s,if a=b then 0 else (star (f a)*f b).re:=by
  rw [ziw,← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  rw [zdN]
  have hdiag:(star (f a)*f a).re =
      ∑ b ∈ s,if a=b then (star (f a)*f b).re else 0:=by simp [ha]
  rw [hdiag,← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  split_ifs <;> simp_all
open Classical in
noncomputable def zbR (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (J:ℕ → ℂ) (N:ℕ):ℝ:=
  (∑ i ∈ (zab B).powerset ×ˢ range N,
    zba B L τ C u i.1 i.2 *
      ∑ A ∈ (zab B).powerset,∑ D ∈ (zab B).powerset,
        if A=D then 0 else
          (star (zaH B L τ C v J N i.1 i.2 A) *
            zaH B L τ C v J N i.1 i.2 D).re)/(N:ℝ)
theorem zhg (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (J:ℕ → ℂ) (N:ℕ) :
    zbE B L τ C u v J N=zch B L τ C u v J N +
      zbR B L τ C u v J N:=by
  classical
  unfold zbE zch zbR
  rw [← add_div,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← mul_add]
  congr 1
  exact zix (zab B).powerset
    (zaH B L τ C v J N i.1 i.2)
theorem ziI [hMom:Fact zbz]
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput)
    {L:ℕ} (hL:1≤L) {τ:ℝ} (hτ:0 ≤ τ) (hτsmall:τ≤zby)
    (C:ℝ) (J:ℕ → ℕ → ℂ) (hJ : ∀ N n,‖J N n‖ ≤ 2)
    (s:ℕ → ℕ) (hs:StrictMono s) {e:ℝ} (he:0 < e)
    (henergy : ∀ᶠ B:ℕ in atTop,∀ᶠ N:ℕ in atTop,
      e≤zbE B L τ C (zaB B)
        (zaj (zae B)) (J (s N)) (s N) /
          ((B:ℝ)*zae B)) :
    ∀ᶠ B:ℕ in atTop,∀ᶠ N:ℕ in atTop,
      e/2≤zbR B L τ C (zaB B)
        (zaj (zae B)) (J (s N)) (s N) /
          ((B:ℝ)*zae B):=by
  have hd:=zjG hFord hM hL hτ hτsmall C J hJ (e/2) (half_pos he)
  filter_upwards [henergy,hd] with B hE hD
  filter_upwards [hE,hs.tendsto_atTop.eventually hD] with N hEN hDN
  rw [zhg,add_div] at hEN
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
theorem zgL {a b c j m z:ℤ}
    (hcoeff:a - b=j*c) (hquot:c*z=a*m+1) :
    c*(z - j*m)=b*m+1 ∧
      b*z+j=a*(z - j*m):=by
  constructor
  · linear_combination hquot+m*hcoeff
  · linear_combination -z*hcoeff - j*hquot
theorem zgM {a b c j z:ℤ}
    (hcoeff:a - b=j*c) (hcop:IsCoprime a j) :
    (∃ m:ℤ,c*z=a*m+1) ↔ a ∣ b*z+j:=by
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨z - j*m,(zgL hcoeff hm).2⟩
  · rintro ⟨k,hk⟩
    have hdiv:a ∣ j*(c*z - 1):=by
      refine ⟨z - k,?_⟩
      linear_combination -z*hcoeff - hk
    obtain ⟨m,hm⟩:=hcop.dvd_of_dvd_mul_left hdiv
    exact ⟨m,by linarith⟩
theorem zgC {a b c m:ℤ}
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
theorem zde {a c m:ℕ} (h:c ∣ a*m+1) :
    a.Coprime c ∧ m.Coprime c:=by
  have ha:a.Coprime (a*m+1):=
    (Nat.coprime_mul_left_add_right a 1 m).mpr (Nat.coprime_one_right a)
  have hm:m.Coprime (a*m+1):=
    (Nat.coprime_mul_right_add_right m 1 a).mpr (Nat.coprime_one_right m)
  exact ⟨ha.coprime_dvd_right h,hm.coprime_dvd_right h⟩
theorem zdv {T a c:ℕ}
    (h:zaj T a c ≠ 0) :
    T*c < a ∧ a < 2*(T*c):=by
  have hs:=zcB h
  have hd:T*c ≠ 0:=by
    intro he
    have hz:(T:ℝ)*(c:ℝ)=0:=by exact_mod_cast he
    simp only [zaj,hz,div_zero] at h
    exact h (zcR (Or.inl (by norm_num)))
  have hp:(0:ℝ) < (T:ℝ)*c:=by exact_mod_cast Nat.pos_of_ne_zero hd
  constructor
  · have hl:(T:ℝ)*c < a:=by simpa only [one_mul] using (lt_div_iff₀ hp).mp hs.1
    exact_mod_cast hl
  · exact_mod_cast (div_lt_iff₀ hp).mp hs.2
theorem zgO {T a b c m:ℕ}
    (ha:c ∣ a*m+1) (hb:c ∣ b*m+1) (hab:a ≠ b)
    (hwa:T*c < a ∧ a < 2*(T*c)) (hwb:T*c < b ∧ b < 2*(T*c)) :
    ∃ j:ℤ,j ≠ 0 ∧ (a:ℤ)-b=j*c ∧ j.natAbs < T:=by
  have hc:0 < c:=by nlinarith [hwa.1,hwa.2]
  have hdiv:(c:ℤ) ∣ (a:ℤ)-b:=zgC (m:=(m:ℤ))
    (by exact_mod_cast ha) (by exact_mod_cast hb)
  obtain ⟨j,hj⟩:=hdiv
  have he:(a:ℤ)-b=j*c:=by simpa only [mul_comm] using hj
  have hj0:j ≠ 0:=by
    intro hzero
    rw [hzero,zero_mul,sub_eq_zero] at he
    exact hab (by exact_mod_cast he)
  have hbnd : |(a:ℤ)-b| < (T:ℤ)*c:=by
    apply abs_lt.mpr
    constructor <;> omega
  rw [he,abs_mul,abs_of_nonneg (by positivity:(0:ℤ)≤c)] at hbnd
  have hjs : |j| < (T:ℤ):=(mul_lt_mul_iff_left₀ (by exact_mod_cast hc:(0:ℤ) < c)).mp
    (by simpa only [mul_comm] using hbnd)
  refine ⟨j,hj0,he,?_⟩
  rw [← Int.natCast_natAbs] at hjs
  exact_mod_cast hjs
theorem zdB {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ zab B) {d:ℕ} (hd:0 < d)
    (hdsmall:d≤zad B):(∏ p ∈ A,p).Coprime d:=by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpd
  have hpos:(∏ p ∈ A,p) ≠ 0:=prod_ne_zero_iff.mpr
    (fun q hq => (zak B q (hA hq)).ne_zero)
  have hpA:=hp.mem_primeFactors hpa hpos
  rw [Nat.primeFactors_prod (fun q hq => zak B q (hA hq))] at hpA
  have hpP:=hA hpA
  have hpgt:zad B < p:=by
    exact_mod_cast (mem_filter.mp hpP).2
  exact (not_lt_of_ge ((Nat.le_of_dvd hd hpd).trans hdsmall)) hpgt
theorem zdQ {a b c:ℕ} {j:ℤ}
    (hac:a.Coprime c) (haj:a.Coprime j.natAbs)
    (he:(a:ℤ)-b=j*c):a.Coprime b:=by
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
theorem zdU (B L T:ℕ) (τ C:ℝ) (J:ℕ → ℂ)
    (N:ℕ) (D A:Finset ℕ) (m:ℕ)
    (h:zaH B L τ C (zaj T) J N D m A ≠ 0) :
    (∏ p ∈ A,p)*m < N ∧ (∏ p ∈ D,p) ∣ (∏ p ∈ A,p)*m+1 ∧
      T*(∏ p ∈ D,p) < (∏ p ∈ A,p) ∧
      (∏ p ∈ A,p) < 2*(T*(∏ p ∈ D,p)):=by
  classical
  unfold zaH at h
  dsimp only at h
  split_ifs at h with hc
  · have hw:zaj T (∏ p ∈ A,p) (∏ p ∈ D,p) ≠ 0:=by
      intro he
      simp only [he,mul_zero,Complex.ofReal_zero,zero_mul,ne_eq,not_true_eq_false] at h
    exact ⟨hc.1,hc.2,zdv hw⟩
  · exact False.elim (h rfl)
theorem zip {B L T:ℕ} (τ C:ℝ) (J:ℕ → ℂ)
    (N:ℕ) {D A E:Finset ℕ} (_hD:D ⊆ zab B)
    (hA:A ⊆ zab B) (hE:E ⊆ zab B) (hAE:A ≠ E)
    (hT:T≤zad B) (m:ℕ)
    (ha:zaH B L τ C (zaj T) J N D m A ≠ 0)
    (hb:zaH B L τ C (zaj T) J N D m E ≠ 0) :
    ∃ j:ℤ,j ≠ 0 ∧ j.natAbs < T ∧
      ((∏ p ∈ A,p:ℕ):ℤ) - (∏ p ∈ E,p:ℕ)=j*(∏ p ∈ D,p:ℕ) ∧
      (∏ p ∈ A,p).Coprime (∏ p ∈ E,p) ∧
      (∏ p ∈ A,p).Coprime (∏ p ∈ D,p) ∧
      (∏ p ∈ E,p).Coprime (∏ p ∈ D,p) ∧
      (∏ p ∈ A,p).Coprime j.natAbs ∧ (∏ p ∈ E,p).Coprime j.natAbs:=by
  obtain ⟨haN,hac,hwa⟩:=zdU B L T τ C J N D A m ha
  obtain ⟨hbN,hbc,hwb⟩:=zdU B L T τ C J N D E m hb
  have hab:(∏ p ∈ A,p) ≠ ∏ p ∈ E,p:=
    fun he => hAE (zcx (zak B) hA hE he)
  obtain ⟨j,hj0,hj,hjs⟩:=zgO hac hbc hab hwa hwb
  have haj:=zdB hA (Int.natAbs_pos.mpr hj0) (hjs.le.trans hT)
  have hbj:=zdB hE (Int.natAbs_pos.mpr hj0) (hjs.le.trans hT)
  have hac':=(zde hac).1
  have hbc':=(zde hbc).1
  exact ⟨j,hj0,hjs,hj,zdQ hac' haj hj,hac',hbc',haj,hbj⟩
theorem zdw : ∀ᶠ B:ℕ in atTop,
    zae B≤zad B:=by
  filter_upwards [zcS,eventually_ge_atTop 1] with B hT hB
  have hBr:(1:ℝ)≤B:=by exact_mod_cast hB
  have hpow:(B:ℝ)^(8/25:ℝ)≤B:=by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hBr (by norm_num:(8/25:ℝ)≤1)
  have hTB:zae B≤B:=by exact_mod_cast hT.2.2.trans hpow
  have hbpow:B≤B^(1000:ℕ):=le_self_pow₀ hB (by decide:(1000:ℕ) ≠ 0)
  exact hTB.trans hbpow
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zcM {a b c m:ℕ} {j:ℤ}
    (hc:0 < c) (ha:c ∣ a*m+1) (hb:c ∣ b*m+1)
    (he:(a:ℤ)-b=j*c) :
    ((b*((a*m+1)/c):ℕ):ℤ)+j=((a*((b*m+1)/c):ℕ):ℤ):=by
  have hqa:(c:ℤ)*((a*m+1)/c:ℕ)=(a:ℤ)*m+1:=by
    exact_mod_cast Nat.mul_div_cancel' ha
  have hqb:(c:ℤ)*((b*m+1)/c:ℕ)=(b:ℤ)*m+1:=by
    exact_mod_cast Nat.mul_div_cancel' hb
  change (b:ℤ)*(((a*m+1)/c:ℕ):ℤ)+j =
    (a:ℤ)*(((b*m+1)/c:ℕ):ℤ)
  apply mul_left_cancel₀ (show (c:ℤ) ≠ 0 by exact_mod_cast (ne_of_gt hc))
  linear_combination (b:ℤ)*hqa - (a:ℤ)*hqb - he
theorem zim {a b c n:ℕ} {j:ℤ}
    (ha:0 < a) (hc:0 < c) (hn:0 < n) (hb:b ∣ n)
    (he:(a:ℤ)-b=j*c) (hcop:a.Coprime j.natAbs)
    (hdiv:(a:ℤ) ∣ (n:ℤ)+j) :
    ∃! m:ℕ,c*(n/b)=a*m+1:=by
  have hb0:0 < b:=Nat.pos_of_dvd_of_pos hb hn
  have hnb:b*(n/b)=n:=Nat.mul_div_cancel' hb
  have hcop' : IsCoprime (a:ℤ) j:=by
    have h:=hcop.isCoprime
    exact h.of_isCoprime_of_dvd_right Int.dvd_natAbs_self
  have hd' : (a:ℤ) ∣ (b:ℤ)*((n/b:ℕ):ℤ)+j:=by
    have hid:(b:ℤ)*((n/b:ℕ):ℤ)=n:=by exact_mod_cast hnb
    rwa [hid]
  obtain ⟨m,hm⟩:=(zgM he hcop').mpr hd'
  have hnq:0 < n/b:=Nat.div_pos (Nat.le_of_dvd hn hb) hb0
  have hmul:0≤(a:ℤ)*m:=by
    have hcz:(1:ℤ)≤(c:ℤ)*((n/b:ℕ):ℤ):=by
      exact_mod_cast Nat.mul_pos hc hnq
    linarith
  have hm0:0 ≤ m:=nonneg_of_mul_nonneg_right hmul (by exact_mod_cast ha)
  refine ⟨m.toNat,?_,?_⟩
  · have heq:(c:ℤ)*((n/b:ℕ):ℤ)=(a:ℤ)*(m.toNat:ℤ)+1:=by
      simpa only [Int.toNat_of_nonneg hm0] using hm
    exact_mod_cast heq
  · intro m' hm'
    apply Nat.eq_of_mul_eq_mul_left ha
    have hmnat:c*(n/b)=a*m.toNat+1:=by
      have heq:(c:ℤ)*((n/b:ℕ):ℤ)=(a:ℤ)*(m.toNat:ℤ)+1:=by
        simpa only [Int.toNat_of_nonneg hm0] using hm
      exact_mod_cast heq
    omega
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zal (a b c n:ℕ):ℕ:=(c*(n/b)-1)/a
noncomputable def zcf (a b c N:ℕ):Finset ℕ:=
  (range N).filter (fun m => a*m < N ∧ b*m < N ∧ c ∣ a*m+1 ∧ c ∣ b*m+1)
noncomputable def zaP (a b c N:ℕ) (j:ℤ):Finset ℕ:=
  (Icc 1 (b*N)).filter (fun n => b ∣ n ∧ (a:ℤ) ∣ (n:ℤ)+j ∧
    a*zal a b c n < N ∧ b*zal a b c n < N)
theorem zdO {a b c n m:ℕ} (ha:0 < a)
    (h:c*(n/b)=a*m+1):zal a b c n = m:=by
  unfold zal
  rw [h,Nat.add_sub_cancel,Nat.mul_div_cancel_left m ha]
theorem zcJ {a b c N:ℕ} {j:ℤ}
    (ha:0 < a) (hb:0 < b) (hc:0 < c)
    (he:(a:ℤ)-b=j*c) {m:ℕ} (hm:m ∈ zcf a b c N) :
    b*((a*m+1)/c) ∈ zaP a b c N j ∧
      zal a b c (b*((a*m+1)/c)) = m:=by
  classical
  obtain ⟨_,ham,hbm,hca,hcb⟩:=mem_filter.mp hm
  let z:=(a*m+1)/c
  have hcz:c*z=a*m+1:=Nat.mul_div_cancel' hca
  have hz:0 < z:=by nlinarith
  have hdiv:b ∣ b*z:=dvd_mul_right b z
  have hnb:(b*z)/b=z:=Nat.mul_div_cancel_left z hb
  have hinv:zal a b c (b*z) = m:=
    zdO ha (by rw [hnb]; exact hcz)
  refine ⟨?_,hinv⟩
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hb hz,?_⟩,hdiv,?_,?_,?_⟩
  · have hzN:z≤N:=(Nat.div_le_self _ _).trans (by omega)
    exact Nat.mul_le_mul_left b hzN
  · have hends:=zcM hc hca hcb he
    rw [hends]
    exact_mod_cast (dvd_mul_right a ((b*m+1)/c))
  · change a*zal a b c (b*z) < N
    rwa [hinv]
  · change b*zal a b c (b*z) < N
    rwa [hinv]
theorem zcg {a b c N:ℕ} {j:ℤ}
    (ha:0 < a) (hc:0 < c) (he:(a:ℤ)-b=j*c)
    (hcop:a.Coprime j.natAbs) {n:ℕ} (hn:n ∈ zaP a b c N j) :
    zal a b c n ∈ zcf a b c N ∧
      b*((a*zal a b c n+1)/c)=n:=by
  classical
  obtain ⟨hnrange,hbn,hd,ham,hbm⟩:=mem_filter.mp hn
  have hn0:0 < n:=(mem_Icc.mp hnrange).1
  obtain ⟨m,hm,_⟩:=zim ha hc hn0 hbn he hcop hd
  have hinv:zal a b c n = m:=zdO ha hm
  have hca:c ∣ a*m+1:=by rw [← hm]; exact dvd_mul_right c (n/b)
  have hcb:c ∣ b*m+1:=by
    have hdiff:(c:ℤ) ∣ (a:ℤ)-b:=⟨j,by simpa only [mul_comm] using he⟩
    have hx:(c:ℤ) ∣ (a:ℤ)*m+1:=by exact_mod_cast hca
    have hy:=dvd_sub hx (dvd_mul_of_dvd_left hdiff (m:ℤ))
    have hz:(a:ℤ)*m+1-((a:ℤ)-b)*m=(b:ℤ)*m+1:=by ring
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
theorem zjM {M:Type*} [AddCommMonoid M]
    {a b c:ℕ} (ha:0 < a) (hb:0 < b) (hc:0 < c)
    {j:ℤ} (he:(a:ℤ)-b=j*c) (hcop:a.Coprime j.natAbs)
    (N:ℕ) (F:ℕ → M) :
    (∑ m ∈ zcf a b c N,F m) =
      ∑ n ∈ zaP a b c N j,F (zal a b c n):=by
  classical
  apply sum_bij (fun m _ => b*((a*m+1)/c))
  · intro m hm
    exact (zcJ ha hb hc he hm).1
  · intro m hm k hk heq
    have hm':=(zcJ ha hb hc he hm).2
    have hk':=(zcJ ha hb hc he hk).2
    rw [← hm',← hk',heq]
  · intro n hn
    have h:=zcg ha hc he hcop hn
    exact ⟨_,h.1,h.2⟩
  · intro m hm
    rw [(zcJ ha hb hc he hm).2]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zkk {a b c:ℕ}
    (ha:0 < a) (hb:0 < b) (hc:0 < c) {j:ℤ}
    (he:(a:ℤ)-b=j*c) (hcop:a.Coprime j.natAbs)
    (N:ℕ) (w:ℕ → ℝ) (F:ℕ → ℂ)
    (hFa : ∀ n,F (a*n)=F n) (hFb : ∀ n,F (b*n)=F n)
    (hFc : ∀ n,F (c*n)=F n) :
    (∑ m ∈ zcf a b c N,
      w m*(star (F (a*m+1))*F (b*m+1)).re) =
    ∑ n ∈ zaP a b c N j,
      w (zal a b c n)*(star (F n)*F ((n:ℤ)+j).toNat).re:=by
  rw [zjM ha hb hc he hcop]
  apply sum_congr rfl
  intro n hn
  let m:=zal a b c n
  obtain ⟨hm,hback⟩:=zcg ha hc he hcop hn
  obtain ⟨_,_,_,hca,hcb⟩:=mem_filter.mp hm
  have hfirst:F (a*m+1)=F n:=by
    have hq:c*((a*m+1)/c)=a*m+1:=Nat.mul_div_cancel' hca
    calc
      _=F ((a*m+1)/c):=by
        have ht:=hFc ((a*m+1)/c)
        rwa [hq] at ht
      _=F (b*((a*m+1)/c)):=(hFb _).symm
      _=F n:=by rw [hback]
  have hend:(n:ℤ)+j=((a*((b*m+1)/c):ℕ):ℤ):=by
    rw [← hback]
    exact zcM hc hca hcb he
  have hsecond:F (b*m+1)=F ((n:ℤ)+j).toNat:=by
    have hq:c*((b*m+1)/c)=b*m+1:=Nat.mul_div_cancel' hcb
    rw [hend,Int.toNat_natCast,hFa]
    have ht:=hFc ((b*m+1)/c)
    rwa [hq] at ht
  change w m*(star (F (a*m+1))*F (b*m+1)).re = _
  rw [hfirst,hsecond]
theorem zgm {ι:Type*} [Fintype ι]
    (J:ℕ) (hJ:0 < J) (k:ι → ℕ) (hk : ∀ i,1≤k i)
    (z:ι → ℂ) (μ:ℂ) (B:ℕ) :
    ∀ᶠ N:ℕ in atTop,∀ A ∈ (zab B).powerset,∀ n,
      zaA J k z N ((∏ p ∈ A,p)*n)-μ=zaA J k z N n-μ:=by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (zdH J hJ k hk z B)] with N hN A hA n
  exact congrArg (fun v:ℂ => v-μ) (hN A hA n)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zcv (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (D A E:Finset ℕ) (m:ℕ):ℝ:=
  zba B L τ C u D m *
    (zag B L τ C (∏ p ∈ A,p) *
      zan B L τ C (((∏ p ∈ A,p)*m+1)/(∏ p ∈ D,p)) *
        v (∏ p ∈ A,p) (∏ p ∈ D,p)) *
    (zag B L τ C (∏ p ∈ E,p) *
      zan B L τ C (((∏ p ∈ E,p)*m+1)/(∏ p ∈ D,p)) *
        v (∏ p ∈ E,p) (∏ p ∈ D,p))
noncomputable def zcj (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (J:ℕ → ℂ) (N:ℕ) (D A E:Finset ℕ):ℝ:=
  ∑ m ∈ range N,zba B L τ C u D m *
    (star (zaH B L τ C v J N D m A)*zaH B L τ C v J N D m E).re
theorem zjb (r s:ℝ) (z w:ℂ) :
    (star ((r:ℂ)*z)*((s:ℂ)*w)).re=r*s*(star z*w).re:=by
  simp only [Complex.star_def,map_mul,Complex.conj_ofReal,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.conj_re,Complex.conj_im]
  ring
theorem zhm (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (J:ℕ → ℂ) (N:ℕ) (D A E:Finset ℕ) :
    zcj B L τ C u v J N D A E =
      ∑ m ∈ zcf (∏ p ∈ A,p) (∏ p ∈ E,p) (∏ p ∈ D,p) N,
        zcv B L τ C u v D A E m *
          (star (J ((∏ p ∈ A,p)*m))*J ((∏ p ∈ E,p)*m)).re:=by
  classical
  unfold zcj zcf
  rw [sum_filter]
  apply sum_congr rfl
  intro m _
  unfold zaH
  dsimp only
  by_cases ha:(∏ p ∈ A,p)*m < N ∧ (∏ p ∈ D,p) ∣ (∏ p ∈ A,p)*m+1
  · by_cases hb:(∏ p ∈ E,p)*m < N ∧ (∏ p ∈ D,p) ∣ (∏ p ∈ E,p)*m+1
    · rw [if_pos ha,if_pos hb,if_pos ⟨ha.1,hb.1,ha.2,hb.2⟩,zjb]
      unfold zcv
      ring
    · have hh : ¬ ((∏ p ∈ A,p)*m < N ∧ (∏ p ∈ E,p)*m < N ∧
        (∏ p ∈ D,p) ∣ (∏ p ∈ A,p)*m+1 ∧ (∏ p ∈ D,p) ∣ (∏ p ∈ E,p)*m+1):=
        fun h => hb ⟨h.2.1,h.2.2.2⟩
      simp only [if_neg hb,if_neg hh,mul_zero,Complex.zero_re]
  · have hh : ¬ ((∏ p ∈ A,p)*m < N ∧ (∏ p ∈ E,p)*m < N ∧
        (∏ p ∈ D,p) ∣ (∏ p ∈ A,p)*m+1 ∧ (∏ p ∈ D,p) ∣ (∏ p ∈ E,p)*m+1):=
        fun h => ha ⟨h.1,h.2.2.1⟩
    simp only [if_neg ha,if_neg hh,star_zero,zero_mul,Complex.zero_re,mul_zero]
theorem zhk (B L:ℕ) (τ C:ℝ) (u:ℕ → ℝ)
    (v:ℕ → ℕ → ℝ) (J:ℕ → ℂ) (N:ℕ) :
    zbR B L τ C u v J N =
      (∑ D ∈ (zab B).powerset,∑ A ∈ (zab B).powerset,
        ∑ E ∈ (zab B).powerset,
          if A=E then 0 else zcj B L τ C u v J N D A E)/(N:ℝ):=by
  classical
  unfold zbR zcj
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
  by_cases h:A=E <;> simp only [h,ite_true,ite_false,mul_zero,sum_const_zero]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zaL (B L:ℕ) (τ C:ℝ)
    (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ) (a b c:ℕ) (j:ℤ) (n:ℕ):ℝ:=
  (u c*zag B L τ C c *
    zan B L τ C (zal a b c n)) *
  (zag B L τ C a*zan B L τ C (n/b)*v a c) *
  (zag B L τ C b *
    zan B L τ C (((n:ℤ)+j).toNat/a)*v b c)
theorem zdP {a b c N:ℕ} {j:ℤ}
    (ha:0 < a) (hb:0 < b) (hc:0 < c)
    (he:(a:ℤ)-b=j*c) (hcop:a.Coprime j.natAbs)
    {n:ℕ} (hn:n ∈ zaP a b c N j) :
    (a*zal a b c n+1)/c=n/b ∧
      (b*zal a b c n+1)/c=((n:ℤ)+j).toNat/a:=by
  obtain ⟨hm,hback⟩:=zcg ha hc he hcop hn
  obtain ⟨_,_,_,hca,hcb⟩:=mem_filter.mp hm
  constructor
  · calc
      _=(b*((a*zal a b c n+1)/c))/b:=
        (Nat.mul_div_cancel_left _ hb).symm
      _=n/b:=congrArg (fun t => t/b) hback
  · have hend:(n:ℤ)+j=((a*((b*zal a b c n+1)/c):ℕ):ℤ):=by
      have h:=zcM hc hca hcb he
      rwa [hback] at h
    rw [hend,Int.toNat_natCast,Nat.mul_div_cancel_left _ ha]
theorem zho {B L:ℕ} (τ C:ℝ)
    (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ) {D A E:Finset ℕ} {N:ℕ} {j:ℤ}
    (ha:0 < ∏ p ∈ A,p) (hb:0 < ∏ p ∈ E,p) (hc:0 < ∏ p ∈ D,p)
    (he:((∏ p ∈ A,p:ℕ):ℤ)-(∏ p ∈ E,p:ℕ)=j*(∏ p ∈ D,p:ℕ))
    (hcop:(∏ p ∈ A,p).Coprime j.natAbs) {n:ℕ}
    (hn:n ∈ zaP (∏ p ∈ A,p) (∏ p ∈ E,p) (∏ p ∈ D,p) N j) :
    zcv B L τ C u v D A E
        (zal (∏ p ∈ A,p) (∏ p ∈ E,p) (∏ p ∈ D,p) n) =
      zaL B L τ C u v
        (∏ p ∈ A,p) (∏ p ∈ E,p) (∏ p ∈ D,p) j n:=by
  obtain ⟨hqa,hqb⟩:=zdP ha hb hc he hcop hn
  unfold zcv zaL zba
  rw [hqa,hqb]
theorem zhn {B L:ℕ} (τ C:ℝ)
    (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ) {D A E:Finset ℕ} {j:ℤ}
    (ha:0 < ∏ p ∈ A,p) (hb:0 < ∏ p ∈ E,p) (hc:0 < ∏ p ∈ D,p)
    (he:((∏ p ∈ A,p:ℕ):ℤ)-(∏ p ∈ E,p:ℕ)=j*(∏ p ∈ D,p:ℕ))
    (hcop:(∏ p ∈ A,p).Coprime j.natAbs) (N:ℕ) (F:ℕ → ℂ)
    (hFa : ∀ n,F ((∏ p ∈ A,p)*n)=F n)
    (hFb : ∀ n,F ((∏ p ∈ E,p)*n)=F n)
    (hFc : ∀ n,F ((∏ p ∈ D,p)*n)=F n) :
    zcj B L τ C u v (fun m => F (m+1)) N D A E =
      ∑ n ∈ zaP (∏ p ∈ A,p) (∏ p ∈ E,p) (∏ p ∈ D,p) N j,
        zaL B L τ C u v
          (∏ p ∈ A,p) (∏ p ∈ E,p) (∏ p ∈ D,p) j n *
          (star (F n)*F ((n:ℤ)+j).toNat).re:=by
  rw [zhm,
    zkk ha hb hc he hcop N
      (zcv B L τ C u v D A E) F hFa hFb hFc]
  apply sum_congr rfl
  intro n hn
  rw [zho τ C u v ha hb hc he hcop hn]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zbe (D A E:Finset ℕ):ℤ:=
  (((∏ p ∈ A,p:ℕ):ℤ)-(∏ p ∈ E,p:ℕ))/(∏ p ∈ D,p:ℕ)
abbrev zcz (T:ℕ) (D A E:Finset ℕ):Prop:=
  A ≠ E ∧ zbe D A E ≠ 0 ∧ (zbe D A E).natAbs < T ∧
    ((∏ p ∈ A,p:ℕ):ℤ)-(∏ p ∈ E,p:ℕ)=zbe D A E*(∏ p ∈ D,p:ℕ) ∧
    (∏ p ∈ A,p).Coprime (zbe D A E).natAbs
theorem zit {B L T:ℕ} (τ C:ℝ) (u:ℕ → ℝ)
    (J:ℕ → ℂ) (N:ℕ) {D A E:Finset ℕ}
    (hD:D ⊆ zab B) (hA:A ⊆ zab B)
    (hE:E ⊆ zab B) (hAE:A ≠ E) (hT:T≤zad B)
    (h:zcj B L τ C u (zaj T) J N D A E ≠ 0) :
    zcz T D A E:=by
  obtain ⟨m,_,hm⟩:=exists_ne_zero_of_sum_ne_zero h
  have hr:=(mul_ne_zero_iff.mp hm).2
  have hp:star (zaH B L τ C (zaj T) J N D m A) *
      zaH B L τ C (zaj T) J N D m E ≠ 0:=by
    intro he
    exact hr (by rw [he]; rfl)
  have ha:zaH B L τ C (zaj T) J N D m A ≠ 0:=by
    intro he
    apply hp
    rw [he,star_zero,zero_mul]
  have hb:=(mul_ne_zero_iff.mp hp).2
  obtain ⟨j,hj0,hjT,hj,_,_,_,haj,_⟩:=
    zip τ C J N hD hA hE hAE hT m ha hb
  have hc:(∏ p ∈ D,p:ℕ) ≠ 0:=prod_ne_zero_iff.mpr
    (fun p hp => (zak B p (hD hp)).ne_zero)
  have hlag:zbe D A E=j:=by
    unfold zbe
    rw [hj,Int.mul_ediv_cancel _ (by exact_mod_cast hc)]
  exact ⟨hAE,by rwa [hlag],by rwa [hlag],by rwa [hlag],by rwa [hlag]⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
noncomputable def zaO (B L:ℕ) (τ C:ℝ)
    (T N:ℕ) (F:ℕ → ℂ):ℝ:=
  (∑ D ∈ (zab B).powerset,∑ A ∈ (zab B).powerset,
    ∑ E ∈ (zab B).powerset,if zcz T D A E then
      ∑ n ∈ zaP (∏ p ∈ A,p) (∏ p ∈ E,p) (∏ p ∈ D,p) N (zbe D A E),
        zaL B L τ C (zaB B) (zaj T)
          (∏ p ∈ A,p) (∏ p ∈ E,p) (∏ p ∈ D,p) (zbe D A E) n *
          (star (F n)*F ((n:ℤ)+zbe D A E).toNat).re
      else 0)/(N:ℝ)
theorem zhl (B L:ℕ) (τ C:ℝ) (T N:ℕ)
    (hT:T≤zad B) (F:ℕ → ℂ)
    (hF : ∀ A ∈ (zab B).powerset,∀ n,F ((∏ p ∈ A,p)*n)=F n) :
    zbR B L τ C (zaB B) (zaj T)
      (fun m => F (m+1)) N=zaO B L τ C T N F:=by
  classical
  rw [zhk]
  unfold zaO
  congr 1
  apply sum_congr rfl
  intro D hD
  apply sum_congr rfl
  intro A hA
  apply sum_congr rfl
  intro E hE
  have hp (S:Finset ℕ) (hS:S ∈ (zab B).powerset):0 < ∏ p ∈ S,p:=
    prod_pos (fun p hp => (zak B p (mem_powerset.mp hS hp)).pos)
  by_cases hg:zcz T D A E
  · rw [if_pos hg,if_neg hg.1]
    exact zhn τ C (zaB B) (zaj T)
      (hp A hA) (hp E hE) (hp D hD) hg.2.2.2.1 hg.2.2.2.2 N F (hF A hA) (hF E hE) (hF D hD)
  · rw [if_neg hg]
    by_cases hAE:A=E
    · rw [if_pos hAE]
    · rw [if_neg hAE]
      by_contra hn
      exact hg (zit τ C (zaB B)
        (fun m => F (m+1)) N (mem_powerset.mp hD) (mem_powerset.mp hA) (mem_powerset.mp hE) hAE hT hn)
theorem zgl {ι:Type*} [Fintype ι]
    (J:ℕ) (hJ:0 < J) (k:ι → ℕ) (hk : ∀ i,1≤k i)
    (z:ι → ℂ) (μ:ℂ) (B L:ℕ) (τ C:ℝ) (T:ℕ) (hT:T≤zad B) :
    ∀ᶠ N:ℕ in atTop,
      zbR B L τ C (zaB B) (zaj T)
        (fun m => zaA J k z N (m+1)-μ) N =
      zaO B L τ C T N (fun n => zaA J k z N n-μ):=by
  filter_upwards [zgm J hJ k hk z μ B] with N hN
  exact zhl B L τ C T N hT
    (fun n => zaA J k z N n-μ) hN
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zgZ {ι κ ν:Type*} [DecidableEq κ] [DecidableEq ν]
    (s:Finset ι) (t:Finset κ) (v:Finset ν) (lag:ι → κ)
    (edge:ι → Finset ν) (w:ι → ν → ℝ) (h:κ → ν → ℝ)
    (hlag : ∀ i ∈ s,lag i ∈ t) (hedge : ∀ i ∈ s,edge i ⊆ v) :
    (∑ i ∈ s,∑ n ∈ edge i,w i n*h (lag i) n) =
      ∑ n ∈ v,∑ j ∈ t,(∑ i ∈ s,if lag i=j ∧ n ∈ edge i then w i n else 0)*h j n:=by
  symm
  simp_rw [sum_mul]
  calc
    _ = ∑ n ∈ v,∑ i ∈ s,∑ j ∈ t,
        (if lag i=j ∧ n ∈ edge i then w i n else 0)*h j n:=by
      apply sum_congr rfl
      intro n _
      rw [sum_comm]
    _ = ∑ i ∈ s,∑ n ∈ v,∑ j ∈ t,
        (if lag i=j ∧ n ∈ edge i then w i n else 0)*h j n:=by rw [sum_comm]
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
abbrev zaC:=Finset ℕ × (Finset ℕ × Finset ℕ)
open Classical in
noncomputable def zaN (B T:ℕ):Finset zaC:=
  ((zab B).powerset ×ˢ
    ((zab B).powerset ×ˢ (zab B).powerset)).filter
      (fun i => zcz T i.1 i.2.1 i.2.2)
noncomputable def zaX (B N:ℕ):ℕ:=
  (∏ p ∈ zab B,p)*N
noncomputable def zap (i:zaC):ℤ:=
  zbe i.1 i.2.1 i.2.2
noncomputable def zbg (N:ℕ) (i:zaC):Finset ℕ:=
  zaP (∏ p ∈ i.2.1,p) (∏ p ∈ i.2.2,p) (∏ p ∈ i.1,p) N (zap i)
noncomputable def zbp (B L:ℕ) (τ C:ℝ) (T:ℕ)
    (i:zaC) (n:ℕ):ℝ:=
  zaL B L τ C (zaB B) (zaj T)
    (∏ p ∈ i.2.1,p) (∏ p ∈ i.2.2,p) (∏ p ∈ i.1,p) (zap i) n
open Classical in
noncomputable def zbh (B L:ℕ) (τ C:ℝ) (T N:ℕ)
    (j:ℤ) (n:ℕ):ℝ:=
  ∑ i ∈ zaN B T,
    if zap i=j ∧ n ∈ zbg N i then zbp B L τ C T i n else 0
theorem zhN {B T:ℕ} {i:zaC}
    (hi:i ∈ zaN B T):zap i ∈ Icc (-(T:ℤ)) T:=by
  classical
  have hg:=(mem_filter.mp hi).2
  have hlt : |zap i| < (T:ℤ):=by
    change |zbe i.1 i.2.1 i.2.2| < (T:ℤ)
    rw [← Int.natCast_natAbs]
    exact_mod_cast hg.2.2.1
  exact mem_Icc.mpr ⟨(abs_lt.mp hlt).1.le,(abs_lt.mp hlt).2.le⟩
theorem zea {B T N:ℕ} {i:zaC}
    (hi:i ∈ zaN B T) :
    zbg N i ⊆ Icc 1 (zaX B N):=by
  classical
  intro n hn
  have hE:=mem_powerset.mp (mem_product.mp (mem_product.mp (mem_filter.mp hi).1).2).2
  have hb:(∏ p ∈ i.2.2,p) ∣ ∏ p ∈ zab B,p:=
    prod_dvd_prod_of_subset _ _ id hE
  have hp:0 < ∏ p ∈ zab B,p:=
    prod_pos (fun p hp => (zak B p hp).pos)
  have hb_le:=Nat.le_of_dvd hp hb
  have hn':=mem_Icc.mp (mem_filter.mp hn).1
  exact mem_Icc.mpr ⟨hn'.1,hn'.2.trans (Nat.mul_le_mul_right N hb_le)⟩
theorem zfa (B L:ℕ) (τ C:ℝ)
    (T N:ℕ) (F:ℕ → ℂ) :
    zaO B L τ C T N F =
      (∑ i ∈ zaN B T,∑ n ∈ zbg N i,
        zbp B L τ C T i n*(star (F n)*F ((n:ℤ)+zap i).toNat).re)/(N:ℝ):=by
  classical
  unfold zaO zaN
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
theorem zeZ (B L:ℕ) (τ C:ℝ)
    (T N:ℕ) (F:ℕ → ℂ) :
    zaO B L τ C T N F =
      (∑ n ∈ Icc 1 (zaX B N),∑ j ∈ Icc (-(T:ℤ)) T,
        zbh B L τ C T N j n*(star (F n)*F ((n:ℤ)+j).toNat).re)/(N:ℝ):=by
  rw [zfa]
  congr 1
  exact zgZ (zaN B T) (Icc (-(T:ℤ)) T)
    (Icc 1 (zaX B N)) zap (zbg N)
    (zbp B L τ C T) (fun j n => (star (F n)*F ((n:ℤ)+j).toNat).re)
    (fun _ hi => zhN hi) (fun _ hi => zea hi)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zeR (B L:ℕ) (τ C:ℝ)
    (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ) (hu : ∀ c,0≤u c)
    (hv : ∀ a c,0≤v a c) (a b c:ℕ) (j:ℤ) (n:ℕ) :
    0≤zaL B L τ C u v a b c j n:=by
  have hA (d l:ℕ):0≤zag B L τ C d *
      zan B L τ C l*v d c:=
    mul_nonneg (mul_nonneg (zbw B L τ C d)
      (zbj B L τ C _)) (hv d c)
  have hC:0≤u c*zag B L τ C c *
      zan B L τ C (zal a b c n):=
    mul_nonneg (mul_nonneg (hu c) (zbw B L τ C c))
      (zbj B L τ C _)
  exact mul_nonneg (mul_nonneg hC (hA a (n/b))) (hA b (((n:ℤ)+j).toNat/a))
theorem zem (B L:ℕ) (τ C:ℝ)
    (T N:ℕ) (j:ℤ) (n:ℕ):0≤zbh B L τ C T N j n:=by
  classical
  apply sum_nonneg
  intro i _
  split_ifs
  · exact zeR B L τ C (zaB B)
      (zaj T) (fun _ => (zbK _).1)
      (fun _ _ => (zbK _).1) _ _ _ _ _
  · rfl
theorem ziY (B L:ℕ) (τ C:ℝ) (T N n:ℕ) :
    zbh B L τ C T N 0 n=0:=by
  classical
  apply sum_eq_zero
  intro i hi
  have hne:=(mem_filter.mp hi).2.2.1
  change zbe i.1 i.2.1 i.2.2 ≠ 0 at hne
  have hn : ¬ (zap i=0 ∧ n ∈ zbg N i):=fun h => hne h.1
  exact if_neg hn
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem zft {α:Type*} [DecidableEq α]
    (P A:Finset α) (q:α → ℝ) (hA:A ⊆ P) :
    (∑ S ∈ P.powerset,if A ⊆ S then zam P q S else 0) =
      ∏ p ∈ A,q p:=by
  have hm {S:Finset α} (hS:S ⊆ P) (hAS:A ⊆ S) :
      zam P q S =
        (∏ p ∈ A,q p)*zam (P \ A) q (S \ A):=by
    have he:(P \ A) \ (S \ A)=P \ S:=by
      ext p
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hp,ha⟩,hs⟩
        exact ⟨hp,fun h => hs ⟨h,ha⟩⟩
      · rintro ⟨hp,hs⟩
        exact ⟨⟨hp,fun h => hs (hAS h)⟩,fun h => hs h.1⟩
    unfold zam
    rw [he,← prod_sdiff hAS]
    ring
  calc
    _ = ∑ S ∈ P.powerset.filter (fun S => A ⊆ S),zam P q S:=by
      rw [sum_filter]
    _ = ∑ T ∈ (P \ A).powerset,(∏ p ∈ A,q p)*zam (P \ A) q T:=by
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
    _ = _:=by rw [← mul_sum,zcY,mul_one]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem zjV {α:Type*} [Fintype α]
    (t u v:ℝ) (a b c:α) (hab:a ≠ b) (hac:a ≠ c) (hbc:b ≠ c) :
    ∑ x:α,zaa t a x*zaa u b x*zaa v c x =
      (Fintype.card α:ℝ) - 3+t+u+v:=by
  have he (x:α) :
      zaa t a x*zaa u b x*zaa v c x =
        1+(if x=a then t-1 else 0)+(if x=b then u-1 else 0) +
          (if x=c then v-1 else 0):=by
    by_cases ha:x=a
    · subst x
      simp [zaa,hab,hac]
    · by_cases hb:x=b
      · subst x
        simp [zaa,Ne.symm hab,hbc]
      · by_cases hc:x=c
        · subst x
          simp [zaa,Ne.symm hac,Ne.symm hbc]
        · simp [zaa,ha,hb,hc]
  simp_rw [he]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true]
  ring
theorem zia {p:ℕ} [NeZero p] (a b c:ZMod p)
    (hab:a ≠ b) (hac:a ≠ c) (hbc:b ≠ c) :
    (∑ x:ZMod p,zaa (1/2) a x*zaa (1/2) b x *
      zaa (1/2) c x)/(p:ℝ)=1 - 3/(2*(p:ℝ)):=by
  rw [zjV _ _ _ a b c hab hac hbc,ZMod.card]
  have hp:(p:ℝ) ≠ 0:=by exact_mod_cast (NeZero.ne p)
  field_simp
  ring
theorem zgH {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι → ℕ) [∀ i,NeZero (m i)]
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (f : ∀ i,ZMod (m i) → ℝ) :
    (∑ n ∈ range (∏ i,m i),∏ i,f i (n:ZMod (m i))) /
      (∏ i,(m i:ℝ)) = ∏ i,(∑ x:ZMod (m i),f i x)/(m i:ℝ):=by
  rw [zdf m (fun i => NeZero.pos (m i)) hcop f,prod_div_distrib]
theorem zhX {p:ℕ} [Fact p.Prime]
    (a b c j:ZMod p) (ha:a ≠ 0) (hb:b ≠ 0) (hc:c ≠ 0)
    (hj:j ≠ 0) (he:a=b+j*c) :
    (0:ZMod p) ≠ -j ∧ (0:ZMod p) ≠ b/c ∧ -j ≠ b/c:=by
  refine ⟨by simpa using hj,Ne.symm (div_ne_zero hb hc),?_⟩
  intro h
  have hmul : -j*c=b:=(eq_div_iff hc).mp h
  apply ha
  rw [he,← hmul]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zgE {d q:ℕ} [NeZero d] [NeZero q]
    (hdq:d.Coprime q) (f:ZMod d → ℝ) (g:ZMod q → ℝ) :
    (∑ x:ZMod (d*q),f (x.val:ZMod d)*g (x.val:ZMod q)) /
        ((d:ℝ)*q) =
      ((∑ x:ZMod d,f x)/d)*((∑ x:ZMod q,g x)/q):=by
  let e:=ZMod.chineseRemainder hdq
  have he (x:ZMod (d*q)):e x=((x.val:ZMod d),(x.val:ZMod q)):=by
    have h:=map_natCast e x.val
    rw [ZMod.natCast_zmod_val] at h
    exact h
  have hs:=e.toEquiv.sum_comp (fun y:ZMod d × ZMod q => f y.1*g y.2)
  change (∑ x,f (e x).1*g (e x).2) = _ at hs
  simp only [he,Fintype.sum_prod_type,← mul_sum,← sum_mul] at hs
  rw [hs]
  ring
theorem ziU (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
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
  have hr:=zbX
    (fun x:ZMod (∏ p ∈ P,p) => ((∏ p:P,f p (x.val:ZMod p.val):ℝ):ℂ))
  have hsum:(∑ x:ZMod (∏ p ∈ P,p),∏ p:P,f p (x.val:ZMod p.val)) =
      ∑ n ∈ range (∏ p ∈ P,p),∏ p:P,f p (n:ZMod p.val):=by
    have hn (n:ℕ) (hn:n ∈ range (∏ p ∈ P,p)) :
        (n:ZMod (∏ p ∈ P,p)).val=n:=
      ZMod.val_natCast_of_lt (mem_range.mp hn)
    have hr' : (∑ x:ZMod (∏ p ∈ P,p),∏ p:P,f p (x.val:ZMod p.val)) =
      ∑ n ∈ range (∏ p ∈ P,p),∏ p:P,
        f p ((n:ZMod (∏ p ∈ P,p)).val:ZMod p.val):=by exact_mod_cast hr
    rw [hr']
    exact sum_congr rfl (fun n hn' => by rw [hn n hn'])
  rw [hsum,← P.prod_coe_sort (fun p:ℕ => p),
    ← P.prod_coe_sort (fun p:ℕ => (p:ℝ))]
  exact zgH (fun p:P => p.val) hpq f
open Classical in
theorem zgD (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    {d:ℕ} [NeZero d] [NeZero (∏ p ∈ P,p)] [∀ p:P,NeZero p.val]
    (hcop:d.Coprime (∏ p ∈ P,p)) (r:ZMod d)
    (a b c : ∀ p:P,ZMod p.val)
    (hab : ∀ p,a p ≠ b p) (hac : ∀ p,a p ≠ c p) (hbc : ∀ p,b p ≠ c p) :
    (∑ x:ZMod (d * ∏ p ∈ P,p),
      (if (x.val:ZMod d)=r then (1:ℝ) else 0) *
      ∏ p:P,zaa (1/2) (a p) (x.val:ZMod p.val) *
        zaa (1/2) (b p) (x.val:ZMod p.val) *
        zaa (1/2) (c p) (x.val:ZMod p.val)) /
        ((d:ℝ) * ∏ p ∈ P,(p:ℝ)) =
      (1/(d:ℝ)) * ∏ p ∈ P,(1 - 3/(2*(p:ℝ))):=by
  let q:=∏ p ∈ P,p
  let:NeZero q:=⟨prod_ne_zero_iff.mpr (fun p hp => (hP p hp).ne_zero)⟩
  let : ∀ p:P,NeZero p.val:=fun p => ⟨(hP p p.property).ne_zero⟩
  let f (p:P) (x:ZMod p.val):=
    zaa (1/2) (a p) x*zaa (1/2) (b p) x *
      zaa (1/2) (c p) x
  have hred (x:ZMod (d*q)) (p:P) :
      (((x.val:ZMod q).val:ℕ):ZMod p.val)=(x.val:ZMod p.val):=by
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
  have h:=zgE hcop
    (fun x:ZMod d => if x=r then (1:ℝ) else 0)
    (fun x:ZMod q => ∏ p:P,f p (x.val:ZMod p.val))
  simp only [hprod,sum_ite_eq',mem_univ,ite_true] at h
  have hp:=ziU P hP f
  simp only [f,zia _ _ _ (hab _) (hac _) (hbc _)] at hp
  simp only [f,q,Nat.cast_prod] at h
  rw [hp] at h
  rw [P.prod_coe_sort (fun p:ℕ => 1 - 3/(2*(p:ℝ)))] at h
  simpa only [f,q,Nat.cast_prod] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zhW {K:Type*} [Field K]
    (a b c j m l₁ l₂ n:K) (ha:a ≠ 0) (hb:b ≠ 0) (hc:c ≠ 0)
    (hn:n=b*l₁) (hj:n+j=a*l₂) (hm:c*n=a*b*m+b) :
    zaa (1/2) 0 m*zaa (1/2) 0 l₁*zaa (1/2) 0 l₂ =
      zaa (1/2) 0 n*zaa (1/2) (-j) n *
        zaa (1/2) (b/c) n:=by
  classical
  have h₁:l₁=0 ↔ n=0:=by
    rw [hn,mul_eq_zero]
    simp [hb]
  have h₂:l₂=0 ↔ n = -j:=by
    rw [← add_eq_zero_iff_eq_neg,hj,mul_eq_zero]
    simp [ha]
  have h₃:m=0 ↔ n=b/c:=by
    rw [eq_div_iff hc]
    constructor
    · intro h
      rw [h,mul_zero,zero_add] at hm
      simpa only [mul_comm] using hm
    · intro h
      have hz:a*b*m=0:=by linear_combination -hm+h
      exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero ha hb)
  simp only [zaa,h₁,h₂,h₃]
  ring
open Classical in
theorem zfs (B:ℕ) (G:Finset ℕ)
    (hG:G ⊆ zab B) (m l₁ l₂:ℕ) :
    zao B m*zao B l₁ *
      zao B l₂ ≤
    (zaf B^(1/2:ℝ))^3 *
      ∏ p ∈ G,(if p ∣ m then (1/2:ℝ) else 1) *
        (if p ∣ l₁ then (1/2:ℝ) else 1) *
        (if p ∣ l₂ then (1/2:ℝ) else 1):=by
  let f (p:ℕ):=(if p ∣ m then (1/2:ℝ) else 1) *
    (if p ∣ l₁ then (1/2:ℝ) else 1)*(if p ∣ l₂ then (1/2:ℝ) else 1)
  have hf0 (p:ℕ):0≤f p:=by dsimp [f]; positivity
  have hf1 (p:ℕ):f p≤1:=by
    dsimp [f]
    split_ifs <;> norm_num
  have he:zao B m*zao B l₁ *
      zao B l₂ =
      (zaf B^(1/2:ℝ))^3 * ∏ p ∈ zab B,f p:=by
    simp only [zdE,f,prod_mul_distrib]
    ring
  rw [he]
  have hR:0≤zaf B:=by unfold zaf; positivity
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Real.rpow_nonneg hR _) _)
  exact prod_le_prod_of_subset_of_le_one hG (fun p _ => hf0 p) (fun p _ _ => hf1 p)
open Classical in
theorem zhV (B:ℕ) (G:Finset ℕ)
    (hG:G ⊆ zab B) (a b c m l₁ l₂ n:ℕ) (j:ℤ)
    (ha : ∀ p ∈ G,¬ p ∣ a) (hb : ∀ p ∈ G,¬ p ∣ b) (hc : ∀ p ∈ G,¬ p ∣ c)
    (hn:n=b*l₁) (hj:(n:ℤ)+j=a*l₂) (hm:c*n=a*b*m+b) :
    zao B m*zao B l₁ *
      zao B l₂ ≤
      (zaf B^(1/2:ℝ))^3 * ∏ p ∈ G,
        zaa (1/2) (0:ZMod p) (n:ZMod p) *
        zaa (1/2) (-(j:ZMod p)) (n:ZMod p) *
        zaa (1/2) ((b:ZMod p)*(c:ZMod p)⁻¹) (n:ZMod p):=by
  apply (zfs B G hG m l₁ l₂).trans_eq
  congr 1
  apply prod_congr rfl
  intro p hp
  let:Fact p.Prime:=⟨zak B p (hG hp)⟩
  have hne (x:ℕ) (hx : ¬ p ∣ x):(x:ZMod p) ≠ 0:=by
    exact fun h => hx ((ZMod.natCast_eq_zero_iff x p).mp h)
  have hn' : (n:ZMod p)=(b:ZMod p)*(l₁:ZMod p):=by
    simpa only [Nat.cast_mul] using congrArg (fun x:ℕ => (x:ZMod p)) hn
  have hj' : (n:ZMod p)+(j:ZMod p)=(a:ZMod p)*(l₂:ZMod p):=by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast] using
      congrArg (fun x:ℤ => (x:ZMod p)) hj
  have hm' : (c:ZMod p)*(n:ZMod p) =
      (a:ZMod p)*(b:ZMod p)*(m:ZMod p)+(b:ZMod p):=by
    simpa only [Nat.cast_mul,Nat.cast_add] using congrArg (fun x:ℕ => (x:ZMod p)) hm
  have h:=zhW (a:ZMod p) b c j m l₁ l₂ n
    (hne a (ha p hp)) (hne b (hb p hp)) (hne c (hc p hp)) hn' hj' hm'
  simpa only [zaa,ZMod.natCast_eq_zero_iff,div_eq_mul_inv] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zhY :
    ∀ᶠ B:ℕ in atTop,∀ S:Finset ℕ,S ⊆ zab B →
      (∏ p ∈ S,p:ℕ)≤Real.exp (10*(B:ℝ)) →
      (∏ p ∈ S,(1-(1/2:ℝ)/p)⁻¹)≤Real.exp 1:=by
  have ht:Tendsto (fun B:ℕ => (20/Real.log 2)*
      ((B:ℝ)/(zad B:ℝ))) atTop (𝓝 0):=by
    have h:=((ziG (k:=1) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (20/Real.log 2)
    simpa only [Function.comp_def,zad,Nat.cast_pow,pow_one,mul_zero] using h
  filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 1] with B hsmall hB
  intro S hS hn
  have hP:(0:ℝ) < zad B:=by
    exact_mod_cast (pow_pos (Nat.zero_lt_of_lt hB) 1000)
  have hprime : ∀ p ∈ S,p.Prime:=fun p hp => zak B p (hS hp)
  have hcut : ∀ p ∈ S,(zad B:ℝ)≤p:=
    fun p hp => (mem_filter.mp (hS hp)).2.le
  have hlog2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hcard:(S.card:ℝ)≤10*B/Real.log 2:=by
    apply (le_div_iff₀ hlog2).mpr
    refine (zjw S hprime).trans ?_
    have hn0:(0:ℝ) < (∏ p ∈ S,p:ℕ):=by
      exact_mod_cast prod_pos (fun p hp => (hprime p hp).pos)
    simpa only [Real.log_exp] using Real.log_le_log hn0 hn
  apply (zid hP (by norm_num) (by norm_num) S hprime hcut).trans
  apply Real.exp_le_exp.mpr
  calc
    2*(S.card:ℝ)/zad B≤2*(10*B/Real.log 2)/zad B:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) hP.le
    _=(20/Real.log 2)*((B:ℝ)/zad B):=by ring
    _≤1:=hsmall.le
theorem zkg (G:Finset ℕ)
    (hG : ∀ p ∈ G,p.Prime) :
    (∏ p ∈ G,(1-3/(2*(p:ℝ))))≤(zas G (1/2))^3:=by
  unfold zas
  rw [← prod_pow]
  apply Finset.prod_le_prod
  · intro p hp
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (hG p hp).two_le
    have hp0:(0:ℝ) < p:=by linarith
    have h:(3:ℝ)/(2*p)≤1:=(div_le_one (by positivity)).mpr (by linarith)
    linarith
  · intro p hp
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (hG p hp).two_le
    have hx:0≤(1/2:ℝ)/p:=by positivity
    have hx1:(1/2:ℝ)/p≤1:=(div_le_one (by linarith)).mpr (by linarith)
    have hh:=mul_nonneg (sq_nonneg ((1/2:ℝ)/p)) (show 0≤3-(1/2:ℝ)/p by linarith)
    have he:(3:ℝ)/(2*p)=3*((1/2:ℝ)/p):=by ring
    rw [he]
    nlinarith
theorem ziO {P S:Finset ℕ} (hS:S ⊆ P)
    (hP : ∀ p ∈ P,p.Prime) :
    zas (P\S) (1/2)=zas P (1/2) *
      ∏ p ∈ S,(1-(1/2:ℝ)/p)⁻¹:=by
  have hp (p:ℕ) (hp:p ∈ S):(1-(1/2:ℝ)/p) ≠ 0:=by
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (hP p (hS hp)).two_le
    have hd:(1/2:ℝ)/p < 1:=(div_lt_one (by linarith)).mpr (by linarith)
    linarith
  unfold zas
  rw [← prod_sdiff hS (f:=fun p:ℕ => 1-(1/2:ℝ)/p),prod_inv_distrib]
  rw [mul_assoc,mul_inv_cancel₀ (prod_ne_zero_iff.mpr hp),mul_one]
theorem zib
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ S:Finset ℕ,S ⊆ zab B →
      (∏ p ∈ S,p:ℕ)≤Real.exp (10*(B:ℝ)) →
      (zaf B^(1/2:ℝ))^3 *
        (∏ p ∈ zab B\S,(1-3/(2*(p:ℝ))))≤K:=by
  let C:ℝ:=(4:ℝ)^(-(1/2:ℝ))+1
  have hC:0 < C:=by unfold C; positivity
  refine ⟨(C*Real.exp 1)^3,by positivity,?_⟩
  have ht:=zfm hM (z:=1/2) (by norm_num) (by norm_num)
  filter_upwards [zhY,
    ht.eventually (Iio_mem_nhds (show (4:ℝ)^(-(1/2:ℝ)) < C by dsimp [C]; linarith)),
    eventually_gt_atTop 1] with B hS hnorm hB
  intro S hSP hprod
  have hR:=(zcd hB).le
  have hq:=(zdn (zab B) (zak B)
    (by norm_num:(0:ℝ)≤1/2) (by norm_num:(1/2:ℝ)≤1)).1
  have hsmall:zas (zab B\S) (1/2) *
      zaf B^(1/2:ℝ)≤C*Real.exp 1:=by
    rw [ziO hSP (zak B),mul_right_comm]
    exact mul_le_mul hnorm.le (hS S hSP hprod)
      (prod_nonneg (fun p hp => by
        have hp0:=(zdn {p} (by simpa using zak B p (hSP hp))
          (by norm_num:(0:ℝ)≤1/2) (by norm_num:(1/2:ℝ)≤1)).1
        simpa only [zas,prod_singleton] using inv_nonneg.mpr hp0)) hC.le
  calc
    _≤(zaf B^(1/2:ℝ))^3 *
        (zas (zab B\S) (1/2))^3:=
      mul_le_mul_of_nonneg_left (zkg _
        (fun p hp => zak B p (Finset.mem_sdiff.mp hp).1)) (by positivity)
    _=(zas (zab B\S) (1/2)*
        zaf B^(1/2:ℝ))^3:=by ring
    _≤(C*Real.exp 1)^3:=pow_le_pow_left₀
      (mul_nonneg (zdn _
        (fun p hp => zak B p (Finset.mem_sdiff.mp hp).1)
        (by norm_num:(0:ℝ)≤1/2) (by norm_num:(1/2:ℝ)≤1)).1
        (Real.rpow_nonneg hR _)) hsmall 3
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zaM (B a b c:ℕ):Finset ℕ:=
  (zab B).filter (fun p => ¬p ∣ a ∧ ¬p ∣ b ∧ ¬p ∣ c)
noncomputable def zbW (B a b c:ℕ) (j:ℤ) (n:ℕ):ℝ:=
  (zaf B^(1/2:ℝ))^3 * ∏ p ∈ zaM B a b c,
    zaa (1/2) (0:ZMod p) (n:ZMod p) *
    zaa (1/2) (-(j:ZMod p)) (n:ZMod p) *
    zaa (1/2) ((b:ZMod p)*(c:ZMod p)⁻¹) (n:ZMod p)
theorem zgJ {a b c N:ℕ} {j:ℤ}
    (B:ℕ) (ha:0 < a) (hb:0 < b) (hc:0 < c)
    (he:(a:ℤ)-b=j*c) (hcop:a.Coprime j.natAbs)
    {n:ℕ} (hn:n ∈ zaP a b c N j) :
    zao B (zal a b c n) *
      zao B (n/b) *
      zao B (((n:ℤ)+j).toNat/a) ≤
      zbW B a b c j n:=by
  obtain ⟨hm,hback⟩:=zcg ha hc he hcop hn
  obtain ⟨_,_,_,hca,hcb⟩:=mem_filter.mp hm
  obtain ⟨hqa,hqb⟩:=zdP ha hb hc he hcop hn
  have hnb:n=b*(n/b):=(Nat.mul_div_cancel' (mem_filter.mp hn).2.1).symm
  have hend:(n:ℤ)+j=((a*((b*zal a b c n+1)/c):ℕ):ℤ):=by
    have h:=zcM hc hca hcb he
    rwa [hback] at h
  have hcn:c*n=a*b*zal a b c n+b:=by
    calc
      c*n=c*(b*((a*zal a b c n+1)/c)):=
        congrArg (fun x:ℕ => c*x) hback.symm
      _=b*(c*((a*zal a b c n+1)/c)):=by ring
      _=b*(a*zal a b c n+1):=by rw [Nat.mul_div_cancel' hca]
      _ = _:=by ring
  have hend' : (n:ℤ)+j=(a:ℤ)*(((n:ℤ)+j).toNat/a:ℕ):=by
    rw [← hqb]
    exact hend
  exact zhV B (zaM B a b c)
    (filter_subset _ _) a b c _ _ _ n j
    (fun p hp => (mem_filter.mp hp).2.1)
    (fun p hp => (mem_filter.mp hp).2.2.1)
    (fun p hp => (mem_filter.mp hp).2.2.2) hnb hend' hcn
theorem zeQ (B L:ℕ) (τ C:ℝ)
    (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ)
    (hu : ∀ c,u c ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ a c,v a c ∈ Set.Icc (0:ℝ) 1)
    (a b c:ℕ) (j:ℤ) (n:ℕ) :
    zaL B L τ C u v a b c j n ≤
      (zac B c*zac B a*zac B b) *
        (zao B (zal a b c n) *
          zao B (n/b) *
          zao B (((n:ℤ)+j).toNat/a)):=by
  have hfac (d l:ℕ) (w:ℝ) (hw:w≤1) :
      (zag B L τ C d*zan B L τ C l)*w ≤
        zac B d*zao B l:=by
    apply (mul_le_of_le_one_right (mul_nonneg (zbw B L τ C d)
      (zbj B L τ C _)) hw).trans
    exact mul_le_mul (zeo B L τ C d)
      (zdA B L τ C l)
      (zbj B L τ C _) (zau B d)
  have hC:=hfac c (zal a b c n) (u c) (hu c).2
  have hA:=hfac a (n/b) (v a c) (hv a c).2
  have hB:=hfac b (((n:ℤ)+j).toNat/a) (v b c) (hv b c).2
  have hleft:0≤(u c*zag B L τ C c *
      zan B L τ C (zal a b c n)) *
      (zag B L τ C a*zan B L τ C (n/b)*v a c):=
    mul_nonneg (mul_nonneg (mul_nonneg (hu c).1 (zbw B L τ C c))
      (zbj B L τ C _))
      (mul_nonneg (mul_nonneg (zbw B L τ C a)
        (zbj B L τ C _)) (hv a c).1)
  have hA0:=mul_nonneg (mul_nonneg (zbw B L τ C a)
    (zbj B L τ C (zaI B (n/b)))) (hv a c).1
  have hC0:=mul_nonneg (zau B c)
    (zcE B (zal a b c n))
  have hB0:=mul_nonneg (zau B b)
    (zcE B (((n:ℤ)+j).toNat/a))
  have hCA:=mul_le_mul hC hA hA0 hC0
  have hCAB:=mul_le_mul_of_nonneg_right hCA hB0
  unfold zaL
  calc
    _≤((zag B L τ C c *
        zan B L τ C (zal a b c n))*u c) *
      (zag B L τ C a*zan B L τ C (n/b)*v a c) *
        (zac B b*zao B (((n:ℤ)+j).toNat/a)):=by
      have hh:=mul_le_mul_of_nonneg_left hB hleft
      exact hh.trans_eq (by ring)
    _ ≤ _:=by exact hCAB.trans_eq (by ring)
theorem zeS {B L a b c N:ℕ} (τ C:ℝ)
    (u:ℕ → ℝ) (v:ℕ → ℕ → ℝ)
    (hu : ∀ c,u c ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ a c,v a c ∈ Set.Icc (0:ℝ) 1)
    {j:ℤ} (ha:0 < a) (hb:0 < b) (hc:0 < c)
    (he:(a:ℤ)-b=j*c) (hcop:a.Coprime j.natAbs)
    {n:ℕ} (hn:n ∈ zaP a b c N j) :
    zaL B L τ C u v a b c j n ≤
      (zac B c*zac B a*zac B b) *
        zbW B a b c j n:=
  (zeQ B L τ C u v hu hv a b c j n).trans
    (mul_le_mul_of_nonneg_left (zgJ B ha hb hc he hcop hn)
      (mul_nonneg (mul_nonneg (zau B c) (zau B a))
        (zau B b)))
theorem zgK {a b c T N:ℕ} {j:ℤ}
    (ha:0 < a) (hc:0 < c) (he:(a:ℤ)-b=j*c)
    (hcop:a.Coprime j.natAbs) (hbT:b < 2*(T*c))
    {n:ℕ} (hn:n ∈ zaP a b c N j):n < 2*T*N:=by
  obtain ⟨hm,hback⟩:=zcg ha hc he hcop hn
  obtain ⟨hmN,ham,_,hca,_⟩:=mem_filter.mp hm
  have hN:0 < N:=Nat.pos_of_ne_zero (by intro h; simp [h] at hmN)
  have hcn:c*n=b*(a*zal a b c n+1):=by
    calc
      c*n=c*(b*((a*zal a b c n+1)/c)):=
        congrArg (fun x:ℕ => c*x) hback.symm
      _=b*(c*((a*zal a b c n+1)/c)):=by ring
      _ = _:=by rw [Nat.mul_div_cancel' hca]
  have h1:c*n≤b*N:=by rw [hcn]; exact Nat.mul_le_mul_left b (by omega)
  have h2:b*N < (2*(T*c))*N:=Nat.mul_lt_mul_of_pos_right hbT hN
  have hh:c*n < c*(2*T*N):=by nlinarith [h1.trans_lt h2]
  exact Nat.lt_of_mul_lt_mul_left hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zdj (a b:ℕ) (j:ℤ) (hab:a.Coprime b) :
    ZMod (a*b):=
  (ZMod.chineseRemainder hab).symm (-(j:ZMod a),0)
theorem zdl {a b:ℕ} [NeZero a] [NeZero b]
    (hab:a.Coprime b) (j:ℤ) (n:ℕ) :
    (b ∣ n ∧ (a:ℤ) ∣ (n:ℤ)+j) ↔
      (n:ZMod (a*b))=zdj a b j hab:=by
  have hn:(ZMod.chineseRemainder hab) (n:ZMod (a*b)) =
      ((n:ZMod a),(n:ZMod b)):=map_natCast _ _
  rw [zdj,← (ZMod.chineseRemainder hab).apply_eq_iff_eq]
  change _ ↔ (ZMod.chineseRemainder hab) (n:ZMod (a*b)) =
    (ZMod.chineseRemainder hab) ((ZMod.chineseRemainder hab).symm (-(j:ZMod a),0))
  rw [(ZMod.chineseRemainder hab).apply_symm_apply,hn,Prod.mk.injEq]
  rw [ZMod.natCast_eq_zero_iff,← add_eq_zero_iff_eq_neg]
  have he:(n:ZMod a)+(j:ZMod a)=((n:ℤ)+j:ℤ):=by
    simp only [Int.cast_add,Int.cast_natCast]
  rw [he,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact and_comm
open Classical in
theorem zhR {a b c:ℕ} [NeZero a] [NeZero b]
    (hab:a.Coprime b) (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    [NeZero (∏ p ∈ P,p)] [∀ p:P,NeZero p.val]
    (hcop:(a*b).Coprime (∏ p ∈ P,p)) (j:ℤ)
    (ha : ∀ p ∈ P,¬p ∣ a) (hb : ∀ p ∈ P,¬p ∣ b) (hc : ∀ p ∈ P,¬p ∣ c)
    (hj : ∀ p ∈ P,(j:ZMod p) ≠ 0) (he:(a:ℤ)=b+j*c) :
    (∑ x:ZMod (a*b*∏ p ∈ P,p),
      (if b ∣ x.val ∧ (a:ℤ) ∣ (x.val:ℤ)+j then (1:ℝ) else 0) *
      ∏ p:P,zaa (1/2) (0:ZMod p.val) (x.val:ZMod p.val) *
        zaa (1/2) (-(j:ZMod p.val)) (x.val:ZMod p.val) *
        zaa (1/2) ((b:ZMod p.val)*(c:ZMod p.val)⁻¹) (x.val:ZMod p.val)) /
        ((a:ℝ)*b*∏ p ∈ P,(p:ℝ)) =
      (1/((a:ℝ)*b)) * ∏ p ∈ P,(1-3/(2*(p:ℝ))):=by
  have hdist (p:P) :
      (0:ZMod p.val) ≠ -(j:ZMod p.val) ∧
      (0:ZMod p.val) ≠ (b:ZMod p.val)*(c:ZMod p.val)⁻¹ ∧
      -(j:ZMod p.val) ≠ (b:ZMod p.val)*(c:ZMod p.val)⁻¹:=by
    let:Fact p.val.Prime:=⟨hP p p.property⟩
    have hne (x:ℕ) (hx : ¬p.val ∣ x):(x:ZMod p.val) ≠ 0:=
      fun h => hx ((ZMod.natCast_eq_zero_iff x p.val).mp h)
    have he' : (a:ZMod p.val)=(b:ZMod p.val)+(j:ZMod p.val)*(c:ZMod p.val):=by
      simpa only [Int.cast_natCast,Int.cast_add,Int.cast_mul] using
        congrArg (fun x:ℤ => (x:ZMod p.val)) he
    simpa only [div_eq_mul_inv] using zhX (a:ZMod p.val) b c j
      (hne a (ha p p.property)) (hne b (hb p p.property)) (hne c (hc p p.property))
      (hj p p.property) he'
  have h:=zgD P hP hcop (zdj a b j hab)
    (fun p => (0:ZMod p.val)) (fun p => -(j:ZMod p.val))
    (fun p => (b:ZMod p.val)*(c:ZMod p.val)⁻¹)
    (fun p => (hdist p).1) (fun p => (hdist p).2.1) (fun p => (hdist p).2.2)
  simp_rw [← zdl hab j] at h
  simpa only [Nat.cast_mul] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
noncomputable def zbb (B a b c:ℕ) (j:ℤ) (n:ℕ):ℝ:=
  if b ∣ n ∧ (a:ℤ) ∣ (n:ℤ)+j then zbW B a b c j n else 0
noncomputable def zaU (B a b c:ℕ):ℕ:=
  a*b*∏ p ∈ zaM B a b c,p
noncomputable def zbV (B a b c:ℕ):ℝ:=
  (zaf B^(1/2:ℝ))^3 *
    ((1/((a:ℝ)*b)) * ∏ p ∈ zaM B a b c,(1-3/(2*(p:ℝ))))
theorem zeD {d q:ℕ} [NeZero q] (hd:d ∣ q) (n:ℕ) :
    (((n:ZMod q).val:ℕ):ZMod d)=(n:ZMod d):=by
  rw [ZMod.val_natCast]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  exact Nat.mod_mod_of_dvd n hd
theorem zdi {a b:ℕ} (ha:0 < a) (hb:0 < b) (B c:ℕ) :
    0 < zaU B a b c:=by
  unfold zaU
  exact Nat.mul_pos (Nat.mul_pos ha hb)
    (prod_pos (fun p hp => (zak B p (mem_filter.mp hp).1).pos))
theorem zhz (B a b c:ℕ) :
    (a*b).Coprime (∏ p ∈ zaM B a b c,p):=by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  have h:=(mem_filter.mp hp).2
  have hprime:=zak B p (mem_filter.mp hp).1
  exact Nat.Coprime.mul_left (hprime.coprime_iff_not_dvd.mpr h.1).symm
    (hprime.coprime_iff_not_dvd.mpr h.2.1).symm
theorem zhw {a b:ℕ} [NeZero a] [NeZero b]
    (hab:a.Coprime b) (B c:ℕ) (j:ℤ) (n:ℕ) :
    zbb B a b c j (n:ZMod (zaU B a b c)).val =
      zbb B a b c j n:=by
  classical
  let:NeZero (zaU B a b c):=
    ⟨(zdi (NeZero.pos a) (NeZero.pos b) B c).ne'⟩
  have habd:a*b ∣ zaU B a b c:=dvd_mul_right _ _
  have hind:=zeD habd n
  have hiff:(b ∣ (n:ZMod (zaU B a b c)).val ∧
      (a:ℤ) ∣ ((n:ZMod (zaU B a b c)).val:ℤ)+j) ↔
      (b ∣ n ∧ (a:ℤ) ∣ (n:ℤ)+j):=by
    rw [zdl hab,zdl hab,hind]
  unfold zbb
  rw [if_congr hiff rfl rfl]
  split_ifs
  · unfold zbW
    congr 1
    apply prod_congr rfl
    intro p hp
    have hpd:p ∣ zaU B a b c:=
      (dvd_prod_of_mem id hp).trans (dvd_mul_left _ _)
    rw [zeD hpd]
  · rfl
theorem zhv {a b:ℕ} [NeZero a] [NeZero b]
    (hab:a.Coprime b) (B c:ℕ) (j:ℤ)
    (hj : ∀ p ∈ zaM B a b c,(j:ZMod p) ≠ 0)
    (he:(a:ℤ)=b+j*c) :
    letI:NeZero (zaU B a b c):=
      ⟨(zdi (NeZero.pos a) (NeZero.pos b) B c).ne'⟩
    (∑ x:ZMod (zaU B a b c),zbb B a b c j x.val) /
      (zaU B a b c:ℝ)=zbV B a b c:=by
  classical
  let G:=zaM B a b c
  have hG : ∀ p ∈ G,p.Prime:=fun p hp => zak B p (mem_filter.mp hp).1
  let:NeZero (∏ p ∈ G,p):=⟨prod_ne_zero_iff.mpr (fun p hp => (hG p hp).ne_zero)⟩
  let : ∀ p:G,NeZero p.val:=fun p => ⟨(hG p p.property).ne_zero⟩
  have hm:=zhR hab G hG (zhz B a b c) j
    (fun p hp => (mem_filter.mp hp).2.1)
    (fun p hp => (mem_filter.mp hp).2.2.1)
    (fun p hp => (mem_filter.mp hp).2.2.2) hj he
  have hprod (n:ℕ) :
      (∏ p:G,zaa (1/2) (0:ZMod p.val) (n:ZMod p.val) *
        zaa (1/2) (-(j:ZMod p.val)) (n:ZMod p.val) *
        zaa (1/2) ((b:ZMod p.val)*(c:ZMod p.val)⁻¹) (n:ZMod p.val)) =
      ∏ p ∈ G,zaa (1/2) (0:ZMod p) (n:ZMod p) *
        zaa (1/2) (-(j:ZMod p)) (n:ZMod p) *
        zaa (1/2) ((b:ZMod p)*(c:ZMod p)⁻¹) (n:ZMod p):=
    G.prod_coe_sort (fun p:ℕ => zaa (1/2) (0:ZMod p) (n:ZMod p) *
      zaa (1/2) (-(j:ZMod p)) (n:ZMod p) *
      zaa (1/2) ((b:ZMod p)*(c:ZMod p)⁻¹) (n:ZMod p))
  simp_rw [hprod] at hm
  unfold zbb zbW zaU zbV
  have hid (n:ℕ) :
      (if b ∣ n ∧ (a:ℤ) ∣ (n:ℤ)+j then
        (zaf B^(1/2:ℝ))^3 *
          ∏ p ∈ G,zaa (1/2) (0:ZMod p) (n:ZMod p) *
            zaa (1/2) (-(j:ZMod p)) (n:ZMod p) *
            zaa (1/2) ((b:ZMod p)*(c:ZMod p)⁻¹) (n:ZMod p)
        else 0) =
      (zaf B^(1/2:ℝ))^3 *
        ((if b ∣ n ∧ (a:ℤ) ∣ (n:ℤ)+j then (1:ℝ) else 0) *
          ∏ p ∈ G,zaa (1/2) (0:ZMod p) (n:ZMod p) *
            zaa (1/2) (-(j:ZMod p)) (n:ZMod p) *
            zaa (1/2) ((b:ZMod p)*(c:ZMod p)⁻¹) (n:ZMod p)):=by
    split_ifs <;> simp
  simp_rw [show zaM B a b c=G from rfl,hid]
  rw [← mul_sum,mul_div_assoc]
  simpa only [Nat.cast_mul,Nat.cast_prod] using congrArg
    (fun t:ℝ => (zaf B^(1/2:ℝ))^3*t) hm
theorem zhu {a b:ℕ} [NeZero a] [NeZero b]
    (hab:a.Coprime b) (B c:ℕ) (j:ℤ)
    (hj : ∀ p ∈ zaM B a b c,(j:ZMod p) ≠ 0)
    (he:(a:ℤ)=b+j*c) :
    Tendsto (fun N:ℕ => (∑ n ∈ range N,zbb B a b c j n)/(N:ℝ))
      atTop (𝓝 (zbV B a b c)):=by
  let:NeZero (zaU B a b c):=
    ⟨(zdi (NeZero.pos a) (NeZero.pos b) B c).ne'⟩
  have h:=zcO
    (fun x:ZMod (zaU B a b c) => zbb B a b c j x.val) 1
  simpa only [pow_one,zhw hab,
    zhv hab B c j hj he] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zhT {B a b c:ℕ} {j:ℤ}
    (hj:j ≠ 0) (hsmall:j.natAbs≤zad B) :
    ∀ p ∈ zaM B a b c,(j:ZMod p) ≠ 0:=by
  intro p hp hz
  have hdiv:=(ZMod.intCast_zmod_eq_zero_iff_dvd j p).mp hz
  have hnat:p ∣ j.natAbs:=Int.natCast_dvd.mp hdiv
  have hle:=Nat.le_of_dvd (Int.natAbs_pos.mpr hj) hnat
  have hpgt:zad B < p:=by
    exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2
  omega
theorem zhQ {B a b c:ℕ}
    (ha:0 < a) (hb:0 < b) (hc:0 < c) :
    (∏ p ∈ zab B\zaM B a b c,p)≤a*b*c:=by
  have hprime : ∀ p ∈ zab B\zaM B a b c,p.Prime:=
    fun p hp => zak B p (Finset.mem_sdiff.mp hp).1
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos ha hb) hc)
  apply (zej _ hprime _).mpr
  intro p hp
  have hnot:=(Finset.mem_sdiff.mp hp).2
  by_cases hpa:p ∣ a
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpa b) c
  by_cases hpb:p ∣ b
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpb a) c
  by_cases hpc:p ∣ c
  · exact dvd_mul_of_dvd_right hpc (a*b)
  exact False.elim (hnot (mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,hpa,hpb,hpc⟩))
theorem zhy (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,
      ∀ a b c:ℕ,0 < a → 0 < b → 0 < c →
      (a:ℝ)*b*c≤Real.exp (10*(B:ℝ)) →
        zbV B a b c≤K/((a:ℝ)*b):=by
  obtain ⟨K,hK,hbound⟩:=zib hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with B hB
  intro a b c ha hb hc hsize
  let S:=zab B\zaM B a b c
  have hS:S ⊆ zab B:=sdiff_subset
  have hprod:(∏ p ∈ S,p:ℕ)≤Real.exp (10*(B:ℝ)):=by
    have h:=zhQ (B:=B) ha hb hc
    have h' : ((∏ p ∈ S,p:ℕ):ℝ)≤(a:ℝ)*b*c:=by exact_mod_cast h
    exact h'.trans hsize
  have hSG:zab B\S=zaM B a b c:=
    Finset.sdiff_sdiff_eq_self (filter_subset _ _)
  have h:=hB S hS hprod
  rw [hSG] at h
  unfold zbV
  calc
    _=((zaf B^(1/2:ℝ))^3 *
        ∏ p ∈ zaM B a b c,(1-3/(2*(p:ℝ))))/((a:ℝ)*b):=by ring
    _≤K/((a:ℝ)*b):=div_le_div_of_nonneg_right h (by positivity)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem zgA
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C ∧ ∀ B Z j u v w x:ℕ,1 < B → 2≤Z →
      zad B≤Z → δ*B≤Real.log Z → j ≠ 0 → u≤v → w≤x →
      (∑ b ∈ Ico u v,∑ c ∈ Ico w x,
        zac B b*zac B c*zac B (b+j*c)) ≤
      C*((v:ℝ) - u)*((x:ℝ) - w)*zai 24 j +
        zaw B^3 *
          (2*(((v:ℝ) - u)+((x:ℝ) - w)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^3):=by
  obtain ⟨C,hC,hsieve⟩:=zkf hFord hM
  obtain ⟨M,hM0,hnorm⟩:=zgy hM hδ
  refine ⟨C*M^3,by positivity,?_⟩
  intro B Z j u v w x hB hZ hPZ hlog hj huv hwx
  have hnormal:=hnorm B Z hB hPZ hlog
  have hpow:=pow_le_pow_left₀
    (mul_nonneg (zbu B) (zew _ _)) hnormal 3
  have hP (p:ℕ) (hp:p ∈ zaQ Z):p.Prime ∧ p≤Z ∧ 6≤p:=by
    obtain ⟨hpZ,hp6⟩:=mem_filter.mp hp
    obtain ⟨hpZ,hpp⟩:=Nat.mem_primesLE.mp hpZ
    exact ⟨hpp,hpZ,hp6⟩
  have hs:=hsieve (zaQ Z) (zbc (zad B)) j u v w x Z hj
    huv hwx hZ hP (fun p _ => zdu _ p)
  have hprod:(∏ p ∈ zaQ Z,(1 - (1 - zbc (zad B) p)/p)) =
      zbx (zad B) Z:=rfl
  rw [hprod] at hs
  have harea:0≤((v:ℝ) - u)*((x:ℝ) - w)*zai 24 j:=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast huv))
      (sub_nonneg.mpr (by exact_mod_cast hwx)))
      (zero_le_one.trans (zeA (by norm_num) j))
  calc
    _ ≤ ∑ b ∈ Ico u v,∑ c ∈ Ico w x,
        zaw B^3 *
          zco (zaQ Z) (zbc (zad B)) j b c:=
      sum_le_sum (fun b _ => sum_le_sum (fun c _ => zgB B Z j b c))
    _=zaw B^3 *
        (∑ b ∈ Ico u v,∑ c ∈ Ico w x,
          zco (zaQ Z) (zbc (zad B)) j b c):=by
      simp_rw [mul_sum]
    _≤zaw B^3 *
        (C*((v:ℝ) - u)*((x:ℝ) - w) *
          zbx (zad B) Z^3*zai 24 j +
          2*(((v:ℝ) - u)+((x:ℝ) - w)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^3):=
      mul_le_mul_of_nonneg_left hs (pow_nonneg (zbu B) _)
    _ ≤ _:=by
      rw [mul_add]
      apply add_le_add (b:=C*M^3*((v:ℝ) - u)*((x:ℝ) - w)*zai 24 j) ?_ le_rfl
      calc
        _=C*(zaw B*zbx (zad B) Z)^3 *
            (((v:ℝ) - u)*((x:ℝ) - w)*zai 24 j):=by ring
        _≤C*M^3*(((v:ℝ) - u)*((x:ℝ) - w)*zai 24 j):=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) harea
        _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem zgz
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,∀ j u v w x:ℕ,
      j ≠ 0 → u≤v → w≤x →
      Real.exp (δ*B)≤(v:ℝ) - u → Real.exp (δ*B)≤(x:ℝ) - w →
      (∑ b ∈ Ico u v,∑ c ∈ Ico w x,
        zac B b*zac B c*zac B (b+j*c)) ≤
        C*((v:ℝ) - u)*((x:ℝ) - w)*zai 24 j:=by
  obtain ⟨C,hC,hbound⟩:=zgA hFord hM
    (by linarith:0 < (δ/8)/2)
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [zey (by linarith:0 < δ/8),
    zgx hδ,eventually_gt_atTop 1] with B hcut herror hB
  intro j u v w x hj huv hwx hL hH
  have h:=hbound B (zbk (δ/8) B) j u v w x hB hcut.1 hcut.2.1 hcut.2.2.1 hj huv hwx
  have herr:=herror ((v:ℝ) - u) ((x:ℝ) - w) hL hH
  have harea:0≤((v:ℝ) - u)*((x:ℝ) - w):=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast huv)) (sub_nonneg.mpr (by exact_mod_cast hwx))
  calc
    _≤C*((v:ℝ) - u)*((x:ℝ) - w)*zai 24 j +
        ((v:ℝ) - u)*((x:ℝ) - w):=h.trans (add_le_add le_rfl herr)
    _≤C*((v:ℝ) - u)*((x:ℝ) - w)*zai 24 j +
        (((v:ℝ) - u)*((x:ℝ) - w))*zai 24 j:=
      add_le_add le_rfl (le_mul_of_one_le_right harea (zeA (by norm_num) j))
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def zbF (B j:ℕ) (bc:ℕ × ℕ):ℝ:=
  (zac B bc.1*zac B bc.2 *
    zac B (bc.1+j*bc.2))/((bc.1:ℝ)*(bc.1+j*bc.2))
theorem zdW (B j:ℕ) (bc:ℕ × ℕ) :
    0≤zbF B j bc:=
  div_nonneg (mul_nonneg (mul_nonneg (zau B bc.1)
    (zau B bc.2)) (zau B (bc.1+j*bc.2)))
    (by positivity)
theorem zhs
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,
      ∀ T k j:ℕ,0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) →
      k ∈ Ico B (4*B) → j ≠ 0 →
      (∑ bc ∈ zbC T k,zbF B j bc) ≤
        (3*C/(T:ℝ))*zai 24 j:=by
  obtain ⟨C,hC,hbound⟩:=zgz hFord hM (δ:=1/2) (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,zdL] with B hB hscale
  intro T k j hT hTsize hk hj
  let q:ℕ:=2^k
  have hq:0 < q:=by dsimp [q]; positivity
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hqr:(0:ℝ) < q:=by exact_mod_cast hq
  have hlow:Real.exp ((1/2:ℝ)*B)≤(q:ℝ):=(hscale T k hTsize hk).1
  have huv:T*q≤4*T*q:=by nlinarith
  have hwx:q≤2*q:=by omega
  have hlong₁:Real.exp ((1/2:ℝ)*B)≤(4*T*q:ℕ) - (T*q:ℝ):=by
    push_cast
    have hT1:(1:ℝ)≤T:=by exact_mod_cast hT
    nlinarith
  have hlong₂:Real.exp ((1/2:ℝ)*B)≤(2*q:ℕ) - (q:ℝ):=by
    push_cast
    linarith
  have hb:=hB j (T*q) (4*T*q) q (2*q) hj huv hwx (by simpa only [Nat.cast_mul] using hlong₁) hlong₂
  have hD:(0:ℝ) < (T*q:ℝ)^2:=sq_pos_of_pos (mul_pos hTr hqr)
  calc
    _≤(∑ bc ∈ zbC T k,
        zac B bc.1*zac B bc.2 *
          zac B (bc.1+j*bc.2))/(T*q:ℝ)^2:=by
      rw [sum_div]
      apply sum_le_sum
      intro bc hbc
      have hbc':=mem_Ico.mp (mem_product.mp hbc).1
      have hlo:(T*q:ℝ)≤bc.1:=by exact_mod_cast hbc'.1
      have hhi:(T*q:ℝ)≤(bc.1+j*bc.2:ℕ):=by
        exact_mod_cast (hbc'.1.trans (Nat.le_add_right _ _))
      have hden:(T*q:ℝ)^2≤(bc.1:ℝ)*(bc.1+j*bc.2:ℕ):=by
        simpa only [pow_two] using mul_le_mul hlo hhi (mul_pos hTr hqr).le
          (by positivity:(0:ℝ)≤bc.1)
      simp only [Nat.cast_add,Nat.cast_mul] at hden
      exact div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg (zau B bc.1)
          (zau B bc.2)) (zau B (bc.1+j*bc.2))) hD hden
    _≤(C*((4*T*q:ℕ)-(T*q:ℝ))*((2*q:ℕ)-(q:ℝ))*zai 24 j) /
        (T*q:ℝ)^2:=by
      apply div_le_div_of_nonneg_right _ hD.le
      simpa only [zbC,q,sum_product,Nat.cast_mul,Nat.cast_ofNat] using hb
    _=(3*C/(T:ℝ))*zai 24 j:=by
      push_cast
      field_simp
      ring
theorem zht
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,
      ∀ T j:ℕ,0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) → j ≠ 0 →
      (∑ bc ∈ zbt B T,zbF B j bc) ≤
        C*(B:ℝ)/(T:ℝ)*zai 24 j:=by
  obtain ⟨C,hC,hbox⟩:=zhs hFord hM
  refine ⟨9*C,by positivity,?_⟩
  filter_upwards [hbox] with B hB
  intro T j hT hTsize hj
  calc
    _ ≤ ∑ bc ∈ zdc B T,zbF B j bc:=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun bc _ _ => zdW B j bc)
    _ = ∑ k ∈ Ico B (4*B),
        ∑ bc ∈ zbC T k,zbF B j bc:=by
      apply sum_biUnion
      intro k hk l hl hkl
      exact zgo T hkl
    _ ≤ ∑ _k ∈ Ico B (4*B),(3*C/(T:ℝ))*zai 24 j:=
      sum_le_sum (fun k hk => hB T k j hT hTsize hk hj)
    _=(9*C)*(B:ℝ)/(T:ℝ)*zai 24 j:=by
      have hcard:(Ico B (4*B)).card=3*B:=by simp; omega
      rw [sum_const,hcard,nsmul_eq_mul]
      push_cast
      ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zhE (B a b c:ℕ) (j:ℤ) (n:ℕ) :
    0≤zbW B a b c j n:=by
  unfold zbW
  apply mul_nonneg
  · have hR:0≤zaf B:=by unfold zaf; positivity
    exact pow_nonneg (Real.rpow_nonneg hR _) _
  · exact prod_nonneg (fun p _ => mul_nonneg
      (mul_nonneg (zbH _ _ (by norm_num))
        (zbH _ _ (by norm_num))) (zbH _ _ (by norm_num)))
theorem zhx (B a b c:ℕ) (j:ℤ) (n:ℕ) :
    0≤zbb B a b c j n:=by
  classical
  unfold zbb
  split_ifs
  · exact zhE B a b c j n
  · rfl
theorem zhD {B L T a b c:ℕ} (τ C:ℝ)
    (u:ℕ → ℝ) (hu : ∀ d,u d ∈ Set.Icc (0:ℝ) 1)
    {j:ℤ} (ha:0 < a) (hb:0 < b) (hc:0 < c)
    (he:(a:ℤ)-b=j*c) (hcop:a.Coprime j.natAbs) (N:ℕ) :
    (∑ n ∈ zaP a b c N j,
      zaL B L τ C u (zaj T) a b c j n) ≤
    (zac B c*zac B a*zac B b) *
      ∑ n ∈ range (2*T*N),zbb B a b c j n:=by
  classical
  let w:=zaL B L τ C u (zaj T) a b c j
  let E:=zaP a b c N j
  have hsupport (n:ℕ) (hn:n ∈ E) (hw:w n ≠ 0):n < 2*T*N:=by
    have hv:zaj T b c ≠ 0:=by
      intro hv
      apply hw
      simp only [w,zaL,hv,mul_zero]
    exact zgK ha hc he hcop (zdv hv).2 hn
  have hfilter:(∑ n ∈ E,w n) = ∑ n ∈ E.filter (fun n => n < 2*T*N),w n:=by
    rw [sum_filter]
    apply sum_congr rfl
    intro n hn
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (hsupport n hn hne)
  rw [show (∑ n ∈ zaP a b c N j,
      zaL B L τ C u (zaj T) a b c j n) =
      ∑ n ∈ E.filter (fun n => n < 2*T*N),w n from hfilter]
  rw [mul_sum]
  apply (sum_le_sum (fun n hn => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg (fun n hn => mem_range.mpr (mem_filter.mp hn).2)
      (fun n _ _ => mul_nonneg (mul_nonneg (mul_nonneg (zau B c)
        (zau B a)) (zau B b))
        (zhx B a b c j n)))
  have hn':=(mem_filter.mp hn).1
  have hbnd:=zeS (B:=B) (L:=L) τ C u (zaj T)
    hu (fun _ _ => zbK _) ha hb hc he hcop hn'
  have hcong:=(mem_filter.mp hn').2
  have hcong' : b ∣ n ∧ (a:ℤ) ∣ (n:ℤ)+j:=⟨hcong.1,hcong.2.1⟩
  simpa only [w,zbb,if_pos hcong'] using hbnd
theorem zii {f:ℕ → ℝ} {μ:ℝ}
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
theorem zhC {a b T:ℕ} [NeZero a] [NeZero b]
    (hT:0 < T) (hab:a.Coprime b) (B c:ℕ) (j:ℤ)
    (hj : ∀ p ∈ zaM B a b c,(j:ZMod p) ≠ 0)
    (he:(a:ℤ)=b+j*c) :
    Tendsto (fun N:ℕ =>
      (zac B c*zac B a*zac B b) *
        (∑ n ∈ range (2*T*N),zbb B a b c j n)/(N:ℝ))
      atTop (𝓝 ((zac B c*zac B a*zac B b) *
        (2*(T:ℝ))*zbV B a b c)):=by
  have h:=(zii (zhu hab B c j hj he)
    (Nat.mul_pos (by norm_num:0 < 2) hT)).const_mul
      (zac B c*zac B a*zac B b)
  simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc,mul_assoc] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def zcl (i:zaC):ℕ × ℕ:=
  (∏ p ∈ i.2.2,p,∏ p ∈ i.1,p)
open Classical in
noncomputable def zaR (B T:ℕ) (j:ℤ):Finset zaC:=
  (zaN B T).filter (fun i => zap i=j ∧
    (∏ p ∈ i.2.1,p,∏ p ∈ i.1,p) ∈ zbt B T ∧
    zcl i ∈ zbt B T)
theorem zbT {B T:ℕ} {i:zaC}
    (hi:i ∈ zaN B T) :
    i.1 ⊆ zab B ∧ i.2.1 ⊆ zab B ∧ i.2.2 ⊆ zab B:=by
  classical
  have h:=mem_product.mp (mem_filter.mp hi).1
  exact ⟨mem_powerset.mp h.1,mem_powerset.mp (mem_product.mp h.2).1,
    mem_powerset.mp (mem_product.mp h.2).2⟩
theorem zhO {B T j:ℕ} {i:zaC}
    (hi:i ∈ zaR B T (j:ℤ)) :
    (∏ p ∈ i.2.1,p)=(∏ p ∈ i.2.2,p)+j*(∏ p ∈ i.1,p):=by
  classical
  have h:=(mem_filter.mp (mem_filter.mp hi).1).2.2.2.2.1
  change ((∏ p ∈ i.2.1,p:ℕ):ℤ)-(∏ p ∈ i.2.2,p:ℕ) =
    zap i*(∏ p ∈ i.1,p:ℕ) at h
  rw [(mem_filter.mp hi).2.1] at h
  have h' : ((∏ p ∈ i.2.1,p:ℕ):ℤ) =
      (∏ p ∈ i.2.2,p:ℕ)+(j:ℤ)*(∏ p ∈ i.1,p:ℕ):=by linarith
  exact_mod_cast h'
theorem zhF {B T:ℕ} (j:ℤ) :
    Set.InjOn zcl (zaR B T j:Set zaC):=by
  classical
  intro i hi k hk hik
  have hi':=(mem_filter.mp hi).1
  have hk':=(mem_filter.mp hk).1
  have his:=zbT hi'
  have hks:=zbT hk'
  have hD:(∏ p ∈ i.1,p) = ∏ p ∈ k.1,p:=congrArg Prod.snd hik
  have hE:(∏ p ∈ i.2.2,p) = ∏ p ∈ k.2.2,p:=congrArg Prod.fst hik
  have hei:=(mem_filter.mp hi').2.2.2.2.1
  have hek:=(mem_filter.mp hk').2.2.2.2.1
  change ((∏ p ∈ i.2.1,p:ℕ):ℤ)-(∏ p ∈ i.2.2,p:ℕ) =
    zap i*(∏ p ∈ i.1,p:ℕ) at hei
  change ((∏ p ∈ k.2.1,p:ℕ):ℤ)-(∏ p ∈ k.2.2,p:ℕ) =
    zap k*(∏ p ∈ k.1,p:ℕ) at hek
  rw [(mem_filter.mp hi).2.1,hD,hE] at hei
  rw [(mem_filter.mp hk).2.1] at hek
  have hA:(∏ p ∈ i.2.1,p) = ∏ p ∈ k.2.1,p:=by
    have h:((∏ p ∈ i.2.1,p:ℕ):ℤ)=(∏ p ∈ k.2.1,p:ℕ):=by linarith
    exact_mod_cast h
  apply Prod.ext
  · exact zcx (zak B) his.1 hks.1 hD
  · exact Prod.ext (zcx (zak B) his.2.1 hks.2.1 hA)
      (zcx (zak B) his.2.2 hks.2.2 hE)
theorem zhK {B T j:ℕ} :
    (∑ i ∈ zaR B T (j:ℤ),
      (zac B (∏ p ∈ i.1,p)*zac B (∏ p ∈ i.2.1,p) *
        zac B (∏ p ∈ i.2.2,p)) /
          (((∏ p ∈ i.2.1,p:ℕ):ℝ)*(∏ p ∈ i.2.2,p:ℕ))) ≤
      ∑ bc ∈ zbt B T,zbF B j bc:=by
  classical
  have hinj:=zhF (B:=B) (T:=T) (j:ℤ)
  have hsub:(zaR B T (j:ℤ)).image zcl ⊆
      zbt B T:=by
    intro bc hbc
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hbc
    exact (mem_filter.mp hi).2.2.2
  calc
    _ = ∑ i ∈ zaR B T (j:ℤ),
        zbF B j (zcl i):=by
      apply sum_congr rfl
      intro i hi
      rw [zhO hi]
      unfold zbF zcl
      push_cast
      ring
    _ = ∑ bc ∈ (zaR B T (j:ℤ)).image zcl,
        zbF B j bc:=(sum_image hinj).symm
    _ ≤ _:=sum_le_sum_of_subset_of_nonneg hsub
      (fun bc _ _ => zdW B j bc)
theorem zhJ
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,
      ∀ T j:ℕ,0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) → j ≠ 0 →
      (∑ i ∈ zaR B T (j:ℤ),
        (zac B (∏ p ∈ i.1,p)*zac B (∏ p ∈ i.2.1,p) *
          zac B (∏ p ∈ i.2.2,p)) /
            (((∏ p ∈ i.2.1,p:ℕ):ℝ)*(∏ p ∈ i.2.2,p:ℕ))) ≤
        C*(B:ℝ)/(T:ℝ)*zai 24 j:=by
  obtain ⟨C,hC,hbound⟩:=zht hFord hM
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with B hB
  intro T j hT hTs hj
  exact zhK.trans (hB T j hT hTs hj)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zhH {B L T:ℕ} (hB:0 < B) (hT:0 < T)
    (τ C:ℝ) {i:zaC} {j:ℤ}
    (hi:i ∈ zaN B T) (hlag:zap i=j)
    {n:ℕ} (hw:zbp B L τ C T i n ≠ 0) :
    i ∈ zaR B T j:=by
  classical
  let a:=∏ p ∈ i.2.1,p
  let b:=∏ p ∈ i.2.2,p
  let c:=∏ p ∈ i.1,p
  have hzero (hu:zaB B c=0):False:=by
    apply hw
    simp only [zbp,zaL]
    change (zaB B c*_*_)*_*_=0
    rw [hu,zero_mul,zero_mul,zero_mul,zero_mul]
  have hza (hu:zaj T a c=0):False:=by
    apply hw
    simp only [zbp,zaL]
    change _*(_*_*zaj T a c)*_=0
    rw [hu,mul_zero,mul_zero,zero_mul]
  have hzb (hu:zaj T b c=0):False:=by
    apply hw
    simp only [zbp,zaL]
    change _*(_*_*zaj T b c)=0
    rw [hu,mul_zero,mul_zero]
  have hpa:(a,c) ∈ zbt B T:=by
    by_contra hn
    have hs:=zdx hB hT a c hn
    exact (mul_ne_zero hzero hza) hs
  have hpb:(b,c) ∈ zbt B T:=by
    by_contra hn
    have hs:=zdx hB hT b c hn
    exact (mul_ne_zero hzero hzb) hs
  exact mem_filter.mpr ⟨hi,hlag,hpa,hpb⟩
theorem zhI {B T N:ℕ} {i:zaC}
    (hi:i ∈ zaN B T) {n:ℕ} (hn:n ∈ zbg N i) :
    (∏ p ∈ i.2.1,p).Coprime (∏ p ∈ i.1,p):=by
  classical
  have hs:=zbT hi
  have ha:0 < ∏ p ∈ i.2.1,p:=
    prod_pos (fun p hp => (zak B p (hs.2.1 hp)).pos)
  have hc:0 < ∏ p ∈ i.1,p:=
    prod_pos (fun p hp => (zak B p (hs.1 hp)).pos)
  have hg:=(mem_filter.mp hi).2
  have hm:=(zcg ha hc hg.2.2.2.1 hg.2.2.2.2 hn).1
  exact (zde (mem_filter.mp hm).2.2.2.1).1
open Classical in
noncomputable def zbO (B T:ℕ) (j:ℤ):Finset zaC:=
  (zaR B T j).filter fun i =>
    (∏ p ∈ i.2.1,p).Coprime (∏ p ∈ i.1,p)
theorem zhP :
    ∀ᶠ B:ℕ in atTop,∀ T:ℕ,0 < T →
      (T:ℝ)≤Real.exp ((1/10:ℝ)*B) → ∀ j:ℤ,
      ∀ i ∈ zaR B T j,
        ((∏ p ∈ i.2.1,p:ℕ):ℝ)*(∏ p ∈ i.2.2,p:ℕ)*(∏ p ∈ i.1,p:ℕ) ≤
          Real.exp (10*(B:ℝ)):=by
  filter_upwards [zeM] with B hB
  intro T hT hTs j i hi
  have h:=(mem_filter.mp hi).2
  have ha:=hB T _ _ hT hTs h.2.1
  have hb:=hB T _ _ hT hTs h.2.2
  calc
    _≤Real.exp ((16/5:ℝ)*B)*Real.exp ((16/5:ℝ)*B)*Real.exp ((16/5:ℝ)*B):=by
      gcongr
      exacts [ha.1,hb.1,ha.2]
    _=Real.exp ((48/5:ℝ)*B):=by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    _≤Real.exp (10*(B:ℝ)):=Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) B])
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zaT (S:Finset ℕ) (m:ℕ):ℝ:=
  ∑ D ∈ S.powerset.filter (fun D => D.card ≤ m),(-1:ℝ)^D.card
theorem zfZ (S:Finset ℕ) (m:ℕ) :
    zaT S m = ∑ k ∈ range (m+1),(-1:ℝ)^k*(S.card.choose k):=by
  classical
  have hf:=sum_fiberwise_of_maps_to (g:=Finset.card)
    (s:=S.powerset.filter (fun D => D.card ≤ m)) (t:=range (m+1))
    (fun D hD => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hD).2))
    (fun D => (-1:ℝ)^D.card)
  rw [zaT,← hf]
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
theorem zdb (S:Finset ℕ) (r:ℕ) :
    zaT S (2*r)=if S = ∅ then 1 else ((S.card-1).choose (2*r):ℝ):=by
  classical
  rw [zfZ]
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
theorem zdK (S:Finset ℕ) (r:ℕ):0≤zaT S (2*r):=by
  rw [zdb]
  split_ifs <;> positivity
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zga (S:Finset ℕ) (r:ℕ) :
    zaT S (2*r)≤(if S = ∅ then 1 else 0)+(4:ℝ)^S.card/(4:ℝ)^r:=by
  classical
  rw [zdb]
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
  ∑ E ∈ P.powerset,zam P g E*zaT E (2*r)
theorem zfP (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0≤g p ∧ g p≤1) {B:ℝ} (hB : ∑ p ∈ P,g p≤B) :
    brunMean P g r≤(∏ p ∈ P,(1-g p))+Real.exp (3*B)/(4:ℝ)^r:=by
  classical
  have he:(∑ E ∈ P.powerset,zam P g E*(if E = ∅ then 1 else 0)) =
      ∏ p ∈ P,(1-g p):=by
    rw [sum_eq_single ∅]
    · simp [zam]
    · intro E _ hE
      simp [hE]
    · simp
  have hm:(∑ E ∈ P.powerset,zam P g E*(4:ℝ)^E.card) =
      ∏ p ∈ P,(1+3*g p):=by
    simpa only [prod_const,show ∀ p,1-g p+g p*4=1+3*g p by intro p; ring] using
      zcZ P g (fun _ => 4)
  have hp:(∏ p ∈ P,(1+3*g p))≤Real.exp (3*B):=by
    calc
      _ ≤ ∏ p ∈ P,Real.exp (3*g p):=Finset.prod_le_prod
        (fun p hp => by linarith [(hg p hp).1])
        (fun p _ => by simpa only [add_comm] using Real.add_one_le_exp (3*g p))
      _=Real.exp (3*∑ p ∈ P,g p):=by rw [mul_sum,Real.exp_sum]
      _ ≤ _:=Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ ∑ E ∈ P.powerset,zam P g E *
        ((if E = ∅ then 1 else 0)+(4:ℝ)^E.card/(4:ℝ)^r):=by
      apply sum_le_sum
      intro E hE
      exact mul_le_mul_of_nonneg_left (zga E r)
        (zcF (mem_powerset.mp hE) hg)
    _=(∏ p ∈ P,(1-g p))+(∏ p ∈ P,(1+3*g p))/(4:ℝ)^r:=by
      simp only [mul_add,← mul_div_assoc,sum_add_distrib,← sum_div,he,hm]
    _ ≤ _:=add_le_add le_rfl (div_le_div_of_nonneg_right hp (pow_nonneg (by norm_num:(0:ℝ)≤4) r))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zdJ (P E:Finset ℕ) (m:ℕ) :
    zaT (P ∩ E) m = ∑ D ∈ P.powerset.filter (fun D => D.card ≤ m),
      if D ⊆ E then (-1:ℝ)^D.card else 0:=by
  classical
  rw [zaT,← sum_filter]
  apply sum_congr
  · ext D
    simp only [mem_filter,mem_powerset,subset_inter_iff]
    tauto
  · intros; rfl
theorem zfO (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ) :
    brunMean P g r = ∑ D ∈ P.powerset.filter (fun D => D.card≤2*r),
      (-1:ℝ)^D.card * ∏ p ∈ D,g p:=by
  classical
  have he (E:Finset ℕ) (hE:E ∈ P.powerset):E=P ∩ E:=by
    symm
    exact inter_eq_right.mpr (mem_powerset.mp hE)
  have hexp (E:Finset ℕ) (hE:E ∈ P.powerset):zaT E (2*r) =
      ∑ D ∈ P.powerset.filter (fun D => D.card≤2*r),
        if D ⊆ E then (-1:ℝ)^D.card else 0:=
    (congrArg (fun T => zaT T (2*r)) (he E hE)).trans (zdJ P E (2*r))
  unfold brunMean
  rw [sum_congr rfl (fun E hE => congrArg (fun t => zam P g E*t) (hexp E hE))]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  calc
    _=(-1:ℝ)^D.card * ∑ E ∈ P.powerset,
        if D ⊆ E then zam P g E else 0:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro E _
      split_ifs <;> ring
    _ = _:=by rw [zft P D g (mem_powerset.mp (mem_filter.mp hD).1)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zaY {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (r:ι → ℕ):Finset (ι → Finset ℕ):=by
  classical
  exact Fintype.piFinset (fun i => (P i).powerset.filter (fun D => D.card≤2*r i))
noncomputable def zax {ι:Type*} [Fintype ι] (D:ι → Finset ℕ):Finset ℕ:=
  univ.biUnion D
noncomputable def zbB {ι:Type*} [Fintype ι] (D:ι → Finset ℕ):ℝ:=
  ∏ i,(-1:ℝ)^(D i).card
theorem zct {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (D:ι → Finset ℕ):D ∈ zaY P r ↔ ∀ i,D i ⊆ P i ∧ (D i).card≤2*r i:=by
  classical
  simp only [zaY,Fintype.mem_piFinset,mem_filter,mem_powerset]
theorem zfH {ι:Type*} [Fintype ι] (D:ι → Finset ℕ) : |zbB D| = 1:=by
  simp [zbB,abs_prod,abs_pow]
theorem zdI {ι:Type*} [Fintype ι] (P D:ι → Finset ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (hD : ∀ i,D i ⊆ P i) (i:ι) :
    zax D ∩ P i=D i:=by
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
theorem zfI {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) :
    Set.InjOn zax (zaY P r:Set (ι → Finset ℕ)):=by
  intro D hD F hF he
  funext i
  rw [← zdI P D hP (fun i => (zct P r D).mp hD i |>.1),
    ← zdI P F hP (fun i => (zct P r F).mp hF i |>.1),he]
theorem zfN {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (E:Finset ℕ):zaE (zax P) E ≤
      ∏ i,zaT (P i ∩ E) (2*r i):=by
  classical
  by_cases hd:Disjoint (zax P) E
  · have he (i:ι):P i ∩ E = ∅:=by
      apply disjoint_iff_inter_eq_empty.mp
      apply disjoint_left.mpr
      intro p hp hpe
      exact disjoint_left.mp hd (mem_biUnion.mpr ⟨i,mem_univ i,hp⟩) hpe
    simp [zaE,hd,he,zdb]
  · simp only [zaE,hd,ite_false]
    exact prod_nonneg (fun i _ => zdK _ _)
theorem zfJ {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (E:Finset ℕ) :
    (∏ i,zaT (P i ∩ E) (2*r i)) =
      ∑ D ∈ zaY P r,if zax D ⊆ E then zbB D else 0:=by
  classical
  simp_rw [zdJ]
  rw [prod_univ_sum]
  unfold zaY
  apply sum_congr rfl
  intro D _
  rw [Fintype.prod_ite_zero]
  have he:(∀ i,D i ⊆ E) ↔ zax D ⊆ E:=by
    simp only [zax,biUnion_subset,mem_univ,forall_true_left]
  simp only [he,zbB]
theorem zfK {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (g:ℕ → ℝ) :
    (∑ D ∈ zaY P r,zbB D * ∏ p ∈ zax D,g p) =
      ∏ i,brunMean (P i) g (r i):=by
  classical
  simp_rw [zfO]
  rw [prod_univ_sum]
  unfold zaY
  apply sum_congr rfl
  intro D hD
  have hDP (i:ι):D i ⊆ P i:=((zct P r D).mp hD i).1
  have hd:(↑(univ:Finset ι):Set ι).PairwiseDisjoint D:=by
    intro i _ j _ hij
    exact (hP hij).mono (hDP i) (hDP j)
  rw [zax,prod_biUnion hd,zbB,← prod_mul_distrib]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zfn {P Q E:Finset ℕ} (hQP:Q ⊆ P) :
    zaE P E≤zaE Q E:=by
  classical
  by_cases h:Disjoint P E
  · simp [zaE,h,h.mono_left hQP]
  · simp only [zaE,h,ite_false]
    split_ifs <;> norm_num
theorem zfM {X ι:Type*} [Fintype X] [Fintype ι]
    (P:ι → Finset ℕ) (r:ι → ℕ) (E:X → Finset ℕ) (w:X → ℝ) :
    (∑ x,w x * ∏ i,zaT (P i ∩ E x) (2*r i)) =
      ∑ D ∈ zaY P r,zbB D*zcQ E w (zax D):=by
  classical
  simp_rw [zfJ,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [zcQ,mul_sum]
  apply sum_congr rfl
  intro x _
  split_ifs <;> ring
theorem zfL {X ι:Type*} [Fintype X] [Fintype ι]
    (Q:Finset ℕ) (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (hPQ : ∀ i,P i ⊆ Q)
    (E:X → Finset ℕ) (w:X → ℝ) (hw : ∀ x,0≤w x)
    (M z:ℝ) (g:ℕ → ℝ)
    (hcut : ∀ D ∈ zaY P r,(∏ p ∈ zax D,p:ℕ)≤z) :
    (∑ x,w x*zaE Q (E x)) ≤
      M*(∏ i,brunMean (P i) g (r i)) +
      ∑ D ∈ Q.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤z),|zaW E w M g D|:=by
  classical
  have hUQ:zax P ⊆ Q:=by
    intro p hp
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
    exact hPQ i hi
  calc
    _ ≤ ∑ x,w x * ∏ i,zaT (P i ∩ E x) (2*r i):=by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      exact (zfn hUQ).trans (zfN P r (E x))
    _=M*(∏ i,brunMean (P i) g (r i)) +
        ∑ D ∈ zaY P r,zbB D*zaW E w M g (zax D):=by
      rw [zfM,← zfK P r hP,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro D _
      rw [zaW]
      ring
    _≤M*(∏ i,brunMean (P i) g (r i)) +
        ∑ D ∈ zaY P r,|zaW E w M g (zax D)|:=by
      apply add_le_add le_rfl
      apply sum_le_sum
      intro D _
      calc
        _ ≤ |zbB D*zaW E w M g (zax D)|:=le_abs_self _
        _ = _:=by rw [abs_mul,zfH,one_mul]
    _ ≤ _:=by
      apply add_le_add le_rfl
      refine le_trans (b:=∑ D ∈ (zaY P r).image zax,
        |zaW E w M g D|) ?_ ?_
      · rw [Finset.sum_image (zfI P r hP)]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro F hF
        obtain ⟨D,hD,rfl⟩:=mem_image.mp hF
        apply mem_filter.mpr
        refine ⟨mem_powerset.mpr ?_,hcut D hD⟩
        intro p hp
        obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
        exact hPQ i (((zct P r D).mp hD i).1 hi)
      · intro D _ _
        exact abs_nonneg _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zjQ (P:Finset ℕ) (g:ℕ → ℝ)
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1) :
    (∑ p ∈ P,g p)≤Real.log (∏ p ∈ P,(1-g p)⁻¹):=by
  rw [Real.log_prod (fun p hp => inv_ne_zero (by linarith [(hg p hp).2]))]
  apply sum_le_sum
  intro p hp
  rw [Real.log_inv]
  have h:=Real.log_le_sub_one_of_pos (show 0 < 1-g p by linarith [(hg p hp).2])
  linarith
theorem zfQ (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0≤g p ∧ g p≤1):0≤brunMean P g r:=by
  classical
  apply sum_nonneg
  intro E hE
  exact mul_nonneg (zcF (mem_powerset.mp hE) hg)
    (zdK E r)
theorem zfR (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1) {B:ℝ}
    (hB:(∏ p ∈ P,(1-g p)⁻¹)≤Real.exp B) :
    brunMean P g r≤(∏ p ∈ P,(1-g p))*(1+Real.exp (4*B)/(4:ℝ)^r):=by
  have hpos:0 < ∏ p ∈ P,(1-g p):=prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hsum:(∑ p ∈ P,g p)≤B:=by
    apply (zjQ P g hg).trans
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
      zfP P g r (fun p hp => ⟨(hg p hp).1,(hg p hp).2.le⟩) hsum
    _≤(∏ p ∈ P,(1-g p))+((∏ p ∈ P,(1-g p))*Real.exp (4*B))/(4:ℝ)^r:=
      add_le_add le_rfl (div_le_div_of_nonneg_right he (by positivity))
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zgh (N:ℕ) :
    (∑ j ∈ range N,((j:ℝ)+1)/(2:ℝ)^j)=4-2*((N:ℝ)+2)/(2:ℝ)^N:=by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    push_cast
    field_simp
    ring
theorem zgi (N:ℕ) :
    (∑ j ∈ range N,((j:ℝ)+1)/(2:ℝ)^j)≤4:=by
  rw [zgh]
  have:0≤2*((N:ℝ)+2)/(2:ℝ)^N:=by positivity
  linarith
theorem zge (N:ℕ) :
    (∑ j ∈ range N,1/(4:ℝ)^(j+1))=(1-1/(4:ℝ)^N)/3:=by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    field_simp
    ring
theorem zgg (N:ℕ):(∑ j ∈ range N,1/(4:ℝ)^(j+1))≤1:=by
  rw [zge]
  have:0≤1/(4:ℝ)^N:=by positivity
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zgd {ι:Type*} [Fintype ι] (e:ι → ℝ)
    (he : ∀ i,0≤e i):(∏ i,(1+e i))≤Real.exp (∑ i,e i):=by
  calc
    _ ≤ ∏ i,Real.exp (e i):=Finset.prod_le_prod (fun i _ => by linarith [he i])
      (fun i _ => by simpa only [add_comm] using Real.add_one_le_exp (e i))
    _ = _:=(Real.exp_sum _ _).symm
theorem zgf (N:ℕ):(∑ i:Fin N,1/(4:ℝ)^(i.val+1))≤1:=by
  rw [Fin.sum_univ_eq_sum_range (fun j:ℕ => 1/(4:ℝ)^(j+1)) N]
  exact zgg N
theorem zgc (N:ℕ) (B:ℝ) :
    (∏ i:Fin N,(1+Real.exp (4*B)/(4:ℝ)^(i.val+1)))≤Real.exp (Real.exp (4*B)):=by
  have hs:(∑ i:Fin N,Real.exp (4*B)/(4:ℝ)^(i.val+1))≤Real.exp (4*B):=by
    calc
      _=Real.exp (4*B)*(∑ i:Fin N,1/(4:ℝ)^(i.val+1)):=by rw [mul_sum]; simp only [mul_one_div]
      _ ≤ _:=mul_le_of_le_one_right (Real.exp_pos _).le (zgf N)
  exact (zgd (fun i:Fin N => Real.exp (4*B)/(4:ℝ)^(i.val+1))
    (fun i => by positivity)).trans (Real.exp_le_exp.mpr hs)
theorem zgb {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (g:ℕ → ℝ) (hg : ∀ i p,p ∈ P i → g p≤1) :
    0 ≤ ∏ i,∏ p ∈ P i,(1-g p):=by
  apply prod_nonneg
  intro i _
  exact prod_nonneg (fun p hp => sub_nonneg.mpr (hg i p hp))
theorem zfG {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (g:ℕ → ℝ) (r:ι → ℕ) {B:ℝ}
    (hg : ∀ i p,p ∈ P i → 0≤g p ∧ g p < 1)
    (hB : ∀ i,(∏ p ∈ P i,(1-g p)⁻¹)≤Real.exp B) :
    (∏ i,brunMean (P i) g (r i)) ≤
      (∏ i,∏ p ∈ P i,(1-g p)) * ∏ i,(1+Real.exp (4*B)/(4:ℝ)^(r i)):=by
  rw [← prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _
    exact zfQ (P i) g (r i) (fun p hp => ⟨(hg i p hp).1,(hg i p hp).2.le⟩)
  · intro i _
    exact zfR (P i) g (r i) (hg i) (hB i)
theorem zfF (N:ℕ) (P:Fin N → Finset ℕ) (g:ℕ → ℝ) {B:ℝ}
    (hg : ∀ i p,p ∈ P i → 0≤g p ∧ g p < 1)
    (hB : ∀ i,(∏ p ∈ P i,(1-g p)⁻¹)≤Real.exp B) :
    (∏ i,brunMean (P i) g (i.val+1)) ≤
      (∏ i,∏ p ∈ P i,(1-g p))*Real.exp (Real.exp (4*B)):=by
  exact (zfG P g (fun i => i.val+1) hg hB).trans
    (mul_le_mul_of_nonneg_left (zgc N B)
      (zgb P g (fun i p hp => (hg i p hp).2.le)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zez {P Q:Finset ℕ} {g:ℕ → ℝ} {κ A z a b R:ℝ}
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1)
    (hp : ∀ p ∈ P,0 < (p:ℝ)) (hκ:0 ≤ κ) (hA:0≤A)
    (hd:zbm P g κ A z) (hQP:Q ⊆ P)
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
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zaS (P:Finset ℕ) (L:ℝ) (j:ℕ):Finset ℕ:=
  P.filter (fun p => L/(2:ℝ)^(j+1) < Real.log p ∧ Real.log p≤L/(2:ℝ)^j)
theorem zcG (P:Finset ℕ) (L:ℝ) (j:ℕ):zaS P L j ⊆ P:=
  filter_subset _ _
theorem zcu {L:ℝ} (hL:0≤L) {i j:ℕ} (hij:i≤j) :
    L/(2:ℝ)^j≤L/(2:ℝ)^i:=by
  exact div_le_div_of_nonneg_left hL (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij)
theorem zfS (P:Finset ℕ) {L:ℝ} (hL:0≤L) :
    Pairwise (fun i j:ℕ => Disjoint (zaS P L i) (zaS P L j)):=by
  intro i j hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi:=(mem_filter.mp hpi).2
  have hj:=(mem_filter.mp hpj).2
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (not_lt_of_ge (hj.2.trans (zcu hL hlt))) hi.1
  · exact (not_lt_of_ge (hi.2.trans (zcu hL hgt))) hj.1
theorem zda (P:Finset ℕ) {L:ℝ} (hL:0≤L) (N:ℕ) :
    Pairwise (fun i j:Fin N => Disjoint (zaS P L i.val) (zaS P L j.val)):=by
  intro i j hij
  exact zfS P hL (fun h => hij (Fin.ext h))
theorem zfX (P:Finset ℕ) {L:ℝ} (hL:0≤L) (N:ℕ)
    (hN : ∀ p ∈ P,L/(2:ℝ)^N < Real.log p) :
    zax (fun j:Fin N => zaS P L j.val) =
      P.filter (fun p:ℕ => Real.log p≤L):=by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
    obtain ⟨hp,hlo,hhi⟩:=mem_filter.mp hi
    exact mem_filter.mpr ⟨hp,hhi.trans (by simpa using zcu hL (Nat.zero_le i.val))⟩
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
theorem zgV (L:ℝ) : ∃ N:ℕ,L/(2:ℝ)^N < Real.log 2:=by
  have hlog:0 < Real.log 2:=Real.log_pos (by norm_num)
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt (L/Real.log 2) (by norm_num:(1:ℝ)<2)
  refine ⟨N,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  exact (div_lt_iff₀ hlog).mp hN |>.trans_eq (mul_comm _ _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zdq {p:ℕ} (hp:p.Prime):Real.log 2≤Real.log p:=
  Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
theorem zfT {P:Finset ℕ} {g:ℕ → ℝ} {κ A z L:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ)≤z)
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0≤A)
    (hd:zbm P g κ A z) (hz:2≤z) (hL:0≤L) (hLz:L≤Real.log z)
    (j:ℕ) :
    (∏ p ∈ zaS P L j,(1-g p)⁻¹)≤Real.exp (κ*Real.log 2+A/Real.log 2):=by
  let a:=max (Real.log 2) (L/(2:ℝ)^(j+1))
  let b:=max (Real.log 2) (L/(2:ℝ)^j)
  have ha0:0≤a:=(Real.log_pos (by norm_num:(1:ℝ)<2)).le.trans (le_max_left _ _)
  have hb:b≤Real.log z:=max_le
    (Real.log_le_log (by norm_num) hz)
    ((zcu hL (Nat.zero_le j)).trans (by simpa using hLz))
  have hba:b≤2*a:=by
    apply max_le
    · have:=le_max_left (Real.log 2) (L/(2:ℝ)^(j+1))
      dsimp [a] at ha0 ⊢
      linarith
    · have hh:L/(2:ℝ)^j=2*(L/(2:ℝ)^(j+1)):=by rw [pow_succ]; field_simp
      rw [hh]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  apply zez hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd (zcG P L j) (le_max_left _ _)
    (max_le_max le_rfl (zcu hL (Nat.le_succ j))) hb (by linarith) _ (by norm_num) hba
  intro p hp
  have hh:=mem_filter.mp hp
  exact ⟨max_le (zdq (hP p hh.1).1) hh.2.1.le,hh.2.2.trans (le_max_right _ _)⟩
theorem zfY {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ)≤z)
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0≤A)
    (hd:zbm P g κ A z) (hz:2≤z) :
    (∏ p ∈ P \ P.filter (fun p:ℕ => Real.log p≤Real.log z/8),(1-g p)⁻¹) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2):=by
  have hz0:0 < z:=by linarith
  have hlz:0≤Real.log z:=Real.log_nonneg (by linarith)
  apply zez (a:=max (Real.log 2) (Real.log z/8)) (b:=Real.log z) (R:=8)
    hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd sdiff_subset (le_max_left _ _)
    (max_le (Real.log_le_log (by norm_num) hz) (by linarith)) le_rfl hz0 _ (by norm_num) _
  · intro p hp
    have hh:=Finset.mem_sdiff.mp hp
    have hlo:Real.log z/8≤Real.log p:=by
      have hn : ¬ Real.log p≤Real.log z/8:=fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩)
      linarith
    exact ⟨max_le (zdq (hP p hh.1).1) hlo,
      Real.log_le_log (by exact_mod_cast (hP p hh.1).1.pos) (hP p hh.1).2⟩
  · have hh:=le_max_right (Real.log 2) (Real.log z/8)
    linarith
theorem zjz {P Q:Finset ℕ} {g:ℕ → ℝ} {C:ℝ}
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
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zfU (P:Finset ℕ) {L z:ℝ} (hL:0≤L)
    (hscale:8*L≤Real.log z) (hz:0 < z) (hp : ∀ p ∈ P,0 < (p:ℝ)) (N:ℕ)
    (D:Fin N → Finset ℕ)
    (hD:D ∈ zaY (fun j:Fin N => zaS P L j.val) (fun j => j.val+1)) :
    (∏ p ∈ zax D,p:ℕ)≤z:=by
  classical
  have hchoice:=(zct _ _ D).mp hD
  have hd:(↑(univ:Finset (Fin N)):Set (Fin N)).PairwiseDisjoint D:=by
    intro i _ j _ hij
    exact (zda P hL N hij).mono (hchoice i).1 (hchoice j).1
  have hDP (p:ℕ) (hpu:p ∈ zax D):p ∈ P:=by
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hpu
    exact zcG P L i.val ((hchoice i).1 hi)
  have hpos:0 < (∏ p ∈ zax D,(p:ℝ)):=prod_pos (fun p hpu => hp p (hDP p hpu))
  have heq:((∏ p ∈ zax D,p:ℕ):ℝ) = ∏ p ∈ zax D,(p:ℝ):=by simp only [Nat.cast_prod]
  rw [heq]
  apply (Real.log_le_log_iff hpos hz).mp
  calc
    _ = ∑ i:Fin N,∑ p ∈ D i,Real.log p:=by
      rw [Real.log_prod (fun p hpu => (hp p (hDP p hpu)).ne'),zax,sum_biUnion hd]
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
    _≤2*L*4:=mul_le_mul_of_nonneg_left (zgi N) (by positivity)
    _≤Real.log z:=by linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zcH (κ A:ℝ):ℝ:=
  Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))+(κ*Real.log 8+A/Real.log 2))
theorem zfW {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ)≤z)
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0≤A)
    (hd:zbm P g κ A z) (hz:2≤z) (N:ℕ)
    (hN : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i:Fin N,∏ p ∈ zaS P (Real.log z/8) i.val,(1-g p)) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p ∈ P,(1-g p)):=by
  have hL:0≤Real.log z/8:=div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have hdj:(↑(univ:Finset (Fin N)):Set (Fin N)).PairwiseDisjoint
      (fun i:Fin N => zaS P (Real.log z/8) i.val):=by
    intro i _ j _ hij
    exact zda P hL N hij
  rw [← prod_biUnion hdj]
  change (∏ p ∈ zax (fun i:Fin N => zaS P (Real.log z/8) i.val),(1-g p)) ≤ _
  rw [zfX P hL N hN]
  exact zjz (filter_subset _ _) hg (zfY hP hg hκ hA hd hz)
theorem zfV {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ)≤z)
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0≤A)
    (hd:zbm P g κ A z) (hz:2≤z) (N:ℕ)
    (hN : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i:Fin N,brunMean (zaS P (Real.log z/8) i.val) g (i.val+1)) ≤
      zcH κ A*(∏ p ∈ P,(1-g p)):=by
  have hlog:0≤Real.log z:=Real.log_nonneg (by linarith)
  have hL:0≤Real.log z/8:=by positivity
  have hLz:Real.log z/8≤Real.log z:=by linarith
  calc
    _≤(∏ i:Fin N,∏ p ∈ zaS P (Real.log z/8) i.val,(1-g p))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))):=by
      apply zfF
      · intro i p hp
        exact hg p (zcG _ _ _ hp)
      · intro i
        exact zfT hP hg hκ hA hd hz hL hLz i.val
    _≤(Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p ∈ P,(1-g p)))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))):=
      mul_le_mul_of_nonneg_right (zfW hP hg hκ hA hd hz N hN) (Real.exp_pos _).le
    _ = _:=by
      conv_rhs => rw [zcH,Real.exp_add]
      ring
theorem zhp:PublishedInputs.FordUpperSieveInput:=by
  intro κ A hκ hA
  refine ⟨zcH κ A,Real.exp_pos _,?_⟩
  intro X _ P E w M z g hz hM hw hP hg hd
  have hlog:0≤Real.log z:=Real.log_nonneg (by linarith)
  have hL:0≤Real.log z/8:=by positivity
  obtain ⟨N,hN⟩:=zgV (Real.log z/8)
  have hNP : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p:=
    fun p hp => hN.trans_le (zdq (hP p hp).1)
  have hpop:=zfL P (fun i:Fin N => zaS P (Real.log z/8) i.val)
    (fun i => i.val+1) (zda P hL N)
    (fun i => zcG _ _ _) E w hw M z g
    (fun D hD => zfU P hL (by linarith) (by linarith)
      (fun p hp => by exact_mod_cast (hP p hp).1.pos) N D hD)
  apply hpop.trans
  apply add_le_add _ le_rfl
  calc
    _≤M*(zcH κ A*(∏ p ∈ P,(1-g p))):=
      mul_le_mul_of_nonneg_left (zfV hP hg hκ.le hA hd hz N hNP) hM
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
open Classical in
noncomputable def zcc (B L:ℕ) (τ C:ℝ) (T N:ℕ) (j:ℤ):ℝ:=
  (∑ i ∈ zaN B T,if zap i=j then
    ∑ n ∈ zbg N i,zbp B L τ C T i n else 0)/(N:ℝ)
noncomputable def zdk (B T N:ℕ) (j:ℤ):ℝ:=
  (∑ i ∈ zbO B T j,
    (zac B (∏ p ∈ i.1,p)*zac B (∏ p ∈ i.2.1,p) *
      zac B (∏ p ∈ i.2.2,p)) *
    ∑ n ∈ range (2*T*N),zbb B (∏ p ∈ i.2.1,p)
      (∏ p ∈ i.2.2,p) (∏ p ∈ i.1,p) j n)/(N:ℝ)
theorem zeX {B L T:ℕ} (hB:0 < B) (hT:0 < T)
    (τ C:ℝ) (N:ℕ) (j:ℤ) :
    zcc B L τ C T N j =
      (∑ i ∈ zbO B T j,∑ n ∈ zbg N i,
        zbp B L τ C T i n)/(N:ℝ):=by
  classical
  unfold zcc
  congr 1
  have hsub:zbO B T j ⊆ zaN B T:=
    (filter_subset _ _).trans (filter_subset _ _)
  calc
    _ = ∑ i ∈ zbO B T j,if zap i=j then
        ∑ n ∈ zbg N i,zbp B L τ C T i n else 0:=by
      symm
      apply sum_subset hsub
      intro i hi hni
      by_cases hj:zap i=j
      · rw [if_pos hj]
        apply sum_eq_zero
        intro n hn
        by_contra hw
        exact hni (mem_filter.mpr ⟨zhH hB hT τ C hi hj hw,
          zhI hi hn⟩)
      · exact if_neg hj
    _ = _:=by
      apply sum_congr rfl
      intro i hi
      exact if_pos (mem_filter.mp (mem_filter.mp hi).1).2.1
theorem zeV {B L T:ℕ} (hB:0 < B) (hT:0 < T)
    (τ C:ℝ) (N:ℕ) (j:ℤ) :
    zcc B L τ C T N j≤zdk B T N j:=by
  classical
  rw [zeX hB hT]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply sum_le_sum
  intro i hi
  have hi':=(mem_filter.mp (mem_filter.mp hi).1).1
  have hlag:=(mem_filter.mp (mem_filter.mp hi).1).2.1
  have hs:=zbT hi'
  have hp (D:Finset ℕ) (hD:D ⊆ zab B):0 < ∏ p ∈ D,p:=
    prod_pos (fun p hp => (zak B p (hD hp)).pos)
  have hg:=(mem_filter.mp hi').2
  have he:=hg.2.2.2.1
  have hcop:=hg.2.2.2.2
  change ((∏ p ∈ i.2.1,p:ℕ):ℤ)-(∏ p ∈ i.2.2,p:ℕ) =
    zap i*(∏ p ∈ i.1,p:ℕ) at he
  change (∏ p ∈ i.2.1,p).Coprime (zap i).natAbs at hcop
  rw [hlag] at he hcop
  have h:=zhD (B:=B) (L:=L) (T:=T) τ C
    (zaB B) (fun _ => zbK _)
    (hp _ hs.2.1) (hp _ hs.2.2) (hp _ hs.1) he hcop N
  simpa only [zbp,zbg,hlag] using h
noncomputable def zcK (B T:ℕ) (j:ℤ):ℝ:=
  ∑ i ∈ zbO B T j,
    (zac B (∏ p ∈ i.1,p)*zac B (∏ p ∈ i.2.1,p) *
      zac B (∏ p ∈ i.2.2,p))*(2*(T:ℝ)) *
    zbV B (∏ p ∈ i.2.1,p) (∏ p ∈ i.2.2,p) (∏ p ∈ i.1,p)
theorem zhA {B T:ℕ} (hT:0 < T) {j:ℤ}
    (hj:j ≠ 0) (hsmall:j.natAbs≤zad B) :
    Tendsto (fun N => zdk B T N j) atTop (𝓝 (zcK B T j)):=by
  classical
  simp only [zdk,sum_div,zcK]
  apply tendsto_finsetSum
  intro i hi
  have hi':=(mem_filter.mp (mem_filter.mp hi).1).1
  have hlag:=(mem_filter.mp (mem_filter.mp hi).1).2.1
  have hs:=zbT hi'
  have hp (D:Finset ℕ) (hD:D ⊆ zab B):0 < ∏ p ∈ D,p:=
    prod_pos (fun p hp => (zak B p (hD hp)).pos)
  let:NeZero (∏ p ∈ i.2.1,p):=⟨(hp _ hs.2.1).ne'⟩
  let:NeZero (∏ p ∈ i.2.2,p):=⟨(hp _ hs.2.2).ne'⟩
  have hg:=(mem_filter.mp hi').2
  have he:=hg.2.2.2.1
  have hcop:=hg.2.2.2.2
  change ((∏ p ∈ i.2.1,p:ℕ):ℤ)-(∏ p ∈ i.2.2,p:ℕ) =
    zap i*(∏ p ∈ i.1,p:ℕ) at he
  change (∏ p ∈ i.2.1,p).Coprime (zap i).natAbs at hcop
  rw [hlag] at he hcop
  have hab:=zdQ (mem_filter.mp hi).2 hcop he
  have he' : ((∏ p ∈ i.2.1,p:ℕ):ℤ) =
      (∏ p ∈ i.2.2,p:ℕ)+j*(∏ p ∈ i.1,p:ℕ):=by linarith
  exact zhC hT hab B _ j (zhT hj hsmall) he'
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
def zbo (i:zaC):zaC:=
  (i.1,i.2.2,i.2.1)
theorem zdX:Function.Involutive zbo:=fun _ => rfl
theorem zgN {a b c:ℕ} {j:ℤ}
    (he:(a:ℤ)-b=j*c) (ha:a.Coprime j.natAbs):b.Coprime j.natAbs:=by
  apply Nat.coprime_of_dvd'
  intro p _ hpb hpj
  have hpj' : (p:ℤ) ∣ j:=Int.natCast_dvd.mpr hpj
  have hpb' : (p:ℤ) ∣ (b:ℤ):=by exact_mod_cast hpb
  have hd:=dvd_add hpb' (dvd_mul_of_dvd_left hpj' (c:ℤ))
  have hpa' : (p:ℤ) ∣ (a:ℤ):=by
    have hae:(a:ℤ)=b+j*c:=by linarith
    rwa [← hae] at hd
  have hpa:p ∣ a:=by exact_mod_cast hpa'
  exact Nat.dvd_one.mpr (Nat.eq_one_of_dvd_coprimes ha hpa hpj)
theorem zdY {B T:ℕ} {i:zaC}
    (hi:i ∈ zaN B T) :
    zap (zbo i) = -zap i:=by
  classical
  have hs:=zbT hi
  have hc:(∏ p ∈ i.1,p:ℕ) ≠ 0:=prod_ne_zero_iff.mpr
    (fun p hp => (zak B p (hs.1 hp)).ne_zero)
  have he:=(mem_filter.mp hi).2.2.2.2.1
  change ((∏ p ∈ i.2.1,p:ℕ):ℤ)-(∏ p ∈ i.2.2,p:ℕ) =
    zap i*(∏ p ∈ i.1,p:ℕ) at he
  have hflip:((∏ p ∈ i.2.2,p:ℕ):ℤ)-(∏ p ∈ i.2.1,p:ℕ) =
      (-zap i)*(∏ p ∈ i.1,p:ℕ):=by linarith
  change (((∏ p ∈ i.2.2,p:ℕ):ℤ)-(∏ p ∈ i.2.1,p:ℕ)) /
      (∏ p ∈ i.1,p:ℕ) = -zap i
  rw [hflip,Int.mul_ediv_cancel _ (by exact_mod_cast hc)]
theorem zhG {B T:ℕ} {i:zaC}
    (hi:i ∈ zaN B T):zbo i ∈ zaN B T:=by
  classical
  have hs:=zbT hi
  have hg:=(mem_filter.mp hi).2
  have hlag:=zdY hi
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨mem_powerset.mpr hs.1,
    mem_product.mpr ⟨mem_powerset.mpr hs.2.2,mem_powerset.mpr hs.2.1⟩⟩,?_⟩
  change i.2.2 ≠ i.2.1 ∧ zap (zbo i) ≠ 0 ∧
    (zap (zbo i)).natAbs < T ∧
    ((∏ p ∈ i.2.2,p:ℕ):ℤ)-(∏ p ∈ i.2.1,p:ℕ) =
      zap (zbo i)*(∏ p ∈ i.1,p:ℕ) ∧
    (∏ p ∈ i.2.2,p).Coprime (zap (zbo i)).natAbs
  rw [hlag,Int.natAbs_neg,neg_ne_zero]
  refine ⟨Ne.symm hg.1,hg.2.1,hg.2.2.1,?_,?_⟩
  · have he:=hg.2.2.2.1
    change ((∏ p ∈ i.2.1,p:ℕ):ℤ)-(∏ p ∈ i.2.2,p:ℕ) =
      zap i*(∏ p ∈ i.1,p:ℕ) at he
    linarith
  · exact zgN hg.2.2.2.1 hg.2.2.2.2
theorem zdZ {B T:ℕ} {i:zaC} {j:ℤ}
    (hi:i ∈ zaR B T j) :
    zbo i ∈ zaR B T (-j):=by
  classical
  have h:=mem_filter.mp hi
  apply mem_filter.mpr
  refine ⟨zhG h.1,?_,h.2.2.2,h.2.2.1⟩
  rw [zdY h.1,h.2.1]
theorem zhL (B T:ℕ) (j:ℤ) :
    (∑ i ∈ zaR B T (-j),
      (zac B (∏ p ∈ i.1,p)*zac B (∏ p ∈ i.2.1,p) *
        zac B (∏ p ∈ i.2.2,p)) /
          (((∏ p ∈ i.2.1,p:ℕ):ℝ)*(∏ p ∈ i.2.2,p:ℕ))) =
    (∑ i ∈ zaR B T j,
      (zac B (∏ p ∈ i.1,p)*zac B (∏ p ∈ i.2.1,p) *
        zac B (∏ p ∈ i.2.2,p)) /
          (((∏ p ∈ i.2.1,p:ℕ):ℝ)*(∏ p ∈ i.2.2,p:ℕ))):=by
  classical
  apply sum_bij (fun i _ => zbo i)
  · intro i hi
    simpa only [neg_neg] using zdZ hi
  · intro i _ k _ hik
    exact zdX.injective hik
  · intro i hi
    exact ⟨zbo i,zdZ hi,zdX i⟩
  · intro i _
    simp only [zbo]
    ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zhM
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ B:ℕ in atTop,
      ∀ T:ℕ,∀ j:ℤ,0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) → j ≠ 0 →
      (∑ i ∈ zaR B T j,
        (zac B (∏ p ∈ i.1,p)*zac B (∏ p ∈ i.2.1,p) *
          zac B (∏ p ∈ i.2.2,p)) /
            (((∏ p ∈ i.2.1,p:ℕ):ℝ)*(∏ p ∈ i.2.2,p:ℕ))) ≤
        C*(B:ℝ)/(T:ℝ)*zai 24 j.natAbs:=by
  obtain ⟨C,hC,hbound⟩:=zhJ hFord hM
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with B hB
  intro T j hT hTs hj
  have h:=hB T j.natAbs hT hTs (Int.natAbs_ne_zero.mpr hj)
  by_cases hj0:0≤j
  · have he:(j.natAbs:ℤ)=j:=by rw [Int.natCast_natAbs,abs_of_nonneg hj0]
    simpa only [he] using h
  · have he : -(j.natAbs:ℤ)=j:=by
      rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hj0),neg_neg]
    simpa only [he] using (zhL B T (j.natAbs:ℤ)).trans_le h
theorem zhB
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,∀ j:ℤ,
      0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) → j ≠ 0 →
      zcK B T j≤K*(B:ℝ)*zai 24 j.natAbs:=by
  obtain ⟨K₁,hK₁,hmean⟩:=zhy hM
  obtain ⟨K₂,hK₂,hcoeff⟩:=zhM hFord hM
  refine ⟨2*K₁*K₂,by positivity,?_⟩
  filter_upwards [hmean,hcoeff,zhP] with B hB hC hsize
  intro T j hT hTs hj
  let w (i:zaC):=
    (zac B (∏ p ∈ i.1,p)*zac B (∏ p ∈ i.2.1,p) *
      zac B (∏ p ∈ i.2.2,p)) /
        (((∏ p ∈ i.2.1,p:ℕ):ℝ)*(∏ p ∈ i.2.2,p:ℕ))
  have hw (i:zaC):0≤w i:=by
    dsimp [w]
    exact div_nonneg (mul_nonneg (mul_nonneg (zau B _)
      (zau B _)) (zau B _)) (by positivity)
  have hsum:(∑ i ∈ zbO B T j,w i) ≤
      K₂*(B:ℝ)/(T:ℝ)*zai 24 j.natAbs:=by
    apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hw i)).trans
    exact hC T j hT hTs hj
  calc
    _ ≤ ∑ i ∈ zbO B T j,(2*(T:ℝ)*K₁)*w i:=by
      apply sum_le_sum
      intro i hi
      have his:=(mem_filter.mp hi).1
      have hs:=zbT (mem_filter.mp his).1
      have hp (D:Finset ℕ) (hD:D ⊆ zab B):0 < ∏ p ∈ D,p:=
        prod_pos (fun p hp => (zak B p (hD hp)).pos)
      have he:=hB _ _ _ (hp _ hs.2.1) (hp _ hs.2.2) (hp _ hs.1)
        (hsize T hT hTs j i his)
      have hmul:=mul_le_mul_of_nonneg_left he
        (show 0≤(zac B (∏ p ∈ i.1,p) *
          zac B (∏ p ∈ i.2.1,p)*zac B (∏ p ∈ i.2.2,p)) *
            (2*(T:ℝ)) from mul_nonneg
              (mul_nonneg (mul_nonneg (zau B _)
                (zau B _)) (zau B _)) (by positivity))
      convert! hmul using 1; dsimp [w]; ring
    _=(2*(T:ℝ)*K₁) * ∑ i ∈ zbO B T j,w i:=(mul_sum _ _ _).symm
    _≤(2*(T:ℝ)*K₁)*(K₂*(B:ℝ)/(T:ℝ)*zai 24 j.natAbs):=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _=(2*K₁*K₂)*(B:ℝ)*zai 24 j.natAbs:=by
      have hTr:(T:ℝ) ≠ 0:=by exact_mod_cast hT.ne'
      field_simp
theorem zeW
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,∀ j:ℤ,
      0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) → j ≠ 0 →
      j.natAbs≤zad B → ∀ ε:ℝ,0 < ε →
      ∀ᶠ N:ℕ in atTop,∀ L:ℕ,∀ τ C:ℝ,
        zcc B L τ C T N j ≤
          K*(B:ℝ)*zai 24 j.natAbs+ε:=by
  obtain ⟨K,hK,hmean⟩:=zhB hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hmean,eventually_gt_atTop 0] with B hB hB0
  intro T j hT hTs hj hjB ε hε
  have ht:=zhA (B:=B) hT
    hj hjB
  have hb:=hB T j hT hTs hj
  filter_upwards [ht.eventually (Iio_mem_nhds (show zcK B T j <
    K*(B:ℝ)*zai 24 j.natAbs+ε by linarith))] with N hN
  intro L τ C
  exact (zeV hB0 hT τ C N j).trans hN.le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zeU (B L:ℕ) (τ C:ℝ) (T N:ℕ) (j:ℤ) :
    zcc B L τ C T N j =
      (∑ n ∈ Icc 1 (zaX B N),
        zbh B L τ C T N j n)/(N:ℝ):=by
  classical
  unfold zcc zbh
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  by_cases hj:zap i=j
  · simp only [hj,true_and,ite_true]
    rw [← sum_filter]
    have hfilter:(Icc 1 (zaX B N)).filter
        (fun n => n ∈ zbg N i)=zbg N i:=by
      ext n
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hn => zea hi hn)
    rw [hfilter]
  · simp only [hj,false_and,ite_false,sum_const_zero]
theorem zeT
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,∀ j:ℤ,
      0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) → j ≠ 0 →
      j.natAbs≤zad B → ∀ ε:ℝ,0 < ε →
      ∀ᶠ N:ℕ in atTop,∀ L:ℕ,∀ τ C:ℝ,
        (∑ n ∈ Icc 1 (zaX B N),
          zbh B L τ C T N j n)/((B:ℝ)*T*N) ≤
          K*zai 24 j.natAbs/(T:ℝ)+ε:=by
  obtain ⟨K,hK,hbound⟩:=zeW hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,eventually_gt_atTop 0] with B hB hB0
  intro T j hT hTs hj hjB ε hε
  have hBr:(0:ℝ) < B:=by exact_mod_cast hB0
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  filter_upwards [hB T j hT hTs hj hjB (ε*((B:ℝ)*T)) (by positivity)] with N hN
  intro L τ C
  have h:=hN L τ C
  rw [zeU] at h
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
noncomputable def zcT (B L:ℕ) (τ C:ℝ) (T N:ℕ) (j:ℤ):ℝ:=
  (∑ n ∈ Icc 1 (zaX B N),
    zbh B L τ C T N j n)/((B:ℝ)*T*N)
noncomputable def zay (B L:ℕ) (τ C:ℝ) (T N:ℕ)
    (j:ℤ) (F:ℕ → ℂ):ℝ:=
  (∑ n ∈ Icc 1 (zaX B N),
    zbh B L τ C T N j n*(star (F n)*F ((n:ℤ)+j).toNat).re) /
      ((B:ℝ)*T*N)
theorem zie (B L:ℕ) (τ C:ℝ) (T N:ℕ)
    (j:ℤ) (F:ℕ → ℂ) (hF : ∀ n,‖F n‖ ≤ 2) :
    |zay B L τ C T N j F| ≤ 4*zcT B L τ C T N j:=by
  have hpair (n:ℕ) : |(star (F n)*F ((n:ℤ)+j).toNat).re| ≤ 4:=by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,norm_star]
    have h:=mul_le_mul (hF n) (hF ((n:ℤ)+j).toNat) (norm_nonneg _) (by norm_num)
    norm_num at h
    exact h
  have hs : |∑ n ∈ Icc 1 (zaX B N),
      zbh B L τ C T N j n*(star (F n)*F ((n:ℤ)+j).toNat).re| ≤
      4*∑ n ∈ Icc 1 (zaX B N),zbh B L τ C T N j n:=by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro n _
    rw [abs_mul,abs_of_nonneg (zem B L τ C T N j n)]
    exact (mul_le_mul_of_nonneg_left (hpair n)
      (zem B L τ C T N j n)).trans_eq (mul_comm _ _)
  unfold zay zcT
  rw [abs_div,abs_of_nonneg (by positivity:0≤(B:ℝ)*T*N)]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hs (by positivity)
theorem zdT
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,
      0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) →
      ∀ J:Finset ℤ,(∀ j ∈ J,j ≠ 0 ∧ j.natAbs≤zad B) →
      ∀ ε:ℝ,0 < ε → ∀ᶠ N:ℕ in atTop,
      ∀ L:ℕ,∀ τ C:ℝ,∀ F:ℕ → ℂ,(∀ n,‖F n‖ ≤ 2) →
        (∑ j ∈ J,|zay B L τ C T N j F|) ≤
          (4*K/(T:ℝ))*(∑ j ∈ J,zai 24 j.natAbs)+ε:=by
  classical
  obtain ⟨K,hK,hbound⟩:=zeT hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with B hB
  intro T hT hTs J hJ ε hε
  let δ:ℝ:=ε/(4*((J.card:ℝ)+1))
  have hδ:0 < δ:=by dsimp [δ]; positivity
  have hall : ∀ᶠ N:ℕ in atTop,∀ j ∈ J,∀ L:ℕ,∀ τ C:ℝ,
      zcT B L τ C T N j≤K*zai 24 j.natAbs/(T:ℝ)+δ:=by
    apply (eventually_all_finset J).mpr
    intro j hj
    exact hB T j hT hTs (hJ j hj).1 (hJ j hj).2 δ hδ
  filter_upwards [hall] with N hN
  intro L τ C F hF
  have herr:4*(J.card:ℝ)*δ ≤ ε:=by
    have hc:(J.card:ℝ)≤(J.card:ℝ)+1:=by linarith
    calc
      _≤4*((J.card:ℝ)+1)*δ:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by norm_num)) hδ.le
      _ = ε:=by dsimp [δ]; field_simp
  calc
    _ ≤ ∑ j ∈ J,4*(K*zai 24 j.natAbs/(T:ℝ)+δ):=by
      apply sum_le_sum
      intro j hj
      exact (zie B L τ C T N j F hF).trans
        (mul_le_mul_of_nonneg_left (hN j hj L τ C) (by norm_num))
    _=(4*K/(T:ℝ))*(∑ j ∈ J,zai 24 j.natAbs)+4*(J.card:ℝ)*δ:=by
      simp only [mul_add,sum_add_distrib,sum_const,nsmul_eq_mul]
      rw [mul_sum]
      congr 1
      · apply sum_congr rfl
        intro j _
        ring
      · ring
    _ ≤ _:=by linarith only [herr]
theorem zha
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,
      0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) →
      ∀ J:Finset ℤ,(∀ j ∈ J,j ≠ 0 ∧ j.natAbs≤zad B) →
      ∀ ε:ℝ,0 < ε → ∀ᶠ N:ℕ in atTop,
      ∀ L:ℕ,∀ τ C:ℝ,∀ F:ℕ → ℂ,(∀ n,‖F n‖ ≤ 2) →
        |∑ j ∈ J,zay B L τ C T N j F| ≤
          (4*K/(T:ℝ))*(∑ j ∈ J,zai 24 j.natAbs)+ε:=by
  obtain ⟨K,hK,hbound⟩:=zdT hFord hM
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
noncomputable def zav (H:ℕ):Finset ℤ:=(Icc (-(H:ℤ)) H).erase 0
theorem zcm {H:ℕ} {j:ℤ} :
    j ∈ zav H ↔ j ≠ 0 ∧ j.natAbs≤H:=by
  simp only [zav,mem_erase,mem_Icc]
  constructor
  · rintro ⟨hj,hl,hu⟩
    refine ⟨hj,?_⟩
    have h : |j| ≤ (H:ℤ):=abs_le.mpr ⟨hl,hu⟩
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  · rintro ⟨hj,h⟩
    have h' : |j| ≤ (H:ℤ):=by rw [← Int.natCast_natAbs]; exact_mod_cast h
    exact ⟨hj,(abs_le.mp h').1,(abs_le.mp h').2⟩
theorem zio (H:ℕ) :
    zav H=(Ioc 0 H).image (fun n:ℕ => (n:ℤ)) ∪
      (Ioc 0 H).image (fun n:ℕ => -(n:ℤ)):=by
  ext j
  rw [zcm,mem_union]
  constructor
  · rintro ⟨hj,hjH⟩
    have hn:j.natAbs ∈ Ioc 0 H:=mem_Ioc.mpr ⟨Int.natAbs_pos.mpr hj,hjH⟩
    by_cases h:0≤j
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
theorem zjT (H:ℕ) (f:ℕ → ℝ) :
    (∑ j ∈ zav H,f j.natAbs)=2*∑ n ∈ Ioc 0 H,f n:=by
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
  rw [zio,sum_union hd,sum_image,sum_image]
  · simp only [Int.natAbs_natCast,Int.natAbs_neg]
    ring
  · intro a _ b _ hab
    exact Int.ofNat_inj.mp (neg_injective hab)
  · intro a _ b _ hab
    exact Int.ofNat_inj.mp hab
theorem zex (H:ℕ) :
    (∑ j ∈ zav H,zai 24 j.natAbs) ≤
      (2*Real.exp 24)*(H:ℝ):=by
  rw [zjT]
  have h:=zjA (by norm_num:(0:ℝ)≤24) 1 H
  simp only [pow_one,Nat.cast_one,Nat.sub_self,pow_zero,one_mul,mul_one] at h
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zfe
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,
      0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) →
      ∀ H:ℕ,H≤zad B → ∀ ε:ℝ,0 < ε →
      ∀ᶠ N:ℕ in atTop,∀ L:ℕ,∀ τ C:ℝ,∀ F:ℕ → ℂ,
      (∀ n,‖F n‖ ≤ 2) →
      |∑ j ∈ zav H,zay B L τ C T N j F| ≤
        K*(H:ℝ)/(T:ℝ)+ε:=by
  obtain ⟨K,hK,hbound⟩:=zha hFord hM
  refine ⟨8*K*Real.exp 24,by positivity,?_⟩
  filter_upwards [hbound] with B hB
  intro T hT hTs H hH ε hε
  have hJ : ∀ j ∈ zav H,j ≠ 0 ∧ j.natAbs≤zad B:=by
    intro j hj
    have h:=zcm.mp hj
    exact ⟨h.1,h.2.trans hH⟩
  filter_upwards [hB T hT hTs (zav H) hJ ε hε] with N hN
  intro L τ C F hF
  apply (hN L τ C F hF).trans
  have h:=mul_le_mul_of_nonneg_left (zex H)
    (show 0≤4*K/(T:ℝ) by positivity)
  have he:(4*K/(T:ℝ))*((2*Real.exp 24)*(H:ℝ)) =
      (8*K*Real.exp 24)*(H:ℝ)/(T:ℝ):=by ring
  rw [he] at h
  linarith only [h]
theorem zhS (B L:ℕ) (τ C:ℝ)
    (T N:ℕ) (F:ℕ → ℂ) :
    zaO B L τ C T N F/((B:ℝ)*T) =
      ∑ j ∈ Icc (-(T:ℤ)) T,zay B L τ C T N j F:=by
  rw [zeZ,sum_comm]
  unfold zay
  rw [← sum_div]
  ring
noncomputable def zbS (B L:ℕ) (τ C:ℝ)
    (T N H:ℕ) (F:ℕ → ℂ):ℝ:=
  ∑ j ∈ Icc (-(T:ℤ)) T\zav H,zay B L τ C T N j F
theorem zhZ (B L:ℕ) (τ C:ℝ)
    (T N H:ℕ) (hH:H≤T) (F:ℕ → ℂ) :
    zaO B L τ C T N F/((B:ℝ)*T) -
      zbS B L τ C T N H F =
        ∑ j ∈ zav H,zay B L τ C T N j F:=by
  have hsub:zav H ⊆ Icc (-(T:ℤ)) T:=by
    intro j hj
    have hh:=(zcm.mp hj).2.trans hH
    have hab : |j| ≤ (T:ℤ):=by rw [← Int.natCast_natAbs]; exact_mod_cast hh
    exact mem_Icc.mpr (abs_le.mp hab)
  have hs:=sum_sdiff hsub (f:=fun j => zay B L τ C T N j F)
  rw [zhS]
  unfold zbS
  linarith
theorem zff
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,
      0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) →
      ∀ H:ℕ,H≤T → H≤zad B → ∀ ε:ℝ,0 < ε →
      ∀ᶠ N:ℕ in atTop,∀ L:ℕ,∀ τ C:ℝ,∀ F:ℕ → ℂ,
      (∀ n,‖F n‖ ≤ 2) →
      |zaO B L τ C T N F/((B:ℝ)*T) -
        zbS B L τ C T N H F| ≤ K*(H:ℝ)/(T:ℝ)+ε:=by
  obtain ⟨K,hK,hbound⟩:=zfe hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with B hB
  intro T hT hTs H hHT hHB ε hε
  filter_upwards [hB T hT hTs H hHB ε hε] with N hN
  intro L τ C F hF
  rw [zhZ B L τ C T N H hHT F]
  exact hN L τ C F hF
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zif (B L:ℕ) (τ C:ℝ) (T N:ℕ)
    (F:ℕ → ℂ):zay B L τ C T N 0 F=0:=by
  simp [zay,ziY]
theorem zic (B L:ℕ) (τ C:ℝ)
    (T N H:ℕ) (F:ℕ → ℂ) :
    zbS B L τ C T N H F =
      ∑ j ∈ zav T \ zav H,
        zay B L τ C T N j F:=by
  classical
  unfold zbS zav
  have he:(Icc (-(T:ℤ)) T \ (Icc (-(H:ℤ)) H).erase 0).erase 0 =
      (Icc (-(T:ℤ)) T).erase 0 \ (Icc (-(H:ℤ)) H).erase 0:=by
    ext j
    simp only [Finset.mem_erase,Finset.mem_sdiff]
    tauto
  rw [← he,sum_erase_eq_sub]
  · simp [zif]
  · simp
noncomputable def zce (B L:ℕ) (τ C:ℝ)
    (T N H M:ℕ) (F:ℕ → ℂ):ℝ:=
  ∑ j ∈ zav T \ zav H,
    (1-(j.natAbs:ℝ)/M)*zay B L τ C T N j F
theorem zfD (B L:ℕ) (τ C:ℝ)
    (T N H M:ℕ) (F:ℕ → ℂ) :
    |zbS B L τ C T N H F -
      zce B L τ C T N H M F| ≤
        ((T:ℝ)/M)*(∑ j ∈ zav T,
          |zay B L τ C T N j F|):=by
  rw [zic]
  unfold zce
  rw [← sum_sub_distrib]
  have he (j:ℤ):zay B L τ C T N j F -
      (1-(j.natAbs:ℝ)/M)*zay B L τ C T N j F =
      ((j.natAbs:ℝ)/M)*zay B L τ C T N j F:=by ring
  simp_rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ zav T \ zav H,
        ((T:ℝ)/M)*|zay B L τ C T N j F|:=by
      apply sum_le_sum
      intro j hj
      rw [abs_mul,abs_of_nonneg (by positivity:0≤(j.natAbs:ℝ)/M)]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
      exact_mod_cast (zcm.mp (Finset.mem_sdiff.mp hj).1).2
    _ ≤ ∑ j ∈ zav T,
        ((T:ℝ)/M)*|zay B L τ C T N j F|:=by
      apply sum_le_sum_of_subset_of_nonneg sdiff_subset
      intro j _ _
      positivity
    _ = _:=(mul_sum ..).symm
theorem zfc
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hMertens:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,
      0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) →
      T≤zad B → ∀ M:ℕ,T≤M →
      ∀ ε:ℝ,0 < ε → ∀ᶠ N:ℕ in atTop,
      ∀ H L:ℕ,∀ τ C:ℝ,∀ F:ℕ → ℂ,(∀ n,‖F n‖ ≤ 2) →
      |zbS B L τ C T N H F -
        zce B L τ C T N H M F| ≤ K*T/M+ε:=by
  obtain ⟨K,hK,hbound⟩:=zdT hFord hMertens
  refine ⟨8*K*Real.exp 24,by positivity,?_⟩
  filter_upwards [hbound] with B hB
  intro T hT hTs hTc M hTM ε hε
  have hJ : ∀ j ∈ zav T,j ≠ 0 ∧ j.natAbs≤zad B:=by
    intro j hj
    have h:=zcm.mp hj
    exact ⟨h.1,h.2.trans hTc⟩
  filter_upwards [hB T hT hTs (zav T) hJ ε hε] with N hN
  intro H L τ C F hF
  have hmass:=hN L τ C F hF
  have hs:=mul_le_mul_of_nonneg_left (zex T)
    (show 0≤4*K/(T:ℝ) by positivity)
  have he:(4*K/(T:ℝ))*((2*Real.exp 24)*(T:ℝ))=8*K*Real.exp 24:=by
    field_simp
    ring
  rw [he] at hs
  have hmass' : (∑ j ∈ zav T,
      |zay B L τ C T N j F|)≤8*K*Real.exp 24+ε:=by
    linarith only [hmass,hs]
  have hratio:(T:ℝ)/M≤1:=by
    apply (div_le_one (by exact_mod_cast hT.trans_le hTM:(0:ℝ) < M)).mpr
    exact_mod_cast hTM
  calc
    _≤((T:ℝ)/M)*(∑ j ∈ zav T,
        |zay B L τ C T N j F|):=zfD ..
    _≤((T:ℝ)/M)*(8*K*Real.exp 24+ε):=
      mul_le_mul_of_nonneg_left hmass' (by positivity)
    _≤(8*K*Real.exp 24)*T/M+ε:=by
      have hh:=mul_le_mul_of_nonneg_right hratio hε.le
      calc
        _=(8*K*Real.exp 24)*T/M+((T:ℝ)/M)*ε:=by ring
        _ ≤ _:=by linarith only [hh]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zbN (M:ℕ) (j:ℤ):Finset ℤ:=
  (Icc 1 (M:ℤ)).filter (fun i => i+j ∈ Icc 1 (M:ℤ))
theorem zgj (M:ℕ) (j:ℤ) (hj:j.natAbs≤M) :
    (zbN M j).card=M-j.natAbs:=by
  have hab : |j| ≤ (M:ℤ):=by rw [← Int.natCast_natAbs]; exact_mod_cast hj
  by_cases hsign:0≤j
  · have he:zbN M j=Icc 1 ((M:ℤ)-j):=by
      ext i
      simp only [zbN,mem_filter,mem_Icc]
      omega
    rw [he,Int.card_Icc]
    have ha:(j.natAbs:ℤ)=j:=by rw [Int.natCast_natAbs,abs_of_nonneg hsign]
    omega
  · have he:zbN M j=Icc (1-j) (M:ℤ):=by
      ext i
      simp only [zbN,mem_filter,mem_Icc]
      omega
    rw [he,Int.card_Icc]
    have ha:(j.natAbs:ℤ) = -j:=by
      rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hsign)]
    omega
noncomputable def zcs (M V:ℕ):Finset ℤ:=Icc (1-(M:ℤ)) V
theorem zjK (M V:ℕ) (i:ℤ) (hi:i ∈ Icc 1 (M:ℤ))
    (f:ℤ → ℝ) :
    (∑ s ∈ zcs M V,if s+i ∈ Icc 1 (V:ℤ) then f (s+i) else 0) =
      ∑ n ∈ Icc 1 (V:ℤ),f n:=by
  classical
  have he:(zcs M V).filter (fun s => s+i ∈ Icc 1 (V:ℤ)) =
      (Icc 1 (V:ℤ)).image (fun n => n-i):=by
    ext s
    simp only [mem_filter,zcs,mem_Icc,mem_image]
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
theorem zjL (M V:ℕ) (j:ℤ) (hj:j.natAbs≤M)
    (f:ℤ → ℝ) :
    (∑ s ∈ zcs M V,∑ i ∈ zbN M j,
      if s+i ∈ Icc 1 (V:ℤ) then f (s+i) else 0) =
        ((M-j.natAbs:ℕ):ℝ)*(∑ n ∈ Icc 1 (V:ℤ),f n):=by
  rw [sum_comm]
  have he (i:ℤ) (hi:i ∈ zbN M j):=
    zjK M V i (mem_filter.mp hi).1 f
  simp_rw [sum_congr rfl he]
  simp only [sum_const,nsmul_eq_mul,zgj M j hj]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zdg (M V:ℕ) (J:Finset ℤ)
    (K:ℤ → ℤ → ℝ):ℝ:=
  (∑ s ∈ zcs M V,∑ j ∈ J,∑ i ∈ zbN M j,
    if s+i ∈ Icc 1 (V:ℤ) then K j (s+i) else 0)/(M:ℝ)
theorem zgW (M V:ℕ) (hM:0 < M)
    (J:Finset ℤ) (hJ : ∀ j ∈ J,j.natAbs≤M) (K:ℤ → ℤ → ℝ) :
    zdg M V J K =
      ∑ j ∈ J,(1-(j.natAbs:ℝ)/M)*(∑ n ∈ Icc 1 (V:ℤ),K j n):=by
  unfold zdg
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro j hj
  rw [zjL M V j (hJ j hj),Nat.cast_sub (hJ j hj)]
  have hMr:(M:ℝ) ≠ 0:=by exact_mod_cast hM.ne'
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zjP (V:ℕ) (f:ℕ → ℝ) :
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
noncomputable def zcU (B L:ℕ) (τ C:ℝ)
    (T N:ℕ) (F:ℕ → ℂ) (j n:ℤ):ℝ:=
  (zbh B L τ C T N j n.toNat *
    (star (F n.toNat)*F ((n.toNat:ℤ)+j).toNat).re)/((B:ℝ)*T*N)
theorem zjJ (B L:ℕ) (τ C:ℝ)
    (T N:ℕ) (F:ℕ → ℂ) (j:ℤ) :
    (∑ n ∈ Icc 1 (zaX B N:ℤ),
      zcU B L τ C T N F j n) =
        zay B L τ C T N j F:=by
  unfold zcU
  rw [zjP (zaX B N) (fun n:ℕ =>
    (zbh B L τ C T N j n *
      (star (F n)*F ((n:ℤ)+j).toNat).re)/((B:ℝ)*T*N)),← sum_div]
  rfl
noncomputable def zbL (B L:ℕ) (τ C:ℝ)
    (T N H M:ℕ) (F:ℕ → ℂ):ℝ:=
  zdg M (zaX B N)
    (zav T \ zav H)
    (zcU B L τ C T N F)
theorem zeP (B L:ℕ) (τ C:ℝ)
    (T N H M:ℕ) (hM:0 < M) (hTM:T≤M) (F:ℕ → ℂ) :
    zbL B L τ C T N H M F =
      zce B L τ C T N H M F:=by
  unfold zbL zce
  rw [zgW M _ hM]
  · simp_rw [zjJ]
  · intro j hj
    exact ((zcm.mp (Finset.mem_sdiff.mp hj).1).2).trans hTM
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zfd
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hMertens:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ B:ℕ in atTop,∀ T:ℕ,
      0 < T → (T:ℝ)≤Real.exp ((1/10:ℝ)*B) →
      T≤zad B → ∀ H M:ℕ,H≤T → T≤M →
      ∀ ε:ℝ,0 < ε → ∀ᶠ N:ℕ in atTop,
      ∀ L:ℕ,∀ τ C:ℝ,∀ F:ℕ → ℂ,(∀ n,‖F n‖ ≤ 2) →
      |zaO B L τ C T N F/((B:ℝ)*T) -
        zbL B L τ C T N H M F| ≤
          K*((H:ℝ)/T+(T:ℝ)/M)+ε:=by
  obtain ⟨Ks,hKs,hshort⟩:=zff hFord hMertens
  obtain ⟨Kb,hKb,hblock⟩:=zfc hFord hMertens
  refine ⟨Ks+Kb,add_pos hKs hKb,?_⟩
  filter_upwards [hshort,hblock] with B hBshort hBblock
  intro T hT hTs hTc H M hHT hTM ε hε
  filter_upwards [hBshort T hT hTs H hHT (hHT.trans hTc) (ε/2) (half_pos hε),
    hBblock T hT hTs hTc M hTM (ε/2) (half_pos hε)] with N hNs hNb
  intro L τ C F hF
  rw [zeP B L τ C T N H M (hT.trans_le hTM) hTM F]
  have h1:=hNs L τ C F hF
  have h2:=hNb H L τ C F hF
  have hab:=abs_sub_le (zaO B L τ C T N F/((B:ℝ)*T))
    (zbS B L τ C T N H F)
    (zce B L τ C T N H M F)
  have hcross1:0≤Kb*((H:ℝ)/T):=by positivity
  have hcross2:0≤Ks*((T:ℝ)/M):=by positivity
  have hsum:Ks*(H:ℝ)/T+ε/2+(Kb*(T:ℝ)/M+ε/2) ≤
      (Ks+Kb)*((H:ℝ)/T+(T:ℝ)/M)+ε:=by
    calc
      _≤Ks*(H:ℝ)/T+ε/2+(Kb*(T:ℝ)/M+ε/2)+
          (Kb*((H:ℝ)/T)+Ks*((T:ℝ)/M)):=by linarith only [hcross1,hcross2]
      _ = _:=by ring
  exact hab.trans ((add_le_add h1 h2).trans hsum)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zgS (H:ℕ → ℕ → ℂ) {C:ℝ}
    (hC:0≤C) (hH : ∀ N n,‖H N n‖ ≤ C) (r:ℕ → ℕ) :
    ∃ (s:ℕ → ℕ),StrictMono s ∧ ∃ V:(q:ℕ+) → ZMod (q:ℕ) → ℂ,
      ∀ q a,Tendsto (fun N => zaZ H (r (s N)) q a)
        atTop (nhds (V q a)):=by
  let K:Set ((q:ℕ+) → ZMod (q:ℕ) → ℂ):=
    {V | ∀ (q:ℕ+) (a:ZMod (q:ℕ)),V q a ∈ Metric.closedBall 0 ((q:ℕ)*C)}
  have hK:IsCompact K:=isCompact_pi_infinite fun (q:ℕ+) =>
    isCompact_pi_infinite fun (_:ZMod (q:ℕ)) => isCompact_closedBall 0 ((q:ℕ)*C)
  have hx (N:ℕ):zaZ H (r N) ∈ K:=by
    intro q a
    rw [Metric.mem_closedBall,dist_zero_right]
    exact zgR H hC hH (r N) q a
  obtain ⟨V,_,s,hs,hlim⟩:=hK.tendsto_subseq hx
  exact ⟨s,hs,V,fun q a => (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim q)) a⟩
theorem zgU (H:ℕ → ℕ → ℂ) {C:ℝ}
    (hC:0≤C) (hH : ∀ N n,‖H N n‖ ≤ C) (r:ℕ → ℕ) (hr:StrictMono r)
    {β:ℂ} (hmean:Tendsto (fun N => (∑ n ∈ range (r N),H (r N) n)/(r N:ℂ))
      atTop (nhds β)) :
    ∃ (s:ℕ → ℕ),StrictMono s ∧ ∃ W:ResidueProfile,W.mean = β ∧
      ∀ (B L:ℕ) (τ C' : ℝ) (T:ℕ),
        Tendsto (fun N => (∑ n ∈ range (r (s N)),H (r (s N)) n *
          (zaD B L τ C' (zaG B T) n:ℂ)) /
            (r (s N):ℂ)) atTop
          (nhds (W.correlation (zbn B) (zbl B L τ C' T))):=by
  obtain ⟨s,hs,V,hV⟩:=zgS H hC hH r
  let t:ℕ → ℕ:=r ∘ s
  have ht:StrictMono t:=hr.comp hs
  have hbound (q:ℕ+) (a:ZMod (q:ℕ)) : ‖V q a‖ ≤ C:=
    zjg H hH ht (hV q a)
  have henergy (q:ℕ+):zaq (V q)≤C^2:=by
    unfold zaq
    have hq:(0:ℝ) < (q:ℕ):=by exact_mod_cast q.pos
    apply (div_le_iff₀ hq).mpr
    calc
      _ ≤ ∑ _a:ZMod (q:ℕ),C^2:=sum_le_sum fun a _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hbound q a) 2
      _ = _:=by simp [mul_comm]
  let W:ResidueProfile:={
    value:=V
    compatible:=zjh H t V hV
    energy_bounded:=⟨C^2,by rintro _ ⟨q,rfl⟩; exact henergy q⟩ }
  have hW (q:ℕ+) (f:ZMod (q:ℕ) → ℂ):=zds H t V hV q f
  have hm:=hW 1 (fun _ => 1)
  simp only [zbP,mul_one] at hm
  have hβ:W.mean = β:=tendsto_nhds_unique hm (hmean.comp hs.tendsto_atTop)
  refine ⟨s,hs,W,hβ,?_⟩
  intro B L τ C' T
  have h:=hW (zbn B) (zbl B L τ C' T)
  have he (n:ℕ):zbl B L τ C' T (n:ZMod (zbn B:ℕ)) =
      (zaD B L τ C' (zaG B T) n:ℂ):=by
    exact congrArg (fun x:ℝ => (x:ℂ))
      (zeq B L n τ C' (zaG B T))
  simpa only [zbP,he,ResidueProfile.correlation,t,Function.comp_def] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zir [hMom:Fact zbz]
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput)
    {ι:Type*} [Fintype ι]
    (J:ℕ) (hJ:0 < J) (k:ι → ℕ) (hk : ∀ i,1≤k i)
    (z:ι → ℂ) (hz : ∀ i,‖z i‖ = 1)
    (H:ℕ → ℕ → ℂ) (hH : ∀ N n,‖H N n‖ ≤ 2)
    (r:ℕ → ℕ) (hr:StrictMono r) {β:ℂ} (hβ:β ≠ 0)
    (hmean:Tendsto (fun N => (∑ n ∈ range (r N),
      star (zaA J k z (r N) n)*H (r N) n)/(r N:ℂ)) atTop (nhds β)) :
    ∃ (s:ℕ → ℕ),StrictMono s ∧ ∃ e:ℝ,0 < e ∧
      ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ → ∃ C₀:ℝ,0≤C₀ ∧
        ∀ C:ℝ,C₀≤C → ∀ᶠ B:ℕ in atTop,∀ᶠ N:ℕ in atTop,
          e≤zbE B L τ C (zaB B)
            (zaj (zae B)) (H (r (s N))) (r (s N)) /
              ((B:ℝ)*zae B):=by
  let A:ℕ → ℕ → ℂ:=fun N n => star (zaA J k z N n)*H N n
  have hA : ∀ N n,‖A N n‖ ≤ 2:=by
    intro N n
    dsimp only [A]
    rw [norm_mul,norm_star]
    have hg:=zcN (fun i => primeBin (N:ℝ) J (k i)) z hz n
    exact (mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans (by simpa using hH N n)
  obtain ⟨s,hs,W,hW,hl⟩:=zgU A (by norm_num) hA r hr hmean
  obtain ⟨d,hd,hdB⟩:=zjD hFord hM W (by rwa [hW])
  let δ:ℝ:=d*‖β‖/2
  have hδ:0 < δ:=div_pos (mul_pos hd (norm_pos_iff.mpr hβ)) (by norm_num)
  refine ⟨s,hs,δ^2/2,div_pos (sq_pos_of_pos hδ) (by norm_num),?_⟩
  intro L τ hL hτ
  obtain ⟨C₀,hC₀,hCb⟩:=hdB L τ hL hτ
  refine ⟨C₀,hC₀,?_⟩
  intro C hC
  filter_upwards [hCb C hC zae zcD,
    zcD,eventually_gt_atTop 1] with B hBW hTB hB
  apply zfy J hJ k hk z hz H (r ∘ s) (hr.comp hs) hB hTB.1 L τ C hδ
    (w:=W.correlation (zbn B)
      (zbl B L τ C (zae B)))
  · rw [hW] at hBW
    dsimp only [δ]
    linarith
  · exact hl B L τ C (zae B)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zis [hMom:Fact zbz]
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput)
    {ι κ:Type*} [Fintype ι] [Fintype κ]
    (J₁:ℕ) (hJ₁:0 < J₁) (k₁:ι → ℕ) (hk₁ : ∀ i,1≤k₁ i)
    (z₁:ι → ℂ) (hz₁ : ∀ i,‖z₁ i‖ = 1)
    (J₂:ℕ) (hJ₂:0 < J₂) (k₂:κ → ℕ) (hk₂ : ∀ i,1≤k₂ i)
    (z₂:κ → ℂ) (hz₂ : ∀ i,‖z₂ i‖ = 1) (μ:ℂ) (hμ : ‖μ‖ ≤ 1)
    (r:ℕ → ℕ) (hr:StrictMono r) {β:ℂ} (hβ:β ≠ 0)
    (hmean:Tendsto (fun N => (∑ n ∈ range (r N),
      star (zaA J₁ k₁ z₁ (r N) n)*(zaA J₂ k₂ z₂ (r N) (n+1)-μ)) /
        (r N:ℂ)) atTop (nhds β)) :
    ∃ (s:ℕ → ℕ),StrictMono s ∧ ∃ e:ℝ,0 < e ∧
      ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ → τ≤zby →
        ∃ C₀:ℝ,0≤C₀ ∧ ∀ C:ℝ,C₀≤C →
          ∀ᶠ B:ℕ in atTop,∀ᶠ N:ℕ in atTop,
            e≤zaO B L τ C (zae B) (r (s N))
              (fun n => zaA J₂ k₂ z₂ (r (s N)) n-μ) /
                ((B:ℝ)*zae B):=by
  let H:ℕ → ℕ → ℂ:=fun N n => zaA J₂ k₂ z₂ N (n+1)-μ
  have hH : ∀ N n,‖H N n‖ ≤ 2:=fun N n =>
    zdm (fun i => primeBin (N:ℝ) J₂ (k₂ i)) z₂ hz₂ μ hμ (n+1)
  obtain ⟨s,hs,e,he,hE⟩:=zir
    hFord hM J₁ hJ₁ k₁ hk₁ z₁ hz₁ H hH r hr hβ hmean
  refine ⟨s,hs,e/2,half_pos he,?_⟩
  intro L τ hL hτ hτsmall
  obtain ⟨C₀,hC₀,hC⟩:=hE L τ hL hτ
  refine ⟨C₀,hC₀,?_⟩
  intro C hCC
  have hOff:=ziI hFord hM hL hτ.le hτsmall C H hH (r ∘ s) (hr.comp hs) he (hC C hCC)
  filter_upwards [hOff,zdw] with B hB hT
  have hgraph:=zgl J₂ hJ₂ k₂ hk₂ z₂ μ B L τ C
    (zae B) hT
  filter_upwards [hB,(hr.comp hs).tendsto_atTop.eventually hgraph] with N hN hGN
  simp only [Function.comp_apply] at hGN
  change e/2≤zbR B L τ C (zaB B)
    (zaj (zae B))
    (fun m => zaA J₂ k₂ z₂ (r (s N)) (m+1)-μ) (r (s N))/_ at hN
  rwa [hGN] at hN
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem zfE (A T:ℕ) (hT:0 < T) :
    (((T/A:ℕ):ℝ)/(T:ℝ)+(T:ℝ)/(A*T:ℕ))≤2/(A:ℝ):=by
  have hT' : (T:ℝ) ≠ 0:=by exact_mod_cast hT.ne'
  have hfloor:=div_le_div_of_nonneg_right
    (Nat.cast_div_le (m:=T) (n:=A):((T/A:ℕ):ℝ)≤(T:ℝ)/A)
    (Nat.cast_nonneg T)
  have he1:((T:ℝ)/A)/T=1/(A:ℝ):=by field_simp
  have he2:(T:ℝ)/(A*T:ℕ)=1/(A:ℝ):=by push_cast; field_simp
  rw [he1] at hfloor
  rw [he2]
  rw [show (2:ℝ)/(A:ℝ)=1/(A:ℝ)+1/(A:ℝ) by ring]
  linarith only [hfloor]
theorem ziH
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hMertens:PublishedInputs.PrimeReciprocalMertensInput)
    {e:ℝ} (he:0 < e) :
    ∃ A:ℕ,0 < A ∧ ∀ (L:ℕ) (τ C:ℝ) (r:ℕ → ℕ),StrictMono r →
      ∀ F:ℕ → ℕ → ℂ,(∀ N n,‖F N n‖ ≤ 2) →
      (∀ᶠ B:ℕ in atTop,∀ᶠ N:ℕ in atTop,
        e≤zaO B L τ C (zae B) (r N) (F (r N)) /
          ((B:ℝ)*zae B)) →
      ∀ᶠ B:ℕ in atTop,∀ᶠ N:ℕ in atTop,
        e/2≤zbL B L τ C (zae B) (r N)
          (zae B/A) (A*zae B) (F (r N)):=by
  obtain ⟨K,hK,happrox⟩:=zfd hFord hMertens
  obtain ⟨A,hA⟩:=exists_nat_gt (max (1:ℝ) (8*K/e))
  have hA1:(1:ℝ) < A:=lt_of_le_of_lt (le_max_left _ _) hA
  have hApos:0 < A:=by exact_mod_cast (lt_trans (by norm_num:(0:ℝ) < 1) hA1)
  have hAlarge:8*K/e < (A:ℝ):=lt_of_le_of_lt (le_max_right _ _) hA
  have herror:K*(2/(A:ℝ)) < e/4:=by
    have hAreal:(0:ℝ) < A:=by exact_mod_cast hApos
    have hprod:=(div_lt_iff₀ he).mp hAlarge
    have hh:8*K/(A:ℝ) < e:=(div_lt_iff₀ hAreal).mpr (by nlinarith only [hprod])
    calc
      _=(8*K/(A:ℝ))/4:=by ring
      _ < e/4:=div_lt_div_of_pos_right hh (by norm_num)
  refine ⟨A,hApos,?_⟩
  intro L τ C r hr F hF hgraph
  filter_upwards [happrox,hgraph,zcD,
    zdw] with B hB hGraph hT hTc
  let T:=zae B
  have hTM:T≤A*T:=by nlinarith [hApos]
  have happ:=hB T hT.1 hT.2 hTc (T/A) (A*T) (Nat.div_le_self _ _) hTM
    (e/4) (by positivity)
  filter_upwards [hr.tendsto_atTop.eventually happ,hGraph] with N hN hGN
  have hbound:=hN L τ C (F (r N)) (hF (r N))
  have hscale:=mul_le_mul_of_nonneg_left (zfE A T hT.1) hK.le
  have hdiff:=(le_abs_self
    (zaO B L τ C T (r N) (F (r N))/((B:ℝ)*T) -
      zbL B L τ C T (r N) (T/A) (A*T) (F (r N)))).trans hbound
  change e≤zaO B L τ C T (r N) (F (r N))/((B:ℝ)*T) at hGN
  linarith only [hdiff,hGN,hscale,herror]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ziq [hMom:Fact zbz]
    (hFord:PublishedInputs.FordUpperSieveInput)
    (hM:PublishedInputs.PrimeReciprocalMertensInput)
    {ι κ:Type*} [Fintype ι] [Fintype κ]
    (J₁:ℕ) (hJ₁:0 < J₁) (k₁:ι → ℕ) (hk₁ : ∀ i,1≤k₁ i)
    (z₁:ι → ℂ) (hz₁ : ∀ i,‖z₁ i‖ = 1)
    (J₂:ℕ) (hJ₂:0 < J₂) (k₂:κ → ℕ) (hk₂ : ∀ i,1≤k₂ i)
    (z₂:κ → ℂ) (hz₂ : ∀ i,‖z₂ i‖ = 1) (μ:ℂ) (hμ : ‖μ‖ ≤ 1)
    (r:ℕ → ℕ) (hr:StrictMono r) {β:ℂ} (hβ:β ≠ 0)
    (hmean:Tendsto (fun N => (∑ n ∈ range (r N),
      star (zaA J₁ k₁ z₁ (r N) n)*(zaA J₂ k₂ z₂ (r N) (n+1)-μ)) /
        (r N:ℂ)) atTop (nhds β)) :
    ∃ (s:ℕ → ℕ),StrictMono s ∧ ∃ (e:ℝ) (A:ℕ),0 < e ∧ 0 < A ∧
      ∀ (L:ℕ) (τ:ℝ),0 < L → 0 < τ → τ≤zby →
        ∃ C₀:ℝ,0≤C₀ ∧ ∀ C:ℝ,C₀≤C →
          ∀ᶠ B:ℕ in atTop,∀ᶠ N:ℕ in atTop,
            e≤zbL B L τ C (zae B) (r (s N))
              (zae B/A) (A*zae B)
              (fun n => zaA J₂ k₂ z₂ (r (s N)) n-μ):=by
  obtain ⟨s,hs,e,he,hgraph⟩:=zis
    hFord hM J₁ hJ₁ k₁ hk₁ z₁ hz₁ J₂ hJ₂ k₂ hk₂ z₂ hz₂ μ hμ r hr hβ hmean
  obtain ⟨A,hA,hblocks⟩:=ziH hFord hM he
  refine ⟨s,hs,e/2,A,half_pos he,hA,?_⟩
  intro L τ hL hτ hτsmall
  obtain ⟨C₀,hC₀,hC⟩:=hgraph L τ hL hτ hτsmall
  refine ⟨C₀,hC₀,?_⟩
  intro C hCC
  exact hblocks L τ C (r ∘ s) (hr.comp hs)
    (fun N n => zaA J₂ k₂ z₂ N n-μ)
    (fun N n => zdm
      (fun i => primeBin (N:ℝ) J₂ (k₂ i)) z₂ hz₂ μ hμ n) (hC C hCC)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology
noncomputable def zcI {ι:Type*} [Fintype ι]
    (J₁:ℕ) (k₁:ι → ℕ) (z₁:ι → ℂ) (J₂:ℕ)
    (z₂:Fin (J₂-1) → ℂ) (μ:ℂ) (N:ℕ):ℂ:=
  (∑ n ∈ range N,star (zaA J₁ k₁ z₁ N n) *
    (zaA J₂ (fun i:Fin (J₂-1) => i.val+1) z₂ N (n+1)-μ))/(N:ℂ)
theorem zgk {ι:Type*} [Fintype ι]
    (J₁:ℕ) (k₁:ι → ℕ) (z₁:ι → ℂ) (hz₁ : ∀ i,‖z₁ i‖ = 1)
    (J₂:ℕ) (z₂:Fin (J₂-1) → ℂ) (hz₂ : ∀ i,‖z₂ i‖ = 1)
    (μ:ℂ) (hμ : ‖μ‖ ≤ 1) (N:ℕ) :
    ‖zcI J₁ k₁ z₁ J₂ z₂ μ N‖ ≤ 2:=by
  have hterm (n:ℕ) : ‖star (zaA J₁ k₁ z₁ N n) *
      (zaA J₂ (fun i:Fin (J₂-1) => i.val+1) z₂ N (n+1)-μ)‖ ≤ 2:=by
    rw [norm_mul,norm_star]
    have h₁:=zcN (fun i => primeBin (N:ℝ) J₁ (k₁ i)) z₁ hz₁ n
    have h₂:=zdm (fun i:Fin (J₂-1) => primeBin (N:ℝ) J₂ (i.val+1))
      z₂ hz₂ μ hμ (n+1)
    exact (mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  unfold zcI
  rw [norm_div,Complex.norm_natCast]
  by_cases hN:N=0
  · simp [hN]
  have hs:=norm_sum_le_of_le (range N) (fun n _ => hterm n)
  simp only [sum_const,nsmul_eq_mul,Finset.card_range] at hs
  exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hN:(0:ℝ) < N)).mpr (by simpa only [mul_comm] using hs)
end JointDickman
end OAI
open OAI.JointDickman Filter Topology Finset OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1

set_option maxHeartbeats 600000 in
private theorem zil :
    moments.choose=fun B L t C T =>
      zaK B L t C (zaG B T):=
  moments.choose_spec
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
open ArithmeticFunction (cardFactors) in
open scoped Classical in
open Real in
private theorem zhU (B N A:ℕ) (t C:ℝ) (f:ℕ → ℂ) :
    graphMean.choose B t C N A f =
    zbL B 10000 t C (zae B) N
      (zae B/A) (A*zae B) f:=by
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
       zbL B 10000 t C (zae B) N
         (zae B/A) (A*zae B) f
  intro T M y r P V S e good w v h U p d G J
  have hw:w=zan B 10000 t C:=by
    funext n
    have hg:good n ↔ zbZ B 10000 t C (zaI B n):=by rfl
    by_cases hn:good n
    · simp only [w,zan,zbi,if_pos hn,if_pos (hg.mp hn)] <;> rfl
    · simp only [w,zan,zbi,if_neg hn,if_neg (mt hg.mpr hn)]
  have hv:v=zag B 10000 t C:=by
    funext n
    have hg:good n ↔ zbZ B 10000 t C (zaI B n):=by rfl
    by_cases hn:good n
    · simp only [v,zag,if_pos hn,if_pos (hg.mp hn)] <;> rfl
    · simp only [v,zag,if_neg hn,if_neg (mt hg.mpr hn)]
  rw [hw,hv]
  rfl


set_option maxHeartbeats 1400000 in
theorem OMA.solution:OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1.H2:=by
  intro hmr momentsBound upper
  rw [zil] at momentsBound
  letI:Fact zbz:=⟨momentsBound⟩
  intro J hJ L z w hz hw u hu hcenter
  let k:=fun i:Fin (J-1) => i.val+1
  have hk (i:Fin (J-1)):1≤k i:=Nat.succ_pos _
  change Tendsto (zcI J k z J w u) atTop (𝓝 0)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨r,hr,hnr⟩:=strictMono_subseq_of_tendsto_atTop hns
  have hbound (n:ℕ):zcI J k z J w u (ns (r n)) ∈
      Metric.closedBall (0:ℂ) 2:=by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact zgk J k z hz J w hw u hu _
  obtain ⟨β,_,s,hs,hlim⟩:=(isCompact_closedBall (0:ℂ) 2).tendsto_subseq hbound
  have hzero:β=0:=by
    by_contra hβ
    obtain ⟨l,hl,e,A,he,hA,hpos⟩:=ziq
      zhp hmr J hJ k hk z hz J hJ k hk w hw u hu
      (ns ∘ r ∘ s) (hnr.comp hs) hβ hlim
    obtain ⟨t,ht,ht',hneg⟩:=upper J hJ w hw u hu hcenter A hA
    obtain ⟨c,_,hp⟩:=hpos 10000 t (by norm_num) ht ht'
    obtain ⟨C,hc,hC⟩:=((eventually_ge_atTop c).and (hneg e he)).exists
    obtain ⟨B,hB,hB'⟩:=((hp C hc).and hC).exists
    have hsub:=((hnr.comp hs).comp hl).tendsto_atTop.eventually hB'
    obtain ⟨N,hN,hN'⟩:=(hB.and hsub).exists
    rw [zhU] at hN'
    exact (not_lt_of_ge hN) hN'
  exact ⟨r ∘ s,by simpa only [hzero,Function.comp_def] using hlim⟩
