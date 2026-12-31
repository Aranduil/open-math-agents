import OMAReductions.R_mo_78026_R3_H3_R1_H4_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), mo-78026.R2, openai/math and sphere-eversion.
See mo-78026.R3 for the full attribution and shallow-tree reorganization. -/

noncomputable section
namespace OAI
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace NF
lemma ZuN (X Y B:Vec):X ⬝ᵥ zf9 X Y B=0:=by
  simp [dotProduct,Fin.sum_univ_succ,zf9,minor3]
  ring
lemma ZuO (X Y B:Vec):Y ⬝ᵥ zf9 X Y B=0:=by
  simp [dotProduct,Fin.sum_univ_succ,zf9,minor3]
  ring
lemma ZuP (X Y B:Vec):B ⬝ᵥ zf9 X Y B=0:=by
  simp [dotProduct,Fin.sum_univ_succ,zf9,minor3]
  ring
lemma zBX (X Y B:Vec):
    X ⬝ᵥ zkh X Y B=0∧Y ⬝ᵥ zkh X Y B=0∧B ⬝ᵥ zkh X Y B=0:=by
  simp only [zkh,dotProduct_smul,smul_eq_mul,ZuN,ZuO,
    ZuP,mul_zero,and_self]
lemma zBY {X Y B:Vec} (hD:gramDet X Y≠ 0) (hB:B≠ 0)
    (hX:X ⬝ᵥ B=0) (hY:Y ⬝ᵥ B=0):zkh X Y B ⬝ᵥ zkh X Y B=1:=by
  have hp:=zM5 hD hB hX hY
  have hs:Real.sqrt (zf9 X Y B ⬝ᵥ zf9 X Y B)≠ 0:=ne_of_gt (Real.sqrt_pos.2 hp)
  have he:=Real.sq_sqrt hp.le
  simp only [zkh,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  field_simp
  nlinarith [he]
end NF
end SR
end
public lemma zsw {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f:E→L[ℝ] E} (hf:f.IsInvertible):
    ∀ᶠ g:E→L[ℝ] E in nhds f,g.IsInvertible:=by
  obtain ⟨e,rfl⟩:=hf
  have hu:IsUnit (e:E→L[ℝ] E):=⟨ContinuousLinearEquiv.toUnit e,rfl⟩
  filter_upwards [Units.isOpen.mem_nhds hu] with g hg
  obtain ⟨u,rfl⟩:=hg
  exact ⟨ContinuousLinearEquiv.ofUnit u,rfl⟩
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zai
open SM
public def ziq (P:zaT) (xi:Fin 3→ Base):
    zae.Tensor→L[ℝ] zae.Tensor:=
  ∑ i,(P.Q i).smulRight (zdC (xi i))
end zai
end SR
end
section
open MeasureTheory
open scoped ContDiff BigOperators
namespace SR
namespace zb2
public abbrev Plane:=Fin 2→ ℝ
public def augment (v:Plane):Moments:= ![1,v 0,v 1]
public def background (p:ℝ→ Plane):Moments:= ∫ t in 0..1,augment (p t)
public def column (p:ℝ→ Plane) (ψ:ℝ→ ℝ):Moments:=
  ∫ t in 0..1,ψ t • augment (p t)
public def zm0 (p:ℝ→ Plane) (ψ:Fin 3→ ℝ→ ℝ):Moments→L[ℝ] Moments:=
  ∑ i:Fin 3,(ContinuousLinearMap.proj i).smulRight (column p (ψ i))
lemma ZFu (p:ℝ→ Plane) (ψ:Fin 3→ ℝ→ ℝ) (w:Moments):
    zm0 p ψ w= ∑ i,w i • column p (ψ i):=by
  simp [zm0,ContinuousLinearMap.smulRight_apply]
lemma zvG:Continuous augment:=by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [augment] <;> fun_prop
lemma zKn (ε:ℝ) (ψ:Fin 3→ ℝ→ ℝ) (w:Moments)
    (hp: ∀ i,Function.Periodic (ψ i) 1):Function.Periodic (density ε ψ w) 1:=by
  intro t
  simp only [density]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hp i t]
lemma Zui {p:ℝ→ Plane} (hp:Continuous p)
    {ψ:Fin 3→ ℝ→ ℝ} (hψ: ∀ i,Continuous (ψ i)) (ε:ℝ) (w:Moments):
    (∫ t in 0..1,density ε ψ w t • augment (p t))=
      ε • background p + zm0 p ψ w:=by
  have hc:Continuous (fun t=>augment (p t)):=zvG.comp hp
  have he:Continuous (fun t=>ε • augment (p t)):=hc.const_smul ε
  have hs:Continuous (fun t=>(∑ i,w i * ψ i t) • augment (p t)):=
    (continuous_finsetSum _ (fun i _=>continuous_const.mul (hψ i))).smul hc
  simp_rw [density,add_smul]
  rw [intervalIntegral.integral_add
    (f:=fun t=>ε • augment (p t))
    (g:=fun t=>(∑ i,w i * ψ i t) • augment (p t))
    (he.intervalIntegrable _ _)
    (hs.intervalIntegrable _ _),intervalIntegral.integral_smul]
  congr 1
  simp_rw [Finset.sum_smul]
  rw [intervalIntegral.integral_finsetSum]
  · rw [ZFu]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_smul,intervalIntegral.integral_smul,column]
  · intro i _
    exact ((continuous_const.mul (hψ i)).smul hc).intervalIntegrable _ _
public def weights (p:ℝ→ Plane) (ψ:Fin 3→ ℝ→ ℝ) (ε:ℝ) (c:Plane):Moments:=
  (zm0 p ψ).inverse (augment c - ε • background p)
lemma ZSf {p:ℝ→ Plane} (hp:Continuous p)
    {ψ:Fin 3→ ℝ→ ℝ} (hψ: ∀ i,Continuous (ψ i))
    (hM:(zm0 p ψ).IsInvertible) (ε:ℝ) (c:Plane):
    (∫ t in 0..1,density ε ψ (weights p ψ ε c) t • augment (p t))=augment c:=by
  rw [Zui hp hψ]
  unfold weights
  rw [hM.self_apply_inverse]
  abel
end zb2
end SR
end
section
namespace SR
namespace zb2
lemma zMc {ρ:ℝ→ ℝ} {p:ℝ→ Plane} {c:Plane}
    (hρ:Continuous ρ) (hp:Continuous p)
    (hm:(∫ t in 0..1,ρ t • augment (p t))=augment c):
    (∫ t in 0..1,ρ t)=1∧(∫ t in 0..1,ρ t • p t)=c:=by
  have hi:IntervalIntegrable (fun t=>ρ t • augment (p t)) MeasureTheory.volume 0 1:=
    (hρ.smul (zvG.comp hp)).intervalIntegrable 0 1
  have hpi:IntervalIntegrable (fun t=>ρ t • p t) MeasureTheory.volume 0 1:=
    (hρ.smul hp).intervalIntegrable 0 1
  have hcoord (i:Fin 3):
      (∫ t in 0..1,(ρ t • augment (p t)) i)=(augment c) i:=by
    have he:=congrArg (fun x:Moments=>x i) hm
    have hev:(∫ t in 0..1,ρ t • augment (p t)) i=
        ∫ t in 0..1,(ρ t • augment (p t)) i:=
      ((ContinuousLinearMap.proj i:Moments→L[ℝ] ℝ).intervalIntegral_comp_comm hi).symm
    rwa [hev] at he
  constructor
  · simpa [augment] using hcoord 0
  · ext i
    have hev:(∫ t in 0..1,ρ t • p t) i= ∫ t in 0..1,(ρ t • p t) i:=
      ((ContinuousLinearMap.proj i:Plane→L[ℝ] ℝ).intervalIntegral_comp_comm hpi).symm
    rw [hev]
    fin_cases i
    · simpa [augment] using hcoord 1
    · simpa [augment] using hcoord 2
end zb2
end SR
end
section
open scoped Matrix ContDiff
namespace SR
namespace VF
open NF
lemma ZlH {u v:Vec} {t:ℝ}
    (hv:v≠ 0) (ht:t∈ Set.Icc (0:ℝ) 1) (hu:t=0→ u≠ 0)
    (hanti:t < 1→ ∀ r:ℝ,0 < r→ u≠ -r • v):blend u v t≠ 0:=by
  by_cases ht0:t=0
  · simpa [blend,ht0] using hu ht0
  by_cases ht1:t=1
  · simpa [blend,ht1] using hv
  have htpos:0 < t:=lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have htlt:t < 1:=lt_of_le_of_ne ht.2 ht1
  have hden:0 < 1 - t:=sub_pos.mpr htlt
  intro hz
  apply hanti htlt (t / (1 - t)) (div_pos htpos hden)
  ext i
  have hi:(1 - t) * u i + t * v i=0:=congrFun hz i
  change u i= -(t / (1 - t)) * v i
  field_simp [hden.ne']
  linear_combination hi
public def second (Y C u v:Vec) (t:ℝ):Vec:=zkh Y C (first u v t)
lemma Zzo {Y C u v:Vec} {t:ℝ}
    (hD:gramDet Y C≠ 0) (hn:blend u v t≠ 0)
    (hYu:Y ⬝ᵥ u=0) (hYv:Y ⬝ᵥ v=0)
    (hCu:C ⬝ᵥ u=0) (hCv:C ⬝ᵥ v=0):
    first u v t ⬝ᵥ first u v t=1∧
      second Y C u v t ⬝ᵥ second Y C u v t=1∧
      first u v t ⬝ᵥ second Y C u v t=0∧
      Y ⬝ᵥ first u v t=0∧C ⬝ᵥ first u v t=0∧
      Y ⬝ᵥ second Y C u v t=0∧C ⬝ᵥ second Y C u v t=0:=by
  have hfirst:=zo8 hn
  have hnonzero:=zAr hn
  have hY:=zoU hYu hYv t
  have hC:=zoU hCu hCv t
  have hsecond:=zBY hD hnonzero hY hC
  have horth:=zBX Y C (first u v t)
  exact ⟨hfirst,hsecond,horth.2.2,hY,hC,horth.1,horth.2.1⟩
end VF
end SR
end
section
open scoped Matrix
namespace SR
namespace VF
open NF RM
lemma ZXd {X Y B C:Vec} {a b:ℝ}
    (hXB:X ⬝ᵥ B=0) (hYB:Y ⬝ᵥ B=0)
    (hC:C=a • X + b • Y + B):
    gramDet Y C=a ^ 2 * gramDet X Y + (Y ⬝ᵥ Y) * (B ⬝ᵥ B):=by
  rw [hC]
  simp only [gramDet,dotProduct_add,add_dotProduct,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm B X,dotProduct_comm B Y,dotProduct_comm Y X,
    hXB,hYB,mul_zero,add_zero,zero_add]
  ring
lemma zHG {X Y B C:Vec} {a b:ℝ}
    (hD:gramDet X Y≠ 0) (ha:a≠ 0)
    (hXB:X ⬝ᵥ B=0) (hYB:Y ⬝ᵥ B=0)
    (hC:C=a • X + b • Y + B):0 < gramDet Y C:=by
  rw [ZXd hXB hYB hC]
  exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero ha) (zLz hD))
    (mul_nonneg (Finset.sum_nonneg (fun i _=>mul_self_nonneg (Y i)))
      (Finset.sum_nonneg (fun i _=>mul_self_nonneg (B i))))
lemma Zds {X Y B C n:Vec} {a b:ℝ}
    (hD:gramDet X Y≠ 0) (ha:a≠ 0)
    (hXB:X ⬝ᵥ B=0) (hYB:Y ⬝ᵥ B=0)
    (hC:C=a • X + b • Y + B)
    (hXn:X ⬝ᵥ n=0) (hYn:Y ⬝ᵥ n=0)
    (hp:zaQ Y C n=0):n=0:=by
  let c:=((C ⬝ᵥ C) * (Y ⬝ᵥ n) - (Y ⬝ᵥ C) * (C ⬝ᵥ n)) / gramDet Y C
  let d:=((Y ⬝ᵥ Y) * (C ⬝ᵥ n) - (Y ⬝ᵥ C) * (Y ⬝ᵥ n)) / gramDet Y C
  have hspan:n=c • Y + d • C:=by
    apply sub_eq_zero.mp
    calc
      n - (c • Y + d • C)=n - c • Y - d • C:=by abel
      _=0:=hp
  have hx:c * (X ⬝ᵥ Y) + d * (a * (X ⬝ᵥ X) + b * (X ⬝ᵥ Y))=0:=by
    have he:=congrArg (fun w=>X ⬝ᵥ w) hspan
    rw [hXn,hC] at he
    simpa only [dotProduct_add,dotProduct_smul,smul_eq_mul,hXB,add_zero] using he.symm
  have hy:c * (Y ⬝ᵥ Y) + d * (a * (X ⬝ᵥ Y) + b * (Y ⬝ᵥ Y))=0:=by
    have he:=congrArg (fun w=>Y ⬝ᵥ w) hspan
    rw [hYn,hC] at he
    simpa only [dotProduct_add,dotProduct_smul,smul_eq_mul,hYB,add_zero,
      dotProduct_comm Y X] using he.symm
  have hd:d * a * gramDet X Y=0:=by
    unfold gramDet
    linear_combination (Y ⬝ᵥ Y) * hx - (X ⬝ᵥ Y) * hy
  have hd0:d=0:=(mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hD)).resolve_right ha
  have hYY:Y ⬝ᵥ Y≠ 0:=by
    intro hz
    have hY:Y=0:=dotProduct_self_eq_zero.mp hz
    apply hD
    simp [gramDet,hY]
  have hc0:c=0:=by
    rw [hd0,zero_mul,add_zero] at hy
    exact (mul_eq_zero.mp hy).resolve_right hYY
  simpa only [hc0,hd0,zero_smul,add_zero] using hspan
lemma zNO {X Y B C n:Vec} {a b:ℝ}
    (hD:gramDet X Y≠ 0) (ha:a≠ 0)
    (hXB:X ⬝ᵥ B=0) (hYB:Y ⬝ᵥ B=0)
    (hC:C=a • X + b • Y + B)
    (hXn:X ⬝ᵥ n=0) (hYn:Y ⬝ᵥ n=0) (hn:n≠ 0):
    zaQ Y C n≠ 0:=
  fun hp=>hn (Zds hD ha hXB hYB hC hXn hYn hp)
end VF
end SR
end
section
open Set
open scoped Matrix ContDiff
namespace SR
namespace VF
open NF RM
public def zln (X Y C V:Vec):Vec:=
  zaQ (zg2 X Y C V) Y C
public def zw5 (X Y C V:Vec):ℝ:=
  Real.sqrt (zln X Y C V ⬝ᵥ zln X Y C V)
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y C V:E→ Vec} {U:Set E}
lemma ZC2 (hU:IsOpen U)
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U)
    (hC:ContDiffOn ℝ ∞ C U) (hV:ContDiffOn ℝ ∞ V U)
    (hD: ∀ x∈ U,gramDet (Y x) (C x)≠ 0):
    ContDiffOn ℝ ∞ (fun x=>zg2 (X x) (Y x) (C x) (V x)) U:=by
  intro x hx
  have hm:=hU.mem_nhds hx
  exact (((hX.contDiffAt hm).sub (zgI
    (hY.contDiffAt hm) (hC.contDiffAt hm) (hX.contDiffAt hm) (hD x hx))).add
      (hV.contDiffAt hm)).contDiffWithinAt
lemma zZp (hU:IsOpen U)
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U)
    (hC:ContDiffOn ℝ ∞ C U) (hV:ContDiffOn ℝ ∞ V U)
    (hD: ∀ x∈ U,gramDet (Y x) (C x)≠ 0)
    (hYV: ∀ x∈ U,Y x ⬝ᵥ V x=0) (hCV: ∀ x∈ U,C x ⬝ᵥ V x=0)
    (hV0: ∀ x∈ U,V x≠ 0):
    ContDiffOn ℝ ∞ (fun x=>zln (X x) (Y x) (C x) (V x)) U:=by
  have hT:=ZC2 hU hX hY hC hV hD
  intro x hx
  have hm:=hU.mem_nhds hx
  exact (zgI (hT.contDiffAt hm) (hY.contDiffAt hm)
    (hC.contDiffAt hm) (zwQ (hD x hx)
      (hYV x hx) (hCV x hx) (hV0 x hx)).1).contDiffWithinAt
lemma ZaW {X Y C V:Vec} (hD:gramDet Y C≠ 0)
    (hYV:Y ⬝ᵥ V=0) (hCV:C ⬝ᵥ V=0) (hV:V≠ 0):
    0 < zw5 X Y C V:=
  Real.sqrt_pos.mpr (zhu (zwQ hD hYV hCV hV).2)
end VF
end SR
end
section
open scoped Matrix
namespace SR
namespace VF
open NF RM
lemma zKt {e₁ e₂:Vec} (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1)
    (horth:e₁ ⬝ᵥ e₂=0) (α:ℝ):direction e₁ e₂ α ⬝ᵥ direction e₁ e₂ α=1:=by
  have horth':e₂ ⬝ᵥ e₁=0:=(dotProduct_comm _ _).trans horth
  simp only [direction,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,h₁,h₂,horth,horth',mul_zero,mul_one,zero_add,add_zero]
  nlinarith [Real.sin_sq_add_cos_sq α]
lemma zRg {e₁ e₂:Vec} (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1)
    (horth:e₁ ⬝ᵥ e₂=0) (α:ℝ):
    zgi e₁ e₂ α ⬝ᵥ zgi e₁ e₂ α=1:=by
  have horth':e₂ ⬝ᵥ e₁=0:=(dotProduct_comm _ _).trans horth
  simp only [zgi,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,h₁,h₂,horth,horth',mul_zero,mul_one,zero_add,add_zero]
  nlinarith [Real.sin_sq_add_cos_sq α]
lemma zVK {e₁ e₂:Vec} (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1)
    (horth:e₁ ⬝ᵥ e₂=0) (α:ℝ):
    direction e₁ e₂ α ⬝ᵥ zgi e₁ e₂ α=0:=by
  have horth':e₂ ⬝ᵥ e₁=0:=(dotProduct_comm _ _).trans horth
  simp only [direction,zgi,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,h₁,h₂,horth,horth',mul_zero,mul_one,zero_add,add_zero]
  ring
lemma zCw {e₁ e₂ w:Vec} (h₁:w ⬝ᵥ e₁=0) (h₂:w ⬝ᵥ e₂=0) (α:ℝ):
    w ⬝ᵥ zgi e₁ e₂ α=0:=by
  simp [zgi,dotProduct_add,dotProduct_smul,h₁,h₂]
lemma zVW {X Y C V m:Vec}
    (hY:m ⬝ᵥ Y=0) (hC:m ⬝ᵥ C=0) (hV:m ⬝ᵥ V=0):
    m ⬝ᵥ zg2 X Y C V=0:=by
  simp only [zg2,dotProduct_add,dotProduct_sub,zzs hY hC,
    sub_self,hV,add_zero]
lemma zRf {X Y C e₁ e₂:Vec} (R α:ℝ)
    (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1) (horth:e₁ ⬝ᵥ e₂=0)
    (hY₁:Y ⬝ᵥ e₁=0) (hY₂:Y ⬝ᵥ e₂=0)
    (hC₁:C ⬝ᵥ e₁=0) (hC₂:C ⬝ᵥ e₂=0):
    zgi e₁ e₂ α ⬝ᵥ normalize (zln X Y C (R • direction e₁ e₂ α))=0:=by
  have hY:zgi e₁ e₂ α ⬝ᵥ Y=0:=
    (dotProduct_comm _ _).trans (zCw hY₁ hY₂ α)
  have hC:zgi e₁ e₂ α ⬝ᵥ C=0:=
    (dotProduct_comm _ _).trans (zCw hC₁ hC₂ α)
  have hV:zgi e₁ e₂ α ⬝ᵥ (R • direction e₁ e₂ α)=0:=by
    rw [dotProduct_smul,dotProduct_comm (zgi _ _ _) (direction _ _ _),
      zVK h₁ h₂ horth,smul_zero]
  have hT:=zVW (X:=X) hY hC hV
  apply zjR
  change zgi e₁ e₂ α ⬝ᵥ zaQ
    (zg2 X Y C (R • direction e₁ e₂ α)) Y C=0
  rw [zzs hT hY,hC]
lemma zXn {W m n:Vec} (hmn:m ⬝ᵥ n=0) (R d:ℝ):
    (W + (R * d) • m) ⬝ᵥ n=W ⬝ᵥ n:=by
  simp [add_dotProduct,smul_dotProduct,hmn]
lemma ZQy {W m:Vec} (hm:m ⬝ᵥ m=1) (R d:ℝ):
    (W + (R * d) • m) ⬝ᵥ m=R * d + W ⬝ᵥ m:=by
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,hm,mul_one]
  ring
end VF
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace VF
open NF RM
public def zjx (e₁ e₂:Vec):zb2.Plane→L[ℝ] Vec:=
  (ContinuousLinearMap.proj 0).smulRight e₁ + (ContinuousLinearMap.proj 1).smulRight e₂
@[simp] lemma zuM (e₁ e₂:Vec) (p:zb2.Plane):
    zjx e₁ e₂ p=p 0 • e₁ + p 1 • e₂:=rfl
lemma ZJB {e₁ e₂:Vec} {p:zb2.Plane}
    (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1) (horth:e₁ ⬝ᵥ e₂=0)
    (hp:p 0 ^ 2 + p 1 ^ 2=1):
    zjx e₁ e₂ p ⬝ᵥ zjx e₁ e₂ p=1:=by
  have horth':e₂ ⬝ᵥ e₁=0:=(dotProduct_comm _ _).trans horth
  simp only [zuM,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,h₁,h₂,horth,horth',mul_zero,zero_add,add_zero,mul_one]
  nlinarith
lemma zNt {e₁ e₂:Vec} {p:zb2.Plane}
    (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1) (horth:e₁ ⬝ᵥ e₂=0)
    (hp:p 0 ^ 2 + p 1 ^ 2=1) (R:ℝ):
    (R • zjx e₁ e₂ p) ⬝ᵥ (R • zjx e₁ e₂ p)=R ^ 2:=by
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ZJB h₁ h₂ horth hp]
  ring
lemma zNs (e₁ e₂:Vec) (R:ℝ) {p:ℝ→ zb2.Plane}
    (hp:Continuous p) {c:zb2.Plane} (hmean:(∫ t in 0..1,p t)=c):
    (∫ t in 0..1,R • zjx e₁ e₂ (p t))=R • zjx e₁ e₂ c:=by
  rw [intervalIntegral.integral_smul]
  have hi:IntervalIntegrable p MeasureTheory.volume 0 1:=hp.intervalIntegrable 0 1
  have he:=(zjx e₁ e₂).intervalIntegral_comp_comm hi
  change R • (∫ t in 0..1,(zjx e₁ e₂) (p t))=_
  rw [he,hmean]
end VF
end SR
end
section
open scoped Matrix
namespace SR
namespace VF
open NF
lemma ZXc {Y C e₁ e₂:Vec}
    (hD:gramDet Y C≠ 0) (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1)
    (h12:e₁ ⬝ᵥ e₂=0) (hY1:Y ⬝ᵥ e₁=0) (hY2:Y ⬝ᵥ e₂=0)
    (hC1:C ⬝ᵥ e₁=0) (hC2:C ⬝ᵥ e₂=0):
    LinearIndependent ℝ ![Y,C,e₁,e₂]:=by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  have he:a 0 • Y + (a 1 • C + (a 2 • e₁ + a 3 • e₂))=0:=by
    simpa [Fin.sum_univ_succ] using ha
  have hy:=congrArg (fun w=>Y ⬝ᵥ w) he
  have hc:=congrArg (fun w=>C ⬝ᵥ w) he
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,hY1,hY2,hC1,hC2,
    mul_zero,add_zero,dotProduct_zero,dotProduct_comm C Y] at hy hc
  have haD:a 0 * gramDet Y C=0:=by
    unfold gramDet
    linear_combination (C ⬝ᵥ C) * hy - (Y ⬝ᵥ C) * hc
  have hbD:a 1 * gramDet Y C=0:=by
    unfold gramDet
    linear_combination (Y ⬝ᵥ Y) * hc - (Y ⬝ᵥ C) * hy
  have ha0:=(mul_eq_zero.mp haD).resolve_right hD
  have ha1:=(mul_eq_zero.mp hbD).resolve_right hD
  have hz:a 2 • e₁ + a 3 • e₂=0:=by simpa [ha0,ha1] using he
  have h2:=congrArg (fun w=>e₁ ⬝ᵥ w) hz
  have h3:=congrArg (fun w=>e₂ ⬝ᵥ w) hz
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,h₁,h₂,h12,
    dotProduct_comm e₂ e₁,mul_one,mul_zero,add_zero,zero_add,dotProduct_zero] at h2 h3
  intro i
  fin_cases i
  · exact ha0
  · exact ha1
  · exact h2
  · exact h3
lemma ZHx {Y C e₁ e₂ w:Vec}
    (hlin:LinearIndependent ℝ ![Y,C,e₁,e₂])
    (hY:Y ⬝ᵥ w=0) (hC:C ⬝ᵥ w=0)
    (h1:e₁ ⬝ᵥ w=0) (h2:e₂ ⬝ᵥ w=0):w=0:=by
  have hs:=hlin.span_eq_top_of_card_eq_finrank (by simp [Vec])
  have hw:w∈ Submodule.span ℝ (Set.range ![Y,C,e₁,e₂]):=by
    rw [hs]
    trivial
  obtain ⟨a,ha⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  apply dotProduct_self_eq_zero.mp
  calc
    w ⬝ᵥ w=(∑ i,a i • (![Y,C,e₁,e₂] i)) ⬝ᵥ w:=by rw [ha]
    _=0:=by simp [Fin.sum_univ_succ,add_dotProduct,smul_dotProduct,hY,hC,h1,h2]
public def za9 (e₁ e₂ v:Vec):zb2.Plane:= ![v ⬝ᵥ e₁,v ⬝ᵥ e₂]
lemma zxl {Y C e₁ e₂ v:Vec}
    (hD:gramDet Y C≠ 0) (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1)
    (h12:e₁ ⬝ᵥ e₂=0) (hY1:Y ⬝ᵥ e₁=0) (hY2:Y ⬝ᵥ e₂=0)
    (hC1:C ⬝ᵥ e₁=0) (hC2:C ⬝ᵥ e₂=0)
    (hYv:Y ⬝ᵥ v=0) (hCv:C ⬝ᵥ v=0):
    zjx e₁ e₂ (za9 e₁ e₂ v)=v:=by
  apply sub_eq_zero.mp
  apply ZHx (ZXc hD h₁ h₂ h12 hY1 hY2 hC1 hC2)
  all_goals simp [zuM,za9,dotProduct_sub,dotProduct_add,
    dotProduct_smul,hY1,hY2,hC1,hC2,hYv,hCv,h₁,h₂,h12,
    dotProduct_comm e₂ e₁,dotProduct_comm e₁ v,dotProduct_comm e₂ v]
lemma zAV {Y C e₁ e₂ v:Vec}
    (hD:gramDet Y C≠ 0) (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1)
    (h12:e₁ ⬝ᵥ e₂=0) (hY1:Y ⬝ᵥ e₁=0) (hY2:Y ⬝ᵥ e₂=0)
    (hC1:C ⬝ᵥ e₁=0) (hC2:C ⬝ᵥ e₂=0)
    (hYv:Y ⬝ᵥ v=0) (hCv:C ⬝ᵥ v=0):
    (v ⬝ᵥ e₁) ^ 2 + (v ⬝ᵥ e₂) ^ 2=v ⬝ᵥ v:=by
  have hr:=zxl hD h₁ h₂ h12 hY1 hY2 hC1 hC2 hYv hCv
  have hd:=congrArg (fun w=>w ⬝ᵥ w) hr
  simpa [zuM,za9,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,h₁,h₂,h12,dotProduct_comm e₂ e₁,pow_two] using hd
end VF
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma norm_smul_normalize {v:Vec} (hv:v≠ 0):
    Real.sqrt (v ⬝ᵥ v) • normalize v=v:=by
  simp [normalize,smul_smul,(Real.sqrt_pos.mpr (zhu hv)).ne']
lemma zI2 {v e₁ e₂:Vec} (hv:v≠ 0)
    (he:e₁=normalize v) (horth:e₁ ⬝ᵥ e₂=0):
    0 < v ⬝ᵥ e₁∧v ⬝ᵥ e₂=0:=by
  refine ⟨?_,?_⟩
  · rw [he,zKA hv]
    exact Real.sqrt_pos.mpr (zhu hv)
  · calc
      v ⬝ᵥ e₂=(Real.sqrt (v ⬝ᵥ v) • e₁) ⬝ᵥ e₂:=by rw [he,norm_smul_normalize hv]
      _=0:=by rw [smul_dotProduct,horth,smul_zero]
lemma zye (v:Vec) (a:ℝ):
    zcY v a ^ 2=v ⬝ᵥ v + a ^ 2:=by
  apply Real.sq_sqrt
  exact add_nonneg (Finset.sum_nonneg fun i _=>mul_self_nonneg (v i)) (sq_nonneg a)
end VF
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace za2
open SM RM NF VF
public structure zkn (F:RField 4) (p:Base) (k:ℝ) where
  n:Vec
  m:Vec
  S:ℝ
  D:ℝ
  N:ℝ
  L:ℝ
  size_pos:0 < S
  unit_n:n ⬝ᵥ n=1
  unit_m:m ⬝ᵥ m=1
  orthogonal:n ⬝ᵥ m=0
  tangent_n:zaa dx F p ⬝ᵥ n=0∧zaa dy F p ⬝ᵥ n=0
  tangent_m:zaa dx F p ⬝ᵥ m=0∧zaa dy F p ⬝ᵥ m=0
  xx:zaf F dx dx p=((k+D^2+N^2)/S) • n+L • m
  xy:zaf F dx dy p=D • n+N • m
  yy:zaf F dy dy p=S • n
lemma zWy {F:RField 4} (hF:ContDiff ℝ ∞ F) (p:Base)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hB:zaf F dy dy p≠ 0):
    ∃ d:zkn F p
      (zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p),
      d.n=normalize (zaf F dy dy p)∧
      d.m=zkh (zaa dx F p) (zaa dy F p) d.n∧
      d.S=Real.sqrt (zaf F dy dy p ⬝ᵥ zaf F dy dy p)∧
      d.D=zaf F dx dy p ⬝ᵥ d.n∧
      d.N=zaf F dx dy p ⬝ᵥ d.m∧
      d.L=zaf F dx dx p ⬝ᵥ d.m:=by
  let X:=zaa dx F p
  let Y:=zaa dy F p
  let B:=zaf F dy dy p
  let n:=normalize B
  let m:=zkh X Y n
  let S:=Real.sqrt (B ⬝ᵥ B)
  let Bxx:=zaf F dx dx p
  let Bxy:=zaf F dx dy p
  let D:=Bxy ⬝ᵥ n
  let N:=Bxy ⬝ᵥ m
  let L:=Bxx ⬝ᵥ m
  let k:=zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p
  have hperp (v w:Base):X ⬝ᵥ zaf F v w p=0∧
      Y ⬝ᵥ zaf F v w p=0:=zgb X Y _ hD
  have hn:n ⬝ᵥ n=1:=zo8 hB
  have hnn:n≠ 0:=zAr hB
  have hXn:X ⬝ᵥ n=0:=zjR (hperp dy dy).1
  have hYn:Y ⬝ᵥ n=0:=zjR (hperp dy dy).2
  obtain ⟨hXm,hYm,hnm⟩:=zBX X Y n
  have hm:m ⬝ᵥ m=1:=zBY hD hnn hXn hYn
  have hS:0 < S:=Real.sqrt_pos.mpr (VF.zhu hB)
  have hyy:B=S • n:=(norm_smul_normalize hB).symm
  have hreconstruct (v w:Base):zaf F v w p=
      (zaf F v w p ⬝ᵥ n) • n+(zaf F v w p ⬝ᵥ m) • m:=by
    have hr:=zxl hD hn hm hnm hXn hXm hYn hYm
      (hperp v w).1 (hperp v w).2
    simpa only [zuM,VF.za9,Matrix.cons_val_zero,
      Matrix.cons_val_one] using hr.symm
  have hlength:D^2+N^2=Bxy ⬝ᵥ Bxy:=
    zAV hD hn hm hnm hXn hXm hYn hYm (hperp dx dy).1 (hperp dx dy).2
  have hgauss:Bxx ⬝ᵥ B-Bxy ⬝ᵥ Bxy=k:=zwE hF p hD
  rw [hyy,dotProduct_smul] at hgauss
  change S*(Bxx ⬝ᵥ n)-Bxy ⬝ᵥ Bxy=k at hgauss
  have hcoef:Bxx ⬝ᵥ n=(k+D^2+N^2)/S:=by
    apply (eq_div_iff hS.ne').mpr
    nlinarith
  refine ⟨{
    n:=n
    m:=m
    S:=S
    D:=D
    N:=N
    L:=L
    size_pos:=hS
    unit_n:=hn
    unit_m:=hm
    orthogonal:=hnm
    tangent_n:=⟨hXn,hYn⟩
    tangent_m:=⟨hXm,hYm⟩
    xx:= ?_
    xy:=hreconstruct dx dy
    yy:=hyy },rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [hreconstruct dx dx]
  change (Bxx ⬝ᵥ n) • n+L • m=_
  rw [hcoef]
end za2
end SR
end
section
open scoped Matrix
namespace SR
namespace za2
open NF RM VF
lemma Zdp {J:zbI} (hJ:J∈ zcG):
    zgu J ⬝ᵥ zgu J=1:=
  zBY hJ.1 (zAr hJ.2)
    (zF1 hJ).1 (zF1 hJ).2
lemma ZLT (J:zbI):
    J 0 ⬝ᵥ zgu J=0∧J 1 ⬝ᵥ zgu J=0∧
      zbt J ⬝ᵥ zgu J=0:=zBX _ _ _
lemma Zdo {J:zbI} (hJ:J∈ zcG)
    {u:Vec} (hu:u ⬝ᵥ u=1) (hXu:J 0 ⬝ᵥ u=0) (hYu:J 1 ⬝ᵥ u=0)
    (hnu:zbt J ⬝ᵥ u=0) (W:Vec):
    |W ⬝ᵥ zgu J| = |W ⬝ᵥ u| :=by
  have hp:=zF1 hJ
  have hm:=ZLT J
  have hr:=zxl hJ.1 (zNM hJ)
    (Zdp hJ) hm.2.2 hp.1 hm.1 hp.2 hm.2.1 hXu hYu
  have he:(u ⬝ᵥ zgu J) • zgu J=u:=by
    simpa only [zuM,VF.za9,Matrix.cons_val_zero,Matrix.cons_val_one,
      dotProduct_comm u (zbt J),hnu,zero_smul,zero_add] using hr
  have hl:=zAV hJ.1 (zNM hJ)
    (Zdp hJ) hm.2.2 hp.1 hm.1 hp.2 hm.2.1 hXu hYu
  have hs:(u ⬝ᵥ zgu J)^2=1:=by
    simpa only [dotProduct_comm u (zbt J),hnu,zero_pow (by decide:2≠ 0),
      zero_add,hu] using hl
  have ha: |u ⬝ᵥ zgu J| =1:=by
    nlinarith [sq_abs (u ⬝ᵥ zgu J),abs_nonneg (u ⬝ᵥ zgu J)]
  calc
    |W ⬝ᵥ zgu J| = |u ⬝ᵥ zgu J| * |W ⬝ᵥ zgu J| :=by rw [ha,one_mul]
    _= |W ⬝ᵥ ((u ⬝ᵥ zgu J) • zgu J)| :=by
      rw [dotProduct_smul,smul_eq_mul,abs_mul]
    _= |W ⬝ᵥ u| :=by rw [he]
end za2
end SR
end
section
open scoped Matrix
namespace SR
namespace za2
open NF RM VF
lemma zSd {X Y C W e₁ e₂:Vec} {R α β:ℝ}
    (hD:gramDet Y C≠ 0) (hR:R≠ 0)
    (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1) (horth:e₁ ⬝ᵥ e₂=0)
    (hY₁:Y ⬝ᵥ e₁=0) (hY₂:Y ⬝ᵥ e₂=0)
    (hC₁:C ⬝ᵥ e₁=0) (hC₂:C ⬝ᵥ e₂=0):
    zrt X Y C W e₁ e₂ R α β∈ zcG:=by
  have hYV:Y ⬝ᵥ (R • direction e₁ e₂ α)=0:=by
    simp [direction,dotProduct_smul,dotProduct_add,hY₁,hY₂]
  have hCV:C ⬝ᵥ (R • direction e₁ e₂ α)=0:=by
    simp [direction,dotProduct_smul,dotProduct_add,hC₁,hC₂]
  have hV:R • direction e₁ e₂ α≠ 0:=by
    apply smul_ne_zero hR
    intro hh
    have hu:=zKt h₁ h₂ horth α
    rw [hh] at hu
    norm_num at hu
  exact zwQ hD hYV hCV hV
lemma zSc {X Y C W e₁ e₂:Vec} {R α β:ℝ}
    (hD:gramDet Y C≠ 0) (hR:R≠ 0)
    (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1) (horth:e₁ ⬝ᵥ e₂=0)
    (hY₁:Y ⬝ᵥ e₁=0) (hY₂:Y ⬝ᵥ e₂=0)
    (hC₁:C ⬝ᵥ e₁=0) (hC₂:C ⬝ᵥ e₂=0):
    |zbE (zrt X Y C W e₁ e₂ R α β) 2| =
      |W ⬝ᵥ zgi e₁ e₂ α| ∧
    |zbE (zrt X Y C W e₁ e₂ R α β) 3| = |R*β| :=by
  let J:=zrt X Y C W e₁ e₂ R α β
  have hJ:J∈ zcG:=
    zSd hD hR h₁ h₂ horth hY₁ hY₂ hC₁ hC₂
  let u:=zgi e₁ e₂ α
  have hu:u ⬝ᵥ u=1:=zRg h₁ h₂ horth α
  have hy:Y ⬝ᵥ u=0:=zCw hY₁ hY₂ α
  have hc:C ⬝ᵥ u=0:=zCw hC₁ hC₂ α
  have hv:u ⬝ᵥ (R • direction e₁ e₂ α)=0:=by
    rw [dotProduct_smul,dotProduct_comm u (direction e₁ e₂ α),
      zVK h₁ h₂ horth,smul_zero]
  have hx:J 0 ⬝ᵥ u=0:=by
    rw [dotProduct_comm]
    exact zVW ((dotProduct_comm _ _).trans hy)
      ((dotProduct_comm _ _).trans hc) hv
  have hn:zbt J ⬝ᵥ u=0:=by
    rw [dotProduct_comm]
    exact zRf R α h₁ h₂ horth hY₁ hY₂ hC₁ hC₂
  have hW:=Zdo hJ hu hx hy hn W
  have hA:=Zdo hJ hu hx hy hn ((R*β) • u)
  refine ⟨hW,?_⟩
  change |((R*β) • u) ⬝ᵥ zgu J| = |R*β|
  rw [hA,smul_dotProduct,hu,smul_eq_mul,mul_one]
lemma Zm9 {X Y C W e₁ e₂:Vec} {R α β:ℝ}
    (hD:gramDet Y C≠ 0) (hR:R≠ 0)
    (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1) (horth:e₁ ⬝ᵥ e₂=0)
    (hY₁:Y ⬝ᵥ e₁=0) (hY₂:Y ⬝ᵥ e₂=0)
    (hC₁:C ⬝ᵥ e₁=0) (hC₂:C ⬝ᵥ e₂=0):
    zbE (zrt X Y C W e₁ e₂ R α β) 3=0↔β=0:=by
  have h:=(zSc (X:=X) (W:=W) (α:=α) (β:=β) hD hR h₁ h₂ horth hY₁ hY₂ hC₁ hC₂).2
  rw [← abs_eq_zero,h,abs_eq_zero,mul_eq_zero]
  simp [hR]
end za2
end SR
end
section
open scoped Matrix BigOperators
namespace SR
namespace VF
open NF
lemma ZWB {m:Vec} (hm:m ⬝ᵥ m=1) (i:Fin 4): |m i| ≤ 1:=by
  have hs:m i ^ 2≤ m ⬝ᵥ m:=by
    simpa only [dotProduct,pow_two] using
      (Finset.single_le_sum (fun j (_:j∈ (Finset.univ:Finset (Fin 4)))=>
        mul_self_nonneg (m j)) (Finset.mem_univ i))
  rw [hm] at hs
  exact (sq_le_one_iff_abs_le_one _).mp hs
lemma zQS (W:Vec) {m:Vec} (hm:m ⬝ᵥ m=1):
    |W ⬝ᵥ m| ≤ 4 * ‖W‖ :=by
  calc
    |W ⬝ᵥ m| ≤ ∑ i:Fin 4,|W i * m i| :=Finset.abs_sum_le_sum_abs _ _
    _≤ ∑ i:Fin 4,|W i| :=by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (ZWB hm i)
    _≤ 4 * ‖W‖ :=by
      simpa only [Real.norm_eq_abs,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
        Pi.sum_norm_apply_le_norm W
lemma ZQz {W m:Vec} (hm:m ⬝ᵥ m=1) (R d:ℝ):
    |(W + (R * d) • m) ⬝ᵥ m - R * d| ≤ 4 * ‖W‖ :=by
  rw [ZQy hm]
  simpa only [add_sub_cancel_left] using zQS W hm
end VF
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zpr (Q:E→ Vec) (R:E→ ℝ) (e₁ e₂:E→ Vec)
    (α:E→ ℝ) (x v:E):Vec:=
  fderiv ℝ Q x v + (fderiv ℝ R x v) • direction (e₁ x) (e₂ x) (α x) +
    R x • (Real.cos (α x) • fderiv ℝ e₁ x v + Real.sin (α x) • fderiv ℝ e₂ x v)
lemma zIR {Q:E→ Vec} {R:E→ ℝ}
    {e₁ e₂:E→ Vec} {α:E→ ℝ} {x:E}
    (hQ:DifferentiableAt ℝ Q x) (hR:DifferentiableAt ℝ R x)
    (h₁:DifferentiableAt ℝ e₁ x) (h₂:DifferentiableAt ℝ e₂ x)
    (hα:DifferentiableAt ℝ α x) (v:E):
    fderiv ℝ (fun y=>Q y + R y • direction (e₁ y) (e₂ y) (α y)) x v=
      zpr Q R e₁ e₂ α x v +
        (R x * fderiv ℝ α x v) • zgi (e₁ x) (e₂ x) (α x):=by
  have hd:=hQ.hasFDerivAt.add (hR.hasFDerivAt.smul
    ((hα.hasFDerivAt.cos.smul h₁.hasFDerivAt).add
      (hα.hasFDerivAt.sin.smul h₂.hasFDerivAt)))
  change HasFDerivAt (fun y=>Q y + R y • direction (e₁ y) (e₂ y) (α y)) _ x at hd
  rw [hd.fderiv]
  ext i
  simp only [zpr,direction,zgi,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply',smul_eq_mul,
    neg_mul]
  ring
lemma ZaL (e₁ e₂:Vec) (α:ℝ):
    ‖direction e₁ e₂ α‖ ≤ ‖e₁‖ + ‖e₂‖ :=by
  calc
    ‖direction e₁ e₂ α‖ ≤ ‖Real.cos α • e₁‖ + ‖Real.sin α • e₂‖ :=norm_add_le _ _
    _≤ ‖e₁‖ + ‖e₂‖ :=add_le_add
      (by rw [norm_smul,Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one α))
      (by rw [norm_smul,Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one α))
lemma Zgt (Q:E→ Vec) (R:E→ ℝ) (e₁ e₂:E→ Vec)
    (α:E→ ℝ) (x v:E):
    ‖zpr Q R e₁ e₂ α x v‖ ≤
      ‖fderiv ℝ Q x v‖ + |fderiv ℝ R x v| * (‖e₁ x‖ + ‖e₂ x‖) +
        |R x| * (‖fderiv ℝ e₁ x v‖ + ‖fderiv ℝ e₂ x v‖):=by
  unfold zpr
  calc
    ‖fderiv ℝ Q x v + (fderiv ℝ R x v) • direction (e₁ x) (e₂ x) (α x) +
        R x • (Real.cos (α x) • fderiv ℝ e₁ x v + Real.sin (α x) • fderiv ℝ e₂ x v)‖
      ≤ ‖fderiv ℝ Q x v‖ + ‖(fderiv ℝ R x v) • direction (e₁ x) (e₂ x) (α x)‖ +
        ‖R x • (Real.cos (α x) • fderiv ℝ e₁ x v + Real.sin (α x) • fderiv ℝ e₂ x v)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _≤ ‖fderiv ℝ Q x v‖ + |fderiv ℝ R x v| * (‖e₁ x‖ + ‖e₂ x‖) +
        |R x| * (‖fderiv ℝ e₁ x v‖ + ‖fderiv ℝ e₂ x v‖):=by
      simp only [norm_smul,Real.norm_eq_abs]
      exact add_le_add (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left (ZaL _ _ _) (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left (ZaL _ _ _) (abs_nonneg _))
end VF
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zLn (Q:E→ Vec) (R:E→ ℝ) (e₁ e₂:E→ Vec) (d:E)
    (z:E × ℝ):Vec:=
  fderiv ℝ Q z.1 d + (fderiv ℝ R z.1 d) • direction (e₁ z.1) (e₂ z.1) z.2 +
    R z.1 • (Real.cos z.2 • fderiv ℝ e₁ z.1 d + Real.sin z.2 • fderiv ℝ e₂ z.1 d)
public def zwD (X Y C:E→ Vec) (R:E→ ℝ) (e₁ e₂:E→ Vec)
    (z:E × ℝ):Vec:=
  normalize (zln (X z.1) (Y z.1) (C z.1)
    (R z.1 • direction (e₁ z.1) (e₂ z.1) z.2))
public def zi4 (X Y C:E→ Vec) (R:E→ ℝ) (e₁ e₂:E→ Vec)
    (z:E × ℝ):ℝ:=
  zw5 (X z.1) (Y z.1) (C z.1) (R z.1 • direction (e₁ z.1) (e₂ z.1) z.2)
public def zkG (Q X Y C:E→ Vec) (R:E→ ℝ) (e₁ e₂:E→ Vec) (d:E)
    (z:E × ℝ):ℝ:=zLn Q R e₁ e₂ d z ⬝ᵥ zwD X Y C R e₁ e₂ z
lemma ZzC {Q e₁ e₂:E→ Vec} {R:E→ ℝ} {U:Set E}
    (hU:IsOpen U) (hQ:ContDiffOn ℝ ∞ Q U) (hR:ContDiffOn ℝ ∞ R U)
    (h₁:ContDiffOn ℝ ∞ e₁ U) (h₂:ContDiffOn ℝ ∞ e₂ U) (d:E):
    ContDiffOn ℝ ∞ (zLn Q R e₁ e₂ d) (U ×ˢ univ):=by
  have hDQ:ContDiffOn ℝ ∞ (fun z:E × ℝ=>fderiv ℝ Q z.1 d) (U ×ˢ univ):=
    ((hQ.fderiv_of_isOpen hU (m:= ∞) (by simp)).clm_apply contDiffOn_const).comp
    contDiffOn_fst (fun z hz=>hz.1)
  have hDR:ContDiffOn ℝ ∞ (fun z:E × ℝ=>fderiv ℝ R z.1 d) (U ×ˢ univ):=
    ((hR.fderiv_of_isOpen hU (m:= ∞) (by simp)).clm_apply contDiffOn_const).comp
    contDiffOn_fst (fun z hz=>hz.1)
  have hD₁:ContDiffOn ℝ ∞ (fun z:E × ℝ=>fderiv ℝ e₁ z.1 d) (U ×ˢ univ):=
    ((h₁.fderiv_of_isOpen hU (m:= ∞) (by simp)).clm_apply contDiffOn_const).comp
    contDiffOn_fst (fun z hz=>hz.1)
  have hD₂:ContDiffOn ℝ ∞ (fun z:E × ℝ=>fderiv ℝ e₂ z.1 d) (U ×ˢ univ):=
    ((h₂.fderiv_of_isOpen hU (m:= ∞) (by simp)).clm_apply contDiffOn_const).comp
    contDiffOn_fst (fun z hz=>hz.1)
  exact (hDQ.add (hDR.smul
    ((contDiffOn_snd.cos.smul (h₁.comp contDiffOn_fst (fun z hz=>hz.1))).add
      (contDiffOn_snd.sin.smul (h₂.comp contDiffOn_fst (fun z hz=>hz.1)))))).add
    ((hR.comp contDiffOn_fst (fun z hz=>hz.1)).smul
      ((contDiffOn_snd.cos.smul hD₁).add (contDiffOn_snd.sin.smul hD₂)))
lemma ZzE {X Y C e₁ e₂:E→ Vec} {R:E→ ℝ} {U:Set E}
    (hU:IsOpen U) (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U)
    (hC:ContDiffOn ℝ ∞ C U) (hR:ContDiffOn ℝ ∞ R U)
    (h₁:ContDiffOn ℝ ∞ e₁ U) (h₂:ContDiffOn ℝ ∞ e₂ U)
    (hD: ∀ x∈ U,gramDet (Y x) (C x)≠ 0)
    (hframe: ∀ x∈ U,e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (hR0: ∀ x∈ U,R x≠ 0):
    ContDiffOn ℝ ∞ (zwD X Y C R e₁ e₂) (U ×ˢ univ)∧
      ContDiffOn ℝ ∞ (zi4 X Y C R e₁ e₂) (U ×ˢ univ):=by
  let V:E × ℝ→ Vec:=fun z=>R z.1 • direction (e₁ z.1) (e₂ z.1) z.2
  have hV:ContDiffOn ℝ ∞ V (U ×ˢ univ):=
    (hR.comp contDiffOn_fst (fun z hz=>hz.1)).smul
      ((contDiffOn_snd.cos.smul (h₁.comp contDiffOn_fst (fun z hz=>hz.1))).add
        (contDiffOn_snd.sin.smul (h₂.comp contDiffOn_fst (fun z hz=>hz.1))))
  have hVY (z:E × ℝ) (hz:z∈ U ×ˢ (univ:Set ℝ)):Y z.1 ⬝ᵥ V z=0:=by
    have hf:=hframe z.1 hz.1
    simp [V,direction,dotProduct_add,dotProduct_smul,hf.2.2.2.1,hf.2.2.2.2.2.1]
  have hVC (z:E × ℝ) (hz:z∈ U ×ˢ (univ:Set ℝ)):C z.1 ⬝ᵥ V z=0:=by
    have hf:=hframe z.1 hz.1
    simp [V,direction,dotProduct_add,dotProduct_smul,hf.2.2.2.2.1,hf.2.2.2.2.2.2]
  have hV0 (z:E × ℝ) (hz:z∈ U ×ˢ (univ:Set ℝ)):V z≠ 0:=by
    apply smul_ne_zero (hR0 z.1 hz.1)
    have hf:=hframe z.1 hz.1
    intro he
    have hu:=zKt hf.1 hf.2.1 hf.2.2.1 z.2
    rw [he] at hu
    norm_num at hu
  have hN:=zZp (hU.prod isOpen_univ)
    (hX.comp contDiffOn_fst (fun z hz=>hz.1))
    (hY.comp contDiffOn_fst (fun z hz=>hz.1))
    (hC.comp contDiffOn_fst (fun z hz=>hz.1)) hV
    (fun z hz=>hD z.1 hz.1) hVY hVC hV0
  have hN0 (z:E × ℝ) (hz:z∈ U ×ˢ (univ:Set ℝ)):
      zln (X z.1) (Y z.1) (C z.1) (V z)≠ 0:=
    (zwQ (hD z.1 hz.1) (hVY z hz) (hVC z hz) (hV0 z hz)).2
  constructor
  · intro z hz
    exact (zoa (hN.contDiffAt ((hU.prod isOpen_univ).mem_nhds hz))
      (hN0 z hz)).contDiffWithinAt
  · exact (zjS hN hN).sqrt (fun z hz=>(zhu (hN0 z hz)).ne')
lemma zXM {Q X Y C e₁ e₂:E→ Vec} {R:E→ ℝ} {U:Set E}
    (hU:IsOpen U) (hQ:ContDiffOn ℝ ∞ Q U) (hX:ContDiffOn ℝ ∞ X U)
    (hY:ContDiffOn ℝ ∞ Y U) (hC:ContDiffOn ℝ ∞ C U) (hR:ContDiffOn ℝ ∞ R U)
    (h₁:ContDiffOn ℝ ∞ e₁ U) (h₂:ContDiffOn ℝ ∞ e₂ U)
    (hD: ∀ x∈ U,gramDet (Y x) (C x)≠ 0)
    (hframe: ∀ x∈ U,e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (hR0: ∀ x∈ U,R x≠ 0) (d:E):
    ContDiffOn ℝ ∞ (zkG Q X Y C R e₁ e₂ d) (U ×ˢ univ)∧
      ContDiffOn ℝ ∞ (zi4 X Y C R e₁ e₂) (U ×ˢ univ):=by
  obtain ⟨hN,hS⟩:=ZzE hU hX hY hC hR h₁ h₂ hD hframe hR0
  exact ⟨zjS (ZzC hU hQ hR h₁ h₂ d) hN,hS⟩
lemma zHW {Q X Y C e₁ e₂:E→ Vec} {R α:E→ ℝ} {x d:E}
    (hQ:DifferentiableAt ℝ Q x) (hR:DifferentiableAt ℝ R x)
    (h₁:DifferentiableAt ℝ e₁ x) (h₂:DifferentiableAt ℝ e₂ x)
    (hα:DifferentiableAt ℝ α x)
    (hframe:e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0):
    fderiv ℝ (fun y=>Q y + R y • direction (e₁ y) (e₂ y) (α y)) x d ⬝ᵥ
        zwD X Y C R e₁ e₂ (x,α x)=
      zkG Q X Y C R e₁ e₂ d (x,α x):=by
  rw [zIR hQ hR h₁ h₂ hα]
  exact zXn
    (zRf (R x) (α x) hframe.1 hframe.2.1 hframe.2.2.1
      hframe.2.2.2.1 hframe.2.2.2.2.2.1 hframe.2.2.2.2.1 hframe.2.2.2.2.2.2) _ _
end VF
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZpP {Q:E→ Vec} {R:E→ ℝ} {e₁ e₂:E→ Vec}
    {U K:Set E} (hU:IsOpen U) (hK:IsCompact K) (hKU:K ⊆ U)
    (hQ:ContDiffOn ℝ ∞ Q U) (hR:ContDiffOn ℝ ∞ R U)
    (h₁:ContDiffOn ℝ ∞ e₁ U) (h₂:ContDiffOn ℝ ∞ e₂ U) (v:E):
    ∃ C:ℝ,0≤ C∧ ∀ (α:E→ ℝ) x,x∈ K→
      ‖zpr Q R e₁ e₂ α x v‖ ≤ C:=by
  have hDQ:ContinuousOn (fun x=>fderiv ℝ Q x v) U:=
    ((hQ.fderiv_of_isOpen hU (m:= ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hDR:ContinuousOn (fun x=>fderiv ℝ R x v) U:=
    ((hR.fderiv_of_isOpen hU (m:= ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hD₁:ContinuousOn (fun x=>fderiv ℝ e₁ x v) U:=
    ((h₁.fderiv_of_isOpen hU (m:= ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hD₂:ContinuousOn (fun x=>fderiv ℝ e₂ x v) U:=
    ((h₂.fderiv_of_isOpen hU (m:= ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  let L:E→ ℝ:=fun x=>‖fderiv ℝ Q x v‖ +
    |fderiv ℝ R x v| * (‖e₁ x‖ + ‖e₂ x‖) +
      |R x| * (‖fderiv ℝ e₁ x v‖ + ‖fderiv ℝ e₂ x v‖)
  have hL:ContinuousOn L U:=
    (hDQ.norm.add (hDR.abs.mul (h₁.continuousOn.norm.add h₂.continuousOn.norm))).add
      (hR.continuousOn.abs.mul (hD₁.norm.add hD₂.norm))
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn (hL.mono hKU)
  refine ⟨max 0 C,le_max_left _ _,fun α x hx=> ?_⟩
  exact (Zgt Q R e₁ e₂ α x v).trans
    ((le_abs_self (L x)).trans ((hC x hx).trans (le_max_right _ _)))
lemma ZnH {Q:E→ Vec} {R:E→ ℝ}
    {e₁ e₂:E→ Vec} {α:E→ ℝ} {x v:E}
    (hQ:DifferentiableAt ℝ Q x) (hR:DifferentiableAt ℝ R x)
    (h₁:DifferentiableAt ℝ e₁ x) (h₂:DifferentiableAt ℝ e₂ x)
    (hα:DifferentiableAt ℝ α x)
    (hunit:zgi (e₁ x) (e₂ x) (α x) ⬝ᵥ
      zgi (e₁ x) (e₂ x) (α x)=1):
    |fderiv ℝ (fun y=>Q y + R y • direction (e₁ y) (e₂ y) (α y)) x v ⬝ᵥ
      zgi (e₁ x) (e₂ x) (α x) - R x * fderiv ℝ α x v| ≤
      4 * ‖zpr Q R e₁ e₂ α x v‖ :=by
  rw [zIR hQ hR h₁ h₂ hα]
  exact ZQz hunit _ _
end VF
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZnI {Q:E→ Vec} {R:E→ ℝ}
    {e₁ e₂:E→ Vec} {α:E→ ℝ} {x v:E} {r C T:ℝ}
    (hQ:DifferentiableAt ℝ Q x) (hR:DifferentiableAt ℝ R x)
    (h₁:DifferentiableAt ℝ e₁ x) (h₂:DifferentiableAt ℝ e₂ x)
    (hα:DifferentiableAt ℝ α x)
    (hunit:zgi (e₁ x) (e₂ x) (α x) ⬝ᵥ
      zgi (e₁ x) (e₂ x) (α x)=1)
    (hr:0 < r) (hRx:r≤ R x) (hC:0≤ C) (hT:0≤ T)
    (hbound:‖zpr Q R e₁ e₂ α x v‖ ≤ C)
    (hlarge:(T + 4 * C + 1) / r < fderiv ℝ α x v):
    T + 1 < fderiv ℝ (fun y=>Q y + R y • direction (e₁ y) (e₂ y) (α y)) x v ⬝ᵥ
      zgi (e₁ x) (e₂ x) (α x):=by
  have herr:=ZnH (v:=v) hQ hR h₁ h₂ hα hunit
  have hE:=abs_le.mp (herr.trans (mul_le_mul_of_nonneg_left hbound (by norm_num:(0:ℝ)≤ 4)))
  have hprod:T + 4 * C + 1 < r * fderiv ℝ α x v:=by
    have hd:=(div_lt_iff₀ hr).mp hlarge
    nlinarith
  have hdpos:0 < fderiv ℝ α x v:=by
    have hpos:0 < (T + 4 * C + 1) / r:=div_pos (by linarith) hr
    exact hpos.trans hlarge
  have hscale:=mul_le_mul_of_nonneg_right hRx hdpos.le
  linarith [hE.1]
end VF
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace za2
open NF RM VF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def znF (Q X Y C:E→ Vec) (R:E→ ℝ)
    (e₁ e₂:E→ Vec) (α:E→ ℝ) (β:ℝ) (x d:E):zbI:=
  zrt (X x) (Y x) (C x)
    (fderiv ℝ (fun y=>Q y+R y • direction (e₁ y) (e₂ y) (α y)) x d)
    (e₁ x) (e₂ x) (R x) (α x) β
lemma zSt {Q X Y C e₁ e₂:E→ Vec} {R α:E→ ℝ}
    {x d:E} (β:ℝ) (hQ:DifferentiableAt ℝ Q x) (hR:DifferentiableAt ℝ R x)
    (h₁:DifferentiableAt ℝ e₁ x) (h₂:DifferentiableAt ℝ e₂ x)
    (hα:DifferentiableAt ℝ α x)
    (hframe:e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0):
    zbE (znF Q X Y C R e₁ e₂ α β x d) 1=
      zkG Q X Y C R e₁ e₂ d (x,α x):=
  zHW hQ hR h₁ h₂ hα hframe
lemma Znw {Q X Y C e₁ e₂:E→ Vec}
    {R α:E→ ℝ} {x d:E} (β:ℝ) {r B T:ℝ}
    (hQ:DifferentiableAt ℝ Q x) (hR:DifferentiableAt ℝ R x)
    (h₁:DifferentiableAt ℝ e₁ x) (h₂:DifferentiableAt ℝ e₂ x)
    (hα:DifferentiableAt ℝ α x)
    (hD:gramDet (Y x) (C x)≠ 0)
    (hframe:e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (hr:0 < r) (hRx:r≤ R x) (hB:0≤ B) (hT:0≤ T)
    (hbound:‖zpr Q R e₁ e₂ α x d‖ ≤ B)
    (hlarge:(T+4*B+1)/r < fderiv ℝ α x d):
    T+1 < |zbE (znF Q X Y C R e₁ e₂ α β x d) 2| :=by
  have hunit:=zRg hframe.1 hframe.2.1 hframe.2.2.1 (α x)
  have hdom:=ZnI hQ hR h₁ h₂ hα hunit hr hRx hB hT hbound hlarge
  have he:=(zSc (X:=X x)
    (W:=fderiv ℝ (fun y=>Q y+R y • direction (e₁ y) (e₂ y) (α y)) x d)
    (α:=α x) (β:=β) hD (hr.trans_le hRx).ne'
    hframe.1 hframe.2.1 hframe.2.2.1 hframe.2.2.2.1 hframe.2.2.2.2.2.1
    hframe.2.2.2.2.1 hframe.2.2.2.2.2.2).1
  change T+1 < |zbE
    (zrt (X x) (Y x) (C x) _ (e₁ x) (e₂ x) (R x) (α x) β) 2|
  rw [he]
  exact hdom.trans_le (le_abs_self _)
end za2
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma ZzD {X Y C e₁ e₂:E→ Vec} {R:E→ ℝ} {x:E}
    (hD:gramDet (Y x) (C x)≠ 0) (hR:R x≠ 0)
    (hframe:e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (α:ℝ):0 < zi4 X Y C R e₁ e₂ (x,α):=by
  apply ZaW hD
  · simp [direction,dotProduct_smul,dotProduct_add,hframe.2.2.2.1,hframe.2.2.2.2.2.1]
  · simp [direction,dotProduct_smul,dotProduct_add,hframe.2.2.2.2.1,hframe.2.2.2.2.2.2]
  · apply smul_ne_zero hR
    intro he
    have hh:=zKt hframe.1 hframe.2.1 hframe.2.2.1 α
    rw [he] at hh
    norm_num at hh
lemma ZoU {Q X Y C e₁ e₂:E→ Vec} {R:E→ ℝ}
    {U K:Set E} (hU:IsOpen U) (hK:IsCompact K) (hKU:K ⊆ U)
    (hQ:ContDiffOn ℝ ∞ Q U) (hX:ContDiffOn ℝ ∞ X U)
    (hY:ContDiffOn ℝ ∞ Y U) (hC:ContDiffOn ℝ ∞ C U)
    (hR:ContDiffOn ℝ ∞ R U) (h₁:ContDiffOn ℝ ∞ e₁ U) (h₂:ContDiffOn ℝ ∞ e₂ U)
    (hD: ∀ x∈ U,gramDet (Y x) (C x)≠ 0)
    (hframe: ∀ x∈ U,e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (hR0: ∀ x∈ U,R x≠ 0) (d:E):
    ∃ sLo sHi B:ℝ,0 < sLo∧0 < sHi∧0≤ B∧ ∀ x∈ K,∀ α:ℝ,
      sLo≤ zi4 X Y C R e₁ e₂ (x,α)∧
      zi4 X Y C R e₁ e₂ (x,α)≤ sHi∧
      |zkG Q X Y C R e₁ e₂ d (x,α)| ≤ B:=by
  obtain ⟨hfirst,hsize⟩:=zXM hU hQ hX hY hC hR h₁ h₂ hD hframe hR0 d
  let Z:Set (E × ℝ):=K ×ˢ Icc (-Real.pi) Real.pi
  have hZ:IsCompact Z:=hK.prod isCompact_Icc
  have hZU:Z ⊆ U ×ˢ univ:=fun z hz=>⟨hKU hz.1,mem_univ _⟩
  have hs:ContinuousOn (zi4 X Y C R e₁ e₂) Z:=hsize.continuousOn.mono hZU
  have hf:ContinuousOn (zkG Q X Y C R e₁ e₂ d) Z:=hfirst.continuousOn.mono hZU
  rcases K.eq_empty_or_nonempty with hempty | hne
  · refine ⟨1,1,0,zero_lt_one,zero_lt_one,le_rfl,?_⟩
    simp [hempty]
  have hZne:Z.Nonempty:=by
    obtain ⟨x,hx⟩:=hne
    exact ⟨(x,0),hx,by constructor <;> linarith [Real.pi_pos]⟩
  obtain ⟨z,hz,hmin⟩:=hZ.exists_isMinOn hZne hs
  obtain ⟨S,hS⟩:=hZ.exists_bound_of_continuousOn hs
  obtain ⟨B,hB⟩:=hZ.exists_bound_of_continuousOn hf
  refine ⟨zi4 X Y C R e₁ e₂ z,max 1 S,max 0 B,
    ZzD (hD z.1 (hKU hz.1)) (hR0 z.1 (hKU hz.1)) (hframe z.1 (hKU hz.1)) z.2,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _),le_max_left _ _,?_⟩
  intro x hx α
  let θ:=(α:Real.Angle).toReal
  have hθ:θ∈ Icc (-Real.pi) Real.pi:=
    ⟨(Real.Angle.toReal_mem_Ioc (α:Real.Angle)).1.le,(Real.Angle.toReal_mem_Ioc (α:Real.Angle)).2⟩
  have hcos:Real.cos θ=Real.cos α:=(Real.Angle.cos_toReal _).trans (Real.Angle.cos_coe _)
  have hsin:Real.sin θ=Real.sin α:=(Real.Angle.sin_toReal _).trans (Real.Angle.sin_coe _)
  have hsizeEq:zi4 X Y C R e₁ e₂ (x,θ)=zi4 X Y C R e₁ e₂ (x,α):=by
    simp only [zi4,direction,hcos,hsin]
  have hfirstEq:zkG Q X Y C R e₁ e₂ d (x,θ)=
      zkG Q X Y C R e₁ e₂ d (x,α):=by
    simp only [zkG,zLn,zwD,direction,hcos,hsin]
  have hxθ:(x,θ)∈ Z:=⟨hx,hθ⟩
  rw [← hsizeEq,← hfirstEq]
  exact ⟨hmin hxθ,(le_abs_self _).trans ((hS _ hxθ).trans (le_max_right _ _)),
    (hB _ hxθ).trans (le_max_right _ _)⟩
end VF
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace za2
open NF VF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma zSI {Q X Y C e₁ e₂:E→ Vec} {R:E→ ℝ}
    {U K:Set E} (hU:IsOpen U) (hK:IsCompact K) (hKU:K ⊆ U)
    (hQ:ContDiffOn ℝ ∞ Q U) (hX:ContDiffOn ℝ ∞ X U)
    (hY:ContDiffOn ℝ ∞ Y U) (hC:ContDiffOn ℝ ∞ C U)
    (hR:ContDiffOn ℝ ∞ R U) (h₁:ContDiffOn ℝ ∞ e₁ U) (h₂:ContDiffOn ℝ ∞ e₂ U)
    (hD: ∀ x∈ U,gramDet (Y x) (C x)≠ 0)
    (hframe: ∀ x∈ U,e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (hRpos: ∀ x∈ U,0 < R x) (d:E):
    ∃ sLo sHi D:ℝ,0 < sLo∧0 < sHi∧0≤ D∧
      ∀ H:ℝ,0≤ H→ ∃ Λ:ℝ,0 < Λ∧
      ∀ (α:E→ ℝ) x,x∈ K→ DifferentiableAt ℝ α x→ ∀ β:ℝ,
        znF Q X Y C R e₁ e₂ α β x d∈ zcG∧
        sLo≤ zbE (znF Q X Y C R e₁ e₂ α β x d) 0∧
        zbE (znF Q X Y C R e₁ e₂ α β x d) 0≤ sHi∧
        |zbE (znF Q X Y C R e₁ e₂ α β x d) 1| ≤ D∧
        (Λ < fderiv ℝ α x d→
          H+2 < |zbE (znF Q X Y C R e₁ e₂ α β x d) 2|):=by
  obtain ⟨sLo,sHi,D,hsLo,hsHi,hD0,hcoef⟩:=ZoU
    hU hK hKU hQ hX hY hC hR h₁ h₂ hD hframe (fun x hx=>(hRpos x hx).ne') d
  obtain ⟨B,hB,herror⟩:=ZpP hU hK hKU hQ hR h₁ h₂ d
  have hrcont:ContinuousOn R K:=hR.continuousOn.mono hKU
  rcases K.eq_empty_or_nonempty with hE | hne
  · refine ⟨sLo,sHi,D,hsLo,hsHi,hD0,fun H _=>⟨1,zero_lt_one,?_⟩⟩
    simp [hE]
  obtain ⟨p,hp,hmin⟩:=hK.exists_isMinOn hne hrcont
  have hr:0 < R p:=hRpos p (hKU hp)
  refine ⟨sLo,sHi,D,hsLo,hsHi,hD0,fun H hH=>
    ⟨(H+1+4*B+1)/(R p),div_pos (by positivity) hr,?_⟩⟩
  intro α x hx hα β
  have hxU:=hKU hx
  have hf:=hframe x hxU
  have hQx:=(hQ.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have hRx:=(hR.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have h1x:=(h₁.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have h2x:=(h₂.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have hreg:znF Q X Y C R e₁ e₂ α β x d∈ zcG:=
    zSd (hD x hxU) (hRpos x hxU).ne'
      hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.2
  refine ⟨hreg,?_,?_,?_,?_⟩
  · exact (hcoef x hx (α x)).1
  · exact (hcoef x hx (α x)).2.1
  · rw [zSt β hQx hRx h1x h2x hα hf]
    exact (hcoef x hx (α x)).2.2
  · intro hlarge
    have hh:=Znw (X:=X) (Y:=Y) (C:=C) β hQx hRx h1x h2x hα
      (hD x hxU) hf hr (hmin hx) hB (by linarith:0≤ H+1) (herror α x hx) hlarge
    linarith
end za2
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace za2
open NF VF RM
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma zEe {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f:E × ℝ→ F} {x:E} {t:ℝ} (hf:DifferentiableAt ℝ f (x,t)) (d:E):
    fderiv ℝ (fun y=>f (y,t)) x d=fderiv ℝ f (x,t) (d,0):=by
  have hslice:HasFDerivAt (fun y:E=>(y,t))
      ((ContinuousLinearMap.id ℝ E).prod (0:E→L[ℝ] ℝ)) x:=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  exact congrArg (fun L:E→L[ℝ] F=>L d) (hf.hasFDerivAt.comp x hslice).fderiv
lemma zIN {Q X Y C e₁ e₂:E→ Vec} {R:E→ ℝ}
    {α:E × ℝ→ ℝ} {x:E} {t:ℝ}
    (hQ:DifferentiableAt ℝ Q x) (hR:DifferentiableAt ℝ R x)
    (h₁:DifferentiableAt ℝ e₁ x) (h₂:DifferentiableAt ℝ e₂ x)
    (hα:DifferentiableAt ℝ α (x,t)) (d:E):
    zld Q X Y C R e₁ e₂ α d (x,t)=
      znF Q X Y C R e₁ e₂ (fun y=>α (y,t))
        (fderiv ℝ α (x,t) (0,1)) x d:=by
  have hf:=hasFDerivAt_fst (𝕜:=ℝ) (p:=(x,t))
  have hd:=(hQ.hasFDerivAt.comp (x,t) hf).add ((hR.hasFDerivAt.comp (x,t) hf).smul
    ((hα.hasFDerivAt.cos.smul (h₁.hasFDerivAt.comp (x,t) hf)).add
      (hα.hasFDerivAt.sin.smul (h₂.hasFDerivAt.comp (x,t) hf))))
  change HasFDerivAt (fun w:E × ℝ=>
    Q w.1 + R w.1 • direction (e₁ w.1) (e₂ w.1) (α w)) _ (x,t) at hd
  unfold zld znF
  rw [zEe hd.differentiableAt]
lemma Znh {Q X Y C e₁ e₂:E→ Vec} {R:E→ ℝ}
    {U:Set E} {α:E × ℝ→ ℝ} (hU:IsOpen U)
    (hQ:ContDiffOn ℝ ∞ Q U) (hX:ContDiffOn ℝ ∞ X U)
    (hY:ContDiffOn ℝ ∞ Y U) (hC:ContDiffOn ℝ ∞ C U)
    (hR:ContDiffOn ℝ ∞ R U) (h₁:ContDiffOn ℝ ∞ e₁ U) (h₂:ContDiffOn ℝ ∞ e₂ U)
    (hα:ContDiffOn ℝ ∞ α (U ×ˢ univ))
    (hD: ∀ x∈ U,gramDet (Y x) (C x)≠ 0) (d:E):
    ContDiffOn ℝ ∞ (zld Q X Y C R e₁ e₂ α d) (U ×ˢ univ):=by
  have hX':ContDiffOn ℝ ∞ (fun z:E × ℝ=>X z.1) (U ×ˢ univ):=hX.comp contDiffOn_fst (fun z hz=>hz.1)
  have hY':ContDiffOn ℝ ∞ (fun z:E × ℝ=>Y z.1) (U ×ˢ univ):=hY.comp contDiffOn_fst (fun z hz=>hz.1)
  have hC':ContDiffOn ℝ ∞ (fun z:E × ℝ=>C z.1) (U ×ˢ univ):=hC.comp contDiffOn_fst (fun z hz=>hz.1)
  have hR':ContDiffOn ℝ ∞ (fun z:E × ℝ=>R z.1) (U ×ˢ univ):=hR.comp contDiffOn_fst (fun z hz=>hz.1)
  have h1':ContDiffOn ℝ ∞ (fun z:E × ℝ=>e₁ z.1) (U ×ˢ univ):=h₁.comp contDiffOn_fst (fun z hz=>hz.1)
  have h2':ContDiffOn ℝ ∞ (fun z:E × ℝ=>e₂ z.1) (U ×ˢ univ):=h₂.comp contDiffOn_fst (fun z hz=>hz.1)
  have hV:ContDiffOn ℝ ∞ (fun z:E × ℝ=>
      R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)) (U ×ˢ univ):=
    hR'.smul ((hα.cos.smul h1').add (hα.sin.smul h2'))
  have hW:=((hQ.comp contDiffOn_fst (fun z hz=>hz.1)).add hV).fderiv_of_isOpen
    (hU.prod isOpen_univ) (m:= ∞) (by simp)
  have hβ:=hα.fderiv_of_isOpen (hU.prod isOpen_univ) (m:= ∞) (by simp)
  have hn:ContDiffOn ℝ ∞ (fun z:E × ℝ=>zaQ (Y z.1) (C z.1) (X z.1))
      (U ×ˢ univ):=by
    intro z hz
    exact (zgI
      (hY'.contDiffAt ((hU.prod isOpen_univ).mem_nhds hz))
      (hC'.contDiffAt ((hU.prod isOpen_univ).mem_nhds hz))
      (hX'.contDiffAt ((hU.prod isOpen_univ).mem_nhds hz)) (hD z.1 hz.1)).contDiffWithinAt
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact (hX'.sub hn).add hV
  · exact hY'
  · exact hC'
  · exact hW.clm_apply contDiffOn_const
  · exact (hR'.mul (hβ.clm_apply contDiffOn_const)).smul
      (((hα.sin.neg).smul h1').add (hα.cos.smul h2'))
end za2
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace za2
open NF VF RM
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Zni (Q X Y C e₁ e₂:E→ Vec) (R:E→ ℝ)
    (α:E × ℝ→ ℝ) (d x:E) (t:ℝ)
    (hD:gramDet (Y x) (C x)≠ 0) (hR:R x≠ 0)
    (hf:e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0):
    zbE (zld Q X Y C R e₁ e₂ α d (x,t)) 3=0↔
      fderiv ℝ α (x,t) (0,1)=0:=by
  exact Zm9 hD hR hf.1 hf.2.1 hf.2.2.1
    hf.2.2.2.1 hf.2.2.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.2
end za2
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace za2
open NF VF RM
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Zng {Q X Y C e₁ e₂:E→ Vec} {R:E→ ℝ}
    {α:E × ℝ→ ℝ} {x:E} {t:ℝ}
    (hQ:DifferentiableAt ℝ Q x) (hR:DifferentiableAt ℝ R x)
    (h₁:DifferentiableAt ℝ e₁ x) (h₂:DifferentiableAt ℝ e₂ x)
    (hα:DifferentiableAt ℝ α (x,t))
    (hframe:e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (d:E):
    zbE (zld Q X Y C R e₁ e₂ α d (x,t)) 0=
      zi4 X Y C R e₁ e₂ (x,α (x,t))∧
    zbE (zld Q X Y C R e₁ e₂ α d (x,t)) 1=
      zkG Q X Y C R e₁ e₂ d (x,α (x,t)):=by
  rw [zIN hQ hR h₁ h₂ hα d]
  refine ⟨rfl,?_⟩
  exact zSt _ hQ hR h₁ h₂
    (hα.comp x (differentiableAt_id.prodMk (differentiableAt_const t))) hframe
end za2
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace RM
open SM NF zai
lemma zYB {F:RField 4} (hF:ContDiff ℝ ∞ F) (p:Base):
    zgq (zcB F p,fderiv ℝ (zcB F) p) 2=
      (((zaa dy F p ⬝ᵥ zaa dy F p) *
          (zaa dx F p ⬝ᵥ zaa dy (zaa dy F) p) -
        (zaa dx F p ⬝ᵥ zaa dy F p) *
          (zaa dy F p ⬝ᵥ zaa dy (zaa dy F) p)) /
          gramDet (zaa dx F p) (zaa dy F p),
       ((zaa dx F p ⬝ᵥ zaa dx F p) *
          (zaa dy F p ⬝ᵥ zaa dy (zaa dy F) p) -
        (zaa dx F p ⬝ᵥ zaa dy F p) *
          (zaa dx F p ⬝ᵥ zaa dy (zaa dy F) p)) /
          gramDet (zaa dx F p) (zaa dy F p)):=by
  have ha:zaa dy (zaq F dx dy) p - zaa dx (zaq F dy dy) p/2=
      zaa dx F p ⬝ᵥ zaa dy (zaa dy F) p:=by
    simp only [zBe hF,zqK hF p dy dx]
    rw [dotProduct_comm (zaa dy F p) (zaa dx (zaa dy F) p)]
    ring
  have hb:zaa dy (zaq F dy dy) p/2=
      zaa dy F p ⬝ᵥ zaa dy (zaa dy F) p:=by
    rw [zBe hF,dotProduct_comm (zaa dy (zaa dy F) p)]
    ring
  simp only [zgq,Matrix.cons_val_two,zYz hF]
  change ((zaq F dy dy p *
      (zaa dy (zaq F dx dy) p - zaa dx (zaq F dy dy) p/2) -
      zaq F dx dy p * (zaa dy (zaq F dy dy) p/2)) / _,
    (zaq F dx dx p * (zaa dy (zaq F dy dy) p/2) -
      zaq F dx dy p *
      (zaa dy (zaq F dx dy) p - zaa dx (zaq F dy dy) p/2)) / _)=_
  rw [ha,hb]
  rfl
end RM
end SR
end
section
open scoped Matrix
namespace SR
namespace VF
open NF RM
lemma ZFA {B n:Vec} (hB:B≠ 0)
    (hn:n ⬝ᵥ n=1) (hanti:normalize B≠ -n):
    ∀ r:ℝ,0 < r→ n≠ -r • B:=by
  intro r hr he
  have hp:=zhu hB
  have hs:Real.sqrt (B ⬝ᵥ B)≠ 0:=(Real.sqrt_pos.mpr hp).ne'
  have hsq:r ^ 2 * (B ⬝ᵥ B)=1:=by
    rw [he] at hn
    simpa only [smul_dotProduct,dotProduct_smul,smul_eq_mul,neg_mul_neg,
      ← mul_assoc,← pow_two,neg_sq] using hn
  have hroot:(r * Real.sqrt (B ⬝ᵥ B)) ^ 2=1:=by
    rw [mul_pow,Real.sq_sqrt hp.le,hsq]
  have hpos:0 < r * Real.sqrt (B ⬝ᵥ B):=mul_pos hr (Real.sqrt_pos.mpr hp)
  have heq:r * Real.sqrt (B ⬝ᵥ B)=1:=by nlinarith
  have hr':r=(Real.sqrt (B ⬝ᵥ B))⁻¹:=by
    apply mul_right_cancel₀ hs
    rw [heq,inv_mul_cancel₀ hs]
  apply hanti
  rw [he,neg_smul,neg_neg,hr']
  rfl
lemma zNP {X Y B C:Vec} {a b:ℝ}
    (hD:gramDet Y C≠ 0) (hC:C=a • X + b • Y + B):
    zaQ Y C B= -a • zaQ Y C X:=by
  have hlin:=zmh Y C
  have he:=congrArg (zaQ Y C) hC
  rw [zBi _ _ hD] at he
  simp only [hlin.map_add,hlin.map_smul,zBh _ _ hD,
    smul_zero,add_zero] at he
  simpa only [neg_smul] using (eq_neg_of_add_eq_zero_right he.symm)
lemma ZMd {X Y B C n:Vec} {a b:ℝ}
    (hD:gramDet X Y≠ 0) (ha:a≠ 0)
    (hXB:X ⬝ᵥ B=0) (hYB:Y ⬝ᵥ B=0)
    (hC:C=a • X + b • Y + B)
    (hXn:X ⬝ᵥ n=0) (hYn:Y ⬝ᵥ n=0)
    (hanti: ∀ r:ℝ,0 < r→ n≠ -r • B):
    ∀ r:ℝ,0 < r→ zaQ Y C B≠ -r • zaQ Y C n:=by
  intro r hr hrel
  have hlin:=zmh Y C
  have himage:zaQ Y C (B + r • n)=0:=by
    rw [hlin.map_add,hlin.map_smul,hrel]
    simp [neg_smul]
  have hz:B + r • n=0:=Zds hD ha hXB hYB hC
    (by simp [dotProduct_add,dotProduct_smul,hXB,hXn])
    (by simp [dotProduct_add,dotProduct_smul,hYB,hYn]) himage
  apply hanti (1 / r) (one_div_pos.mpr hr)
  ext i
  have hi:B i + r * n i=0:=congrFun hz i
  change n i= -(1 / r) * B i
  field_simp [hr.ne']
  linear_combination hi
lemma ZMb {X Y B C n:Vec} {a b:ℝ}
    (hD:gramDet X Y≠ 0) (ha:a < 0)
    (hXB:X ⬝ᵥ B=0) (hYB:Y ⬝ᵥ B=0)
    (hC:C=a • X + b • Y + B)
    (hXn:X ⬝ᵥ n=0) (hYn:Y ⬝ᵥ n=0)
    (hanti: ∀ r:ℝ,0 < r→ n≠ -r • B):
    ∀ r:ℝ,0 < r→ zaQ Y C X≠ -r • zaQ Y C n:=by
  have hD':=(zHG hD ha.ne hXB hYB hC).ne'
  have hsecond:=zNP hD' hC
  intro r hr hx
  have he:zaQ Y C B= -((-a) * r) • zaQ Y C n:=by
    rw [hsecond,hx,smul_smul]
    congr 1
    ring
  exact ZMd hD ha.ne hXB hYB hC hXn hYn hanti
    ((-a) * r) (mul_pos (neg_pos.mpr ha) hr) he
end VF
end SR
end
section
open Set
open scoped Matrix ContDiff
namespace SR
namespace VF
open NF RM
public def zmb (X Y C n:Vec) (t:ℝ):Vec:=
  first (zaQ Y C X) (zaQ Y C n) t
public def zuT (X Y C n:Vec) (t:ℝ):Vec:=
  zkh Y C (zmb X Y C n t)
lemma ZL7 {X Y B C n:Vec} {a b t:ℝ}
    (hD:gramDet X Y≠ 0) (ha:a < 0)
    (hXB:X ⬝ᵥ B=0) (hYB:Y ⬝ᵥ B=0)
    (hC:C=a • X + b • Y + B)
    (hXn:X ⬝ᵥ n=0) (hYn:Y ⬝ᵥ n=0) (hn:n ⬝ᵥ n=1)
    (ht:t∈ Icc (0:ℝ) 1) (hB:t < 1→ B≠ 0)
    (hanti:t < 1→ normalize B≠ -n):
    blend (zaQ Y C X) (zaQ Y C n) t≠ 0:=by
  have hn0:n≠ 0:=by
    intro hz
    rw [hz] at hn
    norm_num at hn
  have hpn:=zNO hD ha.ne hXB hYB hC hXn hYn hn0
  have hD':=(zHG hD ha.ne hXB hYB hC).ne'
  apply ZlH hpn ht
  · intro ht0 hpX
    have ht1:t < 1:=by rw [ht0]; norm_num
    have hpb:=zNO hD ha.ne hXB hYB hC hXB hYB (hB ht1)
    apply hpb
    rw [zNP hD' hC,hpX,smul_zero]
  · intro ht1
    exact ZMb hD ha hXB hYB hC hXn hYn
      (ZFA (hB ht1) hn (hanti ht1))
lemma ZL9 {X Y C n:Vec} {t:ℝ}
    (hD:gramDet Y C≠ 0)
    (hn:blend (zaQ Y C X) (zaQ Y C n) t≠ 0):
    zmb X Y C n t ⬝ᵥ zmb X Y C n t=1∧
      zuT X Y C n t ⬝ᵥ zuT X Y C n t=1∧
      zmb X Y C n t ⬝ᵥ zuT X Y C n t=0∧
      Y ⬝ᵥ zmb X Y C n t=0∧C ⬝ᵥ zmb X Y C n t=0∧
      Y ⬝ᵥ zuT X Y C n t=0∧C ⬝ᵥ zuT X Y C n t=0:=by
  have hx:=zgb Y C X hD
  have hn':=zgb Y C n hD
  exact Zzo hD hn hx.1 hn'.1 hx.2 hn'.2
lemma ZL2 (X Y C n:Vec):
    zmb X Y C n 0=normalize (zaQ Y C X):=by
  simp [zmb,first,blend]
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZMa {X Y C n:E→ Vec} {t:E→ ℝ} {U:Set E}
    (hU:IsOpen U) (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U)
    (hC:ContDiffOn ℝ ∞ C U) (hn:ContDiffOn ℝ ∞ n U) (ht:ContDiffOn ℝ ∞ t U)
    (hD: ∀ x∈ U,gramDet (Y x) (C x)≠ 0)
    (hblend: ∀ x∈ U,blend (zaQ (Y x) (C x) (X x))
      (zaQ (Y x) (C x) (n x)) (t x)≠ 0):
    ContDiffOn ℝ ∞ (fun x=>zmb (X x) (Y x) (C x) (n x) (t x)) U∧
      ContDiffOn ℝ ∞ (fun x=>zuT (X x) (Y x) (C x) (n x) (t x)) U:=by
  have hfirst (x:E) (hx:x∈ U):
      ContDiffAt ℝ ∞ (fun z=>zmb (X z) (Y z) (C z) (n z) (t z)) x:=by
    have hy:=hY.contDiffAt (hU.mem_nhds hx)
    have hc:=hC.contDiffAt (hU.mem_nhds hx)
    exact zXp
      (zgI hy hc (hX.contDiffAt (hU.mem_nhds hx)) (hD x hx))
      (zgI hy hc (hn.contDiffAt (hU.mem_nhds hx)) (hD x hx))
      (ht.contDiffAt (hU.mem_nhds hx)) (hblend x hx)
  refine ⟨fun x hx=>(hfirst x hx).contDiffWithinAt,?_⟩
  intro x hx
  have hy:=hY.contDiffAt (hU.mem_nhds hx)
  have hc:=hC.contDiffAt (hU.mem_nhds hx)
  have hpx:=zgb (Y x) (C x) (X x) (hD x hx)
  have hpn:=zgb (Y x) (C x) (n x) (hD x hx)
  exact (zy0 hy hc (hfirst x hx) (hD x hx)
    (zAr (hblend x hx))
    (zoU hpx.1 hpn.1 _) (zoU hpx.2 hpn.2 _)).contDiffWithinAt
end VF
end SR
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR
namespace VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma ZwL {K Ω:Set E}
    (hK:IsCompact K) (hΩ:IsOpen Ω) (hKΩ:K ⊆ Ω)
    {X Y C B n:E→ Vec} {μ ν:E→ ℝ}
    (hX:ContDiffOn ℝ ∞ X Ω) (hY:ContDiffOn ℝ ∞ Y Ω)
    (hC:ContDiffOn ℝ ∞ C Ω) (hB:ContDiffOn ℝ ∞ B Ω)
    (hn:ContDiffOn ℝ ∞ n Ω)
    (hgeom: ∀ x∈ Ω,gramDet (X x) (Y x)≠ 0∧μ x < 0∧
      X x ⬝ᵥ B x=0∧Y x ⬝ᵥ B x=0∧
      C x=μ x • X x + ν x • Y x + B x∧
      X x ⬝ᵥ n x=0∧Y x ⬝ᵥ n x=0∧n x ⬝ᵥ n x=1)
    (hboundary: ∀ x∈ K,B x≠ 0∧normalize (B x)≠ -n x):
    ∃ W:Set E,IsOpen W∧K ⊆ W∧W ⊆ Ω∧
      ∃ e₁ e₂:E→ Vec,ContDiffOn ℝ ∞ e₁ Ω∧ContDiffOn ℝ ∞ e₂ Ω∧
        (∀ x∈ Ω,e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
          Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧
          Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)∧
        (∀ x∈ W,e₁ x=normalize (RM.zaQ (Y x) (C x) (X x))):=by
  let U:Set E:={x | x∈ Ω∧B x≠ 0∧normalize (B x)≠ -n x}
  have hU:IsOpen U:=ZaF hΩ hB hn
  have hKU:K ⊆ U:=fun x hx=>⟨hKΩ hx,hboundary x hx⟩
  obtain ⟨W,hW,hKW,hWU,χ,ψ,hχ,_,_,_,hχr,_,_,hχs,hχone,_⟩:=
    zax.zE3 hK hU hKU
  let t:E→ ℝ:=fun x=>1 - χ x
  have ht:ContDiff ℝ ∞ t:=contDiff_const.sub hχ
  have hDt (x:E) (hx:x∈ Ω):gramDet (Y x) (C x)≠ 0:=by
    obtain ⟨hd,hm,hxb,hyb,hc,_,_,_⟩:=hgeom x hx
    exact (zHG hd hm.ne hxb hyb hc).ne'
  have hblend (x:E) (hx:x∈ Ω):
      blend (RM.zaQ (Y x) (C x) (X x))
        (RM.zaQ (Y x) (C x) (n x)) (t x)≠ 0:=by
    obtain ⟨hd,hm,hxb,hyb,hc,hxn,hyn,hn1⟩:=hgeom x hx
    have htr:t x∈ Icc (0:ℝ) 1:=by
      obtain ⟨hl,hu⟩:=hχr x
      exact ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
    have htu:t x < 1→ x∈ U:=by
      intro hlt
      apply hχs
      apply subset_tsupport χ
      apply Function.mem_support.mpr
      intro hz
      dsimp [t] at hlt
      linarith
    exact ZL7 hd hm hxb hyb hc hxn hyn hn1 htr
      (fun h=>(htu h).2.1) (fun h=>(htu h).2.2)
  obtain ⟨he₁,he₂⟩:=ZMa hΩ hX hY hC hn ht.contDiffOn hDt hblend
  refine ⟨W,hW,hKW,hWU.trans (fun _ hx=>hx.1),
    (fun x=>zmb (X x) (Y x) (C x) (n x) (t x)),
    (fun x=>zuT (X x) (Y x) (C x) (n x) (t x)),
    he₁,he₂,?_,?_⟩
  · exact fun x hx=>ZL9 (hDt x hx) (hblend x hx)
  · intro x hx
    have ht0:t x=0:=by simp [t,hχone x hx]
    simpa only [ht0] using ZL2 (X x) (Y x) (C x) (n x)
end VF
end SR
end
section
open Filter Set
open scoped ContDiff Topology
namespace SR
namespace zcm
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {ρ:B × ℝ→ ℝ} {U:Set B}
lemma ZnM [FiniteDimensional ℝ B] (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ)):
    ContDiffOn ℝ ∞ (fun z:B × ℝ=>clock ρ z.1 z.2) (U ×ˢ univ):=by
  apply (hU.prod isOpen_univ).contDiffOn_iff.mpr
  intro z hz
  obtain ⟨G,hG,he⟩:=zfg.zEa hU hρ hz.1
  apply (zbT.zT0 hG).contDiffAt.congr_of_eventuallyEq
  have he':=(continuous_fst.continuousAt:Tendsto Prod.fst (𝓝 z) (𝓝 z.1)).eventually he
  filter_upwards [he'] with w hw
  change (∫ s in 0..w.2,ρ (w.1,s))= ∫ s in 0..w.2,G (w.1,s)
  congr 1
  funext s
  exact (hw s).symm
lemma zCY (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    {b:B} (hb:b∈ U) (t:ℝ):clock ρ b (t + 1)=clock ρ b t + 1:=by
  rw [clock,(hper b hb).intervalIntegral_add_eq_add 0 t
    (fun x y=>(zeT.zjb hU hρ hb).continuous.intervalIntegrable x y)]
  simp only [zero_add,hmass b hb,clock]
end zcm
end SR
end
section
open Filter Set
open scoped ContDiff Topology
namespace SR
namespace zcm
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {ρ:B × ℝ→ ℝ} {U:Set B}
omit [FiniteDimensional ℝ B] in
lemma zEE (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1) {b:B} (hb:b∈ U) (θ:ℝ):
    zb3 ρ b (θ + 1)=zb3 ρ b θ + 1:=by
  apply (zpQ hU hρ hpos hb).injective
  rw [zkx hU hρ hper hmass hb,zCY hU hρ hper hmass hb,
    zkx hU hρ hper hmass hb]
private def zD0 (ρ:B × ℝ→ ℝ) (z:(B × ℝ) × ℝ):ℝ:=
  clock ρ z.1.1 z.2 - z.1.2
private lemma zV9 (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ)):
    ContDiffOn ℝ ∞ (zD0 ρ) ((U ×ˢ univ) ×ˢ univ):=by
  exact ((ZnM hU hρ).comp
    (contDiffOn_fst.fst.prodMk contDiffOn_snd) (fun z hz=>⟨hz.1.1,mem_univ _⟩)).sub
    contDiffOn_fst.snd
private lemma Zu6 (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    {b:B} (hb:b∈ U) (θ t:ℝ):
    fderiv ℝ (zD0 ρ) ((b,θ),t) ∘L ContinuousLinearMap.inr ℝ (B × ℝ) ℝ=
      ContinuousLinearMap.toSpanSingleton ℝ (ρ (b,t)):=by
  have hc:ContDiffAt ℝ ∞ (zD0 ρ) ((b,θ),t):=
    (zV9 hU hρ).contDiffAt
      (((hU.prod isOpen_univ).prod isOpen_univ).mem_nhds ⟨⟨hb,mem_univ θ⟩,mem_univ t⟩)
  have hi:HasFDerivAt (fun s:ℝ=>((b,θ),s))
      (ContinuousLinearMap.inr ℝ (B × ℝ) ℝ) t:=hasFDerivAt_prodMk_right (b,θ) t
  have hcomp:=(hc.differentiableAt (by simp)).hasFDerivAt.comp t hi
  exact hcomp.unique ((zn2 hU hρ hb t).sub_const θ).hasFDerivAt
private lemma Zu8 (hU:IsOpen U)
    (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t)) {b:B} (hb:b∈ U) (θ t:ℝ):
    (fderiv ℝ (zD0 ρ) ((b,θ),t) ∘L ContinuousLinearMap.inr ℝ (B × ℝ) ℝ).IsInvertible:=by
  rw [Zu6 hU hρ hb]
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g:=ContinuousLinearMap.toSpanSingleton ℝ (ρ (b,t))⁻¹)
  · ext
    simp [ContinuousLinearMap.toSpanSingleton_apply,(hpos b hb t).ne']
  · ext
    simp [ContinuousLinearMap.toSpanSingleton_apply,(hpos b hb t).ne']
lemma zLN (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1):
    ContDiffOn ℝ ∞ (fun z:B × ℝ=>zb3 ρ z.1 z.2) (U ×ˢ univ):=by
  apply (hU.prod isOpen_univ).contDiffOn_iff.mpr
  intro z hz
  let u:(B × ℝ) × ℝ:=(z,zb3 ρ z.1 z.2)
  have hu:u∈ (U ×ˢ univ) ×ˢ univ:=⟨hz,mem_univ _⟩
  have hc:=(zV9 hU hρ).contDiffAt
    (((hU.prod isOpen_univ).prod isOpen_univ).mem_nhds hu)
  have hn:(∞ :ℕ∞ω)≠ 0:=by simp
  have hi:=Zu8 hU hρ hpos hz.1 z.2 (zb3 ρ z.1 z.2)
  have hs:=hc.contDiffAt_implicitFunction hn hi
  have he:=hc.eventually_apply_implicitFunction hn hi
  have hnear: ∀ᶠ w:B × ℝ in 𝓝 z,w.1∈ U:=
    continuous_fst.continuousAt.eventually (hU.mem_nhds hz.1)
  have heq:(fun w:B × ℝ=>zb3 ρ w.1 w.2)=ᶠ[𝓝 z]
      hc.implicitFunction hn hi:=by
    filter_upwards [he,hnear] with w hw hwu
    apply (zpQ hU hρ hpos hwu).injective
    rw [zkx hU hρ hper hmass hwu]
    change clock ρ w.1 (hc.implicitFunction hn hi w) - w.2=
      clock ρ z.1 (zb3 ρ z.1 z.2) - z.2 at hw
    rw [zkx hU hρ hper hmass hz.1,sub_self] at hw
    exact (sub_eq_zero.mp hw).symm
  exact hs.congr_of_eventuallyEq heq
end zcm
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zcm
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ρ:B × ℝ→ ℝ} {F:B × ℝ→ E} {U:Set B}
public def zel (ρ:B × ℝ→ ℝ) (F:B × ℝ→ E) (z:B × ℝ):E:=
  F (z.1,zb3 ρ z.1 z.2)
omit [CompleteSpace E] in
lemma zGq (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    (hF:ContDiffOn ℝ ∞ F (U ×ˢ univ)):
    ContDiffOn ℝ ∞ (zel ρ F) (U ×ˢ univ):=
  hF.comp (contDiffOn_fst.prodMk (zLN hU hρ hpos hper hmass))
    (fun _ hz=>⟨hz.1,mem_univ _⟩)
omit [FiniteDimensional ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
lemma zOl (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    (hFper: ∀ b∈ U,Function.Periodic (fun t=>F (b,t)) 1)
    {b:B} (hb:b∈ U):Function.Periodic (fun t=>zel ρ F (b,t)) 1:=by
  intro t
  simp only [zel,zEE hU hρ hpos hper hmass hb]
  exact hFper b hb _
omit [CompleteSpace E] in
lemma zOk (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    (hF:ContDiffOn ℝ ∞ F (U ×ˢ univ)) {b:B} (hb:b∈ U):
    (∫ θ in 0..1,zel ρ F (b,θ))= ∫ t in 0..1,ρ (b,t) • F (b,t):=by
  have hri:=zGq hU hρ hpos hper hmass hF
  have hsub:=intervalIntegral.integral_deriv_smul_comp
    (a:=0) (b:=1) (f:=clock ρ b) (f':=fun t=>ρ (b,t))
    (g:=fun θ=>zel ρ F (b,θ))
    (fun t _=>zn2 hU hρ hb t)
    (zeT.zjb hU hρ hb).continuous.continuousOn
    (zeT.zjb hU hri hb).continuous
  have h1:clock ρ b 1=1:=hmass b hb
  simpa only [Function.comp_apply,zel,zsc hU hρ hpos hb,
    zrv,h1] using hsub.symm
end zcm
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zcm
variable {B E F:Type}
public def zxp (ρ:B × ℝ→ ℝ) (σ:E→ B):E × ℝ→ ℝ:=
  fun z=>ρ (σ z.1,z.2)
lemma zSA (ρ:B × ℝ→ ℝ) (σ:E→ B) (x:E) (t:ℝ):
    clock (zxp ρ σ) x t=clock ρ (σ x) t:=rfl
variable [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZMe {ρ:B × ℝ→ ℝ} {σ:E→ B} {U:Set E} {W:Set B}
    (hρ:ContDiffOn ℝ ∞ ρ (W ×ˢ univ)) (hσ:ContDiffOn ℝ ∞ σ U)
    (hσW:MapsTo σ U W):
    ContDiffOn ℝ ∞ (zxp ρ σ) (U ×ˢ univ):=by
  exact hρ.comp ((hσ.comp contDiffOn_fst (fun z hz=>hz.1)).prodMk contDiffOn_snd)
    (fun z hz=>⟨hσW hz.1,mem_univ _⟩)
end zcm
end SR
end
section
open Filter Set
open scoped ContDiff Topology BigOperators
namespace SR
namespace zb2
lemma zId:ContDiff ℝ ∞ augment:=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun _:Plane=>(1:ℝ))
    exact contDiff_const
  · change ContDiff ℝ ∞ (fun x:Plane=>x 0)
    exact contDiff_apply ℝ ℝ 0
  · change ContDiff ℝ ∞ (fun x:Plane=>x 1)
    exact contDiff_apply ℝ ℝ 1
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {p:B→ ℝ→ Plane} {c:B→ Plane} {ψ:Fin 3→ ℝ→ ℝ}
lemma ZlD (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2)):
    ContDiff ℝ ∞ (fun b=>background (p b)):=
  zfg.zoL (zId.comp hp) 0 1
lemma Zn1 (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2))
    (hψ: ∀ i,ContDiff ℝ ∞ (ψ i)) (i:Fin 3):
    ContDiff ℝ ∞ (fun b=>column (p b) (ψ i)):=
  zfg.zoL
    (((hψ i).comp contDiff_snd).smul (zId.comp hp)) 0 1
lemma Zaw (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2))
    (hψ: ∀ i,ContDiff ℝ ∞ (ψ i)):
    ContDiff ℝ ∞ (fun b=>zm0 (p b) ψ):=by
  apply ContDiff.sum
  intro i _
  exact contDiff_const.smulRight (Zn1 hp hψ i)
lemma Zjk (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2))
    (hc:ContDiff ℝ ∞ c) (hψ: ∀ i,ContDiff ℝ ∞ (ψ i))
    {b:B} (hM:(zm0 (p b) ψ).IsInvertible) (ε:ℝ):
    ContDiffAt ℝ ∞ (fun x=>weights (p x) ψ ε (c x)) b:=by
  exact (hM.contDiffAt_map_inverse.comp b (Zaw hp hψ).contDiffAt).clm_apply
    (((zId.comp hc).sub ((ZlD hp).const_smul ε)).contDiffAt)
lemma ZX9 (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2))
    (hc:ContDiff ℝ ∞ c) (hψ: ∀ i,ContDiff ℝ ∞ (ψ i))
    {U:Set B} (hM: ∀ b∈ U,(zm0 (p b) ψ).IsInvertible) (ε:ℝ):
    ContDiffOn ℝ ∞ (fun x=>weights (p x) ψ ε (c x)) U:=
  fun b hb=>(Zjk hp hc hψ (hM b hb) ε).contDiffWithinAt
lemma zWx
    (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2)) (hc:ContDiff ℝ ∞ c)
    (hψ: ∀ i,ContDiff ℝ ∞ (ψ i)) (hψnonneg: ∀ i t,0≤ ψ i t)
    (hψper: ∀ i,Function.Periodic (ψ i) 1)
    {b₀:B} {ε:ℝ} (hε:0 < ε) (hM:(zm0 (p b₀) ψ).IsInvertible)
    (hw: ∀ i,0 < weights (p b₀) ψ ε (c b₀) i):
    ∃ U:Set B,IsOpen U∧b₀∈ U∧ ∃ ρ:B × ℝ→ ℝ,
      ContDiffOn ℝ ∞ ρ (U ×ˢ Set.univ)∧
      (∀ b∈ U,∀ t,0 < ρ (b,t))∧
      (∀ b,Function.Periodic (fun t=>ρ (b,t)) 1)∧
      ∀ b∈ U,(∫ t in 0..1,ρ (b,t) • augment (p b t))=augment (c b):=by
  have hmNear: ∀ᶠ b in 𝓝 b₀,(zm0 (p b) ψ).IsInvertible:=
    (Zaw hp hψ).continuous.continuousAt.eventually (zsw hM)
  have hwAt:=(Zjk hp hc hψ hM ε).continuousAt
  have hwNear: ∀ᶠ b in 𝓝 b₀,∀ i,0 < weights (p b) ψ ε (c b) i:=by
    rw [Filter.eventually_all]
    intro i
    exact ((continuous_apply i).continuousAt.comp hwAt).eventually_const_lt (hw i)
  obtain ⟨U,hUsub,hU,hb₀⟩:=mem_nhds_iff.mp (hmNear.and hwNear)
  let ρ:B × ℝ→ ℝ:=fun z=>density ε ψ (weights (p z.1) ψ ε (c z.1)) z.2
  have hweights:=ZX9 hp hc hψ (fun b hb=>(hUsub hb).1) ε
  refine ⟨U,hU,hb₀,ρ,?_,?_,?_,?_⟩
  · apply contDiffOn_const.add
    apply ContDiffOn.sum
    intro i _
    have hwi:ContDiffOn ℝ ∞
        (fun z:B × ℝ=>weights (p z.1) ψ ε (c z.1) i) (U ×ˢ Set.univ):=
      ((contDiff_apply ℝ ℝ i).comp_contDiffOn hweights).comp contDiffOn_fst
        (fun _ hz=>hz.1)
    exact hwi.mul ((hψ i).comp contDiff_snd).contDiffOn
  · intro b hb t
    exact zp4 hε hψnonneg (fun i=>((hUsub hb).2 i).le) t
  · intro b
    exact zKn ε ψ (weights (p b) ψ ε (c b)) hψper
  · intro b hb
    exact ZSf
      (hp.continuous.comp (continuous_const.prodMk continuous_id))
      (fun i=>(hψ i).continuous) (hUsub hb).1 ε (c b)
end zb2
end SR
end
section
open Set
open scoped ContDiff BigOperators
namespace SR
namespace zb2
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {ι:Type*} [Fintype ι]
lemma ZHT
    {p:B→ ℝ→ Plane} {c:B→ Plane}
    (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2))
    (U:ι→ Set B) (hU: ∀ i,IsOpen (U i))
    (ρ:ι→ B × ℝ→ ℝ)
    (hρ: ∀ i,ContDiffOn ℝ ∞ (ρ i) (U i ×ˢ univ))
    (hpos: ∀ i b,b∈ U i→ ∀ t,0 < ρ i (b,t))
    (hper: ∀ i b,Function.Periodic (fun t=>ρ i (b,t)) 1)
    (hmom: ∀ i b,b∈ U i→
      (∫ t in 0..1,ρ i (b,t) • augment (p b t))=augment (c b))
    (ψ:ι→ B→ ℝ) (hψ: ∀ i,ContDiff ℝ ∞ (ψ i))
    (hn: ∀ i b,0≤ ψ i b) (hsupp: ∀ i,tsupport (ψ i) ⊆ U i):
    ∃ σ:B × ℝ→ ℝ,
      ContDiffOn ℝ ∞ σ ({b | 0 < ∑ i,ψ i b} ×ˢ univ)∧
      (∀ b,0 < ∑ i,ψ i b→ ∀ t,0 < σ (b,t))∧
      (∀ b,Function.Periodic (fun t=>σ (b,t)) 1)∧
      (∀ b,0 < ∑ i,ψ i b→
        (∫ t in 0..1,σ (b,t) • augment (p b t))=augment (c b))∧
      σ=(fun z=>(∑ i,ψ i z.1 * ρ i z) / (∑ i,ψ i z.1)):=by
  let w:ι→ B × ℝ→ ℝ:=fun i z=>ψ i z.1 * ρ i z
  have hw (i:ι):ContDiff ℝ ∞ (w i):=by
    apply zbm.zTZ (hU i)
      (((hψ i).comp contDiff_fst).contDiffOn.mul (hρ i)) (isClosed_tsupport _) (hsupp i)
    intro b hb t
    have hz:ψ i b=0:=image_eq_zero_of_notMem_tsupport hb
    change ψ i b * ρ i (b,t)=0
    rw [hz,zero_mul]
  let S:B→ ℝ:=fun b=> ∑ i,ψ i b
  let W:B × ℝ→ ℝ:=fun z=> ∑ i,w i z
  let σ:B × ℝ→ ℝ:=fun z=>W z / S z.1
  have hS:ContDiff ℝ ∞ S:=ContDiff.sum (fun i _=>hψ i)
  have hW:ContDiff ℝ ∞ W:=ContDiff.sum (fun i _=>hw i)
  have hUof (i:ι) (b:B) (hne:ψ i b≠ 0):b∈ U i:=
    hsupp i (subset_tsupport _ (Function.mem_support.mpr hne))
  have hterm (i:ι) (b:B) (t:ℝ):0≤ w i (b,t):=by
    by_cases hz:ψ i b=0
    · simp [w,hz]
    · exact mul_nonneg (hn i b) (hpos i b (hUof i b hz) t).le
  refine ⟨σ,?_,?_,?_,?_,rfl⟩
  · exact hW.contDiffOn.div (hS.comp contDiff_fst).contDiffOn (fun z hz=>hz.1.ne')
  · intro b hb t
    obtain ⟨i,_,hi⟩:=(Finset.sum_pos_iff_of_nonneg (fun j _=>hn j b)).mp hb
    have hwi:0 < w i (b,t):=mul_pos hi (hpos i b (hUof i b hi.ne') t)
    exact div_pos (lt_of_lt_of_le hwi (Finset.single_le_sum (fun j _=>hterm j b t)
      (Finset.mem_univ i))) hb
  · intro b t
    change (∑ i,ψ i b * ρ i (b,t + 1)) / S b=(∑ i,ψ i b * ρ i (b,t)) / S b
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun x:ℝ=>ψ i b * x) (hper i b t)
  · intro b hb
    have hpc:Continuous (fun t=>augment (p b t)):=
      zvG.comp (hp.continuous.comp (continuous_const.prodMk continuous_id))
    have hint (i:ι):IntervalIntegrable (fun t=>w i (b,t) • augment (p b t))
        MeasureTheory.volume 0 1:=
      (((hw i).continuous.comp (continuous_const.prodMk continuous_id)).smul hpc).intervalIntegrable _ _
    have hmean:(∫ t in 0..1,W (b,t) • augment (p b t))=S b • augment (c b):=by
      change (∫ t in 0..1,(∑ i,w i (b,t)) • augment (p b t))=_
      simp_rw [Finset.sum_smul]
      rw [intervalIntegral.integral_finsetSum (fun i _=>hint i)]
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hz:ψ i b=0
      · simp [w,hz]
      · change (∫ t in 0..1,(ψ i b * ρ i (b,t)) • augment (p b t))=_
        simp_rw [mul_smul]
        rw [intervalIntegral.integral_smul,hmom i b (hUof i b hz)]
    change (∫ t in 0..1,(W (b,t) / S b) • augment (p b t))=_
    simp_rw [div_eq_inv_mul,mul_smul]
    rw [intervalIntegral.integral_smul,hmean,smul_smul,inv_mul_cancel₀ hb.ne',one_smul]
end zb2
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace zb2
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
lemma zSY {ι:Type*} {p:B→ ℝ→ Plane} {c:B→ Plane}
    (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2))
    (U:ι→ Set B) (hU: ∀ i,IsOpen (U i))
    (ρ:ι→ B × ℝ→ ℝ)
    (hρ: ∀ i,ContDiffOn ℝ ∞ (ρ i) (U i ×ˢ univ))
    (hpos: ∀ i b,b∈ U i→ ∀ t,0 < ρ i (b,t))
    (hper: ∀ i b,Function.Periodic (fun t=>ρ i (b,t)) 1)
    (hmom: ∀ i b,b∈ U i→
      (∫ t in 0..1,ρ i (b,t) • augment (p b t))=augment (c b))
    {K:Set B} (hK:IsCompact K) (hcover:K ⊆ ⋃ i,U i):
    ∃ V:Set B,IsOpen V∧K ⊆ V∧ ∃ σ:B × ℝ→ ℝ,
      ContDiffOn ℝ ∞ σ (V ×ˢ univ)∧
      (∀ b∈ V,∀ t,0 < σ (b,t))∧
      (∀ b,Function.Periodic (fun t=>σ (b,t)) 1)∧
      (∀ b∈ V,(∫ t in 0..1,σ (b,t) • augment (p b t))=augment (c b))∧
      ∀ b∈ V,∀ t r,(∀ i,b∈ U i→ ρ i (b,t)=r)→ σ (b,t)=r:=by
  classical
  obtain ⟨J,hJ⟩:=hK.elim_finite_subcover U hU hcover
  have hcJ:K ⊆ ⋃ i:J,U i.val:=by
    intro b hbk
    obtain ⟨i,hi,hbi⟩:=mem_iUnion₂.mp (hJ hbk)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hbi⟩
  obtain ⟨ψ,hψsub⟩:=SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ,B))
    hK.isClosed (fun i:J=>U i.val) (fun i=>hU i.val) hcJ
  have hψ (i:J):ContDiff ℝ ∞ (ψ i):=(ψ i).contMDiff.contDiff
  let S:B→ ℝ:=fun b=> ∑ i:J,ψ i b
  have hS:ContDiff ℝ ∞ S:=ContDiff.sum (fun i _=>hψ i)
  let V:Set B:={b | 0 < S b}
  have hV:IsOpen V:=isOpen_lt continuous_const hS.continuous
  have hKV:K ⊆ V:=by
    intro b hbk
    have hone:S b=1:=by
      simpa only [S,finsum_eq_sum_of_fintype] using ψ.sum_eq_one hbk
    change 0 < S b
    rw [hone]
    exact zero_lt_one
  obtain ⟨σ,hσ,hpσ,hperσ,hmσ,hformula⟩:=ZHT hp
    (fun i:J=>U i.val) (fun i:J=>hU i.val) (fun i:J=>ρ i.val)
    (fun i:J=>hρ i.val) (fun i:J=>hpos i.val) (fun i:J=>hper i.val)
    (fun i:J=>hmom i.val) (fun (i:J) b=>ψ i b) hψ
    (fun (i:J) b=>ψ.nonneg i b) hψsub
  refine ⟨V,hV,hKV,σ,hσ,hpσ,hperσ,hmσ,?_⟩
  intro b hb t r hr
  rw [hformula]
  change (∑ i:J,ψ i b * ρ i.val (b,t)) / S b=r
  have hsum:(∑ i:J,ψ i b * ρ i.val (b,t))=S b * r:=by
    dsimp only [S]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz:ψ i b=0
    · rw [hz,zero_mul,zero_mul]
    · rw [hr i.val (hψsub i (subset_tsupport _ (Function.mem_support.mpr hz)))]
  rw [hsum]
  exact mul_div_cancel_left₀ r hb.ne'
end zb2
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zb2
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
lemma Zc4
    {p:B→ ℝ→ Plane} {c:B→ Plane}
    (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2))
    {U C K:Set B} (hU:IsOpen U) (hC:IsClosed C) (hCU:C ⊆ U)
    (hK:IsCompact K) (ρ₀:B × ℝ→ ℝ)
    (hρ₀:ContDiffOn ℝ ∞ ρ₀ (U ×ˢ univ))
    (hpos₀: ∀ b∈ U,∀ t,0 < ρ₀ (b,t))
    (hper₀: ∀ b,Function.Periodic (fun t=>ρ₀ (b,t)) 1)
    (hmom₀: ∀ b∈ U,(∫ t in 0..1,ρ₀ (b,t) • augment (p b t))=augment (c b))
    (hlocal: ∀ b∈ K \ U,∃ W:Set B,IsOpen W∧b∈ W∧ ∃ ρ:B × ℝ→ ℝ,
      ContDiffOn ℝ ∞ ρ (W ×ˢ univ)∧
      (∀ x∈ W,∀ t,0 < ρ (x,t))∧
      (∀ x,Function.Periodic (fun t=>ρ (x,t)) 1)∧
      ∀ x∈ W,(∫ t in 0..1,ρ (x,t) • augment (p x t))=augment (c x)):
    ∃ V:Set B,IsOpen V∧K ⊆ V∧ ∃ σ:B × ℝ→ ℝ,
      ContDiffOn ℝ ∞ σ (V ×ˢ univ)∧
      (∀ b∈ V,∀ t,0 < σ (b,t))∧
      (∀ b,Function.Periodic (fun t=>σ (b,t)) 1)∧
      (∀ b∈ V,(∫ t in 0..1,σ (b,t) • augment (p b t))=augment (c b))∧
      ∀ b∈ V ∩ C,∀ t,σ (b,t)=ρ₀ (b,t):=by
  classical
  let I:={b:B // b∈ K \ U}
  choose W hW hbW ρ hρ hpos hper hmom using fun b:I=>hlocal b b.property
  let O:Option I→ Set B:=fun i=>
    match i with
    | none=>U
    | some b=>W b \ C
  let r:Option I→ B × ℝ→ ℝ:=fun i=>
    match i with
    | none=>ρ₀
    | some b=>ρ b
  have hO (i:Option I):IsOpen (O i):=by
    cases i with
    | none=>exact hU
    | some b=>exact (hW b).sdiff hC
  have hr (i:Option I):ContDiffOn ℝ ∞ (r i) (O i ×ˢ univ):=by
    cases i with
    | none=>exact hρ₀
    | some b=>exact (hρ b).mono (fun _ hx=>⟨hx.1.1,hx.2⟩)
  have hrpos (i:Option I) (x:B) (hx:x∈ O i) (t:ℝ):0 < r i (x,t):=by
    cases i with
    | none=>exact hpos₀ x hx t
    | some b=>exact hpos b x hx.1 t
  have hrper (i:Option I) (x:B):Function.Periodic (fun t=>r i (x,t)) 1:=by
    cases i with
    | none=>exact hper₀ x
    | some b=>exact hper b x
  have hrmom (i:Option I) (x:B) (hx:x∈ O i):
      (∫ t in 0..1,r i (x,t) • augment (p x t))=augment (c x):=by
    cases i with
    | none=>exact hmom₀ x hx
    | some b=>exact hmom b x hx.1
  have hcover:K ⊆ ⋃ i,O i:=by
    intro b hbK
    by_cases hbU:b∈ U
    · exact mem_iUnion.mpr ⟨none,hbU⟩
    · have hbC:b ∉ C:=fun h=>hbU (hCU h)
      exact mem_iUnion.mpr ⟨some ⟨b,hbK,hbU⟩,hbW ⟨b,hbK,hbU⟩,hbC⟩
  obtain ⟨V,hV,hKV,σ,hσ,hσpos,hσper,hσmom,heq⟩:=
    zSY hp O hO r hr hrpos hrper hrmom hK hcover
  refine ⟨V,hV,hKV,σ,hσ,hσpos,hσper,hσmom,?_⟩
  intro b hb t
  apply heq b hb.1 t (ρ₀ (b,t))
  intro i hi
  cases i with
  | none=>rfl
  | some x=>exact False.elim (hi.2 hb.2)
end zb2
end SR
end
section
open scoped ContDiff
namespace SR
namespace zax
public def arcX (a t:ℝ):ℝ:=(1 - (a * Real.cos t) ^ 2) / (1 + (a * Real.cos t) ^ 2)
public def arcY (a t:ℝ):ℝ:=(2 * (a * Real.cos t)) / (1 + (a * Real.cos t) ^ 2)
lemma Zuj (a t:ℝ):
    density a t * arcX a t=(1 - (a * Real.cos t) ^ 2) / (1 + a ^ 2 / 2):=by
  unfold density arcX
  field_simp [(znz a t).ne',(ztT a).ne']
lemma Zuk (a t:ℝ):
    density a t * arcY a t=2 * a * Real.cos t / (1 + a ^ 2 / 2):=by
  unfold density arcY
  field_simp [(znz a t).ne',(ztT a).ne']
@[simp] lemma ZkC (t:ℝ):arcX 0 t=1:=by simp [arcX]
@[simp] lemma ZkE (t:ℝ):arcY 0 t=0:=by simp [arcY]
lemma zVB:ContDiff ℝ ∞ (fun z:ℝ × ℝ=>density z.1 z.2):=by
  exact (contDiff_const.add ((contDiff_fst.mul contDiff_snd.cos).pow 2)).div
    (contDiff_const.add (contDiff_fst.pow 2 |>.div_const 2))
    (fun z=>(ztT z.1).ne')
lemma zKn (a:ℝ):Function.Periodic (density a) (2 * Real.pi):=by
  intro t
  simp only [density,Real.cos_add_two_pi]
end zax
end SR
end
section
open MeasureTheory
namespace SR
namespace zax
public def zhH (f:ℝ→ ℝ):ℝ:=(2 * Real.pi)⁻¹ * ∫ t in 0..2 * Real.pi,f t
lemma ZBO:(∫ t in (0:ℝ)..2 * Real.pi,Real.cos t)=0:=by
  rw [integral_cos]
  simp
lemma zYX:(∫ t in (0:ℝ)..2 * Real.pi,Real.cos t ^ 2)=Real.pi:=by
  rw [integral_cos_sq]
  simp
lemma ZBL (a:ℝ):
    (∫ t in (0:ℝ)..2 * Real.pi,1 + (a * Real.cos t) ^ 2)=
      2 * Real.pi * (1 + a ^ 2 / 2):=by
  simp only [mul_pow]
  rw [intervalIntegral.integral_add (f:=fun _:ℝ=>(1:ℝ))
    (g:=fun t:ℝ=>a ^ 2 * Real.cos t ^ 2) intervalIntegrable_const
    ((continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    zYX]
  simp only [sub_zero,smul_eq_mul,mul_one]
  ring
lemma ZBM (a:ℝ):
    (∫ t in (0:ℝ)..2 * Real.pi,1 - (a * Real.cos t) ^ 2)=
      2 * Real.pi * (1 - a ^ 2 / 2):=by
  simp only [mul_pow]
  rw [intervalIntegral.integral_sub (f:=fun _:ℝ=>(1:ℝ))
    (g:=fun t:ℝ=>a ^ 2 * Real.cos t ^ 2) intervalIntegrable_const
    ((continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    zYX]
  simp only [sub_zero,smul_eq_mul,mul_one]
  ring
lemma ZEI (a:ℝ):zhH (density a)=1:=by
  unfold zhH density
  rw [intervalIntegral.integral_div,ZBL]
  field_simp [(ztT a).ne',Real.pi_ne_zero]
lemma zAh (a:ℝ):
    zhH (fun t=>density a t * arcX a t)=(1 - a ^ 2 / 2) / (1 + a ^ 2 / 2):=by
  unfold zhH
  simp_rw [Zuj]
  rw [intervalIntegral.integral_div,ZBM]
  field_simp [(ztT a).ne',Real.pi_ne_zero]
lemma zMh (a:ℝ):zhH (fun t=>density a t * arcY a t)=0:=by
  unfold zhH
  simp_rw [Zuk]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,ZBO]
  simp
end zax
end SR
end
section
namespace SR
namespace zax
public def amplitude (R v a:ℝ):ℝ:=Real.sqrt 2 * a / (R + v)
lemma Zkj (R v a:ℝ):amplitude R v a ^ 2=2 * a ^ 2 / (R + v) ^ 2:=by
  unfold amplitude
  rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num:(0:ℝ)≤ 2)]
lemma zCO {R v a:ℝ} (hR:0 < R) (hv:0 < v)
    (hquad:R ^ 2=v ^ 2 + a ^ 2):
    zhH (fun t=>density (amplitude R v a) t * arcX (amplitude R v a) t)=v / R:=by
  rw [zAh,Zkj]
  have hp:R + v≠ 0:=ne_of_gt (add_pos hR hv)
  have hd:(R + v) ^ 2 + a ^ 2≠ 0:=by positivity
  have heq:(1 - 2 * a ^ 2 / (R + v) ^ 2 / 2) /
      (1 + 2 * a ^ 2 / (R + v) ^ 2 / 2)=
      ((R + v) ^ 2 - a ^ 2) / ((R + v) ^ 2 + a ^ 2):=by
    field_simp
  rw [heq]
  have hn:(R + v) ^ 2 - a ^ 2=2 * v * (R + v):=by nlinarith
  have hd':(R + v) ^ 2 + a ^ 2=2 * R * (R + v):=by nlinarith
  rw [hn,hd']
  field_simp
end zax
end SR
end
section
open scoped ContDiff
namespace SR
namespace zax
lemma zJ5 (a t:ℝ):Real.cos (zfE a t)=arcX a t:=by
  rw [zfE,Real.cos_two_mul,Real.cos_sq_arctan]
  unfold arcX
  field_simp [(znz a t).ne']
  ring
lemma ZfJ (a t:ℝ):Real.sin (zfE a t)=arcY a t:=by
  rw [zfE,Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
  unfold arcY
  have hs:Real.sqrt (1 + (a * Real.cos t) ^ 2)≠ 0:=
    (Real.sqrt_pos.2 (znz a t)).ne'
  field_simp [hs]
  rw [Real.sq_sqrt (by positivity)]
lemma zYk (a t:ℝ):
    HasDerivAt (zfE a) (-2 * a * Real.sin t / (1 + (a * Real.cos t) ^ 2)) t:=by
  have h':HasDerivAt (zfE a)
      (2 * (1 / (1 + (a * Real.cos t) ^ 2) * (a * -Real.sin t))) t:=
    ((Real.hasDerivAt_cos t).const_mul a).arctan.const_mul 2
  refine h'.congr_deriv ?_
  field_simp [(znz a t).ne']
lemma zLC (a θ:ℝ):
    HasDerivAt (zb3 a) (density a (zb3 a θ))⁻¹ θ:=by
  have hi:Differentiable ℝ (zb3 a):=
    (zzX.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hc:=(zn2 a (zb3 a θ)).comp θ (hi θ).hasDerivAt
  have hid:(fun x=>clock a (zb3 a x))=id:=by funext x; simp
  change HasDerivAt (fun x=>clock a (zb3 a x)) _ θ at hc
  rw [hid] at hc
  have heq:density a (zb3 a θ) * deriv (zb3 a) θ=1:=
    hc.unique (hasDerivAt_id θ)
  refine (hi θ).hasDerivAt.congr_deriv ?_
  apply mul_left_cancel₀ (zp4 a (zb3 a θ)).ne'
  rw [mul_inv_cancel₀ (zp4 a (zb3 a θ)).ne',heq]
lemma Zum (a θ:ℝ):
    deriv (angle a) θ=
      (-2 * a * Real.sin (zb3 a θ) /
        (1 + (a * Real.cos (zb3 a θ)) ^ 2)) *
          (density a (zb3 a θ))⁻¹:=
  ((zYk a (zb3 a θ)).comp θ
    (zLC a θ)).deriv
lemma Zun {a θ:ℝ} (ha:a≠ 0):
    deriv (angle a) θ=0↔Real.sin (zb3 a θ)=0:=by
  rw [Zum]
  simp [(zp4 a (zb3 a θ)).ne',(znz a (zb3 a θ)).ne',ha]
end zax
end SR
end
section
namespace SR
namespace zax
lemma zSz (a:ℝ) {t:ℝ} (ht:Real.sin t=0):clock a t=t:=by
  simp [clock,Real.sin_two_mul,ht]
lemma zYZ (a:ℝ) {t:ℝ} (ht:Real.sin t=0):
    zb3 a t=t:=by
  apply (zpQ a).injective
  rw [zkx,zSz a ht]
lemma ZQ9 (a θ:ℝ):
    Real.sin (zb3 a θ)=0↔Real.sin θ=0:=by
  constructor
  · intro h
    have ht:=zSz a h
    rw [zkx] at ht
    rwa [ht]
  · intro h
    rwa [zYZ a h]
lemma zVC {a θ:ℝ} (ha:a≠ 0):
    deriv (angle a) θ=0↔Real.sin θ=0:=
  (Zun ha).trans (ZQ9 a θ)
lemma Zkv {a θ:ℝ} (ha:a≠ 0) (hθ:θ∈ Set.Ico 0 (2 * Real.pi)):
    deriv (angle a) θ=0↔θ=0 ∨ θ=Real.pi:=by
  rw [zVC ha]
  constructor
  · intro h
    by_cases hp:θ < Real.pi
    · left
      exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos,hθ.1]) hp).mp h
    · right
      have hs:Real.sin (θ - Real.pi)=0:=by
        simp [Real.sin_sub,h]
      have hz:=(Real.sin_eq_zero_iff_of_lt_of_lt
        (x:=θ - Real.pi) (by linarith [Real.pi_pos]) (by linarith [hθ.2])).mp hs
      linarith
  · rintro (rfl | rfl) <;> simp
@[simp] lemma Xav (a:ℝ):angle a 0=2 * Real.arctan a:=by
  simp [angle,zfE]
end zax
end SR
end
section
open scoped ContDiff
namespace SR
namespace zax
public def zfF (a A s h t:ℝ):ℝ:=
  h + (1 - s) * zfE a t + s * (A * Real.cos t)
lemma zLB (a A s h t:ℝ):
    HasDerivAt (zfF a A s h)
      (-Real.sin t * ((1 - s) * (2 * a / (1 + (a * Real.cos t) ^ 2)) + s * A)) t:=by
  have hd:=(((zYk a t).const_mul (1 - s)).add
    (((Real.hasDerivAt_cos t).const_mul A).const_mul s)).const_add h
  have heq:(fun x=>h + ((fun y=>(1 - s) * zfE a y) + fun y=>s * (A * Real.cos y)) x)=
      zfF a A s h:=by
    funext u; simp only [zfF,Pi.add_apply]; ring
  rw [heq] at hd
  exact hd.congr_deriv (by ring)
lemma zRH {a A s:ℝ} (ha:0 < a) (hA:0 < A)
    (hs:0≤ s) (hs1:s≤ 1) (t:ℝ):
    0 < (1 - s) * (2 * a / (1 + (a * Real.cos t) ^ 2)) + s * A:=by
  have hd:0 < 2 * a / (1 + (a * Real.cos t) ^ 2):=
    div_pos (by positivity) (znz a t)
  by_cases hz:s=0
  · simpa only [hz,sub_zero,one_mul,zero_mul,add_zero] using hd
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hs1) hd.le) (mul_pos (lt_of_le_of_ne hs (Ne.symm hz)) hA)
lemma zIk (a A s h:ℝ):
    zfF a A s h 0=h + ((1 - s) * (2 * Real.arctan a) + s * A):=by
  simp [zfF,zfE]
  ring
lemma zIj (a A s h:ℝ):
    zfF a A s h Real.pi=h - ((1 - s) * (2 * Real.arctan a) + s * A):=by
  simp [zfF,zfE,Real.arctan_neg]
  ring
end zax
end SR
end
section
open Set Metric MeasureTheory
open scoped ContDiff
namespace SR
namespace zb2
public def zvR (φ:ContDiffBump (0:ℝ)) (c t:ℝ):ℝ:=
  φ (Real.sin (Real.pi * (t - c)))
lemma Zm2 (φ:ContDiffBump (0:ℝ)) (c:ℝ):
    ContDiff ℝ ∞ (zvR φ c):=
  φ.contDiff.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sin)
lemma Zm1 (φ:ContDiffBump (0:ℝ)) (c:ℝ):
    Function.Periodic (zvR φ c) 1:=by
  intro t
  unfold zvR
  rw [show Real.pi * (t + 1 - c)=Real.pi * (t - c) + Real.pi by ring]
  rw [Real.sin_add_pi,φ.neg]
lemma Zm0 (φ:ContDiffBump (0:ℝ)) (c:ℝ):zvR φ c c=1:=by
  simp only [zvR,sub_self,mul_zero,Real.sin_zero]
  exact φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)
private lemma ZRa {c t:ℝ} (hc:c∈ Ioo (0:ℝ) 1)
    (ht:t∈ Icc (0:ℝ) 1) (hne:t≠ c):Real.sin (Real.pi * (t - c))≠ 0:=by
  rw [ne_eq,Real.sin_eq_zero_iff_of_lt_of_lt]
  · exact mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hne)
  · have h: -1 < t - c:=by linarith [hc.2,ht.1]
    simpa using mul_lt_mul_of_pos_left h Real.pi_pos
  · have h:t - c < 1:=by linarith [hc.1,ht.2]
    simpa using mul_lt_mul_of_pos_left h Real.pi_pos
lemma Zwy {c:ℝ} (hc:c∈ Ioo (0:ℝ) 1)
    {V:Set ℝ} (hV:IsOpen V) (hcV:c∈ V):
    ∃ ψ:ℝ→ ℝ,ContDiff ℝ ∞ ψ∧Function.Periodic ψ 1∧
      (∀ t,0≤ ψ t)∧(∫ t in 0..1,ψ t)=1∧
      ∀ t∈ Icc (0:ℝ) 1,t ∉ V→ ψ t=0:=by
  let K:=Icc (0:ℝ) 1 \ V
  have hK:IsCompact K:=isCompact_Icc.diff hV
  have hf:Continuous (fun t:ℝ=> |Real.sin (Real.pi * (t - c))|):=by fun_prop
  have hr: ∃ r:ℝ,0 < r∧ ∀ t∈ K,r≤ |Real.sin (Real.pi * (t - c))| :=by
    by_cases hne:K.Nonempty
    · obtain ⟨t,ht,hmin⟩:=hK.exists_isMinOn hne hf.continuousOn
      refine ⟨|Real.sin (Real.pi * (t - c))|,abs_pos.mpr ?_,hmin⟩
      apply ZRa hc ht.1
      intro heq
      exact ht.2 (heq ▸ hcV)
    · exact ⟨1,zero_lt_one,fun t ht=>(hne ⟨t,ht⟩).elim⟩
  obtain ⟨r,hr,hbound⟩:=hr
  let φ:ContDiffBump (0:ℝ):=⟨r / 4,r / 2,by positivity,by linarith⟩
  let f:=zvR φ c
  have hfs:ContDiff ℝ ∞ f:=Zm2 φ c
  have hfn (t:ℝ):0≤ f t:=φ.nonneg
  have hfc:f c=1:=Zm0 φ c
  have hfi:0 < ∫ t in 0..1,f t:=
    intervalIntegral.integral_pos zero_lt_one hfs.continuous.continuousOn
      (fun t _=>hfn t) ⟨c,⟨hc.1.le,hc.2.le⟩,by rw [hfc]; norm_num⟩
  let ψ:ℝ→ ℝ:=fun t=>f t / ∫ s in 0..1,f s
  refine ⟨ψ,hfs.div_const _,?_,?_,?_,?_⟩
  · intro t
    change f (t + 1) / _=f t / _
    exact congrArg (fun x:ℝ=>x / ∫ s in 0..1,f s) (Zm1 φ c t)
  · intro t
    exact div_nonneg (hfn t) hfi.le
  · change (∫ t in 0..1,f t / _)=1
    rw [intervalIntegral.integral_div,div_self hfi.ne']
  · intro t ht htV
    have hz:f t=0:=by
      apply φ.zero_of_le_dist
      change r / 2≤ dist (Real.sin (Real.pi * (t - c))) 0
      rw [Real.dist_eq,sub_zero]
      exact (by linarith:r / 2≤ r).trans (hbound t ⟨ht,htV⟩)
    change f t / _=0
    rw [hz,zero_div]
end zb2
end SR
end
section
open Set Metric MeasureTheory
open scoped ContDiff
namespace SR
namespace zb2
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
lemma ZvZ {f:ℝ→ E} (hf:Continuous f)
    {c ε:ℝ} (hc:c∈ Ioo (0:ℝ) 1) (hε:0 < ε):
    ∃ ψ:ℝ→ ℝ,ContDiff ℝ ∞ ψ∧Function.Periodic ψ 1∧
      (∀ t,0≤ ψ t)∧(∫ t in 0..1,ψ t)=1∧
      ‖(∫ t in 0..1,ψ t • f t) - f c‖ < ε:=by
  let V:=f ⁻¹' ball (f c) (ε / 2)
  have hV:IsOpen V:=isOpen_ball.preimage hf
  have hcV:c∈ V:=mem_ball_self (by positivity)
  obtain ⟨ψ,hψ,hper,hnonneg,hmass,hsupp⟩:=Zwy hc hV hcV
  refine ⟨ψ,hψ,hper,hnonneg,hmass,?_⟩
  have hconst:Continuous (fun t=>ψ t • f c):=hψ.continuous.smul continuous_const
  have hprod:Continuous (fun t=>ψ t • f t):=hψ.continuous.smul hf
  have heq:(∫ t in 0..1,ψ t • f t) - f c=
      ∫ t in 0..1,ψ t • (f t - f c):=by
    simp_rw [smul_sub]
    rw [intervalIntegral.integral_sub (hprod.intervalIntegrable _ _)
      (hconst.intervalIntegrable _ _),intervalIntegral.integral_smul_const,hmass,one_smul]
  have hb (t:ℝ) (ht:t∈ Icc (0:ℝ) 1):
      ‖ψ t • (f t - f c)‖ ≤ ψ t * (ε / 2):=by
    by_cases hz:ψ t=0
    · simp [hz]
    · have htV:t∈ V:=by
        by_contra h
        exact hz (hsupp t ht h)
      have hd:‖f t - f c‖ < ε / 2:=by
        simpa only [V,mem_preimage,mem_ball,dist_eq_norm] using htV
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hnonneg t)]
      exact mul_le_mul_of_nonneg_left hd.le (hnonneg t)
  rw [heq]
  calc
    _≤ ∫ t in 0..1,ψ t * (ε / 2):=by
      exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall (fun t ht=>hb t ⟨ht.1.le,ht.2⟩))
        ((hψ.continuous.mul_const (ε / 2)).intervalIntegrable _ _)
    _=ε / 2:=by rw [intervalIntegral.integral_mul_const,hmass,one_mul]
    _ < ε:=by linarith
end zb2
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology BigOperators
namespace SR
namespace zb2
public abbrev Columns:=Fin 3→ Moments
public def zgH (C:Columns):Moments→L[ℝ] Moments:=
  ∑ i:Fin 3,(ContinuousLinearMap.proj i).smulRight (C i)
lemma zSF:ContDiff ℝ ∞ zgH:=by
  apply ContDiff.sum
  intro i _
  exact contDiff_const.smulRight (contDiff_apply ℝ Moments i)
lemma Zfy {p:ℝ→ Plane} (hp:Continuous p)
    {t:Fin 3→ ℝ} (ht: ∀ i,t i∈ Ioo (0:ℝ) 1)
    {c:Plane} {w:Moments}
    (hM:(zgH (fun i=>augment (p (t i)))).IsInvertible)
    (hw: ∀ i,0 < w i)
    (hbary:zgH (fun i=>augment (p (t i))) w=augment c):
    ∃ ψ:Fin 3→ ℝ→ ℝ,(∀ i,ContDiff ℝ ∞ (ψ i))∧
      (∀ i,Function.Periodic (ψ i) 1)∧(∀ i x,0≤ ψ i x)∧
      (∀ i,(∫ x in 0..1,ψ i x)=1)∧
      ∃ ε:ℝ,0 < ε∧(zm0 p ψ).IsInvertible∧
        ∀ i,0 < weights p ψ ε c i:=by
  let C₀:Columns:=fun i=>augment (p (t i))
  let W:Columns × ℝ→ Moments:=fun z=>
    (zgH z.1).inverse (augment c - z.2 • background p)
  have hsource:ContDiff ℝ ∞ (fun z:Columns × ℝ=>augment c - z.2 • background p):=
    contDiff_const.sub (contDiff_snd.smul contDiff_const)
  have hi:ContDiffAt ℝ ∞ (fun z:Columns × ℝ=>(zgH z.1).inverse) (C₀,0):=
    hM.contDiffAt_map_inverse.comp (C₀,0)
      (zSF.comp contDiff_fst).contDiffAt
  have hW:ContDiffAt ℝ ∞ W (C₀,0):=hi.clm_apply hsource.contDiffAt
  have hW₀:W (C₀,0)=w:=by
    change (zgH C₀).inverse (augment c - (0:ℝ) • background p)=w
    rw [zero_smul,sub_zero,← hbary,hM.inverse_apply_self]
  have hnearM: ∀ᶠ z:Columns × ℝ in 𝓝 (C₀,0),(zgH z.1).IsInvertible:=
    (zSF.comp contDiff_fst).continuous.continuousAt.eventually (zsw hM)
  have hnearW: ∀ᶠ z:Columns × ℝ in 𝓝 (C₀,0),∀ i,0 < W z i:=by
    rw [Filter.eventually_all]
    intro i
    exact ((continuous_apply i).continuousAt.comp hW.continuousAt).eventually_const_lt
      (by change 0 < W (C₀,0) i; rw [hW₀]; exact hw i)
  obtain ⟨δ,hδ,hball⟩:=Metric.mem_nhds_iff.mp (hnearM.and hnearW)
  have hchoose (i:Fin 3):=ZvZ (zvG.comp hp) (ht i) hδ
  choose ψ hψ hper hn hm hclose using hchoose
  let C:Columns:=fun i=>column p (ψ i)
  have hC:‖C - C₀‖ < δ:=by
    apply (pi_norm_lt_iff hδ).mpr
    intro i
    exact hclose i
  have hz:(C,δ / 2)∈ ball (C₀,0) δ:=by
    rw [mem_ball,Prod.dist_eq]
    apply max_lt
    · simpa only [dist_eq_norm] using hC
    · rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity:0 < δ / 2)]
      linarith
  have hgood:=hball hz
  exact ⟨ψ,hψ,hper,hn,hm,δ / 2,by positivity,hgood.1,hgood.2⟩
end zb2
end SR
end
section
open scoped Matrix BigOperators
namespace SR
namespace zb2
public def triangle (e:Plane):Fin 3→ Plane:=
  ![e,![-e 0 / 2 - Real.sqrt 3 / 2 * e 1,-e 1 / 2 + Real.sqrt 3 / 2 * e 0],
    ![-e 0 / 2 + Real.sqrt 3 / 2 * e 1,-e 1 / 2 - Real.sqrt 3 / 2 * e 0]]
public def zBV (r:ℝ):Moments:= ![(1 + 2 * r) / 3,(1 - r) / 3,(1 - r) / 3]
lemma ZVm {r:ℝ} (hr:0≤ r) (hr1:r < 1) (i:Fin 3):
    0 < zBV r i:=by
  fin_cases i <;> simp [zBV] <;> linarith
lemma ZVn (e:Plane) (r:ℝ):
    zgH (fun i=>augment (triangle e i)) (zBV r)=augment (r • e):=by
  ext i
  fin_cases i <;>
    simp [zgH,triangle,zBV,augment,Fin.sum_univ_three] <;> ring
lemma ZVo {e:Plane} (he:e 0 ^ 2 + e 1 ^ 2=1):
    Matrix.det (Matrix.of (fun i j:Fin 3=>augment (triangle e j) i))=3 * Real.sqrt 3 / 2:=by
  calc
    _=(3 * Real.sqrt 3 / 2) * (e 0 ^ 2 + e 1 ^ 2):=by
      rw [Matrix.det_fin_three (Matrix.of (fun i j:Fin 3=>augment (triangle e j) i))]
      simp [triangle,augment,Matrix.cons_val_two,Fin.isValue]
      ring
    _=_:=by rw [he,mul_one]
lemma ZVp {e:Plane} (he:e 0 ^ 2 + e 1 ^ 2=1):
    (zgH (fun i=>augment (triangle e i))).IsInvertible:=by
  let M:Matrix (Fin 3) (Fin 3) ℝ:=Matrix.of (fun i j=>augment (triangle e j) i)
  have hd:IsUnit M.det:=by
    rw [ZVo he]
    exact isUnit_iff_ne_zero.mpr (by positivity)
  have hm:IsUnit M:=(Matrix.isUnit_iff_isUnit_det M).mpr hd
  have heval (x:Moments):M.mulVec x=zgH (fun i=>augment (triangle e i)) x:=by
    ext i
    simp [M,Matrix.mulVec,dotProduct,zgH,mul_comm]
  have hi:Function.Injective (zgH (fun i=>augment (triangle e i))):=by
    intro x y h
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hm)
    simpa only [heval] using h
  have hs:=LinearMap.surjective_of_injective
    (f:=(zgH (fun i=>augment (triangle e i))).toLinearMap) hi
  exact ⟨(LinearEquiv.ofBijective _ ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩
lemma ZVq {e:Plane} (he:e 0 ^ 2 + e 1 ^ 2=1) (i:Fin 3):
    (triangle e i) 0 ^ 2 + (triangle e i) 1 ^ 2=1:=by
  have hs:Real.sqrt 3 ^ 2=3:=Real.sq_sqrt (by norm_num)
  fin_cases i
  · exact he
  · change (-e 0 / 2 - Real.sqrt 3 / 2 * e 1) ^ 2 +
      (-e 1 / 2 + Real.sqrt 3 / 2 * e 0) ^ 2=1
    ring_nf
    rw [hs]
    nlinarith [he]
  · change (-e 0 / 2 + Real.sqrt 3 / 2 * e 1) ^ 2 +
      (-e 1 / 2 - Real.sqrt 3 / 2 * e 0) ^ 2=1
    ring_nf
    rw [hs]
    nlinarith [he]
end zb2
end SR
end
section
open Set
namespace SR
namespace zb2
lemma ZM8 {c:Plane} (hc:c 0 ^ 2 + c 1 ^ 2 < 1):
    ∃ (r:ℝ) (e:Plane),0≤ r∧r < 1∧e 0 ^ 2 + e 1 ^ 2=1∧c=r • e:=by
  let r:=Real.sqrt (c 0 ^ 2 + c 1 ^ 2)
  have hr:0≤ r:=Real.sqrt_nonneg _
  have hr2:r ^ 2=c 0 ^ 2 + c 1 ^ 2:=Real.sq_sqrt (by positivity)
  have hr1:r < 1:=by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by positivity) hc
  by_cases hz:r=0
  · have hc0:c 0=0:=by nlinarith
    have hc1:c 1=0:=by nlinarith
    refine ⟨0,![1,0],le_rfl,zero_lt_one,by norm_num,?_⟩
    ext i
    fin_cases i <;> simp [hc0,hc1]
  · let e:Plane:=fun i=>c i / r
    refine ⟨r,e,hr,hr1,?_,?_⟩
    · change (c 0 / r) ^ 2 + (c 1 / r) ^ 2=1
      field_simp
      nlinarith [hr2]
    · ext i
      change c i=r * (c i / r)
      field_simp
lemma ZWC {e:Plane} (he:e 0 ^ 2 + e 1 ^ 2=1):
    ∃ β∈ Icc (-Real.pi) Real.pi,Real.cos β=e 0∧Real.sin β=e 1:=by
  let z:ℂ:=⟨e 0,e 1⟩
  have hn:‖z‖ =1:=by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    change Real.sqrt (e 0 ^ 2 + e 1 ^ 2)=1
    rw [he,Real.sqrt_one]
  have hz:z≠ 0:=by
    intro h
    rw [h,norm_zero] at hn
    norm_num at hn
  refine ⟨Complex.arg z,⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z⟩,?_,?_⟩
  · rw [Complex.cos_arg hz,hn,div_one]
  · rw [Complex.sin_arg,hn,div_one]
end zb2
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zb2
public def zwM (A h t:ℝ):Plane:=
  ![Real.cos (h + A * Real.cos (2 * Real.pi * t)),
    Real.sin (h + A * Real.cos (2 * Real.pi * t))]
lemma zYY {A h:ℝ} (hA:Real.pi + |h| < A)
    {e:Plane} (he:e 0 ^ 2 + e 1 ^ 2=1):
    ∃ t∈ Ioo (0:ℝ) 1,zwM A h t=e:=by
  obtain ⟨β,hβ,hcos,hsin⟩:=ZWC he
  have hAp:0 < A:=lt_of_lt_of_le Real.pi_pos (by linarith [abs_nonneg h])
  have hlo: -1 < (β - h) / A:=(lt_div_iff₀ hAp).mpr (by linarith [le_abs_self h,hβ.1])
  have hhi:(β - h) / A < 1:=(div_lt_iff₀ hAp).mpr (by linarith [neg_abs_le h,hβ.2])
  let x:=Real.arccos ((β - h) / A)
  have hx0:0 < x:=Real.arccos_pos.mpr hhi
  have hxπ:x < Real.pi:=Real.arccos_lt_pi.mpr hlo
  have hp:0 < 2 * Real.pi:=by positivity
  refine ⟨x / (2 * Real.pi),⟨div_pos hx0 hp,(div_lt_one hp).mpr (by linarith [Real.pi_pos])⟩,?_⟩
  have hcancel:2 * Real.pi * (x / (2 * Real.pi))=x:=by field_simp
  have hcx:Real.cos x=(β - h) / A:=Real.cos_arccos hlo.le hhi.le
  have harg:h + A * ((β - h) / A)=β:=by field_simp; ring
  ext i
  fin_cases i <;> simp [zwM,hcancel,hcx,harg,hcos,hsin]
end zb2
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zb2
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
lemma Zc5
    {p:B→ ℝ→ Plane} {c:B→ Plane}
    (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2)) (hc:ContDiff ℝ ∞ c)
    {b₀:B} (hc₀:c b₀ 0 ^ 2 + c b₀ 1 ^ 2 < 1)
    (hcover: ∀ e:Plane,e 0 ^ 2 + e 1 ^ 2=1→ ∃ t∈ Ioo (0:ℝ) 1,p b₀ t=e):
    ∃ U:Set B,IsOpen U∧b₀∈ U∧ ∃ ρ:B × ℝ→ ℝ,
      ContDiffOn ℝ ∞ ρ (U ×ˢ univ)∧
      (∀ b∈ U,∀ t,0 < ρ (b,t))∧
      (∀ b,Function.Periodic (fun t=>ρ (b,t)) 1)∧
      ∀ b∈ U,(∫ t in 0..1,ρ (b,t) • augment (p b t))=augment (c b):=by
  obtain ⟨r,e,hr,hr1,he,hce⟩:=ZM8 hc₀
  choose t ht hpt using fun i:Fin 3=>hcover (triangle e i) (ZVq he i)
  have hcols:(fun i=>augment (p b₀ (t i)))=fun i=>augment (triangle e i):=by
    funext i
    rw [hpt i]
  have hM:(zgH (fun i=>augment (p b₀ (t i)))).IsInvertible:=by
    rw [hcols]
    exact ZVp he
  have hbary:zgH (fun i=>augment (p b₀ (t i))) (zBV r)=augment (c b₀):=by
    rw [hcols,ZVn,← hce]
  have hp₀:Continuous (p b₀):=hp.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨ψ,hψ,hper,hn,_hm,ε,hε,hMψ,hw⟩:=
    Zfy hp₀ ht hM (ZVm hr hr1) hbary
  exact zWx hp hc hψ hn hper hε hMψ hw
end zb2
end SR
end
section
open scoped Matrix BigOperators
namespace SR
namespace zb2
public def zmw (q s:ℝ):Fin 3→ Plane:= ![![1,0],![q,s],![q,-s]]
public def zCx (q m:ℝ):Moments:=
  ![(m - q) / (1 - q),(1 - m) / (2 * (1 - q)),(1 - m) / (2 * (1 - q))]
lemma ZkA {q m:ℝ} (hqm:q < m) (hm:m < 1) (i:Fin 3):
    0 < zCx q m i:=by
  have hq:0 < 1 - q:=by linarith
  have hnum:0 < m - q:=sub_pos.mpr hqm
  have hm':0 < 1 - m:=sub_pos.mpr hm
  fin_cases i
  · exact div_pos hnum hq
  · exact div_pos hm' (mul_pos (by norm_num) hq)
  · exact div_pos hm' (mul_pos (by norm_num) hq)
lemma Zky {q m:ℝ} (hq:q≠ 1) (s:ℝ):
    zgH (fun i=>augment (zmw q s i)) (zCx q m)=augment ![m,0]:=by
  have hd:1 - q≠ 0:=sub_ne_zero.mpr (Ne.symm hq)
  ext i
  fin_cases i <;> simp [zgH,zmw,zCx,augment,Fin.sum_univ_three] <;>
    field_simp [hd] <;> ring
lemma Zkz {q s:ℝ} (hq:q≠ 1) (hs:s≠ 0):
    (zgH (fun i=>augment (zmw q s i))).IsInvertible:=by
  let M:Matrix (Fin 3) (Fin 3) ℝ:=
    Matrix.of (fun i j=>augment (zmw q s j) i)
  have hdet:M.det=2 * s * (1 - q):=by
    rw [Matrix.det_fin_three M]
    simp [M,zmw,augment,Matrix.cons_val_two,Fin.isValue]
    ring
  have hd:M.det≠ 0:=by
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hs) (sub_ne_zero.mpr (Ne.symm hq))
  have hunit:IsUnit M:=(Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd)
  have heval (x:Moments):M.mulVec x=zgH (fun i=>augment (zmw q s i)) x:=by
    ext i
    simp [M,Matrix.mulVec,dotProduct,zgH,mul_comm]
  have hi:Function.Injective (zgH (fun i=>augment (zmw q s i))):=by
    intro x y h
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
    simpa only [heval] using h
  have hsurj:=LinearMap.surjective_of_injective
    (f:=(zgH (fun i=>augment (zmw q s i))).toLinearMap) hi
  exact ⟨(LinearEquiv.ofBijective _ ⟨hi,hsurj⟩).toContinuousLinearEquiv,rfl⟩
end zb2
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zb2
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
lemma ZKP
    {p:B→ ℝ→ Plane} {c:B→ Plane}
    (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2)) (hc:ContDiff ℝ ∞ c)
    {b₀:B} {m A:ℝ} (hc₀:c b₀= ![m,0]) (hm: -1 < m) (hm1:m < 1)
    (hA:Real.arccos m < A)
    (hcover: ∀ β∈ Ioo (-A) A,
      ∃ t∈ Ioo (0:ℝ) 1,p b₀ t= ![Real.cos β,Real.sin β]):
    ∃ U:Set B,IsOpen U∧b₀∈ U∧ ∃ ρ:B × ℝ→ ℝ,
      ContDiffOn ℝ ∞ ρ (U ×ˢ univ)∧
      (∀ b∈ U,∀ t,0 < ρ (b,t))∧
      (∀ b,Function.Periodic (fun t=>ρ (b,t)) 1)∧
      ∀ b∈ U,(∫ t in 0..1,ρ (b,t) • augment (p b t))=augment (c b):=by
  let β:=(Real.arccos m + min A Real.pi) / 2
  have hmin:Real.arccos m < min A Real.pi:=
    lt_min hA (Real.arccos_lt_pi.mpr hm)
  have hβlo:Real.arccos m < β:=by dsimp [β]; linarith
  have hβhi:β < min A Real.pi:=by dsimp [β]; linarith
  have hβpos:0 < β:=lt_of_le_of_lt (Real.arccos_nonneg m) hβlo
  have hβA:β < A:=lt_of_lt_of_le hβhi (min_le_left _ _)
  have hβπ:β < Real.pi:=lt_of_lt_of_le hβhi (min_le_right _ _)
  have hcos:Real.cos β < m:=by
    have hh:=Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg m) hβπ.le hβlo
    rwa [Real.cos_arccos hm.le hm1.le] at hh
  have hAp:0 < A:=lt_trans hβpos hβA
  obtain ⟨t₀,ht₀,hp₀⟩:=hcover 0 (by constructor <;> linarith)
  obtain ⟨t₁,ht₁,hp₁⟩:=hcover β ⟨by linarith,hβA⟩
  obtain ⟨t₂,ht₂,hp₂⟩:=hcover (-β) ⟨by linarith,by linarith⟩
  let t:Fin 3→ ℝ:= ![t₀,t₁,t₂]
  have ht (i:Fin 3):t i∈ Ioo (0:ℝ) 1:=by
    fin_cases i
    · exact ht₀
    · exact ht₁
    · exact ht₂
  have hpt (i:Fin 3):p b₀ (t i)=zmw (Real.cos β) (Real.sin β) i:=by
    fin_cases i
    · simpa [t,zmw] using hp₀
    · exact hp₁
    · simpa [t,zmw,Real.cos_neg,Real.sin_neg] using hp₂
  have hcols:(fun i=>augment (p b₀ (t i)))=
      fun i=>augment (zmw (Real.cos β) (Real.sin β) i):=by
    funext i
    rw [hpt]
  have hq:Real.cos β≠ 1:=ne_of_lt (lt_trans hcos hm1)
  have hM:(zgH (fun i=>augment (p b₀ (t i)))).IsInvertible:=by
    rw [hcols]
    exact Zkz hq (Real.sin_pos_of_pos_of_lt_pi hβpos hβπ).ne'
  have hbary:zgH (fun i=>augment (p b₀ (t i)))
      (zCx (Real.cos β) m)=augment (c b₀):=by
    rw [hcols,Zky hq,hc₀]
  have hpcont:Continuous (p b₀):=hp.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨ψ,hψ,hper,hn,_hmass,ε,hε,hMψ,hw⟩:=
    Zfy hpcont ht hM (ZkA hcos hm1) hbary
  exact zWx hp hc hψ hn hper hε hMψ hw
end zb2
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zax
public def zgF (a A s h t:ℝ):zb2.Plane:=
  ![Real.cos (zfF a A s h (2 * Real.pi * t)),
    Real.sin (zfF a A s h (2 * Real.pi * t))]
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
lemma znC {a A s h:B→ ℝ}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hh:ContDiff ℝ ∞ h):
    ContDiff ℝ ∞ (fun z:B × ℝ=>zgF (a z.1) (A z.1) (s z.1) (h z.1) z.2):=by
  have hangle:ContDiff ℝ ∞ (fun z:B × ℝ=>
      zfF (a z.1) (A z.1) (s z.1) (h z.1) (2 * Real.pi * z.2)):=by
    have hb:ContDiff ℝ ∞ (fun z:B × ℝ=>zfE (a z.1) (2 * Real.pi * z.2)):=
      zIh.comp ((ha.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
    exact ((hh.comp contDiff_fst).add
      ((contDiff_const.sub (hs.comp contDiff_fst)).mul hb)).add
        ((hs.comp contDiff_fst).mul ((hA.comp contDiff_fst).mul
          (contDiff_const.mul contDiff_snd).cos))
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact hangle.cos
  · exact hangle.sin
lemma ZlI {a A s β:ℝ}
    (hβ:β∈ Ioo (-((1 - s) * (2 * Real.arctan a) + s * A))
      ((1 - s) * (2 * Real.arctan a) + s * A)):
    ∃ t∈ Ioo (0:ℝ) 1,zgF a A s 0 t= ![Real.cos β,Real.sin β]:=by
  have hf:Continuous (zfF a A s 0):=by
    unfold zfF zfE
    fun_prop
  have hmem:β∈ Icc (zfF a A s 0 Real.pi) (zfF a A s 0 0):=by
    rw [zIj,zIk]
    simpa only [zero_add,zero_sub] using ⟨hβ.1.le,hβ.2.le⟩
  obtain ⟨u,hu,heq⟩:=intermediate_value_Icc' Real.pi_pos.le hf.continuousOn hmem
  have hu0:0 < u:=by
    by_contra hn
    have hz:u=0:=le_antisymm (le_of_not_gt hn) hu.1
    rw [hz,zIk,zero_add] at heq
    linarith [hβ.2]
  have huπ:u < Real.pi:=by
    by_contra hn
    have hz:u=Real.pi:=le_antisymm hu.2 (le_of_not_gt hn)
    rw [hz,zIj,zero_sub] at heq
    linarith [hβ.1]
  refine ⟨u / (2 * Real.pi),⟨div_pos hu0 (by positivity),?_⟩,?_⟩
  · apply (div_lt_one (by positivity:0 < 2 * Real.pi)).mpr
    linarith [Real.pi_pos]
  · have hsimp:2 * Real.pi * (u / (2 * Real.pi))=u:=by field_simp
    simp only [zgF,hsimp,heq]
lemma Zn0 {a:ℝ} (ha:0 < a):
    Real.arccos ((1 - a ^ 2 / 2) / (1 + a ^ 2 / 2)) < 2 * Real.arctan a:=by
  have hd:0 < 1 + a ^ 2:=by positivity
  have hd':0 < 1 + a ^ 2 / 2:=by positivity
  have hsq:0 < a ^ 2:=sq_pos_of_pos ha
  have hcos:Real.cos (2 * Real.arctan a)=(1 - a ^ 2) / (1 + a ^ 2):=by
    simpa [zfE,arcX] using zJ5 a 0
  have hlt:(1 - a ^ 2) / (1 + a ^ 2) < (1 - a ^ 2 / 2) / (1 + a ^ 2 / 2):=by
    apply (div_lt_div_iff₀ hd hd').mpr
    nlinarith
  have hangle0:0≤ 2 * Real.arctan a:=by
    have:=Real.arctan_pos.mpr ha
    positivity
  have hangleπ:2 * Real.arctan a≤ Real.pi:=by
    have:=Real.arctan_lt_pi_div_two a
    linarith
  have hm1:(1 - a ^ 2 / 2) / (1 + a ^ 2 / 2)≤ 1:=by
    apply (div_le_one hd').mpr
    linarith
  have hleft: -1≤ Real.cos (2 * Real.arctan a):=Real.neg_one_le_cos _
  have hh:=Real.arccos_lt_arccos hleft (hcos ▸ hlt) hm1
  rwa [Real.arccos_cos hangle0 hangleπ] at hh
lemma zRG [FiniteDimensional ℝ B]
    {a A s h:B→ ℝ} {c:B→ zb2.Plane}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hh:ContDiff ℝ ∞ h) (hc:ContDiff ℝ ∞ c)
    {b₀:B} (ha₀:0 < a b₀) (hA₀:2 * Real.arctan (a b₀)≤ A b₀)
    (hs₀:s b₀∈ Icc (0:ℝ) 1) (hh₀:h b₀=0)
    (hc₀:c b₀= ![(1 - a b₀ ^ 2 / 2) / (1 + a b₀ ^ 2 / 2),0]):
    ∃ U:Set B,IsOpen U∧b₀∈ U∧ ∃ ρ:B × ℝ→ ℝ,
      ContDiffOn ℝ ∞ ρ (U ×ˢ univ)∧
      (∀ b∈ U,∀ t,0 < ρ (b,t))∧
      (∀ b,Function.Periodic (fun t=>ρ (b,t)) 1)∧
      ∀ b∈ U,(∫ t in 0..1,ρ (b,t) •
        zb2.augment (zgF (a b) (A b) (s b) (h b) t))=zb2.augment (c b):=by
  have hd:0 < 1 + a b₀ ^ 2 / 2:=by positivity
  have hsq:0 < a b₀ ^ 2:=sq_pos_of_pos ha₀
  have hml: -1 < (1 - a b₀ ^ 2 / 2) / (1 + a b₀ ^ 2 / 2):=by
    apply (lt_div_iff₀ hd).mpr
    linarith
  have hmu:(1 - a b₀ ^ 2 / 2) / (1 + a b₀ ^ 2 / 2) < 1:=by
    apply (div_lt_one hd).mpr
    linarith
  have hamplitude:2 * Real.arctan (a b₀)≤
      (1 - s b₀) * (2 * Real.arctan (a b₀)) + s b₀ * A b₀:=by
    nlinarith [mul_nonneg hs₀.1 (sub_nonneg.mpr hA₀)]
  apply zb2.ZKP (znC ha hA hs hh)
    hc hc₀ hml hmu (lt_of_lt_of_le (Zn0 ha₀) hamplitude)
  intro β hβ
  rw [hh₀]
  exact ZlI hβ
end zax
end SR
end
section
open scoped ContDiff
namespace SR
namespace zax
open zaR zha
lemma zzW (f:ℝ→ ℝ):
    (∫ t in 0..1,f (2 * Real.pi * t))=zhH f:=by
  rw [intervalIntegral.integral_comp_mul_left f (by positivity)]
  simp only [mul_zero,mul_one,smul_eq_mul,zhH]
end zax
end SR
end
section
open scoped ContDiff
namespace SR
namespace zax
public def ziB (a t:ℝ):ℝ:=density a (2 * Real.pi * t)
lemma zQh:ContDiff ℝ ∞ (fun z:ℝ × ℝ=>ziB z.1 z.2):=
  zVB.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
lemma Zio (a t:ℝ):0 < ziB a t:=zp4 a _
lemma Zin (a:ℝ):Function.Periodic (ziB a) 1:=by
  intro t
  unfold ziB
  rw [mul_add,mul_one]
  exact zKn a _
@[simp] lemma XIo (t:ℝ):ziB 0 t=1:=Zul _
lemma zRE (a A t:ℝ):
    zgF a A 0 0 t= ![arcX a (2 * Real.pi * t),arcY a (2 * Real.pi * t)]:=by
  simp [zgF,zfF,zJ5,ZfJ]
lemma zSE (a A:ℝ):
    (∫ t in 0..1,ziB a t • zb2.augment (zgF a A 0 0 t))=
      zb2.augment ![(1 - a ^ 2 / 2) / (1 + a ^ 2 / 2),0]:=by
  let f:ℝ→ zb2.Moments:=fun t=>
    ziB a t • zb2.augment (zgF a A 0 0 t)
  have hp:Continuous (zgF a A 0 0):=by
    have hang:Continuous (zfF a A 0 0):=by
      unfold zfF zfE
      fun_prop
    have hscaled:Continuous (fun t:ℝ=>zfF a A 0 0 (2 * Real.pi * t)):=
      hang.comp (continuous_const.mul continuous_id)
    apply continuous_pi
    intro i
    fin_cases i
    · exact Real.continuous_cos.comp hscaled
    · exact Real.continuous_sin.comp hscaled
  have hρ:Continuous (ziB a):=
    zQh.continuous.comp (continuous_const.prodMk continuous_id)
  have hf:Continuous f:=
    hρ.smul (zb2.zvG.comp hp)
  have heval (i:Fin 3):(∫ t in 0..1,f t) i= ∫ t in 0..1,f t i:=
    ((ContinuousLinearMap.proj i:zb2.Moments→L[ℝ] ℝ).intervalIntegral_comp_comm
      (hf.intervalIntegrable 0 1)).symm
  change (∫ t in 0..1,f t)=_
  ext i
  rw [heval]
  fin_cases i
  · change (∫ t in 0..1,ziB a t * 1)=1
    simp only [mul_one,ziB]
    rw [zzW,ZEI]
  · change (∫ t in 0..1,ziB a t * (zgF a A 0 0 t) 0)=_
    simp only [zRE,Matrix.cons_val_zero,ziB]
    exact (zzW (fun u=>density a u * arcX a u)).trans (zAh a)
  · change (∫ t in 0..1,ziB a t * (zgF a A 0 0 t) 1)=0
    simp only [zRE,Matrix.cons_val_one,Matrix.cons_val_zero,ziB]
    exact (zzW (fun u=>density a u * arcY a u)).trans (zMh a)
end zax
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zax
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
lemma zRF
    {a A s h:B→ ℝ} {c:B→ zb2.Plane}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hh:ContDiff ℝ ∞ h) (hc:ContDiff ℝ ∞ c)
    {b₀:B} (hs₀:s b₀=1) (hA₀:Real.pi + |h b₀| < A b₀)
    (hc₀:c b₀ 0 ^ 2 + c b₀ 1 ^ 2 < 1):
    ∃ U:Set B,IsOpen U∧b₀∈ U∧ ∃ ρ:B × ℝ→ ℝ,
      ContDiffOn ℝ ∞ ρ (U ×ˢ univ)∧
      (∀ b∈ U,∀ t,0 < ρ (b,t))∧
      (∀ b,Function.Periodic (fun t=>ρ (b,t)) 1)∧
      ∀ b∈ U,(∫ t in 0..1,ρ (b,t) •
        zb2.augment (zgF (a b) (A b) (s b) (h b) t))=zb2.augment (c b):=by
  apply zb2.Zc5
    (znC ha hA hs hh) hc hc₀
  intro e he
  obtain ⟨t,ht,hpt⟩:=zb2.zYY hA₀ he
  exact ⟨t,ht,by simpa [zgF,zfF,hs₀,zb2.zwM] using hpt⟩
end zax
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zax
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
lemma ZQT {a A s:B→ ℝ} {c:B→ zb2.Plane}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hc:ContDiff ℝ ∞ c)
    {K:Set B} (hK:IsCompact K)
    (hshape: ∀ b∈ K,
      (0 < a b∧2 * Real.arctan (a b)≤ A b∧s b∈ Icc (0:ℝ) 1∧
        c b= ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2),0]) ∨
      (s b=1∧Real.pi < A b∧c b 0 ^ 2 + c b 1 ^ 2 < 1)):
    ∃ W:Set B,IsOpen W∧K ⊆ W∧ ∃ ε:ℝ,0 < ε∧
      ∃ ρ:(B × ℝ) × ℝ→ ℝ,
        ContDiffOn ℝ ∞ ρ ((W ×ˢ Metric.ball (0:ℝ) ε) ×ˢ univ)∧
        (∀ b∈ W,∀ h,|h| < ε→ ∀ t,0 < ρ ((b,h),t))∧
        (∀ b h,Function.Periodic (fun t=>ρ ((b,h),t)) 1)∧
        ∀ b∈ W,∀ h,|h| < ε→
          (∫ t in 0..1,ρ ((b,h),t) •
            zb2.augment (zgF (a b) (A b) (s b) h t))=
              zb2.augment (c b):=by
  classical
  let a':B × ℝ→ ℝ:=fun p=>a p.1
  let A':B × ℝ→ ℝ:=fun p=>A p.1
  let s':B × ℝ→ ℝ:=fun p=>s p.1
  let c':B × ℝ→ zb2.Plane:=fun p=>c p.1
  have ha':ContDiff ℝ ∞ a':=ha.comp contDiff_fst
  have hA':ContDiff ℝ ∞ A':=hA.comp contDiff_fst
  have hs':ContDiff ℝ ∞ s':=hs.comp contDiff_fst
  have hc':ContDiff ℝ ∞ c':=hc.comp contDiff_fst
  let J:={p:B × ℝ // p∈ K ×ˢ ({0}:Set ℝ)}
  have hlocal (p:J): ∃ V:Set (B × ℝ),IsOpen V∧p.val∈ V∧
      ∃ ρ:(B × ℝ) × ℝ→ ℝ,ContDiffOn ℝ ∞ ρ (V ×ˢ univ)∧
        (∀ b∈ V,∀ t,0 < ρ (b,t))∧
        (∀ b,Function.Periodic (fun t=>ρ (b,t)) 1)∧
        ∀ b∈ V,(∫ t in 0..1,ρ (b,t) • zb2.augment
          (zgF (a' b) (A' b) (s' b) b.2 t))=zb2.augment (c' b):=by
    have hp0:p.val.2=0:=p.property.2
    rcases hshape p.val.1 p.property.1 with ht | hi
    · exact zRG ha' hA' hs' contDiff_snd hc'
        ht.1 ht.2.1 ht.2.2.1 hp0 ht.2.2.2
    · apply zRF ha' hA' hs' contDiff_snd hc' hi.1 _ hi.2.2
      simpa only [hp0,abs_zero,add_zero] using hi.2.1
  choose V hV hpV ρ hρ hpos hper hmom using hlocal
  have hcover:K ×ˢ ({0}:Set ℝ) ⊆ ⋃ p:J,V p:=by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hpV ⟨p,hp⟩⟩
  obtain ⟨U,hU,hKU,σ,hσ,hσpos,hσper,hσmom,_⟩:=
    zb2.zSY
      (znC ha' hA' hs' contDiff_snd) V hV ρ hρ hpos hper hmom
      (hK.prod isCompact_singleton) hcover
  obtain ⟨W,Z,hW,hZ,hKW,h0Z,hWZ⟩:=
    generalized_tube_lemma hK isCompact_singleton hU hKU
  obtain ⟨ε,hε,hεZ⟩:=Metric.isOpen_iff.mp hZ 0 (h0Z (mem_singleton 0))
  have htube:W ×ˢ Metric.ball (0:ℝ) ε ⊆ U:=
    (prod_mono Subset.rfl hεZ).trans hWZ
  refine ⟨W,hW,hKW,ε,hε,σ,hσ.mono (prod_mono htube Subset.rfl),?_,?_,?_⟩
  · intro b hb h hh t
    exact hσpos (b,h) (htube ⟨hb,by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hh⟩) t
  · intro b h
    exact hσper (b,h)
  · intro b hb h hh
    exact hσmom (b,h) (htube ⟨hb,by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hh⟩)
end zax
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zax
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
lemma Zf0 {a A s:B→ ℝ} {c:B→ zb2.Plane}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hc:ContDiff ℝ ∞ c)
    {K:Set B} (hK:IsCompact K)
    (hshape: ∀ b∈ K,
      (0 < a b∧2 * Real.arctan (a b)≤ A b∧s b∈ Icc (0:ℝ) 1∧
        c b= ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2),0]) ∨
      (s b=1∧Real.pi < A b∧c b 0 ^ 2 + c b 1 ^ 2 < 1)):
    ∃ W:Set B,IsOpen W∧K ⊆ W∧ ∃ ε:ℝ,0 < ε∧
      ∀ h:B→ ℝ,ContDiff ℝ ∞ h→ (∀ b,|h b| < ε)→
        ∃ σ:B × ℝ→ ℝ,ContDiffOn ℝ ∞ σ (W ×ˢ univ)∧
          (∀ b∈ W,∀ t,0 < σ (b,t))∧
          (∀ b,Function.Periodic (fun t=>σ (b,t)) 1)∧
          (∀ b∈ W,(∫ t in 0..1,σ (b,t))=1)∧
          ∀ b∈ W,(∫ t in 0..1,σ (b,t) •
            zgF (a b) (A b) (s b) (h b) t)=c b:=by
  obtain ⟨W,hW,hKW,ε,hε,ρ,hρ,hpos,hper,hmom⟩:=
    ZQT ha hA hs hc hK hshape
  refine ⟨W,hW,hKW,ε,hε,?_⟩
  intro h hh hsmall
  let σ:B × ℝ→ ℝ:=fun z=>ρ ((z.1,h z.1),z.2)
  have hσ:ContDiffOn ℝ ∞ σ (W ×ˢ univ):=by
    apply hρ.comp
      (((contDiff_fst.prodMk (hh.comp contDiff_fst)).prodMk contDiff_snd).contDiffOn)
    intro z hz
    exact ⟨⟨hz.1,by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,Function.comp_apply] using hsmall z.1⟩,hz.2⟩
  have hσpos (b:B) (hb:b∈ W) (t:ℝ):0 < σ (b,t):=
    hpos b hb (h b) (hsmall b) t
  have hσmom (b:B) (hb:b∈ W):
      (∫ t in 0..1,σ (b,t) •
        zb2.augment (zgF (a b) (A b) (s b) (h b) t))=
          zb2.augment (c b):=hmom b hb (h b) (hsmall b)
  have hσboth (b:B) (hb:b∈ W):=zb2.zMc
    (zeT.zjb hW hσ hb).continuous
    ((znC ha hA hs hh).continuous.comp
      (continuous_const.prodMk continuous_id)) (hσmom b hb)
  exact ⟨σ,hσ,hσpos,(fun b=>hper b (h b)),
    (fun b hb=>(hσboth b hb).1),(fun b hb=>(hσboth b hb).2)⟩
end zax
end SR
end
section
open Filter Set
open scoped ContDiff Topology
namespace SR
namespace zf4
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZTd {χ d:E→ ℝ}
    (hχ:ContDiff ℝ ∞ χ) (hd:ContDiff ℝ ∞ d)
    (hne: ∀ x∈ tsupport χ,d x≠ 0):
    ContDiff ℝ ∞ (fun x=>χ x / d x):=by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x∈ tsupport χ
  · exact hχ.contDiffAt.div hd.contDiffAt (hne x hx)
  · have hz:χ=ᶠ[𝓝 x] (fun _=>0):=notMem_tsupport_iff_eventuallyEq.mp hx
    have he:(fun y=>χ y / d y)=ᶠ[𝓝 x] (fun _=>0):=by
      filter_upwards [hz] with y hy
      rw [hy,zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq he
omit [NormedSpace ℝ E] in
lemma ZgY (χ d:E→ ℝ):
    tsupport (fun x=>χ x / d x) ⊆ tsupport χ:=by
  simpa only [div_eq_mul_inv] using
    (tsupport_mul_subset_left (f:=χ) (g:=fun x=>(d x)⁻¹))
omit [NormedSpace ℝ E] in
lemma ZTc {χ d:E→ ℝ} (hχ:HasCompactSupport χ):
    HasCompactSupport (fun x=>χ x / d x):=by
  exact hχ.of_isClosed_subset (isClosed_tsupport _) (ZgY χ d)
omit [NormedSpace ℝ E] in
lemma ZTb {χ d:E→ ℝ}
    (hne: ∀ x∈ tsupport χ,d x≠ 0) (x:E):(χ x / d x) * d x=χ x:=by
  by_cases hd:d x=0
  · have hx:x ∉ tsupport χ:=fun h=>hne x h hd
    rw [image_eq_zero_of_notMem_tsupport hx,zero_div,zero_mul]
  · exact div_mul_cancel₀ _ hd
end zf4
end SR
end
section
open Set Metric
open scoped ContDiff
namespace SR
namespace zf4
public def cutoff:ContDiffBump (0:ℝ):=⟨1 / 2,1,by norm_num,by norm_num⟩
lemma Zt0:cutoff 0=1:=
  cutoff.one_of_mem_closedBall (mem_closedBall_self cutoff.rIn_pos.le)
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def correction (f g:E→ ℝ) (δ:ℝ) (x:E):ℝ:=
  f x * g x * cutoff (f x / δ)
lemma ZsB {f g:E→ ℝ} (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) (δ:ℝ):
    ContDiff ℝ ∞ (correction f g δ):=
  (hf.mul hg).mul (cutoff.contDiff.comp (hf.div_const δ))
lemma zUO {f g:E→ ℝ} {x:E}
    (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) (hf0:f x=0) (δ:ℝ):
    HasFDerivAt (correction f g δ) (g x • fderiv ℝ f x) x:=by
  have hcd:Differentiable ℝ (cutoff:ℝ→ ℝ):=
    (cutoff.contDiff:ContDiff ℝ ∞ (cutoff:ℝ→ ℝ)).differentiable (by simp)
  have hdiv:DifferentiableAt ℝ (fun y=>f y / δ) x:=by
    simpa only [div_eq_mul_inv] using hf.mul_const δ⁻¹
  have hc:DifferentiableAt ℝ (fun y=>cutoff (f y / δ)) x:=
    DifferentiableAt.comp x (g:=(cutoff:ℝ→ ℝ)) (f:=fun y=>f y / δ)
      (hcd (f x / δ)) hdiv
  have hd:=(hf.hasFDerivAt.mul hg.hasFDerivAt).mul hc.hasFDerivAt
  convert! hd using 1
  simp only [Pi.mul_apply,hf0,zero_div,Zt0,zero_mul,zero_smul,zero_add,one_smul]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Zsx {f g:E→ ℝ} {δ G:ℝ} (hδ:0 < δ) (hG:0≤ G)
    (hg: ∀ x,|g x| ≤ G) (x:E): |correction f g δ x| ≤ δ * G:=by
  by_cases hz:cutoff (f x / δ)=0
  · simp only [correction,hz,mul_zero,abs_zero]
    exact mul_nonneg hδ.le hG
  have hmem:f x / δ∈ ball (0:ℝ) cutoff.rOut:=by
    rw [← cutoff.support_eq]
    exact hz
  have hr: |f x / δ| < 1:=by
    change dist (f x / δ) 0 < 1 at hmem
    simpa only [Real.dist_eq,sub_zero] using hmem
  have hf: |f x| ≤ δ:=by
    rw [abs_div,abs_of_pos hδ] at hr
    exact ((div_lt_one hδ).mp hr).le
  have hc: |cutoff (f x / δ)| ≤ 1:=by
    rw [abs_of_nonneg cutoff.nonneg]
    exact cutoff.le_one
  calc
    |correction f g δ x| = |f x| * |g x| * |cutoff (f x / δ)| :=by
      simp only [correction,abs_mul]
    _≤ δ * G * 1:=mul_le_mul (mul_le_mul hf (hg x) (abs_nonneg _) hδ.le)
      hc (abs_nonneg _) (mul_nonneg hδ.le hG)
    _=δ * G:=mul_one _
omit [NormedSpace ℝ E] in
lemma ZsC (f g:E→ ℝ) (δ:ℝ):
    tsupport (correction f g δ) ⊆ tsupport g:=by
  change tsupport ((f * g) * (fun x=>cutoff (f x / δ))) ⊆ tsupport g
  exact tsupport_mul_subset_left.trans tsupport_mul_subset_right
lemma ZwY {f g:E→ ℝ} (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g)
    {G ε:ℝ} (hG:0≤ G) (hgb: ∀ x,|g x| ≤ G) (hε:0 < ε):
    ∃ H:E→ ℝ,ContDiff ℝ ∞ H∧tsupport H ⊆ tsupport g∧
      (∀ x,|H x| < ε)∧
      ∀ x,f x=0→ fderiv ℝ H x=g x • fderiv ℝ f x:=by
  let δ:=ε / (G + 1)
  have hden:0 < G + 1:=by linarith
  have hδ:0 < δ:=div_pos hε hden
  have hδG:δ * G < ε:=by
    change ε / (G + 1) * G < ε
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  refine ⟨correction f g δ,ZsB hf hg δ,ZsC f g δ,
    (fun x=>lt_of_le_of_lt (Zsx hδ hG hgb x) hδG),?_⟩
  intro x hx
  exact (zUO (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x) hx δ).fderiv
end zf4
end SR
end
section
open Set
open scoped ContDiff BigOperators
namespace SR
namespace zf4
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι:Type*} [Fintype ι]
lemma ZyA {f g:ι→ E→ ℝ}
    (hf: ∀ i,ContDiff ℝ ∞ (f i)) (hg: ∀ i,ContDiff ℝ ∞ (g i))
    (hgc: ∀ i,HasCompactSupport (g i)) {K:Set E}
    (hz: ∀ i x,x∈ K→ x∈ tsupport (g i)→ f i x=0)
    {ε:ℝ} (hε:0 < ε):
    ∃ H:E→ ℝ,ContDiff ℝ ∞ H∧HasCompactSupport H∧
      tsupport H ⊆ ⋃ i,tsupport (g i)∧(∀ x,|H x| < ε)∧
      ∀ x∈ K,fderiv ℝ H x= ∑ i,g i x • fderiv ℝ (f i) x:=by
  classical
  let e:=ε / ((Fintype.card ι:ℝ) + 1)
  have hden:0 < (Fintype.card ι:ℝ) + 1:=by positivity
  have he:0 < e:=div_pos hε hden
  have hbound (i:ι): ∃ G:ℝ,0≤ G∧ ∀ x,|g i x| ≤ G:=by
    obtain ⟨A,hA⟩:=(hg i).continuous.bounded_above_of_compact_support (hgc i)
    refine ⟨max 0 A,le_max_left _ _,?_⟩
    intro x
    have hx: |g i x| ≤ A:=by simpa only [Real.norm_eq_abs] using hA x
    exact hx.trans (le_max_right _ _)
  choose G hG hb using hbound
  choose H hH hHs hHe hHd using fun i=>ZwY (hf i) (hg i) (hG i) (hb i) he
  let F:E→ ℝ:=fun x=> ∑ i,H i x
  have hFs:tsupport F ⊆ ⋃ i,tsupport (g i):=by
    apply closure_minimal
    · intro x hx
      by_contra hnot
      have hn (i:ι):x ∉ tsupport (H i):=by
        intro hh
        exact hnot (mem_iUnion.mpr ⟨i,hHs i hh⟩)
      have hFx:F x=0:=by
        apply Finset.sum_eq_zero
        intro i _
        exact image_eq_zero_of_notMem_tsupport (hn i)
      exact hx hFx
    · exact isClosed_iUnion_of_finite (fun i=>isClosed_tsupport (g i))
  have hFc:HasCompactSupport F:=
    (isCompact_iUnion fun i=>hgc i).of_isClosed_subset (isClosed_tsupport F) hFs
  refine ⟨F,ContDiff.sum (fun i _=>hH i),hFc,hFs,?_,?_⟩
  · intro x
    have hsum: |F x| ≤ (Fintype.card ι:ℝ) * e:=by
      calc
        |F x| ≤ ∑ i,|H i x| :=Finset.abs_sum_le_sum_abs _ _
        _≤ ∑ _i:ι,e:=Finset.sum_le_sum (fun i _=>(hHe i x).le)
        _=(Fintype.card ι:ℝ) * e:=by simp
    apply lt_of_le_of_lt hsum
    change (Fintype.card ι:ℝ) * (ε / ((Fintype.card ι:ℝ) + 1)) < ε
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  · intro x hx
    change fderiv ℝ (fun y=> ∑ i,H i y) x=_
    rw [fderiv_fun_sum (fun i _=>(hH i).differentiable (by simp) x)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hgi:x∈ tsupport (g i)
    · exact hHd i x (hz i x hx hgi)
    · have hHi:x ∉ tsupport (H i):=fun hh=>hgi (hHs i hh)
      rw [fderiv_of_notMem_tsupport ℝ hHi,image_eq_zero_of_notMem_tsupport hgi,zero_smul]
end zf4
end SR
end
section
open Set
open scoped ContDiff BigOperators
namespace SR
namespace zf4
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι:Type*} [Fintype ι]
lemma ZwK
    {f χ:ι→ E→ ℝ} {T:E→ ℝ} {K:Set E} (v:E)
    (hf: ∀ i,ContDiff ℝ ∞ (f i)) (hχ: ∀ i,ContDiff ℝ ∞ (χ i))
    (hχc: ∀ i,HasCompactSupport (χ i)) (hT:ContDiff ℝ ∞ T)
    (hden: ∀ i x,x∈ tsupport (χ i)→ fderiv ℝ (f i) x v≠ 0)
    (hzero: ∀ i x,x∈ K→ x∈ tsupport (χ i)→ f i x=0)
    (hpartition: ∀ x∈ K,T x≠ 0→ (∑ i,χ i x)=1)
    {ε:ℝ} (hε:0 < ε):
    ∃ H:E→ ℝ,ContDiff ℝ ∞ H∧HasCompactSupport H∧
      tsupport H ⊆ ⋃ i,tsupport (χ i)∧(∀ x,|H x| < ε)∧
      ∀ x∈ K,fderiv ℝ H x v=T x:=by
  let d:ι→ E→ ℝ:=fun i x=>fderiv ℝ (f i) x v
  let g:ι→ E→ ℝ:=fun i x=>(χ i x * T x) / d i x
  have hd (i:ι):ContDiff ℝ ∞ (d i):=
    ((hf i).fderiv_right (by simp)).clm_apply contDiff_const
  have hsupp (i:ι):tsupport (g i) ⊆ tsupport (χ i):=by
    exact (ZgY (fun x=>χ i x * T x) (d i)).trans
      tsupport_mul_subset_left
  have hg (i:ι):ContDiff ℝ ∞ (g i):=by
    apply ZTd ((hχ i).mul hT) (hd i)
    intro x hx
    exact hden i x (tsupport_mul_subset_left hx)
  have hgc (i:ι):HasCompactSupport (g i):=
    ZTc (hχc i |>.mul_right)
  have hcoef (i:ι) (x:E):g i x * d i x=χ i x * T x:=by
    exact ZTb (χ:=fun y=>χ i y * T y) (d:=d i)
      (fun y hy=>hden i y (tsupport_mul_subset_left hy)) x
  obtain ⟨H,hH,hHc,hHs,hHsmall,hHd⟩:=ZyA hf hg hgc
    (fun i x hx hs=>hzero i x hx (hsupp i hs)) hε
  refine ⟨H,hH,hHc,hHs.trans (iUnion_mono hsupp),hHsmall,?_⟩
  intro x hx
  rw [hHd x hx]
  simp only [sum_apply,smul_apply,smul_eq_mul]
  change (∑ i,g i x * d i x)=T x
  simp_rw [hcoef]
  rw [← Finset.sum_mul]
  by_cases hTx:T x=0
  · simp [hTx]
  · rw [hpartition x hx hTx,one_mul]
end zf4
end SR
end
section
open Set Manifold
open scoped ContDiff Topology BigOperators
namespace SR
namespace zf4
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
lemma Zp1 {K O:Set E} {T:E→ ℝ} (v:E)
    (hK:IsCompact K) (hO:IsOpen O) (hKO:K ⊆ O) (hT:ContDiff ℝ ∞ T)
    (hlocal: ∀ p∈ K ∩ tsupport T,∃ U:Set E,IsOpen U∧p∈ U∧
      ∃ f:E→ ℝ,ContDiff ℝ ∞ f∧(∀ x∈ K ∩ U,f x=0)∧
        ∀ x∈ U,fderiv ℝ f x v≠ 0)
    {ε:ℝ} (hε:0 < ε):
    ∃ H:E→ ℝ,ContDiff ℝ ∞ H∧HasCompactSupport H∧tsupport H ⊆ O∧
      (∀ x,|H x| < ε)∧ ∀ x∈ K,fderiv ℝ H x v=T x:=by
  classical
  let I:={p:E // p∈ K ∩ tsupport T}
  have hl (p:I):=hlocal p.val p.property
  choose U hU hpU f hf hzero hden using hl
  let W:I→ Set E:=fun p=>(U p ∩ O) ∩ Metric.ball p.val 1
  have hW (p:I):IsOpen (W p):=((hU p).inter hO).inter Metric.isOpen_ball
  have hpW (p:I):p.val∈ W p:=
    ⟨⟨hpU p,hKO p.property.1⟩,Metric.mem_ball_self zero_lt_one⟩
  have hcover:K ∩ tsupport T ⊆ ⋃ p:I,W p:=by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hpW ⟨x,hx⟩⟩
  have hC:IsCompact (K ∩ tsupport T):=hK.inter_right (isClosed_tsupport T)
  obtain ⟨J,hJ⟩:=hC.elim_finite_subcover W hW hcover
  have hcJ:K ∩ tsupport T ⊆ ⋃ p:J,W p.val:=by
    intro x hx
    obtain ⟨p,hp,hxp⟩:=mem_iUnion₂.mp (hJ hx)
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hxp⟩
  obtain ⟨χ,hχs⟩:=SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ,E))
    hC.isClosed (fun p:J=>W p.val) (fun p=>hW p.val) hcJ
  have hχ (p:J):ContDiff ℝ ∞ (χ p):=(χ p).contMDiff.contDiff
  have hχc (p:J):HasCompactSupport (χ p):=by
    apply (isCompact_closedBall p.val.val 1).of_isClosed_subset (isClosed_tsupport _)
    intro x hx
    exact Metric.mem_closedBall.mpr (Metric.mem_ball.mp (hχs p hx).2).le
  obtain ⟨H,hH,hHc,hHs,hHb,hHd⟩:=ZwK
    (f:=fun p:J=>f p.val) (χ:=fun p:J=>χ p) (K:=K) v
    (fun p=>hf p.val) hχ hχc hT
    (fun p x hx=>hden p.val x (hχs p hx).1.1)
    (fun p x hx hs=>hzero p.val x ⟨hx,(hχs p hs).1.1⟩)
    (fun x hx hTx=>by
      simpa only [finsum_eq_sum_of_fintype] using
        χ.sum_eq_one ⟨hx,subset_tsupport T (Function.mem_support.mpr hTx)⟩) hε
  refine ⟨H,hH,hHc,?_,hHb,hHd⟩
  intro x hx
  obtain ⟨p,hp⟩:=mem_iUnion.mp (hHs hx)
  exact (hχs p hp).1.2
end zf4
end SR
end
section
open Filter Set Metric
open scoped ContDiff Topology
namespace SR
namespace zf4
public def zoe (p:Base) (φ:ContDiffBump p) (B:ℝ) (x:Base):ℝ:=
  B * (x.2 - p.2) * φ x
lemma ZJL (p:Base) (φ:ContDiffBump p) (B:ℝ):
    ContDiff ℝ ∞ (zoe p φ B):=
  (contDiff_const.mul (contDiff_snd.sub contDiff_const)).mul φ.contDiff
lemma ZcI (p:Base) (φ:ContDiffBump p) (B:ℝ):
    tsupport (zoe p φ B) ⊆ closedBall p φ.rOut:=by
  rw [← φ.tsupport_eq]
  exact tsupport_mul_subset_right
lemma ZJJ (p:Base) (φ:ContDiffBump p) (B:ℝ):
    HasCompactSupport (zoe p φ B):=by
  exact φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
    (by rw [φ.tsupport_eq]; exact ZcI p φ B)
lemma ZJK {p x:Base} (φ:ContDiffBump p) (B:ℝ)
    (hx:x∈ ball p φ.rIn):
    fderiv ℝ (zoe p φ B) x (0,1)=B:=by
  have he:zoe p φ B=ᶠ[𝓝 x] (fun y:Base=>B * (y.2 - p.2)):=by
    filter_upwards [φ.eventuallyEq_one_of_mem_ball hx] with y hy
    simp only [zoe,hy,Pi.one_apply,mul_one]
  rw [he.fderiv_eq]
  have hd:HasFDerivAt (fun y:Base=>B * (y.2 - p.2))
      (B • (ContinuousLinearMap.snd ℝ ℝ ℝ)) x:=
    (hasFDerivAt_snd.sub_const p.2).const_mul B
  rw [hd.fderiv]
  simp
lemma ZJI (p:Base) (φ:ContDiffBump p) (B:ℝ) (x:Base):
    |zoe p φ B x| ≤ |B| * φ.rOut:=by
  by_cases hz:φ x=0
  · simp only [zoe,hz,mul_zero,abs_zero]
    exact mul_nonneg (abs_nonneg _) φ.rOut_pos.le
  have hmem:x∈ ball p φ.rOut:=by
    rw [← φ.support_eq]
    exact hz
  have hdist:dist x p < φ.rOut:=hmem
  have hcoord: |x.2 - p.2| ≤ dist x p:=by
    simpa only [dist_eq_norm,Prod.snd_sub,Real.norm_eq_abs] using norm_snd_le (x - p)
  have hφ: |φ x| ≤ 1:=by rw [abs_of_nonneg φ.nonneg]; exact φ.le_one
  calc
    |zoe p φ B x| = |B| * |x.2 - p.2| * |φ x| :=by simp only [zoe,abs_mul]
    _≤ |B| * φ.rOut * 1:=mul_le_mul (mul_le_mul_of_nonneg_left
      (hcoord.trans hdist.le) (abs_nonneg B)) hφ (abs_nonneg _)
        (mul_nonneg (abs_nonneg B) φ.rOut_pos.le)
    _= |B| * φ.rOut:=mul_one _
lemma Zw7 {p:Base} {U:Set Base}
    (hU:IsOpen U) (hpU:p∈ U) (B:ℝ) {ε:ℝ} (hε:0 < ε):
    ∃ H:Base→ ℝ,ContDiff ℝ ∞ H∧HasCompactSupport H∧tsupport H ⊆ U∧
      (∀ x,|H x| < ε)∧ ∃ V:Set Base,IsOpen V∧p∈ V∧V ⊆ U∧
        ∀ x∈ V,fderiv ℝ H x (0,1)=B:=by
  obtain ⟨r,hr,hrU⟩:=Metric.isOpen_iff.mp hU p hpU
  let δ:=min (r / 2) (ε / (|B| + 1))
  have hden:0 < |B| + 1:=by positivity
  have hδ:0 < δ:=lt_min (by positivity) (div_pos hε hden)
  have hδr:δ < r:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let φ:ContDiffBump p:=⟨δ / 2,δ,by positivity,by linarith⟩
  have hball:closedBall p δ ⊆ U:=by
    intro x hx
    exact hrU ((mem_ball).mpr (lt_of_le_of_lt hx hδr))
  have hsmall: |B| * δ < ε:=by
    have hb: |B| * (ε / (|B| + 1)) < ε:=by
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hden).mpr
      nlinarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg B)) hb
  refine ⟨zoe p φ B,ZJL p φ B,
    ZJJ p φ B,(ZcI p φ B).trans hball,
    (fun x=>lt_of_le_of_lt (ZJI p φ B x) hsmall),
    ball p φ.rIn,isOpen_ball,mem_ball_self φ.rIn_pos,?_,?_⟩
  · exact (ball_subset_closedBall.trans (closedBall_subset_closedBall φ.rIn_lt_rOut.le)).trans hball
  · exact fun x hx=>ZJK φ B hx
end zf4
end SR
end
section
open Set
open scoped ContDiff BigOperators
namespace SR
namespace zf4
lemma Zwg {ι:Type*} [Fintype ι]
    (p:ι→ Base) (hp:Function.Injective p) {U:Set Base}
    (hU:IsOpen U) (hpU: ∀ i,p i∈ U) (B:ℝ) {ε:ℝ} (hε:0 < ε):
    ∃ H:Base→ ℝ,ContDiff ℝ ∞ H∧HasCompactSupport H∧tsupport H ⊆ U∧
      (∀ x,|H x| < ε)∧ ∃ V:Set Base,IsOpen V∧(∀ i,p i∈ V)∧V ⊆ U∧
        ∀ x∈ V,fderiv ℝ H x (0,1)=B:=by
  classical
  obtain ⟨W,hW,hdisj⟩:=(Set.finite_range p).t2_separation
  let e:=ε / ((Fintype.card ι:ℝ) + 1)
  have hden:0 < (Fintype.card ι:ℝ) + 1:=by positivity
  have he:0 < e:=div_pos hε hden
  have hlocal (i:ι):=Zw7
    ((hW (p i)).2.inter hU) ⟨(hW (p i)).1,hpU i⟩ B he
  choose H hH hHc hHs hHb V hVo hpV hVU hVD using hlocal
  let F:Base→ ℝ:=fun x=> ∑ i,H i x
  have hFs:tsupport F ⊆ ⋃ i,tsupport (H i):=by
    apply closure_minimal
    · intro x hx
      by_contra hnot
      have hz:F x=0:=by
        apply Finset.sum_eq_zero
        intro i _
        exact image_eq_zero_of_notMem_tsupport (fun hi=>hnot (mem_iUnion.mpr ⟨i,hi⟩))
      exact hx hz
    · exact isClosed_iUnion_of_finite (fun i=>isClosed_tsupport (H i))
  have hFc:HasCompactSupport F:=
    (isCompact_iUnion (fun i=>hHc i)).of_isClosed_subset (isClosed_tsupport F) hFs
  have hFU:tsupport F ⊆ U:=by
    intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hFs hx)
    exact (hHs i hi).2
  refine ⟨F,ContDiff.sum (fun i _=>hH i),hFc,hFU,?_,⋃ i,V i,
    isOpen_iUnion hVo,(fun i=>mem_iUnion.mpr ⟨i,hpV i⟩),?_,?_⟩
  · intro x
    have hsum: |F x| ≤ (Fintype.card ι:ℝ) * e:=by
      calc
        |F x| ≤ ∑ i,|H i x| :=Finset.abs_sum_le_sum_abs _ _
        _≤ ∑ _i:ι,e:=Finset.sum_le_sum (fun i _=>(hHb i x).le)
        _=(Fintype.card ι:ℝ) * e:=by simp
    apply lt_of_le_of_lt hsum
    change (Fintype.card ι:ℝ) * (ε / ((Fintype.card ι:ℝ) + 1)) < ε
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  · intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    exact (hVU i hi).2
  · intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    change fderiv ℝ (fun y=> ∑ j,H j y) x (0,1)=B
    rw [fderiv_fun_sum (fun j _=>(hH j).differentiable (by simp) x),sum_apply]
    rw [Finset.sum_eq_single i]
    · exact hVD i x hi
    · intro j _ hji
      have hxWi:x∈ W (p i):=(hVU i hi).1
      have hd:Disjoint (W (p i)) (W (p j)):=
        hdisj (mem_range_self i) (mem_range_self j) (fun hij=>hji (hp hij).symm)
      have hnot:x ∉ tsupport (H j):=fun hh=>
        (Set.disjoint_left.mp hd) hxWi (hHs j hh).1
      rw [fderiv_of_notMem_tsupport ℝ hnot]
      rfl
    · simp
end zf4
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zf4
lemma Zyh {K O P:Set Base}
    (hK:IsCompact K) (hO:IsOpen O) (hKO:K ⊆ O)
    (hP:P.Finite) (hPK:P ⊆ K)
    (hlocal: ∀ p∈ K \ P,∃ U:Set Base,IsOpen U∧p∈ U∧
      ∃ f:Base→ ℝ,ContDiff ℝ ∞ f∧(∀ x∈ K ∩ U,f x=0)∧
        ∀ x∈ U,fderiv ℝ f x (0,1)≠ 0)
    (B:ℝ) {ε:ℝ} (hε:0 < ε):
    ∃ H:Base→ ℝ,ContDiff ℝ ∞ H∧HasCompactSupport H∧tsupport H ⊆ O∧
      (∀ x,|H x| < ε)∧ ∀ x∈ K,fderiv ℝ H x (0,1)=B:=by
  classical
  let:Fintype P:=hP.fintype
  obtain ⟨H₀,hH₀,hH₀c,hH₀s,hH₀b,V,hV,hPV,_,hH₀d⟩:=
    Zwg (fun p:P=>p.val) Subtype.val_injective hO
      (fun p=>hKO (hPK p.property)) B (half_pos hε)
  let T:Base→ ℝ:=fun x=>B - fderiv ℝ H₀ x (0,1)
  have hT:ContDiff ℝ ∞ T:=
    contDiff_const.sub (((hH₀.fderiv_right (by simp)).clm_apply contDiff_const))
  have hTV (p:Base) (hp:p∈ V):p ∉ tsupport T:=by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [hV.mem_nhds hp] with x hx
    change B - fderiv ℝ H₀ x (0,1)=0
    rw [hH₀d x hx,sub_self]
  have hl (p:Base) (hp:p∈ K ∩ tsupport T):=
    hlocal p ⟨hp.1,fun hpp=>hTV p (hPV ⟨p,hpp⟩) hp.2⟩
  obtain ⟨H₁,hH₁,hH₁c,hH₁s,hH₁b,hH₁d⟩:=
    Zp1 (0,1) hK hO hKO hT hl (half_pos hε)
  refine ⟨fun x=>H₀ x + H₁ x,hH₀.add hH₁,?_,?_,?_,?_⟩
  · exact (hH₀c.union hH₁c).of_isClosed_subset (isClosed_tsupport _) (tsupport_add H₀ H₁)
  · exact (tsupport_add H₀ H₁).trans (union_subset hH₀s hH₁s)
  · intro x
    calc
      |H₀ x + H₁ x| ≤ |H₀ x| + |H₁ x| :=abs_add_le _ _
      _ < ε / 2 + ε / 2:=add_lt_add (hH₀b x) (hH₁b x)
      _=ε:=add_halves ε
  · intro x hx
    rw [fderiv_fun_add (hH₀.differentiable (by simp) x)
      (hH₁.differentiable (by simp) x),add_apply,hH₁d x hx]
    change fderiv ℝ H₀ x (0,1) + (B - fderiv ℝ H₀ x (0,1))=B
    ring
end zf4
end SR
end
section
open Set Metric Filter
open scoped ContDiff Topology
namespace SR
namespace zf4
lemma ZDH {K U:Set Base} {p:Base} {f:Base→ ℝ}
    (hU:IsOpen U) (hp:p∈ U) (hf:ContDiffOn ℝ ∞ f U)
    (hz: ∀ x∈ K ∩ U,f x=0) (hd:fderiv ℝ f p (0,1)≠ 0):
    ∃ W:Set Base,IsOpen W∧p∈ W∧
      ∃ F:Base→ ℝ,ContDiff ℝ ∞ F∧(∀ x∈ K ∩ W,F x=0)∧
        ∀ x∈ W,fderiv ℝ F x (0,1)≠ 0:=by
  obtain ⟨r,hr,hrU⟩:=Metric.isOpen_iff.mp hU p hp
  let φ:ContDiffBump p:=⟨r / 4,r / 2,by positivity,by linarith⟩
  have hs:tsupport φ ⊆ U:=by
    rw [φ.tsupport_eq]
    exact fun x hx=>hrU (lt_of_le_of_lt hx (by change r / 2 < r; linarith))
  let F:Base→ ℝ:=fun x=>φ x * f x
  have hF:ContDiff ℝ ∞ F:=by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx:x∈ tsupport φ
    · exact φ.contDiff.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds (hs hx)))
    · apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change φ y * f y=0
      rw [show φ y=0 from hy,zero_mul]
  have he:F=ᶠ[𝓝 p] f:=by
    filter_upwards [φ.eventuallyEq_one_of_mem_ball (mem_ball_self φ.rIn_pos)] with x hx
    change φ x * f x=f x
    rw [show φ x=1 from hx,one_mul]
  have hFp:fderiv ℝ F p (0,1)≠ 0:=by rw [he.fderiv_eq]; exact hd
  let N:Set Base:={x | fderiv ℝ F x (0,1)≠ 0}
  have hdF:ContDiff ℝ ∞ (fun x=>fderiv ℝ F x (0,1)):=
    (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have hN:IsOpen N:=isOpen_ne.preimage hdF.continuous
  refine ⟨ball p φ.rIn ∩ N,isOpen_ball.inter hN,⟨mem_ball_self φ.rIn_pos,hFp⟩,
    F,hF,?_,fun x hx=>hx.2⟩
  intro x hx
  have hxU:x∈ U:=hrU (lt_trans hx.2.1 (by change r / 4 < r; linarith))
  change φ x * f x=0
  rw [hz x ⟨hx.1,hxU⟩,mul_zero]
lemma ZRs {K O P:Set Base}
    (hK:IsCompact K) (hO:IsOpen O) (hKO:K ⊆ O)
    (hP:P.Finite) (hPK:P ⊆ K)
    (hlocal: ∀ p∈ K \ P,∃ U:Set Base,IsOpen U∧p∈ U∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f U∧(∀ x∈ K ∩ U,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0)
    (B:ℝ) {ε:ℝ} (hε:0 < ε):
    ∃ H:Base→ ℝ,ContDiff ℝ ∞ H∧HasCompactSupport H∧tsupport H ⊆ O∧
      (∀ x,|H x| < ε)∧ ∀ x∈ K,fderiv ℝ H x (0,1)=B:=by
  apply Zyh hK hO hKO hP hPK _ B hε
  intro p hp
  obtain ⟨U,hU,hpU,f,hf,hz,hd⟩:=hlocal p hp
  exact ZDH hU hpU hf hz hd
end zf4
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace zcm
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {ρ:B × ℝ→ ℝ} {U:Set B}
lemma zLC (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1) {b:B} (hb:b∈ U) (θ:ℝ):
    HasDerivAt (zb3 ρ b) (ρ (b,zb3 ρ b θ))⁻¹ θ:=by
  have hi:Differentiable ℝ (zb3 ρ b):=
    (zeT.zjb hU
      (zLN hU hρ hpos hper hmass) hb).differentiable (by simp)
  have hc:=(zn2 hU hρ hb (zb3 ρ b θ)).comp θ (hi θ).hasDerivAt
  have hid:(fun x=>clock ρ b (zb3 ρ b x))=id:=
    funext (zkx hU hρ hper hmass hb)
  change HasDerivAt (fun x=>clock ρ b (zb3 ρ b x)) _ θ at hc
  rw [hid] at hc
  have heq:ρ (b,zb3 ρ b θ) * deriv (zb3 ρ b) θ=1:=
    hc.unique (hasDerivAt_id θ)
  refine (hi θ).hasDerivAt.congr_deriv ?_
  apply mul_left_cancel₀ (hpos b hb (zb3 ρ b θ)).ne'
  rw [mul_inv_cancel₀ (hpos b hb (zb3 ρ b θ)).ne',heq]
lemma Zuo
    (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    {F:B × ℝ→ ℝ} (hF:ContDiffOn ℝ ∞ F (U ×ˢ univ))
    {b:B} (hb:b∈ U) (θ:ℝ):
    deriv (fun t=>zel ρ F (b,t)) θ=0↔
      deriv (fun t=>F (b,t)) (zb3 ρ b θ)=0:=by
  have hf:=(zeT.zjb hU hF hb).differentiable (by simp)
  have hd:=(hf (zb3 ρ b θ)).hasDerivAt.comp θ
    (zLC hU hρ hpos hper hmass hb θ)
  change deriv ((fun t=>F (b,t)) ∘ zb3 ρ b) θ=0↔_
  rw [hd.deriv]
  simp [(hpos b hb (zb3 ρ b θ)).ne']
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Zgu
    (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    {F:B × ℝ→ E} (hF:ContDiffOn ℝ ∞ F (U ×ˢ univ))
    {b:B} (hb:b∈ U) (θ:ℝ)
    (hzero:fderiv ℝ F (b,zb3 ρ b θ) (0,1)=0) (v:B):
    fderiv ℝ (fun x=>zel ρ F (x,θ)) b v=
      fderiv ℝ (fun x=>F (x,zb3 ρ b θ)) b v:=by
  have hInv:ContDiffAt ℝ ∞ (fun z:B × ℝ=>zb3 ρ z.1 z.2) (b,θ):=
    (zLN hU hρ hpos hper hmass).contDiffAt
    ((hU.prod isOpen_univ).mem_nhds ⟨hb,mem_univ θ⟩)
  have hi:DifferentiableAt ℝ (fun x=>zb3 ρ x θ) b:=
    (hInv.comp b (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
  have hF':DifferentiableAt ℝ F (b,zb3 ρ b θ):=
    (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hb,mem_univ _⟩)).differentiableAt (by simp)
  have hd:=hF'.hasFDerivAt.comp b ((hasFDerivAt_id b).prodMk hi.hasFDerivAt)
  have hf:=hF'.hasFDerivAt.comp b (hasFDerivAt_prodMk_left (𝕜:=ℝ) b (zb3 ρ b θ))
  simp only [id_eq] at hd
  change fderiv ℝ (F ∘ fun x=>(x,zb3 ρ x θ)) b v=
    fderiv ℝ (F ∘ fun x=>(x,zb3 ρ b θ)) b v
  rw [hd.fderiv,hf.fderiv]
  change fderiv ℝ F (b,zb3 ρ b θ)
    (v,fderiv ℝ (fun x=>zb3 ρ x θ) b v)=
      fderiv ℝ F (b,zb3 ρ b θ) (v,0)
  rw [show (v,fderiv ℝ (fun x=>zb3 ρ x θ) b v)=
    (v,0) + (fderiv ℝ (fun x=>zb3 ρ x θ) b v) • (0,1) by simp]
  rw [map_add,map_smul,hzero,smul_zero,add_zero]
end zcm
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zax
public def zhp (a A s h t:ℝ):ℝ:=zfF a A s h (2 * Real.pi * t)
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
lemma zya {a A s h:B→ ℝ}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hh:ContDiff ℝ ∞ h):
    ContDiff ℝ ∞ (fun z:B × ℝ=>zhp (a z.1) (A z.1) (s z.1) (h z.1) z.2):=by
  have hb:ContDiff ℝ ∞ (fun z:B × ℝ=>zfE (a z.1) (2 * Real.pi * z.2)):=
    zIh.comp ((ha.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
  exact ((hh.comp contDiff_fst).add
    ((contDiff_const.sub (hs.comp contDiff_fst)).mul hb)).add
      ((hs.comp contDiff_fst).mul ((hA.comp contDiff_fst).mul
        (contDiff_const.mul contDiff_snd).cos))
lemma ZWr {a A s:ℝ} (ha:0 < a) (hA:0 < A)
    (hs:s∈ Icc (0:ℝ) 1) (h t:ℝ):
    deriv (zhp a A s h) t=0↔Real.sin (2 * Real.pi * t)=0:=by
  have hd:=(zLB a A s h (2 * Real.pi * t)).comp t
    ((hasDerivAt_id t).const_mul (2 * Real.pi))
  change deriv ((zfF a A s h) ∘ fun u=>2 * Real.pi * u) t=0↔_
  rw [hd.deriv]
  have hspeed:=(zRH ha hA hs.1 hs.2 (2 * Real.pi * t)).ne'
  simp [hspeed,Real.pi_ne_zero]
lemma ZWD {t:ℝ} (ht:t∈ Ico (0:ℝ) 1):
    Real.sin (2 * Real.pi * t)=0↔t=0 ∨ t=1 / 2:=by
  have hp:0 < 2 * Real.pi:=by positivity
  have hperiod:2 * Real.pi * t∈ Ico (0:ℝ) (2 * Real.pi):=
    ⟨mul_nonneg hp.le ht.1,by nlinarith [ht.2]⟩
  have hzero:=(zVC (a:=1) (θ:=2 * Real.pi * t) one_ne_zero).symm.trans
    (Zkv (a:=1) one_ne_zero hperiod)
  rw [hzero]
  constructor
  · rintro (hz | hz)
    · left; nlinarith
    · right; nlinarith [Real.pi_pos]
  · rintro (rfl | rfl)
    · simp
    · right; ring
variable [FiniteDimensional ℝ B] {ρ:B × ℝ→ ℝ} {U:Set B}
omit [FiniteDimensional ℝ B] in
lemma ZBU (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    {b:B} (hb:b∈ U) {θ:ℝ} (hθ:θ∈ Ico (0:ℝ) 1):
    zcm.zb3 ρ b θ∈ Ico (0:ℝ) 1:=by
  have hm:=zcm.zpQ hU hρ hpos hb
  have hi:=zcm.zkx hU hρ hper hmass hb θ
  have hc1:zcm.clock ρ b 1=1:=hmass b hb
  constructor
  · apply hm.le_iff_le.mp
    simpa only [zcm.zrv,hi] using hθ.1
  · apply hm.lt_iff_lt.mp
    rw [hi,hc1]
    exact hθ.2
lemma zOm
    {a A s h:B→ ℝ}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hh:ContDiff ℝ ∞ h)
    (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    {b:B} (hb:b∈ U) (hab:0 < a b) (hAb:0 < A b)
    (hsb:s b∈ Icc (0:ℝ) 1) {θ:ℝ} (hθ:θ∈ Ico (0:ℝ) 1):
    deriv (fun t=>zcm.zel ρ
      (fun z=>zhp (a z.1) (A z.1) (s z.1) (h z.1) z.2) (b,t)) θ=0↔
      θ=0 ∨ θ=zcm.clock ρ b (1 / 2):=by
  rw [zcm.Zuo hU hρ hpos hper hmass
    (zya ha hA hs hh).contDiffOn hb θ]
  change deriv (zhp (a b) (A b) (s b) (h b)) (zcm.zb3 ρ b θ)=0↔_
  rw [ZWr hab hAb hsb,
    ZWD (ZBU hU hρ hpos hper hmass hb hθ)]
  constructor
  · rintro (hz | hz)
    · left
      have hi:=zcm.zkx hU hρ hper hmass hb θ
      simpa only [hz,zcm.zrv] using hi.symm
    · right
      have hi:=zcm.zkx hU hρ hper hmass hb θ
      simpa only [hz] using hi.symm
  · rintro (rfl | rfl)
    · left
      have hi:=zcm.zsc hU hρ hpos hb 0
      simpa only [zcm.zrv] using hi
    · exact Or.inr (zcm.zsc hU hρ hpos hb (1 / 2))
end zax
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zax
public def zmx (a A s:ℝ):ℝ:=(1 - s) * (2 * Real.arctan a) + s * A
lemma ZWt (a A s h:ℝ):
    zhp a A s h 0=h + zmx a A s:=by
  simpa only [zhp,mul_zero,zmx] using zIk a A s h
lemma ZWs (a A s h:ℝ):
    zhp a A s h (1 / 2)=h - zmx a A s:=by
  have he:2 * Real.pi * (1 / 2:ℝ)=Real.pi:=by ring
  simpa only [zhp,he,zmx] using zIj a A s h
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
lemma zCI {a A s:B→ ℝ}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A) (hs:ContDiff ℝ ∞ s):
    ContDiff ℝ ∞ (fun x=>zmx (a x) (A x) (s x)):=
  ((contDiff_const.sub hs).mul (contDiff_const.mul ha.arctan)).add (hs.mul hA)
lemma Zim {a A s h:B→ ℝ}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hh:ContDiff ℝ ∞ h) (b:B) {t:ℝ}
    (ht:Real.sin (2 * Real.pi * t)=0):
    fderiv ℝ (fun z:B × ℝ=>zhp (a z.1) (A z.1) (s z.1) (h z.1) z.2)
      (b,t) (0,1)=0:=by
  have hd:=(zLB (a b) (A b) (s b) (h b) (2 * Real.pi * t)).comp t
    ((hasDerivAt_id t).const_mul (2 * Real.pi))
  have hf:=zha.zji (zya ha hA hs hh) b t
  have he:=hf.unique hd
  simpa only [ht,neg_zero,zero_mul,zha.zhZ] using he
variable [FiniteDimensional ℝ B] {ρ:B × ℝ→ ℝ} {U:Set B}
lemma ZOK {a A s h:B→ ℝ}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hh:ContDiff ℝ ∞ h)
    (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    {b:B} (hb:b∈ U) (v:B):
    let F:=fun z:B × ℝ=>zhp (a z.1) (A z.1) (s z.1) (h z.1) z.2
    let amp:=fun x=>zmx (a x) (A x) (s x)
    fderiv ℝ (fun x=>zcm.zel ρ F (x,0)) b v=
      fderiv ℝ h b v + fderiv ℝ amp b v∧
    fderiv ℝ (fun x=>zcm.zel ρ F
      (x,zcm.clock ρ b (1 / 2))) b v=
      fderiv ℝ h b v - fderiv ℝ amp b v:=by
  dsimp only
  let F:=fun z:B × ℝ=>zhp (a z.1) (A z.1) (s z.1) (h z.1) z.2
  let amp:=fun x=>zmx (a x) (A x) (s x)
  have hF:ContDiff ℝ ∞ F:=zya ha hA hs hh
  have hamp:ContDiff ℝ ∞ amp:=zCI ha hA hs
  have hi₀:zcm.zb3 ρ b 0=0:=by
    simpa only [zcm.zrv] using
      zcm.zsc hU hρ hpos hb 0
  have hi₁:=zcm.zsc hU hρ hpos hb (1 / 2)
  have hz₀:fderiv ℝ F (b,zcm.zb3 ρ b 0) (0,1)=0:=by
    rw [hi₀]
    exact Zim ha hA hs hh b (by simp)
  have hz₁:fderiv ℝ F
      (b,zcm.zb3 ρ b (zcm.clock ρ b (1 / 2))) (0,1)=0:=by
    rw [hi₁]
    apply Zim ha hA hs hh b
    have he:2 * Real.pi * (1 / 2:ℝ)=Real.pi:=by ring
    rw [he,Real.sin_pi]
  have hd₀:=zcm.Zgu hU hρ hpos hper hmass
    hF.contDiffOn hb 0 hz₀ v
  have hd₁:=zcm.Zgu hU hρ hpos hper hmass
    hF.contDiffOn hb (zcm.clock ρ b (1 / 2)) hz₁ v
  rw [hi₀] at hd₀
  rw [hi₁] at hd₁
  have he₀:(fun x=>F (x,0))=(fun x=>h x + amp x):=
    funext (fun x=>ZWt (a x) (A x) (s x) (h x))
  have he₁:(fun x=>F (x,1 / 2))=(fun x=>h x - amp x):=
    funext (fun x=>ZWs (a x) (A x) (s x) (h x))
  rw [he₀,fderiv_fun_add (hh.differentiable (by simp) b)
    (hamp.differentiable (by simp) b),add_apply] at hd₀
  rw [he₁,fderiv_fun_sub (hh.differentiable (by simp) b)
    (hamp.differentiable (by simp) b),sub_apply] at hd₁
  exact ⟨hd₀,hd₁⟩
end zax
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zax
open zf4
lemma zKX {K O P:Set Base}
    (hK:IsCompact K) (hO:IsOpen O) (hKO:K ⊆ O)
    (hP:P.Finite) (hPK:P ⊆ K)
    (hlocal: ∀ p∈ K \ P,∃ U:Set Base,IsOpen U∧p∈ U∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f U∧(∀ x∈ K ∩ U,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0)
    {a A s:Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (hA:ContDiff ℝ ∞ A) (hs:ContDiff ℝ ∞ s) (T:ℝ)
    {ε:ℝ} (hε:0 < ε):
    ∃ h:Base→ ℝ,ContDiff ℝ ∞ h∧HasCompactSupport h∧tsupport h ⊆ O∧
      (∀ x,|h x| < ε)∧ ∀ x∈ K,
        T < fderiv ℝ (fun y=>h y + zmx (a y) (A y) (s y)) x (0,1)∧
        T < fderiv ℝ (fun y=>h y - zmx (a y) (A y) (s y)) x (0,1):=by
  let amp:=fun y=>zmx (a y) (A y) (s y)
  have hamp:ContDiff ℝ ∞ amp:=zCI ha hA hs
  have hD:Continuous (fun x=>fderiv ℝ amp x (0,1)):=
    ((hamp.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const).continuous
  obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn hD.continuousOn
  obtain ⟨h,hh,hhc,hhs,hhb,hhd⟩:=ZRs
    hK hO hKO hP hPK hlocal (M + T + 1) hε
  refine ⟨h,hh,hhc,hhs,hhb,?_⟩
  intro x hx
  have hb: |fderiv ℝ amp x (0,1)| ≤ M:=hM x hx
  have hlow:=(abs_le.mp hb).1
  have hupp:=(abs_le.mp hb).2
  have hp:=hhd x hx
  have hd₁:=fderiv_fun_add (hh.differentiable (by simp) x)
    (hamp.differentiable (by simp) x)
  have hd₂:=fderiv_fun_sub (hh.differentiable (by simp) x)
    (hamp.differentiable (by simp) x)
  constructor
  · change T < fderiv ℝ (fun y=>h y + amp y) x (0,1)
    rw [hd₁,add_apply,hp]
    linarith
  · change T < fderiv ℝ (fun y=>h y - amp y) x (0,1)
    rw [hd₂,sub_apply,hp]
    linarith
lemma zLW
    {a A s h:Base→ ℝ} {K U:Set Base} {T:ℝ}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hh:ContDiff ℝ ∞ h)
    (hU:IsOpen U) (hKU:K ⊆ U) {ρ:Base × ℝ→ ℝ}
    (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    (hlarge: ∀ x∈ K,
      T < fderiv ℝ (fun y=>h y + zmx (a y) (A y) (s y)) x (0,1)∧
      T < fderiv ℝ (fun y=>h y - zmx (a y) (A y) (s y)) x (0,1)):
    let F:=fun z:Base × ℝ=>zhp (a z.1) (A z.1) (s z.1) (h z.1) z.2
    ∀ x∈ K,
      T < fderiv ℝ (fun y=>zcm.zel ρ F (y,0)) x (0,1)∧
      T < fderiv ℝ (fun y=>zcm.zel ρ F
        (y,zcm.clock ρ x (1 / 2))) x (0,1):=by
  intro F x hx
  obtain ⟨hd₁,hd₂⟩:=ZOK ha hA hs hh hU hρ hpos hper hmass
    (hKU hx) (0,1)
  obtain ⟨h₁,h₂⟩:=hlarge x hx
  rw [fderiv_fun_add (hh.differentiable (by simp) x)
    ((zCI ha hA hs).differentiable (by simp) x),add_apply] at h₁
  rw [fderiv_fun_sub (hh.differentiable (by simp) x)
    ((zCI ha hA hs).differentiable (by simp) x),sub_apply] at h₂
  exact ⟨hd₁.symm ▸ h₁,hd₂.symm ▸ h₂⟩
end zax
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zax
open zf4
public def ziR (ρ:Base × ℝ→ ℝ) (a A s h:Base→ ℝ):Base × ℝ→ ℝ:=
  zcm.zel ρ
    (fun z=>zhp (a z.1) (A z.1) (s z.1) (h z.1) z.2)
lemma zQg (a A s h:ℝ):Function.Periodic (zhp a A s h) 1:=by
  intro t
  simp [zhp,zfF,zfE,mul_add,Real.cos_add_two_pi]
end zax
end SR
end
section
namespace SR
namespace zb2
lemma Zlo {ρ:ℝ→ ℝ} {p:ℝ→ Plane} {c:Plane}
    (hρ:Continuous ρ) (hp:Continuous p)
    (hmass:(∫ t in 0..1,ρ t)=1)
    (hmean:(∫ t in 0..1,ρ t • p t)=c):
    (∫ t in 0..1,ρ t • augment (p t))=augment c:=by
  have hi:IntervalIntegrable (fun t=>ρ t • augment (p t)) MeasureTheory.volume 0 1:=
    (hρ.smul (zvG.comp hp)).intervalIntegrable 0 1
  have hpi:IntervalIntegrable (fun t=>ρ t • p t) MeasureTheory.volume 0 1:=
    (hρ.smul hp).intervalIntegrable 0 1
  have hc (i:Fin 2):(∫ t in 0..1,(ρ t • p t) i)=c i:=by
    have he:=congrArg (fun x:Plane=>x i) hmean
    have hev:(∫ t in 0..1,ρ t • p t) i= ∫ t in 0..1,(ρ t • p t) i:=
      ((ContinuousLinearMap.proj i:Plane→L[ℝ] ℝ).intervalIntegral_comp_comm hpi).symm
    rwa [hev] at he
  ext i
  have hev:(∫ t in 0..1,ρ t • augment (p t)) i=
      ∫ t in 0..1,(ρ t • augment (p t)) i:=
    ((ContinuousLinearMap.proj i:Moments→L[ℝ] ℝ).intervalIntegral_comp_comm hi).symm
  rw [hev]
  fin_cases i
  · simpa [augment] using hmass
  · simpa [augment] using hc 0
  · simpa [augment] using hc 1
end zb2
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zax
private lemma ZHU (a A s h:ℝ):Continuous (zgF a A s h):=by
  have hb:Continuous (fun t:ℝ=>zfE a (2 * Real.pi * t)):=by
    unfold zfE
    fun_prop
  have hg:Continuous (fun t:ℝ=>zfF a A s h (2 * Real.pi * t)):=by
    unfold zfF
    fun_prop
  apply continuous_pi
  intro i
  fin_cases i
  · exact Real.continuous_cos.comp hg
  · exact Real.continuous_sin.comp hg
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
lemma ZfZ {a A s:B→ ℝ} {c:B→ zb2.Plane}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hc:ContDiff ℝ ∞ c)
    {U C K:Set B} (hU:IsOpen U) (hC:IsClosed C) (hCU:C ⊆ U) (hK:IsCompact K)
    (hcollar: ∀ b∈ U,s b=0∧c b= ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2),0])
    (hrest: ∀ b∈ K \ U,
      (0 < a b∧2 * Real.arctan (a b)≤ A b∧s b∈ Icc (0:ℝ) 1∧
        c b= ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2),0]) ∨
      (s b=1∧Real.pi < A b∧c b 0 ^ 2 + c b 1 ^ 2 < 1)):
    ∃ ε:ℝ,0 < ε∧ ∀ h:B→ ℝ,ContDiff ℝ ∞ h→
      (∀ b,|h b| < ε)→ (∀ b∈ U,h b=0)→
      ∃ V:Set B,IsOpen V∧K ⊆ V∧ ∃ ρ:B × ℝ→ ℝ,
        ContDiffOn ℝ ∞ ρ (V ×ˢ univ)∧
        (∀ b∈ V,∀ t,0 < ρ (b,t))∧
        (∀ b,Function.Periodic (fun t=>ρ (b,t)) 1)∧
        (∀ b∈ V,(∫ t in 0..1,ρ (b,t) •
          zb2.augment (zgF (a b) (A b) (s b) (h b) t))=
            zb2.augment (c b))∧
        ∀ b∈ V ∩ C,∀ t,ρ (b,t)=ziB (a b) t:=by
  obtain ⟨W,hW,hKW,ε,hε,hsol⟩:=Zf0 ha hA hs hc (hK.diff hU) hrest
  refine ⟨ε,hε,?_⟩
  intro h hh hsmall hzero
  obtain ⟨σ,hσ,hσpos,hσper,hσmass,hσmean⟩:=hsol h hh hsmall
  apply zb2.Zc4
    (znC ha hA hs hh) hU hC hCU hK (fun z=>ziB (a z.1) z.2)
  · exact (zQh.comp ((ha.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
  · intro b _ t
    exact Zio _ _
  · intro b
    exact Zin (a b)
  · intro b hb
    obtain ⟨hsb,hcb⟩:=hcollar b hb
    simp only [hsb,hzero b hb,hcb]
    exact zSE _ _
  · intro b hb
    refine ⟨W,hW,hKW hb,σ,hσ,hσpos,hσper,?_⟩
    intro x hx
    exact zb2.Zlo (ρ:=fun t=>σ (x,t))
      (p:=fun t=>zgF (a x) (A x) (s x) (h x) t) (c:=c x)
      (zeT.zjb hW hσ hx).continuous (ZHU (a x) (A x) (s x) (h x))
      (hσmass x hx) (hσmean x hx)
end zax
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zax
open RM zf4
public def zmR (ρ:JetBase × ℝ→ ℝ) (a A s h:JetBase→ ℝ):JetBase × ℝ→ ℝ:=
  zcm.zel ρ
    (fun z=>zhp (a z.1) (A z.1) (s z.1) (h z.1) z.2)
lemma zY9 (F:RField 4) (ρ:JetBase × ℝ→ ℝ)
    (a A s:JetBase→ ℝ) (h:Base→ ℝ) (x:Base) (t:ℝ):
    zmR ρ a A s (fun z=>h z.1) (zaZ F x,t)=
      ziR (zcm.zxp ρ (zaZ F))
        (a ∘ zaZ F) (A ∘ zaZ F) (s ∘ zaZ F) h (x,t):=rfl
lemma zT8 {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {K O P:Set Base} {L U C:Set JetBase}
    (hK:IsCompact K) (hL:IsCompact L) (hKL:MapsTo (zaZ F) K L)
    (hO:IsOpen O) (hKO:K ⊆ O)
    (hOU: ∀ j∈ U,j.1 ∉ O)
    (hU:IsOpen U) (hC:IsClosed C) (hCU:C ⊆ U)
    (hP:P.Finite) (hPK:P ⊆ K)
    (hlocal: ∀ p∈ K \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ K ∩ N,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0)
    {a A s:JetBase→ ℝ} {c:JetBase→ zb2.Plane}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hc:ContDiff ℝ ∞ c)
    (hapos: ∀ x∈ K,0 < a (zaZ F x))
    (hcollar: ∀ j∈ U,s j=0∧c j= ![(1 - a j ^ 2 / 2) / (1 + a j ^ 2 / 2),0])
    (hshape: ∀ j∈ L \ U,
      (0 < a j∧2 * Real.arctan (a j)≤ A j∧s j∈ Icc (0:ℝ) 1∧
        c j= ![(1 - a j ^ 2 / 2) / (1 + a j ^ 2 / 2),0]) ∨
      (s j=1∧Real.pi < A j∧c j 0 ^ 2 + c j 1 ^ 2 < 1))
    (T:ℝ) {ε:ℝ} (hε:0 < ε):
    ∃ h:Base→ ℝ,ContDiff ℝ ∞ h∧HasCompactSupport h∧tsupport h ⊆ O∧
      (∀ x,|h x| < ε)∧ ∃ W:Set JetBase,IsOpen W∧L ⊆ W∧
      ∃ ρ:JetBase × ℝ→ ℝ,ContDiffOn ℝ ∞ ρ (W ×ˢ univ)∧
        (∀ j∈ W,∀ t,0 < ρ (j,t))∧
        (∀ j,Function.Periodic (fun t=>ρ (j,t)) 1)∧
        (∀ j∈ W,(∫ t in 0..1,ρ (j,t))=1)∧
        (∀ j∈ W ∩ C,∀ t,ρ (j,t)=ziB (a j) t)∧
        ContDiffOn ℝ ∞ (zmR ρ a A s (fun j=>h j.1)) (W ×ˢ univ)∧
        (∀ j∈ W,Function.Periodic (fun t=>zmR ρ a A s (fun j=>h j.1) (j,t)) 1)∧
        (∀ j∈ W,(∫ t in 0..1,
          ![Real.cos (zmR ρ a A s (fun j=>h j.1) (j,t)),
            Real.sin (zmR ρ a A s (fun j=>h j.1) (j,t))])=c j)∧
        (∀ x∈ K,∀ θ∈ Ico (0:ℝ) 1,
          deriv (fun t=>zmR ρ a A s (fun j=>h j.1) (zaZ F x,t)) θ=0↔
            θ=0 ∨ θ=zcm.clock ρ (zaZ F x) (1 / 2))∧
        ∀ x∈ K,
          T < fderiv ℝ (fun y=>zmR ρ a A s (fun j=>h j.1) (zaZ F y,0)) x (0,1)∧
          T < fderiv ℝ (fun y=>zmR ρ a A s (fun j=>h j.1)
            (zaZ F y,zcm.clock ρ (zaZ F x) (1 / 2))) x (0,1):=by
  have hσ:=zjU hF
  have haσ:=ha.comp hσ
  have hAσ:=hA.comp hσ
  have hsσ:=hs.comp hσ
  obtain ⟨δ,hδ,hdensity⟩:=ZfZ ha hA hs hc hU hC hCU hL hcollar hshape
  obtain ⟨h,hh,hhc,hhs,hhb,hlarge⟩:=zKX
    hK hO hKO hP hPK hlocal haσ hAσ hsσ T (lt_min hε hδ)
  let H:JetBase→ ℝ:=fun j=>h j.1
  have hH:ContDiff ℝ ∞ H:=hh.comp contDiff_fst
  have hHδ: ∀ j,|H j| < δ:=fun j=>lt_of_lt_of_le (hhb j.1) (min_le_right _ _)
  have hHz: ∀ j∈ U,H j=0:=by
    intro j hj
    by_contra hn
    exact hOU j hj (hhs (subset_tsupport h (Function.mem_support.mpr hn)))
  obtain ⟨W,hW,hLW,ρ,hρ,hpos,hper,hmom,hfixed⟩:=hdensity H hH hHδ hHz
  have hboth (j:JetBase) (hj:j∈ W):=zb2.zMc
    (zeT.zjb hW hρ hj).continuous
    ((znC ha hA hs hH).continuous.comp
      (continuous_const.prodMk continuous_id)) (hmom j hj)
  have hmass: ∀ j∈ W,(∫ t in 0..1,ρ (j,t))=1:=fun j hj=>(hboth j hj).1
  have hα:=zcm.zGq hW hρ hpos
    (fun j _=>hper j) hmass (zya ha hA hs hH).contDiffOn
  let Wσ:=(zaZ F) ⁻¹' W
  have hWσ:IsOpen Wσ:=hW.preimage hσ.continuous
  have hKWσ:K ⊆ Wσ:=fun x hx=>hLW (hKL hx)
  let ρσ:=zcm.zxp ρ (zaZ F)
  have hρσ:ContDiffOn ℝ ∞ ρσ (Wσ ×ˢ univ):=
    zcm.ZMe hρ hσ.contDiffOn (fun _ hx=>hx)
  have hposσ: ∀ x∈ Wσ,∀ t,0 < ρσ (x,t):=fun x hx t=>hpos _ hx t
  have hperσ: ∀ x∈ Wσ,Function.Periodic (fun t=>ρσ (x,t)) 1:=
    fun x _=>hper (zaZ F x)
  have hmassσ: ∀ x∈ Wσ,(∫ t in 0..1,ρσ (x,t))=1:=fun x hx=>hmass _ hx
  refine ⟨h,hh,hhc,hhs,(fun x=>lt_of_lt_of_le (hhb x) (min_le_left _ _)),
    W,hW,hLW,ρ,hρ,hpos,hper,hmass,hfixed,hα,?_,?_,?_,?_⟩
  · exact fun j hj=>zcm.zOl hW hρ hpos
      (fun j _=>hper j) hmass (fun j _=>zQg (a j) (A j) (s j) (H j)) hj
  · intro j hj
    exact (zcm.zOk hW hρ hpos (fun j _=>hper j) hmass
      (znC ha hA hs hH).contDiffOn hj).trans (hboth j hj).2
  · intro x hx θ hθ
    have hnotU:zaZ F x ∉ U:=fun hj=>hOU _ hj (hKO hx)
    have hAb:0 < A (zaZ F x):=by
      rcases hshape _ ⟨hKL hx,hnotU⟩ with hbase | hinterior
      · exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.arctan_pos.mpr hbase.1)) hbase.2.1
      · exact Real.pi_pos.trans hinterior.2.1
    have hsb:s (zaZ F x)∈ Icc (0:ℝ) 1:=by
      rcases hshape _ ⟨hKL hx,hnotU⟩ with hbase | hinterior
      · exact hbase.2.2.1
      · rw [hinterior.1]; exact ⟨zero_le_one,le_rfl⟩
    simpa only [zY9,ρσ,ziR,zcm.zSA] using zOm
      haσ hAσ hsσ hh hWσ hρσ hposσ hperσ hmassσ (hKWσ hx) (hapos x hx) hAb hsb hθ
  · simpa only [zY9,ρσ,ziR,zcm.zSA] using zLW
      haσ hAσ hsσ hh hWσ hKWσ hρσ hposσ hperσ hmassσ hlarge
end zax
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zax
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma ZPY {C L U:Set E} (hC:IsCompact C)
    (hU:IsOpen U) (hCU:C ⊆ U)
    {β:E→ ℝ} {c:E→ zb2.Plane}
    (hβ:ContDiffOn ℝ ∞ β U)
    (hβpos: ∀ x∈ (L \ C) ∩ U,0 < β x)
    (hcal: ∀ x∈ U,c x= ![(1 - β x ^ 2 / 2) / (1 + β x ^ 2 / 2),0])
    (hinterior: ∀ x∈ L \ C,c x 0 ^ 2 + c x 1 ^ 2 < 1):
    ∃ W:Set E,IsOpen W∧C ⊆ W∧W ⊆ U∧
      ∃ b s:E→ ℝ,ContDiff ℝ ∞ b∧ContDiff ℝ ∞ s∧
        (∀ x,s x∈ Icc (0:ℝ) 1)∧
        (∀ x∈ L \ W,0 < b x)∧
        (∀ x∈ W,b x=β x∧s x=0∧
          c x= ![(1 - b x ^ 2 / 2) / (1 + b x ^ 2 / 2),0])∧
        (∀ x∈ L \ W,
          (0 < b x∧2 * Real.arctan (b x)≤ Real.pi + 1∧
            s x∈ Icc (0:ℝ) 1∧
            c x= ![(1 - b x ^ 2 / 2) / (1 + b x ^ 2 / 2),0]) ∨
          (s x=1∧Real.pi < Real.pi + 1∧c x 0 ^ 2 + c x 1 ^ 2 < 1)):=by
  obtain ⟨W,hW,hCW,hWU,φ,χ,hφ,hχ,_,_,hφr,hχr,
    hχs,hφs,hφone,hχone⟩:=zE3 hC hU hCU
  let b:E→ ℝ:=fun x=>χ x * β x + (1 - χ x)
  let s:E→ ℝ:=fun x=>1 - φ x
  have hb:ContDiff ℝ ∞ b:=
    (ZgQ hU hχ hβ hχs).add (contDiff_const.sub hχ)
  have hs:ContDiff ℝ ∞ s:=contDiff_const.sub hφ
  have hsr (x:E):s x∈ Icc (0:ℝ) 1:=by
    obtain ⟨hl,hu⟩:=hφr x
    exact ⟨by dsimp [s]; linarith,by dsimp [s]; linarith⟩
  have hnc (x:E) (hx:x∈ L \ W):x∈ L \ C:=
    ⟨hx.1,fun hc=>hx.2 (hCW hc)⟩
  have hbp (x:E) (hx:x∈ L \ W):0 < b x:=by
    obtain ⟨hl,hu⟩:=hχr x
    by_cases hz:χ x=0
    · simp [b,hz]
    · have hxp:x∈ U:=hχs (subset_tsupport χ (Function.mem_support.mpr hz))
      have hp:=hβpos x ⟨hnc x hx,hxp⟩
      have hχp:0 < χ x:=lt_of_le_of_ne hl (Ne.symm hz)
      dsimp [b]
      exact add_pos_of_pos_of_nonneg (mul_pos hχp hp) (sub_nonneg.mpr hu)
  have hwb (x:E) (hx:x∈ W):b x=β x:=by
    have hφnz:φ x≠ 0:=by rw [hφone x hx]; norm_num
    have hχx:=hχone x (subset_tsupport φ (Function.mem_support.mpr hφnz))
    simp [b,hχx]
  refine ⟨W,hW,hCW,hWU,b,s,hb,hs,hsr,hbp,?_,?_⟩
  · intro x hx
    exact ⟨hwb x hx,by simp [s,hφone x hx],by rw [hwb x hx]; exact hcal x (hWU hx)⟩
  · intro x hx
    by_cases hfull:s x=1
    · exact Or.inr ⟨hfull,by linarith,hinterior x (hnc x hx)⟩
    · have hφnz:φ x≠ 0:=by intro hz; exact hfull (by simp [s,hz])
      have hxs:=subset_tsupport φ (Function.mem_support.mpr hφnz)
      have hbx:b x=β x:=by simp [b,hχone x hxs]
      refine Or.inl ⟨hbp x hx,?_,hsr x,?_⟩
      · linarith [Real.arctan_lt_pi_div_two (b x)]
      · rw [hbx]
        exact hcal x (hφs hxs)
end zax
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zax
lemma Zmd {R v a:ℝ} (hR:0 < R) (hv:0 < v)
    (hquad:R ^ 2=v ^ 2 + a ^ 2):
    (1 - amplitude R v a ^ 2 / 2) / (1 + amplitude R v a ^ 2 / 2)=v / R:=by
  rw [← zAh]
  exact zCO hR hv hquad
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma zIy {C L U Ω:Set E}
    (hC:IsCompact C) (hL:IsCompact L) (hCL:C ⊆ L)
    (hU:IsOpen U) (hΩ:IsOpen Ω) (hCU:C ⊆ U) (hUΩ:U ⊆ Ω) (hLΩ:L ⊆ Ω)
    {R u v a:E→ ℝ} (hR:ContDiffOn ℝ ∞ R Ω)
    (hu:ContDiffOn ℝ ∞ u Ω) (hv:ContDiffOn ℝ ∞ v Ω)
    (ha:ContDiffOn ℝ ∞ a Ω)
    (hRp: ∀ x∈ Ω,0 < R x)
    (hquad: ∀ x∈ Ω,R x ^ 2=u x ^ 2 + v x ^ 2 + a x ^ 2)
    (hup: ∀ x∈ U,0 < u x) (hvz: ∀ x∈ U,v x=0)
    (hap: ∀ x∈ L \ C,0 < a x):
    ∃ c:E→ zb2.Plane,ContDiff ℝ ∞ c∧
      ∃ V:Set E,IsOpen V∧L ⊆ V∧V ⊆ Ω∧
      (∀ x∈ V,c x= ![u x / R x,v x / R x])∧
      ∃ W:Set E,IsOpen W∧C ⊆ W∧W ⊆ U∧
        ∃ b s:E→ ℝ,ContDiff ℝ ∞ b∧ContDiff ℝ ∞ s∧
          (∀ x,s x∈ Icc (0:ℝ) 1)∧
          (∀ x∈ L \ W,0 < b x)∧
          (∀ x∈ W,b x=amplitude (R x) (u x) (a x)∧s x=0∧
            c x= ![(1 - b x ^ 2 / 2) / (1 + b x ^ 2 / 2),0])∧
          (∀ x∈ L \ W,
            (0 < b x∧2 * Real.arctan (b x)≤ Real.pi + 1∧
              s x∈ Icc (0:ℝ) 1∧
              c x= ![(1 - b x ^ 2 / 2) / (1 + b x ^ 2 / 2),0]) ∨
            (s x=1∧Real.pi < Real.pi + 1∧c x 0 ^ 2 + c x 1 ^ 2 < 1)):=by
  let target:E→ zb2.Plane:=fun x=> ![u x / R x,v x / R x]
  have htarget:ContDiffOn ℝ ∞ target Ω:=by
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · exact hu.div hR (fun x hx=>(hRp x hx).ne')
    · exact hv.div hR (fun x hx=>(hRp x hx).ne')
  obtain ⟨V,hV,hLV,hVΩ,c,hc,hct⟩:=zfT hL hΩ hLΩ htarget
  let U':=U ∩ V
  have hU':IsOpen U':=hU.inter hV
  have hCU':C ⊆ U':=fun x hx=>⟨hCU hx,hLV (hCL hx)⟩
  have hβ:ContDiffOn ℝ ∞ (fun x=>amplitude (R x) (u x) (a x)) U':=by
    exact (contDiffOn_const.mul (ha.mono (inter_subset_left.trans hUΩ))).div
      ((hR.add hu).mono (inter_subset_left.trans hUΩ))
      (fun x hx=>(add_pos (hRp x (hUΩ hx.1)) (hup x hx.1)).ne')
  have hβp: ∀ x∈ (L \ C) ∩ U',0 < amplitude (R x) (u x) (a x):=by
    intro x hx
    exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hap x hx.1))
      (add_pos (hRp x (hUΩ hx.2.1)) (hup x hx.2.1))
  have hcal: ∀ x∈ U',c x=
      ![(1 - amplitude (R x) (u x) (a x) ^ 2 / 2) /
        (1 + amplitude (R x) (u x) (a x) ^ 2 / 2),0]:=by
    intro x hx
    rw [hct hx.2]
    have hq:R x ^ 2=u x ^ 2 + a x ^ 2:=by
      simpa [hvz x hx.1] using hquad x (hUΩ hx.1)
    rw [Zmd (hRp x (hUΩ hx.1)) (hup x hx.1) hq]
    simp [target,hvz x hx.1]
  have hi: ∀ x∈ L \ C,c x 0 ^ 2 + c x 1 ^ 2 < 1:=by
    intro x hx
    rw [hct (hLV hx.1)]
    change (u x / R x) ^ 2 + (v x / R x) ^ 2 < 1
    have hr:=hRp x (hLΩ hx.1)
    have hq:=hquad x (hLΩ hx.1)
    have ha':=hap x hx
    rw [div_pow,div_pow,← add_div,div_lt_one (sq_pos_of_pos hr)]
    nlinarith [sq_pos_of_pos ha']
  obtain ⟨W,hW,hCW,hWU',b,s,hb,hs,hsr,hbp,hw,hshape⟩:=
    ZPY hC hU' hCU' hβ hβp hcal hi
  exact ⟨c,hc,V,hV,hLV,hVΩ,hct,W,hW,hCW,
    hWU'.trans inter_subset_left,b,s,hb,hs,hsr,hbp,hw,hshape⟩
end zax
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace VF
open NF RM zf4
lemma zOK {e₁ e₂ v:Vec} {R:ℝ} (hR:R≠ 0)
    (hr:zjx e₁ e₂ (za9 e₁ e₂ v)=v):
    R • zjx e₁ e₂ ![(v ⬝ᵥ e₁) / R,(v ⬝ᵥ e₂) / R]=v:=by
  calc
    _=zjx e₁ e₂ (za9 e₁ e₂ v):=by
      ext i
      simp only [zuM,za9,Matrix.cons_val_zero,Matrix.cons_val_one,
        Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      field_simp
    _=v:=hr
end VF
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace SV
open RM JP zaE zbh
lemma zQY {Ω:TopologicalSpace.Opens zax.JetBase}
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {p:JP.Base}
    (hp:zax.zaZ F (zac p)∈ Ω):
    lowJet (F ∘ zac) p∈ zg1 Ω:=by
  change decode (lowJet (F ∘ zac) p)∈ Ω
  rwa [zkB hF]
end SV
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace SV
open RM JP zaE zbh
open VF NF zf4
lemma zjV (i:Fin 5):
    ContDiff ℝ ∞ (fun j:zax.JetBase=>j.2 i):=
  (ContinuousLinearMap.proj i:zeL→L[ℝ] Vec).contDiff.comp contDiff_snd
lemma zwO {Ω:Set zax.JetBase}
    (hD: ∀ j∈ Ω,gramDet (j.2 1) (j.2 4)≠ 0):
    ContDiffOn ℝ ∞ zdj Ω:=by
  intro j hj
  exact (zgI (zjV 1).contDiffAt
    (zjV 4).contDiffAt (zjV 0).contDiffAt (hD j hj)).contDiffWithinAt
end SV
end SR
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR
namespace SV
open SM RM VF NF zai
public def zo3 (j:zbo):Vec:=zaQ (j.2 0) (j.2 1) (j.2 4)
public def zsf (n:Base→ Vec) (j:zbo):Vec:=
  normalize (zz5 n j)
private lemma zEJ (a b:Fin 5):
    ContDiff ℝ ∞ (fun j:zbo=>j.2 a ⬝ᵥ j.2 b):=by
  unfold dotProduct
  apply ContDiff.sum
  intro k _
  exact ((contDiff_apply ℝ ℝ k).comp (zjV a)).mul
    ((contDiff_apply ℝ ℝ k).comp (zjV b))
lemma zLU:ContDiff ℝ ∞ zqn:=by
  exact ((zEJ 0 0).mul
    (zEJ 1 1)).sub
      ((zEJ 0 1).pow 2)
lemma ZCm {j:zbo}
    (hj:zqn j≠ 0):ContDiffAt ℝ ∞ zn4 j:=by
  have hd (a b:Fin 5):ContDiffAt ℝ ∞ (fun z:zbo=>z.2 a ⬝ᵥ z.2 b) j:=
    (zEJ a b).contDiffAt
  exact (((hd 1 1).mul (hd 0 4)).sub ((hd 0 1).mul (hd 1 4))).div
      zLU.contDiffAt hj |>.prodMk
    ((((hd 0 0).mul (hd 1 4)).sub ((hd 0 1).mul (hd 0 4))).div
      zLU.contDiffAt hj)
lemma ZCB {j:zbo} (hj:zqn j≠ 0):
    ContDiffAt ℝ ∞ zo3 j:=
  zgI (zjV 0).contDiffAt (zjV 1).contDiffAt
    (zjV 4).contDiffAt hj
lemma zZf {n:Base→ Vec} {j:zbo}
    (hn:ContDiffAt ℝ ∞ n j.1) (hj:zqn j≠ 0):
    ContDiffAt ℝ ∞ (zz5 n) j:=
  zgI (zjV 0).contDiffAt (zjV 1).contDiffAt
    (hn.comp j contDiffAt_fst) hj
lemma ZCy {n:Base→ Vec} {j:zbo}
    (hn:ContDiffAt ℝ ∞ n j.1) (hj:zqn j≠ 0)
    (hproj:zz5 n j≠ 0):
    ContDiffAt ℝ ∞ (zsf n) j:=
  zoa (zZf hn hj) hproj
lemma ZCn (j:zbo):
    j.2 4=(zn4 j).1 • j.2 0 +
      (zn4 j).2 • j.2 1 + zo3 j:=by
  unfold zn4 zo3 zaQ zqn
  abel
lemma Zd4 {X Y n:Vec} (hX:X ⬝ᵥ n=0) (hY:Y ⬝ᵥ n=0):
    zaQ X Y n=n:=by
  simp [zaQ,hX,hY]
lemma ZCx {F n:Base→ Vec} {p:Base}
    (hX:zaa dx F p ⬝ᵥ n p=0) (hY:zaa dy F p ⬝ᵥ n p=0)
    (hn:n p ⬝ᵥ n p=1):zsf n (zax.zaZ F p)=n p:=by
  change normalize (zaQ (zaa dx F p) (zaa dy F p) (n p))=n p
  rw [Zd4 hX hY,zFa hn]
lemma ZCl {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p:Base):zn4 (zax.zaZ F p)=
      zgq (zcB F p,fderiv ℝ (zcB F) p) 2:=by
  rw [zYB hF p]
  rfl
end SV
end SR
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR
namespace SV
open SM RM VF NF zai
lemma Zc7 {U:Set Base} (hU:IsOpen U) {n:Base→ Vec}
    (hn:ContDiffOn ℝ ∞ n U):IsOpen (zpd U n):=by
  rw [isOpen_iff_mem_nhds]
  intro j hj
  have hp:=hn.contDiffAt (hU.mem_nhds hj.1)
  have hu:=(hU.preimage continuous_fst).mem_nhds hj.1
  have hD:=zLU.continuous.continuousAt.eventually_ne hj.2.1
  have hmu:=(ZCm hj.2.1).fst.continuousAt.eventually
    (gt_mem_nhds hj.2.2.1)
  have hproj:=(zZf hp hj.2.1).continuousAt.eventually_ne hj.2.2.2
  filter_upwards [hu,hD,hmu,hproj] with k hk hd hm hp
  exact ⟨hk,hd,hm,hp⟩
lemma zNE {U:Set Base} {n:Base→ Vec}
    {j:zbo} (hj:j∈ zpd U n):
    gramDet (j.2 0) (j.2 1)≠ 0∧(zn4 j).1 < 0∧
      j.2 0 ⬝ᵥ zo3 j=0∧j.2 1 ⬝ᵥ zo3 j=0∧
      j.2 4=(zn4 j).1 • j.2 0 +
        (zn4 j).2 • j.2 1 + zo3 j∧
      j.2 0 ⬝ᵥ zsf n j=0∧j.2 1 ⬝ᵥ zsf n j=0∧
      zsf n j ⬝ᵥ zsf n j=1:=by
  have hB:=zgb (j.2 0) (j.2 1) (j.2 4) hj.2.1
  have hN:=zgb (j.2 0) (j.2 1) (n j.1) hj.2.1
  exact ⟨hj.2.1,hj.2.2.1,hB.1,hB.2,ZCn j,
    zjR hN.1,zjR hN.2,zo8 hj.2.2.2⟩
lemma zQZ {F n:Base→ Vec}
    (hF:ContDiff ℝ ∞ F) {U:Set Base} {p:Base} (hp:p∈ U)
    (hI:Function.Injective (fderiv ℝ F p))
    (hN:zaa dx F p ⬝ᵥ n p=0∧zaa dy F p ⬝ᵥ n p=0∧
      n p ⬝ᵥ n p=1)
    (hHess:0 < zcp (zcB F) Prod.fst p dy dy):
    zax.zaZ F p∈ zpd U n:=by
  have hmu:(zn4 (zax.zaZ F p)).1 < 0:=by
    rw [ZCl hF]
    rw [zJR] at hHess
    exact neg_pos.mp hHess
  have hpN:zz5 n (zax.zaZ F p)=n p:=by
    exact Zd4 hN.1 hN.2.1
  refine ⟨hp,zfX _ hI,hmu,?_⟩
  rw [hpN]
  intro hz
  have hh:=hN.2.2
  rw [hz] at hh
  norm_num at hh
end SV
end SR
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR
namespace SV
open SM RM VF NF zai
lemma zlr {U:Set Base} {n:Base→ Vec}
    {j:zbo} (hj:j∈ zpd U n):
    gramDet (j.2 1) (j.2 4)≠ 0:=by
  obtain ⟨hD,hmu,hXB,hYB,hC,_,_,_⟩:=zNE hj
  exact (zHG hD hmu.ne hXB hYB hC).ne'
lemma zKW {F n:Base→ Vec}
    (hF:ContDiff ℝ ∞ F) {U C₀:Set Base} (hU:IsOpen U)
    (hn:ContDiffOn ℝ ∞ n U) (hC₀:IsCompact C₀) (hCU:C₀ ⊆ U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ F p))
    (hN: ∀ p∈ U,zaa dx F p ⬝ᵥ n p=0∧zaa dy F p ⬝ᵥ n p=0∧
      n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zcp (zcB F) Prod.fst p dy dy)
    (hboundary: ∀ p∈ C₀,zaf F dy dy p≠ 0∧
      normalize (zaf F dy dy p)≠ -n p):
    ∃ W:Set zbo,IsOpen W∧zax.zaZ F '' C₀ ⊆ W∧
      W ⊆ zpd U n∧
      ∃ e₁ e₂:zbo→ Vec,
        ContDiffOn ℝ ∞ e₁ (zpd U n)∧
        ContDiffOn ℝ ∞ e₂ (zpd U n)∧
        (∀ j∈ zpd U n,
          e₁ j ⬝ᵥ e₁ j=1∧e₂ j ⬝ᵥ e₂ j=1∧e₁ j ⬝ᵥ e₂ j=0∧
          j.2 1 ⬝ᵥ e₁ j=0∧j.2 4 ⬝ᵥ e₁ j=0∧
          j.2 1 ⬝ᵥ e₂ j=0∧j.2 4 ⬝ᵥ e₂ j=0)∧
        (∀ j∈ W,zdj j≠ 0∧e₁ j=normalize (zdj j)):=by
  let Ω:=zpd U n
  have hΩ:IsOpen Ω:=Zc7 hU hn
  have hmem (p:Base) (hp:p∈ U):zax.zaZ F p∈ Ω:=
    zQZ hF hp (hI p hp) (hN p hp) (hHess p hp)
  have hK:IsCompact (zax.zaZ F '' C₀):=
    hC₀.image (zax.zjU hF).continuous
  have hKΩ:zax.zaZ F '' C₀ ⊆ Ω:=by
    rintro _ ⟨p,hp,rfl⟩
    exact hmem p (hCU hp)
  have hBn:ContDiffOn ℝ ∞ zo3 Ω:=
    fun j hj=>(ZCB hj.2.1).contDiffWithinAt
  have hNn:ContDiffOn ℝ ∞ (zsf n) Ω:=by
    intro j hj
    exact (ZCy (hn.contDiffAt (hU.mem_nhds hj.1)) hj.2.1 hj.2.2.2).contDiffWithinAt
  have hb: ∀ j∈ zax.zaZ F '' C₀,
      zo3 j≠ 0∧normalize (zo3 j)≠ -zsf n j:=by
    rintro _ ⟨p,hp,rfl⟩
    have he:zo3 (zax.zaZ F p)=zaf F dy dy p:=rfl
    rw [he,ZCx (hN p (hCU hp)).1 (hN p (hCU hp)).2.1 (hN p (hCU hp)).2.2]
    exact hboundary p hp
  obtain ⟨W,hW,hKW,hWΩ,e₁,e₂,he₁,he₂,hframe,hfirst⟩:=ZwL
    hK hΩ hKΩ (zjV 0).contDiffOn (zjV 1).contDiffOn
    (zjV 4).contDiffOn hBn hNn
    (fun j hj=>zNE hj) hb
  refine ⟨W,hW,hKW,hWΩ,e₁,e₂,he₁,he₂,hframe,?_⟩
  intro j hj
  have he:e₁ j=normalize (zdj j):=hfirst j hj
  refine ⟨?_,he⟩
  intro hz
  have hu:=(hframe j (hWΩ hj)).1
  rw [he,hz] at hu
  norm_num [VF.normalize] at hu
end SV
end SR
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR
namespace SV
open SM RM VF NF zai
lemma zPg {U:Set Base} (hU:IsOpen U) {n:Base→ Vec}
    (hn:ContDiffOn ℝ ∞ n U) {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a):
    IsOpen (zkZ U n a):=by
  have hΩ:=Zc7 hU hn
  rw [isOpen_iff_mem_nhds]
  intro j hj
  have hjΩ:=hj.1
  have hv:ContDiffAt ℝ ∞ zdj j:=
    zgI (zjV 1).contDiffAt (zjV 4).contDiffAt
      (zjV 0).contDiffAt (zlr hjΩ)
  have hamp:ContinuousAt (fun j:zbo=>a j.1) j:=
    (ha.continuous.comp continuous_fst).continuousAt
  rcases hj.2 with hv0 | ha0
  · filter_upwards [hΩ.mem_nhds hjΩ,hv.continuousAt.eventually_ne hv0] with k hk hvk
    exact ⟨hk,Or.inl hvk⟩
  · filter_upwards [hΩ.mem_nhds hjΩ,hamp.eventually_ne ha0] with k hk hak
    exact ⟨hk,Or.inr hak⟩
lemma zHX {F n:Base→ Vec}
    (hF:ContDiff ℝ ∞ F) {a:Base→ ℝ} {U:Set Base} {p:Base} (hp:p∈ U)
    (hI:Function.Injective (fderiv ℝ F p))
    (hN:zaa dx F p ⬝ᵥ n p=0∧zaa dy F p ⬝ᵥ n p=0∧
      n p ⬝ᵥ n p=1)
    (hHess:0 < zcp (zcB F) Prod.fst p dy dy)
    (hboundary:a p=0→ zaf F dy dy p≠ 0):
    zax.zaZ F p∈ zkZ U n a:=by
  have hj:=zQZ hF hp hI hN hHess
  refine ⟨hj,?_⟩
  by_cases ha:a p=0
  · left
    have hg:=zlr hj
    have hgeom:=zNE hj
    have hb:=hboundary ha
    have hproj:=zNO hgeom.1 hgeom.2.1.ne hgeom.2.2.1 hgeom.2.2.2.1
      hgeom.2.2.2.2.1 hgeom.2.2.1 hgeom.2.2.2.1 hb
    have he:=zNP hg hgeom.2.2.2.2.1
    intro hv
    apply hproj
    rw [he]
    change -((zn4 (zax.zaZ F p)).1) •
      zdj (zax.zaZ F p)=0
    rw [hv,smul_zero]
  · exact Or.inr ha
end SV
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace za2
open NF VF RM
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Zow {Q X Y C e₁ e₂:E→ Vec} {R:E→ ℝ}
    {U K:Set E} (hU:IsOpen U) (hK:IsCompact K) (hKU:K ⊆ U)
    (hQ:ContDiffOn ℝ ∞ Q U) (hX:ContDiffOn ℝ ∞ X U)
    (hY:ContDiffOn ℝ ∞ Y U) (hC:ContDiffOn ℝ ∞ C U)
    (hR:ContDiffOn ℝ ∞ R U) (h₁:ContDiffOn ℝ ∞ e₁ U) (h₂:ContDiffOn ℝ ∞ e₂ U)
    (hD: ∀ x∈ U,gramDet (Y x) (C x)≠ 0)
    (hframe: ∀ x∈ U,e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (hRpos: ∀ x∈ U,0 < R x) (d:E):
    ∃ sLo sHi D:ℝ,0 < sLo∧0 < sHi∧0≤ D∧
      ∀ H:ℝ,0≤ H→ ∃ Λ:ℝ,0 < Λ∧
      ∀ V:Set E,IsOpen V→ K ⊆ V→ V ⊆ U→
      ∀ α:E × ℝ→ ℝ,ContDiffOn ℝ ∞ α (V ×ˢ univ)→
      ∀ x∈ K,∀ t:ℝ,
      let J:=zld Q X Y C R e₁ e₂ α d (x,t)
      J∈ zcG∧
      sLo≤ zbE J 0∧zbE J 0≤ sHi∧
      |zbE J 1| ≤ D∧
      (Λ < fderiv ℝ α (x,t) (d,0)→ H+2 < |zbE J 2|):=by
  obtain ⟨sLo,sHi,D,hsLo,hsHi,hD0,hbounds⟩:=zSI
    hU hK hKU hQ hX hY hC hR h₁ h₂ hD hframe hRpos d
  refine ⟨sLo,sHi,D,hsLo,hsHi,hD0,?_⟩
  intro H hH
  obtain ⟨Λ,hΛ,hprofile⟩:=hbounds H hH
  refine ⟨Λ,hΛ,?_⟩
  intro V hV hKV _ α hα x hx t
  have hxU:=hKU hx
  have hαat:DifferentiableAt ℝ α (x,t):=
    (hα.contDiffAt ((hV.prod isOpen_univ).mem_nhds
      (show (x,t)∈ V ×ˢ univ from ⟨hKV hx,mem_univ t⟩))).differentiableAt (by simp)
  have hαslice:DifferentiableAt ℝ (fun y=>α (y,t)) x:=
    hαat.comp x (differentiableAt_id.prodMk (differentiableAt_const t))
  have heq:=zIN (X:=X) (Y:=Y) (C:=C)
    ((hQ.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
    ((hR.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
    ((h₁.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
    ((h₂.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)) hαat d
  dsimp only
  rw [heq]
  obtain ⟨hreg,hlo,hhi,hd,hlarge⟩:=hprofile (fun y=>α (y,t)) x hx hαslice
    (fderiv ℝ α (x,t) (0,1))
  refine ⟨hreg,hlo,hhi,hd,?_⟩
  intro hderiv
  apply hlarge
  rw [zEe hαat]
  exact hderiv
end za2
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace SV
open SM RM VF NF za2
lemma zTf {F n:Base→ Vec} {a:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (ha:ContDiff ℝ ∞ a)
    {U K:Set Base} {Ω:TopologicalSpace.Opens zbo}
    (hΩ:(Ω:Set zbo) ⊆ zkZ U n a)
    (hK:IsCompact K) (hKΩ:zax.zaZ F '' K ⊆ Ω)
    {e₁ e₂:zbo→ Vec} (h₁:ContDiffOn ℝ ∞ e₁ Ω) (h₂:ContDiffOn ℝ ∞ e₂ Ω)
    (hframe: ∀ j∈ Ω,e₁ j ⬝ᵥ e₁ j=1∧e₂ j ⬝ᵥ e₂ j=1∧e₁ j ⬝ᵥ e₂ j=0∧
      j.2 1 ⬝ᵥ e₁ j=0∧j.2 4 ⬝ᵥ e₁ j=0∧j.2 1 ⬝ᵥ e₂ j=0∧j.2 4 ⬝ᵥ e₂ j=0):
    ∃ sLo sHi D:ℝ,0 < sLo∧0 < sHi∧0≤ D∧
      ∀ H:ℝ,0≤ H→ ∃ Λ:ℝ,0 < Λ∧
      ∀ Z:TopologicalSpace.Opens zbo,zax.zaZ F '' K ⊆ Z→
        (Z:Set zbo) ⊆ Ω→
      ∀ α:zbo × ℝ→ ℝ,ContDiffOn ℝ ∞ α (Z ×ˢ univ)→
      ∀ x∈ K,∀ t:ℝ,
        let J:=zfr F a e₁ e₂ α (x,t)
        J∈ zcG∧
        sLo≤ zbE J 0∧zbE J 0≤ sHi∧
        |zbE J 1| ≤ D∧
        (Λ < fderiv ℝ (fun z=>α (zax.zaZ F z.1,z.2)) (x,t) (dy,0)→
          H+2 < |zbE J 2|):=by
  let V:Set Base:=zax.zaZ F ⁻¹' Ω
  have hσ:=zax.zjU hF
  have hV:IsOpen V:=Ω.isOpen.preimage hσ.continuous
  have hKV:K ⊆ V:=fun x hx=>hKΩ (mem_image_of_mem _ hx)
  have hmaps:MapsTo (zax.zaZ F) V Ω:=fun _ hx=>hx
  have hD: ∀ x∈ V,gramDet (zaa dy F x) (zaa dy (zaa dy F) x)≠ 0:=
    fun x hx=>zlr (hΩ hx).1
  have hv:ContDiffOn ℝ ∞ (fun x=>zdj (zax.zaZ F x)) V:=
    (zwO (fun j hj=>zlr (hΩ hj).1)).comp hσ.contDiffOn hmaps
  have hnonzero: ∀ x∈ V,zdj (zax.zaZ F x)≠ 0 ∨ a x≠ 0:=
    fun _ hx=>(hΩ hx).2
  have hR:=zth hv ha.contDiffOn hnonzero
  have hx:=(zbK hF dx).contDiffOn (s:=V)
  have hy:=(zbK hF dy).contDiffOn (s:=V)
  have hc:=(zbK (zbK hF dy) dy).contDiffOn (s:=V)
  obtain ⟨sLo,sHi,D,hsLo,hsHi,hD0,hbounds⟩:=Zow
    hV hK hKV (hx.sub hv) hx hy hc hR
    (h₁.comp hσ.contDiffOn hmaps) (h₂.comp hσ.contDiffOn hmaps) hD
    (fun x hx=>hframe (zax.zaZ F x) hx)
    (fun x hx=>zrd (hnonzero x hx)) dy
  refine ⟨sLo,sHi,D,hsLo,hsHi,hD0,?_⟩
  intro H hH
  obtain ⟨Λ,hΛ,hbound⟩:=hbounds H hH
  refine ⟨Λ,hΛ,?_⟩
  intro Z hKZ hZΩ α hα x hx t
  let W:Set Base:=zax.zaZ F ⁻¹' Z
  have hW:IsOpen W:=Z.isOpen.preimage hσ.continuous
  have hKW:K ⊆ W:=fun x hx=>hKZ (mem_image_of_mem _ hx)
  have hWV:W ⊆ V:=fun _ hx=>hZΩ hx
  have hα':ContDiffOn ℝ ∞ (fun z:Base × ℝ=>α (zax.zaZ F z.1,z.2))
      (W ×ˢ univ):=
    hα.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn (fun _ hz=>⟨hz.1,hz.2⟩)
  exact hbound W hW hKW hWV _ hα' x hx t
lemma Zg0 {F n:Base→ Vec} {a:Base→ ℝ}
    {U:Set Base} {Ω:Set zbo} (hΩ:Ω ⊆ zkZ U n a)
    {e₁ e₂:zbo→ Vec}
    (hframe: ∀ j∈ Ω,e₁ j ⬝ᵥ e₁ j=1∧e₂ j ⬝ᵥ e₂ j=1∧e₁ j ⬝ᵥ e₂ j=0∧
      j.2 1 ⬝ᵥ e₁ j=0∧j.2 4 ⬝ᵥ e₁ j=0∧j.2 1 ⬝ᵥ e₂ j=0∧j.2 4 ⬝ᵥ e₂ j=0)
    (α:zbo × ℝ→ ℝ) {x:Base} (hx:zax.zaZ F x∈ Ω) (t:ℝ):
    zbE (zfr F a e₁ e₂ α (x,t)) 3=0↔
      fderiv ℝ (fun z=>α (zax.zaZ F z.1,z.2)) (x,t) (0,1)=0:=by
  exact Zni _ _ _ _ _ _ _ _ _ _ _
    (zlr (hΩ hx).1)
    (zrd (hΩ hx).2).ne' (hframe _ hx)
end SV
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace SV
open SM RM VF NF za2
lemma ZgZ {F n:Base→ Vec} {a:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (ha:ContDiff ℝ ∞ a)
    {U:Set Base} {Ω Z:TopologicalSpace.Opens zbo}
    (hΩ:(Ω:Set zbo) ⊆ zkZ U n a)
    (hZΩ:(Z:Set zbo) ⊆ Ω)
    {e₁ e₂:zbo→ Vec} (h₁:ContDiffOn ℝ ∞ e₁ Ω) (h₂:ContDiffOn ℝ ∞ e₂ Ω)
    {α:zbo × ℝ→ ℝ} (hα:ContDiffOn ℝ ∞ α (Z ×ˢ univ)):
    ContDiffOn ℝ ∞ (zfr F a e₁ e₂ α)
      ((zax.zaZ F ⁻¹' Z) ×ˢ univ):=by
  let V:Set Base:=zax.zaZ F ⁻¹' Z
  have hσ:=zax.zjU hF
  have hV:IsOpen V:=Z.isOpen.preimage hσ.continuous
  have hmaps:MapsTo (zax.zaZ F) V Ω:=fun _ hx=>hZΩ hx
  have hD: ∀ x∈ V,gramDet (zaa dy F x) (zaa dy (zaa dy F) x)≠ 0:=
    fun x hx=>zlr (hΩ (hZΩ hx)).1
  have hv:ContDiffOn ℝ ∞ (fun x=>zdj (zax.zaZ F x)) V:=
    (zwO (fun j hj=>zlr (hΩ hj).1)).comp hσ.contDiffOn hmaps
  have hnonzero: ∀ x∈ V,zdj (zax.zaZ F x)≠ 0 ∨ a x≠ 0:=
    fun _ hx=>(hΩ (hZΩ hx)).2
  have hR:=zth hv ha.contDiffOn hnonzero
  have hx:=(zbK hF dx).contDiffOn (s:=V)
  have hy:=(zbK hF dy).contDiffOn (s:=V)
  have hc:=(zbK (zbK hF dy) dy).contDiffOn (s:=V)
  have hα':ContDiffOn ℝ ∞ (fun z:Base × ℝ=>α (zax.zaZ F z.1,z.2))
      (V ×ˢ univ):=
    hα.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn (fun _ hz=>⟨hz.1,hz.2⟩)
  exact Znh hV (hx.sub hv) hx hy hc hR
    (h₁.comp hσ.contDiffOn hmaps) (h₂.comp hσ.contDiffOn hmaps) hα' hD dy
end SV
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace VF
open NF RM
lemma zEL (X Y C:Vec):
    zln X Y C (zaQ Y C X)=zaQ X Y C:=by
  simp only [zln,zg2,sub_add_cancel]
end VF
end SR
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR
namespace VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZXb {v:E→ Vec} {a:E→ ℝ} {x:E}
    (hv:ContDiffAt ℝ ∞ v x) (ha:ContDiffAt ℝ ∞ a x)
    (hn:v x≠ 0) (hax:a x=0):
    zcY (v x) (a x) • normalize (v x)=v x∧
      fderiv ℝ (fun y=>zcY (v y) (a y) • normalize (v y)) x=fderiv ℝ v x:=by
  have hs:ContDiffAt ℝ ∞ (fun y=>v y ⬝ᵥ v y) x:=
    ContDiffAt.sum (fun i _=>(contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hv i))
  have ha2:HasFDerivAt (fun y=>a y^2) (0:E→L[ℝ] ℝ) x:=by
    simpa [hax] using (ha.differentiableAt (by simp)).hasFDerivAt.pow 2
  have hspos:0 < v x ⬝ᵥ v x:=zhu hn
  have hrad:=(hs.differentiableAt (by simp)).hasFDerivAt.add ha2
  have hrad':=hrad.sqrt (by simpa [hax] using hspos.ne')
  have hnorm:=(hs.differentiableAt (by simp)).hasFDerivAt.sqrt hspos.ne'
  have hunit:=(zoa hv hn).differentiableAt (by simp)
  constructor
  · simpa only [zcY,hax,zero_pow (by decide:2≠ 0),add_zero] using norm_smul_normalize hn
  · have hsame:fderiv ℝ (fun y=>zcY (v y) (a y) • normalize (v y)) x=
        fderiv ℝ (fun y=>Real.sqrt (v y ⬝ᵥ v y) • normalize (v y)) x:=by
      change fderiv ℝ ((fun y=>zcY (v y) (a y)) • (fun y=>normalize (v y))) x=
        fderiv ℝ ((fun y=>Real.sqrt (v y ⬝ᵥ v y)) • (fun y=>normalize (v y))) x
      calc
        _=_:=(hrad'.smul hunit.hasFDerivAt).fderiv
        _=_:=by
          simpa [hax,zcY] using (hnorm.smul hunit.hasFDerivAt).fderiv.symm
    have he:(fun y=>Real.sqrt (v y ⬝ᵥ v y) • normalize (v y))=ᶠ[𝓝 x] v:=by
      filter_upwards [hv.continuousAt.eventually_ne hn] with y hy
      exact norm_smul_normalize hy
    exact hsame.trans he.fderiv_eq
end VF
end SR
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR
namespace VF
open NF RM
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZYh {X Y C v e₁ e₂:E→ Vec} {a:E→ ℝ} {x:E}
    (hX:ContDiffAt ℝ ∞ X x) (hv:ContDiffAt ℝ ∞ v x) (ha:ContDiffAt ℝ ∞ a x)
    (h₁:ContDiffAt ℝ ∞ e₁ x) (h₂:ContDiffAt ℝ ∞ e₂ x)
    (hn:v x≠ 0) (hax:a x=0)
    (he₁:e₁=ᶠ[𝓝 x] fun y=>normalize (v y))
    (hproj:v x=zaQ (Y x) (C x) (X x))
    (hframe:e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (d:E):
    zkG (X-v) X Y C (fun y=>zcY (v y) (a y)) e₁ e₂ d (x,0)=
      fderiv ℝ X x d ⬝ᵥ normalize (zaQ (X x) (Y x) (C x))∧
    zi4 X Y C (fun y=>zcY (v y) (a y)) e₁ e₂ (x,0)=
      Real.sqrt (zaQ (X x) (Y x) (C x) ⬝ᵥ zaQ (X x) (Y x) (C x)):=by
  let R:=fun y=>zcY (v y) (a y)
  have hs:ContDiffAt ℝ ∞ (fun y=>v y ⬝ᵥ v y) x:=
    ContDiffAt.sum (fun i _=>(contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hv i))
  have hR:ContDiffAt ℝ ∞ R x:=(hs.add (ha.pow 2)).sqrt (by
    simpa [hax] using (zhu hn).ne')
  have hjet:=ZXb hv ha hn hax
  have hV:R x • direction (e₁ x) (e₂ x) 0=zaQ (Y x) (C x) (X x):=by
    simpa only [direction,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero,
      he₁.eq_of_nhds,← hproj] using hjet.1
  have hsmall:(fun y=>R y • e₁ y)=ᶠ[𝓝 x] (fun y=>R y • normalize (v y)):=by
    filter_upwards [he₁] with y hy
    rw [hy]
  have hd:fderiv ℝ (fun y=>R y • e₁ y) x=fderiv ℝ v x:=
    hsmall.fderiv_eq.trans hjet.2
  have hT:fderiv ℝ (fun y=>X y-v y + R y • direction (e₁ y) (e₂ y) 0) x=fderiv ℝ X x:=by
    simp only [direction,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero]
    rw [fderiv_fun_add (f:=fun y=>X y-v y) (g:=fun y=>R y • e₁ y) ((hX.sub hv).differentiableAt (by simp))
      ((hR.smul h₁).differentiableAt (by simp)),
      fderiv_fun_sub (hX.differentiableAt (by simp)) (hv.differentiableAt (by simp)),hd,sub_add_cancel]
  have hN:zwD X Y C R e₁ e₂ (x,0)=
      normalize (zaQ (X x) (Y x) (C x)):=by
    change normalize (zln (X x) (Y x) (C x) _)=_
    rw [hV,zEL]
  constructor
  · have hf:=zHW (Q:=X-v) (X:=X) (Y:=Y) (C:=C) (R:=R)
      (e₁:=e₁) (e₂:=e₂) (α:=fun _=>0) (d:=d)
      ((hX.sub hv).differentiableAt (by simp)) (hR.differentiableAt (by simp))
      (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp)) (differentiableAt_const 0) hframe
    rw [← hf,hN]
    exact congrArg (fun A:E→L[ℝ] Vec=>A d ⬝ᵥ normalize (zaQ (X x) (Y x) (C x))) hT
  · change Real.sqrt (zln (X x) (Y x) (C x) _ ⬝ᵥ
      zln (X x) (Y x) (C x) _)=_
    rw [hV,zEL]
end VF
end SR
end
section
open Set
open scoped Topology
namespace SR
namespace zax
variable {E A:Type*} [TopologicalSpace E] [T2Space E]
  [TopologicalSpace A]
lemma ZoA {K C Ω:Set E} {J:Set A}
    (hK:IsCompact K) (hC:IsClosed C) (hΩ:IsOpen Ω) (hKΩ:K ⊆ Ω)
    (hJ:IsCompact J) {F:E × (A × ℝ)→ ℝ}
    (hF:ContinuousOn F (Ω ×ˢ univ))
    (hpos: ∀ x∈ K ∩ C,∀ t∈ J,0 < F (x,(t,0))):
    ∃ W:Set E,IsOpen W∧C ⊆ W∧ ∃ ε:ℝ,0 < ε∧
      ∀ x∈ K ∩ W,∀ t∈ J,∀ h:ℝ,|h| < ε→ 0 < F (x,(t,h)):=by
  let O:Set (E × (A × ℝ)):=(Ω ×ˢ univ) ∩ F ⁻¹' Ioi 0
  have hO:IsOpen O:=hF.isOpen_inter_preimage (hΩ.prod isOpen_univ) isOpen_Ioi
  have hKC:IsCompact (K ∩ C):=hK.inter_right hC
  have hsub:(K ∩ C) ×ˢ (J ×ˢ ({0}:Set ℝ)) ⊆ O:=by
    intro z hz
    have h0:z.2.2=0:=hz.2.2
    refine ⟨⟨hKΩ hz.1.1,mem_univ _⟩,?_⟩
    rw [show z=(z.1,(z.2.1,0)) from Prod.ext rfl (Prod.ext rfl h0)]
    exact hpos z.1 hz.1 z.2.1 hz.2.1
  obtain ⟨N,V,hN,hV,hKN,hJV,hNV⟩:=
    generalized_tube_lemma hKC (hJ.prod isCompact_singleton) hO hsub
  obtain ⟨A₀,I,_,hI,hJA,h0I,hAI⟩:=
    generalized_tube_lemma hJ isCompact_singleton hV hJV
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp hI 0 (h0I (mem_singleton 0))
  let W:=(K \ N)ᶜ
  refine ⟨W,(hK.isClosed.sdiff hN).isOpen_compl,?_,ε,hε,?_⟩
  · intro x hx hbad
    exact hbad.2 (hKN ⟨hbad.1,hx⟩)
  · intro x hx t ht h hh
    have hxN:x∈ N:=by
      by_contra hn
      exact hx.2 ⟨hx.1,hn⟩
    have hhI:h∈ I:=hball (by simpa [Metric.mem_ball,Real.dist_eq] using hh)
    exact (hNV ⟨hxN,hAI ⟨hJA ht,hhI⟩⟩).2
end zax
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zax
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zuz (D S:E × ℝ→ ℝ) (b c k:E→ ℝ) (z:E × ℝ):ℝ:=
  (D z * b z.1 + S z * c z.1) ^ 2 + k z.1 * b z.1 ^ 2
lemma ZF6 {D S:E × ℝ→ ℝ} {b c k:E→ ℝ} {Ω:Set E}
    (hD:ContDiffOn ℝ ∞ D (Ω ×ˢ univ)) (hS:ContDiffOn ℝ ∞ S (Ω ×ˢ univ))
    (hb:ContDiffOn ℝ ∞ b Ω) (hc:ContDiffOn ℝ ∞ c Ω) (hk:ContDiffOn ℝ ∞ k Ω):
    ContDiffOn ℝ ∞ (zuz D S b c k) (Ω ×ˢ univ):=by
  have hbf:ContDiffOn ℝ ∞ (fun z:E × ℝ=>b z.1) (Ω ×ˢ univ):=
    hb.comp contDiffOn_fst (fun z hz=>hz.1)
  have hcf:ContDiffOn ℝ ∞ (fun z:E × ℝ=>c z.1) (Ω ×ˢ univ):=
    hc.comp contDiffOn_fst (fun z hz=>hz.1)
  have hkf:ContDiffOn ℝ ∞ (fun z:E × ℝ=>k z.1) (Ω ×ˢ univ):=
    hk.comp contDiffOn_fst (fun z hz=>hz.1)
  exact (((hD.mul hbf).add (hS.mul hcf)).pow 2).add (hkf.mul (hbf.pow 2))
lemma ZlM {K C Ω:Set E} {J:Set ℝ}
    (hK:IsCompact K) (hC:IsClosed C) (hΩ:IsOpen Ω) (hKΩ:K ⊆ Ω)
    (hJ:IsCompact J) {D S β:E × ℝ→ ℝ} {b c k:E→ ℝ}
    (hD:ContDiffOn ℝ ∞ D (Ω ×ˢ univ)) (hS:ContDiffOn ℝ ∞ S (Ω ×ˢ univ))
    (hβ:ContDiffOn ℝ ∞ β (Ω ×ˢ univ))
    (hb:ContDiffOn ℝ ∞ b Ω) (hc:ContDiffOn ℝ ∞ c Ω) (hk:ContDiffOn ℝ ∞ k Ω)
    (hzero: ∀ x∈ K ∩ C,∀ t∈ J,β (x,t)=0)
    (hboundary: ∀ x∈ K ∩ C,0 < zuz D S b c k (x,0)):
    ∃ W:Set E,IsOpen W∧C ⊆ W∧ ∃ ε:ℝ,0 < ε∧
      ∀ x∈ K ∩ W,∀ t∈ J,∀ h:ℝ,|h| < ε→
        0 < zuz D S b c k (x,β (x,t) + h):=by
  let A:Set (E × (ℝ × ℝ)):=Ω ×ˢ univ
  have hp:ContDiffOn ℝ ∞ (fun z:E × (ℝ × ℝ)=>(z.1,z.2.1)) A:=
    contDiffOn_fst.prodMk (contDiffOn_fst.comp contDiffOn_snd (fun _ _=>mem_univ _))
  have hb':ContDiffOn ℝ ∞ (fun z:E × (ℝ × ℝ)=>β (z.1,z.2.1)) A:=
    hβ.comp hp (fun z hz=>⟨hz.1,mem_univ _⟩)
  have hh:ContDiffOn ℝ ∞ (fun z:E × (ℝ × ℝ)=>z.2.2) A:=
    contDiffOn_snd.comp contDiffOn_snd (fun _ _=>mem_univ _)
  have hshift:ContDiffOn ℝ ∞
      (fun z:E × (ℝ × ℝ)=>(z.1,β (z.1,z.2.1) + z.2.2)) A:=
    contDiffOn_fst.prodMk (hb'.add hh)
  have hF:ContDiffOn ℝ ∞
      (fun z:E × (ℝ × ℝ)=>zuz D S b c k
        (z.1,β (z.1,z.2.1) + z.2.2)) A:=
    (ZF6 hD hS hb hc hk).comp hshift
      (fun z hz=>⟨hz.1,mem_univ _⟩)
  apply ZoA hK hC hΩ hKΩ hJ hF.continuousOn
  intro x hx t ht
  simpa only [hzero x hx t ht,add_zero] using hboundary x hx
end zax
end SR
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR
namespace VF
open NF RM zax
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZYj {K C₀ Ω:Set E}
    (hK:IsCompact K) (hC₀:IsClosed C₀) (hΩ:IsOpen Ω) (hKΩ:K ⊆ Ω)
    {X Y C v e₁ e₂:E→ Vec} {a b c k:E→ ℝ}
    (hX:ContDiffOn ℝ ∞ X Ω) (hY:ContDiffOn ℝ ∞ Y Ω) (hC:ContDiffOn ℝ ∞ C Ω)
    (hv:ContDiffOn ℝ ∞ v Ω) (ha:ContDiffOn ℝ ∞ a Ω)
    (h₁:ContDiffOn ℝ ∞ e₁ Ω) (h₂:ContDiffOn ℝ ∞ e₂ Ω)
    (hb:ContDiffOn ℝ ∞ b Ω) (hc:ContDiffOn ℝ ∞ c Ω) (hk:ContDiffOn ℝ ∞ k Ω)
    (hD: ∀ x∈ Ω,gramDet (Y x) (C x)≠ 0)
    (hn: ∀ x∈ Ω,v x≠ 0 ∨ a x≠ 0)
    (hproj: ∀ x∈ Ω,v x=zaQ (Y x) (C x) (X x))
    (hframe: ∀ x∈ Ω,e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (hzero: ∀ x∈ C₀,a x=0)
    (hadapt: ∀ x∈ K ∩ C₀,e₁=ᶠ[𝓝 x] fun y=>normalize (v y))
    (d:E)
    (hboundary: ∀ x∈ K ∩ C₀,
      0 < ((fderiv ℝ X x d ⬝ᵥ normalize (zaQ (X x) (Y x) (C x))) * b x +
        Real.sqrt (zaQ (X x) (Y x) (C x) ⬝ᵥ
          zaQ (X x) (Y x) (C x)) * c x)^2 + k x * b x^2):
    ∃ W:Set E,IsOpen W∧C₀ ⊆ W∧ ∃ ε:ℝ,0 < ε∧
      ∀ x∈ K ∩ W,∀ θ:ℝ,|θ| < ε→
        0 < zuz
          (zkG (X-v) X Y C (fun y=>zcY (v y) (a y)) e₁ e₂ d)
          (zi4 X Y C (fun y=>zcY (v y) (a y)) e₁ e₂) b c k (x,θ):=by
  have hR:=zth hv ha hn
  obtain ⟨hfirst,hsize⟩:=zXM hΩ (hX.sub hv) hX hY hC hR h₁ h₂
    hD hframe (fun x hx=>(zrd (hn x hx)).ne') d
  have hbound: ∀ x∈ K ∩ C₀,0 < zuz
      (zkG (X-v) X Y C (fun y=>zcY (v y) (a y)) e₁ e₂ d)
      (zi4 X Y C (fun y=>zcY (v y) (a y)) e₁ e₂) b c k (x,0):=by
    intro x hx
    have hxΩ:=hKΩ hx.1
    have hxnb:=hΩ.mem_nhds hxΩ
    have hn0:v x≠ 0:=(hn x hxΩ).resolve_right (not_not_intro (hzero x hx.2))
    obtain ⟨hf,hs⟩:=ZYh (hX.contDiffAt hxnb)
      (hv.contDiffAt hxnb) (ha.contDiffAt hxnb) (h₁.contDiffAt hxnb) (h₂.contDiffAt hxnb)
      hn0 (hzero x hx.2) (hadapt x hx) (hproj x hxΩ) (hframe x hxΩ) d
    change 0 < (_ * b x + _ * c x)^2 + k x * b x^2
    rw [hf,hs]
    exact hboundary x hx
  obtain ⟨W,hW,hCW,ε,hε,hcol⟩:=ZlM (J:={0})
    (D:=zkG (X-v) X Y C (fun y=>zcY (v y) (a y)) e₁ e₂ d)
    (S:=zi4 X Y C (fun y=>zcY (v y) (a y)) e₁ e₂)
    (β:=fun _=>0) hK hC₀ hΩ hKΩ (isCompact_singleton)
    hfirst hsize contDiffOn_const hb hc hk (fun _ _ _ _=>rfl) hbound
  refine ⟨W,hW,hCW,ε,hε,?_⟩
  intro x hx θ hθ
  simpa only [zero_add] using hcol x hx 0 (mem_singleton 0) θ hθ
end VF
end SR
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR
namespace SV
open SM RM VF NF za2 zax
public def Zg3 (F:Base→ Vec) (a:Base→ ℝ) (e₁ e₂:zbo→ Vec):Base × ℝ→ ℝ:=
  zkG (fun x=>zaa dx F x-zdj (zaZ F x))
    (zaa dx F) (zaa dy F) (zaa dy (zaa dy F))
    (fun x=>zcY (zdj (zaZ F x)) (a x))
    (e₁ ∘ zaZ F) (e₂ ∘ zaZ F) dy
public def Zg4 (F:Base→ Vec) (a:Base→ ℝ) (e₁ e₂:zbo→ Vec):Base × ℝ→ ℝ:=
  zi4 (zaa dx F) (zaa dy F) (zaa dy (zaa dy F))
    (fun x=>zcY (zdj (zaZ F x)) (a x))
    (e₁ ∘ zaZ F) (e₂ ∘ zaZ F)
lemma ZTP {F n:Base→ Vec} {a:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (ha:ContDiff ℝ ∞ a)
    {U K C₀:Set Base} {Ω:TopologicalSpace.Opens zbo}
    (hΩ:(Ω:Set zbo) ⊆ zkZ U n a)
    (hK:IsCompact K) (hKΩ:zaZ F '' K ⊆ Ω) (hC₀:IsClosed C₀)
    (hzero: ∀ x∈ C₀,a x=0)
    {e₁ e₂:zbo→ Vec} (h₁:ContDiffOn ℝ ∞ e₁ Ω) (h₂:ContDiffOn ℝ ∞ e₂ Ω)
    (hframe: ∀ j∈ Ω,e₁ j ⬝ᵥ e₁ j=1∧e₂ j ⬝ᵥ e₂ j=1∧e₁ j ⬝ᵥ e₂ j=0∧
      j.2 1 ⬝ᵥ e₁ j=0∧j.2 4 ⬝ᵥ e₁ j=0∧j.2 1 ⬝ᵥ e₂ j=0∧j.2 4 ⬝ᵥ e₂ j=0)
    {B:Set zbo} (hB:IsOpen B) (hCB:zaZ F '' C₀ ⊆ B)
    (hBadapt: ∀ j∈ B,e₁ j=normalize (zdj j))
    {b c k:Base→ ℝ}
    (hb:ContDiffOn ℝ ∞ b (zaZ F ⁻¹' Ω))
    (hc:ContDiffOn ℝ ∞ c (zaZ F ⁻¹' Ω))
    (hk:ContDiffOn ℝ ∞ k (zaZ F ⁻¹' Ω))
    (hboundary: ∀ x∈ K ∩ C₀,
      0 < ((zaa dy (zaa dx F) x ⬝ᵥ normalize (zaf F dy dy x)) * b x +
        Real.sqrt (zaf F dy dy x ⬝ᵥ zaf F dy dy x) * c x)^2 + k x*b x^2):
    ∃ W:Set Base,IsOpen W∧C₀ ⊆ W∧ ∃ ε:ℝ,0 < ε∧
      ∀ x∈ K ∩ W,∀ θ:ℝ,|θ| < ε→
        0 < zuz (Zg3 F a e₁ e₂) (Zg4 F a e₁ e₂) b c k (x,θ):=by
  let V:Set Base:=zaZ F ⁻¹' Ω
  have hσ:=zjU hF
  have hV:IsOpen V:=Ω.isOpen.preimage hσ.continuous
  have hKV:K ⊆ V:=fun x hx=>hKΩ (mem_image_of_mem _ hx)
  have hmaps:MapsTo (zaZ F) V Ω:=fun _ hx=>hx
  have hD: ∀ x∈ V,gramDet (zaa dy F x) (zaa dy (zaa dy F) x)≠ 0:=
    fun x hx=>zlr (hΩ hx).1
  have hv:ContDiffOn ℝ ∞ (fun x=>zdj (zaZ F x)) V:=
    (zwO (fun j hj=>zlr (hΩ hj).1)).comp hσ.contDiffOn hmaps
  have hnonzero: ∀ x∈ V,zdj (zaZ F x)≠ 0 ∨ a x≠ 0:=
    fun _ hx=>(hΩ hx).2
  have hx:=(zbK hF dx).contDiffOn (s:=V)
  have hy:=(zbK hF dy).contDiffOn (s:=V)
  have hyy:=(zbK (zbK hF dy) dy).contDiffOn (s:=V)
  apply ZYj hK hC₀ hV hKV hx hy hyy hv ha.contDiffOn
    (h₁.comp hσ.contDiffOn hmaps) (h₂.comp hσ.contDiffOn hmaps) hb hc hk hD hnonzero
    (fun _ _=>rfl) (fun x hx=>hframe (zaZ F x) hx) hzero
  · intro x hxc
    filter_upwards [(hB.preimage hσ.continuous).mem_nhds (hCB (mem_image_of_mem _ hxc.2))] with y hy
    exact hBadapt _ hy
  · exact hboundary
end SV
end SR
end
section
namespace SR
lemma zww {ι:Type*} [Finite ι] {f:ι→ ℝ}
    (hf: ∀ i,0 < f i): ∃ δ:ℝ,0 < δ∧ ∀ i,δ≤ f i:=by
  classical
  let:=Fintype.ofFinite ι
  suffices ∀ s:Finset ι,∃ δ:ℝ,0 < δ∧ ∀ i∈ s,δ≤ f i by
    obtain ⟨δ,hδ,h⟩:=this Finset.univ
    exact ⟨δ,hδ,fun i=>h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty=>exact ⟨1,by norm_num,by simp⟩
  | @insert i s hi ih=>
    obtain ⟨δ,hδ,h⟩:=ih
    refine ⟨min (f i) δ,lt_min (hf i) hδ,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (h j hj)
lemma Zyu {ι:Type*} [Finite ι] (f:ι→ ℝ):
    ∃ H:ℝ,0 < H∧ ∀ i,f i≤ H:=by
  classical
  let:=Fintype.ofFinite ι
  suffices ∀ s:Finset ι,∃ H:ℝ,0 < H∧ ∀ i∈ s,f i≤ H by
    obtain ⟨H,hH,h⟩:=this Finset.univ
    exact ⟨H,hH,fun i=>h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty=>exact ⟨1,by norm_num,by simp⟩
  | @insert i s hi ih=>
    obtain ⟨H,hH,h⟩:=ih
    refine ⟨max (f i) H,hH.trans_le (le_max_right _ _),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact le_max_left _ _
    · exact (h j hj).trans (le_max_right _ _)
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace za2
open SM RM NF VF
lemma zOb (X Y W n:Vec)
    (hX:X ⬝ᵥ n=0) (hY:Y ⬝ᵥ n=0):
    zaQ X Y W ⬝ᵥ n=W ⬝ᵥ n:=by
  simp only [zaQ,sub_dotProduct,smul_dotProduct,hX,hY,
    smul_eq_mul,mul_zero,sub_zero]
lemma zD9 {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (z:ℝ) (p:Base) (hJ:zaO F z p∈ zcG):
    ∃ d:zkn F p
      (zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p),
      d.n=zbt (zaO F z p)∧
      d.m=zgu (zaO F z p)∧
      zbE (zaO F z p)= ![d.S,d.D,d.N,z*d.L]:=by
  obtain ⟨d,hn,hm,hS,hD,hN,hL⟩:=zWy hF p hJ.1 hJ.2
  have hn':d.n=zbt (zaO F z p):=hn
  have hm':d.m=zgu (zaO F z p):=by
    simpa only [zgu,zaO,Matrix.cons_val_zero,
      Matrix.cons_val_one,hn'] using hm
  refine ⟨d,hn',hm',?_⟩
  have hdn:=zOb (zaa dx F p) (zaa dy F p)
    (zaa dx (zaa dy F) p) d.n d.tangent_n.1 d.tangent_n.2
  have hnm:=zOb (zaa dx F p) (zaa dy F p)
    (zaa dx (zaa dy F) p) d.m d.tangent_m.1 d.tangent_m.2
  have hlm:=zOb (zaa dx F p) (zaa dy F p)
    (zaa dx (zaa dx F) p) d.m d.tangent_m.1 d.tangent_m.2
  ext j
  fin_cases j
  · exact hS.symm
  · change zaa dx (zaa dy F) p ⬝ᵥ
      zbt (zaO F z p)=d.D
    rw [← hn',hD]
    exact hdn.symm
  · change zaa dx (zaa dy F) p ⬝ᵥ
      zgu (zaO F z p)=d.N
    rw [← hm',hN]
    exact hnm.symm
  · change (z • zaa dx (zaa dx F) p) ⬝ᵥ
      zgu (zaO F z p)=z*d.L
    rw [← hm',hL,smul_dotProduct]
    exact congrArg (fun a=>z*a) hlm.symm
end za2
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP RM SM NF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def XA2 {F n:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hn:ContMDiff pM sM ∞ n)
    (hD: ∀ i x,x∈ tsupport (A.zaY i)→
      gramDet (zaa dx (sC ∘ A.zab i F) x)
        (zaa dy (sC ∘ A.zab i F) x)≠ 0)
    (hne: ∀ p,A.ze7 F n p≠ 0):zct F where
  vector p:=‖A.ze7 F n p‖⁻¹ • A.ze7 F n p
  smooth:=by
    have hP:=A.zNN hF hn hD
    intro p
    have hi:=((contDiffAt_norm ℝ (n:=(∞ :ℕ∞ω)) (hne p)).inv
      (norm_ne_zero_iff.mpr (hne p))).contMDiffAt.comp p (hP p)
    exact hi.smul (hP p)
  unit p:=by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne p))]
  normal p v:=by
    rw [real_inner_smul_right,A.Zdr hF n hD p v,mul_zero]
end SmoothingAtlas
end FS
end SR
end
section
namespace SR
namespace za2
public def frameXX (S D N L k:ℝ):ℝ × ℝ:=((k+D^2+N^2)/S,L)
public def frameXY (D N:ℝ):ℝ × ℝ:=(D,N)
public def frameYY (S:ℝ):ℝ × ℝ:=(S,0)
public def zis (S D N L k b c:ℝ):ℝ × ℝ:=
  b^2 • frameXX S D N L k + (2*b*c) • frameXY D N + c^2 • frameYY S
public def zcH (S D N L k t:ℝ):ℝ × ℝ:=
  ((N^2+k+(D+S*t)^2)/S,L+2*N*t)
public def zhA (S D N L k t u:ℝ):ℝ × ℝ:=
  ((N^2+k+(D+S*t)*(D+S*u))/S,L+N*(t+u))
lemma Zdx {S D N L k b c:ℝ} (hS:S≠ 0):
    S*(zis S D N L k b c).1=(D*b+S*c)^2+(k+N^2)*b^2:=by
  dsimp [zis,frameXX,frameXY,frameYY]
  field_simp; ring
lemma ZMl {S D N L k t:ℝ} (hS:S≠ 0):
    zis S D N L k 1 t=zcH S D N L k t:=by
  ext <;> dsimp [zis,frameXX,frameXY,frameYY,zcH] <;> field_simp <;> ring
lemma zMq {S D N L k t u:ℝ} (hS:S≠ 0):
    zhA S D N L k t u-zcH S D N L k t=
      (u-t) • (D+S*t,N):=by
  ext <;> dsimp [zhA,zcH] <;> field_simp <;> ring
end za2
end SR
end
section
namespace SR
namespace za2
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma zMp {P Z:E} (hP:P≠ 0):
    ‖P‖-‖Z-P‖ ≤ inner ℝ Z (‖P‖⁻¹ • P):=by
  have hp:0 < ‖P‖ :=norm_pos_iff.mpr hP
  have hi: -‖Z-P‖*‖P‖ ≤ inner ℝ (Z-P) P:=by
    have h:=(neg_abs_le (inner ℝ (Z-P) P)).trans' (neg_le_neg (abs_real_inner_le_norm (Z-P) P))
    simpa only [neg_mul] using h
  have he:inner ℝ Z P=inner ℝ (Z-P) P+‖P‖^2:=by
    rw [inner_sub_left,real_inner_self_eq_norm_sq]
    ring
  rw [real_inner_smul_right,he]
  calc
    ‖P‖-‖Z-P‖ =(‖P‖^2-‖Z-P‖*‖P‖)/‖P‖ :=by field_simp
    _≤ (inner ℝ (Z-P) P+‖P‖^2)/‖P‖ :=
      div_le_div_of_nonneg_right (by linarith) hp.le
    _=‖P‖⁻¹*(inner ℝ (Z-P) P+‖P‖^2):=by ring
public def zcg (n m:E) (v:ℝ × ℝ):E:=v.1 • n+v.2 • m
lemma zLj (n m:E) (v w:ℝ × ℝ):
    zcg n m (v-w)=zcg n m v-zcg n m w:=by
  simp only [zcg,Prod.fst_sub,Prod.snd_sub,sub_smul]
  abel
lemma zLi (n m:E) (a:ℝ) (v:ℝ × ℝ):
    zcg n m (a • v)=a • zcg n m v:=by
  simp only [zcg,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_add,smul_smul]
lemma zLh {n m:E} (hn:‖n‖ =1) (hm:‖m‖ =1) (v:ℝ × ℝ):
    ‖zcg n m v‖ ≤ |v.1|+|v.2| :=by
  simpa only [zcg,norm_smul,Real.norm_eq_abs,hn,hm,mul_one] using
    norm_add_le (v.1 • n) (v.2 • m)
lemma zEk {n m:E} (hn:‖n‖ =1) (hmn:inner ℝ m n=0)
    (v:ℝ × ℝ):inner ℝ (zcg n m v) n=v.1:=by
  simp only [zcg,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    hn,one_pow,hmn,mul_one,mul_zero,add_zero]
lemma Ztp {n m:E} (hn:‖n‖ =1) (hm:‖m‖ =1)
    (hmn:inner ℝ m n=0) {S D N L k t u:ℝ} (hS:S≠ 0)
    (hp:0 < (zcH S D N L k t).1):
    (zcH S D N L k t).1-|u-t| *(|D+S*t|+|N|)≤
      inner ℝ (zcg n m (zhA S D N L k t u))
        (‖zcg n m (zcH S D N L k t)‖⁻¹ •
          zcg n m (zcH S D N L k t)):=by
  let P:=zcg n m (zcH S D N L k t)
  let Z:=zcg n m (zhA S D N L k t u)
  have hip:inner ℝ P n=(zcH S D N L k t).1:=zEk hn hmn _
  have hP:P≠ 0:=by
    intro h
    rw [h,inner_zero_left] at hip
    linarith
  have hPn:(zcH S D N L k t).1≤ ‖P‖ :=by
    rw [← hip]
    simpa only [hn,mul_one] using real_inner_le_norm P n
  have he:Z-P=(u-t) • zcg n m (D+S*t,N):=by
    change zcg n m (zhA S D N L k t u)-
      zcg n m (zcH S D N L k t)=_
    rw [← zLj,zMq hS,zLi]
  have hdiff:‖Z-P‖ ≤ |u-t| *(|D+S*t|+|N|):=by
    rw [he,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (zLh hn hm _) (abs_nonneg _)
  exact (sub_le_sub hPn hdiff).trans (zMp hP)
end za2
end SR
end
section
namespace SR
namespace za2
lemma Ztm {S D N L k t sLo sHi K:ℝ}
    (hmin:0 < sLo) (hSmin:sLo≤ S) (hSmax:S≤ sHi) (hK:0≤ K) (hk: -K≤ k):
    N^2/sHi-K/sLo≤ (zcH S D N L k t).1:=by
  have hS:0 < S:=hmin.trans_le hSmin
  have hN:=div_le_div_of_nonneg_left (sq_nonneg N) hS hSmax
  have hK':=div_le_div_of_nonneg_left hK hmin hSmin
  have hk':=div_le_div_of_nonneg_right hk hS.le
  have hsquare:=div_nonneg (sq_nonneg (D+S*t)) hS.le
  change _≤ (N^2+k+(D+S*t)^2)/S
  rw [add_div,add_div]
  rw [neg_div] at hk'
  linarith
lemma zKd {S D N t u sHi d T:ℝ}
    (hS:0≤ S) (hSmax:S≤ sHi) (hd: |D| ≤ d)
    (ht: |t| ≤ T) (hu: |u| ≤ T):
    |u-t| * (|D+S*t|+|N|)≤ 2*T*(d+sHi*T+|N|):=by
  have hT:0≤ T:=(abs_nonneg t).trans ht
  have hsHi:0≤ sHi:=hS.trans hSmax
  have hdiff: |u-t| ≤ 2*T:=by
    have hh:=(abs_sub u t).trans (add_le_add hu ht)
    linarith
  have hlinear: |D+S*t| ≤ d+sHi*T:=by
    calc
      |D+S*t| ≤ |D|+|S*t| :=abs_add_le _ _
      _= |D|+S*|t| :=by rw [abs_mul,abs_of_nonneg hS]
      _≤ d+sHi*T:=add_le_add hd (mul_le_mul hSmax ht (abs_nonneg _) hsHi)
  exact mul_le_mul hdiff (add_le_add hlinear le_rfl) (by positivity) (by positivity)
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma ZVP {n m:E}
    (hn:‖n‖ =1) (hm:‖m‖ =1) (hmn:inner ℝ m n=0)
    {S D N L k t u sLo sHi K d T:ℝ}
    (hmin:0 < sLo) (hSmin:sLo≤ S) (hSmax:S≤ sHi)
    (hK:0≤ K) (hk: -K≤ k) (hd: |D| ≤ d) (ht: |t| ≤ T) (hu: |u| ≤ T)
    (hlarge:K/sLo < N^2/sHi):
    0 < (zcH S D N L k t).1∧
    N^2/sHi-K/sLo-2*T*(d+sHi*T+|N|)≤
      inner ℝ (zcg n m (zhA S D N L k t u))
        (‖zcg n m (zcH S D N L k t)‖⁻¹ •
          zcg n m (zcH S D N L k t)):=by
  have hfirst:=Ztm (N:=N) (D:=D) (L:=L) (t:=t) hmin hSmin hSmax hK hk
  have hpos:0 < (zcH S D N L k t).1:=by linarith
  refine ⟨hpos,?_⟩
  have hbound:=zKd (N:=N) (hmin.le.trans hSmin) hSmax hd ht hu
  exact (sub_le_sub hfirst hbound).trans
    (Ztp hn hm hmn (hmin.trans_le hSmin).ne' hpos)
end za2
end SR
end
section
namespace SR
namespace za2
lemma ZMW (A P Q R:ℝ)
    (hA:0 < A) (hQ:0≤ Q) (hR:0≤ R):
    ∃ H:ℝ,0 < H∧ ∀ N:ℝ,H < |N| → R < N^2/A-Q-P*|N| :=by
  let H:=max 1 (A*(P+Q+R+1))
  refine ⟨H,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro N hN
  have hx1:1 < |N| :=(le_max_left _ _).trans_lt hN
  have hx:0 < |N| :=zero_lt_one.trans hx1
  have hlin:A*(P+Q+R+1) < |N| :=(le_max_right _ _).trans_lt hN
  have hdiv:P+Q+R+1 < |N|/A:=(lt_div_iff₀ hA).mpr (by simpa only [mul_comm] using hlin)
  have hmul:=mul_lt_mul_of_pos_right hdiv hx
  have hsq: |N|/A*|N| =N^2/A:=by rw [div_mul_eq_mul_div,← sq,sq_abs]
  rw [hsq] at hmul
  have hsmall:P*|N|+Q+R < (P+Q+R+1)*|N| :=by
    nlinarith [mul_nonneg (add_nonneg hQ hR) (sub_nonneg.mpr hx1.le)]
  linarith
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma Zh6 (sLo sHi K d T R:ℝ)
    (hmin:0 < sLo) (hmax:0 < sHi) (hK:0≤ K)
    (hd:0≤ d) (hT:0≤ T) (hR:0≤ R):
    ∃ H:ℝ,0 < H∧ ∀ n m:E,‖n‖ =1→ ‖m‖ =1→ inner ℝ m n=0→
    ∀ S D N L k t u:ℝ,sLo≤ S→ S≤ sHi→ -K≤ k→ |D| ≤ d→
      |t| ≤ T→ |u| ≤ T→ H < |N| →
      0 < (zcH S D N L k t).1∧
      R < inner ℝ (zcg n m (zhA S D N L k t u))
        (‖zcg n m (zcH S D N L k t)‖⁻¹ •
          zcg n m (zcH S D N L k t)):=by
  let Q:=K/sLo+2*T*(d+sHi*T)
  have hQ:0≤ Q:=by dsimp [Q]; positivity
  obtain ⟨H,hH,hh⟩:=ZMW sHi (2*T) Q R hmax hQ hR
  refine ⟨H,hH,?_⟩
  intro n m hn hm hmn S D N L k t u hSmin hSmax hk hDb htb hub hN
  have hlarge:=hh N hN
  have he:N^2/sHi-Q-(2*T)*|N| =N^2/sHi-K/sLo-2*T*(d+sHi*T+|N|):=by
    dsimp [Q]; ring
  rw [he] at hlarge
  have htail:0≤ 2*T*(d+sHi*T+|N|):=by positivity
  have hfirst:K/sLo < N^2/sHi:=by linarith
  obtain ⟨hp,hbound⟩:=ZVP hn hm hmn
    hmin hSmin hSmax hK hk hDb htb hub hfirst
  exact ⟨hp,hlarge.trans_le hbound⟩
end za2
end SR
end
section
namespace SR
namespace za2
lemma zDI {K T k t u p:ℝ}
    (hK:0≤ K) (hk: -K≤ k) (ht: |t| ≤ T) (hu: |u| ≤ T)
    (hp:Real.sqrt (K*(2*T)^2)+1 < p):0 < p^2+k*(t-u)^2:=by
  have hab: |t-u| ≤ 2*T:=by
    have hh:=(abs_sub t u).trans (add_le_add ht hu)
    linarith
  have hsq:(t-u)^2≤ (2*T)^2:=by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (t-u)) hab 2
  have hcurv: -K*(2*T)^2≤ k*(t-u)^2:=by
    have h₁:=mul_le_mul_of_nonneg_left hsq hK
    have h₂:=mul_le_mul_of_nonneg_right hk (sq_nonneg (t-u))
    nlinarith
  have hs:=Real.sq_sqrt (mul_nonneg hK (sq_nonneg (2*T)))
  have hs0:=Real.sqrt_nonneg (K*(2*T)^2)
  nlinarith
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def zo6 (n m:E) (S D N L k t u:ℝ):ℝ:=
  (inner ℝ (zcg n m (zhA S D N L k t u))
    (‖zcg n m (zcH S D N L k t)‖⁻¹ •
      zcg n m (zcH S D N L k t)))^2+k*(t-u)^2
lemma ZHs (sLo sHi K d T:ℝ)
    (hmin:0 < sLo) (hmax:0 < sHi) (hK:0≤ K) (hd:0≤ d) (hT:0≤ T):
    ∃ H:ℝ,0 < H∧ ∀ n m:E,‖n‖ =1→ ‖m‖ =1→ inner ℝ m n=0→
    ∀ S D N L k t u:ℝ,sLo≤ S→ S≤ sHi→ -K≤ k→ |D| ≤ d→
      |t| ≤ T→ |u| ≤ T→ H < |N| →
      0 < (zcH S D N L k t).1∧0 < (zcH S D N L k u).1∧
      0 < zo6 n m S D N L k t u∧
      0 < zo6 n m S D N L k u t:=by
  let R:=Real.sqrt (K*(2*T)^2)+1
  have hR:0≤ R:=by dsimp [R]; positivity
  obtain ⟨H,hH,hh⟩:=Zh6 (E:=E) sLo sHi K d T R hmin hmax hK hd hT hR
  refine ⟨H,hH,?_⟩
  intro n m hn hm hmn S D N L k t u hSmin hSmax hk hDb htb hub hN
  obtain ⟨hpt,hqt⟩:=hh n m hn hm hmn S D N L k t u hSmin hSmax hk hDb htb hub hN
  obtain ⟨hpu,hqu⟩:=hh n m hn hm hmn S D N L k u t hSmin hSmax hk hDb hub htb hN
  exact ⟨hpt,hpu,zDI hK hk htb hub hqt,
    zDI hK hk hub htb hqu⟩
end za2
end SR
end
section
namespace SR
namespace za2
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma zEl {n m:E} (hm:‖m‖ =1) (hmn:inner ℝ m n=0)
    (v:ℝ × ℝ):inner ℝ (zcg n m v) m=v.2:=by
  have hnm:inner ℝ n m=0:=by rw [real_inner_comm]; exact hmn
  simp only [zcg,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    hm,one_pow,hnm,mul_one,mul_zero,zero_add]
lemma Ztq {n m:E} (hn:‖n‖ =1) (hm:‖m‖ =1)
    {S D N L k t u:ℝ} (hS:S≠ 0)
    (hP:zcg n m (zcH S D N L k t)≠ 0):
    ‖zcg n m (zcH S D N L k t)‖-|u-t| * (|D+S*t|+|N|)≤
      inner ℝ (zcg n m (zhA S D N L k t u))
        (‖zcg n m (zcH S D N L k t)‖⁻¹ •
          zcg n m (zcH S D N L k t)):=by
  let P:=zcg n m (zcH S D N L k t)
  let Z:=zcg n m (zhA S D N L k t u)
  have he:Z-P=(u-t) • zcg n m (D+S*t,N):=by
    change zcg n m (zhA S D N L k t u)-
      zcg n m (zcH S D N L k t)=_
    rw [← zLj,zMq hS,zLi]
  have hdiff:‖Z-P‖ ≤ |u-t| * (|D+S*t|+|N|):=by
    rw [he,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (zLh hn hm _) (abs_nonneg _)
  exact (sub_le_sub_left hdiff ‖P‖).trans (zMp hP)
lemma zZW {n m:E} (hm:‖m‖ =1) (hmn:inner ℝ m n=0)
    {S D N L k t B T:ℝ} (hB:0≤ B) (hN: |N| ≤ B) (ht: |t| ≤ T):
    |L|-2*B*T≤ ‖zcg n m (zcH S D N L k t)‖ :=by
  let P:=zcg n m (zcH S D N L k t)
  have hi:inner ℝ P m=L+2*N*t:=zEl hm hmn _
  have hnorm: |L+2*N*t| ≤ ‖P‖ :=by
    rw [← hi]
    simpa only [hm,mul_one] using abs_real_inner_le_norm P m
  have hadd:=abs_sub (L+2*N*t) (2*N*t)
  have hNt: |2*N*t| ≤ 2*B*T:=by
    simp only [abs_mul,show |(2:ℝ)| =2 by norm_num]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hN (by norm_num)) ht (abs_nonneg _) (by positivity)
  simp only [add_sub_cancel_right] at hadd
  linarith
lemma ZD1 (sHi d B T R:ℝ)
    (hsHi:0≤ sHi) (hd:0≤ d) (hB:0≤ B) (hT:0≤ T) (hR:0≤ R):
    ∃ H:ℝ,0 < H∧ ∀ n m:E,‖n‖ =1→ ‖m‖ =1→ inner ℝ m n=0→
    ∀ S D N L k t u:ℝ,0 < S→ S≤ sHi→ |D| ≤ d→ |N| ≤ B→
      |t| ≤ T→ |u| ≤ T→ H < |L| →
      R < inner ℝ (zcg n m (zhA S D N L k t u))
        (‖zcg n m (zcH S D N L k t)‖⁻¹ •
          zcg n m (zcH S D N L k t)):=by
  let H:=R+2*T*(d+sHi*T+2*B)+1
  have hH:0 < H:=by dsimp [H]; positivity
  refine ⟨H,hH,?_⟩
  intro n m hn hm hmn S D N L k t u hS hSmax hDb hNb htb hub hL
  have hp:=zZW (S:=S) (D:=D) (L:=L) (k:=k) hm hmn hB hNb htb
  have hP:zcg n m (zcH S D N L k t)≠ 0:=by
    intro hz
    rw [hz,norm_zero] at hp
    have hrest:0≤ 2*T*(d+sHi*T):=by positivity
    dsimp [H] at hL
    nlinarith
  have hdiff:=zKd hS.le hSmax hDb htb hub (N:=N)
  have hbd: |u-t| * (|D+S*t|+|N|)≤ 2*T*(d+sHi*T+B):=
    hdiff.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hNb) (by positivity))
  have hproj:=Ztq hn hm hS.ne' hP (u:=u)
  dsimp [H] at hL
  nlinarith
end za2
end SR
end
section
open Set
namespace SR
namespace za2
lemma Zon {X:Type*} [TopologicalSpace X]
    {K:Set X} (hK:IsCompact K) {A N₀:X→ ℝ}
    (hA:Continuous A) (hN₀:Continuous N₀) (H:ℝ)
    (hturn: ∀ x∈ K,A x=0→ H+2 < |N₀ x|):
    ∃ δ:ℝ,0 < δ∧ ∀ x∈ K,|N₀ x| ≤ H+1→ δ≤ |A x| :=by
  let C:=K ∩ {x | |N₀ x| ≤ H+1}
  have hC:IsCompact C:=hK.inter_right (isClosed_le hN₀.abs continuous_const)
  by_cases hne:C.Nonempty
  · obtain ⟨x,hx,hmin⟩:=hC.exists_isMinOn hne hA.abs.continuousOn
    have hp:0 < |A x| :=by
      apply abs_pos.mpr
      intro hz
      have hh:=hturn x hx.1 hz
      have hxN: |N₀ x| ≤ H+1:=hx.2
      linarith
    exact ⟨|A x|,hp,fun y hy hn=>hmin ⟨hy,hn⟩⟩
  · refine ⟨1,by norm_num,?_⟩
    intro x hx hn
    exact False.elim (hne ⟨x,hx,hn⟩)
lemma zOX {X:Type*} [TopologicalSpace X]
    {K:Set X} (hK:IsCompact K) {A N₀:X→ ℝ}
    (hA:Continuous A) (hN₀:Continuous N₀) (H J:ℝ) (hJ:0≤ J)
    (hturn: ∀ x∈ K,A x=0→ H+2 < |N₀ x|):
    ∃ η:ℝ,0 < η∧ ∀ z:ℝ,0 < z→ z < η→
      ∀ x∈ K,∀ N L:ℝ,|N-N₀ x| < 1→ |z*L-A x| < η→
        H < |N| ∨ J < |L| :=by
  obtain ⟨δ,hδ,haway⟩:=Zon hK hA hN₀ H hturn
  let η:=δ/(2*(J+1))
  have hη:0 < η:=div_pos hδ (by positivity)
  have heq:η*(J+1)=δ/2:=by
    dsimp [η]
    field_simp
  refine ⟨η,hη,?_⟩
  intro z hz hzη x hx N L hN hL
  by_cases hn:H < |N|
  · exact Or.inl hn
  · right
    by_contra hl
    have hn': |N| ≤ H:=le_of_not_gt hn
    have hl': |L| ≤ J:=le_of_not_gt hl
    have hn₀: |N₀ x| ≤ H+1:=by
      have hh:=abs_sub_le (N₀ x) N 0
      simp only [sub_zero,abs_sub_comm] at hh
      linarith
    have ha:=haway x hx hn₀
    have hb: |A x| ≤ |z*L-A x|+z*|L| :=by
      have hh:=abs_sub_le (A x) (z*L) 0
      simpa only [sub_zero,abs_sub_comm,abs_mul,abs_of_pos hz] using hh
    have hmul:=mul_le_mul_of_nonneg_left hl' hz.le
    have hmul':=mul_le_mul_of_nonneg_right hzη.le hJ
    nlinarith
end za2
end SR
end
section
namespace SR
namespace za2
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma ZDZ (sHi K d B T:ℝ)
    (hsHi:0≤ sHi) (hK:0≤ K) (hd:0≤ d) (hB:0≤ B) (hT:0≤ T):
    ∃ J:ℝ,0 < J∧ ∀ n m:E,‖n‖ =1→ ‖m‖ =1→ inner ℝ m n=0→
    ∀ S D N L k t u:ℝ,0 < S→ S≤ sHi→ -K≤ k→ |D| ≤ d→ |N| ≤ B→
      |t| ≤ T→ |u| ≤ T→ J < |L| →
      0 < zo6 n m S D N L k t u∧
      0 < zo6 n m S D N L k u t:=by
  let R:=Real.sqrt (K*(2*T)^2)+1
  have hR:0≤ R:=by dsimp [R]; positivity
  obtain ⟨J,hJ,hproj⟩:=ZD1
    (E:=E) sHi d B T R hsHi hd hB hT hR
  refine ⟨J,hJ,?_⟩
  intro n m hn hm hmn S D N L k t u hS hSmax hk hD hN ht hu hL
  exact ⟨zDI hK hk ht hu
      (hproj n m hn hm hmn S D N L k t u hS hSmax hD hN ht hu hL),
    zDI hK hk hu ht
      (hproj n m hn hm hmn S D N L k u t hS hSmax hD hN hu ht hL)⟩
lemma ZVv (sLo sHi K d T:ℝ)
    (hmin:0 < sLo) (hmax:0 < sHi) (hK:0≤ K) (hd:0≤ d) (hT:0≤ T):
    ∃ H:ℝ,0 < H∧ ∀ B:ℝ,0≤ B→ ∃ J:ℝ,0 < J∧
    ∀ n m:E,‖n‖ =1→ ‖m‖ =1→ inner ℝ m n=0→
    ∀ S D N L k t u:ℝ,sLo≤ S→ S≤ sHi→ -K≤ k→ |D| ≤ d→ |N| ≤ B→
      |t| ≤ T→ |u| ≤ T→ (H < |N| ∨ J < |L|)→
      0 < zo6 n m S D N L k t u∧
      0 < zo6 n m S D N L k u t:=by
  obtain ⟨H,hH,hturn⟩:=ZHs (E:=E) sLo sHi K d T
    hmin hmax hK hd hT
  refine ⟨H,hH,?_⟩
  intro B hB
  obtain ⟨J,hJ,hlong⟩:=ZDZ (E:=E)
    sHi K d B T hmax.le hK hd hB hT
  refine ⟨J,hJ,?_⟩
  intro n m hn hm hmn S D N L k t u hSmin hSmax hk hD hN ht hu halt
  rcases halt with hlargeN | hlargeL
  · exact (hturn n m hn hm hmn S D N L k t u hSmin hSmax hk hD ht hu hlargeN).2.2
  · exact hlong n m hn hm hmn S D N L k t u (hmin.trans_le hSmin)
      hSmax hk hD hN ht hu hlargeL
end za2
end SR
end
section
open Set
namespace SR
namespace za2
variable {E X:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace X]
lemma ZoE (sLo sHi K d T:ℝ)
    (hmin:0 < sLo) (hmax:0 < sHi) (hK:0≤ K) (hd:0≤ d) (hT:0≤ T):
    ∃ H:ℝ,0 < H∧ ∀ (C:Set X),IsCompact C→
    ∀ A N₀:X→ ℝ,Continuous A→ Continuous N₀→
    (∀ x∈ C,A x=0→ H+2 < |N₀ x|)→
    ∃ η:ℝ,0 < η∧ ∀ z:ℝ,0 < z→ z < η→ ∀ x∈ C,
    ∀ n m:E,‖n‖ =1→ ‖m‖ =1→ inner ℝ m n=0→
    ∀ S D N L k t u:ℝ,sLo≤ S→ S≤ sHi→ -K≤ k→ |D| ≤ d→
      |t| ≤ T→ |u| ≤ T→ |N-N₀ x| < η→ |z*L-A x| < η→
      0 < zo6 n m S D N L k t u∧
      0 < zo6 n m S D N L k u t:=by
  obtain ⟨H,hH,hthreshold⟩:=ZVv (E:=E)
    sLo sHi K d T hmin hmax hK hd hT
  refine ⟨H,hH,?_⟩
  intro C hC A N₀ hA hN₀ hturn
  obtain ⟨B,hB⟩:=(hC.image hN₀.abs).bddAbove
  let B₀:=max 0 B
  have hB₀:0≤ B₀:=le_max_left _ _
  have hbound: ∀ x∈ C,|N₀ x| ≤ B₀:=fun x hx=>
    (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  obtain ⟨J,hJ,hcross⟩:=hthreshold (B₀+1) (by positivity)
  obtain ⟨η₀,hη₀,hdichotomy⟩:=zOX hC hA hN₀ H J hJ.le hturn
  refine ⟨min 1 η₀,lt_min (by norm_num) hη₀,?_⟩
  intro z hz hzη x hx n m hn hm hmn S D N L k t u hSmin hSmax hk hD ht hu hN hL
  have hNsmall: |N-N₀ x| < 1:=hN.trans_le (min_le_left _ _)
  have hNbound: |N| ≤ B₀+1:=by
    have ha:=abs_sub_le N (N₀ x) 0
    simp only [sub_zero] at ha
    linarith [hbound x hx]
  apply hcross n m hn hm hmn S D N L k t u hSmin hSmax hk hD hNbound ht hu
  exact hdichotomy z hz (hzη.trans_le (min_le_right _ _)) x hx N L hNsmall
    (hL.trans_le (min_le_right _ _))
end za2
end SR
end
section
namespace SR
namespace za2
lemma ZRh {S D N L k t K:ℝ} (hS:0 < S)
    (hk: -K≤ k) (hN:K < N^2):0 < (zcH S D N L k t).1:=by
  change 0 < (N^2+k+(D+S*t)^2)/S
  exact div_pos (by nlinarith [sq_nonneg (D+S*t)]) hS
lemma ZRi {sLo S D N L k t K d B:ℝ}
    (hmin:0 < sLo) (hS:sLo≤ S) (hK:0≤ K) (hk: -K≤ k)
    (hd: |D| ≤ d) (hB:0≤ B) (hN: |N| ≤ B)
    (hL:2*B*((Real.sqrt K+d)/sLo) < |L|):
    0 < (zcH S D N L k t).1 ∨ (zcH S D N L k t).2≠ 0:=by
  by_cases hp:0 < (zcH S D N L k t).1
  · exact Or.inl hp
  · right
    intro hz
    have hSpos:0 < S:=hmin.trans_le hS
    have hnum:N^2+k+(D+S*t)^2≤ 0:=by
      have hh:(N^2+k+(D+S*t)^2)/S≤ 0:=le_of_not_gt hp
      simpa only [zero_mul] using (div_le_iff₀ hSpos).mp hh
    have hsq:(D+S*t)^2≤ K:=by nlinarith [sq_nonneg N]
    have hsqrt:=Real.sq_sqrt hK
    have habs: |D+S*t| ≤ Real.sqrt K:=by
      apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
      simpa only [sq_abs,hsqrt] using hsq
    have hSt:S*|t| ≤ Real.sqrt K+d:=by
      have hh:=abs_sub_le (D+S*t) 0 D
      simp only [sub_zero,zero_sub,abs_neg,add_sub_cancel_left,abs_mul,abs_of_pos hSpos] at hh
      linarith
    have ht: |t| ≤ (Real.sqrt K+d)/sLo:=by
      apply (le_div_iff₀ hmin).mpr
      nlinarith [mul_le_mul_of_nonneg_right hS (abs_nonneg t)]
    have hLt:L= -(2*N*t):=by
      change L+2*N*t=0 at hz
      linarith
    have hprod: |L| ≤ 2*B*((Real.sqrt K+d)/sLo):=by
      rw [hLt,abs_neg,abs_mul,abs_mul]
      norm_num only [show |(2:ℝ)| =2 by norm_num]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hN (by norm_num)) ht
        (abs_nonneg _) (by positivity)
    linarith
lemma ZMk {S D N L k b t:ℝ} (hS:S≠ 0):
    zis S D N L k b (b*t)=b^2 • zcH S D N L k t:=by
  ext <;> dsimp [zis,frameXX,frameXY,frameYY,zcH] <;>
    field_simp <;> ring
lemma ZMm {S D N L k c:ℝ} (hS:0 < S) (hc:c≠ 0):
    0 < (zis S D N L k 0 c).1:=by
  have h:=Zdx (D:=D) (N:=N) (L:=L) (k:=k)
    (b:=0) (c:=c) hS.ne'
  have hsq:0 < (S*c)^2:=sq_pos_of_ne_zero (mul_ne_zero hS.ne' hc)
  simp only [mul_zero,zero_add,zero_pow (by norm_num:2≠ 0),mul_zero,add_zero] at h
  nlinarith
lemma ZMj {S D N L k b c:ℝ} (hS:0 < S)
    (hv:b≠ 0 ∨ c≠ 0)
    (hslopes: ∀ t:ℝ,0 < (zcH S D N L k t).1 ∨
      (zcH S D N L k t).2≠ 0):
    0 < (zis S D N L k b c).1 ∨
      (zis S D N L k b c).2≠ 0:=by
  by_cases hb:b=0
  · subst b
    exact Or.inl (ZMm hS (hv.resolve_left (by simp)))
  · have hc:b*(c/b)=c:=by field_simp
    rw [← hc,ZMk hS.ne']
    rcases hslopes (c/b) with hp | hz
    · exact Or.inl (mul_pos (sq_pos_of_ne_zero hb) hp)
    · exact Or.inr (mul_ne_zero (pow_ne_zero 2 hb) hz)
end za2
end SR
end
section
open Set
namespace SR
namespace za2
lemma ZMh {S D N L k b c:ℝ} (hS:0 < S)
    (hcollar:0 < (D*b+S*c)^2+k*b^2):
    0 < (zis S D N L k b c).1:=by
  have hid:=Zdx (D:=D) (N:=N) (L:=L) (k:=k)
    (b:=b) (c:=c) hS.ne'
  nlinarith [mul_nonneg (sq_nonneg N) (sq_nonneg b)]
lemma ZoF {X:Type*} [TopologicalSpace X]
    (sLo K d:ℝ) (hmin:0 < sLo) (hK:0≤ K) (hd:0≤ d):
    ∃ H:ℝ,0 < H∧ ∀ C:Set X,IsCompact C→
    ∀ A N₀:X→ ℝ,Continuous A→ Continuous N₀→
    (∀ x∈ C,A x=0→ H+2 < |N₀ x|)→
    ∃ η:ℝ,0 < η∧ ∀ z:ℝ,0 < z→ z < η→ ∀ x∈ C,
    ∀ S D N L k b c:ℝ,sLo≤ S→ -K≤ k→ |D| ≤ d→
      (b≠ 0 ∨ c≠ 0)→ |N-N₀ x| < η→ |z*L-A x| < η→
      0 < (zis S D N L k b c).1 ∨
        (zis S D N L k b c).2≠ 0:=by
  let H:=K+2
  refine ⟨H,by dsimp [H]; positivity,?_⟩
  intro C hC A N₀ hA hN₀ hturn
  obtain ⟨B,hB⟩:=(hC.image hN₀.abs).bddAbove
  let B₀:=max 0 B+1
  have hB₀:0≤ B₀:=by dsimp [B₀]; positivity
  have hbound: ∀ x∈ C,|N₀ x| ≤ max 0 B:=fun x hx=>
    (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  let J:=2*B₀*((Real.sqrt K+d)/sLo)+1
  have hJ:0 < J:=by dsimp [J]; positivity
  obtain ⟨η₀,hη₀,halt⟩:=zOX hC hA hN₀ H J hJ.le hturn
  refine ⟨min 1 η₀,lt_min (by norm_num) hη₀,?_⟩
  intro z hz hzη x hx S D N L k b c hS hk hD hv hN hL
  have hNsmall: |N-N₀ x| < 1:=hN.trans_le (min_le_left _ _)
  have hNbound: |N| ≤ B₀:=by
    have hh:=abs_sub_le N (N₀ x) 0
    simp only [sub_zero] at hh
    dsimp [B₀]
    linarith [hbound x hx]
  apply ZMj (hmin.trans_le hS) hv
  intro t
  rcases halt z hz (hzη.trans_le (min_le_right _ _)) x hx N L hNsmall
      (hL.trans_le (min_le_right _ _)) with hlargeN | hlargeL
  · apply Or.inl
    apply ZRh (hmin.trans_le hS) hk
    dsimp [H] at hlargeN
    nlinarith [sq_abs N,abs_nonneg N]
  · exact ZRi hmin hS hK hk hD hB₀ hNbound
      (by dsimp [J] at hlargeL; linarith)
end za2
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace za2
open SM RM
lemma zkc (v w:RVec 4):
    inner ℝ (sC.symm v) (sC.symm w)=v ⬝ᵥ w:=by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (zeQ (sC.symm v) (sC.symm w)).symm
lemma zxS {v:RVec 4} (hv:v ⬝ᵥ v=1):
    ‖sC.symm v‖ =1:=by
  have h:=zkc v v
  rw [real_inner_self_eq_norm_sq,hv] at h
  nlinarith [norm_nonneg (sC.symm v)]
namespace zkn
variable {F:RField 4} {p:Base} {k:ℝ} (d:zkn F p k)
lemma Zdw (hF:ContDiff ℝ ∞ F) (b c:ℝ):
    zaf F (b,c) (b,c) p=
      (zis d.S d.D d.N d.L k b c).1 • d.n+
        (zis d.S d.D d.N d.L k b c).2 • d.m:=by
  rw [zoi hF]
  simp only [zak,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    d.xx,d.xy,d.yy]
  ext j
  simp only [zis,frameXX,frameXY,frameYY,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma Zdy (hF:ContDiff ℝ ∞ F) (b c:ℝ):
    sC.symm (zaf F (b,c) (b,c) p)=
      zcg (sC.symm d.n) (sC.symm d.m)
        (zis d.S d.D d.N d.L k b c):=by
  rw [d.Zdw hF]
  simp only [map_add,map_smul,zcg]
lemma zBB (hF:ContDiff ℝ ∞ F) (t:ℝ):
    sC.symm (zaf F (1,t) (1,t) p)=
      zcg (sC.symm d.n) (sC.symm d.m)
        (zcH d.S d.D d.N d.L k t):=by
  rw [d.Zdy hF,ZMl d.size_pos.ne']
lemma ZFn (hF:ContDiff ℝ ∞ F) (t u:ℝ):
    sC.symm (zaf F (1,t) (1,u) p)=
      zcg (sC.symm d.n) (sC.symm d.m)
        (zhA d.S d.D d.N d.L k t u):=by
  have hvec:zaf F (1,t) (1,u) p=
      (zhA d.S d.D d.N d.L k t u).1 • d.n+
        (zhA d.S d.D d.N d.L k t u).2 • d.m:=by
    rw [zoi hF]
    simp only [zak,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
      d.xx,d.xy,d.yy]
    ext j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,zhA]
    field_simp [d.size_pos.ne']
    ring
  rw [hvec]
  simp only [map_add,map_smul,zcg]
end zkn
end za2
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace za2
open SM RM VF
lemma ZSi (v:RVec 4):
    ‖sC.symm v‖ =Real.sqrt (v ⬝ᵥ v):=by
  rw [← zkc,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
lemma Zgr (v:RVec 4):
    sC.symm (normalize v)=‖sC.symm v‖⁻¹ • sC.symm v:=by
  simp only [VF.normalize,map_smul,ZSi]
namespace zkn
variable {F:RField 4} {p:Base} {k:ℝ} (d:zkn F p k)
lemma Zbm (hF:ContDiff ℝ ∞ F) (κ t u:ℝ)
    (hk:k=κ*NF.gramDet (zaa dx F p) (zaa dy F p)):
    zbs F (1,t) (1,u) p κ=
      zo6 (sC.symm d.n) (sC.symm d.m)
        d.S d.D d.N d.L k t u:=by
  have hg:NF.gramDet (zaa (1,t) F p) (zaa (1,u) F p)=
      (u-t)^2*NF.gramDet (zaa dx F p) (zaa dy F p):=by
    rw [zh1 F (1,t),zh1 F (1,u)]
    simpa only [one_mul,mul_one] using zuc (zaa dx F p)
      (zaa dy F p) 1 t 1 u
  unfold zbs
  rw [← zkc,Zgr,
    d.ZFn hF,d.zBB hF,hg]
  unfold zo6
  congr 1
  rw [hk]
  ring
end zkn
end za2
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace za2
open SM RM VF
lemma Zzn {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n m:E} (hn:‖n‖ =1) (hm:‖m‖ =1) (hmn:inner ℝ m n=0)
    {v:ℝ × ℝ} (hv:0 < v.1 ∨ v.2≠ 0):
    zcg n m v≠ 0∧‖zcg n m v‖⁻¹ • zcg n m v≠ -n:=by
  let P:=zcg n m v
  have hfirst:inner ℝ P n=v.1:=zEk hn hmn v
  have hsecond:inner ℝ P m=v.2:=zEl hm hmn v
  have hP:P≠ 0:=by
    intro hz
    rw [hz,inner_zero_left] at hfirst hsecond
    rcases hv with hp | hs
    · linarith
    · exact hs hsecond.symm
  refine ⟨hP,?_⟩
  intro heq
  have hscale:‖P‖ • (‖P‖⁻¹ • P)=P:=by
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hP),one_smul]
  have hPeq:P=(-‖P‖) • n:=by
    rw [heq] at hscale
    simpa only [smul_neg,neg_smul] using hscale.symm
  have hnm:inner ℝ n m=0:=by rw [real_inner_comm]; exact hmn
  rw [hPeq,real_inner_smul_left,real_inner_self_eq_norm_sq,hn,one_pow,mul_one] at hfirst
  rw [hPeq,real_inner_smul_left,hnm,mul_zero] at hsecond
  rcases hv with hp | hs
  · linarith [norm_nonneg P]
  · exact hs hsecond.symm
namespace zkn
variable {F:RField 4} {p:Base} {k:ℝ} (d:zkn F p k)
lemma zQX (hF:ContDiff ℝ ∞ F) (b c:ℝ)
    (hcomp:0 < (zis d.S d.D d.N d.L k b c).1 ∨
      (zis d.S d.D d.N d.L k b c).2≠ 0):
    zaf F (b,c) (b,c) p≠ 0∧
      normalize (zaf F (b,c) (b,c) p)≠ -d.n:=by
  have hmn:inner ℝ (sC.symm d.m) (sC.symm d.n)=0:=by
    rw [zkc,dotProduct_comm]
    exact d.orthogonal
  obtain ⟨hneq,hanti⟩:=Zzn
    (zxS d.unit_n) (zxS d.unit_m) hmn hcomp
  rw [← d.Zdy hF b c] at hneq hanti
  constructor
  · intro hz
    rw [hz,map_zero] at hneq
    exact hneq rfl
  · intro heq
    apply hanti
    have he:=congrArg sC.symm heq
    simpa only [Zgr,map_neg] using he
end zkn
end za2
end SR
end
section
namespace SR
namespace za2
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma Zat {n m:E} (hn:‖n‖ =1) (hm:‖m‖ =1)
    {S D N L k t u sHi d T:ℝ} (hS:0 < S) (hShi:S≤ sHi)
    (hD: |D| ≤ d) (ht: |t| ≤ T) (hu: |u| ≤ T):
    ‖zcg n m (zhA S D N L k t u)-
      zcg n m (zcH S D N L k t)‖ ≤ 2*T*(d+sHi*T+|N|):=by
  rw [← zLj,zMq hS.ne',zLi,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (zLh hn hm _) (abs_nonneg _)).trans
    (zKd hS.le hShi hD ht hu)
lemma ZRg (S D N L k t u:ℝ):
    zhA S D N L k t u=zhA S D N L k u t:=by
  ext <;> dsimp [zhA] <;> ring
lemma ZMg {n m:E} (hn:‖n‖ =1) (hm:‖m‖ =1)
    {S D N L k t u sHi d T:ℝ} (hS:0 < S) (hShi:S≤ sHi)
    (hD: |D| ≤ d) (ht: |t| ≤ T) (hu: |u| ≤ T):
    ‖zcg n m (zcH S D N L k u)-
      zcg n m (zcH S D N L k t)‖ ≤ 4*T*(d+sHi*T+|N|):=by
  let P:=zcg n m (zcH S D N L k t)
  let Q:=zcg n m (zcH S D N L k u)
  let Z:=zcg n m (zhA S D N L k t u)
  have hP:‖Z-P‖ ≤ 2*T*(d+sHi*T+|N|):=Zat hn hm hS hShi hD ht hu
  have hQ:‖Z-Q‖ ≤ 2*T*(d+sHi*T+|N|):=by
    dsimp [Z,Q]
    rw [ZRg]
    exact Zat hn hm hS hShi hD hu ht
  have hsplit:Q-P=(Q-Z)+(Z-P):=by abel
  have hh:=norm_add_le (Q-Z) (Z-P)
  rw [← hsplit,norm_sub_rev Q Z] at hh
  change ‖Q-P‖ ≤ _
  linarith
lemma ZBE {P Q:E} (h:‖Q-P‖ < ‖P‖):
    0 < inner ℝ P Q:=by
  have hP:P≠ 0:=by intro hz; rw [hz,norm_zero] at h; exact (not_lt_of_ge (norm_nonneg _) h)
  have hb:=zMp (Z:=Q) hP
  have hp:0 < inner ℝ Q (‖P‖⁻¹ • P):=by linarith
  rw [real_inner_smul_right] at hp
  have hi:0 < ‖P‖⁻¹:=inv_pos.mpr (norm_pos_iff.mpr hP)
  rw [real_inner_comm]
  nlinarith
lemma zV3 {N t B T:ℝ} (hB:0≤ B) (hN: |N| ≤ B) (ht: |t| ≤ T):
    |2*N*t| ≤ 2*B*T:=by
  simp only [abs_mul,show |(2:ℝ)| =2 by norm_num]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hN (by norm_num)) ht
    (abs_nonneg _) (by positivity)
lemma ZDY (sHi d B T:ℝ) (hsHi:0≤ sHi)
    (hd:0≤ d) (hB:0≤ B) (hT:0≤ T):
    ∃ J:ℝ,0 < J∧ ∀ n m:E,‖n‖ =1→ ‖m‖ =1→ inner ℝ m n=0→
    ∀ S D N L k t u:ℝ,0 < S→ S≤ sHi→ |D| ≤ d→ |N| ≤ B→
      |t| ≤ T→ |u| ≤ T→ J < |L| →
      let P:=zcg n m (zcH S D N L k t)
      let Q:=zcg n m (zcH S D N L k u)
      0 < inner ℝ P Q∧ ∃ w:E,inner ℝ n w=0∧0 < inner ℝ P w∧0 < inner ℝ Q w:=by
  let J:=2*B*T+4*T*(d+sHi*T+B)+1
  have hJ:0 < J:=by dsimp [J]; positivity
  refine ⟨J,hJ,?_⟩
  intro n m hn hm hmn S D N L k t u hS hShi hD hN ht hu hL
  dsimp only
  let P:=zcg n m (zcH S D N L k t)
  let Q:=zcg n m (zcH S D N L k u)
  have hpn:=zZW (S:=S) (D:=D) (N:=N) (L:=L) (k:=k) hm hmn hB hN ht
  have hdiff:=ZMg (N:=N) (L:=L) (k:=k) hn hm hS hShi hD ht hu
  have hdiff':‖Q-P‖ ≤ 4*T*(d+sHi*T+B):=hdiff.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hN) (by positivity))
  have hnear:‖Q-P‖ < ‖P‖ :=by dsimp [J] at hL; linarith
  refine ⟨ZBE hnear,?_⟩
  have htm:inner ℝ P m=L+2*N*t:=zEl hm hmn _
  have hum:inner ℝ Q m=L+2*N*u:=zEl hm hmn _
  have htb:=abs_le.mp (zV3 hB hN ht)
  have hub:=abs_le.mp (zV3 hB hN hu)
  have hbig:2*B*T < |L| :=by
    dsimp [J] at hL
    have hh:0≤ 4*T*(d+sHi*T+B):=by positivity
    linarith
  have hnm:inner ℝ n m=0:=by rw [real_inner_comm]; exact hmn
  by_cases hL0:0≤ L
  · refine ⟨m,hnm,?_,?_⟩
    · change 0 < inner ℝ P m
      change inner ℝ P m=L+2*N*t at htm
      rw [abs_of_nonneg hL0] at hbig
      linarith
    · change 0 < inner ℝ Q m
      change inner ℝ Q m=L+2*N*u at hum
      rw [abs_of_nonneg hL0] at hbig
      linarith
  · refine ⟨-m,by simp [hnm],?_,?_⟩
    · change 0 < inner ℝ P (-m)
      change inner ℝ P m=L+2*N*t at htm
      rw [inner_neg_right]
      rw [abs_of_neg (lt_of_not_ge hL0)] at hbig
      linarith
    · change 0 < inner ℝ Q (-m)
      change inner ℝ Q m=L+2*N*u at hum
      rw [inner_neg_right]
      rw [abs_of_neg (lt_of_not_ge hL0)] at hbig
      linarith
end za2
end SR
end
section
open Set
namespace SR
namespace za2
variable {E X:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace X]
lemma ZoD (sLo sHi K d T:ℝ)
    (hsLo:0 < sLo) (hsHi:0 < sHi) (hK:0≤ K) (hd:0≤ d) (hT:0≤ T):
    ∃ H:ℝ,0 < H∧ ∀ C:Set X,IsCompact C→
      ∀ A N₀:X→ ℝ,Continuous A→ Continuous N₀→
      (∀ x∈ C,A x=0→ H+2 < |N₀ x|)→
      ∃ η:ℝ,0 < η∧ ∀ z:ℝ,0 < z→ z < η→ ∀ x∈ C,
      ∀ n m:E,‖n‖ =1→ ‖m‖ =1→ inner ℝ m n=0→
      ∀ S D N L k t u:ℝ,sLo≤ S→ S≤ sHi→ -K≤ k→ |D| ≤ d→
      |t| ≤ T→ |u| ≤ T→ |N-N₀ x| < η→ |z*L-A x| < η→
      let P:=zcg n m (zcH S D N L k t)
      let Q:=zcg n m (zcH S D N L k u)
      (0 < inner ℝ P n∧0 < inner ℝ Q n) ∨
        (0 < inner ℝ P Q∧ ∃ w:E,
          inner ℝ n w=0∧0 < inner ℝ P w∧0 < inner ℝ Q w):=by
  obtain ⟨H,hH,htransverse⟩:=Zh6 (E:=E)
    sLo sHi K d T 0 hsLo hsHi hK hd hT le_rfl
  refine ⟨H,hH,?_⟩
  intro C hC A N₀ hA hN₀ hturn
  obtain ⟨B,hB⟩:=(hC.image hN₀.abs).bddAbove
  let B₀:=max 0 B+1
  have hB₀:0≤ B₀:=by dsimp [B₀]; positivity
  have hbound: ∀ x∈ C,|N₀ x| ≤ max 0 B:=fun x hx=>
    (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  obtain ⟨J,hJ,hlong⟩:=ZDY (E:=E)
    sHi d B₀ T hsHi.le hd hB₀ hT
  obtain ⟨η₀,hη₀,halt⟩:=zOX hC hA hN₀ H J hJ.le hturn
  refine ⟨min 1 η₀,lt_min zero_lt_one hη₀,?_⟩
  intro z hz hzη x hx n m hn hm hmn S D N L k t u hS hShi hk hD ht hu hN hL
  dsimp only
  have hNsmall: |N-N₀ x| < 1:=hN.trans_le (min_le_left _ _)
  have hNbound: |N| ≤ B₀:=by
    have hh:=abs_sub_le N (N₀ x) 0
    simp only [sub_zero] at hh
    dsimp [B₀]
    linarith [hbound x hx]
  rcases halt z hz (hzη.trans_le (min_le_right _ _)) x hx N L hNsmall
      (hL.trans_le (min_le_right _ _)) with hlargeN | hlargeL
  · left
    rw [zEk hn hmn,zEk hn hmn]
    exact ⟨(htransverse n m hn hm hmn S D N L k t u hS hShi hk hD ht hu hlargeN).1,
      (htransverse n m hn hm hmn S D N L k u t hS hShi hk hD hu ht hlargeN).1⟩
  · right
    exact hlong n m hn hm hmn S D N L k t u (hsLo.trans_le hS) hShi hD hNbound ht hu hlargeL
end za2
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace za2
open SM RM NF VF
lemma zNL (H J:zbI) (i:Fin 4):
    |zbE H i-zbE J i| ≤
      ‖zjA H-zjA J‖ :=by
  have h:=(norm_le_pi_norm ((zjA H-zjA J).2) i).trans
    (norm_snd_le (zjA H-zjA J))
  simpa only [zjA,Prod.snd_sub,Pi.sub_apply,Real.norm_eq_abs] using h
variable {X:Type*} [TopologicalSpace X] [CompactSpace X]
lemma Zoi (sLo sHi K d T:ℝ)
    (hsLo:0 < sLo) (hsHi:0 < sHi) (hK:0≤ K) (hd:0≤ d) (hT:0≤ T):
    ∃ H:ℝ,0 < H∧ ∀ J:X→ zbI,Continuous J→
      (∀ x,J x∈ zcG)→
      (∀ x,sLo≤ zbE (J x) 0)→
      (∀ x,zbE (J x) 0≤ sHi)→
      (∀ x,|zbE (J x) 1| ≤ d)→
      (∀ x,zbE (J x) 3=0→ H+2 < |zbE (J x) 2|)→
      ∃ η:ℝ,0 < η∧ ∀ z:ℝ,0 < z→ z < η→ ∀ x:X,
      ∀ F:RField 4,ContDiff ℝ ∞ F→ ∀ p:Base,
      ‖zaO F z p-J x‖ < η→
      ∀ κ:ℝ,
      zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p=
        κ*gramDet (zaa dx F p) (zaa dy F p)→
      -K≤ zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p→
      ∀ t u:ℝ,|t| ≤ T→ |u| ≤ T→
        0 < zbs F (1,t) (1,u) p κ∧
        0 < zbs F (1,u) (1,t) p κ:=by
  obtain ⟨H,hH,hcross⟩:=ZoE (E:=Space) (X:=X)
    (sLo/2) (sHi+1) K (d+1) T (half_pos hsLo) (by linarith) hK (by linarith) hT
  refine ⟨H,hH,?_⟩
  intro J hJ hreg hlo hhi hD hturn
  have hc:Continuous (fun x=>zbE (J x)):=by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (zyV (hreg x)).continuousAt.comp hJ.continuousAt
  let A:X→ ℝ:=fun x=>zbE (J x) 3
  let N₀:X→ ℝ:=fun x=>zbE (J x) 2
  have hA:Continuous A:=(continuous_apply 3).comp hc
  have hN₀:Continuous N₀:=(continuous_apply 2).comp hc
  obtain ⟨η₀,hη₀,hpreserve⟩:=hcross univ isCompact_univ A N₀ hA hN₀
    (fun x _ hx=>hturn x hx)
  let ε:=min 1 (min (sLo/2) η₀)
  have hε:0 < ε:=lt_min zero_lt_one (lt_min (half_pos hsLo) hη₀)
  obtain ⟨δ,hδ,hprofile⟩:=zvY
    (isCompact_univ.image hJ) (by rintro _ ⟨x,_,rfl⟩; exact hreg x) ε hε
  refine ⟨min δ η₀,lt_min hδ hη₀,?_⟩
  intro z hz hzη x F hF p herror κ hk hcurv t u ht hu
  obtain ⟨hactual,hnear⟩:=hprofile (J x) (mem_image_of_mem J (mem_univ x))
    (zaO F z p) (herror.trans_le (min_le_left _ _))
  obtain ⟨f,hn,hm,hcoef⟩:=zD9 hF z p hactual
  have hdiff (j:Fin 4):
      |(![f.S,f.D,f.N,z*f.L] j)-zbE (J x) j| < ε:=by
    rw [← hcoef]
    exact (zNL _ _ j).trans_lt hnear
  have hS: |f.S-zbE (J x) 0| < ε:=by simpa using hdiff 0
  have hD': |f.D-zbE (J x) 1| < ε:=by simpa using hdiff 1
  have hN: |f.N-N₀ x| < η₀:=by
    exact (show |f.N-N₀ x| < ε by simpa [N₀] using hdiff 2).trans_le
      ((min_le_right 1 _).trans (min_le_right _ _))
  have hL: |z*f.L-A x| < η₀:=by
    exact (show |z*f.L-A x| < ε by simpa [A] using hdiff 3).trans_le
      ((min_le_right 1 _).trans (min_le_right _ _))
  have hεone:ε≤ 1:=min_le_left _ _
  have hεS:ε≤ sLo/2:=(min_le_right 1 _).trans (min_le_left _ _)
  have hsmin:sLo/2≤ f.S:=by
    have hh:=(abs_lt.mp hS).1
    linarith [hlo x]
  have hsmax:f.S≤ sHi+1:=by
    have hh:=(abs_lt.mp hS).2
    linarith [hhi x]
  have hdbound: |f.D| ≤ d+1:=by
    have hh:=abs_sub_le f.D (zbE (J x) 1) 0
    simp only [sub_zero] at hh
    linarith [hD x]
  have hmn:inner ℝ (sC.symm f.m) (sC.symm f.n)=0:=by
    rw [zkc,dotProduct_comm]
    exact f.orthogonal
  have hh:=hpreserve z hz (hzη.trans_le (min_le_right _ _)) x (mem_univ x)
    (sC.symm f.n) (sC.symm f.m)
    (zxS f.unit_n) (zxS f.unit_m) hmn
    f.S f.D f.N f.L _ t u hsmin hsmax hcurv hdbound ht hu hN hL
  rw [f.Zbm hF κ t u hk,f.Zbm hF κ u t hk]
  exact hh
end za2
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace za2
open SM RM NF VF
variable {X:Type*} [TopologicalSpace X] [CompactSpace X]
lemma Zoh (sLo sHi K d T:ℝ)
    (hsLo:0 < sLo) (hsHi:0 < sHi) (hK:0≤ K) (hd:0≤ d) (hT:0≤ T):
    ∃ H:ℝ,0 < H∧ ∀ J:X→ zbI,Continuous J→
      (∀ x,J x∈ zcG)→
      (∀ x,sLo≤ zbE (J x) 0)→
      (∀ x,zbE (J x) 0≤ sHi)→
      (∀ x,|zbE (J x) 1| ≤ d)→
      (∀ x,zbE (J x) 3=0→ H+2 < |zbE (J x) 2|)→
      ∃ η:ℝ,0 < η∧ ∀ z:ℝ,0 < z→ z < η→ ∀ x:X,
      ∀ F:RField 4,ContDiff ℝ ∞ F→ ∀ p:Base,
      ‖zaO F z p-J x‖ < η→
      -K≤ zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p→
      ∀ t u:ℝ,|t| ≤ T→ |u| ≤ T→
        (0 < zaf F (1,t) (1,t) p ⬝ᵥ zbt (zaO F z p)∧
         0 < zaf F (1,u) (1,u) p ⬝ᵥ zbt (zaO F z p)) ∨
        (0 < zaf F (1,t) (1,t) p ⬝ᵥ zaf F (1,u) (1,u) p∧
          ∃ w:Vec,zbt (zaO F z p) ⬝ᵥ w=0∧
            0 < zaf F (1,t) (1,t) p ⬝ᵥ w∧
            0 < zaf F (1,u) (1,u) p ⬝ᵥ w):=by
  obtain ⟨H,hH,hcross⟩:=ZoD (E:=Space) (X:=X)
    (sLo/2) (sHi+1) K (d+1) T (half_pos hsLo) (by linarith) hK (by linarith) hT
  refine ⟨H,hH,?_⟩
  intro J hJ hreg hlo hhi hD hturn
  have hc:Continuous (fun x=>zbE (J x)):=by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (zyV (hreg x)).continuousAt.comp hJ.continuousAt
  let A:X→ ℝ:=fun x=>zbE (J x) 3
  let N₀:X→ ℝ:=fun x=>zbE (J x) 2
  have hA:Continuous A:=(continuous_apply 3).comp hc
  have hN₀:Continuous N₀:=(continuous_apply 2).comp hc
  obtain ⟨η₀,hη₀,hpreserve⟩:=hcross univ isCompact_univ A N₀ hA hN₀
    (fun x _ hx=>hturn x hx)
  let ε:=min 1 (min (sLo/2) η₀)
  have hε:0 < ε:=lt_min zero_lt_one (lt_min (half_pos hsLo) hη₀)
  obtain ⟨δ,hδ,hprofile⟩:=zvY
    (isCompact_univ.image hJ) (by rintro _ ⟨x,_,rfl⟩; exact hreg x) ε hε
  refine ⟨min δ η₀,lt_min hδ hη₀,?_⟩
  intro z hz hzη x F hF p herror hcurv t u ht hu
  obtain ⟨hactual,hnear⟩:=hprofile (J x) (mem_image_of_mem J (mem_univ x))
    (zaO F z p) (herror.trans_le (min_le_left _ _))
  obtain ⟨f,hn,hm,hcoef⟩:=zD9 hF z p hactual
  have hdiff (j:Fin 4):
      |(![f.S,f.D,f.N,z*f.L] j)-zbE (J x) j| < ε:=by
    rw [← hcoef]
    exact (zNL _ _ j).trans_lt hnear
  have hS: |f.S-zbE (J x) 0| < ε:=by simpa using hdiff 0
  have hD': |f.D-zbE (J x) 1| < ε:=by simpa using hdiff 1
  have hN: |f.N-N₀ x| < η₀:=by
    exact (show |f.N-N₀ x| < ε by simpa [N₀] using hdiff 2).trans_le
      ((min_le_right 1 _).trans (min_le_right _ _))
  have hL: |z*f.L-A x| < η₀:=by
    exact (show |z*f.L-A x| < ε by simpa [A] using hdiff 3).trans_le
      ((min_le_right 1 _).trans (min_le_right _ _))
  have hεone:ε≤ 1:=min_le_left _ _
  have hεS:ε≤ sLo/2:=(min_le_right 1 _).trans (min_le_left _ _)
  have hsmin:sLo/2≤ f.S:=by
    have hh:=(abs_lt.mp hS).1
    linarith [hlo x]
  have hsmax:f.S≤ sHi+1:=by
    have hh:=(abs_lt.mp hS).2
    linarith [hhi x]
  have hdbound: |f.D| ≤ d+1:=by
    have hh:=abs_sub_le f.D (zbE (J x) 1) 0
    simp only [sub_zero] at hh
    linarith [hD x]
  have hmn:inner ℝ (sC.symm f.m) (sC.symm f.n)=0:=by
    rw [zkc,dotProduct_comm]
    exact f.orthogonal
  have hh:=hpreserve z hz (hzη.trans_le (min_le_right _ _)) x (mem_univ x)
    (sC.symm f.n) (sC.symm f.m)
    (zxS f.unit_n) (zxS f.unit_m) hmn
    f.S f.D f.N f.L _ t u hsmin hsmax hcurv hdbound ht hu hN hL
  rw [← f.zBB hF t,← f.zBB hF u] at hh
  rcases hh with hpos | ⟨hpq,w,hnw,hpw,hqw⟩
  · left
    simpa only [zkc,hn] using hpos
  · right
    refine ⟨by simpa only [zkc] using hpq,sC w,?_,?_,?_⟩
    · rw [← hn]
      simpa only [← zkc,ContinuousLinearEquiv.symm_apply_apply] using hnw
    · simpa only [← zkc,ContinuousLinearEquiv.symm_apply_apply] using hpw
    · simpa only [← zkc,ContinuousLinearEquiv.symm_apply_apply] using hqw
end za2
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace za2
open SM
lemma zSB {U K:Set Base} (hU:IsOpen U) (hKU:K ⊆ U)
    {α:Base × ℝ→ ℝ} (hα:ContDiffOn ℝ ∞ α (U ×ˢ univ))
    (hper: ∀ x∈ U,Function.Periodic (fun t=>α (x,t)) 1)
    {τ:Base→ ℝ} {Λ:ℝ}
    (hturn: ∀ x∈ K,∀ t∈ Ico (0:ℝ) 1,
      deriv (fun s=>α (x,s)) t=0↔t=0 ∨ t=τ x)
    (hlarge: ∀ x∈ K,
      Λ < fderiv ℝ (fun y=>α (y,0)) x dy∧
      Λ < fderiv ℝ (fun y=>α (y,τ x)) x dy):
    ∀ x∈ K,∀ t∈ Icc (0:ℝ) 1,
      fderiv ℝ α (x,t) (0,1)=0→ Λ < fderiv ℝ α (x,t) (dy,0):=by
  intro x hx t ht hz
  have hxU:=hKU hx
  have hs (t:ℝ):fderiv ℝ (fun y=>α (y,t)) x dy=fderiv ℝ α (x,t) (dy,0):=
    zEe
      ((hα.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hxU,mem_univ t⟩)).differentiableAt (by simp)) dy
  rw [← hs]
  rcases lt_or_eq_of_le ht.2 with ht1 | rfl
  · have hd:deriv (fun s=>α (x,s)) t=0:=by
      rw [(zeT.zji hU hα hxU t).deriv]
      exact hz
    rcases (hturn x hx t ⟨ht.1,ht1⟩).mp hd with rfl | rfl
    · exact (hlarge x hx).1
    · exact (hlarge x hx).2
  · have he:(fun y=>α (y,1))=ᶠ[𝓝 x] (fun y=>α (y,0)):=by
      filter_upwards [hU.mem_nhds hxU] with y hy
      simpa only [zero_add] using hper y hy 0
    rw [he.fderiv_eq]
    exact (hlarge x hx).1
end za2
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace SV
namespace Loop
open RM JP
variable {O:TopologicalSpace.Opens LowJet}
public def restrict (l:SV.Loop O) (V:TopologicalSpace.Opens LowJet)
    (hVO:(V:Set LowJet) ⊆ O):SV.Loop V where
  amplitude:=l.amplitude
  smoothAmplitude:=l.smoothAmplitude.mono hVO
  velocity:=l.velocity
  smoothVelocity:=l.smoothVelocity.mono (Set.prod_mono hVO Subset.rfl)
  periodic J hJ:=l.periodic J (hVO hJ)
  gram_ne J hJ:=l.gram_ne J (hVO hJ)
  nonzero J hJ:=l.nonzero J (hVO hJ)
  perpY J hJ:=l.perpY J (hVO hJ)
  perpC J hJ:=l.perpC J (hVO hJ)
  length J hJ:=l.length J (hVO hJ)
  mean J hJ:=l.mean J (hVO hJ)
lemma ZPv (l:SV.Loop O)
    (V:TopologicalSpace.Opens LowJet) (hVO:(V:Set LowJet) ⊆ O)
    {a:Base→ ℝ} (ha:l.zdG a):
    (l.restrict V hVO).zdG a:=fun J hJ=>ha J (hVO hJ)
lemma ZeR (l:SV.Loop O)
    {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    {Q W:Set LowJet} (hQ:Q ⊆ O) (hW:IsOpen W)
    (hQW: ∀ J∈ Q,a (zdJ J)=0→ J∈ W)
    (hzero: ∀ J∈ W,a (zdJ J)=0→ ∀ t,l.velocity (J,t)=normal J):
    ∃ V:TopologicalSpace.Opens LowJet,Q ⊆ V∧(V:Set LowJet) ⊆ O∧
      ∃ l':SV.Loop V,l'.zdG a∧
        (l'.velocity=l.velocity)∧
        ∀ J∈ V,a (zdJ J)=0→ ∀ t,l'.velocity (J,t)=normal J:=by
  let C:Set LowJet:={J | a (zdJ J)≠ 0} ∪ W
  have hC:IsOpen C:=(isClosed_eq ((ha.comp zdJ.contDiff).continuous)
    continuous_const).isOpen_compl.union hW
  let V:TopologicalSpace.Opens LowJet:=⟨(O:Set LowJet) ∩ C,O.isOpen.inter hC⟩
  have hVO:(V:Set LowJet) ⊆ O:=inter_subset_left
  refine ⟨V,?_,hVO,l.restrict V hVO,l.ZPv V hVO hamp,rfl,?_⟩
  · intro J hJ
    refine ⟨hQ hJ,?_⟩
    by_cases hz:a (zdJ J)=0
    · exact Or.inr (hQW J hJ hz)
    · exact Or.inl hz
  · intro J hJ hz t
    have hJW:J∈ W:=hJ.2.resolve_left (not_not_intro hz)
    exact hzero J hJW hz t
end Loop
end SV
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace SV
open SM RM VF NF za2
lemma ZTe {F n:Base→ Vec} {a:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (ha:ContDiff ℝ ∞ a)
    {U:Set Base} {Ω Z:TopologicalSpace.Opens zbo}
    (hΩ:(Ω:Set zbo) ⊆ zkZ U n a)
    (hZΩ:(Z:Set zbo) ⊆ Ω)
    {e₁ e₂:zbo→ Vec} (h₁:ContDiffOn ℝ ∞ e₁ Ω) (h₂:ContDiffOn ℝ ∞ e₂ Ω)
    (hframe: ∀ j∈ Ω,e₁ j ⬝ᵥ e₁ j=1∧e₂ j ⬝ᵥ e₂ j=1∧e₁ j ⬝ᵥ e₂ j=0∧
      j.2 1 ⬝ᵥ e₁ j=0∧j.2 4 ⬝ᵥ e₁ j=0∧j.2 1 ⬝ᵥ e₂ j=0∧j.2 4 ⬝ᵥ e₂ j=0)
    {α:zbo × ℝ→ ℝ} (hα:ContDiffOn ℝ ∞ α (Z ×ˢ univ))
    {x:Base} (hxZ:zax.zaZ F x∈ Z) (t:ℝ):
    zbE (zfr F a e₁ e₂ α (x,t)) 0=
      Zg4 F a e₁ e₂ (x,α (zax.zaZ F x,t))∧
    zbE (zfr F a e₁ e₂ α (x,t)) 1=
      Zg3 F a e₁ e₂ (x,α (zax.zaZ F x,t)):=by
  let V:Set Base:=zax.zaZ F ⁻¹' Z
  have hσ:=zax.zjU hF
  have hV:IsOpen V:=Z.isOpen.preimage hσ.continuous
  have hmaps:MapsTo (zax.zaZ F) V Ω:=fun _ hx=>hZΩ hx
  have hD: ∀ x∈ V,gramDet (zaa dy F x) (zaa dy (zaa dy F) x)≠ 0:=
    fun x hx=>zlr (hΩ (hZΩ hx)).1
  have hv:ContDiffOn ℝ ∞ (fun x=>zdj (zax.zaZ F x)) V:=
    (zwO (fun j hj=>zlr (hΩ hj).1)).comp hσ.contDiffOn hmaps
  have hnonzero: ∀ x∈ V,zdj (zax.zaZ F x)≠ 0 ∨ a x≠ 0:=
    fun _ hx=>(hΩ (hZΩ hx)).2
  have hR:=zth hv ha.contDiffOn hnonzero
  have hx:=(zbK hF dx).contDiffOn (s:=V)
  have hy:=(zbK hF dy).contDiffOn (s:=V)
  have hc:=(zbK (zbK hF dy) dy).contDiffOn (s:=V)
  have hα':ContDiffOn ℝ ∞ (fun z:Base × ℝ=>α (zax.zaZ F z.1,z.2))
      (V ×ˢ univ):=
    hα.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn (fun _ hz=>⟨hz.1,hz.2⟩)
  have hnb:=hV.mem_nhds hxZ
  exact Zng
    (X:=zaa dx F) (Y:=zaa dy F) (C:=zaa dy (zaa dy F))
    (((hx.sub hv).contDiffAt hnb).differentiableAt (by simp))
    ((hR.contDiffAt hnb).differentiableAt (by simp))
    (((h₁.comp hσ.contDiffOn hmaps).contDiffAt hnb).differentiableAt (by simp))
    (((h₂.comp hσ.contDiffOn hmaps).contDiffAt hnb).differentiableAt (by simp))
    ((hα'.contDiffAt ((hV.prod isOpen_univ).mem_nhds (show (x,t)∈ V ×ˢ univ from ⟨hxZ,mem_univ t⟩))).differentiableAt (by simp))
    (hframe _ (hZΩ hxZ)) dy
end SV
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace za2
open SM RM NF VF
variable {X:Type*} [TopologicalSpace X] [CompactSpace X]
lemma Zok (sLo K d:ℝ)
    (hsLo:0 < sLo) (hK:0≤ K) (hd:0≤ d):
    ∃ H:ℝ,0 < H∧ ∀ J:X→ zbI,Continuous J→
      (∀ x,J x∈ zcG)→
      (∀ x,sLo≤ zbE (J x) 0)→
      (∀ x,|zbE (J x) 1| ≤ d)→
      (∀ x,zbE (J x) 3=0→ H+2 < |zbE (J x) 2|)→
      ∃ η:ℝ,0 < η∧ ∀ z:ℝ,0 < z→ z < η→ ∀ x:X,
      ∀ F:RField 4,ContDiff ℝ ∞ F→ ∀ p:Base,
      ‖zaO F z p-J x‖ < η→
      -K≤ zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p→
      ∀ b c:ℝ,(b≠ 0 ∨ c≠ 0)→
        zaf F (b,c) (b,c) p≠ 0∧
        normalize (zaf F (b,c) (b,c) p)≠
          -zbt (zaO F z p):=by
  obtain ⟨H,hH,hcurve⟩:=ZoF (X:=X)
    (sLo/2) K (d+1) (half_pos hsLo) hK (by linarith)
  refine ⟨H,hH,?_⟩
  intro J hJ hreg hlo hD hturn
  have hc:Continuous (fun x=>zbE (J x)):=by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (zyV (hreg x)).continuousAt.comp hJ.continuousAt
  let A:X→ ℝ:=fun x=>zbE (J x) 3
  let N₀:X→ ℝ:=fun x=>zbE (J x) 2
  have hA:Continuous A:=(continuous_apply 3).comp hc
  have hN₀:Continuous N₀:=(continuous_apply 2).comp hc
  obtain ⟨η₀,hη₀,hpreserve⟩:=hcurve univ isCompact_univ A N₀ hA hN₀
    (fun x _ hx=>hturn x hx)
  let ε:=min 1 (min (sLo/2) η₀)
  have hε:0 < ε:=lt_min zero_lt_one (lt_min (half_pos hsLo) hη₀)
  obtain ⟨δ,hδ,hprofile⟩:=zvY
    (isCompact_univ.image hJ) (by rintro _ ⟨x,_,rfl⟩; exact hreg x) ε hε
  refine ⟨min δ η₀,lt_min hδ hη₀,?_⟩
  intro z hz hzη x F hF p herror hcurv b c hbc
  obtain ⟨hactual,hnear⟩:=hprofile (J x) (mem_image_of_mem J (mem_univ x))
    (zaO F z p) (herror.trans_le (min_le_left _ _))
  obtain ⟨f,hn,hm,hcoef⟩:=zD9 hF z p hactual
  have hdiff (j:Fin 4):
      |(![f.S,f.D,f.N,z*f.L] j)-zbE (J x) j| < ε:=by
    rw [← hcoef]
    exact (zNL _ _ j).trans_lt hnear
  have hS: |f.S-zbE (J x) 0| < ε:=by simpa using hdiff 0
  have hD': |f.D-zbE (J x) 1| < ε:=by simpa using hdiff 1
  have hN: |f.N-N₀ x| < η₀:=by
    exact (show |f.N-N₀ x| < ε by simpa [N₀] using hdiff 2).trans_le
      ((min_le_right 1 _).trans (min_le_right _ _))
  have hL: |z*f.L-A x| < η₀:=by
    exact (show |z*f.L-A x| < ε by simpa [A] using hdiff 3).trans_le
      ((min_le_right 1 _).trans (min_le_right _ _))
  have hεone:ε≤ 1:=min_le_left _ _
  have hεS:ε≤ sLo/2:=(min_le_right 1 _).trans (min_le_left _ _)
  have hsmin:sLo/2≤ f.S:=by
    have hh:=(abs_lt.mp hS).1
    linarith [hlo x]
  have hdbound: |f.D| ≤ d+1:=by
    have hh:=abs_sub_le f.D (zbE (J x) 1) 0
    simp only [sub_zero] at hh
    linarith [hD x]
  have hh:=hpreserve z hz (hzη.trans_le (min_le_right _ _)) x (mem_univ x)
    f.S f.D f.N f.L _ b c hsmin hcurv hdbound hbc hN hL
  simpa only [hn] using f.zQX hF b c hh
end za2
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace za2
open SM RM NF VF
private def zI1 (J:zbI) (v:ℝ × ℝ × ℝ):ℝ:=
  (zbE J 1 * v.1 + zbE J 0 * v.2.1)^2 + v.2.2 * v.1^2
private lemma Zra {J:zbI}
    (hJ:J∈ zcG) (v:ℝ × ℝ × ℝ):
    ContinuousAt (fun w:zbI × (ℝ × ℝ × ℝ)=>zI1 w.1 w.2) (J,v):=by
  have hc:ContinuousAt (fun w:zbI × (ℝ × ℝ × ℝ)=>
      zbE w.1) (J,v):=
    ContinuousAt.comp (f:=fun w:zbI × (ℝ × ℝ × ℝ)=>w.1)
      (x:=(J,v)) (zyV hJ).continuousAt continuous_fst.continuousAt
  have hS:=(continuous_apply 0).continuousAt.comp hc
  have hD:=(continuous_apply 1).continuousAt.comp hc
  have hb:ContinuousAt (fun w:zbI × (ℝ × ℝ × ℝ)=>w.2.1) (J,v):=
    (continuous_fst.comp continuous_snd).continuousAt
  have hcc:ContinuousAt (fun w:zbI × (ℝ × ℝ × ℝ)=>w.2.2.1) (J,v):=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt
  have hk:ContinuousAt (fun w:zbI × (ℝ × ℝ × ℝ)=>w.2.2.2) (J,v):=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt
  exact (((hD.mul hb).add (hS.mul hcc)).pow 2).add (hk.mul (hb.pow 2))
lemma Zpy {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {J:X→ zbI} (hJ:Continuous J)
    (hreg: ∀ x,J x∈ zcG)
    {b c k:X→ ℝ} (hb:Continuous b) (hc:Continuous c) (hk:Continuous k)
    (hpos: ∀ x,0 < (zbE (J x) 1 * b x +
      zbE (J x) 0 * c x)^2 + k x * b x^2):
    ∃ η:ℝ,0 < η∧ ∀ x:X,∀ H:zbI,‖H-J x‖ < η→
      H∈ zcG∧
      0 < (zbE H 1 * b x + zbE H 0 * c x)^2 + k x * b x^2:=by
  let V:Set (zbI × (ℝ × ℝ × ℝ)):=zcG ×ˢ univ
  let O:Set (zbI × (ℝ × ℝ × ℝ)):=
    V ∩ (fun w=>zI1 w.1 w.2) ⁻¹' Ioi 0
  have hcont:ContinuousOn (fun w=>zI1 w.1 w.2) V:=by
    intro w hw
    exact (Zra hw.1 w.2).continuousWithinAt
  have hO:IsOpen O:=hcont.isOpen_inter_preimage
    (zz1.prod isOpen_univ) isOpen_Ioi
  let f:X→ zbI × (ℝ × ℝ × ℝ):=fun x=>(J x,b x,c x,k x)
  have hf:Continuous f:=hJ.prodMk (hb.prodMk (hc.prodMk hk))
  have hfO:range f ⊆ O:=by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨hreg x,mem_univ _⟩,hpos x⟩
  obtain ⟨η,hη,hsub⟩:=(isCompact_range hf).exists_cthickening_subset_open hO hfO
  refine ⟨η,hη,?_⟩
  intro x H hclose
  have hH:(H,b x,c x,k x)∈ Metric.cthickening η (range f):=by
    apply Metric.thickening_subset_cthickening
    apply Metric.mem_thickening_iff.mpr
    refine ⟨f x,mem_range_self x,?_⟩
    change dist (H,(b x,c x,k x)) (J x,(b x,c x,k x)) < η
    rw [dist_prod_same_right,dist_eq_norm]
    exact hclose
  exact ⟨(hsub hH).1.1,(hsub hH).2⟩
lemma Zog {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {J:X→ zbI} (hJ:Continuous J)
    (hreg: ∀ x,J x∈ zcG)
    {b c k:X→ ℝ} (hb:Continuous b) (hc:Continuous c) (hk:Continuous k)
    (hpos: ∀ x,0 < (zbE (J x) 1 * b x +
      zbE (J x) 0 * c x)^2 + k x * b x^2):
    ∃ η:ℝ,0 < η∧ ∀ x:X,∀ F:RField 4,ContDiff ℝ ∞ F→
      ∀ z:ℝ,∀ p:Base,‖zaO F z p-J x‖ < η→
      k x≤ zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p→
      zaf F (b x,c x) (b x,c x) p≠ 0∧
      normalize (zaf F (b x,c x) (b x,c x) p)≠
        -zbt (zaO F z p):=by
  obtain ⟨η,hη,hclose⟩:=Zpy hJ hreg hb hc hk hpos
  refine ⟨η,hη,?_⟩
  intro x F hF z p herr hcurv
  obtain ⟨hactual,hpositive⟩:=hclose x (zaO F z p) herr
  obtain ⟨f,hn,_,hcoef⟩:=zD9 hF z p hactual
  have hpositive':0 < (f.D*b x+f.S*c x)^2+k x*b x^2:=by
    simpa only [hcoef,Matrix.cons_val_zero,Matrix.cons_val_one] using hpositive
  have hactualpos:0 < (f.D*b x+f.S*c x)^2+
      zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p*b x^2:=
    hpositive'.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right hcurv (sq_nonneg _)) _)
  have hcomp:=ZMh (N:=f.N) (L:=f.L) f.size_pos hactualpos
  simpa only [hn] using f.zQX hF (b x) (c x) (Or.inl hcomp)
end za2
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace za2
open SM RM NF VF
variable {X:Type*} [TopologicalSpace X] [CompactSpace X]
lemma Zoj {C D:Set X}
    (hC:IsClosed C) (hD:IsClosed D) (hcover: ∀ x,x∈ C ∨ x∈ D)
    (sLo K d:ℝ) (hsLo:0 < sLo) (hK:0≤ K) (hd:0≤ d):
    ∃ H:ℝ,0 < H∧ ∀ J:X→ zbI,Continuous J→
      (∀ x,J x∈ zcG)→
      (∀ x,sLo≤ zbE (J x) 0)→
      (∀ x,|zbE (J x) 1| ≤ d)→
      (∀ x∈ D,zbE (J x) 3=0→ H+2 < |zbE (J x) 2|)→
      ∀ b c k:X→ ℝ,Continuous b→ Continuous c→ Continuous k→
      (∀ x,b x≠ 0 ∨ c x≠ 0)→ (∀ x,-K≤ k x)→
      (∀ x∈ C,0 < (zbE (J x) 1 * b x +
        zbE (J x) 0 * c x)^2 + k x*b x^2)→
      ∃ η:ℝ,0 < η∧ ∀ z:ℝ,0 < z→ z < η→ ∀ x:X,
      ∀ F:RField 4,ContDiff ℝ ∞ F→ ∀ p:Base,
      ‖zaO F z p-J x‖ < η→
      k x≤ zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p→
      zaf F (b x,c x) (b x,c x) p≠ 0∧
      normalize (zaf F (b x,c x) (b x,c x) p)≠
        -zbt (zaO F z p):=by
  let:CompactSpace C:=isCompact_iff_compactSpace.mp hC.isCompact
  let:CompactSpace D:=isCompact_iff_compactSpace.mp hD.isCompact
  obtain ⟨H,hH,hcurve⟩:=Zok (X:=D) sLo K d hsLo hK hd
  refine ⟨H,hH,?_⟩
  intro J hJ hreg hS hDb hturn b c k hb hc hk hbc hkb hcollar
  obtain ⟨ηd,hηd,hinterior⟩:=hcurve (fun x=>J x.val) (hJ.comp continuous_subtype_val)
    (fun x=>hreg x.val) (fun x=>hS x.val) (fun x=>hDb x.val)
    (fun x=>hturn x.val x.property)
  obtain ⟨ηc,hηc,hcollar'⟩:=Zog (X:=C)
    (hJ.comp continuous_subtype_val) (fun x=>hreg x.val)
    (hb.comp continuous_subtype_val) (hc.comp continuous_subtype_val) (hk.comp continuous_subtype_val)
    (fun x=>hcollar x.val x.property)
  refine ⟨min ηc ηd,lt_min hηc hηd,?_⟩
  intro z hz hzη x F hF p herr hcurv
  rcases hcover x with hx | hx
  · exact hcollar' ⟨x,hx⟩ F hF z p (herr.trans_le (min_le_left _ _)) hcurv
  · exact hinterior z hz (hzη.trans_le (min_le_right _ _)) ⟨x,hx⟩ F hF p
      (herr.trans_le (min_le_right _ _)) ((hkb x).trans hcurv) (b x) (c x) (hbc x)
end za2
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zax
lemma Zjy (a t:ℝ): |zfE a t| ≤ 2 * Real.arctan |a| :=by
  have hab: |a * Real.cos t| ≤ |a| :=by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one t)
  have hl:=Real.arctan_strictMono.monotone (neg_le_of_abs_le hab)
  have hu:=Real.arctan_strictMono.monotone (le_of_abs_le hab)
  rw [Real.arctan_neg] at hl
  rw [zfE,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hl,hu⟩) (by norm_num)
lemma ZjA (a A h t:ℝ):
    |zhp a A 0 h t| ≤ |h| + 2 * Real.arctan |a| :=by
  calc
    |zhp a A 0 h t| = |h + zfE a (2 * Real.pi * t)| :=by
      simp [zhp,zfF]
    _≤ |h| + |zfE a (2 * Real.pi * t)| :=abs_add_le _ _
    _≤ |h| + 2 * Real.arctan |a| :=add_le_add_right (Zjy _ _) _
variable {E:Type} [NormedAddCommGroup E]
lemma ZRp {C W:Set E} (hW:IsOpen W) (hCW:C ⊆ W)
    {b:E→ ℝ} (hb:Continuous b) (hbC: ∀ x∈ C,b x=0)
    {ε:ℝ} (hε:0 < ε):
    ∃ V:Set E,IsOpen V∧C ⊆ V∧V ⊆ W∧ ∃ δ:ℝ,0 < δ∧
      ∀ (A s h:E→ ℝ) (ρ:E × ℝ→ ℝ),
        (∀ x∈ W,s x=0)→ (∀ x,|h x| < δ)→
        ∀ x∈ V,∀ t:ℝ,
        |zcm.zel ρ
          (fun z=>zhp (b z.1) (A z.1) (s z.1) (h z.1) z.2) (x,t)| < ε:=by
  let V:=W ∩ {x | 2 * Real.arctan |b x| < ε/2}
  have hV:IsOpen V:=hW.inter (isOpen_lt
    (continuous_const.mul (Real.continuous_arctan.comp hb.abs)) continuous_const)
  have hCV:C ⊆ V:=by
    intro x hx
    refine ⟨hCW hx,?_⟩
    simp only [mem_ofPred_eq,hbC x hx,abs_zero,Real.arctan_zero,mul_zero]
    positivity
  refine ⟨V,hV,hCV,inter_subset_left,ε/2,half_pos hε,?_⟩
  intro A s h ρ hs hh x hx t
  change |zhp (b x) (A x) (s x) (h x) (zcm.zb3 ρ x t)| < ε
  rw [hs x hx.1]
  have hxsmall:2 * Real.arctan |b x| < ε/2:=hx.2
  exact (ZjA _ _ _ _).trans_lt (by linarith [hh x])
end zax
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zax
open RM zf4
lemma Zmc {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {C L U Ω:Set JetBase} (hC:IsCompact C) (hL:IsCompact L) (hCL:C ⊆ L)
    (hU:IsOpen U) (hΩ:IsOpen Ω) (hCU:C ⊆ U) (hUΩ:U ⊆ Ω) (hLΩ:L ⊆ Ω)
    {R u v a:JetBase→ ℝ} (hR:ContDiffOn ℝ ∞ R Ω)
    (hu:ContDiffOn ℝ ∞ u Ω) (hv:ContDiffOn ℝ ∞ v Ω)
    (ha:ContDiffOn ℝ ∞ a Ω) (hRp: ∀ j∈ Ω,0 < R j)
    (hquad: ∀ j∈ Ω,R j ^ 2=u j ^ 2 + v j ^ 2 + a j ^ 2)
    (hup: ∀ j∈ U,0 < u j) (hvz: ∀ j∈ U,v j=0)
    (hap: ∀ j∈ L \ C,0 < a j) (haC: ∀ j∈ C,a j=0):
    ∃ W:Set JetBase,IsOpen W∧C ⊆ W∧W ⊆ U∧
      ∀ ε:ℝ,0 < ε→ ∃ V:Set JetBase,IsOpen V∧C ⊆ V∧V ⊆ W∧
      ∀ (K O P:Set Base),IsCompact K→ MapsTo (zaZ F) K L→
        IsOpen O→ K ⊆ O→ (∀ j∈ C,j.1 ∉ closure O)→
        P.Finite→ P ⊆ K→
        (∀ p∈ K \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
          ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ K ∩ N,f x=0)∧
            fderiv ℝ f p (0,1)≠ 0)→
      ∀ T:ℝ,∃ Z:Set JetBase,IsOpen Z∧L ⊆ Z∧Z ⊆ Ω∧
        ∃ α:JetBase × ℝ→ ℝ,ContDiffOn ℝ ∞ α (Z ×ˢ univ)∧
          (∀ j∈ Z,Function.Periodic (fun t=>α (j,t)) 1)∧
          (∀ j∈ Z,(∫ t in 0..1,![Real.cos (α (j,t)),Real.sin (α (j,t))])=
            ![u j/R j,v j/R j])∧
          (∀ j∈ V,∀ t,|α (j,t)| < ε)∧
          (∃ W':Set JetBase,IsOpen W'∧C ⊆ W'∧W' ⊆ W∧
            ∀ j∈ W',a j=0→ ∀ t,α (j,t)=0)∧
          ∃ τ:Base→ ℝ,
            (∀ x∈ K,∀ θ∈ Ico (0:ℝ) 1,
              deriv (fun t=>α (zaZ F x,t)) θ=0↔θ=0 ∨ θ=τ x)∧
            ∀ x∈ K,
              T < fderiv ℝ (fun y=>α (zaZ F y,0)) x (0,1)∧
              T < fderiv ℝ (fun y=>α (zaZ F y,τ x)) x (0,1):=by
  obtain ⟨c,hc,V₀,hV₀,hLV₀,hV₀Ω,hcL,W,hW,hCW,hWU,b,s,hb,hs,hsr,hbp,hw,hshape⟩:=
    zIy hC hL hCL hU hΩ hCU hUΩ hLΩ hR hu hv ha hRp hquad hup hvz hap
  have hbC: ∀ j∈ C,b j=0:=by
    intro j hj
    rw [(hw j (hCW hj)).1,haC j hj]
    simp [amplitude]
  have hbpos: ∀ j∈ L \ C,0 < b j:=by
    intro j hj
    by_cases hjW:j∈ W
    · rw [(hw j hjW).1]
      exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hap j hj))
        (add_pos (hRp j (hLΩ hj.1)) (hup j (hWU hjW)))
    · exact hbp j ⟨hj.1,hjW⟩
  refine ⟨W,hW,hCW,hWU,?_⟩
  intro ε hε
  obtain ⟨V,hV,hCV,hVW,δ,hδ,hangle⟩:=ZRp hW hCW hb.continuous hbC hε
  refine ⟨V,hV,hCV,hVW,?_⟩
  intro K O P hK hKL hO hKO hCO hP hPK hlocal T
  let W':Set JetBase:=W ∩ (Prod.fst ⁻¹' closure O)ᶜ
  have hW':IsOpen W':=hW.inter (isClosed_closure.preimage continuous_fst).isOpen_compl
  have hCW':C ⊆ W':=fun j hj=>⟨hCW hj,hCO j hj⟩
  have hW'W:W' ⊆ W:=inter_subset_left
  have hOW': ∀ j∈ W',j.1 ∉ O:=fun j hj ho=>hj.2 (subset_closure ho)
  have hbK: ∀ x∈ K,0 < b (zaZ F x):=by
    intro x hx
    apply hbpos _ ⟨hKL hx,?_⟩
    intro hxc
    exact hCO _ hxc (subset_closure (hKO hx))
  have hshape': ∀ j∈ L \ W',
      (0 < b j∧2 * Real.arctan (b j)≤ Real.pi+1∧s j∈ Icc (0:ℝ) 1∧
        c j= ![(1-b j^2/2)/(1+b j^2/2),0]) ∨
      (s j=1∧Real.pi < Real.pi+1∧c j 0^2+c j 1^2 < 1):=by
    intro j hj
    by_cases hjW:j∈ W
    · left
      refine ⟨hbpos j ⟨hj.1,fun hc=>hj.2 (hCW' hc)⟩,?_,hsr j,(hw j hjW).2.2⟩
      linarith [Real.arctan_lt_pi_div_two (b j)]
    · exact hshape j ⟨hj.1,hjW⟩
  obtain ⟨h,_,_,hhs,hhδ,V₁,hV₁,hLV₁,ρ,_,_,_,_,_,hα,hper,hmean,hturn,hlarge⟩:=
    zT8 hF hK hL hKL hO hKO hOW' hW' hC.isClosed hCW'
      hP hPK hlocal hb (A:=fun _=>Real.pi+1) contDiff_const hs hc hbK
      (fun j hj=>⟨(hw j (hW'W hj)).2.1,(hw j (hW'W hj)).2.2⟩) hshape' T hδ
  let α:=zmR ρ b (fun _=>Real.pi+1) s (fun j=>h j.1)
  have hz (j:JetBase) (hj:j∈ W'):h j.1=0:=by
    by_contra hn
    exact hOW' j hj (hhs (subset_tsupport h (Function.mem_support.mpr hn)))
  refine ⟨V₁ ∩ V₀,hV₁.inter hV₀,subset_inter hLV₁ hLV₀,
    inter_subset_right.trans hV₀Ω,α,hα.mono (prod_mono inter_subset_left Subset.rfl),
    (fun j hj=>hper j hj.1),(fun j hj=>(hmean j hj.1).trans (hcL j hj.2)),?_,
    ⟨W',hW',hCW',hW'W,?_⟩,_,hturn,hlarge⟩
  · intro j hj t
    exact hangle (fun _=>Real.pi+1) s (fun j=>h j.1) ρ
      (fun j hj=>(hw j hj).2.1) (fun j=>hhδ j.1) j hj t
  · intro j hj haz t
    have hbz:b j=0:=by rw [(hw j (hW'W hj)).1]; simp [amplitude,haz]
    simp [α,zmR,zcm.zel,zhp,zfF,zfE,
      hbz,(hw j (hW'W hj)).2.1,hz j hj]
end zax
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace SV
open RM JP zaE zbh
open VF NF zf4
lemma ZqJ {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {C₀ L U Ω:Set zax.JetBase}
    (hC₀:IsCompact C₀) (hL:IsCompact L) (hCL:C₀ ⊆ L)
    (hU:IsOpen U) (hΩ:IsOpen Ω) (hCU:C₀ ⊆ U) (hUΩ:U ⊆ Ω) (hLΩ:L ⊆ Ω)
    {e₁ e₂:zax.JetBase→ Vec} {a:zax.JetBase→ ℝ}
    (he₁:ContDiffOn ℝ ∞ e₁ Ω) (he₂:ContDiffOn ℝ ∞ e₂ Ω)
    (ha:ContDiffOn ℝ ∞ a Ω) (hD: ∀ j∈ Ω,gramDet (j.2 1) (j.2 4)≠ 0)
    (hframe: ∀ j∈ Ω,e₁ j ⬝ᵥ e₁ j=1∧e₂ j ⬝ᵥ e₂ j=1∧e₁ j ⬝ᵥ e₂ j=0∧
      j.2 1 ⬝ᵥ e₁ j=0∧j.2 4 ⬝ᵥ e₁ j=0∧j.2 1 ⬝ᵥ e₂ j=0∧j.2 4 ⬝ᵥ e₂ j=0)
    (hcollar: ∀ j∈ U,zdj j≠ 0∧e₁ j=normalize (zdj j))
    (hn: ∀ j∈ Ω,zdj j≠ 0 ∨ a j≠ 0)
    (hap: ∀ j∈ L \ C₀,0 < a j) (haC: ∀ j∈ C₀,a j=0):
    ∃ W:Set zax.JetBase,IsOpen W∧C₀ ⊆ W∧W ⊆ U∧
      ∀ ε:ℝ,0 < ε→ ∃ V:Set zax.JetBase,IsOpen V∧C₀ ⊆ V∧V ⊆ W∧
      ∀ (K O P:Set SM.Base),IsCompact K→ MapsTo (zax.zaZ F) K L→
        IsOpen O→ K ⊆ O→ (∀ j∈ C₀,j.1 ∉ closure O)→ P.Finite→ P ⊆ K→
        (∀ p∈ K \ P,∃ N:Set SM.Base,IsOpen N∧p∈ N∧
          ∃ f:SM.Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ K ∩ N,f x=0)∧
            fderiv ℝ f p (0,1)≠ 0)→
      ∀ T:ℝ,∃ Z:TopologicalSpace.Opens zax.JetBase,
        L ⊆ Z∧(Z:Set zax.JetBase) ⊆ Ω∧
        ∃ l:Loop (zg1 Z),(∀ J,l.amplitude J=a (decode J))∧
          (∃ W':Set zax.JetBase,IsOpen W'∧C₀ ⊆ W'∧W' ⊆ W∧
            ∀ J,decode J∈ W'→ a (decode J)=0→ ∀ t,l.velocity (J,t)=normal J)∧
          ∃ α:zax.JetBase × ℝ→ ℝ,ContDiffOn ℝ ∞ α (Z ×ˢ univ)∧
            (∀ j∈ Z,Function.Periodic (fun t=>α (j,t)) 1)∧
            (∀ J t,l.velocity (J,t)=zcY (normal J) (a (decode J)) •
              direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))∧
            (∀ j∈ V,∀ t,|α (j,t)| < ε)∧
            ∃ τ:SM.Base→ ℝ,
              (∀ x∈ K,∀ θ∈ Ico (0:ℝ) 1,
                deriv (fun t=>α (zax.zaZ F x,t)) θ=0↔θ=0 ∨ θ=τ x)∧
              ∀ x∈ K,T < fderiv ℝ (fun y=>α (zax.zaZ F y,0)) x (0,1)∧
                T < fderiv ℝ (fun y=>α (zax.zaZ F y,τ x)) x (0,1):=by
  let R:=fun j=>zcY (zdj j) (a j)
  let u:=fun j=>zdj j ⬝ᵥ e₁ j
  let w:=fun j=>zdj j ⬝ᵥ e₂ j
  have hv:=zwO hD
  have hR:=zth hv ha hn
  have hRp: ∀ j∈ Ω,0 < R j:=fun j hj=>zrd (hn j hj)
  have hvperp (j:zax.JetBase) (hj:j∈ Ω):
      j.2 1 ⬝ᵥ zdj j=0∧j.2 4 ⬝ᵥ zdj j=0:=
    zgb _ _ _ (hD j hj)
  have hreconstruct (j:zax.JetBase) (hj:j∈ Ω):
      zjx (e₁ j) (e₂ j) (VF.za9 (e₁ j) (e₂ j) (zdj j))=zdj j:=by
    obtain ⟨h1,h2,h12,hy1,hc1,hy2,hc2⟩:=hframe j hj
    exact zxl (hD j hj) h1 h2 h12 hy1 hy2 hc1 hc2
      (hvperp j hj).1 (hvperp j hj).2
  have hquad (j:zax.JetBase) (hj:j∈ Ω):
      R j^2=u j^2+w j^2+a j^2:=by
    obtain ⟨h1,h2,h12,hy1,hc1,hy2,hc2⟩:=hframe j hj
    have hlen:=zAV (hD j hj) h1 h2 h12 hy1 hy2 hc1 hc2
      (hvperp j hj).1 (hvperp j hj).2
    change zcY (zdj j) (a j)^2=_
    rw [zye,← hlen]
  have huc (j:zax.JetBase) (hj:j∈ U):0 < u j∧w j=0:=
    zI2 (hcollar j hj).1 (hcollar j hj).2 (hframe j (hUΩ hj)).2.2.1
  obtain ⟨W,hW,hCW,hWU,hfamily⟩:=zax.Zmc hF hC₀ hL hCL
    hU hΩ hCU hUΩ hLΩ hR (zjS hv he₁) (zjS hv he₂) ha hRp hquad
    (fun j hj=>(huc j hj).1) (fun j hj=>(huc j hj).2) hap haC
  refine ⟨W,hW,hCW,hWU,?_⟩
  intro ε hε
  obtain ⟨V,hV,hCV,hVW,hfamily'⟩:=hfamily ε hε
  refine ⟨V,hV,hCV,hVW,?_⟩
  intro K O P hK hKL hO hKO hCO hP hPK hlocal T
  obtain ⟨Z,hZ,hLZ,hZΩ,α,hα,hper,hmean,hsmall,hzero,τ,hturn,hlarge⟩:=
    hfamily' K O P hK hKL hO hKO hCO hP hPK hlocal T
  let V₀:zax.JetBase × ℝ→ Vec:=fun z=>
    R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)
  have hVs:ContDiffOn ℝ ∞ V₀ (Z ×ˢ univ):=
    ((hR.mono hZΩ).comp contDiffOn_fst (fun z hz=>hz.1)).smul
      ((hα.cos.smul ((he₁.mono hZΩ).comp contDiffOn_fst (fun z hz=>hz.1))).add
        (hα.sin.smul ((he₂.mono hZΩ).comp contDiffOn_fst (fun z hz=>hz.1))))
  have hVy: ∀ j∈ Z,∀ t,j.2 1 ⬝ᵥ V₀ (j,t)=0:=by
    intro j hj t
    simp [V₀,direction,dotProduct_smul,dotProduct_add,(hframe j (hZΩ hj)).2.2.2.1,
      (hframe j (hZΩ hj)).2.2.2.2.2.1]
  have hVc: ∀ j∈ Z,∀ t,j.2 4 ⬝ᵥ V₀ (j,t)=0:=by
    intro j hj t
    simp [V₀,direction,dotProduct_smul,dotProduct_add,(hframe j (hZΩ hj)).2.2.2.2.1,
      (hframe j (hZΩ hj)).2.2.2.2.2.2]
  have hlen: ∀ j∈ Z,∀ t,V₀ (j,t) ⬝ᵥ V₀ (j,t)=zdj j ⬝ᵥ zdj j + a j^2:=by
    intro j hj t
    obtain ⟨h1,h2,h12,_,_,_,_⟩:=hframe j (hZΩ hj)
    exact (zNt (p:= ![Real.cos (α (j,t)),Real.sin (α (j,t))])
      h1 h2 h12 (Real.cos_sq_add_sin_sq (α (j,t))) (R j)).trans (zye _ _)
  have hmean': ∀ j∈ Z,(∫ t in 0..1,V₀ (j,t))=zdj j:=by
    intro j hj
    have hp:Continuous (fun t=> ![Real.cos (α (j,t)),Real.sin (α (j,t))]):=by
      apply continuous_pi
      intro i
      fin_cases i
      · exact Real.continuous_cos.comp (zeT.zjb hZ hα hj).continuous
      · exact Real.continuous_sin.comp (zeT.zjb hZ hα hj).continuous
    exact (zNs (e₁ j) (e₂ j) (R j) hp (hmean j hj)).trans
      (zOK (hRp j (hZΩ hj)).ne' (hreconstruct j (hZΩ hj)))
  let Z':TopologicalSpace.Opens zax.JetBase:=⟨Z,hZ⟩
  have hVp: ∀ j∈ Z,Function.Periodic (fun t=>V₀ (j,t)) 1:=by
    intro j hj
    have he:(fun t=>V₀ (j,t))=
        (fun θ=>R j • direction (e₁ j) (e₂ j) θ) ∘ (fun t=>α (j,t)):=rfl
    rw [he]
    exact (hper j hj).comp _
  let l:Loop (zg1 Z'):=Loop.Zbd (ha.mono hZΩ) hVs
    hVp (fun j hj=>hD j (hZΩ hj))
    (fun j hj=>hn j (hZΩ hj)) hVy hVc hlen hmean'
  refine ⟨Z',hLZ,hZΩ,l,(fun _=>rfl),?_,α,hα,hper,(fun _ _=>rfl),hsmall,τ,hturn,hlarge⟩
  obtain ⟨W',hW',hCW',hW'W,hzero'⟩:=hzero
  refine ⟨W',hW',hCW',hW'W,?_⟩
  intro J hJ haz t
  change R (decode J) • direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t))=_
  rw [hzero' (decode J) hJ haz t]
  simp only [direction,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero]
  change zcY (zdj (decode J)) (a (decode J)) • e₁ (decode J)=_
  rw [haz,(hcollar (decode J) (hWU (hW'W hJ))).2]
  change zcY (zdj (decode J)) 0 • normalize (zdj (decode J))=
    zdj (decode J)
  simpa only [zcY,zero_pow (by decide:2≠ 0),add_zero] using
    norm_smul_normalize (hcollar (decode J) (hWU (hW'W hJ))).1
end SV
end SR
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR
namespace SV
open SM RM VF NF zai zbh
lemma ZjV {F n:Base→ Vec} {a:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (ha:ContDiff ℝ ∞ a)
    {T U:Set Base} (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ F p))
    (hN: ∀ p∈ U,zaa dx F p ⬝ᵥ n p=0∧zaa dy F p ⬝ᵥ n p=0∧
      n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zcp (zcB F) Prod.fst p dy dy)
    (haT: ∀ p∈ T,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→ zaf F dy dy p≠ 0∧
      normalize (zaf F dy dy p)≠ -n p)
    :
    ∃ Ω:TopologicalSpace.Opens zbo,zax.zaZ F '' T ⊆ Ω∧
      (Ω:Set zbo) ⊆ zkZ U n a∧
      ∃ e₁ e₂:zbo→ Vec,
        ContDiffOn ℝ ∞ e₁ Ω∧ContDiffOn ℝ ∞ e₂ Ω∧
        (∀ j∈ Ω,e₁ j ⬝ᵥ e₁ j=1∧e₂ j ⬝ᵥ e₂ j=1∧e₁ j ⬝ᵥ e₂ j=0∧
          j.2 1 ⬝ᵥ e₁ j=0∧j.2 4 ⬝ᵥ e₁ j=0∧j.2 1 ⬝ᵥ e₂ j=0∧j.2 4 ⬝ᵥ e₂ j=0)∧
      (∃ B:Set zbo,IsOpen B∧
        zax.zaZ F '' {p∈ T | a p=0} ⊆ B∧
        ∀ j∈ B,zdj j≠ 0∧e₁ j=normalize (zdj j))∧
      ∀ ε:ℝ,0 < ε→ ∃ V:Set Base,IsOpen V∧{p∈ T | a p=0} ⊆ V∧
      ∀ (K P:Set Base),IsCompact K→ K ⊆ T→ (∀ p∈ K,0 < a p)→
        P.Finite→ P ⊆ K→
        (∀ p∈ K \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
          ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ K ∩ N,f x=0)∧
            fderiv ℝ f p (0,1)≠ 0)→
      ∀ turn:ℝ,∃ Z:TopologicalSpace.Opens zbo,
        zax.zaZ F '' T ⊆ Z∧(Z:Set zbo) ⊆ Ω∧
      ∃ l:Loop (zg1 Z),
        (∀ J,l.amplitude J=a (decode J).1)∧
        (∃ W:Set zbo,IsOpen W∧
          zax.zaZ F '' {p∈ T | a p=0} ⊆ W∧
          ∀ J,decode J∈ W→ a (decode J).1=0→ ∀ t,l.velocity (J,t)=normal J)∧
        ∃ α:zbo × ℝ→ ℝ,ContDiffOn ℝ ∞ α (Z ×ˢ univ)∧
          (∀ j∈ Z,Function.Periodic (fun t=>α (j,t)) 1)∧
          (∀ J t,l.velocity (J,t)=zcY (normal J) (a (decode J).1) •
            direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))∧
          (∀ x∈ V,∀ t,|α (zax.zaZ F x,t)| < ε)∧
          ∃ τ:Base→ ℝ,
            (∀ x∈ K,∀ θ∈ Ico (0:ℝ) 1,
              deriv (fun t=>α (zax.zaZ F x,t)) θ=0↔θ=0 ∨ θ=τ x)∧
            ∀ x∈ K,
              turn < fderiv ℝ (fun y=>α (zax.zaZ F y,0)) x dy∧
              turn < fderiv ℝ (fun y=>α (zax.zaZ F y,τ x)) x dy:=by
  let C₀:Set Base:={p∈ T | a p=0}
  have hC:IsCompact C₀:=hT.inter_right (isClosed_eq ha.continuous continuous_const)
  have hCU:C₀ ⊆ U:=fun _ hp=>hTU hp.1
  obtain ⟨W,hW,hCW,hWΩ,e₁,e₂,he₁,he₂,hframe,hcollar⟩:=zKW
    hF hU hn hC hCU hI hN hHess (fun p hp=>hboundary p hp.1 hp.2)
  let Ω:=zkZ U n a
  have hΩ:IsOpen Ω:=zPg hU hn ha
  let L:=zax.zaZ F '' T
  let Cj:=zax.zaZ F '' C₀
  have hL:IsCompact L:=hT.image (zax.zjU hF).continuous
  have hCj:IsCompact Cj:=hC.image (zax.zjU hF).continuous
  have hLΩ:L ⊆ Ω:=by
    rintro _ ⟨p,hp,rfl⟩
    exact zHX hF (hTU hp) (hI p (hTU hp))
      (hN p (hTU hp)) (hHess p (hTU hp)) (fun h=>(hboundary p hp h).1)
  let V₀:Set zbo:=W ∩ Ω
  have hV₀:IsOpen V₀:=hW.inter hΩ
  have hCV₀:Cj ⊆ V₀:=by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨hCW (mem_image_of_mem _ hp),hLΩ (mem_image_of_mem _ hp.1)⟩
  have hAmp: ∀ j∈ L \ Cj,0 < a j.1:=by
    rintro j ⟨⟨p,hp,rfl⟩,hj⟩
    apply lt_of_le_of_ne (haT p hp)
    intro hz
    exact hj (mem_image_of_mem _ ⟨hp,hz.symm⟩)
  have hCL:Cj ⊆ L:=image_mono (fun _ hp=>hp.1)
  have hV₀Ω:V₀ ⊆ Ω:=inter_subset_right
  have he1:ContDiffOn ℝ ∞ e₁ Ω:=he₁.mono (fun _ hj=>hj.1)
  have he2:ContDiffOn ℝ ∞ e₂ Ω:=he₂.mono (fun _ hj=>hj.1)
  have hfr:=fun j (hj:j∈ Ω)=>hframe j hj.1
  obtain ⟨W₀,hW₀,hCW₀,_,hfamily⟩:=ZqJ hF hCj hL hCL
    hV₀ hΩ hCV₀ hV₀Ω hLΩ he1 he2 (ha.comp contDiff_fst).contDiffOn
    (fun j hj=>zlr hj.1) hfr
    (fun j hj=>hcollar j hj.1) (fun j hj=>hj.2) hAmp
    (by rintro _ ⟨p,hp,rfl⟩; exact hp.2)
  refine ⟨⟨Ω,hΩ⟩,hLΩ,Subset.rfl,e₁,e₂,he1,he2,hfr,⟨W,hW,hCW,hcollar⟩,?_⟩
  intro ε hε
  obtain ⟨V,hV,hCV,_,hfamily'⟩:=hfamily ε hε
  refine ⟨zax.zaZ F ⁻¹' V,hV.preimage (zax.zjU hF).continuous,
    (fun p hp=>hCV (mem_image_of_mem _ hp)),?_⟩
  intro K P hK hKT haK hP hPK hlocal turn
  obtain ⟨O,hO,hKO,_,hOpos⟩:=zax.zjM hK
    (isOpen_lt continuous_const ha.continuous) haK
  have hCO: ∀ j∈ Cj,j.1 ∉ closure O:=by
    rintro _ ⟨p,hp,rfl⟩ hx
    have hh:=hOpos hx
    change 0 < a p at hh
    rw [hp.2] at hh
    exact lt_irrefl _ hh
  obtain ⟨Z,hLZ,hZΩ,l,hl,hzero,α,hα,hper,hvel,hsmall,τ,hturn,hlarge⟩:=
    hfamily' K O P hK (fun _ hx=>mem_image_of_mem _ (hKT hx)) hO hKO hCO hP hPK hlocal turn
  refine ⟨Z,hLZ,hZΩ,l,hl,?_,α,hα,hper,hvel,?_,τ,hturn,hlarge⟩
  · obtain ⟨W',hW',hCW',_,hzero'⟩:=hzero
    exact ⟨W',hW',hCW',hzero'⟩
  · exact fun x hx t=>hsmall _ hx t
end SV
end SR
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR
namespace SV
open SM RM VF NF zai zbh za2
lemma ZjW {F n:Base→ Vec} {a:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (ha:ContDiff ℝ ∞ a)
    {T U:Set Base} (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ F p))
    (hN: ∀ p∈ U,zaa dx F p ⬝ᵥ n p=0∧zaa dy F p ⬝ᵥ n p=0∧
      n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zcp (zcB F) Prod.fst p dy dy)
    (haT: ∀ p∈ T,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→ zaf F dy dy p≠ 0∧
      normalize (zaf F dy dy p)≠ -n p)
    :
    ∃ Ω:TopologicalSpace.Opens zbo,zax.zaZ F '' T ⊆ Ω∧
      (Ω:Set zbo) ⊆ zkZ U n a∧
      ∃ e₁ e₂:zbo→ Vec,
        ContDiffOn ℝ ∞ e₁ Ω∧ContDiffOn ℝ ∞ e₂ Ω∧
        (∀ j∈ Ω,e₁ j ⬝ᵥ e₁ j=1∧e₂ j ⬝ᵥ e₂ j=1∧e₁ j ⬝ᵥ e₂ j=0∧
          j.2 1 ⬝ᵥ e₁ j=0∧j.2 4 ⬝ᵥ e₁ j=0∧j.2 1 ⬝ᵥ e₂ j=0∧j.2 4 ⬝ᵥ e₂ j=0)∧
      (∃ B:Set zbo,IsOpen B∧
        zax.zaZ F '' {p∈ T | a p=0} ⊆ B∧
        ∀ j∈ B,zdj j≠ 0∧e₁ j=normalize (zdj j))∧
      ∃ sLo sHi D:ℝ,0 < sLo∧0 < sHi∧0≤ D∧
      ∀ ε:ℝ,0 < ε→ ∃ V:Set Base,IsOpen V∧{p∈ T | a p=0} ⊆ V∧
      ∀ (K P:Set Base),IsCompact K→ K ⊆ T→ (∀ p∈ K,0 < a p)→
        P.Finite→ P ⊆ K→
        (∀ p∈ K \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
          ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ K ∩ N,f x=0)∧
            fderiv ℝ f p (0,1)≠ 0)→
      ∀ H:ℝ,0≤ H→ ∃ Z:TopologicalSpace.Opens zbo,
        zax.zaZ F '' T ⊆ Z∧(Z:Set zbo) ⊆ Ω∧
      ∃ l:Loop (zg1 Z),
        (∀ J,l.amplitude J=a (decode J).1)∧
        (∃ W:Set zbo,IsOpen W∧
          zax.zaZ F '' {p∈ T | a p=0} ⊆ W∧
          ∀ J,decode J∈ W→ a (decode J).1=0→ ∀ t,l.velocity (J,t)=normal J)∧
        ∃ α:zbo × ℝ→ ℝ,ContDiffOn ℝ ∞ α (Z ×ˢ univ)∧
          (∀ j∈ Z,Function.Periodic (fun t=>α (j,t)) 1)∧
          (∀ J t,l.velocity (J,t)=zcY (normal J) (a (decode J).1) •
            direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))∧
          (∀ x∈ V,∀ t,|α (zax.zaZ F x,t)| < ε)∧
          (∀ x∈ T,∀ t:ℝ,
            let J:=zfr F a e₁ e₂ α (x,t)
            J∈ zcG∧sLo≤ zbE J 0∧
              zbE J 0≤ sHi∧ |zbE J 1| ≤ D)∧
          ∀ x∈ K,∀ t∈ Icc (0:ℝ) 1,
            zbE (zfr F a e₁ e₂ α (x,t)) 3=0→
              H+2 < |zbE (zfr F a e₁ e₂ α (x,t)) 2| :=by
  obtain ⟨Ω,hTΩ,hΩ,e₁,e₂,h₁,h₂,hframe,hcollar,hfamily⟩:=
    ZjV hF ha hT hU hTU hn hI hN hHess haT hboundary
  obtain ⟨sLo,sHi,D,hsLo,hsHi,hD0,hthreshold⟩:=
    zTf hF ha hΩ hT hTΩ h₁ h₂ hframe
  refine ⟨Ω,hTΩ,hΩ,e₁,e₂,h₁,h₂,hframe,hcollar,sLo,sHi,D,hsLo,hsHi,hD0,?_⟩
  intro ε hε
  obtain ⟨V,hV,hCV,hfamily'⟩:=hfamily ε hε
  refine ⟨V,hV,hCV,?_⟩
  intro K P hK hKT haK hP hPK hlocal H hH
  obtain ⟨Λ,_,hprofile⟩:=hthreshold H hH
  obtain ⟨Z,hTZ,hZΩ,l,hamp,hzero,α,hα,hper,hvel,hsmall,τ,hturn,hlarge⟩:=
    hfamily' K P hK hKT haK hP hPK hlocal Λ
  refine ⟨Z,hTZ,hZΩ,l,hamp,hzero,α,hα,hper,hvel,hsmall,?_,?_⟩
  · intro x hx t
    obtain ⟨hreg,hlo,hhi,hd,_⟩:=hprofile Z hTZ hZΩ α hα x hx t
    exact ⟨hreg,hlo,hhi,hd⟩
  · let W:Set Base:=zax.zaZ F ⁻¹' Z
    have hσ:=zax.zjU hF
    have hW:IsOpen W:=Z.isOpen.preimage hσ.continuous
    have hKW:K ⊆ W:=fun x hx=>hTZ (mem_image_of_mem _ (hKT hx))
    have hα':ContDiffOn ℝ ∞ (fun z:Base × ℝ=>α (zax.zaZ F z.1,z.2))
        (W ×ˢ univ):=
      hα.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn (fun _ hz=>⟨hz.1,hz.2⟩)
    have hturn':=zSB hW hKW hα'
      (fun x hx=>hper (zax.zaZ F x) hx) hturn hlarge
    intro x hx t ht hz
    apply (hprofile Z hTZ hZΩ α hα x (hKT hx) t).2.2.2.2
    apply hturn' x hx t ht
    exact (Zg0 hΩ hframe α
      (hTΩ (mem_image_of_mem _ (hKT hx))) t).mp hz
end SV
end SR
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR
namespace SV
open SM RM VF NF za2 zax zai zbh
variable {ι:Type*} [Finite ι]
lemma ZjS {F n:Base→ Vec} {a:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (ha:ContDiff ℝ ∞ a)
    {T U:Set Base} (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ F p))
    (hN: ∀ p∈ U,zaa dx F p ⬝ᵥ n p=0∧zaa dy F p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zcp (zcB F) Prod.fst p dy dy)
    (haT: ∀ p∈ T,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→ zaf F dy dy p≠ 0∧
      normalize (zaf F dy dy p)≠ -n p)
    {K:ι→ Set Base} (hK: ∀ i,IsCompact (K i)) (hKT: ∀ i,K i ⊆ T)
    {P:Set Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ i,K i) \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ (⋃ i,K i) ∩ N,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0)
    {E:Set Base} (hE:E.Finite) (hET:E ⊆ T) (haE: ∀ x∈ E,0 < a x)
    (slopeBound:ℝ) (hSlope:0≤ slopeBound)
    {b c k:ι→ Base→ ℝ}
    (hb: ∀ i,ContDiff ℝ ∞ (b i)) (hc: ∀ i,ContDiff ℝ ∞ (c i))
    (hk: ∀ i,ContDiff ℝ ∞ (k i))
    (hbc: ∀ i,∀ x∈ K i,b i x≠ 0 ∨ c i x≠ 0)
    (B:ℝ) (hB:0≤ B) (hkb: ∀ i,∀ x∈ K i,-B≤ k i x)
    (hold: ∀ i,∀ x∈ K i,a x=0→
      0 < ((zaa dy (zaa dx F) x ⬝ᵥ normalize (zaf F dy dy x))*b i x +
        Real.sqrt (zaf F dy dy x ⬝ᵥ zaf F dy dy x)*c i x)^2 + k i x*(b i x)^2):
    ∃ Z:TopologicalSpace.Opens zbo,
      zaZ F '' T ⊆ Z∧(Z:Set zbo) ⊆ zkZ U n a∧
    ∃ l:Loop (zg1 Z),
      (∀ J,l.amplitude J=a (decode J).1)∧
      (∃ W:Set zbo,IsOpen W∧zaZ F '' {p∈ T | a p=0} ⊆ W∧
        ∀ J,decode J∈ W→ a (decode J).1=0→ ∀ t,l.velocity (J,t)=normal J)∧
    ∃ e₁ e₂:zbo→ Vec,∃ α:zbo × ℝ→ ℝ,
      ContDiffOn ℝ ∞ e₁ Z∧ContDiffOn ℝ ∞ e₂ Z∧ContDiffOn ℝ ∞ α (Z ×ˢ univ)∧
      (∀ j∈ Z,Function.Periodic (fun t=>α (j,t)) 1)∧
      (∀ J t,l.velocity (J,t)=zcY (normal J) (a (decode J).1) •
        direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))∧
    (∀ x∈ T,∀ t:ℝ,zfr F a e₁ e₂ α (x,t)∈ zcG)∧
    ∃ η:ℝ,0 < η∧
      (∀ z:ℝ,0 < z→ z < η→
      ∀ i,∀ x∈ K i,∀ t∈ Icc (0:ℝ) 1,∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ p:Base,
      ‖zaO G z p-zfr F a e₁ e₂ α (x,t)‖ < η→
      k i x≤ zco (zaq G dx dx) (zaq G dx dy) (zaq G dy dy) p→
      zaf G (b i x,c i x) (b i x,c i x) p≠ 0∧
      normalize (zaf G (b i x,c i x) (b i x,c i x) p)≠
        -zbt (zaO G z p))∧
      ∀ z:ℝ,0 < z→ z < η→ ∀ x∈ E,∀ t∈ Icc (0:ℝ) 1,
      ∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ p:Base,
      ‖zaO G z p-zfr F a e₁ e₂ α (x,t)‖ < η→
      ∀ κ:ℝ,
      zco (zaq G dx dx) (zaq G dx dy) (zaq G dy dy) p=
        κ*gramDet (zaa dx G p) (zaa dy G p)→
      -B≤ zco (zaq G dx dx) (zaq G dx dy) (zaq G dy dy) p→
      ∀ r s:ℝ,|r| ≤ slopeBound→ |s| ≤ slopeBound→
        0 < zbs G (1,r) (1,s) p κ∧
        0 < zbs G (1,s) (1,r) p κ∧
        ((0 < zaf G (1,r) (1,r) p ⬝ᵥ zbt (zaO G z p)∧
          0 < zaf G (1,s) (1,s) p ⬝ᵥ zbt (zaO G z p)) ∨
         (0 < zaf G (1,r) (1,r) p ⬝ᵥ zaf G (1,s) (1,s) p∧
           ∃ w:Vec,zbt (zaO G z p) ⬝ᵥ w=0∧
             0 < zaf G (1,r) (1,r) p ⬝ᵥ w∧
             0 < zaf G (1,s) (1,s) p ⬝ᵥ w)):=by
  classical
  let _:=Fintype.ofFinite ι
  obtain ⟨Ω,hTΩ,hΩ,e₁,e₂,h₁,h₂,hframe,hadapt,sLo,sHi,D,hsLo,hsHi,hD,hfamily⟩:=
    ZjW hF ha hT hU hTU hn hI hN hHess haT hboundary
  obtain ⟨A,hA,hCA,hAe⟩:=hadapt
  let C₀:Set Base:={p∈ T | a p=0}
  have hC:IsCompact C₀:=hT.inter_right (isClosed_eq ha.continuous continuous_const)
  have hcol (i:ι):=ZTP hF ha hΩ (hK i)
    (fun _ hx=>hTΩ (image_mono (hKT i) hx)) hC.isClosed (fun x hx=>hx.2) h₁ h₂ hframe hA hCA
    (fun j hj=>(hAe j hj).2) (hb i).contDiffOn (hc i).contDiffOn (hk i).contDiffOn
    (fun x hx=>hold i x hx.1 hx.2.2)
  choose W hW hCW ε hε hcollar using hcol
  obtain ⟨δ,hδ,hδε⟩:=zww hε
  obtain ⟨V,hV,hCV,hconstruct⟩:=hfamily δ hδ
  let W₀:Set Base:=V ∩ ⋂ i,W i
  have hW₀:IsOpen W₀:=hV.inter (isOpen_iInter_of_finite hW)
  have hCW₀:C₀ ⊆ W₀:=fun x hx=>⟨hCV hx,mem_iInter.mpr (fun i=>hCW i hx)⟩
  obtain ⟨V₀,hV₀,hCV₀,_,hV₀W⟩:=zjM hC hW₀ hCW₀
  let L:Set Base:= ⋃ i,K i
  have hL:IsCompact L:=isCompact_iUnion hK
  have hLT:L ⊆ T:=iUnion_subset hKT
  let I:Set Base:=(L \ V₀) ∪ E
  have hIc:IsCompact I:=(hL.diff hV₀).union hE.isCompact
  have hIT:I ⊆ T:=union_subset (fun _ hx=>hLT hx.1) hET
  have haI: ∀ x∈ I,0 < a x:=by
    intro x hx
    rcases hx with hx | hx
    · apply lt_of_le_of_ne (haT x (hLT hx.1))
      intro hz
      exact hx.2 (hCV₀ ⟨hLT hx.1,hz.symm⟩)
    · exact haE x hx
  let P₀:=(P ∩ I) ∪ E
  have hP₀:P₀.Finite:=(hP.inter_of_left I).union hE
  have hP₀I:P₀ ⊆ I:=union_subset inter_subset_right subset_union_right
  have hlocalI: ∀ p∈ I \ P₀,∃ N:Set Base,IsOpen N∧p∈ N∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ I ∩ N,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0:=by
    intro p hp
    have hpE:p ∉ E:=fun h=>hp.2 (Or.inr h)
    have hpL:p∈ L:=(hp.1.resolve_right hpE).1
    obtain ⟨N,hN,hpN,f,hf,hzero,hderiv⟩:=hlocal p ⟨hpL,fun h=>hp.2 (Or.inl ⟨h,hp.1⟩)⟩
    refine ⟨N ∩ Eᶜ,hN.inter hE.isClosed.isOpen_compl,⟨hpN,hpE⟩,f,hf.mono inter_subset_left,?_,hderiv⟩
    intro x hx
    have hxL:=hx.1.resolve_right hx.2.2
    exact hzero x ⟨hxL.1,hx.2.1⟩
  let X (i:ι):= ↥(K i ×ˢ Icc (0:ℝ) 1)
  let (i:ι):CompactSpace (X i):=isCompact_iff_compactSpace.mp ((hK i).prod isCompact_Icc)
  let C (i:ι):Set (X i):={w | w.val.1∈ closure V₀}
  let Q (i:ι):Set (X i):={w | w.val.1 ∉ V₀}
  have hC' (i:ι):IsClosed (C i):=isClosed_closure.preimage (continuous_fst.comp continuous_subtype_val)
  have hQ' (i:ι):IsClosed (Q i):=hV₀.isClosed_compl.preimage (continuous_fst.comp continuous_subtype_val)
  have hcover (i:ι): ∀ w:X i,w∈ C i ∨ w∈ Q i:=by
    intro w
    by_cases h:w.val.1∈ V₀
    · exact Or.inl (subset_closure h)
    · exact Or.inr h
  have hthreshold (i:ι):=Zoj (hC' i) (hQ' i) (hcover i)
    sLo B D hsLo hB hD
  choose H hH htransfer using hthreshold
  obtain ⟨Hbase,hHbase,hHHbase⟩:=Zyu H
  let Y:= ↥(E ×ˢ Icc (0:ℝ) 1)
  let:CompactSpace Y:=isCompact_iff_compactSpace.mp (hE.isCompact.prod isCompact_Icc)
  obtain ⟨Hcross,hHcross,hcross⟩:=Zoi (X:=Y)
    sLo sHi B D slopeBound hsLo hsHi hB hD hSlope
  obtain ⟨Hnormal,hHnormal,hnormal⟩:=Zoh (X:=Y)
    sLo sHi B D slopeBound hsLo hsHi hB hD hSlope
  let H₀:=max Hbase (max Hcross Hnormal)
  have hH₀:0 < H₀:=hHbase.trans_le (le_max_left _ _)
  have hHH₀ (i:ι):H i≤ H₀:=(hHHbase i).trans (le_max_left _ _)
  have hCrossH:Hcross≤ H₀:=(le_max_left _ _).trans (le_max_right _ _)
  have hNormalH:Hnormal≤ H₀:=(le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Z,hTZ,hZΩ,l,hamp,hzero,α,hα,hper,hvel,hsmall,hprofile,hturn⟩:=
    hconstruct I P₀ hIc hIT haI hP₀ hP₀I hlocalI H₀ hH₀.le
  have hgood (i:ι): ∃ η:ℝ,0 < η∧ ∀ z:ℝ,0 < z→ z < η→
      ∀ w:X i,∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ p:Base,
      ‖zaO G z p-zfr F a e₁ e₂ α w.val‖ < η→
      k i w.val.1≤ zco (zaq G dx dx) (zaq G dx dy) (zaq G dy dy) p→
      zaf G (b i w.val.1,c i w.val.1) (b i w.val.1,c i w.val.1) p≠ 0∧
      normalize (zaf G (b i w.val.1,c i w.val.1) (b i w.val.1,c i w.val.1) p)≠
        -zbt (zaO G z p):=by
    let J:X i→ zbI:=fun w=>zfr F a e₁ e₂ α w.val
    have hJ:Continuous J:=by
      exact ((ZgZ hF ha hΩ hZΩ h₁ h₂ hα).continuousOn.mono
        (fun w hw=>⟨hTZ (mem_image_of_mem _ (hKT i hw.1)),mem_univ _⟩)).domRestrict
    have hd (w:X i):=hprofile w.val.1 (hKT i w.property.1) w.val.2
    have hturn': ∀ w∈ Q i,zbE (J w) 3=0→
        H i+2 < |zbE (J w) 2| :=by
      intro w hw hz
      have hh:=hturn w.val.1 (Or.inl ⟨mem_iUnion.mpr ⟨i,w.property.1⟩,hw⟩) w.val.2 w.property.2 hz
      linarith [hHH₀ i]
    apply htransfer i J hJ (fun w=>(hd w).1) (fun w=>(hd w).2.1)
      (fun w=>(hd w).2.2.2) hturn'
      (fun w=>b i w.val.1) (fun w=>c i w.val.1) (fun w=>k i w.val.1)
      ((hb i).continuous.comp (continuous_fst.comp continuous_subtype_val))
      ((hc i).continuous.comp (continuous_fst.comp continuous_subtype_val))
      ((hk i).continuous.comp (continuous_fst.comp continuous_subtype_val))
      (fun w=>hbc i w.val.1 w.property.1) (fun w=>hkb i w.val.1 w.property.1)
    intro w hw
    have hWmem:w.val.1∈ W i:=mem_iInter.mp (hV₀W hw).2 i
    have hVmem:w.val.1∈ V:=(hV₀W hw).1
    have hθ:=(hsmall w.val.1 hVmem w.val.2).trans_le (hδε i)
    obtain ⟨hS,hD'⟩:=ZTe hF ha hΩ hZΩ h₁ h₂ hframe hα
      (hTZ (mem_image_of_mem _ (hKT i w.property.1))) w.val.2
    change 0 < (zbE _ 1 * _ + zbE _ 0 * _)^2 + _
    rw [hS,hD']
    exact hcollar i w.val.1 ⟨w.property.1,hWmem⟩ _ hθ
  choose η hη hgood' using hgood
  obtain ⟨η₀,hη₀,hη₀η⟩:=zww hη
  let J:Y→ zbI:=fun w=>zfr F a e₁ e₂ α w.val
  have hJ:Continuous J:=
    ((ZgZ hF ha hΩ hZΩ h₁ h₂ hα).continuousOn.mono
      (fun w hw=>⟨hTZ (mem_image_of_mem _ (hET hw.1)),mem_univ _⟩)).domRestrict
  have hd (w:Y):=hprofile w.val.1 (hET w.property.1) w.val.2
  have ht (w:Y) (hz:zbE (J w) 3=0):=
    hturn w.val.1 (Or.inr w.property.1) w.val.2 w.property.2 hz
  obtain ⟨ηc,hηc,hcross'⟩:=hcross J hJ (fun w=>(hd w).1) (fun w=>(hd w).2.1)
    (fun w=>(hd w).2.2.1) (fun w=>(hd w).2.2.2)
    (fun w hz=>lt_of_le_of_lt (add_le_add hCrossH le_rfl) (ht w hz))
  obtain ⟨ηn,hηn,hnormal'⟩:=hnormal J hJ (fun w=>(hd w).1) (fun w=>(hd w).2.1)
    (fun w=>(hd w).2.2.1) (fun w=>(hd w).2.2.2)
    (fun w hz=>lt_of_le_of_lt (add_le_add hNormalH le_rfl) (ht w hz))
  let ηall:=min η₀ (min ηc ηn)
  have hηall:0 < ηall:=lt_min hη₀ (lt_min hηc hηn)
  have hηcurve:ηall≤ η₀:=min_le_left _ _
  have hηcross:ηall≤ ηc:=(min_le_right _ _).trans (min_le_left _ _)
  have hηnormal:ηall≤ ηn:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨Z,hTZ,fun j hj=>hΩ (hZΩ hj),l,hamp,hzero,e₁,e₂,α,h₁.mono hZΩ,h₂.mono hZΩ,
    hα,hper,hvel,(fun x hx t=>(hprofile x hx t).1),ηall,hηall,?_,?_⟩
  · intro z hz hzη i x hx t ht G hG p herr hcurv
    exact hgood' i z hz (hzη.trans_le (hηcurve.trans (hη₀η i))) ⟨(x,t),hx,ht⟩ G hG p
      (herr.trans_le (hηcurve.trans (hη₀η i))) hcurv
  · intro z hz hzη x hx t ht G hG p herr κ hκ hcurv r s hr hs
    obtain ⟨hleft,hright⟩:=hcross' z hz (hzη.trans_le hηcross) ⟨(x,t),hx,ht⟩
      G hG p (herr.trans_le hηcross) κ hκ hcurv r s hr hs
    exact ⟨hleft,hright,hnormal' z hz (hzη.trans_le hηnormal) ⟨(x,t),hx,ht⟩
      G hG p (herr.trans_le hηnormal) hcurv r s hr hs⟩
end SV
end SR
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR
namespace SV
open SM RM VF NF za2 zax zai zbh
variable {ι:Type*} [Finite ι]
lemma zQU {F n:Base→ Vec} {a:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (ha:ContDiff ℝ ∞ a)
    {T U:Set Base} (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ F p))
    (hN: ∀ p∈ U,zaa dx F p ⬝ᵥ n p=0∧zaa dy F p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zcp (zcB F) Prod.fst p dy dy)
    (haT: ∀ p∈ T,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→ zaf F dy dy p≠ 0∧
      normalize (zaf F dy dy p)≠ -n p)
    {K:ι→ Set Base} (hK: ∀ i,IsCompact (K i)) (hKT: ∀ i,K i ⊆ T)
    {P:Set Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ i,K i) \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ (⋃ i,K i) ∩ N,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0)
    {E:Set Base} (hE:E.Finite) (hET:E ⊆ T) (haE: ∀ x∈ E,0 < a x)
    (slopeBound:ℝ) (hSlope:0≤ slopeBound)
    {b c k:ι→ Base→ ℝ}
    (hb: ∀ i,ContDiff ℝ ∞ (b i)) (hc: ∀ i,ContDiff ℝ ∞ (c i))
    (hk: ∀ i,ContDiff ℝ ∞ (k i))
    (hbc: ∀ i,∀ x∈ K i,b i x≠ 0 ∨ c i x≠ 0)
    (B:ℝ) (hB:0≤ B) (hkb: ∀ i,∀ x∈ K i,-B≤ k i x)
    (hold: ∀ i,∀ x∈ K i,a x=0→
      0 < ((zaa dy (zaa dx F) x ⬝ᵥ normalize (zaf F dy dy x))*b i x +
        Real.sqrt (zaf F dy dy x ⬝ᵥ zaf F dy dy x)*c i x)^2 + k i x*(b i x)^2):
    ∃ Z:TopologicalSpace.Opens zbo,
      zaZ F '' T ⊆ Z∧(Z:Set zbo) ⊆ zkZ U n a∧
    ∃ O:TopologicalSpace.Opens JP.LowJet,(O:Set JP.LowJet) ⊆ zg1 Z∧
    ∃ l:Loop O,
      IsCompact (JP.lowJet (F ∘ zac) '' (zac ⁻¹' T))∧
      JP.lowJet (F ∘ zac) '' (zac ⁻¹' T) ⊆ O∧
      l.zdG (a ∘ zac)∧
      (∀ J∈ O,a (zac (JP.zdJ J))=0→
        ∀ t,l.velocity (J,t)=normal J)∧
    ∃ e₁ e₂:zbo→ Vec,∃ α:zbo × ℝ→ ℝ,
      ContDiffOn ℝ ∞ e₁ Z∧ContDiffOn ℝ ∞ e₂ Z∧ContDiffOn ℝ ∞ α (Z ×ˢ univ)∧
      (∀ j∈ Z,Function.Periodic (fun t=>α (j,t)) 1)∧
      (∀ J t,l.velocity (J,t)=zcY (normal J) (a (decode J).1) •
        direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))∧
    (∀ x∈ T,∀ t:ℝ,zfr F a e₁ e₂ α (x,t)∈ zcG)∧
    ∃ η:ℝ,0 < η∧
      (∀ z:ℝ,0 < z→ z < η→
      ∀ i,∀ x∈ K i,∀ t∈ Icc (0:ℝ) 1,∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ p:Base,
      ‖zaO G z p-zfr F a e₁ e₂ α (x,t)‖ < η→
      k i x≤ zco (zaq G dx dx) (zaq G dx dy) (zaq G dy dy) p→
      zaf G (b i x,c i x) (b i x,c i x) p≠ 0∧
      normalize (zaf G (b i x,c i x) (b i x,c i x) p)≠
        -zbt (zaO G z p))∧
      ∀ z:ℝ,0 < z→ z < η→ ∀ x∈ E,∀ t∈ Icc (0:ℝ) 1,
      ∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ p:Base,
      ‖zaO G z p-zfr F a e₁ e₂ α (x,t)‖ < η→
      ∀ κ:ℝ,
      zco (zaq G dx dx) (zaq G dx dy) (zaq G dy dy) p=
        κ*gramDet (zaa dx G p) (zaa dy G p)→
      -B≤ zco (zaq G dx dx) (zaq G dx dy) (zaq G dy dy) p→
      ∀ r s:ℝ,|r| ≤ slopeBound→ |s| ≤ slopeBound→
        0 < zbs G (1,r) (1,s) p κ∧
        0 < zbs G (1,s) (1,r) p κ∧
        ((0 < zaf G (1,r) (1,r) p ⬝ᵥ zbt (zaO G z p)∧
          0 < zaf G (1,s) (1,s) p ⬝ᵥ zbt (zaO G z p)) ∨
         (0 < zaf G (1,r) (1,r) p ⬝ᵥ zaf G (1,s) (1,s) p∧
           ∃ w:Vec,zbt (zaO G z p) ⬝ᵥ w=0∧
             0 < zaf G (1,r) (1,r) p ⬝ᵥ w∧
             0 < zaf G (1,s) (1,s) p ⬝ᵥ w)):=by
  obtain ⟨Z,hTZ,hZU,l,hl,⟨W,hW,hCW,hzero⟩,e₁,e₂,α,h₁,h₂,hα,hper,hvel,hreg,η,hη,hcurves,hcross⟩:=
    ZjS hF ha hT hU hTU hn hI hN hHess haT hboundary
      hK hKT hP hlocal hE hET haE slopeBound hSlope hb hc hk hbc B hB hkb hold
  let Q:=JP.lowJet (F ∘ zac) '' (zac ⁻¹' T)
  have hQ:Q ⊆ zg1 Z:=by
    rintro _ ⟨p,hp,rfl⟩
    exact zQY hF (hTZ (mem_image_of_mem _ hp))
  have hepos (J:JP.LowJet):
      (decode J).1=zac (JP.zdJ J):=rfl
  have hamp:l.zdG (a ∘ zac):=by
    intro J _
    exact hl J
  have hQW: ∀ J∈ Q,(a ∘ zac) (JP.zdJ J)=0→
      J∈ decode ⁻¹' W:=by
    rintro _ ⟨p,hp,rfl⟩ hz
    rw [JP.zqq] at hz
    change decode (JP.lowJet (F ∘ zac) p)∈ W
    rw [zkB hF]
    exact hCW (mem_image_of_mem _ ⟨hp,hz⟩)
  have hz: ∀ J∈ decode ⁻¹' W,
      (a ∘ zac) (JP.zdJ J)=0→
      ∀ t,l.velocity (J,t)=normal J:=by
    intro J hJ haJ t
    apply hzero J hJ _ t
    rw [hepos]
    exact haJ
  obtain ⟨O,hQO,hOZ,l',ha',hvel',hz'⟩:=l.ZeR (ha.comp zac.contDiff) hamp
    hQ (hW.preimage zp3.continuous) hQW hz
  refine ⟨Z,hTZ,hZU,O,hOZ,l',?_,hQO,ha',hz',e₁,e₂,α,h₁,h₂,hα,hper,?_,hreg,η,hη,hcurves,hcross⟩
  · exact (zac.toHomeomorph.isCompact_preimage.mpr hT).image
      (JP.zep (hF.comp zac.contDiff)).continuous
  · intro J t
    rw [hvel']
    exact hvel J t
end SV
end SR
end
end OAI

section
namespace OAI.SR.SV
open Set Filter
open scoped ContDiff Topology Matrix
open SM RM VF NF za2 zax zai zbh
lemma prove_R3Prop_CurveLoop : R3Prop_CurveLoop := by
  intro ι _ F n a hF ha T U hT hU hTU hn hI hN hHess haT hboundary K hK hKT P hP hlocal E hE hET haE slopeBound hSlope b c k hb hc hk hbc B hB hkb hold
  exact zQU hF ha hT hU hTU hn hI hN hHess haT hboundary hK hKT hP hlocal hE hET haE slopeBound hSlope hb hc hk hbc B hB hkb hold
end OAI.SR.SV
end

end

theorem OMA.solution : OMA.R_mo_78026_R3_H3_R1_H4_R1.H2 :=
  OAI.SR.SV.prove_R3Prop_CurveLoop
