import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Transfer and dilation have the same reference function but independent uniform constants. -/
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Function MeasureTheory Set
open scoped MatrixGroups Pointwise Topology InnerProductSpace ComplexConjugate ContDiff
open scoped Interval
open Filter Finset Real
open scoped Topology Classical BigOperators FourierTransform ContDiff ArithmeticFunction.zeta
open scoped SchwartzMap
open MeasureTheory
open scoped Interval
open scoped NNReal ENNReal
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1

def H1 : Prop :=
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G:ℕ→Subgroup A.range:=fun q=>(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ (q:ℕ):Measure ℍ:=volume.restrict (⋃ i:A.range⧸G q,i.out⁻¹•fdo)
 ∀ (a b:ℝ)(f:ℝ→ℝ),0<a→a<b→(∀ x∉Set.Icc a b,f x=0)→ ContDiff ℝ 1 f→(∀ x,0≤f x)→(∃ x∈Set.Icc a b,0<f x)→∃ C≥(0:ℝ),∀ q:ℕ,0<q→∀ (τ:Multiplicative ℤ→*G q),(∀ k,(τ k:A.range)=A.rangeRestrict (ModularGroup.T^k.toAdd))→∀ m:Measure ℍ,m=μ q→let H:=Lp ℂ 2 m
 let X:=WithLp 2 (H×WithLp 2 (H×H))
 let d (f:ℍ→ℂ)(v:ℂ)(z:ℍ):ℂ:=(z.im:ℂ)*fderiv ℝ (f∘ofComplex) z v
 ∀ B:Submodule ℂ X,B=Submodule.span ℂ {u|∃ f:ℍ→ℂ,
 (∀ z:ℍ,ContDiffAt ℝ 1 (f∘ofComplex) (z:ℂ))∧(∀ (γ:G q) z,f (γ•z)=f z)∧∃ (h:MemLp f 2 m)(h₁:MemLp (d f 1) 2 m)(h₂:MemLp (d f Complex.I) 2 m),
 u=WithLp.toLp 2 (h.toLp f,WithLp.toLp 2 (h₁.toLp (d f 1),h₂.toLp (d f Complex.I)))}→let p:X→L[ℂ] H:=WithLp.fstL 2 ℂ _ _
 let Z:=B.map p.toLinearMap
 let E:=B.topologicalClosure
 let S:=Z.topologicalClosure
 ∀ [CompleteSpace E] [CompleteSpace S] [ContinuousFunctionalCalculus ℝ (S→L[ℂ] S) IsSelfAdjoint],
 ∀ (J:E→L[ℂ] S),(∀ x,(J x).val=p x.val)→let T:S→L[ℂ] S:=J.comp (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=E) (F:=S) J)
 ∀ hT:IsSelfAdjoint T,
 ∀ (U:Finset ℤ)(c:ℤ→ℂ),(∀ n∈U,n≠0)→let F (w:ℝ→ℝ)(Y:ℝ)(z:ℍ):ℂ:=∑' j:G q⧸τ.range,(let x:=j.out⁻¹•z; ∑ n∈U,c n*((w (Y*(n.natAbs*x.im))/sqrt Y:ℝ):ℂ)*
 Complex.exp (n*(2*π*Complex.I)*(x.re:ℂ))/((sqrt n.natAbs:ℝ):ℂ))
 ∀ (Y M:ℝ)(w:ℝ→ℝ),1≤Y→0≤M→ ContDiff ℝ 1 w→(∀ x∉Set.Icc a b,w x=0)→(∀ x,|w x|≤M)→∀ v u:S,(v.val:ℍ→ℂ)=ᵐ[m] F w Y→(u.val:ℍ→ℂ)=ᵐ[m] F f 1→∀ g:C(spectrum ℝ T,ℝ),(∀ r:spectrum ℝ T,(r:ℝ)∉Set.Icc (4/5:ℝ) 1→ g r=0)→∃ m:C(spectrum ℝ T,ℝ),
 (∀ r:spectrum ℝ T,(r:ℝ)∈Set.Icc (4/5:ℝ) 1→|m r|≤C*M*(1+log Y)*Y^(sqrt (5/4-(max (r:ℝ) (1/2))⁻¹)))∧cfcHom hT g v=cfcHom hT (g*m) u

def H2 : Prop :=
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G:ℕ→Subgroup A.range:=fun q=>(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ (q:ℕ):Measure ℍ:=volume.restrict (⋃ i:A.range⧸G q,i.out⁻¹•fdo)
 ∀ (f:ℝ→ℝ)(a b:ℝ),0<a→a<b→ ContDiff ℝ 1 f→(∀ y∉Set.Icc a b,f y=0)→(∀ y,0≤f y)→(∃ y∈Set.Icc a b,0<f y)→∃ C>0,∀ q:ℕ,0<q→∀ (τ:Multiplicative ℤ→*G q),(∀ k,(τ k:A.range)=A.rangeRestrict (ModularGroup.T^k.toAdd))→∀ m:Measure ℍ,m=μ q→let H:=Lp ℂ 2 m
 let X:=WithLp 2 (H×WithLp 2 (H×H))
 let d (f:ℍ→ℂ)(v:ℂ)(z:ℍ):ℂ:=(z.im:ℂ)*fderiv ℝ (f∘ofComplex) z v
 ∀ B:Submodule ℂ X,B=Submodule.span ℂ {u|∃ f:ℍ→ℂ,
 (∀ z:ℍ,ContDiffAt ℝ 1 (f∘ofComplex) (z:ℂ))∧(∀ (γ:G q) z,f (γ•z)=f z)∧∃ (h:MemLp f 2 m)(h₁:MemLp (d f 1) 2 m)(h₂:MemLp (d f Complex.I) 2 m),
 u=WithLp.toLp 2 (h.toLp f,WithLp.toLp 2 (h₁.toLp (d f 1),h₂.toLp (d f Complex.I)))}→let p:X→L[ℂ] H:=WithLp.fstL 2 ℂ _ _
 let Z:=B.map p.toLinearMap
 let E:=B.topologicalClosure
 let S:=Z.topologicalClosure
 ∀ [CompleteSpace E] [CompleteSpace S] [ContinuousFunctionalCalculus ℝ (S→L[ℂ] S) IsSelfAdjoint],
 ∀ (J:E→L[ℂ] S),(∀ x,(J x).val=p x.val)→let T:S→L[ℂ] S:=J.comp (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=E) (F:=S) J)
 ∀ hT:IsSelfAdjoint T,
 ∀ (U:Finset ℤ)(c:ℤ→ℂ),(∀ n∈U,n≠0)→let F (Y:ℝ)(z:ℍ):ℂ:=∑' j:G q⧸τ.range,(let x:=j.out⁻¹•z; ∑ n∈U,c n*(((f (Y*(n.natAbs*x.im))/sqrt Y:ℝ):ℂ)*Complex.exp (n*(2*π*Complex.I)*(x.re:ℂ))/((sqrt n.natAbs:ℝ):ℂ)))
 ∀ (v:S),(v.val:ℍ→ℂ)=ᵐ[m] F 1→∀ (Y:ℝ),1≤Y→∀ g w:C(spectrum ℝ T,ℝ),(∀ r:spectrum ℝ T,(r:ℝ)∉Set.Icc (4/5:ℝ) 1→ g r=0)→(∀ r,|g r|≤1)→(∀ r:spectrum ℝ T,w r=g r*Y^(sqrt (5/4-(max (r:ℝ) (1/2))⁻¹)))→‖cfcHom hT w v‖≤C*sqrt (∫ z,‖F Y z‖^2 ∂m)

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro ht hd
  unfold H1 at ht
  unfold H2 at hd
  unfold OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3
  intro A G μ a b f ha hab hs hf hf₀ hf₁
  obtain ⟨C,hC,hT'⟩ := ht a b f ha hab hs hf hf₀ hf₁
  obtain ⟨D,hD,hD'⟩ := hd f a b ha hab hf hs hf₀ hf₁
  refine ⟨C,hC,D,hD,?_⟩
  intro q hq τ hτ m hm H X d B hB p Z E S iE iS iC J hJ T hT I c hn F Y hY u hu g hg W
  constructor
  · intro M w hM hw hws hwM v hv
    exact hT' q hq τ hτ m hm B hB J hJ hT I c hn Y M w hY hM hw hws hwM v u hv hu g hg
  · intro w hg' hw
    have h := hD' q hq τ hτ m hm B hB J hJ hT I c hn
    let R (y : ℝ) (z : ℍ) : ℂ := ∑' j : G q ⧸ τ.range, (let x := j.out⁻¹ • z;
      ∑ n ∈ I, c n * (((f (y*(n.natAbs*x.im))/sqrt y:ℝ):ℂ) *
        Complex.exp (n*(2*π*Complex.I)*(x.re:ℂ))/((sqrt n.natAbs:ℝ):ℂ)))
    have hr (y : ℝ) : R y = F f y := by
      funext z
      dsimp only [R,F]
      simp only [← mul_div_assoc,← mul_assoc]
    have hu' : (u.val : ℍ → ℂ) =ᵐ[m] R 1 := by rw [hr]; exact hu
    have hh : ‖cfcHom hT w u‖ ≤ D*sqrt (∫ z, ‖R Y z‖^2 ∂m) := h u hu' Y hY g w hg hg' hw
    rw [hr] at hh
    exact hh
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
