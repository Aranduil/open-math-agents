import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

open Real Finset Set Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane MeasureTheory
open scoped Classical MatrixGroups BigOperators ComplexConjugate InnerProductSpace ContDiff Interval Pointwise
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1

def H1 : Prop :=
  ∀ p k:ℕ,∀ hp:p.Prime,∀ a d:ℤ,(¬ (p:ℤ)∣a∨¬ (p:ℤ)∣d)→letI:NeZero (p^k):=⟨pow_ne_zero _ hp.ne_zero⟩
 ‖∑ u:ZMod (p^k),if IsUnit u then
 ZMod.stdAddChar ((a:ZMod (p^k))*u+(d:ZMod (p^k))*u⁻¹) else 0‖
 ≤ ((k+1:ℕ):ℝ)*Real.sqrt (p^k:ℕ)

def H2 : Prop :=
  (∀ p k:ℕ,∀ hp:p.Prime,∀ a d:ℤ,(¬ (p:ℤ)∣a∨¬ (p:ℤ)∣d)→letI:NeZero (p^k):=⟨pow_ne_zero _ hp.ne_zero⟩
 ‖∑ u:ZMod (p^k),if IsUnit u then
 ZMod.stdAddChar ((a:ZMod (p^k))*u+(d:ZMod (p^k))*u⁻¹) else 0‖
 ≤ ((k+1:ℕ):ℝ)*sqrt (p^k:ℕ)) →
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G:ℕ→Subgroup A.range:=fun q=>(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ(q:ℕ):Measure ℍ:=volume.restrict (⋃ i:A.range⧸G q,i.out⁻¹•fdo)
 ∀ (f:ℝ→ℝ)(a b:ℝ),
 0<a→a<b→ ContDiff ℝ 1 f→(∀ y∉Set.Icc a b,f y=0)→(∀ y,0≤f y)→(∃ y∈Set.Icc a b,0<f y)→∃ C≥(0:ℝ),∀ q:ℕ,0<q→∀ (τ:Multiplicative ℤ→*G q),(∀ k,(τ k:A.range)=A.rangeRestrict (ModularGroup.T^k.toAdd))→∀ m:Measure ℍ,m=μ q→let H:=Lp ℂ 2 m
 let X:=WithLp 2 (H×WithLp 2 (H×H))
 let d(f:ℍ→ℂ)(v:ℂ)(z:ℍ):ℂ:=(z.im:ℂ)*fderiv ℝ (f∘ofComplex) z v
 ∀ B:Submodule ℂ X,B=Submodule.span ℂ {u|∃ f:ℍ→ℂ,
 (∀ z:ℍ,ContDiffAt ℝ 1 (f∘ofComplex) (z:ℂ))∧(∀ (γ:G q) z,f (γ•z)=f z)∧∃ (h:MemLp f 2 m)(h₁:MemLp (d f 1) 2 m)(h₂:MemLp (d f Complex.I) 2 m),
 u=WithLp.toLp 2 (h.toLp f,WithLp.toLp 2 (h₁.toLp (d f 1),h₂.toLp (d f Complex.I)))}→let p:X→L[ℂ] H:=WithLp.fstL 2 ℂ _ _
 let Z:=B.map p.toLinearMap
 let E:=B.topologicalClosure
 let S:=Z.topologicalClosure
 ∀ [CompleteSpace E] [CompleteSpace S] [ContinuousFunctionalCalculus ℝ (S→L[ℂ] S) IsSelfAdjoint],
 ∀ (J:E→L[ℂ] S),(∀ x,(J x).val=p x.val)→let T:S→L[ℂ] S:=J.comp (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=E) (F:=S) J)
 ∀ hT:IsSelfAdjoint T,
 
 ∀ (N Y:ℝ)(U:Finset ℤ)(c:ℤ→ℂ),0<N→1≤Y→(∀ n∈U,n≠0∧(n.natAbs:ℝ)∈Set.Icc N (2*N))→let F(z:ℍ):ℂ:=∑' j:G q⧸τ.range,(let x:=j.out⁻¹•z; ∑ n∈U,c n*((f (n.natAbs*x.im):ℂ)*Complex.exp (n*(2*π*Complex.I)*(x.re:ℂ))/((sqrt n.natAbs:ℝ):ℂ)))
 ∀ (v:S),(v.val:ℍ→ℂ)=ᵐ[m] F→∀ g w:C(spectrum ℝ T,ℝ),(∀ r:spectrum ℝ T,(r:ℝ)∉Set.Icc (4/5:ℝ) 1→ g r=0)→(∀ r,|g r|≤1)→(∀ r:spectrum ℝ T,w r=g r*Y^(sqrt (5/4-(max (r:ℝ) (1/2))⁻¹)))→‖cfcHom hT w v‖^2≤C*(1+sqrt (N*Y/q))*(1+sqrt (N/q))*(∑ n∈U,‖c n‖^2)

set_option maxHeartbeats 1500000 in

theorem main : H1→H2→OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := fun hWeil hSharp=>⟨hWeil,hSharp hWeil⟩

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
