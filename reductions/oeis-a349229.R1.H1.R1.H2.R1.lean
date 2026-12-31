import OMAReductions.R_oeis_a349229_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a349229_R1_H1_R1_H2_R1
open Finset Filter
open scoped Classical ComplexConjugate Topology
open Asymptotics HurwitzZeta
open scoped Real
def H1 : Prop :=
  let L:=Real.log
  let E:=Real.exp
  let D (s:ℂ):=deriv riemannZeta s/riemannZeta s
  (∀ B R U:ℝ,1< B→0< U→U< R→R<1→∀ f:ℂ→ℂ,
  (∀ z∈Metric.closedBall (0:ℂ) 1,AnalyticAt ℂ f z)→f 0=1→
  let S:={z|z∈Metric.closedBall (0:ℂ) U ∧ f z=0}
  ∀ h:S.Finite,∀ g:ℂ→ℂ→ℂ,(∀ w∈S,AnalyticAt ℂ (g w) w ∧ g w w≠0 ∧ ∀ᶠ z in 𝓝 w,f z=(z-w)^(analyticOrderAt f w).toNat*g w z)→
  (∀ z:ℂ,‖z‖≤ R→‖f z‖≤ B)→
  (∑ w∈h.toFinset,((analyticOrderAt f w).toNat:ℝ))≤1/Real.log (R/U)*Real.log B ∧
  ∀ a b:ℝ,0< a→a< b→b< U→∀ z∈Metric.closedBall (0:ℂ) a \ S,
  ‖deriv f z/f z-∑ w∈h.toFinset,(analyticOrderAt f w).toNat/(z-w)‖≤
  (16*b^2/(b-a)^3+1/((R^2/U-U)*Real.log (R/U)))*Real.log B)→(∃ C:ℝ,1< C ∧ ∀ d:ℝ,0< d→‖-D (1+d)-1/(d:ℂ)‖≤ C) ∧ (∃ C:ℝ,1< C ∧ ∀ t:ℝ,2< |t|→∀ d:ℝ,0< d ∧ d<1→(-D (1+d+(2*(t:ℝ))*Complex.I)).re≤ C*L (|t|+2)) ∧ (∃ A C:ℝ,0< C ∧ A∈Set.Ioc (0:ℝ) (1/2) ∧
  (∀ σ t:ℝ,3< |t|→σ∈Set.Ici (1-A/L |t|)→‖D (σ+t*Complex.I)‖≤ C*L |t|^9) ∧
  ∀ T:ℝ,3≤ T→DifferentiableOn ℂ D ((Set.Icc (1-A/L T^1) 2 ×ℂ Set.Icc (-T) T) \ {1}))

def H2 : Prop :=
  let L:=Real.log
  let E:=Real.exp
  let D (s:ℂ):=deriv riemannZeta s/riemannZeta s
  let E:=Real.exp
  (∃ A C:ℝ,0< C ∧ A∈Set.Ioc (0:ℝ) (1/2) ∧
  (∀ σ t:ℝ,3< |t|→σ∈Set.Ici (1-A/L |t|)→‖D (σ+t*Complex.I)‖≤ C*L |t|^9) ∧
  ∀ T:ℝ,3≤ T→DifferentiableOn ℂ D ((Set.Icc (1-A/L T^1) 2 ×ℂ Set.Icc (-T) T) \ {1}))→(∃ c:ℝ,0< c ∧ ((fun x:ℝ=>(range ⌊x+1⌋₊).sum ArithmeticFunction.vonMangoldt)-id) =O[atTop] (fun x:ℝ=> x*E (-c*(L x)^(1/2:ℝ))))

theorem main : H1 → H2 → OMA.R_oeis_a349229_R1_H1_R1.H2 := by
  intro h k d
  obtain ⟨a,b,c⟩ := h d
  exact ⟨a,b,k c⟩
end OMA.R_oeis_a349229_R1_H1_R1_H2_R1
