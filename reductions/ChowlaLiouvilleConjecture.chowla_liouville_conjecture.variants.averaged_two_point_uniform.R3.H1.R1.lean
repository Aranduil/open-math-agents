import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R3
import Mathlib

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R3_H1_R1
open Finset Filter
open scoped Classical ComplexConjugate Topology
open Asymptotics HurwitzZeta
open scoped Real
def H1 : Prop :=
  ∀ B R U:ℝ,1< B→0< U→U< R→R<1→∀ f:ℂ→ℂ,
  (∀ z∈Metric.closedBall (0:ℂ) 1,AnalyticAt ℂ f z)→f 0=1→
  let S:={z|z∈Metric.closedBall (0:ℂ) U ∧ f z=0}
  ∀ h:S.Finite,∀ g:ℂ→ℂ→ℂ,(∀ w∈S,AnalyticAt ℂ (g w) w ∧ g w w≠0 ∧ ∀ᶠ z in 𝓝 w,f z=(z-w)^(analyticOrderAt f w).toNat*g w z)→
  (∀ z:ℂ,‖z‖≤ R→‖f z‖≤ B)→
  (∑ w∈h.toFinset,((analyticOrderAt f w).toNat:ℝ))≤1/Real.log (R/U)*Real.log B ∧
  ∀ a b:ℝ,0< a→a< b→b< U→∀ z∈Metric.closedBall (0:ℂ) a \ S,
  ‖deriv f z/f z-∑ w∈h.toFinset,(analyticOrderAt f w).toNat/(z-w)‖≤
  (16*b^2/(b-a)^3+1/((R^2/U-U)*Real.log (R/U)))*Real.log B

def H2 : Prop :=
  let L:=Real.log
  let E:=Real.exp
  let D (s:ℂ):=deriv riemannZeta s/riemannZeta s
  let E:=Real.exp
  (∀ B R U:ℝ,1< B→0< U→U< R→R<1→∀ f:ℂ→ℂ,
  (∀ z∈Metric.closedBall (0:ℂ) 1,AnalyticAt ℂ f z)→f 0=1→
  let S:={z|z∈Metric.closedBall (0:ℂ) U ∧ f z=0}
  ∀ h:S.Finite,∀ g:ℂ→ℂ→ℂ,(∀ w∈S,AnalyticAt ℂ (g w) w ∧ g w w≠0 ∧ ∀ᶠ z in 𝓝 w,f z=(z-w)^(analyticOrderAt f w).toNat*g w z)→
  (∀ z:ℂ,‖z‖≤ R→‖f z‖≤ B)→
  (∑ w∈h.toFinset,((analyticOrderAt f w).toNat:ℝ))≤1/Real.log (R/U)*Real.log B ∧
  ∀ a b:ℝ,0< a→a< b→b< U→∀ z∈Metric.closedBall (0:ℂ) a \ S,
  ‖deriv f z/f z-∑ w∈h.toFinset,(analyticOrderAt f w).toNat/(z-w)‖≤
  (16*b^2/(b-a)^3+1/((R^2/U-U)*Real.log (R/U)))*Real.log B)→(∃ C:ℝ,1< C ∧ ∀ d:ℝ,0< d→‖-D (1+d)-1/(d:ℂ)‖≤ C) ∧ (∃ C:ℝ,1< C ∧ ∀ t:ℝ,2< |t|→∀ d:ℝ,0< d ∧ d<1→(-D (1+d+(2*(t:ℝ))*Complex.I)).re≤ C*L (|t|+2)) ∧ (∃ c:ℝ,0< c ∧ ((fun x:ℝ=>(range ⌊x+1⌋₊).sum ArithmeticFunction.vonMangoldt)-id) =O[atTop] (fun x:ℝ=> x*E (-c*(L x)^(1/2:ℝ))))

def H3 : Prop :=
  let L:=Real.log
  let E:=Real.exp
  (∃ c:ℝ,0< c ∧ ((fun x:ℝ=>(range ⌊x+1⌋₊).sum ArithmeticFunction.vonMangoldt)-id) =O[atTop] (fun x:ℝ=> x*E (-c*(L x)^(1/2:ℝ))))→((∃ C B:ℝ,0< C ∧ 1< B ∧ ∀ (x H:ℝ) (P:Finset ℕ),B≤ H→
  (∀ p∈P,p.Prime ∧ x<(p:ℝ) ∧ (p:ℝ)≤ x+H)→(P.card:ℝ)≤ C*H/L H) ∧ (∃ c C:ℝ,0< c ∧ 0≤ C ∧ ∀ x:ℝ,2≤ x→|(∑ n∈Icc 0 ⌊x⌋₊,if n.Prime then L n else 0)-x|≤ C*x*E (-c*Real.sqrt (L x))))

def H4 : Prop :=
  let L:=Real.log
  let E:=Real.exp
  let D (s:ℂ):=deriv riemannZeta s/riemannZeta s
  let E:=Real.exp
  let d (f:ℕ→ℂ) (X q:ℕ) (χ:DirichletCharacter ℂ q) (t:ℝ):=
    ∑ p ∈ (range (X+1)).filter Nat.Prime,(1-(f p*conj (χ (p:ZMod q)*Complex.exp ((t*L p:ℝ)*Complex.I))).re)/(p:ℝ)
  (∀ B R U:ℝ,1< B→0< U→U< R→R<1→∀ f:ℂ→ℂ,
  (∀ z∈Metric.closedBall (0:ℂ) 1,AnalyticAt ℂ f z)→f 0=1→
  let S:={z|z∈Metric.closedBall (0:ℂ) U ∧ f z=0}
  ∀ h:S.Finite,∀ g:ℂ→ℂ→ℂ,(∀ w∈S,AnalyticAt ℂ (g w) w ∧ g w w≠0 ∧ ∀ᶠ z in 𝓝 w,f z=(z-w)^(analyticOrderAt f w).toNat*g w z)→
  (∀ z:ℂ,‖z‖≤ R→‖f z‖≤ B)→
  (∑ w∈h.toFinset,((analyticOrderAt f w).toNat:ℝ))≤1/Real.log (R/U)*Real.log B ∧
  ∀ a b:ℝ,0< a→a< b→b< U→∀ z∈Metric.closedBall (0:ℂ) a \ S,
  ‖deriv f z/f z-∑ w∈h.toFinset,(analyticOrderAt f w).toNat/(z-w)‖≤
  (16*b^2/(b-a)^3+1/((R^2/U-U)*Real.log (R/U)))*Real.log B)→(∃ C:ℝ,1< C ∧ ∀ d:ℝ,0< d→‖-D (1+d)-1/(d:ℂ)‖≤ C)→(∃ C:ℝ,1< C ∧ ∀ t:ℝ,2< |t|→∀ d:ℝ,0< d ∧ d<1→(-D (1+d+(2*(t:ℝ))*Complex.I)).re≤ C*L (|t|+2))→(∃ c C:ℝ,0< c ∧ 0≤ C ∧ ∀ x:ℝ,2≤ x→|(∑ n∈Icc 0 ⌊x⌋₊,if n.Prime then L n else 0)-x|≤ C*x*E (-c*Real.sqrt (L x)))→(∃ C B:ℝ,0< C ∧ ∀ x y:ℝ,B≤ x→1≤ x→2≤ y→∀ P:Finset ℕ,(∀ p∈P,p.Prime ∧ y≤ p ∧ (p:ℝ)≤2*y)→
  ∀ (a:ℕ→ℂ) (S:Finset ℝ),(∀ t∈S,|t|≤ E x)→(∀ t∈S,∀ s∈S,t≠s→1≤|t-s|)→
  (∑ t∈S,‖∑ p∈P,a p*Complex.exp ((-L p*t:ℝ)*Complex.I)‖^2)≤
  C*(y+S.card*y*E (-L y/x^(3/4:ℝ))*x^2)*∑ p∈P,‖a p‖^2/L p) ∧ (∀ᶠ X:ℕ in atTop,∀ u:ℝ,(L X)^20≤|u|→|u|≤2*X→
  (1/10:ℝ)*L (L X)≤∑ p∈(range (X+1)).filter Nat.Prime,(1-|Real.cos (u*L p/2)|)/(p:ℝ)) ∧ (∃ K:ℝ,0≤ K ∧ ∀ᶠ X:ℕ in atTop,∀ q:ℕ,0< q→(q:ℝ)≤(L X)^(1/125:ℝ)→
  ∀ (χ:DirichletCharacter ℂ q) (t:ℝ),|t|≤ X→ (1/10:ℝ)*L (L X)-K≤ d (fun n=> ArithmeticFunction.liouville n) X q χ t)

theorem main : H1 → H2 → H3 → H4 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R3.H1 := by
  intro d z p m
  obtain ⟨z₀,z₂,s⟩ := z d
  have a := p s
  obtain ⟨sparse,hi,dist⟩ := m d z₀ z₂ a.2
  exact ⟨sparse,hi,dist,a⟩
end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R3_H1_R1
