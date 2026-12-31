import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

open Real renaming eulerMascheroniConstant → γ
open Finset renaming Icc → I, Ioc → J
open Real renaming log → ℓ
open Real renaming exp → ξ
open ArithmeticFunction renaming vonMangoldt → ψ
open _root_.Nat renaming Prime → P
open _root_.Nat renaming Coprime → O
open _root_.Nat renaming primeFactors → pf
open _root_.Nat renaming totient → φ
open _root_.Nat renaming divisors → dv
open Filter Finset Real
open ArithmeticFunction (vonMangoldt)
open scoped Classical Topology BigOperators Interval


open scoped FourierTransform ContDiff ArithmeticFunction.zeta

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∃ C>(0:ℝ),∀ (q:ℕ)[NeZero q](d:ℤ)(x y:ℝ),x≤y→y-x≤q→
  ‖∑ i∈Ioc ⌊x⌋ ⌊y⌋,let u:ZMod q:=i
    if IsUnit u then ZMod.stdAddChar ((d:ZMod q)*u⁻¹) else 0‖≤C*sqrt (q.gcd d.natAbs)*(q:ℝ)^(1/2+1/1000:ℝ)

def H2 : Prop :=
  (let w:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩; ∀ e>(0:ℝ),∀ k:ℕ,∃ V≥(0:ℝ),∃ W>(0:ℝ),∀ (E R C D M L S a:ℝ)(T:Finset ((ℕ×ℕ)×ℤ)), let Q:=T.image Prod.fst; let I:=(Icc (-(⌊16*R^4/E^10⌋₊:ℤ)) (⌊16*R^4/E^10⌋₊:ℤ)).erase 0; 4096≤E→1≤R→E^12≤R^2→16≤C→0<D→0<M→R^4*E^256≤M→R^5*C*E^256≤M^2→ (R^8)^e≤E→1+log (C^2*R^6)≤E→1≤D→12*C≤D*E^8→18*C^2*R^2≤E^k→R^4≤16*L→L≤R^4→R^2≤4*S→S≤R^2→ (∀ q:Q,let u:=q.val.1;let s:=q.val.2; 1<u∧0< s∧u.Coprime s∧((u*s:ℕ):ℝ)∈Set.Icc L (2*L)∧(u:ℝ)≤R^2∧(s:ℝ)∈Set.Icc S (2*S)∧ ((u*s).divisors.card:ℝ)≤E)→(Q.card:ℝ)≤R^4→0≤a→a≤1→ (∀ i∈I,(i.natAbs.divisors.card:ℝ)≤E)→(∀ y∈T,y.2∈I)→∀ g:(ℕ×ℕ)×ℤ→ℂ, ‖∑ y∈T,g y*(let u:=y.1.1;let s:=y.1.2; ∑ r∈Icc ⌈C/2⌉₊ ⌊3*C⌋₊,(w (r/C):ℂ)*∑ j∈Icc 0 ⌈a*r+3*D⌉₊,(w ((j-a*r)/D):ℂ)* if (u*j*1).Coprime (r*s) then fourier 1 (((y.2:ℝ)*((u*j*1).gcdA (r*s):ℝ)/((r:ℝ)*s):ℝ):UnitAddCircle) else 0)‖≤ V*(D*M/E^86)*sqrt (∑ y∈T,‖g y‖^2)+(∑ y∈T,‖g y‖)*(W*D*E))→(∃ C>(0:ℝ),∀ (q:ℕ)[NeZero q](d:ℤ)(x y:ℝ),x≤y→y-x≤q→ ‖∑ i∈Ioc ⌊x⌋ ⌊y⌋,let u:ZMod q:=i; if IsUnit u then ZMod.stdAddChar ((d:ZMod q)*u⁻¹) else 0‖≤C*sqrt (q.gcd d.natAbs)*(q:ℝ)^(1/2+1/1000:ℝ))→let c:ℝ:=1/1000000; ∀ e>(0:ℝ),∃ K≥(0:ℝ),∀ᶠ x:ℝ in atTop,∀ i j:ℕ,j≤ i→let M:=(2:ℝ)^i;let N:=(2:ℝ)^j;let T:=44/75-2*c;let s:=ℓ N/ℓ x-4*c/100;let D(i:ℕ):=Ico (2^i:ℕ) (2*2^i); 7/15-2*c≤ℓ N/ℓ x→x≤4*(M*N)→M*N≤3*x→ ∀ f g:ArithmeticFunction ℝ,(∀ n,|f n|≤1)→(∀ n,|g n|≤1)→(∀ r,g r≠0→∀ p∈pf r,((x^T)^((1+e+e^9)⁻¹))^(e^2)≤↑p)→ ∀ h l:ℕ→ℝ,(∀ m∈D i,|h m|≤1)→(∀ n∈D j,|l n|≤1)→ |∑ m∈D i,∑ n∈D j,h m*l n*(if ∀ p,P p→p∣m*n→x^(1/(2:ℝ)^170)≤↑p then (let z:=x^(T/3);let B:=(range (⌊z⌋₊+1)).filter fun p:ℕ=>P p∧2<p∧(p:ℝ)<z; let Q(v:ℝ):=(dv (B.prod id)).filter (fun q:ℕ=>(q:ℝ)≤x^v); let A(q:ℕ):ℝ:=if (m*n)%q=2%q then 1 else 0; ∑ q∈Q s,∑ r∈Q (T-s),if O q r then f q*g r*(A (q*r)-(if O n r then 1/(r:ℝ) else 0)*A q) else 0) else 0)|≤K*x/(ℓ x)^10

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro reciprocal applyBound hRows
  exact applyBound (InversePhase.estimate_of_uniform hRows) reciprocal

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
