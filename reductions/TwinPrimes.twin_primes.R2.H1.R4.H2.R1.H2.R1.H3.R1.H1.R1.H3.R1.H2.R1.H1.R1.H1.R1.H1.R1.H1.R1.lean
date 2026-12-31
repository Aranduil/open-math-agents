import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Separate the complete Kloosterman sum bound from the unit-weight spectral estimate. -/
open Filter Finset Real
open scoped BigOperators Classical ComplexConjugate Topology ContDiff
open _root_ renaming ZMod → ZR, NeZero → NZ, smoothTransition → η, fourierChar → ι
open _root_.ZMod renaming stdAddChar → χ
open _root_.Finset renaming Icc → Ic
open _root_.Set renaming Icc → Is

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
 ∀ (q:ℕ)[NZ q](m:ZR q)(d:ℤ),
 ‖∑u:ZR q,χ (m*u)*(if IsUnit u then χ ((d:ZR q)*u⁻¹) else 0)‖≤
 q.divisors.card*sqrt (q.gcd (m.val.gcd d.natAbs))*sqrt q

def H2 : Prop :=
 (∀ (q:ℕ)[NZ q](m:ZR q)(d:ℤ),
 ‖∑u:ZR q,χ (m*u)*(if IsUnit u then χ ((d:ZR q)*u⁻¹) else 0)‖≤
 q.divisors.card*sqrt (q.gcd (m.val.gcd d.natAbs))*sqrt q)→
 ∀n:ℕ,0<n→∃r:ℕ,∀ᶠ x:ℝ in atTop,let E:=(x^(2/(n:ℝ)))^2
 ∀(L Z:ℕ)(A a:ℤ)(S:Finset ℕ)(B C W:ℝ)(u:ℕ→ℂ)(v:ℤ→ℂ),
 let J:=Ico A (A+Z)
 8≤L→1≤Z→ -↑Z≤A→A≤0→S.card≤L→(∀s∈S,L≤ s∧s≤2*L)→a.natAbs=2→
 16≤B→B≤4*x^2→E≤L→(L:ℝ)≤x→E^48*Z*W≤L→E^196*Z^2*L*W^2≤B^2→E^96*Z^2*W≤B→
 C∈Is (B*L/4) (2*B*L)→1≤W→(∀s∈S,‖u s‖≤1)→(∀i∈J,‖v i‖≤1)→v 0=0→
 let R:=⌊C/(64*((r:ℝ)+1)*B)⌋₊
 let P:=⌊5/4*W⌋₊
 let F:=(Ic (-(P:ℤ)) (P:ℤ)).filter (λf=>W≤(f.natAbs:ℝ))
 let Q:=Ic ⌈C/2⌉₊ ⌊4*C⌋₊
 let s:=η;let g(x:ℝ):=s (2*x-1)*s ((4-x)/2)/4
 let K(i:ℕ):=let w:=(5/4:ℝ)^i;let m:=⌊5/4*w⌋₊;
 (Ic (-(m:ℤ)) (m:ℤ)).filter (λh:ℤ=>(h.natAbs:ℝ)/w∈Is (4/5:ℝ) (5/4));
 let d(p:(ℕ×ℕ)×(ℤ×ℤ)×ℤ):ℤ:=p.2.1.1*p.1.1-p.2.1.2*p.1.2
 let U:=((S×ˢS)×ˢ((J×ˢJ)×ˢ({1}:Finset ℤ))).filter (λp=>
 (p.1.1*p.1.2).Coprime a.natAbs∧d p≠0)
 let k(c q:ℕ)(t h d:ℤ):ℂ:=if hc:c=0 then 0 else letI:NZ c:=⟨hc⟩
 ∑x:ZR c,if IsUnit x then
 χ ((t:ZR c)*(h:ZR c)*(q:ZR c)⁻¹*x+(d:ZR c)*x⁻¹) else 0
 let G(h:ℤ):ℂ:=∑f∈F,∑p∈U,((C/R/C:ℝ):ℂ)*
 ((u p.1.1*conj (u p.1.2)*(v p.2.1.1*conj (v p.2.1.2)))*
 ∑c∈Q,if c.Coprime (p.1.1*p.1.2) then
 (g ((c:ℝ)/C):ℂ)*k c (p.1.1*p.1.2) p.2.2 h (f*a*d p) else 0)
 let b(i:ℕ)(h:ℤ):ℂ:=let z:ℝ:=h.natAbs/(5/4:ℝ)^i;
 (s (5*z-4)-s (5*(z/(5/4))-4):ℝ)
 ∀i:ℕ,4/5*(5/4:ℝ)^i<((r+1)*R:ℕ)→
 let Z₀:=3*((r+1)*R)
 ∀[NZ Z₀],
 let M:=E^17*B^2*L^3*(E^48)⁻¹
 (∀l:ℤ→ℂ,(∀h∈K i,‖l h‖≤1)→‖∑h∈K i,l h*b i h*G h‖≤M) ∨
 (∀z:ZR Z₀,‖∑h∈K i,χ (((-h:ℤ):ZR Z₀)*z)*b i h*G h‖≤
 (1+(z.valMinAbs.natAbs:ℝ))^(2*r)*(M/(1+6*((r:ℝ)+1))^(2*r)))

section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := fun w h => h w
end

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
