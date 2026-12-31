import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Separate the complete Kloosterman sum bound from the smooth spectral estimate. -/
open Filter Finset Real
open scoped BigOperators Classical ComplexConjugate Topology ContDiff
open _root_ renaming ZMod → ZR, NeZero → NZ, smoothTransition → η, fourierChar → ι
open _root_.ZMod renaming stdAddChar → χ
open _root_.Finset renaming Icc → Ic
open _root_.Set renaming Icc → Is

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2

def H1 : Prop :=
 ∀ (q:ℕ)[NZ q](m:ZR q)(d:ℤ),
 ‖∑u:ZR q,χ (m*u)*(if IsUnit u then χ ((d:ZR q)*u⁻¹) else 0)‖≤
 q.divisors.card*sqrt (q.gcd (m.val.gcd d.natAbs))*sqrt q

def H2 : Prop :=
 (∀ (q:ℕ)[NZ q](m:ZR q)(d:ℤ),
 ‖∑u:ZR q,χ (m*u)*(if IsUnit u then χ ((d:ZR q)*u⁻¹) else 0)‖≤
 q.divisors.card*sqrt (q.gcd (m.val.gcd d.natAbs))*sqrt q)→
 ∀n:ℕ,0<n→∀ψ:ℝ→ℂ,ContDiff ℝ ∞ ψ→ψ 0=0→(∀y,‖ψ y‖≤1)→(∀y,2< |y|→ψ y=0)→∃j:ℕ,∀ᶠ x:ℝ in atTop,let D:=x^(2/(n:ℝ));let E:=D^2
 ∀(L Z:ℕ)(A a:ℤ)(S:Finset ℕ)(N R q H θ C W:ℝ),
 let J:=Ico A (A+Z)
 let Y(i:ℤ):=ψ (i/H)
 let B:=4*N*R
 let r:=N/q
 8≤L→1≤Z→ -↑Z≤A→A≤0→S.card≤L→(∀s∈S,L≤ s∧s≤2*L)→a.natAbs=2→0<H→(Z:ℝ)/H≤6→(∀i∉J,Y i=0)→(|θ-round θ| *Z)^2≤D→0<N→1/2≤R→1≤q→q≤N→16≤B→N≤x→R≤x→E≤L→(L:ℝ)≤x→E^48*Z*r≤L→E^196*Z^2*L*r^2≤B^2→E^197*Z^2*r^9≤L*B^2→E^781*Z^8*L^3*r^13≤B^8→C∈Is (N*R*L) (8*(N*R*L))→W∈Is 1 r→∀u:ℕ→ℂ,(∀s∈S,‖u s‖≤1)→
 ∀d∈Ic 1 ⌊5/4*W⌋₊,
 let C₀:=C/d;let W₀:=W/d
 let R₀:=⌊C₀/(64*((j:ℝ)+1)*B)⌋₊
 let k₀:=⌊5/4*W₀⌋₊
 let F₀:=(Ic (-(k₀:ℤ)) (k₀:ℤ)).filter (λf=>W₀≤(f.natAbs:ℝ))
 let Q₀:=Ic ⌈C₀/2⌉₊ ⌊4*C₀⌋₊
 let v(i:ℤ):=Y i*ι (θ*i)
 let w(s:ℕ):=if d.Coprime s then u s else 0
 let s:=η;let g(x:ℝ):=s (2*x-1)*s ((4-x)/2)/4
 let K(i:ℕ):=let w:=(5/4:ℝ)^i;let m:=⌊5/4*w⌋₊;
 (Ic (-(m:ℤ)) (m:ℤ)).filter (λh:ℤ=>(h.natAbs:ℝ)/w∈Is (4/5:ℝ) (5/4));
 let a₀(p:(ℕ×ℕ)×(ℤ×ℤ)×ℤ):ℤ:=p.2.1.1*p.1.1-p.2.1.2*p.1.2
 let U:=((S×ˢS)×ˢ((J×ˢJ)×ˢF₀)).filter (λp=>
 (p.1.1*p.1.2).Coprime a.natAbs∧a₀ p≠0)
 let k(c q:ℕ)(t h d:ℤ):ℂ:=if hc:c=0 then 0 else letI:NZ c:=⟨hc⟩
 ∑x:ZR c,if IsUnit x then
 χ ((t:ZR c)*(h:ZR c)*(q:ZR c)⁻¹*x+(d:ZR c)*x⁻¹) else 0
 let G(h:ℤ):ℂ:=∑p∈U,((C₀/R₀/C₀:ℝ):ℂ)*
 ((w p.1.1*conj (w p.1.2)*(v p.2.1.1*conj (v p.2.1.2)))*
 ∑c∈Q₀,if c.Coprime (p.1.1*p.1.2) then
 (g ((c:ℝ)/C₀):ℂ)*k c (p.1.1*p.1.2) p.2.2 h (a*a₀ p) else 0)
 let b(i:ℕ)(h:ℤ):ℂ:=let z:ℝ:=h.natAbs/(5/4:ℝ)^i;
 (s (5*z-4)-s (5*(z/(5/4))-4):ℝ)
 64*((j:ℝ)+1)*B≤C₀→∀i:ℕ,4/5*(5/4:ℝ)^i<((j+1)*R₀:ℕ)→
 let Z₀:=3*((j+1)*R₀)
 ∀[NZ Z₀],
 let M:=E^23*(E^48)⁻¹*B^2*L^3/d
 (∀l:ℤ→ℂ,(∀h∈K i,‖l h‖≤1)→‖∑h∈K i,l h*b i h*G h‖≤M) ∨
 (∀z:ZR Z₀,‖∑h∈K i,χ (((-h:ℤ):ZR Z₀)*z)*b i h*G h‖≤
 (1+(z.valMinAbs.natAbs:ℝ))^(2*j)*(M/(1+6*((j:ℝ)+1))^(2*j)))

section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := fun w h => h w
end

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2
