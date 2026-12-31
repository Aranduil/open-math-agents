import OMAReductions.R_oeis_a349229_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a349229_R1_H2_R1_H1_R1
open Finset Filter
open scoped Classical ComplexConjugate Topology
open Real (sqrt)
open scoped Real
def H1 : Prop :=
  let Z:=Complex.exp
  let L:=Real.log
  let E:=Real.exp
  let A (f:ℕ→ℂ):=∀n:ℕ,0< n→‖f n‖≤1
  let l (P Q:ℝ) (j:ℕ):=E ((j:ℝ)^(4*j)*(L Q)^(j-1)*L P)
  let u (Q:ℝ) (j:ℕ):=E ((j:ℝ)^(4*j+2)*(L Q)^j)
  let S (y:ℝ):=(Iic ⌊y⌋₊).filter Nat.Prime
  let V (P Q:ℝ) (j:ℕ):=S (u Q j)\S (l P Q j)
  let F (P Q:ℝ) (J:ℕ) (f:ℕ→ℂ) (n:ℕ):=if ∀j∈Icc 1 J,∃p∈V P Q j,p∣n then f n else 0
  let b (P Q:ℝ):=E ((1/6-1/100)*L P-1/3*L (L Q))
  let T (f:ℕ→ℂ) (X:ℕ) (t:ℝ):=∑p∈(range (X+1)).filter Nat.Prime,(1-(f p*conj (Z ((t*L p:ℝ)*Complex.I))).re)/(p:ℝ)
  let G (s:Finset ℕ) (f:ℕ→ℂ) (t:ℝ):=∑p∈s,f p/(p:ℂ)*Z ((-L p*t:ℝ)*Complex.I)
  let U (P Q:ℝ) (J:ℕ) (f:ℕ→ℂ):=(⋃ r∈range J,
    let j:=r+1
    let h:=(j:ℝ)^2*b P Q
    {t|∀k∈Icc ⌊h*L (l P Q j)⌋₊ ⌊h*L (u Q j)⌋₊,‖G ((V P Q j).filter (fun p↦⌊h*L p⌋₊=k)) f t‖≤ E (-(1/4-1/100*(1+1/(2*((r:ℝ)+1))))*L (E (k/h)))})ᶜ
  ((∃C B:ℝ,0< C∧1< B∧∀(x H:ℝ) (P:Finset ℕ),B≤ H→
  (∀p∈P,p.Prime∧x<(p:ℝ)∧(p:ℝ)≤ x+H)→(P.card:ℝ)≤ C*H/L H)∧(∃c C:ℝ,0< c∧0≤ C∧∀x:ℝ,2≤ x→|(∑n∈Icc 0 ⌊x⌋₊,if n.Prime then L n else 0)-x|≤ C*x*E (-c*sqrt (L x))))→(∃C B:ℝ,0< C∧∀x y:ℝ,B≤ x→1≤ x→2≤ y→∀P:Finset ℕ,(∀p∈P,p.Prime∧y≤ p∧(p:ℝ)≤2*y)→
  ∀(a:ℕ→ℂ) (S:Finset ℝ),(∀t∈S,|t|≤ E x)→(∀t∈S,∀s∈S,t≠s→1≤|t-s|)→
  (∑t∈S,‖∑p∈P,a p*Z ((-L p*t:ℝ)*Complex.I)‖^2)≤
  C*(y+S.card*y*E (-L y/x^(3/4:ℝ))*x^2)*∑p∈P,‖a p‖^2/L p)→(∀ᶠ X:ℕ in atTop,∀u:ℝ,(L X)^20≤|u|→|u|≤2*X→
  (1/10:ℝ)*L (L X)≤∑p∈(range (X+1)).filter Nat.Prime,(1-|Real.cos (u*L p/2)|)/(p:ℝ))→
  ∃C:ℝ,0< C∧∀ᶠ N:ℕ in atTop,∀f:ℕ→ℂ,f 1=1→(∀a b,0< a→0< b→f (a*b)=f a*f b)→A f→
  ∀P Q:ℝ,2≤ P→P≤ Q→1< L P→1≤ L Q→2≤ b P Q→∀J:ℕ,1≤ J→200*L (L N)+1≤ L (l P Q J)→u Q J≤ E (sqrt (L N))→
  ∀X:ℕ,N≤2*X→X≤ N^3→∀M:ℝ,0≤ M→(∀t:ℝ,|t|≤(N:ℝ)/2→M≤ T f X t)→
  (∫t in Set.Ioc (-(N:ℝ)) N ∩ U P Q J f ∩ Set.Ioc (-((N:ℝ)/4)) ((N:ℝ)/4),‖G (Ioc N (2*N)) (F P Q J f) t‖^2)≤ C*(E (-4*M/5)+L (L N)/(L N)^(1/80:ℝ))

def H2 : Prop :=
  let Z:=Complex.exp
  let L:=Real.log
  let E:=Real.exp
  let A (f:ℕ→ℂ):=∀n:ℕ,0< n→‖f n‖≤1
  let l (P Q:ℝ) (j:ℕ):=E ((j:ℝ)^(4*j)*(L Q)^(j-1)*L P)
  let u (Q:ℝ) (j:ℕ):=E ((j:ℝ)^(4*j+2)*(L Q)^j)
  let S (y:ℝ):=(Iic ⌊y⌋₊).filter Nat.Prime
  let V (P Q:ℝ) (j:ℕ):=S (u Q j)\S (l P Q j)
  let F (P Q:ℝ) (J:ℕ) (f:ℕ→ℂ) (n:ℕ):=if ∀j∈Icc 1 J,∃p∈V P Q j,p∣n then f n else 0
  let b (P Q:ℝ):=E ((1/6-1/100)*L P-1/3*L (L Q))
  let T (f:ℕ→ℂ) (X:ℕ) (t:ℝ):=∑p∈(range (X+1)).filter Nat.Prime,(1-(f p*conj (Z ((t*L p:ℝ)*Complex.I))).re)/(p:ℝ)
  let G (s:Finset ℕ) (f:ℕ→ℂ) (t:ℝ):=∑p∈s,f p/(p:ℂ)*Z ((-L p*t:ℝ)*Complex.I)
  let U (P Q:ℝ) (J:ℕ) (f:ℕ→ℂ):=(⋃ r∈range J,
    let j:=r+1
    let h:=(j:ℝ)^2*b P Q
    {t|∀k∈Icc ⌊h*L (l P Q j)⌋₊ ⌊h*L (u Q j)⌋₊,‖G ((V P Q j).filter (fun p↦⌊h*L p⌋₊=k)) f t‖≤ E (-(1/4-1/100*(1+1/(2*((r:ℝ)+1))))*L (E (k/h)))})ᶜ
  (∃C:ℝ,0< C∧∀ᶠ N:ℕ in atTop,∀f:ℕ→ℂ,f 1=1→(∀a b,0< a→0< b→f (a*b)=f a*f b)→A f→
  ∀P Q:ℝ,2≤ P→P≤ Q→1< L P→1≤ L Q→2≤ b P Q→∀J:ℕ,1≤ J→200*L (L N)+1≤ L (l P Q J)→u Q J≤ E (sqrt (L N))→
  ∀X:ℕ,N≤2*X→X≤ N^3→∀M:ℝ,0≤ M→(∀t:ℝ,|t|≤(N:ℝ)/2→M≤ T f X t)→
  (∫t in Set.Ioc (-(N:ℝ)) N ∩ U P Q J f ∩ Set.Ioc (-((N:ℝ)/4)) ((N:ℝ)/4),‖G (Ioc N (2*N)) (F P Q J f) t‖^2)≤ C*(E (-4*M/5)+L (L N)/(L N)^(1/80:ℝ)))→
  ∃C:ℝ,0< C∧∀ᶠ N:ℕ in atTop,∀P Q:ℝ,2≤ P→P≤ Q→2≤ L P→1≤ L Q→8192*(L (L Q)+1)≤1/100*L P→2≤ b P Q→
  ∀J:ℕ,1≤ J→(∀k∈({N,2*N}:Finset ℕ),200*L (L k)+1≤ L (l P Q J)∧∀j∈Icc 1 J,u Q j≤ E (sqrt (L k)))→
  ∀X:ℕ,N≤ X→X≤ N^3→∀H:ℕ,4≤ H→H≤ N→2*Q≤ N→∀f:ℕ→ℂ,f 1=1→(∀a b,0< a→0< b→f (a*b)=f a*f b)→A f→
  ∀M:ℝ,0≤ M→(∀t:ℝ,|t|≤ X→M≤ T f X t)→
  (∫y in (N:ℝ)..2*N,‖∑n∈Icc (⌊y⌋₊+1) ⌊y+H⌋₊,F P Q J f n*Z ((2*π*0*n:ℝ)*Complex.I)‖^2)/((N:ℝ)*(H:ℝ)^2)≤
  139968/(2*π)*(12*(C*(E (-4*M/5)+L (L N)/(L N)^(1/80:ℝ))+33792*E 1*(b P Q)⁻¹+2*P⁻¹+1024*E 2*(b P Q)⁻¹*(1+Q/H))+2048*E 1/(H:ℝ)^2)

theorem main : H1 → H2 → OMA.R_oeis_a349229_R1_H2_R1.H1 := fun h k aux sp hi => k (h aux sp hi)
end OMA.R_oeis_a349229_R1_H2_R1_H1_R1
