import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib
/- 基于 Liam Price 的 Planar89，Apache-2.0。重新整理了命题和证明。 -/
open Filter Finset Real NumberField EuclideanGeometry
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors
namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
def H1 : Prop :=
  let R:=ℝ;let S:=ℂ × ℂ;let D:=Finset ℂ;let T:=Finset S;let e:=exp;let L (n:ℕ):=log (2*(n:ℝ));let y (P:Finset ℂ) (K:Subfield ℂ) [NumberField K] (t:ℝ):=let d:ℝ:=Module.finrank ℚ K;let H:=exp (3*t);(∀ z∈K,conj z∈K)∧(∃ z∈K,conj z≠z)∧d≤ t^3∧2≤ P.card∧exp (1000000000000*t)≤ L P.card∧(distinctDistances P:ℝ)*√(L P.card)/P.card≤1∧log |(discr K:ℝ)|≤ H∧(∀ x∈P,∃ m:ℕ,0< m∧(m:ℝ)≤ exp H∧IsIntegral ℤ ((m:ℂ)*x))∧∀ x∈P,∃ z:K,(z:ℂ)=x∧∀ σ:K→+*ℂ,‖σ z‖≤ exp (H+L P.card/d);∀ C:ℝ,1≤ C→(∀ (U:D) (E:T),E⊆U ×ˢ U→∀ (G:T) (t m:R),2≤ t→ t≤ m→ U.card≤ m*t→ E.card≤ m^2→(∀ g∈G,‖g.1‖=1)→(∀ g∈G,t≤((E.filter fun p=> g.1*p.1+g.2=p.2).card:R))→(G.card:R)*t^2≤ C*m*E.card)→(∀ᶠ t:ℝ in atTop,∀ (P:Finset ℂ)(K:Subfield ℂ)[NumberField K],y P K t→∀ E⊆P ×ˢ P,exp (-(1000000*t))*P.card^2≤(E.card:ℝ)→(∀ T:Finset (ℂ × ℂ)→ℝ→ Prop,(∀ U V,T (U ×ˢ V) 1)→ T ∅ 0→(∀ A B x y,T A x→ T B y→ Disjoint A B→ T (A∪B) (x+y))→(∀ A x y,T A x→ x≤ y→ T A y)→ T E (exp (exp (200*t))))→ let W:=E∩P.offDiag;L P.card*P.card^3*exp (-(60000000*t))<(((W ×ˢ W).filter fun z=> dist z.1.1 z.1.2=dist z.2.1 z.2.2).card:ℝ))→∀ᶠ t:ℝ in atTop,∀(P:Finset ℂ)(K:Subfield ℂ)[NumberField K],y P K t→ let x:=100000000*t;let H:=e (e (150*t));let N:=e (e (200*t));let n:R:=P.card;H≤ n∧let q:=e (0.001*x);let f (u v:S):=let a:=(v.2-v.1)/(u.2-u.1);let c:R:=(P.filter fun z=> a*z+(v.1-a*u.1)∈P).card;‖a‖=1∧H^2≤ c∧c≤ n/H^2;(∀ E⊆P ×ˢ P,n^2≤2*q*q^2*E.card→(∀ B:T→ R→ Prop,(∀ U V:Finset ℂ,B (U ×ˢ V) 1)→ B ∅ 0→(∀ A D i j,B A i→ B D j→ Disjoint A D→ B (A∪D) (i+j))→(∀ A i j,B A i→ i≤ j→ B A j)→ B E N)→∃ A:Finset (S × S),(∀ z∈A,z.1∈E∧z.2∈E∧z.1∈P.offDiag∧z.2∈P.offDiag∧dist z.1.1 z.1.2=dist z.2.1 z.2.2∧f z.1 z.2∧f z.1 z.2.swap)∧C*log (2*n)*n^3/e (0.7*x)< A.card)

def H2 : Prop :=
  ∀ b:ℝ,0< b→∃ d:ℝ,0< d∧∀ᶠ t:ℝ in atTop,let R:=ℝ;let S:=ℂ × ℂ;let D:=Finset ℂ;let T:=Finset S;let e:=exp;let x:=100000000*t;let H:=e (e (150*t));let N:=e (e (200*t));∀ (P:D) (C:R),let n:R:=P.card;1≤ C→ H≤ n→(∀ (U:D) (E:T),E⊆U ×ˢ U→∀ (G:T) (t m:R),2≤ t→ t≤ m→ U.card≤ m*t→ E.card≤ m^2→(∀ g∈G,‖g.1‖=1)→(∀ g∈G,t≤((E.filter fun p=> g.1*p.1+g.2=p.2).card:R))→(G.card:R)*t^2≤ C*m*E.card)→ let q:=e (0.001*x);let f (u v:S):=let a:=(v.2-v.1)/(u.2-u.1);let c:R:=(P.filter fun z=> a*z+(v.1-a*u.1)∈P).card;‖a‖=1∧H^2≤ c∧c≤ n/H^2;(∀ E⊆P ×ˢ P,n^2≤2*q*q^2*E.card→(∀ B:T→ R→ Prop,(∀ U V:Finset ℂ,B (U ×ˢ V) 1)→ B ∅ 0→(∀ A D i j,B A i→ B D j→ Disjoint A D→ B (A∪D) (i+j))→(∀ A i j,B A i→ i≤ j→ B A j)→ B E N)→∃ A:Finset (S × S),(∀ z∈A,z.1∈E∧z.2∈E∧z.1∈P.offDiag∧z.2∈P.offDiag∧dist z.1.1 z.1.2=dist z.2.1 z.2.2∧f z.1 z.2∧f z.1 z.2.swap)∧C*log (2*n)*n^3/e (0.7*x)< A.card)→∀ (K:Subfield ℂ) [NumberField K],(∀ z∈K,conj z∈K)→(∀ z∈P,z∈K)→ let L:=IsDedekindDomain.HeightOneSpectrum (𝓞 K);let p (i:L):R:=ringChar (IsLocalRing.ResidueField (i.valuation K).valuationSubring);(Module.finrank ℚ K:R)≤ t^3→ let u (z:ℂ):K:=if h:z∈K then ⟨z,h⟩ else 0;let f (s:S) (i:L):=i.valuation K (u (1*s.2+0)-u (1*s.1+0));∀ E⊆P.offDiag,∀ w:R,0< w→ let g (w r:R):=∀ U⊆P,∀ A⊆E,let m:R:=U.card;(A⊆U ×ˢ U→(A.card:R)≤ w*m*(m+n/r))∧((∀ s∈A,s.1∈U∨s.2∈U)→(A.card:R)≤2*w*n*(m+n/r));g (2*w) (e (e (100*t)/3))→ g (2*e 13*e (20*t)*w) (e (e (110*t)))→∀ I:Finset L,(I.card:R)≤ e (e (200*t))→(∀ i∈I,p i≤ e (e (100*t)))→(∀ i∈I,((E.image fun s=> f s i).card:R)≤ e (120*t))→∃ A⊆E,((E\A).card:R)≤ e (-d*t)*w*n^2∧∀ B⊆A,∀ x:R,(∀ s∈B,dist s.1 s.2=x)→((B.image fun s (i:I)=> f s i).card:R)≤ e (e (b*t))

def H3 : Prop :=
  let L (n:ℕ):=log (2*(n:ℝ));let y (P:Finset ℂ) (K:Subfield ℂ) [NumberField K] (t:ℝ):=let d:ℝ:=Module.finrank ℚ K;let H:=exp (3*t);(∀ z∈K,conj z∈K)∧(∃ z∈K,conj z≠z)∧d≤ t^3∧2≤ P.card∧exp (1000000000000*t)≤ L P.card∧(distinctDistances P:ℝ)*√(L P.card)/P.card≤1∧log |(discr K:ℝ)|≤ H∧(∀ x∈P,∃ m:ℕ,0< m∧(m:ℝ)≤ exp H∧IsIntegral ℤ ((m:ℂ)*x))∧∀ x∈P,∃ z:K,(z:ℂ)=x∧∀ σ:K→+*ℂ,‖σ z‖≤ exp (H+L P.card/d);(∀ b:ℝ,0< b→∃ d:ℝ,0< d∧∀ᶠ t:ℝ in atTop,∀(P:Finset ℂ)(K:Subfield ℂ)[NumberField K],y P K t→ let R:=ℝ;let S:=ℂ × ℂ;let D:=Finset ℂ;let T:=Finset S;let e:=exp;let n:R:=P.card;let L:=IsDedekindDomain.HeightOneSpectrum (𝓞 K);let p (i:L):R:=ringChar (IsLocalRing.ResidueField (i.valuation K).valuationSubring);let u (z:ℂ):K:=if h:z∈K then ⟨z,h⟩ else 0;let f (s:S) (i:L):=i.valuation K (u (1*s.2+0)-u (1*s.1+0));∀ E⊆P.offDiag,∀ w:R,0< w→ let g (w r:R):=∀ U⊆P,∀ A⊆E,let m:R:=U.card;(A⊆U ×ˢ U→(A.card:R)≤ w*m*(m+n/r))∧((∀ s∈A,s.1∈U∨s.2∈U)→(A.card:R)≤2*w*n*(m+n/r));g (2*w) (e (e (100*t)/3))→ g (2*e 13*e (20*t)*w) (e (e (110*t)))→∀ I:Finset L,(I.card:R)≤ e (e (200*t))→(∀ i∈I,p i≤ e (e (100*t)))→(∀ i∈I,((E.image fun s=> f s i).card:R)≤ e (120*t))→∃ A⊆E,((E\A).card:R)≤ e (-d*t)*w*n^2∧∀ B⊆A,∀ x:R,(∀ s∈B,dist s.1 s.2=x)→((B.image fun s (i:I)=> f s i).card:R)≤ e (e (b*t)))→∃ d:ℝ,0< d∧∀ᶠ t:ℝ in atTop,∀ (P:Finset ℂ) (K:Subfield ℂ) [NumberField K],y P K t→∃ (ω:ℝ) (D₁ D₂:Finset (ℂ × ℂ)),0<ω∧((D₁.image (fun p:ℂ × ℂ=> p.2-p.1)).card:ℝ)≤ω*P.card*exp (exp (0.000000000005*t))∧((D₂.image (fun p:ℂ × ℂ=> p.2-p.1)).card:ℝ)≤ω*P.card*exp (exp (0.000000000005*t))∧let v:=(fun p:ℂ × ℂ=> p.2-p.1);let f:=fun s:ℂ × ℂ=>(((D₂.image v ×ˢ D₁.image v).filter fun q=> v q=v s).card:ℝ);∀ S⊆P ×ˢ P,(∀ s∈S,f s≤ω^2*P.card/4)→(S.card:ℝ)≤100*exp (-d*t)*P.card^2

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro h₁ h₂ h₃ hsparse hrect
  dsimp only [H1] at h₁
  dsimp only [H2] at h₂
  dsimp only [H3] at h₃
  apply h₃
  obtain ⟨C,hc,hC⟩ := hsparse
  intro b hb
  obtain ⟨d,hd,hsmall⟩ := h₂ b hb
  refine ⟨d,hd,?_⟩
  filter_upwards [h₁ C hc hC hrect,hsmall] with t h ho P K nf hp
  obtain ⟨hcap,hlaw⟩ := h P K hp
  refine ho P C hc hcap hC hlaw K hp.1 ?_ hp.2.2.1
  intro z hz
  obtain ⟨v,rfl,_⟩ := hp.2.2.2.2.2.2.2.2 z hz
  exact v.property
end OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
