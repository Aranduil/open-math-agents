import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1_H2_R1
import Mathlib
/-!
用小重数比较对的关联界推出距离能量下界。
根据 Liam Price 的形式化改编，Apache-2.0。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
-/
open Filter Finset Real EuclideanGeometry NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors

namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  let L (n:ℕ):=log (2*(n:ℝ))
  let W (n:ℕ):=log (L n)
  let r (P:Finset ℂ):=(distinctDistances P:ℝ)*√(L P.card)/P.card
  let T (i:Bool) (x:ℂ):=if i then conj x else x
  let F (P:Finset ℂ) (n B:ℕ) (k b M:ℝ) (A:Finset ((ℂ × ℂ) × ℂ × ℂ)):=
    A⊆(P.offDiag ×ˢ P.offDiag).filter (fun z=>dist z.1.1 z.1.2=dist z.2.1 z.2.2)→
    (∀ z∈A,(P.filter fun x=>∃ t:ℝ,x-z.1.1=t*(z.1.2-z.1.1)).card≤ B)→
    (∀ z∈A,∀ i:Bool,let u:=(z.2.2-z.2.1)/(T i z.1.2-T i z.1.1);
                     ((P.filter fun x=>u*T i x+(z.2.1-u*T i z.1.1)∈P).card:ℝ)≤ k*b^50)→
    (A.card:ℝ)≤ M*(B+1)*(1+log b)*n^3
  let D (P:Finset ℂ) (h v s:ℝ):=∀ x:ℂ,∀ u:ℝ,v≤ u→((P.filter fun y=>‖y-x‖≤ u).card:ℝ)≤ h*u^s
  (∃ C:ℝ,1≤ C∧∀ P:Finset ℂ,∀ E⊆P ×ˢ P,
    ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→
    (∀ g∈G,‖g.1‖=1)→
    (∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→
    (G.card:ℝ)*t^2≤ C*N*E.card)→
  ∃ M:ℝ,1≤ M∧∀ (P:Finset ℂ) (A:Finset ((ℂ × ℂ) × ℂ × ℂ)) (B n:ℕ) (k b:ℝ),
    100≤ b→ b^400≤ k→ k^2≤ n→ L n≤ b→ P.card≤ n→(∀ x∈P,‖x‖≤1)→ D P (n*b) k⁻¹ 1.05→ F P n B k b M A

def H2 : Prop :=
  let L (n:ℕ):=log (2*(n:ℝ))
  let T (i:Bool) (x:ℂ):=if i then conj x else x
  let F (P:Finset ℂ) (n B:ℕ) (k b M:ℝ) (A:Finset ((ℂ × ℂ) × ℂ × ℂ)):=
  A⊆(P.offDiag ×ˢ P.offDiag).filter (fun z=>dist z.1.1 z.1.2=dist z.2.1 z.2.2)→
  (∀z∈A,(P.filter fun x=>∃t:ℝ,x-z.1.1=t*(z.1.2-z.1.1)).card≤ B)→
  (∀z∈A,∀i:Bool,let u:=(z.2.2-z.2.1)/(T i z.1.2-T i z.1.1);
  ((P.filter fun x=>u*T i x+(z.2.1-u*T i z.1.1)∈P).card:ℝ)≤ k*b^50)→
  (A.card:ℝ)≤ M*(B+1)*(1+log b)*n^3
  let D (P:Finset ℂ) (h v s:ℝ):=∀x:ℂ,∀u:ℝ,v≤ u→((P.filter fun y=>‖y-x‖≤ u).card:ℝ)≤ h*u^s
  (∃C:ℝ,1≤ C∧∀P:Finset ℂ,∀E⊆P ×ˢ P,
  ∀(G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→
  (∀g∈G,‖g.1‖=1)→
  (∀g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→
  (G.card:ℝ)*t^2≤ C*N*E.card)→
  (∃M:ℝ,1≤ M∧∀(P:Finset ℂ) (A:Finset ((ℂ × ℂ) × ℂ × ℂ)) (B n:ℕ) (k b:ℝ),
  100≤ b→ b^400≤ k→ k^2≤ n→ L n≤ b→ P.card≤ n→(∀x∈P,‖x‖≤1)→ D P (n*b) k⁻¹ 1.05→ F P n B k b M A)→
  let ready (P:Finset ℂ) (K:Subfield ℂ) [NumberField K] (t:ℝ):=
  let d:ℝ:=Module.finrank ℚ K
  let H:=exp (3*t)
  (∀z∈K,conj z∈K)∧(∃z∈K,conj z≠z)∧d ≤ t^3∧
  2 ≤ P.card∧exp (1000000000000*t) ≤ L P.card∧
  (distinctDistances P:ℝ)*√(L P.card)/P.card ≤ 1∧
  log |(discr K:ℝ)| ≤ H∧
  (∀x∈P,∃m:ℕ,0 < m∧(m:ℝ) ≤ exp H∧IsIntegral ℤ ((m:ℂ)*x))∧
  ∀x∈P,∃z:K,(z:ℂ)=x∧∀σ:K →+* ℂ,‖σ z‖ ≤ exp (H+L P.card/d)
  ∀ᶠ t:ℝ in atTop,∀(P:Finset ℂ)(K:Subfield ℂ)[NumberField K],ready P K t→
  ∀E⊆P ×ˢ P,exp (-(1000000*t))*P.card^2≤(E.card:ℝ)→
  (∀T:Finset (ℂ × ℂ)→ℝ→Prop,(∀U V,T (U ×ˢ V) 1)→ T ∅ 0→
  (∀A B x y,T A x→ T B y→ Disjoint A B→ T (A∪B) (x+y))→
  (∀A x y,T A x→ x≤y→ T A y)→ T E (exp (exp (200*t))))→
  let W:=E∩P.offDiag
  L P.card*P.card^3*exp (-(60000000*t))<
  (((W ×ˢ W).filter fun z=>dist z.1.1 z.1.2=dist z.2.1 z.2.2).card:ℝ)

theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro hl he hs
  exact he hs (hl hs)

end OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1
