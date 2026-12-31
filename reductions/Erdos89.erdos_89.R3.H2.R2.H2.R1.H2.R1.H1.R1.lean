import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1
import Mathlib
/-!
大素位上的赋值计数。先证明子集关联估计，再用于固定距离的分类。
根据 Liam Price 的形式化改编，Apache-2.0。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
-/
open Filter Finset Real EuclideanGeometry NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors

namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1_H1_R1

/-- 限制正反两种运动重数时的关联界。 -/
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

/-- 在一个相似像上控制圆盘内的点数。 -/
def H2 : Prop :=
  let L (n:ℕ):=log (2*(n:ℝ))
  let W (n:ℕ):=log (L n)
  let r (P:Finset ℂ):=(distinctDistances P:ℝ)*√(L P.card)/P.card
  let D (P:Finset ℂ) (h v s:ℝ):=∀ x:ℂ,∀ u:ℝ,v≤ u→((P.filter fun y=>‖y-x‖≤ u).card:ℝ)≤ h*u^s
  (∃ C:ℝ,1≤ C∧∀ P:Finset ℂ,∀ E⊆P ×ˢ P,
    ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→
    (∀ g∈G,‖g.1‖=1)→
    (∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→
    (G.card:ℝ)*t^2≤ C*N*E.card)→
  ∀ᶠ n:ℕ in atTop,∀ P:Finset ℂ,P.card=n→ r P≤1→
    let q:=W n/100
    ∃ E⊆P,((P\E).card:ℝ)≤2*exp (-q)*n∧∃ d c:ℂ,d≠0∧
      let V:=E.image fun x=>d*x+c
      (∀ x∈V,‖x‖≤1)∧ D V (n*exp (exp (450*q/10000))) (exp (-exp (8000*q/10000))) 1.75

/-- 迭代圆盘估计，把关联界拉回到原坐标的任意子集。 -/
def H3 : Prop :=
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
  (∃ M:ℝ,1≤ M∧∀ (P:Finset ℂ) (A:Finset ((ℂ × ℂ) × ℂ × ℂ)) (B n:ℕ) (k b:ℝ),
    100≤ b→ b^400≤ k→ k^2≤ n→ L n≤ b→ P.card≤ n→(∀ x∈P,‖x‖≤1)→ D P (n*b) k⁻¹ 1.05→ F P n B k b M A)→
  (∀ᶠ n:ℕ in atTop,∀ P:Finset ℂ,P.card=n→ r P≤1→
    let q:=W n/100
    ∃ E⊆P,((P\E).card:ℝ)≤2*exp (-q)*n∧∃ d c:ℂ,d≠0∧
      let V:=E.image fun x=>d*x+c
      (∀ x∈V,‖x‖≤1)∧ D V (n*exp (exp (450*q/10000))) (exp (-exp (8000*q/10000))) 1.75)→
  ∃ M:ℝ,1≤ M∧∀ᶠ n:ℕ in atTop,∀ P:Finset ℂ,P.card=n→ r P≤1→
    ∃ E⊆P,((P\E).card:ℝ)≤ exp (-W n/200)*n∧
    ∀ U⊆E,∀ A B,F U n B (√n) (exp (exp (450*(W n/100)/10000))) M A

/-- 把子集关联界用于大素位计数。 -/
def H4 : Prop :=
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
  (∃ C:ℝ,1≤ C∧∀ P:Finset ℂ,∀ E⊆P ×ˢ P,
    ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→
    (∀ g∈G,‖g.1‖=1)→
    (∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→
    (G.card:ℝ)*t^2≤ C*N*E.card)→
  (∃ M:ℝ,1≤ M∧∀ᶠ n:ℕ in atTop,∀ P:Finset ℂ,P.card=n→ r P≤1→
    ∃ E⊆P,((P\E).card:ℝ)≤ exp (-W n/200)*n∧
    ∀ U⊆E,∀ A B,F U n B (√n) (exp (exp (450*(W n/100)/10000))) M A)→
  ∀ γ:ℝ,0<γ→γ≤0.001→∃ A:ℝ,1≤ A∧∀ᶠ n:ℕ in atTop,∀ P:Finset ℂ,P.card=n→ r P≤1→
    ∀ (K:Subfield ℂ) [NumberField K],(∀ z∈K,conj z∈K)→(Module.finrank ℚ K:ℝ)≤100*W n^3→
    ∀ u v:ℂ,u≠0→∀ f:ℂ→ K,(∀ x∈P,(f x:ℂ)=u*x+v)→
    ∀ I:Finset (HeightOneSpectrum (𝓞 K)),(∀ i∈I,exp (A*W n)≤(ringChar (IsLocalRing.ResidueField (i.valuation K).valuationSubring):ℝ))→
    ∃ D⊆P.offDiag,((P ×ˢ P\D).card:ℝ)≤ exp (-0.0005*W n)*(n:ℝ)^2∧
    ∀ S⊆D,∀ a:ℝ,(∀ s∈S,dist s.1 s.2=a)→
      ((S.image fun s i => (i:I).val.valuation K (f s.2-f s.1)).card:ℝ)≤ exp (exp (6*γ*W n))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1.H1 := by
  intro hl hi ht hg hc
  exact hg hc (ht hc (hl hc) (hi hc))

end OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1_H1_R1
