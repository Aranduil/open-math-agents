import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib
/-!
二维初始尺度。
根据 Liam Price 的形式化改编，Apache-2.0。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
-/
open Filter Finset Real EuclideanGeometry NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors

namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1

/-- 中间尺度下的坐标归一化。 -/
def H1 : Prop :=
  let L (n:ℕ):=log (2*(n:ℝ))
  let W (n:ℕ):=log (L n)
  let r (P:Finset ℂ):=(distinctDistances P:ℝ)*√(L P.card)/P.card
  (∃ C:ℝ,1≤ C∧∀ P:Finset ℂ,∀ E⊆P ×ˢ P,
    ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→
    (∀ g∈G,‖g.1‖=1)→
    (∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→
    (G.card:ℝ)*t^2≤ C*N*E.card)→
  ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → r P ≤ 1 →
    let q := W n / 100
    let k := (100*q)^3
    let H := exp (exp (8*q))
    let act (g : ℂ × ℂ) (x : ℂ) := g.1*x+g.2
    let m (S : Finset ℂ) (g : ℂ × ℂ) : ℝ := (S.filter fun x => act g x ∈ S).card
    ∀ (a : ℂ → ℂ) (s : ℂ × ℂ → ℂ), Set.InjOn a ↑P →
    (∀ g, ∀ x ∈ P, act g x ∈ P → ∀ y ∈ P, act g y ∈ P →
      a (act g x)-a (act g y) = s g*(a x-a y)) →
    ∃ S ⊆ P, ((P \ S).card:ℝ) ≤ exp (-6*q)*n ∧ ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ,
    let b (x : ℂ) := (a x-c)/r
    (∀ x ∈ S, ‖b x‖ ≤ exp (400*k)) ∧
    ∀ y, k ≤ y → y ≤ exp q →
      (∀ z : ℂ, ((S.filter fun x => exp (400*y)*‖b x-z‖ ≤ 1).card:ℝ) < exp (-y)*n) ∧
      ∀ u : ℂ, u ≠ 0 → ∀ G : Finset (ℂ × ℂ),
        (∀ g ∈ G, (‖g.1‖ = 1 ∧ H^2 ≤ m P g ∧ m P g ≤ n/H^2) ∧
          32*(⌈exp (300*y)⌉₊:ℝ)*‖s g/u-1‖ ≤ 1) →
        ∑ g ∈ G, m S g^2 ≤ exp (-100*y)*n^3

/-- 从归一化坐标构造二维网格并控制圆盘内的点数。 -/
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
  (∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → r P ≤ 1 →
    let q := W n / 100
    let k := (100*q)^3
    let H := exp (exp (8*q))
    let act (g : ℂ × ℂ) (x : ℂ) := g.1*x+g.2
    let m (S : Finset ℂ) (g : ℂ × ℂ) : ℝ := (S.filter fun x => act g x ∈ S).card
    ∀ (a : ℂ → ℂ) (s : ℂ × ℂ → ℂ), Set.InjOn a ↑P →
    (∀ g, ∀ x ∈ P, act g x ∈ P → ∀ y ∈ P, act g y ∈ P →
      a (act g x)-a (act g y) = s g*(a x-a y)) →
    ∃ S ⊆ P, ((P \ S).card:ℝ) ≤ exp (-6*q)*n ∧ ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ,
    let b (x : ℂ) := (a x-c)/r
    (∀ x ∈ S, ‖b x‖ ≤ exp (400*k)) ∧
    ∀ y, k ≤ y → y ≤ exp q →
      (∀ z : ℂ, ((S.filter fun x => exp (400*y)*‖b x-z‖ ≤ 1).card:ℝ) < exp (-y)*n) ∧
      ∀ u : ℂ, u ≠ 0 → ∀ G : Finset (ℂ × ℂ),
        (∀ g ∈ G, (‖g.1‖ = 1 ∧ H^2 ≤ m P g ∧ m P g ≤ n/H^2) ∧
          32*(⌈exp (300*y)⌉₊:ℝ)*‖s g/u-1‖ ≤ 1) →
        ∑ g ∈ G, m S g^2 ≤ exp (-100*y)*n^3)→
  ∀ᶠ n:ℕ in atTop,∀ P:Finset ℂ,P.card=n→ r P≤1→
    let q:=W n/100
    ∃ E⊆P,((P\E).card:ℝ)≤2*exp (-q)*n∧∃ d c:ℂ,d≠0∧
      let V:=E.image fun x=>d*x+c
      (∀ x∈V,‖x‖≤1)∧ D V (n*exp (exp (450*q/10000))) (exp (-exp (8000*q/10000))) 1.75

theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro hn hi hs
  exact hi hs (hn hs)

end OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1
