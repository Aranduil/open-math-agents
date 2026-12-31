import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
从次数障碍中分离极限测度的几何结论。
若两次采样给出独立同分布的标签，则解码后两个满秩投影不可能独立。
改编自 Liam Price 的几何证明 https://github.com/Leeham06972452/erdos-89
-/
open Module Filter Finset Real MeasureTheory EuclideanGeometry
open scoped ENNReal Classical ComplexConjugate
namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (K : Type) [RCLike K] (c : ℝ≥0∞), 0 < c → c < ∞ →
    let R := K × K
    let L := K × R
    let d := 2 * finrank ℝ K
    let w (s : K) := ENNReal.ofReal (((1+‖s‖^2)^d)⁻¹)
    let ν : Measure R := volume.withDensity fun z => ENNReal.ofReal (‖z.1-z.2‖^d)*(c*(w z.1*w z.2))
    let f (a : L × L) (t : K) := a.1+t • a.2
    ∀ (m : Measure (L × L)) (p : Measure L), IsProbabilityMeasure m → IsProbabilityMeasure p →
      IsProbabilityMeasure ν → ν.AbsolutelyContinuous volume →
      (m.prod ν).map (fun z => (f z.1 z.2.1,f z.1 z.2.2)) = p.prod p →
      (∀ g : L →ₗ[K] K,g ≠ 0 → ∀ b, ¬∀ᵐ z ∂p,g z = b) →
      let μ := m.map fun a => let x := -a.2.1⁻¹ • a.2.2; (x,a.1.2+a.1.1 • x)
      ∀ A B : R × R →ₗ[ℝ] R, Function.Surjective A → Function.Surjective B →
        μ.map (A.prod B) ≠ (μ.map A).prod (μ.map B)

def H2 : Prop :=
  let L (n:ℕ):=log (2*(n:ℝ))
  let W (n:ℕ):=log (L n)
  let r (P:Finset ℂ):=(distinctDistances P:ℝ)*√(L P.card)/P.card
  (∀ (K:Type) [RCLike K] (c:ℝ≥0∞),0<c→ c<∞→ let R:=K × K; let L:=K × R; let d:=2*finrank ℝ K; let w (s:K):=ENNReal.ofReal (((1+‖s‖^2)^d)⁻¹); let ν:Measure R:=volume.withDensity fun z=>ENNReal.ofReal (‖z.1-z.2‖^d)*(c*(w z.1*w z.2)); let f (a:L × L) (t:K):=a.1+t•a.2; ∀ (m:Measure (L × L)) (p:Measure L),IsProbabilityMeasure m→ IsProbabilityMeasure p→ IsProbabilityMeasure ν→ν.AbsolutelyContinuous volume→(m.prod ν).map (fun z=>(f z.1 z.2.1,f z.1 z.2.2))=p.prod p→(∀ g:L →ₗ[K] K,g≠0→∀ b,¬∀ᵐ z ∂p,g z=b)→ let μ:=m.map fun a=>let x:= -a.2.1⁻¹•a.2.2; (x,a.1.2+a.1.1•x); ∀ A B:R × R →ₗ[ℝ] R,Function.Surjective A→ Function.Surjective B→μ.map (A.prod B)≠(μ.map A).prod (μ.map B))→
  (∃ C:ℝ,1≤ C∧∀ P:Finset ℂ,∀ E⊆P ×ˢ P,∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→(∀ g∈G,‖g.1‖=1)→(∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→(G.card:ℝ)*t^2≤ C*N*E.card)→(∀ᶠ n:ℕ in atTop,∀ P:Finset ℂ,P.card=n→ r P≤1→ let q:=W n/100; let k:=(100*q)^3; let H:=exp (exp (8*q)); let act (g:ℂ × ℂ) (x:ℂ):=g.1*x+g.2; let m (S:Finset ℂ) (g:ℂ × ℂ):ℝ:=(S.filter fun x=>act g x∈S).card; ∀ (a:ℂ→ℂ) (s:ℂ × ℂ→ℂ),Set.InjOn a ↑P→(∀ g,∀ x∈P,act g x∈P→∀ y∈P,act g y∈P→ a (act g x)-a (act g y)=s g*(a x-a y))→∃ S⊆P,((P\S).card:ℝ)≤ exp (-6*q)*n∧∃ r:ℝ,0<r∧∃ c:ℂ,let b (x:ℂ):=(a x-c)/r; (∀ x∈S,‖b x‖≤ exp (400*k))∧∀ y,k≤ y→ y≤ exp q→(∀ z:ℂ,((S.filter fun x=>exp (400*y)*‖b x-z‖≤1).card:ℝ)<exp (-y)*n)∧∀ u:ℂ,u≠0→∀ G:Finset (ℂ × ℂ),(∀ g∈G,(‖g.1‖=1∧ H^2≤ m P g∧ m P g≤ n/H^2)∧32*(⌈exp (300*y)⌉₊:ℝ)*‖s g/u-1‖≤1)→∑ g∈G,m S g^2≤ exp (-100*y)*n^3)→∀ᶠ n:ℕ in atTop,∀ P:Finset ℂ,P.card=n→ r P≤1→∃ K:Subfield ℂ,NumberField K∧(∀ z∈K,conj z∈K)∧(finrank ℚ K:ℝ)≤100*W n^2∧∃ u v:ℂ,u≠0∧∀ z∈P,u*z+v∈K

theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H1_R1.H2 := by
  intro h h' hs hn
  exact h' h hs hn

end OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H1_R1_H2_R1 
