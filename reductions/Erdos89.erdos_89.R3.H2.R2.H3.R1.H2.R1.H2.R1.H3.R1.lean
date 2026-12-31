import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1_H2_R1
import Mathlib
/-!
由极限投影的独立性障碍得到缩小的次数界。
根据 Liam Price 的形式化改编，Apache-2.0。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
-/
open Filter Finset Real EuclideanGeometry NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors
open Module MeasureTheory
open scoped ENNReal

namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1_H2_R1_H3_R1

/-- 极限测度的两个线性投影无法独立。 -/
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

/-- 从分离比较对的网格得到次数见证。 -/
def H2 : Prop :=
  let L (n:ℕ):=log (2*(n:ℝ))
  let r (P:Finset ℂ) (K:Subfield ℂ) [NumberField K] (t:ℝ):=
    let d:ℝ:=finrank ℚ K
    let H:=exp (3*t)
    (∀z∈K,conj z∈K)∧(∃z∈K,conj z≠z)∧d≤ t^3∧
    2≤P.card∧exp (1000000000000*t)≤ L P.card∧
    (distinctDistances P:ℝ)*√(L P.card)/P.card≤1∧
    log |(discr K:ℝ)| ≤ H∧
    (∀x∈P,∃m:ℕ,0< m∧(m:ℝ)≤exp H∧IsIntegral ℤ ((m:ℂ)*x))∧
    ∀x∈P,∃z:K,(z:ℂ)=x∧∀σ:K →+*  ℂ,‖σ z‖≤exp (H+L P.card/d)
  (∀(K:Type) [RCLike K] (c:ℝ≥0∞),0<c→ c<∞→ let R:=K × K; let L:=K × R; let d:=2*finrank ℝ K; let w (s:K):=ENNReal.ofReal (((1+‖s‖^2)^d)⁻¹); let ν:Measure R:=volume.withDensity fun z=>ENNReal.ofReal (‖z.1-z.2‖^d)*(c*(w z.1*w z.2)); let f (a:L × L) (t:K):=a.1+t•a.2; ∀(m:Measure (L × L)) (p:Measure L),IsProbabilityMeasure m→ IsProbabilityMeasure p→ IsProbabilityMeasure ν→ν.AbsolutelyContinuous volume→(m.prod ν).map (fun z=>(f z.1 z.2.1,f z.1 z.2.2))=p.prod p→(∀g:L →ₗ[K] K,g≠0→∀b,¬∀ᵐ z ∂p,g z=b)→ let μ:=m.map fun a=>let x:= -a.2.1⁻¹•a.2.2; (x,a.1.2+a.1.1•x); ∀A B:R × R →ₗ[ℝ] R,Function.Surjective A→ Function.Surjective B→μ.map (A.prod B)≠(μ.map A).prod (μ.map B))→
  (∃C:ℝ,1≤ C∧∀P:Finset ℂ,∀E⊆P ×ˢ P,
  ∀(G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→
  (∀g∈G,‖g.1‖=1)→
  (∀g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→
  (G.card:ℝ)*t^2≤ C*N*E.card)→
  ∀ᶠ t:ℝ in atTop,∀(P:Finset ℂ) (K:Subfield ℂ) [NumberField K],r P K t→
  let D:=(P.offDiag ×ˢ P.offDiag).filter fun z=>dist z.1.1 z.1.2=dist z.2.1 z.2.2
  let n:=⌈exp (exp (100000000*t))⌉₊
  let q:=log (L n)/100
  (let H:=exp (exp (8*q))
  let a:=L P.card*P.card^3*exp (-(100*q))
  let v (s:ℂ × ℂ):=s.2-s.1
  let f (x:ℂ):K:=if h:x∈K then ⟨x,h⟩ else 0
  ∃R⊆D,(∀z∈R,let u:=v z.2/v z.1; let w:=z.2.1-u*z.1.1;
  let m:ℝ:=(P.filter fun x=>u*x+w∈P).card; ‖u‖=1∧ H^2≤ m∧ m≤ P.card/H^2)∧
  (∀z∈R,¬∃σ:K →+* ℂ,‖σ (f (v z.1))‖≤ exp (exp (3*t)+L P.card/(finrank ℚ K:ℝ))*exp (-exp (10*t)))∧
  6*a<(R.card:ℝ))→
  ∃(q:ℝ)(m:ℕ),
  0≤q∧q≤2000000*t∧ (m:ℝ) ≤ 2*(100*q)^2 ∧(finrank ℚ K:ℝ) ≤ 16*(m:ℝ)

theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1_H2_R1.H3 := by
  intro hs h
  exact h hs

end OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1_H2_R1_H3_R1
