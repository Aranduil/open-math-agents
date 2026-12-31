import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1
import Mathlib
/-!
次数与距离能量。
根据 Liam Price 的形式化改编，Apache-2.0。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
-/
open Filter Finset Real EuclideanGeometry NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors

namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1_H2_R1

/-- 由稀疏计数得到归一化点集的距离能量下界。 -/
def H1 : Prop :=
  let L (n : ℕ) := log (2*(n:ℝ))
  let ready (P : Finset ℂ) (K : Subfield ℂ) [NumberField K] (t : ℝ) :=
    let d : ℝ := Module.finrank ℚ K
    let H := exp (3*t)
    (∀ z ∈ K, conj z ∈ K) ∧ (∃ z ∈ K, conj z ≠ z) ∧ d ≤ t^3 ∧
    2 ≤ P.card ∧ exp (1000000000000*t) ≤ L P.card ∧
    (distinctDistances P:ℝ)*√(L P.card)/P.card ≤ 1 ∧
    log |(discr K:ℝ)| ≤ H ∧
    (∀ x ∈ P, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp H ∧ IsIntegral ℤ ((m:ℂ)*x)) ∧
    ∀ x ∈ P, ∃ z : K, (z:ℂ) = x ∧ ∀ σ : K →+* ℂ, ‖σ z‖ ≤ exp (H+L P.card/d)
  (∃ C:ℝ,1≤ C∧∀ P:Finset ℂ,∀ E⊆P ×ˢ P,
    ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→
    (∀ g∈G,‖g.1‖=1)→
    (∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→
    (G.card:ℝ)*t^2≤ C*N*E.card)→
  ∀ᶠ t:ℝ in atTop,∀ (P:Finset ℂ)(K:Subfield ℂ)[NumberField K],ready P K t→
    ∀ E⊆P ×ˢ P,exp (-(1000000*t))*P.card^2≤(E.card:ℝ)→
    (∀ T:Finset (ℂ × ℂ)→ℝ→Prop,(∀ U V,T (U ×ˢ V) 1)→ T ∅ 0→
      (∀ A B x y,T A x→ T B y→ Disjoint A B→ T (A∪B) (x+y))→
      (∀ A x y,T A x→ x≤y→ T A y)→ T E (exp (exp (200*t))))→
    let W:=E∩P.offDiag
    L P.card*P.card^3*exp (-(60000000*t))<
      (((W ×ˢ W).filter fun z=>dist z.1.1 z.1.2=dist z.2.1 z.2.2).card:ℝ)

/-- 从距离能量下界筛选中等重数且各个嵌入都分离的比较对。 -/
def H2 : Prop :=
  let L (n : ℕ) := log (2*(n:ℝ))
  let ready (P : Finset ℂ) (K : Subfield ℂ) [NumberField K] (t : ℝ) :=
    let d : ℝ := Module.finrank ℚ K
    let H := exp (3*t)
    (∀ z ∈ K, conj z ∈ K) ∧ (∃ z ∈ K, conj z ≠ z) ∧ d ≤ t^3 ∧
    2 ≤ P.card ∧ exp (1000000000000*t) ≤ L P.card ∧
    (distinctDistances P:ℝ)*√(L P.card)/P.card ≤ 1 ∧
    log |(discr K:ℝ)| ≤ H ∧
    (∀ x ∈ P, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp H ∧ IsIntegral ℤ ((m:ℂ)*x)) ∧
    ∀ x ∈ P, ∃ z : K, (z:ℂ) = x ∧ ∀ σ : K →+* ℂ, ‖σ z‖ ≤ exp (H+L P.card/d)
  (∃ C:ℝ,1≤ C∧∀ P:Finset ℂ,∀ E⊆P ×ˢ P,
    ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→
    (∀ g∈G,‖g.1‖=1)→
    (∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→
    (G.card:ℝ)*t^2≤ C*N*E.card)→
  ∀ᶠ t:ℝ in atTop,∀ (P:Finset ℂ) (K:Subfield ℂ) [NumberField K],ready P K t→
    let D:=(P.offDiag ×ˢ P.offDiag).filter fun z=>dist z.1.1 z.1.2=dist z.2.1 z.2.2
    let n:=⌈exp (exp (100000000*t))⌉₊
    let q:=log (L n)/100
    L P.card*P.card^3*exp (-(60000000*t))<(D.card:ℝ)→
    let H:=exp (exp (8*q))
    let a:=L P.card*P.card^3*exp (-(100*q))
    let v (s:ℂ × ℂ):=s.2-s.1
    let f (x:ℂ):K:=if h:x∈K then ⟨x,h⟩ else 0
    ∃ R⊆D,(∀ z∈R,let u:=v z.2/v z.1; let w:=z.2.1-u*z.1.1;
      let m:ℝ:=(P.filter fun x=>u*x+w∈P).card; ‖u‖=1∧ H^2≤ m∧ m≤ P.card/H^2)∧
      (∀ z∈R,¬∃ σ:K →+* ℂ,‖σ (f (v z.1))‖≤ exp (exp (3*t)+L P.card/(Module.finrank ℚ K:ℝ))*exp (-exp (10*t)))∧
      6*a<(R.card:ℝ)

/-- 利用分离比较对构造网格并限制次数。 -/
def H3 : Prop :=
  let L (n : ℕ) := log (2*(n:ℝ))
  let ready (P : Finset ℂ) (K : Subfield ℂ) [NumberField K] (t : ℝ) :=
    let d : ℝ := Module.finrank ℚ K
    let H := exp (3*t)
    (∀ z ∈ K, conj z ∈ K) ∧ (∃ z ∈ K, conj z ≠ z) ∧ d ≤ t^3 ∧
    2 ≤ P.card ∧ exp (1000000000000*t) ≤ L P.card ∧
    (distinctDistances P:ℝ)*√(L P.card)/P.card ≤ 1 ∧
    log |(discr K:ℝ)| ≤ H ∧
    (∀ x ∈ P, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp H ∧ IsIntegral ℤ ((m:ℂ)*x)) ∧
    ∀ x ∈ P, ∃ z : K, (z:ℂ) = x ∧ ∀ σ : K →+* ℂ, ‖σ z‖ ≤ exp (H+L P.card/d)
  (∃ C:ℝ,1≤ C∧∀ P:Finset ℂ,∀ E⊆P ×ˢ P,
    ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→
    (∀ g∈G,‖g.1‖=1)→
    (∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→
    (G.card:ℝ)*t^2≤ C*N*E.card)→
  ∀ᶠ t:ℝ in atTop,∀ (P:Finset ℂ) (K:Subfield ℂ) [NumberField K],ready P K t→
    let D:=(P.offDiag ×ˢ P.offDiag).filter fun z=>dist z.1.1 z.1.2=dist z.2.1 z.2.2
    let n:=⌈exp (exp (100000000*t))⌉₊
    let q:=log (L n)/100
    (let H:=exp (exp (8*q))
    let a:=L P.card*P.card^3*exp (-(100*q))
    let v (s:ℂ × ℂ):=s.2-s.1
    let f (x:ℂ):K:=if h:x∈K then ⟨x,h⟩ else 0
    ∃ R⊆D,(∀ z∈R,let u:=v z.2/v z.1; let w:=z.2.1-u*z.1.1;
      let m:ℝ:=(P.filter fun x=>u*x+w∈P).card; ‖u‖=1∧ H^2≤ m∧ m≤ P.card/H^2)∧
      (∀ z∈R,¬∃ σ:K →+* ℂ,‖σ (f (v z.1))‖≤ exp (exp (3*t)+L P.card/(Module.finrank ℚ K:ℝ))*exp (-exp (10*t)))∧
      6*a<(R.card:ℝ))→
    ∃ (q : ℝ) (m : ℕ),
      0 ≤ q ∧ q ≤ 2000000*t ∧ (m:ℝ) ≤ 2*(100*q)^2 ∧
      (Module.finrank ℚ K:ℝ) ≤ 16*(m:ℝ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1.H2 := by
  intro ha hb hc hs
  refine ⟨ha hs,?_⟩
  filter_upwards [ha hs,hb hs,hc hs,eventually_ge_atTop (0:ℝ)] with t a b c ht P K nf h
  apply c P K h
  apply b P K h
  have hsub : P.offDiag ⊆ P ×ˢ P := fun x hx =>
    mem_product.mpr ⟨(mem_offDiag.mp hx).1,(mem_offDiag.mp hx).2.1⟩
  have he := a P K h (P ×ˢ P) Subset.rfl (by
    rw [card_product,Nat.cast_mul,← sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (exp_le_one_iff.mpr (by linarith))) (by
    intro T hr _ _ hm
    exact hm _ _ _ (hr P P) (one_le_exp_iff.mpr (exp_pos _).le))
  simpa only [inter_eq_right.mpr hsub] using he

end OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1_H2_R1
