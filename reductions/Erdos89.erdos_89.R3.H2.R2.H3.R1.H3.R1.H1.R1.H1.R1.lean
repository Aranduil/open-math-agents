import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1
import Mathlib
open Filter Finset Real NumberField EuclideanGeometry
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors

namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  let L (n:ℕ):= log (2*(n:ℝ))
  let ready (P:Finset ℂ) (K:Subfield ℂ) [NumberField K] (t:ℝ):=
    let d:ℝ:= Module.finrank ℚ K
    let H:= exp (3*t)
    (∀ z ∈ K,conj z ∈ K)∧(∃ z ∈ K,conj z ≠ z)∧d≤t^3∧
    2≤P.card∧exp (1000000000000*t)≤L P.card∧
    (distinctDistances P:ℝ)*√(L P.card)/P.card≤1∧
    log |(discr K:ℝ)|≤H∧
    (∀ x ∈ P,∃ m:ℕ,0 < m∧(m:ℝ)≤exp H∧IsIntegral ℤ ((m:ℂ)*x))∧
    ∀ x ∈ P,∃ z:K,(z:ℂ) = x∧∀ σ:K→+* ℂ,‖σ z‖≤exp (H+L P.card/d)
  (∃ C:ℝ,1≤C∧∀ P:Finset ℂ,∀ E ⊆ P ×ˢ P,
    ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤t→t≤N→P.card≤N*t→E.card≤N^2→
    (∀ g ∈ G,‖g.1‖ = 1)→
    (∀ g ∈ G,t≤((E.filter fun p => g.1*p.1+g.2 = p.2).card:ℝ))→
    (G.card:ℝ)*t^2≤C*N*E.card)→
  (∀ᶠ t:ℝ in atTop,∀ (P:Finset ℂ)(K:Subfield ℂ)[NumberField K],ready P K t→
    ∀ E⊆P ×ˢ P,exp (-(1000000*t))*P.card^2≤(E.card:ℝ)→
    (∀ T:Finset (ℂ × ℂ)→ℝ→Prop,(∀ U V,T (U ×ˢ V) 1)→ T ∅ 0→
      (∀ A B x y,T A x→ T B y→ Disjoint A B→ T (A∪B) (x+y))→
      (∀ A x y,T A x→ x≤y→ T A y)→ T E (exp (exp (200*t))))→
    let W:=E∩P.offDiag
    L P.card*P.card^3*exp (-(60000000*t))<
      (((W ×ˢ W).filter fun z=>dist z.1.1 z.1.2=dist z.2.1 z.2.2).card:ℝ))→
  ∃ d:ℝ,0 < d∧∀ᶠ t:ℝ in atTop,∀ (P:Finset ℂ) (K:Subfield ℂ) [NumberField K],
    ready P K t→∃ (ω:ℝ) (D₁ D₂:Finset (ℂ × ℂ)),0 < ω∧
    ((D₁.image (fun p:ℂ × ℂ => p.2-p.1)).card:ℝ)≤ω*P.card*exp (exp (0.000000000005*t))∧
    ((D₂.image (fun p:ℂ × ℂ => p.2-p.1)).card:ℝ)≤ω*P.card*exp (exp (0.000000000005*t))∧
    let v:= (fun p:ℂ × ℂ => p.2-p.1)
    let f:= fun s:ℂ × ℂ => (((D₂.image v ×ˢ D₁.image v).filter
      fun q => v q = v s).card:ℝ)
    ∀ S ⊆ P ×ˢ P,(∀ s ∈ S,f s≤ω^2*P.card/4)→
      (S.card:ℝ)≤100*exp (-d*t)*P.card^2

def H2 : Prop :=
  ∀ (P:Finset ℂ) (D D₁ D₂:Finset (ℂ × ℂ)) (ω X:ℝ),
    0 < P.card→0 < ω→
    ((D₁.image (fun p:ℂ × ℂ => p.2-p.1)).card:ℝ)≤ω*P.card*X→
    ((D₂.image (fun p:ℂ × ℂ => p.2-p.1)).card:ℝ)≤ω*P.card*X→
    let v:= (fun p:ℂ × ℂ => p.2-p.1)
    let f:= fun s:ℂ × ℂ => (((D₂.image v ×ˢ D₁.image v).filter
      fun q => v q = v s).card:ℝ)
    (∀ s ∈ D,ω^2*P.card/4≤f s)→
    ((D.image v).card:ℝ)≤4*P.card*X^2

theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1.H1 := by
  intro hedge hcount hs hrct
  obtain ⟨d,hd,he⟩ := hedge hs hrct
  refine ⟨d,hd,?_⟩
  filter_upwards [he] with t he
  intro P K inst hr
  obtain ⟨ω,D₁,D₂,hw,h₁,h₂,hrare⟩ := he P K hr
  let v := (fun p : ℂ × ℂ => p.2-p.1)
  let f := fun s : ℂ × ℂ => (((D₂.image v ×ˢ D₁.image v).filter
    fun q => v q = v s).card:ℝ)
  let D := (P ×ˢ P).filter fun s => ω^2*P.card/4 ≤ f s
  refine ⟨D,?_,?_⟩
  · apply hrare _ sdiff_subset
    intro s hs
    exact le_of_not_ge (fun h => (mem_sdiff.mp hs).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,h⟩))
  · have hn : 0 < P.card := by have := hr.2.2.2.1; omega
    exact hcount P D D₁ D₂ ω (exp (exp (0.000000000005*t))) hn hw h₁ h₂
      (fun s hs => (mem_filter.mp hs).2)

end OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1
