import OMAReductions.R_Erdos86_erdos_86_R2_H1_R1_H1_R1

-- Reduction Erdos86.erdos_86.R2.H1.R1.H1.R1.H2.R1 of step Erdos86.erdos_86.R2.H1.R1.H1.R1.H2
-- Credit: @adavidzh

open Filter SimpleGraph Finset
open scoped Classical

namespace OMA.R_Erdos86_erdos_86_R2_H1_R1_H1_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ε < 13/100 → ∃ k : ℕ, 2 ≤ k ∧
    ∀ G : SimpleGraph (Fin k → Bool), G ≤ hypercube k → ¬cycleGraph 4 ⊑ G →
      let r (v : Fin k → Bool) := (G.degree v:ℝ)/k
      let p := (∑ v, r v)/(2:ℝ)^k
      (∑ v, (r v-(r v-p)^2+r v*(1-r v)/(k-1)))/(2:ℝ)^k ≤ 1/2+ε/2

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ε < 13/100 → ∃ k : ℕ, 2 ≤ k ∧
    ∀ G : SimpleGraph (Fin k → Bool), G ≤ hypercube k → ¬cycleGraph 4 ⊑ G →
      let r (v : Fin k → Bool) := (G.degree v:ℝ)/k
      let p := (∑ v, r v)/(2:ℝ)^k
      (∑ v, (r v-(r v-p)^2+r v*(1-r v)/(k-1)))/(2:ℝ)^k ≤ 1/2+ε/2

theorem main : H1 → H2 →
    OMA.R_Erdos86_erdos_86_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_Erdos86_erdos_86_R2_H1_R1_H1_R1_H2_R1
