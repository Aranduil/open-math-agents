import OMAReductions.R_Erdos665_erdos_665_R2_H1_R2

-- Reduction Erdos665.erdos_665.R2.H1.R2.H3.R1 of step Erdos665.erdos_665.R2.H1.R2.H3
-- Credit: @adavidzh


namespace OMA.R_Erdos665_erdos_665_R2_H1_R2_H3_R1

open Configuration Finset
open scoped Classical

/-- First half. -/
def H1 : Prop :=
  ∀ (P L : Type) [Fintype L] (F : L → Finset P) (K : ℕ), Nonempty P → ∃ D : Finset P, D.card ≤ ∑ l : L, ((F l).card - K) ∧
      ∀ l : L, (F l \ D).card ≤ K

/-- Second half. -/
def H2 : Prop :=
  ∀ (P L : Type) [Fintype L] (F : L → Finset P) (K : ℕ), ¬ Nonempty P → ∃ D : Finset P, D.card ≤ ∑ l : L, ((F l).card - K) ∧
      ∀ l : L, (F l \ D).card ≤ K

theorem main : H1 → H2 →
    OMA.R_Erdos665_erdos_665_R2_H1_R2.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro P L _inst1 F K
  by_cases hc : Nonempty P
  · exact @h1 P L _inst1 F K hc
  · exact @h2 P L _inst1 F K hc

end OMA.R_Erdos665_erdos_665_R2_H1_R2_H3_R1
