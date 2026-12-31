import OMAReductions.R_Erdos168_erdos_168_parts_ii_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at p = 75.
-/

namespace OMA.R_Erdos168_erdos_168_parts_ii_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 75 → 0 < q → p.Coprime q → q % 2 = 1 →
    (p : ℝ) / (q : ℝ) ≠
      Filter.atTop.limsup (fun k : ℕ => ((Erdos168.F (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)))

def H2 : Prop :=
  ∀ p q : ℕ, 75 < p → p ≤ 150 → 0 < q → p.Coprime q → q % 2 = 1 →
    (p : ℝ) / (q : ℝ) ≠
      Filter.atTop.limsup (fun k : ℕ => ((Erdos168.F (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)))

theorem main : H1 → H2 → OMA.R_Erdos168_erdos_168_parts_ii_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 p q hhi
  by_cases h : p ≤ 75
  · exact h1 p q h
  · exact h2 p q (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos168_erdos_168_parts_ii_R1_H2_R1_H2_R1_H1_R1_H1_R1
