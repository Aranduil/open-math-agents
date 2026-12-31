import OMAReductions.R_Erdos396_erdos_396_R49_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at k = 450.
-/

namespace OMA.R_Erdos396_erdos_396_R49_H2_R1_H2_R1_H2_R1_H1_R1

open Filter
open scoped Classical

def H1 : Prop :=
  ∀ k r : ℕ, 300 < k → k ≤ 450 → 0 < r → ∃ c : ℕ, 0 < c ∧
    ∃ᶠ N in (atTop : Filter ℕ), N ≤ c * ((Finset.Ioc k (N : ℕ)).filter fun n =>
    ∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) → p ^ r ≤ N).card

def H2 : Prop :=
  ∀ k r : ℕ, 450 < k → k ≤ 600 → 0 < r → ∃ c : ℕ, 0 < c ∧
    ∃ᶠ N in (atTop : Filter ℕ), N ≤ c * ((Finset.Ioc k (N : ℕ)).filter fun n =>
    ∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) → p ^ r ≤ N).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R49_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k r hlo hhi
  by_cases h : k ≤ 450
  · exact h1 k r hlo h
  · exact h2 k r (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R49_H2_R1_H2_R1_H2_R1_H1_R1
