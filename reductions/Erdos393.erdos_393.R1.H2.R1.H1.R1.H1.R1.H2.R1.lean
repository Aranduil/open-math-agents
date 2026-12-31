import OMAReductions.R_Erdos393_erdos_393_R1_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at d = 300.
-/

namespace OMA.R_Erdos393_erdos_393_R1_H2_R1_H1_R1_H1_R1_H2_R1

open scoped Nat
open UniqueFactorizationMonoid (radical)

def H1 : Prop :=
  ∀ d e : ℕ, 150 < d → d ≤ 300 → d ≤ 300 → 0 < d → d < e → ∃ k : ℕ, ∀ b : ℕ, 0 < b →
    b + e ≤ (radical (b * (b + d) * (b + e))) ^ k

def H2 : Prop :=
  ∀ d e : ℕ, 300 < d → d ≤ 300 → 0 < d → d < e → ∃ k : ℕ, ∀ b : ℕ, 0 < b →
    b + e ≤ (radical (b * (b + d) * (b + e))) ^ k

theorem main : H1 → H2 → OMA.R_Erdos393_erdos_393_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 d e hlo
  by_cases h : d ≤ 300
  · exact h1 d e hlo h
  · exact h2 d e (Nat.lt_of_not_ge h)

end OMA.R_Erdos393_erdos_393_R1_H2_R1_H1_R1_H1_R1_H2_R1
