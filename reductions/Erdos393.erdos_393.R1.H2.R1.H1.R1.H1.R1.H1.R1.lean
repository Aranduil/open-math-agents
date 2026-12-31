import OMAReductions.R_Erdos393_erdos_393_R1_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 at d = 75.
-/

namespace OMA.R_Erdos393_erdos_393_R1_H2_R1_H1_R1_H1_R1_H1_R1

open scoped Nat
open UniqueFactorizationMonoid (radical)

def H1 : Prop :=
  ∀ d e : ℕ, d ≤ 75 → 0 < d → d < e → ∃ k : ℕ, ∀ b : ℕ, 0 < b →
    b + e ≤ (radical (b * (b + d) * (b + e))) ^ k

def H2 : Prop :=
  ∀ d e : ℕ, 75 < d → d ≤ 150 → 0 < d → d < e → ∃ k : ℕ, ∀ b : ℕ, 0 < b →
    b + e ≤ (radical (b * (b + d) * (b + e))) ^ k

theorem main : H1 → H2 → OMA.R_Erdos393_erdos_393_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 d e hhi
  by_cases h : d ≤ 75
  · exact h1 d e h
  · exact h2 d e (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos393_erdos_393_R1_H2_R1_H1_R1_H1_R1_H1_R1
