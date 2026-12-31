import OMAReductions.R_Erdos727_erdos_727_R1_H4_R3_H4_R1_H2_R1

/-!
Bisect H1 band (307, 614] at k = 460.
-/

namespace OMA.R_Erdos727_erdos_727_R1_H4_R3_H4_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 307 < k → k ≤ 460 → Set.Infinite {n : ℕ | (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n)}

def H2 : Prop :=
  ∀ k : ℕ, 460 < k → k ≤ 614 → Set.Infinite {n : ℕ | (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n)}

theorem main : H1 → H2 → OMA.R_Erdos727_erdos_727_R1_H4_R3_H4_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 460
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos727_erdos_727_R1_H4_R3_H4_R1_H2_R1_H1_R1
