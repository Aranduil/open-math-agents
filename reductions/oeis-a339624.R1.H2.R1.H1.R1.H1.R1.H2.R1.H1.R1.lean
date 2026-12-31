import OMAReductions.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a339624

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 150 → 40 < n → n ≤ 60 → 1000 < k → ¬ Pal (n ^ k)

def H2 : Prop :=
  ∀ n k : ℕ, 150 < n → n ≤ 300 → 40 < n → n ≤ 60 → 1000 < k → ¬ Pal (n ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n k hhi
  by_cases h : n ≤ 150
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
