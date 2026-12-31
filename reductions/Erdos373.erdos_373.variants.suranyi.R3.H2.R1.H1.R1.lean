import OMAReductions.R_Erdos373_erdos_373_variants_suranyi_R3_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_Erdos373_erdos_373_variants_suranyi_R3_H2_R1_H1_R1

open scoped Nat

def H1 : Prop :=
  ∀ n a b : ℕ, n ≤ 150 → 1 < n → 1 < a → 1 < b → b ≤ a → a + 1 ≠ n → 7 ≤ b →
    n ! ≠ a ! * b !

def H2 : Prop :=
  ∀ n a b : ℕ, 150 < n → n ≤ 300 → 1 < n → 1 < a → 1 < b → b ≤ a → a + 1 ≠ n → 7 ≤ b →
    n ! ≠ a ! * b !

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_suranyi_R3_H2_R1.H1 := by
  intro h1 h2 n a b hhi
  by_cases h : n ≤ 150
  · exact h1 n a b h
  · exact h2 n a b (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos373_erdos_373_variants_suranyi_R3_H2_R1_H1_R1
