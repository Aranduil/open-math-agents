import OMAReductions.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H2_R1

/-!
Prove the 28,000 cases in H2 of @survexman’s split for n = 200000 to 299999.
Split n = 202000 through 229999 into 4 intervals to fit the
primality certificates for the sixteenth-power sums in the file limit.
Each leaf uses an explicit witness and a recursive Pocklington certificate per input.
-/

namespace OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 202000 ≤ n → n ≤ 208999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

def H2 : Prop :=
  ∀ n : ℕ, 209000 ≤ n → n ≤ 215999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

def H3 : Prop :=
  ∀ n : ℕ, 216000 ≤ n → n ≤ 222999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

def H4 : Prop :=
  ∀ n : ℕ, 223000 ≤ n → n ≤ 229999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n lo hi
  by_cases cut1 : n ≤ 208999
  · exact h1 n lo cut1
  by_cases cut2 : n ≤ 215999
  · exact h2 n (by omega) cut2
  by_cases cut3 : n ≤ 222999
  · exact h3 n (by omega) cut3
  exact h4 n (by omega) hi

end OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1_H2_R1_H2_R1
