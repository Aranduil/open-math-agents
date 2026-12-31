import OMAReductions.R_opg_p_vs_np_R6

/-!
Split H1 at k = 300.
-/

namespace OMA.R_opg_p_vs_np_R6_H1_R1

open Computability Turing OMA.S_opg_p_vs_np

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ L : List Bool → Bool,
    (∃ (a : ℕ) (R : List Bool × List Bool → Bool)
        (c : TM2ComputableInTime encodeBitPair encodeBool R),
        (∀ n : ℕ, c.time n ≤ a * (n + 1)) ∧
        ∀ x : List Bool, L x = true ↔
          ∃ w : List Bool, w.length ≤ x.length ∧ R (x, w) = true) ∧
    ∀ C : ℕ, ¬ ∃ c : TM2ComputableInTime (id : List Bool → List Bool) encodeBool L,
      ∀ n : ℕ, c.time n ≤ C * (n ^ k + 1)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ L : List Bool → Bool,
    (∃ (a : ℕ) (R : List Bool × List Bool → Bool)
        (c : TM2ComputableInTime encodeBitPair encodeBool R),
        (∀ n : ℕ, c.time n ≤ a * (n + 1)) ∧
        ∀ x : List Bool, L x = true ↔
          ∃ w : List Bool, w.length ≤ x.length ∧ R (x, w) = true) ∧
    ∀ C : ℕ, ¬ ∃ c : TM2ComputableInTime (id : List Bool → List Bool) encodeBool L,
      ∀ n : ℕ, c.time n ≤ C * (n ^ k + 1)

theorem main : H1 → H2 → OMA.R_opg_p_vs_np_R6.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_opg_p_vs_np_R6_H1_R1
