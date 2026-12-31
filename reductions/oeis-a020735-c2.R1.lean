import OMAStatements.S_oeis_a020735_c2
import Mathlib

/-!
# Reduction oeis-a020735-c2.R1 of Sun's conjecture for A020735

Split at `n = 500`. `H1` is the finite range `5 ≤ n ≤ 500`; it is proved below as `H1_holds`:
for every odd `n` in range the kernel finds some `m < 17` with `n - m(m+1)` passing trial
division (the largest least `m` needed is `16`, at `n = 469`). `H2` is the open tail `500 < n`.
-/

namespace OMA.R_oeis_a020735_c2_R1

/-- The finite range `5 ≤ n ≤ 500`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 1 → 5 ≤ n → n ≤ 500 →
    ∃ m p : ℕ, 1 ≤ m ∧ Nat.Prime p ∧ n = m ^ 2 + m + p

/-- The open tail `500 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 2 = 1 → 500 < n →
    ∃ m p : ℕ, 1 ≤ m ∧ Nat.Prime p ∧ n = m ^ 2 + m + p

theorem prime_of_trial {p : ℕ} (h2 : 2 ≤ p) (h : ∀ d < p, d ≤ 1 ∨ p % d ≠ 0) : Nat.Prime p := by
  rw [Nat.prime_def_lt]
  refine ⟨h2, fun d hd hdvd => ?_⟩
  rcases h d hd with h1 | h1
  · interval_cases d
    · rw [Nat.zero_dvd] at hdvd
      omega
    · rfl
  · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) h1

theorem table : ∀ n < 500, n % 2 = 0 ∨ n < 5 ∨
    ∃ m < 17, 1 ≤ m ∧ m ^ 2 + m < n ∧ 2 ≤ n - (m ^ 2 + m) ∧
      ∀ d < n - (m ^ 2 + m), d ≤ 1 ∨ (n - (m ^ 2 + m)) % d ≠ 0 := by
  decide +kernel

theorem H1_holds : H1 := by
  intro n hodd h5 h500
  rcases Nat.lt_or_ge n 500 with h | h
  · rcases table n h with he | hs | ⟨m, -, hm, hlt, hp2, hp⟩
    · omega
    · omega
    · exact ⟨m, n - (m ^ 2 + m), hm, prime_of_trial hp2 hp, by omega⟩
  · omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a020735_c2.main := by
  intro h1 h2 n hodd h5
  by_cases h : n ≤ 500
  · exact h1 n hodd h5 h
  · exact h2 n hodd (by omega)

end OMA.R_oeis_a020735_c2_R1
