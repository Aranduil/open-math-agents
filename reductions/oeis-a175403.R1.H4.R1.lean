import OMAReductions.R_oeis_a175403_R1
import Mathlib

/-!
# Splitting the powers of six and seven at exponent 1000

Source: https://oeis.org/A175403

Step `oeis-a175403.R1.H4` asks that `6^e` and `7^e` both contain a decimal zero for every
`e ≥ 87`. The range `87 ≤ e < 1000` is a finite kernel computation: for each exponent the kernel finds a
zero digit among the lowest 60 positions (position 58 is the deepest needed). It is proved in this file as `H1_holds`. The tail `e ≥ 1000` is the open part `H2`.
-/

namespace OMA.R_oeis_a175403_R1_H4_R1

/-- The finite range `87 ≤ e < 1000`. -/
def H1 : Prop :=
  ∀ e : ℕ, 87 ≤ e → e < 1000 → 0 ∈ Nat.digits 10 (6 ^ e) ∧ 0 ∈ Nat.digits 10 (7 ^ e)

/-- The tail `e ≥ 1000`. -/
def H2 : Prop :=
  ∀ e : ℕ, 1000 ≤ e → 0 ∈ Nat.digits 10 (6 ^ e) ∧ 0 ∈ Nat.digits 10 (7 ^ e)

/-- A zero digit at a position below the leading digit. -/
lemma digit {n i : ℕ} (lo : 10 ^ i ≤ n) (zero : n / 10 ^ i % 10 = 0) :
    0 ∈ Nat.digits 10 n := by
  have h : i < (Nat.digits 10 n).length := by
    by_contra! small
    exact not_lt.mpr lo ((Nat.digits_length_le_iff (by decide : 1 < 10) n).mp small)
  have e := Nat.getD_digits n i (by decide : 2 ≤ 10)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, zero] at e
  change (Nat.digits 10 n)[i] = 0 at e
  rw [← e]
  exact List.getElem_mem h

lemma digit_of_exists {n : ℕ} (h : ∃ i < 60, 10 ^ i ≤ n ∧ n / 10 ^ i % 10 = 0) :
    0 ∈ Nat.digits 10 n := by
  obtain ⟨i, -, lo, zero⟩ := h
  exact digit lo zero

set_option maxRecDepth 100000 in
lemma table : ∀ k < 913,
    (∃ i < 60, 10 ^ i ≤ 6 ^ (k + 87) ∧ 6 ^ (k + 87) / 10 ^ i % 10 = 0) ∧
    (∃ i < 60, 10 ^ i ≤ 7 ^ (k + 87) ∧ 7 ^ (k + 87) / 10 ^ i % 10 = 0) := by
  decide +kernel

theorem H1_holds : H1 := by
  intro e h1 h2
  obtain ⟨a, b⟩ := table (e - 87) (by omega)
  rw [show e - 87 + 87 = e by omega] at a b
  exact ⟨digit_of_exists a, digit_of_exists b⟩

theorem main : H1 → H2 → OMA.R_oeis_a175403_R1.H4 := by
  intro h1 h2 e he
  by_cases hlt : e < 1000
  · exact h1 e he hlt
  · exact h2 e (by omega)

end OMA.R_oeis_a175403_R1_H4_R1
