import OMAReductions.R_oeis_a008839_R2
import Mathlib

/-!
# Splitting the even exponents at 1000

Source: https://oeis.org/A008839

Step `oeis-a008839.R2.H1` asks that `5^k` has a decimal digit `0` for every even `k > 58` whose
sixteen-digit block is zero-free. The range `58 < k < 1000` is a finite kernel computation: for each
exponent the kernel finds a zero digit among the lowest 80 positions, so the block hypothesis is not
needed there. It is proved in this file as `H1_holds`. The tail `k ≥ 1000` is the open part `H2`.
-/

namespace OMA.R_oeis_a008839_R2_H1_R1

/-- The finite range `58 < k < 1000`. -/
def H1 : Prop := ∀ k : ℕ, 58 < k → k < 1000 → k % 2 = 0 →
  (∀ i : ℕ, i < 16 → 5 ^ (16 + (k - 16) % 16384) % 10 ^ 16 / 10 ^ i % 10 ≠ 0) →
  0 ∈ Nat.digits 10 (5 ^ k)

/-- The tail `k ≥ 1000`. -/
def H2 : Prop := ∀ k : ℕ, 1000 ≤ k → k % 2 = 0 →
  (∀ i : ℕ, i < 16 → 5 ^ (16 + (k - 16) % 16384) % 10 ^ 16 / 10 ^ i % 10 ≠ 0) →
  0 ∈ Nat.digits 10 (5 ^ k)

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

/-- The kernel table of zero digits. -/
lemma table : ∀ k < 941, ∃ i < 80, 10 ^ i ≤ 5 ^ (k + 59) ∧ 5 ^ (k + 59) / 10 ^ i % 10 = 0 := by
  set_option maxRecDepth 100000 in decide +kernel

theorem H1_holds : H1 := by
  intro k h1 h2 _ _
  obtain ⟨i, -, lo, zero⟩ := table (k - 59) (by omega)
  rw [show k - 59 + 59 = k by omega] at lo zero
  exact digit lo zero

theorem main : H1 → H2 → OMA.R_oeis_a008839_R2.H1 := by
  intro h1 h2 k hk he hb
  by_cases hlt : k < 1000
  · exact h1 k hk hlt he hb
  · exact h2 k (by omega) he hb

end OMA.R_oeis_a008839_R2_H1_R1
