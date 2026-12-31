import OMAReductions.R_oeis_a083462_R2
import Mathlib

/-!
# Splitting the even-length case at exponent 1000

Source: https://oeis.org/A083462

Step `oeis-a083462.R2.H1` concerns exponents `≥ 67` for which a small offset `≤ 1000` turns
`2^exponent` into a palindrome. For `67 ≤ exponent < 1000` no such offset exists: the kernel checks
that the mirrored top ten digits never lie within `1000` above the bottom ten digits, so the
hypotheses are contradictory there. This is proved in this file as `H1_holds`. The tail
`exponent ≥ 1000` is the open part `H2`.
-/

namespace OMA.R_oeis_a083462_R2_H1_R1

open OMA.S_oeis_a083462

/-- The finite range `67 ≤ exponent < 1000`. -/
def H1 : Prop :=
  ∀ exponent : ℕ, 67 ≤ exponent → exponent < 1000 →
    let high := (Nat.digits 10 (2 ^ exponent / 10 ^ 10)).reverse
    let remainder := 2 ^ exponent % (10 ^ 10)
    let mirror := Nat.ofDigits 10 (high.take 10)
    let offset := mirror - remainder
    remainder ≤ mirror → offset ≤ 1000 → Even (Nat.digits 10 (offset + 2 ^ exponent)).length →
    11 ∣ offset + 2 ^ exponent → (high.drop 10).reverse = high.drop 10 → offset ∈ knownPositives

/-- The tail `exponent ≥ 1000`. -/
def H2 : Prop :=
  ∀ exponent : ℕ, 1000 ≤ exponent →
    let high := (Nat.digits 10 (2 ^ exponent / 10 ^ 10)).reverse
    let remainder := 2 ^ exponent % (10 ^ 10)
    let mirror := Nat.ofDigits 10 (high.take 10)
    let offset := mirror - remainder
    remainder ≤ mirror → offset ≤ 1000 → Even (Nat.digits 10 (offset + 2 ^ exponent)).length →
    11 ∣ offset + 2 ^ exponent → (high.drop 10).reverse = high.drop 10 → offset ∈ knownPositives

/-- The kernel table: no offset within `1000` for `67 ≤ exponent < 1000`. -/
lemma table : ∀ k < 933,
    ¬ (2 ^ (k + 67) % (10 ^ 10) ≤
        Nat.ofDigits 10 ((Nat.digits 10 (2 ^ (k + 67) / 10 ^ 10)).reverse.take 10) ∧
      Nat.ofDigits 10 ((Nat.digits 10 (2 ^ (k + 67) / 10 ^ 10)).reverse.take 10) -
        2 ^ (k + 67) % (10 ^ 10) ≤ 1000) := by
  set_option maxRecDepth 100000 in decide +kernel

theorem H1_holds : H1 := by
  intro exponent h1 h2 high remainder mirror offset hle hoff
  have t := table (exponent - 67) (by omega)
  rw [show exponent - 67 + 67 = exponent by omega] at t
  exact absurd ⟨hle, hoff⟩ t

theorem main : H1 → H2 → OMA.R_oeis_a083462_R2.H1 := by
  intro h1 h2 exponent he
  by_cases hlt : exponent < 1000
  · exact h1 exponent he hlt
  · exact h2 exponent (by omega)

end OMA.R_oeis_a083462_R2_H1_R1
