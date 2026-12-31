import OMAReductions.R_oeis_a046932_R2

/-! Split the second hypothesis of `oeis-a046932.R2` into the case `k = 2`, where the
witness can be built from a root of the short trinomial and the Singer difference set,
and the remaining case `3 ≤ k`. -/
-- Credit: @joe-salamy-2

namespace OMA.R_oeis_a046932_R2_H2_R1

open Polynomial OMA.S_oeis_a046932

/-- The case `k = 2` of `OMA.R_oeis_a046932_R2.H2`. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m →
    let q := 2 ^ m
    let r := a 2
    let D := (q ^ r - 1) / (q - 1)
    ∀ p : ℕ, p.Prime → p ∣ D →
      (∀ l : ℕ, l.Prime → l ∣ r → ¬ D / p ∣ (q ^ (r / l) - 1) / (q - 1)) →
      ∃ w : GaloisField 2 (m * r), w ≠ 0 ∧ w ^ (q ^ 2) = w ^ q + w ∧
        (w ^ (q - 1)) ^ (D / p) ≠ 1

/-- The case `3 ≤ k` of `OMA.R_oeis_a046932_R2.H2`. -/
def H2 : Prop := ∀ k m : ℕ, 3 ≤ k → 1 ≤ m →
    let q := 2 ^ m
    let r := a k
    let D := (q ^ r - 1) / (q - 1)
    ∀ p : ℕ, p.Prime → p ∣ D →
      (∀ l : ℕ, l.Prime → l ∣ r → ¬ D / p ∣ (q ^ (r / l) - 1) / (q - 1)) →
      ∃ w : GaloisField 2 (m * r), w ≠ 0 ∧ w ^ (q ^ k) = w ^ q + w ∧
        (w ^ (q - 1)) ^ (D / p) ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a046932_R2.H2 := by
  intro h1 h2 k m hk hm
  rcases eq_or_lt_of_le hk with hk2 | hk3
  · subst hk2
    exact h1 m hm
  · exact h2 k m (by omega) hm

end OMA.R_oeis_a046932_R2_H2_R1
