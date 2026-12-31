import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 → n % 16384 ∈ ([103, 359, 859, 1127, 1407, 1883, 2139, 2407, 2687, 3163, 3227, 3931] : List ℕ) →
    Nat.testBit 0xe6fb6aefa7feeaffefefe6cfe3ffebe73f8fffaf9f9bedabbe9ffbabffbfbf9b088080800080888080800880008088008ac8ce82aec2cac8a2c0ce4ae8c0aecaaeca8ac8ce82aec2cac8a2c0ce4ae8c05959145819c95d1815d9515919d055d8abb0b2b228b03392ba302bb2a2b233a0577d3ff757ff7f7f367f1fff5f3f37db15d9515919d055d85959145819c95d18ca8ac8ce82aec2cac8a2c0ce4ae8c0ae4404040004044404040044000404400060672574605765456467415761656451 (128 * ([103, 359, 859, 1127, 1407, 1883, 2139, 2407, 2687, 3163, 3227, 3931] : List ℕ).idxOf (n % 16384) + n % 2097152 / 16384) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 → n % 16384 ∈ ([103, 359, 859, 1127, 1407, 1883, 2139, 2407, 2687, 3163, 3227, 3931] : List ℕ) →
    Nat.testBit 0xe6fb6aefa7feeaffefefe6cfe3ffebe73f8fffaf9f9bedabbe9ffbabffbfbf9b088080800080888080800880008088008ac8ce82aec2cac8a2c0ce4ae8c0aecaaeca8ac8ce82aec2cac8a2c0ce4ae8c05959145819c95d1815d9515919d055d8abb0b2b228b03392ba302bb2a2b233a0577d3ff757ff7f7f367f1fff5f3f37db15d9515919d055d85959145819c95d18ca8ac8ce82aec2cac8a2c0ce4ae8c0ae4404040004044404040044000404400060672574605765456467415761656451 (128 * ([103, 359, 859, 1127, 1407, 1883, 2139, 2407, 2687, 3163, 3227, 3931] : List ℕ).idxOf (n % 16384) + n % 2097152 / 16384) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1
