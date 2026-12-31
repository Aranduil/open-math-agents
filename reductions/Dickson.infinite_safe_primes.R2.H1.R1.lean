import OMAReductions.R_Dickson_infinite_safe_primes_R2
import Mathlib

/-!
Threshold split for H1 of Dickson.infinite_safe_primes.R2 at B = 200.
For B ≤ 200 take X = 200: 4 * sqrt 200 = 56, and 56 explicit m in (200, 400] pass
both cube-root sieves (each checked by norm_num). The leftover is the same
statement for B > 200.
-/

namespace OMA.R_Dickson_infinite_safe_primes_R2_H1_R1

open Finset

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 200 → ∃ X : ℕ, B ≤ X ∧
    let S := (Ioc X (2 * X)).filter fun m =>
      6 * m - 1 < (6 * m - 1).minFac ^ 3 ∧
      12 * m - 1 < (12 * m - 1).minFac ^ 3
    4 * X.sqrt ≤ S.card

def H2 : Prop :=
  ∀ B : ℕ, 200 < B → ∃ X : ℕ, B ≤ X ∧
    let S := (Ioc X (2 * X)).filter fun m =>
      6 * m - 1 < (6 * m - 1).minFac ^ 3 ∧
      12 * m - 1 < (12 * m - 1).minFac ^ 3
    4 * X.sqrt ≤ S.card

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨200, hB, ?_⟩
  intro S
  have hsq : Nat.sqrt 200 = 14 := by decide +kernel
  have hT : ({204, 205, 212, 214, 215, 217, 219, 224, 225, 229, 235, 239, 240, 242, 245, 247, 249, 250, 252, 257, 260, 264, 267, 270, 274, 275, 280, 282, 284, 289, 292, 294, 295, 302, 305, 312, 315, 317, 319, 322, 327, 329, 330, 334, 340, 344, 345, 347, 352, 355, 357, 359, 362, 369, 372, 379} : Finset ℕ) ⊆ S := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [S, Finset.mem_filter, Finset.mem_Ioc] <;> norm_num
  rw [hsq]
  exact le_trans (by decide +kernel) (Finset.card_le_card hT)

theorem main : H1 → H2 → OMA.R_Dickson_infinite_safe_primes_R2.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 200 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_Dickson_infinite_safe_primes_R2_H1_R1
