import OMAReductions.R_oeis_a025064_R1_H2_R3_H2_R1_H2_R1
import Mathlib.Data.Nat.Prime.Basic

/-!
For p congruent to 5 modulo 8, the residue filters leave just 101, 157, 277.
The identity in @elzup's reduction oeis-a025064.R1.H2.R3.H2.R1
allows one common a = 20. A factorization p² + 399 = d e with 40 < d < e
gives the ordered triple (20, d - 20, e - 20).
-/

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a025064_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro p hp prime lo r8 r9 r7 r11 r13 r19 r19'
  have sieve : ∀ i : Fin 301, let p := i.val
      47 ≤ p → p % 8 = 5 →
      ¬ (p % 9 = 1 ∨ p % 9 = 8) →
      ¬ (p % 7 = 2 ∨ p % 7 = 5) →
      ¬ (p % 11 = 5 ∨ p % 11 = 6) →
      ¬ (p % 13 = 6 ∨ p % 13 = 7) →
      ¬ (p % 19 = 2 ∨ p % 19 = 17) →
      ¬ (p % 19 = 4 ∨ p % 19 = 15) →
      p.Prime → p = 101 ∨ p = 157 ∨ p = 277 := by decide +kernel
  have h : p = 101 ∨ p = 157 ∨ p = 277 :=
    sieve ⟨p, Nat.lt_succ_of_le hp⟩ lo r8 r9 r7 r11 r13 r19 r19' prime
  rcases h with rfl | rfl | rfl
  · exact ⟨20, 30, 192, by decide, by decide, by decide, by decide⟩
  · exact ⟨20, 42, 384, by decide, by decide, by decide, by decide⟩
  · exact ⟨20, 42, 1224, by decide, by decide, by decide, by decide⟩
