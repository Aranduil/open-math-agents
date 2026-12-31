import OMAStatements.S_oeis_a259487
import Mathlib

/-!
# Reduction oeis-a259487.R1

Split by the shape of `r`. `H1` covers every `r = a / b` with `a, b ∈ {2, 3, 7, 13}`, the four
smallest terms of A259488 (`prime 2 = 3`, `prime 3 = 5`, `prime 7 = 17`, `prime 13 = 41` and
`prime 5 = 11`, `prime 17 = 59`, `prime 41 = 179`, so `5, 7, 13, 19, 61, 43, 181` are prime); it is
proved below as `H1_holds`. `H2` is the open remainder.
-/

namespace OMA.R_oeis_a259487_R1

open OMA.S_oeis_a259487

/-- Quotients of two of the four smallest terms of A259488. -/
def H1 : Prop := ∀ r : ℚ, 0 < r →
  (∃ a ∈ ({2, 3, 7, 13} : Finset ℕ), ∃ b ∈ ({2, 3, 7, 13} : Finset ℕ), r = (a : ℚ) / b) →
  ∃ m ∈ A259488, ∃ n ∈ A259488, r = (m : ℚ) / n

/-- The open remainder. -/
def H2 : Prop := ∀ r : ℚ, 0 < r →
  ¬ (∃ a ∈ ({2, 3, 7, 13} : Finset ℕ), ∃ b ∈ ({2, 3, 7, 13} : Finset ℕ), r = (a : ℚ) / b) →
  ∃ m ∈ A259488, ∃ n ∈ A259488, r = (m : ℚ) / n

theorem nthP {v : ℕ} (hv : v.Prime) {j : ℕ} (hc : Nat.count Nat.Prime v = j) :
    Nat.nth Nat.Prime j = v := by
  rw [← hc]
  exact Nat.nth_count hv

theorem pr2 : prime 2 = 3 := nthP (by norm_num) (by decide)
theorem pr3 : prime 3 = 5 := nthP (by norm_num) (by decide)
theorem pr5 : prime 5 = 11 := nthP (by norm_num) (by decide)
theorem pr7 : prime 7 = 17 := nthP (by norm_num) (by decide)
theorem pr13 : prime 13 = 41 := nthP (by norm_num) (by decide)
theorem pr17 : prime 17 = 59 := nthP (by norm_num) (by decide)
set_option maxRecDepth 20000 in
theorem pr41 : prime 41 = 179 := nthP (by norm_num) (by decide)

theorem mem2 : 2 ∈ A259488 := ⟨by norm_num, by rw [pr2]; norm_num, by rw [pr2, pr3]; norm_num⟩
theorem mem3 : 3 ∈ A259488 := ⟨by norm_num, by rw [pr3]; norm_num, by rw [pr3, pr5]; norm_num⟩
theorem mem7 : 7 ∈ A259488 := ⟨by norm_num, by rw [pr7]; norm_num, by rw [pr7, pr17]; norm_num⟩
theorem mem13 : 13 ∈ A259488 :=
  ⟨by norm_num, by rw [pr13]; norm_num, by rw [pr13, pr41]; norm_num⟩

theorem small_mem {a : ℕ} (ha : a ∈ ({2, 3, 7, 13} : Finset ℕ)) : a ∈ A259488 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact mem2
  · exact mem3
  · exact mem7
  · exact mem13

theorem H1_holds : H1 := by
  rintro r - ⟨a, ha, b, hb, rfl⟩
  exact ⟨a, small_mem ha, b, small_mem hb, rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259487.main := by
  intro h1 h2 r hr
  by_cases h : ∃ a ∈ ({2, 3, 7, 13} : Finset ℕ), ∃ b ∈ ({2, 3, 7, 13} : Finset ℕ), r = (a : ℚ) / b
  · exact h1 r hr h
  · exact h2 r hr h

end OMA.R_oeis_a259487_R1
