import OMAReductions.R_oeis_a199636_R1_H2_R1
import Mathlib

-- Step oeis-a199636.R1.H2.R1.H1
-- Credit: @neurofoo
-- Source: https://oeis.org/A199636
-- Adapted from the minimum induction in the parent theorem pack.
-- Credit: @Zihanbubu
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402672

open Finset

namespace IntervalProduct199636

/-- Nonoverlapping intervals of variable positive width. The product bound
is strict if an endpoint exceeds the end of the gapless arrangement. -/
lemma pack (w : ℕ → ℕ) (s : Finset ℕ) :
    ∀ m : ℕ, (∀ z ∈ s, m ≤ z ∧ 0 < z ∧ 0 < w z) →
      (∀ z ∈ s, ∀ y ∈ s, z < y → z + w z ≤ y) →
      m * (∏ z ∈ s, (z + w z)) ≤ (m + ∑ z ∈ s, w z) * ∏ z ∈ s, z ∧
      (∀ y ∈ s, m + (∑ z ∈ s, w z) < y + w y →
        m * (∏ z ∈ s, (z + w z)) < (m + ∑ z ∈ s, w z) * ∏ z ∈ s, z) := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert z s hz ih =>
    intro m hm sep
    have iz : z ∈ insert z s := mem_insert_self ..
    obtain ⟨mz, pz, pw⟩ := hm z iz
    have nz : z ∉ s := fun h => (lt_irrefl z) (hz z h)
    have inc : s ⊆ insert z s := fun _ h => mem_insert_of_mem h
    have tail := ih (m + w z) (fun y hy =>
      ⟨le_trans (Nat.add_le_add_right mz _) (sep z iz y (inc hy) (hz y hy)),
        (hm y (inc hy)).2⟩)
      (fun u hu v hv => sep u (inc hu) v (inc hv))
    let P := ∏ y ∈ s, (y + w y)
    let Q := ∏ y ∈ s, y
    let B := m + w z + ∑ y ∈ s, w y
    have left : m * ((z + w z) * P) ≤ z * ((m + w z) * P) := by
      rw [← mul_assoc, ← mul_assoc z]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    have right : z * ((m + w z) * P) ≤ z * (B * Q) :=
      Nat.mul_le_mul_left _ tail.1
    simp only [prod_insert nz, sum_insert nz, ← add_assoc]
    rw [mul_left_comm (m + w z + ∑ y ∈ s, w y) z (∏ y ∈ s, y)]
    refine ⟨left.trans right, ?_⟩
    intro y hy far
    rcases mz.eq_or_lt with h | h
    · have ys : y ∈ s := by
        rcases mem_insert.mp hy with rfl | hs
        · omega
        · exact hs
      exact lt_of_le_of_lt left (mul_lt_mul_of_pos_left (tail.2 y ys far) pz)
    · have hp : 0 < P := prod_pos fun u hu =>
        lt_of_lt_of_le (hm u (inc hu)).2.1 (Nat.le_add_right _ _)
      have lt : m * (z + w z) < z * (m + w z) := by
        nlinarith [mul_lt_mul_of_pos_right h pw]
      apply lt_of_lt_of_le _ right
      change m * ((z + w z) * P) < z * ((m + w z) * P)
      rw [← mul_assoc, ← mul_assoc z]
      exact mul_lt_mul_of_pos_right lt hp

end IntervalProduct199636

theorem OMA.solution : OMA.R_oeis_a199636_R1_H2_R1.H1 := by
  intro s m hm
  have h := IntervalProduct199636.pack (fun _ => 2) s m
    (by
      intro z hz
      obtain ⟨hl, ho⟩ := hm z hz
      exact ⟨hl, by omega, by decide⟩)
    (by
      intro z hz y hy lt
      have oz := (hm z hz).2
      have oy := (hm y hy).2
      change z + 2 ≤ y
      omega)
  simpa [Nat.mul_comm s.card 2] using h.1
