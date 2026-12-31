import OMAReductions.R_oeis_a007063_R1_H1_R1_H1_R1

-- Reduction oeis-a007063.R1.H1.R1.H1.R1.H2.R1
-- Credit: @Zihanbubu

/-!
In row m put X = 4 (column - m) - 1. Before a hit the actual update
is X' = 2 |X| - (4m+7). Unfold the signs, allowing either affine update
on a signed copy z of X. A word ending at a unit forces the correct
choice at every |z| >= 4 by a backwards size bound. At |z| = 3 one
must explicitly exclude the outward choice. This leaves a weighted
binary representation problem with one forbidden prefix value per sign.
-/

namespace OMA.R_oeis_a007063_R1_H1_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (n T : ℕ) (z : ℕ → ℤ), (z T = 1 ∨ z T = -1) →
    (∀ t < T, (z t ≠ -3 ∧ z (t+1) = 2 * z t - (4 * ((n:ℤ) + t) + 7)) ∨
              (z t ≠ 3 ∧ z (t+1) = 2 * z t + (4 * ((n:ℤ) + t) + 7))) →
    ∀ t < T, (3 ≤ z t → z (t+1) = 2 * z t - (4 * ((n:ℤ) + t) + 7)) ∧
             (z t ≤ -3 → z (t+1) = 2 * z t + (4 * ((n:ℤ) + t) + 7))

def H2 : Prop :=
  ∀ n M : ℕ, (∃ k : ℕ, M = 2 ^ (k + 2)) → M + 2 ≤ 2 * n → 6 * n + 2 < 4 * M →
    ∃ (T : ℕ) (s : ℕ → ℤ),
    let P := fun t : ℕ => (2:ℤ)^t * (16 * (M:ℤ) - 28 * n - 13) -
      ∑ j ∈ range t, (2:ℤ)^(t-1-j) * (s j * (4 * ((n:ℤ) + j) + 7))
    (P T = 1 ∨ P T = -1) ∧
    ∀ t < T, (s t = 1 ∧ P t ≠ -3) ∨ (s t = -1 ∧ P t ≠ 3)

theorem signed_bound : H1 := by
  intro n T z hT h
  have bound : ∀ t ≤ T,
      -(4 * ((n:ℤ) + t) + 11) < z t ∧ z t < 4 * ((n:ℤ) + t) + 11 := by
    intro t ht
    induction ht using Nat.decreasingInduction with
    | self => omega
    | of_succ t ht ih =>
      rcases h t ht with h | h <;> omega
  intro t ht
  have hb := bound (t+1) ht
  rcases h t ht with h | h <;> constructor <;> intro h' <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a007063_R1_H1_R1_H1_R1.H2 := by
  intro hb hw n M hp hl hu f h0 hs
  obtain ⟨T, s, word⟩ := hw n M hp hl hu
  let z := fun t : ℕ => (2:ℤ)^t * (16 * (M:ℤ) - 28 * n - 13) -
    ∑ j ∈ range t, (2:ℤ)^(t-1-j) * (s j * (4 * ((n:ℤ) + j) + 7))
  have hend : z T = 1 ∨ z T = -1 := word.1
  have update (t : ℕ) :
      z (t+1) = 2 * z t - s t * (4 * ((n:ℤ) + t) + 7) := by
    have shift :
        (∑ j ∈ range t, (2:ℤ)^(t+1-1-j) * (s j * (4 * ((n:ℤ) + j) + 7))) =
        2 * (∑ j ∈ range t, (2:ℤ)^(t-1-j) * (s j * (4 * ((n:ℤ) + j) + 7))) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl ?_
      intro j hj
      have := mem_range.mp hj
      rw [show t+1-1-j = t-1-j+1 by omega, pow_succ]
      ring
    dsimp only [z]
    rw [sum_range_succ, shift, pow_succ, show t+1-1-t = 0 by omega, pow_zero]
    ring
  have forced := hb n T z hend (by
    intro t ht
    rcases word.2 t ht with ⟨h, hne⟩ | ⟨h, hne⟩
    · exact Or.inl ⟨hne, by rw [update, h, one_mul]⟩
    · exact Or.inr ⟨hne, by rw [update, h, neg_one_mul, sub_neg_eq_add]⟩)
  by_contra miss
  push Not at miss
  have track : ∀ t ≤ T, 0 < f t ∧
      (z t = 4 * (f t : ℤ) - 4 * ((n:ℤ) + t) - 1 ∨
       z t = -(4 * (f t : ℤ) - 4 * ((n:ℤ) + t) - 1)) := by
    intro t ht
    induction t with
    | zero =>
      have z0 : z 0 = 16 * (M:ℤ) - 28 * n - 13 := by simp [z]
      exact ⟨by omega, Or.inl (by omega)⟩
    | succ t ih =>
      obtain ⟨pos, hz⟩ := ih (by omega)
      obtain ⟨up, down⟩ := forced t ht
      have step := hs t
      have hn := miss t
      rw [if_neg (by omega)] at step
      split at step <;> rcases hz with hz | hz
      · have := down (by omega)
        exact ⟨by omega, Or.inr (by omega)⟩
      · have := up (by omega)
        exact ⟨by omega, Or.inl (by omega)⟩
      · have := up (by omega)
        exact ⟨by omega, Or.inl (by omega)⟩
      · have := down (by omega)
        exact ⟨by omega, Or.inr (by omega)⟩
  have := track T le_rfl
  have := miss T
  omega

end OMA.R_oeis_a007063_R1_H1_R1_H1_R1_H2_R1
