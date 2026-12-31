import OMAReductions.R_oeis_a000959_R1_H2_R1

-- Reduction oeis-a000959.R1.H2.R1.H4.R1
-- Credit: @Zihanbubu

/-!
Undo all deletions after the first sieve. Its zero-based rank p has
value 2*(p+p/2)+1. Moving p by two modulo four therefore flips the
value modulo four, regardless of the starting phase.

It suffices to find one reflection pair of such shifts about 2r per
scale. This replaces the search in every sliding window by a simultaneous
condition on four ranks. Existence of the pair remains open.
-/

namespace OMA.R_oeis_a000959_R1_H2_R1_H4_R1

open OMA.S_oeis_a000959

def H1 : Prop :=
  ∀ k i : ℕ,
    let p := (List.range k).foldr
      (fun j x => x + x / (s (j+1) (j+2) - 1)) i
    s (k+1) i = 2 * (p + p/2) + 1

def H2 : Prop :=
  ∀ m : ℕ, 9 ≤ m →
    let r := 2 ^ (m+1)
    let rank := fun i : ℕ => (List.range (i-1)).foldr
      (fun j x => x + x / (s (j+1) (j+2) - 1)) i
    ∃ u : ℕ, 2*u ≤ r ∧
      rank (2*r-u+r) % 4 = (rank (2*r-u) + 2) % 4 ∧
      rank (2*r+u+r) % 4 = (rank (2*r+u) + 2) % 4

theorem first_sieve : H1 := by
  intro k
  induction k with
  | zero =>
    intro i
    change 2 * (i + i / (3 - 1)) + 1 = _
    rfl
  | succ k ih =>
    intro i
    dsimp only
    rw [List.range_succ, List.foldr_append]
    exact ih (i + i / (s (k+1) (k+2) - 1))

theorem main : H1 → H2 → OMA.R_oeis_a000959_R1_H2_R1.H4 := by
  intro h1 h2 m i hm hi hu
  let r := 2 ^ (m+1)
  let rank := fun a : ℕ => (List.range (a-1)).foldr
    (fun j x => x + x / (s (j+1) (j+2) - 1)) a
  have val (a : ℕ) (ha : 0 < a) :
      lucky a = 2 * (rank a + rank a/2) + 1 := by
    have e := h1 (a-1) a
    dsimp only at e
    rw [Nat.sub_add_cancel ha] at e
    exact e
  change r < i at hi
  change i ≤ 2*r at hu
  obtain ⟨u, h, left, right⟩ := h2 m hm
  change 2*u ≤ r at h
  have flip (a : ℕ) (ha : 0 < a)
      (hs : rank (a+r) % 4 = (rank a + 2) % 4) :
      lucky (a+r) % 4 ≠ lucky a % 4 := by
    rw [val (a+r) (by omega), val a ha]
    omega
  have cover (a : ℕ) (ha : i ≤ a) (hb : a ≤ i+r)
      (hs : rank (a+r) % 4 = (rank a + 2) % 4) :
      ∃ j ≤ r, lucky (i+j+r) % 4 ≠ lucky (i+j) % 4 := by
    refine ⟨a-i, by omega, ?_⟩
    rw [Nat.add_sub_of_le ha]
    exact flip a (by omega) hs
  by_cases le : i ≤ 2*r-u
  · exact cover (2*r-u) le (by omega) left
  · exact cover (2*r+u) (by omega) (by omega) right

end OMA.R_oeis_a000959_R1_H2_R1_H4_R1
