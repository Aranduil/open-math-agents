import OMAReductions.R_oeis_a269304_R3_H2_R1_H2_R1

-- Step oeis-a269304.R3.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: @MMexicann for the statement of Cody M. Haderlie's conjecture.
-- Source: https://oeis.org/A269304
-- Credit: @LautaroPetaccio for the reduction to two classes of adjacent pairs.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/200620
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9fb39184377cb965ebcd994328997300e0fda351/reductions/oeis-a269304.R3.lean
-- Credit: @haroun-wq for the split by divisibility by three.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/347394
-- Credit: @walterreade for the finite interval.
-- Source: https://lefttosolve.com/r/131880
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9fb39184377cb965ebcd994328997300e0fda351/reductions/oeis-a269304.R3.H2.R1.H2.R1.lean
-- GPT-6 computed the meeting times and wrote this Lean certificate.

open OMA.S_oeis_a269304

namespace AdjacentPaths

-- Each pair gives the iteration counts for m and m+1. The two columns of
-- starting values are m = 12*k+10 and m = 12*k+14 for 0 ≤ k < 25.
private def lengths : List (ℕ × ℕ) :=
  [(1, 1), (2, 1), (1, 1), (4, 1), (3, 2),
   (2, 1), (1, 1), (1, 2), (1, 1), (3, 1),
   (2, 5), (3, 1), (1, 1), (2, 1), (6, 4),
   (2, 3), (1, 1), (1, 2), (2, 3), (2, 6),
   (1, 2), (7, 1), (7, 4), (7, 2), (1, 2),
   (3, 4), (1, 1), (1, 1), (1, 1), (2, 2),
   (3, 3), (5, 1), (2, 1), (9, 11), (11, 8),
   (8, 11), (1, 1), (6, 11), (11, 6), (10, 4),
   (1, 6), (4, 1), (1, 1), (4, 4), (5, 2),
   (5, 3), (1, 3), (1, 2), (3, 1), (3, 3)]

private def start (k : ℕ) := 12 * (k / 2) + 10 + 4 * (k % 2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem meeting : ∀ k : Fin 50,
    let m := start k.val
    let ij := lengths.getD k.val (0,0)
    (step^[ij.1]) m = (step^[ij.2]) (m+1) := by
  decide +kernel

theorem merge (m : ℕ) (lo : 4 ≤ m) (hi : m ≤ 304) (h4 : m % 4 = 2) (h3 : ¬ 3 ∣ m) :
    ∃ i j : ℕ, (step^[i]) m = (step^[j]) (m+1) := by
  have repr : ∃ k : Fin 50, start k.val = m := by
    have ha : m % 12 % 3 ≠ 0 := by
      rw [Nat.mod_mod_of_dvd m (by decide : 3 ∣ 12)]
      exact fun h => h3 (Nat.dvd_of_mod_eq_zero h)
    have hb : m % 12 % 4 = 2 := by
      rwa [Nat.mod_mod_of_dvd m (by decide : 4 ∣ 12)]
    have hc : m % 12 = 10 ∨ m % 12 = 2 := by omega
    rcases hc with h | h
    · refine ⟨⟨2 * (m / 12), by omega⟩, ?_⟩
      change start (2 * (m / 12)) = m
      unfold start
      omega
    · refine ⟨⟨2 * (m / 12 - 1) + 1, by omega⟩, ?_⟩
      change start (2 * (m / 12 - 1) + 1) = m
      unfold start
      omega
  obtain ⟨k,rfl⟩ := repr
  exact ⟨_, _, meeting k⟩

end AdjacentPaths

theorem OMA.solution : OMA.R_oeis_a269304_R3_H2_R1_H2_R1.H1 := by
  intro m lo hi h4 h3 _ _
  exact AdjacentPaths.merge m lo hi h4 h3
