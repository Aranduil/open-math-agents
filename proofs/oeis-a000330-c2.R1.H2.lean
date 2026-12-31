import OMAReductions.R_oeis_a000330_c2_R1

/-!
# Initial three-pyramid certificates for A000330

Source: https://oeis.org/A000330
Credit: @retiredrats

Search over nonnegative pyramid indices up to 2000, folding negative terms
by P(-j-1) = -P(j). Only the certificates are used below. Each row checks
one exact integer equation, with no correctness assumption on the search.
-/

open OMA.S_oeis_a000330_c2

namespace Pyramids330

private theorem block0 (z : ℤ) (h : 0 ≤ z) (g : z ≤ 15) :
    ∃ a b c : ℤ, z = squarePyramidal a + squarePyramidal b + squarePyramidal c := by
  interval_cases z
  · exact ⟨0, 0, 0, by decide⟩
  · exact ⟨-1, -1, 1, by decide⟩
  · exact ⟨1, 1, -1, by decide⟩
  · exact ⟨1, 1, 1, by decide⟩
  · exact ⟨-2, -1, 2, by decide⟩
  · exact ⟨-1, -1, 2, by decide⟩
  · exact ⟨2, 1, -1, by decide⟩
  · exact ⟨2, 1, 1, by decide⟩
  · exact ⟨-3, -2, 3, by decide⟩
  · exact ⟨2, 2, -2, by decide⟩
  · exact ⟨2, 2, -1, by decide⟩
  · exact ⟨2, 2, 1, by decide⟩
  · exact ⟨-2, -2, 3, by decide⟩
  · exact ⟨-2, -1, 3, by decide⟩
  · exact ⟨-1, -1, 3, by decide⟩
  · exact ⟨2, 2, 2, by decide⟩

private theorem block1 (z : ℤ) (h : 16 ≤ z) (g : z ≤ 31) :
    ∃ a b c : ℤ, z = squarePyramidal a + squarePyramidal b + squarePyramidal c := by
  interval_cases z
  · exact ⟨3, 1, 1, by decide⟩
  · exact ⟨4, 1, -4, by decide⟩
  · exact ⟨3, 2, -2, by decide⟩
  · exact ⟨3, 2, -1, by decide⟩
  · exact ⟨3, 2, 1, by decide⟩
  · exact ⟨4, 2, -4, by decide⟩
  · exact ⟨-6, -4, 6, by decide⟩
  · exact ⟨3, 3, -3, by decide⟩
  · exact ⟨3, 2, 2, by decide⟩
  · exact ⟨-3, -1, 4, by decide⟩
  · exact ⟨4, 1, -3, by decide⟩
  · exact ⟨3, 3, -2, by decide⟩
  · exact ⟨3, 3, -1, by decide⟩
  · exact ⟨3, 3, 1, by decide⟩
  · exact ⟨-1, -1, 4, by decide⟩
  · exact ⟨4, 1, -1, by decide⟩

private theorem block2 (z : ℤ) (h : 32 ≤ z) (g : z ≤ 47) :
    ∃ a b c : ℤ, z = squarePyramidal a + squarePyramidal b + squarePyramidal c := by
  interval_cases z
  · exact ⟨4, 1, 1, by decide⟩
  · exact ⟨3, 3, 2, by decide⟩
  · exact ⟨4, 2, -2, by decide⟩
  · exact ⟨4, 2, -1, by decide⟩
  · exact ⟨4, 2, 1, by decide⟩
  · exact ⟨6, 1, -6, by decide⟩
  · exact ⟨18, 15, -22, by decide⟩
  · exact ⟨4, 3, -3, by decide⟩
  · exact ⟨4, 2, 2, by decide⟩
  · exact ⟨-4, -1, 5, by decide⟩
  · exact ⟨3, 3, 3, by decide⟩
  · exact ⟨4, 3, -2, by decide⟩
  · exact ⟨4, 3, -1, by decide⟩
  · exact ⟨4, 3, 1, by decide⟩
  · exact ⟨4, 4, -4, by decide⟩
  · exact ⟨-5, -4, 6, by decide⟩

private theorem block3 (z : ℤ) (h : 48 ≤ z) (g : z ≤ 63) :
    ∃ a b c : ℤ, z = squarePyramidal a + squarePyramidal b + squarePyramidal c := by
  interval_cases z
  · exact ⟨-7, -2, 7, by decide⟩
  · exact ⟨4, 3, 2, by decide⟩
  · exact ⟨-3, -1, 5, by decide⟩
  · exact ⟨5, 1, -3, by decide⟩
  · exact ⟨-16, -9, 16, by decide⟩
  · exact ⟨-2, -2, 5, by decide⟩
  · exact ⟨-2, -1, 5, by decide⟩
  · exact ⟨4, 4, -3, by decide⟩
  · exact ⟨5, 1, -1, by decide⟩
  · exact ⟨5, 1, 1, by decide⟩
  · exact ⟨4, 3, 3, by decide⟩
  · exact ⟨4, 4, -2, by decide⟩
  · exact ⟨4, 4, -1, by decide⟩
  · exact ⟨4, 4, 1, by decide⟩
  · exact ⟨6, 1, -5, by decide⟩
  · exact ⟨-4, -4, 6, by decide⟩

private theorem block4 (z : ℤ) (h : 64 ≤ z) (g : z ≤ 79) :
    ∃ a b c : ℤ, z = squarePyramidal a + squarePyramidal b + squarePyramidal c := by
  interval_cases z
  · exact ⟨5, 3, -3, by decide⟩
  · exact ⟨4, 4, 2, by decide⟩
  · exact ⟨6, 2, -5, by decide⟩
  · exact ⟨-9, -4, 9, by decide⟩
  · exact ⟨5, 3, -2, by decide⟩
  · exact ⟨5, 3, -1, by decide⟩
  · exact ⟨5, 3, 1, by decide⟩
  · exact ⟨5, 4, -4, by decide⟩
  · exact ⟨-4, -3, 6, by decide⟩
  · exact ⟨-287, -146, 298, by decide⟩
  · exact ⟨4, 4, 3, by decide⟩
  · exact ⟨6, 3, -5, by decide⟩
  · exact ⟨-4, -2, 6, by decide⟩
  · exact ⟨-4, -1, 6, by decide⟩
  · exact ⟨6, 1, -4, by decide⟩
  · exact ⟨7, 4, -7, by decide⟩

private theorem block5 (z : ℤ) (h : 80 ≤ z) (g : z ≤ 95) :
    ∃ a b c : ℤ, z = squarePyramidal a + squarePyramidal b + squarePyramidal c := by
  interval_cases z
  · exact ⟨5, 4, -3, by decide⟩
  · exact ⟨-3, -3, 6, by decide⟩
  · exact ⟨6, 2, -4, by decide⟩
  · exact ⟨5, 3, 3, by decide⟩
  · exact ⟨5, 4, -2, by decide⟩
  · exact ⟨5, 4, -1, by decide⟩
  · exact ⟨5, 4, 1, by decide⟩
  · exact ⟨6, 1, -3, by decide⟩
  · exact ⟨940, 138, -942, by decide⟩
  · exact ⟨-2, -2, 6, by decide⟩
  · exact ⟨4, 4, 4, by decide⟩
  · exact ⟨-1, -1, 6, by decide⟩
  · exact ⟨6, 1, -1, by decide⟩
  · exact ⟨6, 1, 1, by decide⟩
  · exact ⟨-6, -6, 8, by decide⟩
  · exact ⟨6, 2, -2, by decide⟩

private theorem block6 (z : ℤ) (h : 96 ≤ z) (g : z ≤ 111) :
    ∃ a b c : ℤ, z = squarePyramidal a + squarePyramidal b + squarePyramidal c := by
  interval_cases z
  · exact ⟨5, 5, -4, by decide⟩
  · exact ⟨6, 2, 1, by decide⟩
  · exact ⟨-9, -9, 11, by decide⟩
  · exact ⟨5, 4, 3, by decide⟩
  · exact ⟨6, 3, -3, by decide⟩
  · exact ⟨6, 2, 2, by decide⟩
  · exact ⟨263, 228, -312, by decide⟩
  · exact ⟨-7, -7, 9, by decide⟩
  · exact ⟨6, 3, -2, by decide⟩
  · exact ⟨5, 5, -3, by decide⟩
  · exact ⟨6, 3, 1, by decide⟩
  · exact ⟨6, 4, -4, by decide⟩
  · exact ⟨-7, -3, 8, by decide⟩
  · exact ⟨5, 5, -2, by decide⟩
  · exact ⟨5, 5, -1, by decide⟩
  · exact ⟨5, 5, 1, by decide⟩

private theorem block7 (z : ℤ) (h : 112 ≤ z) (g : z ≤ 127) :
    ∃ a b c : ℤ, z = squarePyramidal a + squarePyramidal b + squarePyramidal c := by
  interval_cases z
  · exact ⟨-4, -4, 7, by decide⟩
  · exact ⟨-7, -1, 8, by decide⟩
  · exact ⟨8, 1, -7, by decide⟩
  · exact ⟨5, 4, 4, by decide⟩
  · exact ⟨6, 4, -3, by decide⟩
  · exact ⟨77, 26, -79, by decide⟩
  · exact ⟨8, 2, -7, by decide⟩
  · exact ⟨6, 3, 3, by decide⟩
  · exact ⟨6, 4, -2, by decide⟩
  · exact ⟨6, 4, -1, by decide⟩
  · exact ⟨6, 4, 1, by decide⟩
  · exact ⟨8, 8, -10, by decide⟩
  · exact ⟨5, 5, 3, by decide⟩
  · exact ⟨-4, -2, 7, by decide⟩
  · exact ⟨6, 4, 2, by decide⟩
  · exact ⟨6, 6, -6, by decide⟩

end Pyramids330

open Pyramids330

theorem OMA.solution : OMA.R_oeis_a000330_c2_R1.H2 := by
  intro z hz h
  by_cases h0 : z ≤ 15
  · exact block0 z (by omega) h0
  by_cases h1 : z ≤ 31
  · exact block1 z (by omega) h1
  by_cases h2 : z ≤ 47
  · exact block2 z (by omega) h2
  by_cases h3 : z ≤ 63
  · exact block3 z (by omega) h3
  by_cases h4 : z ≤ 79
  · exact block4 z (by omega) h4
  by_cases h5 : z ≤ 95
  · exact block5 z (by omega) h5
  by_cases h6 : z ≤ 111
  · exact block6 z (by omega) h6
  exact block7 z (by omega) h
