-- corrects: oeis-a085264
import Mathlib

/-!
OEIS A085264. Greatest integers with a prescribed representation count.
Source: https://oeis.org/A085264
Credit: @dwilfand-sys

Wilson’s table begins at j = 0 and ends at j = 80. Count positive squares
and positive squarefree summands. No separate frequency claims are made.
-/

namespace OMA.S_oeis_a085264_c2

def representations (n : ℕ) : ℕ :=
  ((Finset.range (n.sqrt + 1)).filter
    (fun k => 0 < k ∧ k ^ 2 < n ∧ Squarefree (n - k ^ 2))).card

def level (j : ℕ) : Set ℕ := {n | 0 < n ∧ representations n = j}

def lastTable : List ℕ := [
  13, 61, 85, 196, 225, 441, 621, 909, 1089, 1125, 1521, 2025,
  2700, 2200, 2925, 3969, 3825, 4500, 5625, 4869, 6084, 8100, 11025, 7425,
  9900, 9981, 10584, 11925, 12825, 14400, 13500, 14625, 18081, 18225, 17424, 20925,
  22500, 27225, 21825, 25425, 27000, 28224, 27900, 38025, 44100, 33300, 35721, 35325,
  39825, 37044, 39600, 40725, 44325, 55125, 50625, 53100, 52200, 54000, 60300, 65025,
  63900, 60025, 63504, 64125, 74529, 81225, 77400, 99225, 88200, 76500, 79200, 87525,
  90000, 108900, 88425, 91800, 95400, 96300, 100125, 107325, 132300]

theorem main :
    ∀ i : Fin lastTable.length, IsGreatest (level i.val) (lastTable.get i) := by
  sorry

end OMA.S_oeis_a085264_c2
