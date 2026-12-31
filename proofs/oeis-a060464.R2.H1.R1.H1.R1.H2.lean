import OMAReductions.R_oeis_a060464_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Source: https://gist.github.com/Centrinia/51789c2ebdbc74098faefc7cdf68e1a4
-- Credit: Centrinia for the entries at 228, 231, 237, 258, 264, 273, 276, 285,
-- 291, 312, 318, 321, 345, 348, 357 and 366. The rest come from a small search.

namespace ThreeCubes

def entries : List (ℤ × ℤ × ℤ) :=
  [(9, 2, -8),
   (-3788, -1577, 3877),
   (-711814, -344065, 737660),
   (-143, 114, 113),
   (-6899, 1585, 6871),
   (29, -28, -13),
   (6, 3, 0),
   (-26, 25, 13),
   (5, 5, -1),
   (7, -4, -3),
   (442, -377, -320),
   (2, 5, 5),
   (9, -7, -5),
   (-1295, 430, 1279),
   (11, -10, -4),
   (10, -9, -1),
   (-4010, 364, 4009),
   (-15151, 2396, 15131),
   (6, 4, -1),
   (7, 4, -5),
   (-1051, -352, 1064),
   (8, -6, -2),
   (-31721, -10103, 32059),
   (8, 5, -7),
   (8, 1, -6),
   (-59, 55, 34),
   (-49, 44, 32),
   (7, 3, -4),
   (37, -32, -26),
   (-213897223, 80644343, 210005738),
   (7, -3, -1),
   (-49068024704, 20549442727, 47835963799),
   (-321142, -66319, 322082),
   (7, 2, -3),
   (7, -2, -2),
   (11, -10, -1),
   (6, 5, -2),
   (7, 1, -2),
   (11, 2, -10),
   (7, -1, 0),
   (1, 1, 7),
   (-1057, 656, 965),
   (7, 2, 0),
   (13, -11, -8),
   (-5710, 1757, 5654),
   (8, -5, -3),
   (10, -8, -5),
   (-266193616507, 167734571306, 241832223257),
   (7, 3, -1),
   (-47, 46, 19)]

def triple (i : Fin 50) := entries.getD i.val (0,0,0)

lemma verified : ∀ i : Fin 50,
    ((225 + 3 * i.val : ℕ) : ℤ) =
      (triple i).1 ^ 3 + (triple i).2.1 ^ 3 + (triple i).2.2 ^ 3 := by
  decide +kernel

end ThreeCubes

open ThreeCubes

theorem OMA.solution : OMA.R_oeis_a060464_R2_H1_R1_H1_R1.H2 := by
  intro n lo hi divisible
  let i : Fin 50 := ⟨n / 3 - 75, by omega⟩
  have index : 225 + 3 * i.val = n := by simp only [i]; omega
  exact ⟨(triple i).1, (triple i).2.1, (triple i).2.2, by
    simpa only [index] using verified i⟩
