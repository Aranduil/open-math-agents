import OMAReductions.R_oeis_a060464_R2_H1_R1_H1_R1

-- Reduction oeis-a060464.R2.H1.R1.H1.R1.H1.R1 of step oeis-a060464.R2.H1.R1.H1.R1.H1
-- Credit: @ErwinTxp

namespace OMA.R_oeis_a060464_R2_H1_R1_H1_R1_H1_R1

-- OEIS A060464, finite branch for the multiples of three from 75 through 222.
-- The 47 nontrivial small-table witnesses are from A.-S. Elsenhans and J. Jahnel,
-- https://wwwuser.gwdguser.de/~jjahnel/Arbeiten/threecubes_20070419.txt
-- The witness for 165 is the Booker--Sutherland solution recorded at
-- https://mathworld.wolfram.com/CubicNumber.html . Also, 216 is a cube.

set_option maxRecDepth 4096 in
private theorem known (n : ℕ) (lo : 74 < n) (hi : n ≤ 224) (hm : n % 3 = 0)
    (hne : n ≠ 114) : ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3 := by
  let rows : List (ℕ × ℤ × ℤ × ℤ) :=
    [(75, 435203083, 4381159, -435203231),
     (78, 53, 26, -55),
     (81, 3, 3, 3),
     (84, 41639611, -8241191, -41531726),
     (87, 4271, -1972, -4126),
     (90, 4, 3, -1),
     (93, 7, -5, -5),
     (96, 20, 14, -22),
     (99, 4, 3, 2),
     (102, 229, 118, -239),
     (105, 8, -4, -7),
     (108, 1345, -948, -1165),
     (111, 892, -296, -881),
     (117, 5, 0, -2),
     (120, 4, 4, -2),
     (123, 5, -1, -1),
     (126, 5, 1, 0),
     (129, 4, 4, 1),
     (132, 5, 2, -1),
     (135, 7, 2, -6),
     (138, 103, -77, -86),
     (141, 5, 2, 2),
     (144, 5, 3, -2),
     (147, 67, -50, -56),
     (150, 317, 260, -367),
     (153, 5, 3, 1),
     (156, 68844645625, 2232194323, -68845427846),
     (159, 119, 80, -130),
     (162, 5, 4, -3),
     (165, 383344975542639445, -385495523231271884, 98422560467622814),
     (168, 8, -1, -7),
     (171, 8, -5, -6),
     (174, 7, 7, -8),
     (177, 8, 2, -7),
     (180, 441721, 223403, -460002),
     (183, 16, 10, -17),
     (186, 5, 5, -4),
     (189, 5, 4, 0),
     (192, 4, 4, 4),
     (195, 5227922915, -2238006277, -5087472163),
     (198, 49, -19, -48),
     (201, 178, 73, -182),
     (204, 14, -7, -13),
     (207, 6, -1, -2),
     (210, 7, -2, -5),
     (213, 1646, -859, -1564),
     (216, 6, 0, 0),
     (219, 7, 1, -5),
     (222, 35, 20, -37)]
  have idx : rows.map Prod.fst = (List.range' 75 50 3).filter (fun m => m ≠ 114) := by
    decide +kernel
  have cert : rows.all (fun r =>
      decide ((r.1 : ℤ) = r.2.1 ^ 3 + r.2.2.1 ^ 3 + r.2.2.2 ^ 3)) = true := by
    decide +kernel
  have mem : n ∈ rows.map Prod.fst := by
    rw [idx]
    exact List.mem_filter.mpr
      ⟨List.mem_range'.mpr ⟨n / 3 - 25, by omega, by omega⟩, decide_eq_true hne⟩
  obtain ⟨⟨k,x,y,z⟩, hk, rfl⟩ := List.mem_map.mp mem
  exact ⟨x,y,z,of_decide_eq_true (List.all_eq_true.mp cert _ hk)⟩

-- Two-cube reconstruction. With d = x+y and t = x²-xy+y², the discriminant
-- 3(4t-d²) is (3(x-y))². For odd d its square root divided by three is odd.
def H1 : Prop :=
  ∀ d t : ℤ, Odd d → IsSquare (3 * (4 * t - d ^ 2)) →
    ∃ x y : ℤ, x + y = d ∧ x ^ 3 + y ^ 3 = d * t

-- Only the case 114 remains. A triple of the same parity cannot sum in
-- cubes to 114 (odd total or a multiple of 8), so one pair has odd sum.
def H2 : Prop :=
  ∃ d z t : ℤ, Odd d ∧ d * t + z ^ 3 = 114 ∧ IsSquare (3 * (4 * t - d ^ 2))

theorem main : H1 → H2 → OMA.R_oeis_a060464_R2_H1_R1_H1_R1.H1 := by
  intro lift h n lo hi hm
  by_cases hn : n = 114
  · subst n
    obtain ⟨d,z,t,ho,he,hs⟩ := h
    obtain ⟨x,y,_,hxy⟩ := lift d t ho hs
    exact ⟨x,y,z,by rw [hxy]; exact he.symm⟩
  · exact known n lo hi hm hn

end OMA.R_oeis_a060464_R2_H1_R1_H1_R1_H1_R1
