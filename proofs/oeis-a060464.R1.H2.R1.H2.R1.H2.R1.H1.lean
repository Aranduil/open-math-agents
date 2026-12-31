import OMAReductions.R_oeis_a060464_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a060464.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a060464.R1.H2.R1.H2.R1.H2.R1
-- Credit: @damred

-- Source: https://wwwuser.gwdguser.de/~jjahnel/Arbeiten/Liste/threecubes_20070419.txt
-- Credit: Andreas-Stephan Elsenhans and Joerg Jahnel for small-index triples.
-- The remaining witnesses were found by searching cube differences and
-- factoring x^3+y^3. The kernel checks all 73 sums directly.
private def triples : List (ℤ × ℤ × ℤ) := [
  (-495, -629, 718),
  (-140, -956, 957),
  (-35, -42, 49),
  (-33, -35, 43),
  (-18, -32, 34),
  (-2, -15, 16),
  (27, 79, -80),
  (1908, 2326, -2693),
  (-14, -15, 19),
  (-8, -20, 21),
  (662325744409, 109962567936, -663334553003),
  (536774887, 506339860, -657680046),
  (-11, -26, 27),
  (-26, -26, 33),
  (-5, -17, 18),
  (-72, -77, 94),
  (-25254, -29225, 34501),
  (420, 877, -908),
  (143271714, 125723125, -170174279),
  (-260, -321, 370),
  (-38, -38, 48),
  (-47, -54, 64),
  (3190, 4431, -4925),
  (-8, -21, 22),
  (14667, 24073, -25766),
  (52, 94, -99),
  (-5, -18, 19),
  (12, 16, -17),
  (-12, -20, 22),
  (33, 52, -56),
  (-11, -27, 28),
  (-80, -413, 414),
  (-32, -51, 55),
  (37, 90, -92),
  (466, 537, -635),
  (-1272, -4070, 4111),
  (21, 52, -53),
  (-15, -26, 28),
  (4378488, 6456643, -7068089),
  (-2, -18, 19),
  (-17, -44, 45),
  (-14, -35, 36),
  (22, 39, -41),
  (-1124, -1344, 1567),
  (28, 58, -60),
  (20400, 73297, -73820),
  (6, 13, -11),
  (-24, -29, 34),
  (-23, -66, 67),
  (2482, 8437, -8508),
  (2118612, 2593591, -2998361),
  (-393, -656, 700),
  (-5, -20, 21),
  (-8, -23, 24),
  (-53, -81, 88),
  (36, 43, -50),
  (128871, 1764925, -1765154),
  (-371, -414, 496),
  (16, 21, -23),
  (63, 142, -146),
  (160, 216, -242),
  (25, 48, -50),
  (-147, -203, 226),
  (1044339, 1961674, -2055752),
  (14936610, 162971347, -163013159),
  (-2, -20, 21),
  (-5, -21, 22),
  (6437560, 8835228, -9852761),
  (-11, -29, 30),
  (-8, -24, 25),
  (-17, -45, 46),
  (195, 784, -788),
  (-2933, -9263, 9360)]

private def weight (t : ℤ × ℤ × ℤ) := t.1^3 + t.2.1^3 + t.2.2^3

set_option maxRecDepth 4096 in
private theorem values : triples.map weight =
    (List.range' 668 73 9).map (fun n : ℕ => (n : ℤ)) := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a060464_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi hn _ _ _
  have mem : n ∈ List.range' 668 73 9 :=
    List.mem_range'.mpr ⟨n / 9 - 74, by omega, by omega⟩
  have hm : (n : ℤ) ∈ triples.map weight := by
    rw [values]
    exact List.mem_map.mpr ⟨n, mem, rfl⟩
  obtain ⟨⟨x,y,z⟩, _, h⟩ := List.mem_map.mp hm
  exact ⟨x,y,z,h.symm⟩
