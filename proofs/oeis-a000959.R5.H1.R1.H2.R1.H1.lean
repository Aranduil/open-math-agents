import OMAReductions.R_oeis_a000959_R5_H1_R1_H2_R1

-- Step oeis-a000959.R5.H1.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: @Dugongue (statement), @joe-salamy-2 (R5)
-- Source: https://oeis.org/A000959
-- Credit: @kumoricc1222 (R5.H1.R1, finite sieve and row lemmas adapted from col1_lt_200)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1c1e049e02f088dd6de29e8b7737f5d219c19046/reductions/oeis-a000959.R5.H1.R1.lean
-- Credit: @walterreade (parent reduction)
-- Source: https://lefttosolve.com/r/149480
-- Credit: GPT-6 (truncated diagonal sum, Lean adaptation and verification)

open OMA.S_oeis_a000959
open OMA.R_oeis_a000959_R5_H1_R1

-- The first 35 nonnegative summands already bound each right-edge term up to 2.
-- All remaining summands are nonnegative absolute differences.
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 200000 in
theorem OMA.solution : OMA.R_oeis_a000959_R5_H1_R1_H2_R1.H1 := by
  intro i hi hi'
  let dropLoop : ℕ → List ℕ → ℕ → List ℕ := fun d =>
    List.rec (fun _ => []) (fun x _ rec c =>
      match c with
      | 0 => rec d
      | c' + 1 => x :: rec c')
  have hdrop : ∀ (d : ℕ), 0 < d → ∀ (xs : List ℕ) (c : ℕ), c ≤ d → ∀ (idx : ℕ),
      (dropLoop d xs c)[idx]? = xs[idx + (idx + (d - c)) / d]? := by
    intro d hd xs
    induction xs with
    | nil =>
      intro c _ idx
      simp [dropLoop]
    | cons x xs ih =>
      intro c hc idx
      cases c with
      | zero =>
        change (dropLoop d xs d)[idx]? = (x :: xs)[idx + (idx + (d - 0)) / d]?
        rw [ih d le_rfl idx, Nat.sub_self, Nat.add_zero, Nat.sub_zero]
        have heq : idx + (idx + d) / d = (idx + idx / d) + 1 := by
          rw [Nat.add_div_right _ hd]
          omega
        rw [heq]
        rfl
      | succ c =>
        change (x :: dropLoop d xs c)[idx]? = (x :: xs)[idx + (idx + (d - (c + 1))) / d]?
        cases idx with
        | zero =>
          have hdiv : (d - (c + 1)) / d = 0 := Nat.div_eq_of_lt (by omega)
          simp only [Nat.zero_add, hdiv, List.getElem?_cons_zero]
        | succ j =>
          simp only [List.getElem?_cons_succ]
          rw [ih c (by omega) j]
          have heq : j + 1 + (j + 1 + (d - (c + 1))) / d = (j + (j + (d - c)) / d) + 1 := by
            have h1 : j + 1 + (d - (c + 1)) = j + (d - c) := by omega
            rw [h1]
            omega
          rw [heq]
          rfl
  let stepSieve : ℕ → List ℕ → List ℕ := fun k xs =>
    match xs[k + 1]? with
    | some p => dropLoop (p - 1) xs (p - 1)
    | none => []
  let runSieve : List ℕ → ℕ → List ℕ := fun xs =>
    Nat.rec xs (fun k prev => stepSieve k prev)
  let initList : List ℕ := (List.range 1996).map (fun n => 2 * n + 1)
  have hsieve_ok : ∀ k (idx v : ℕ), (runSieve initList k)[idx]? = some v → s k idx = v := by
    intro k
    induction k with
    | zero =>
      intro idx v hv
      change ((List.range 1996).map (fun n => 2 * n + 1))[idx]? = some v at hv
      by_cases hlt : idx < 1996
      · rw [List.getElem?_map, List.getElem?_range hlt] at hv
        simp only [Option.map_some, Option.some.injEq] at hv
        simp [s, hv]
      · rw [List.getElem?_eq_none (by simp; omega)] at hv
        simp at hv
    | succ k ih =>
      intro idx v hv
      change (stepSieve k (runSieve initList k))[idx]? = some v at hv
      dsimp only [stepSieve] at hv
      cases hp : (runSieve initList k)[k + 1]? with
      | none =>
        rw [hp] at hv
        simp at hv
      | some p =>
        rw [hp] at hv
        have hsk : s k (k + 1) = p := ih (k + 1) p hp
        have hpos : 0 < p - 1 := by
          have := s_ge_two_mul k (k + 1)
          omega
        rw [hdrop (p - 1) hpos (runSieve initList k) (p - 1) le_rfl idx,
          Nat.sub_self, Nat.add_zero] at hv
        have hprev := ih (idx + idx / (p - 1)) v hv
        simp only [s, hsk]
        exact hprev
  let saved : List ℕ := [
    1, 3, 7, 9, 13, 15, 21, 25, 31, 33, 37, 43, 49, 51, 63, 67,
    69, 73, 75, 79, 87, 93, 99, 105, 111, 115, 127, 129, 133, 135, 141, 151,
    159, 163, 169, 171, 189, 193, 195, 201, 205, 211, 219, 223, 231, 235, 237, 241,
    259, 261, 267, 273, 283, 285, 289, 297, 303, 307, 319, 321, 327, 331, 339, 349,
    357, 361, 367, 385, 391, 393, 399, 409, 415, 421, 427, 429, 433, 451, 463, 475,
    477, 483, 487, 489, 495, 511, 517, 519, 529, 535, 537, 541, 553, 559, 577, 579,
    583, 591, 601, 613, 615, 619, 621, 631, 639, 643, 645, 651, 655, 673, 679, 685,
    693, 699, 717, 723, 727, 729, 735, 739, 741, 745, 769, 777, 781, 787, 801, 805,
    819, 823, 831, 841, 855, 867, 873, 883, 885, 895, 897, 903, 925, 927, 931, 933,
    937, 957, 961, 975, 979, 981, 991, 993, 997, 1009, 1011, 1021, 1023, 1029, 1039, 1041,
    1053, 1057, 1087, 1093, 1095, 1101, 1105, 1107, 1117, 1123, 1147, 1155, 1167, 1179, 1183, 1189,
    1197, 1201, 1203, 1209, 1219, 1231, 1233, 1245, 1249, 1251, 1261, 1263, 1275, 1281, 1285, 1291,
    1303, 1309, 1323, 1329, 1339, 1357, 1365, 1369, 1387, 1389, 1395, 1401, 1417, 1419, 1435, 1441,
    1455, 1459, 1471, 1473, 1485, 1491, 1495, 1497, 1501, 1503, 1519, 1533, 1543, 1545, 1563, 1567,
    1575, 1579, 1585, 1587, 1597, 1599, 1611, 1639, 1641, 1645, 1659, 1663, 1675, 1693, 1701, 1705,
    1711, 1723, 1731, 1737, 1749, 1765, 1767, 1771, 1773, 1777, 1797, 1801, 1809, 1819, 1827, 1831,
    1833, 1839, 1857, 1869, 1879, 1893, 1899, 1915, 1921, 1923, 1933, 1941, 1945, 1959, 1963, 1965,
    1977, 1983, 1987, 1995, 2001, 2019, 2023, 2031, 2053, 2059, 2065, 2067, 2079, 2083, 2085, 2095,
    2113, 2115, 2121, 2125, 2127, 2133, 2163, 2173, 2187, 2209, 2211, 2215, 2217, 2221, 2239, 2251,
    2253, 2257, 2271, 2277, 2281, 2283, 2301, 2311, 2317, 2323, 2335, 2343, 2355, 2365, 2379, 2395,
    2403, 2407, 2409, 2415, 2419, 2427, 2439, 2445, 2461, 2467, 2473, 2479, 2491, 2493, 2505, 2511,
    2523, 2527, 2545, 2557, 2563, 2571, 2575, 2587, 2589, 2593, 2599, 2607, 2625, 2635, 2647, 2649,
    2653, 2661, 2667, 2671, 2689, 2697, 2715, 2725, 2755, 2763, 2773, 2781, 2785, 2787, 2797, 2815,
    2817, 2821, 2823, 2827, 2835, 2841, 2845, 2851, 2877, 2887, 2899, 2901, 2905, 2913, 2923, 2943,
    2953, 2961, 2971, 2973, 2977, 2983, 3003, 3007, 3027, 3031, 3037, 3039, 3049, 3055, 3073, 3075,
    3091, 3097, 3099, 3109, 3111, 3121, 3123, 3133, 3153, 3163, 3171, 3175, 3183, 3187, 3199, 3213,
    3223, 3229, 3235, 3243, 3259, 3261, 3289, 3297, 3301, 3307, 3313, 3325, 3339, 3351, 3355, 3363,
    3381, 3403, 3405, 3409, 3411, 3427, 3433, 3439, 3451, 3453, 3465, 3477, 3481, 3487, 3489, 3495,
    3499, 3507, 3559, 3565, 3571, 3579, 3595, 3597, 3603, 3607, 3613, 3621, 3625, 3633, 3655, 3661,
    3663, 3669, 3675, 3685, 3687, 3697, 3709, 3717, 3721, 3727, 3747, 3753, 3763, 3771, 3781, 3789,
    3793, 3795, 3811, 3843, 3847, 3849, 3865, 3873, 3879, 3889, 3891, 3897, 3909, 3915, 3931, 3943,
    3951, 3955, 3969, 3975, 3981, 3991
  ]
  have htake : (runSieve initList 84).take 502 = saved := by
    dsimp only [runSieve, stepSieve, dropLoop, initList, saved]
    decide +kernel
  have hsaved_85 : saved[85]? = some 511 := by dsimp only [saved]; decide
  have h85_eq : (runSieve initList 84)[85]? = some 511 := by
    have h1 : ((runSieve initList 84).take 502)[85]? = (runSieve initList 84)[85]? :=
      List.getElem?_take_of_lt (by decide)
    rw [← h1, htake, hsaved_85]
  have hs84_85 : s 84 (84 + 1) = 511 := hsieve_ok 84 85 511 h85_eq
  have hlucky_eq : ∀ (n v : ℕ), saved[n]? = some v → lucky n = v := by
    intro n v hv
    have hn : n < 502 := by
      have : n < saved.length := by
        by_contra! hge
        rw [List.getElem?_eq_none hge] at hv
        simp at hv
      omega
    have hget : (runSieve initList 84)[n]? = some v := by
      have h1 : ((runSieve initList 84).take 502)[n]? = (runSieve initList 84)[n]? :=
        List.getElem?_take_of_lt hn
      rw [← h1, htake, hv]
    have hs := hsieve_ok 84 n v hget
    rw [lucky_eq_s_of_lt 84 n (by omega), hs]
  let bList : List ℤ := (2 : ℤ) :: (3 : ℤ) :: (5 : ℤ) :: (saved.drop 3).map Int.ofNat
  have hbList_len : bList.length = 502 := by dsimp only [bList, saved]; decide
  have hbList_ok : ∀ (n : ℕ) (v : ℤ), bList[n]? = some v → b 2 n = v := by
    intro n v hv
    cases n with
    | zero =>
      simp only [bList, List.getElem?_cons_zero, Option.some.injEq] at hv
      subst hv; simp [b]
    | succ n =>
      cases n with
      | zero =>
        simp only [bList, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv
        subst hv
        have h1 : lucky 1 = 3 := hlucky_eq 1 3 (by dsimp only [saved]; decide)
        simp [b, h1]
      | succ n =>
        cases n with
        | zero =>
          simp only [bList, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv
          subst hv; simp [b]
        | succ n =>
          simp only [bList, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_drop,
            Option.map_eq_some_iff] at hv
          obtain ⟨u, hu, rfl⟩ := hv
          have hl := hlucky_eq (3 + n) u hu
          have hne1 : 3 + n ≠ 0 := by omega
          have hne2 : 3 + n ≠ 2 := by omega
          have hidx : n + 1 + 1 + 1 = 3 + n := by omega
          simp only [b, hidx, if_neg hne1, if_neg hne2, hl]
          rfl
  let drow : List ℤ → List ℤ := fun l => l.zipWith (fun x y => |y - x|) l.tail
  let rowIt : ℕ → List ℤ := Nat.rec bList (fun _ prev => drow prev)
  have hdrow_len : ∀ l : List ℤ, (drow l).length = l.length - 1 := by
    intro l; simp [drow]
  have hrowIt_len : ∀ r, (rowIt r).length = 502 - r := by
    intro r
    induction r with
    | zero => exact hbList_len
    | succ r ih => change (drow (rowIt r)).length = _; rw [hdrow_len, ih]; omega
  have hrowIt_ok : ∀ r i, r + i ≤ 501 → (rowIt r)[i]? = some (gilbreath (b 2) r i) := by
    intro r
    induction r with
    | zero =>
      intro i hi
      have hlen : i < bList.length := by rw [hbList_len]; omega
      change bList[i]? = some (b 2 i)
      rw [List.getElem?_eq_getElem hlen]
      exact congrArg some (hbList_ok i _ (List.getElem?_eq_getElem hlen)).symm
    | succ r ih =>
      intro i hi
      change (drow (rowIt r))[i]? = some |gilbreath (b 2) r (i + 1) - gilbreath (b 2) r i|
      have hl := ih i (by omega)
      have hr := ih (i + 1) (by omega)
      simp only [drow, List.getElem?_zipWith, List.getElem?_tail, hl, hr]
  let budget : ℕ → ℕ → ℤ := fun a =>
    Nat.rec 0 (fun j v => v + (rowIt (1+j)).getD (a-j) 0)
  let counts : List ℕ := [
    0, 2, 1, 4, 0, 2, 1, 2, 1, 2, 0, 2, 1, 1, 0, 1, 0, 8, 1, 1, 0, 4, 1, 2, 1, 1, 0, 3, 0, 2, 4, 0,
    1, 3, 1, 2, 2, 1, 1, 1, 3, 1, 1, 3, 2, 0, 1, 0, 1, 5, 1, 2, 1, 1, 1, 0, 2, 8, 1, 1, 2, 1, 2, 1,
    0, 3, 1, 1, 4, 1, 0, 3, 1, 1, 2, 1, 9, 1, 2, 3, 1, 1, 0, 3, 1, 0, 3, 2, 0, 2, 1, 0, 2, 7, 1, 2,
    3, 0, 1, 0, 1, 5, 1, 0, 1, 3, 1, 1, 0, 7, 1, 1, 1, 3, 1, 2, 1, 2, 1, 1, 1, 0, 2, 1, 2, 2, 1, 3,
    1, 1, 1, 4, 0, 2, 1, 2, 1, 4, 1, 1, 1, 1, 3, 0, 1, 1, 1, 5, 1, 1, 0, 1, 2, 1, 1, 7, 1, 2, 1, 7,
    1, 1, 1, 1, 0, 5, 2, 0, 1, 0, 1, 2, 1, 1, 1, 10, 1, 1, 0, 1, 2, 1, 5, 1, 1, 1, 0, 1, 1, 5, 1, 2,
    1, 1, 0, 3, 1, 5, 0, 2, 1, 0, 3, 0, 2, 0, 2, 2, 1, 1, 1, 2, 1, 5, 1, 1, 1, 1, 1, 4, 0, 5, 1, 1,
    1, 1, 5, 1, 1, 1, 2, 3, 2, 0, 1, 0, 4, 1, 1, 3, 0, 2, 1, 1, 1, 0, 2, 1, 2, 35, 1, 1, 1, 4, 0, 2,
    1, 1, 1, 1, 2, 8, 1, 0, 2, 1, 3, 0, 2, 1, 1, 1, 1, 8, 1, 2, 1, 1, 1, 1, 0, 12, 2, 1, 0, 3, 1, 1,
    2, 0, 2, 2, 1, 4, 1, 1, 1, 5, 1, 1, 3
  ]
  let count (a : ℕ) := counts.getD (a - 199) 0 % 36
  have slice199 : ∀ a ∈ List.range' 199 47,
      (rowIt 1).getD (a + 1) 0 ≤ 2 + budget a (count a) := by
    dsimp only [budget, rowIt, drow, bList, saved, count, counts]
    decide +kernel
  have slice246 : ∀ a ∈ List.range' 246 54,
      (rowIt 1).getD (a + 1) 0 ≤ 2 + budget a (count a) := by
    dsimp only [budget, rowIt, drow, bList, saved, count, counts]
    decide +kernel
  have slice300 : ∀ a ∈ List.range' 300 48,
      (rowIt 1).getD (a + 1) 0 ≤ 2 + budget a (count a) := by
    dsimp only [budget, rowIt, drow, bList, saved, count, counts]
    decide +kernel
  have slice348 : ∀ a ∈ List.range' 348 40,
      (rowIt 1).getD (a + 1) 0 ≤ 2 + budget a (count a) := by
    dsimp only [budget, rowIt, drow, bList, saved, count, counts]
    decide +kernel
  have slice388 : ∀ a ∈ List.range' 388 54,
      (rowIt 1).getD (a + 1) 0 ≤ 2 + budget a (count a) := by
    dsimp only [budget, rowIt, drow, bList, saved, count, counts]
    decide +kernel
  have slice442 : ∀ a ∈ List.range' 442 7,
      (rowIt 1).getD (a + 1) 0 ≤ 2 + budget a (count a) := by
    dsimp only [budget, rowIt, drow, bList, saved, count, counts]
    decide +kernel
  have slice449 : ∀ a ∈ List.range' 449 31,
      (rowIt 1).getD (a + 1) 0 ≤ 2 + budget a (count a) := by
    dsimp only [budget, rowIt, drow, bList, saved, count, counts]
    decide +kernel
  have slice480 : ∀ a ∈ List.range' 480 20,
      (rowIt 1).getD (a + 1) 0 ≤ 2 + budget a (count a) := by
    dsimp only [budget, rowIt, drow, bList, saved, count, counts]
    decide +kernel
  have bound : (rowIt 1).getD (i + 1) 0 ≤ 2 + budget i (count i) := by
    by_cases h246 : i < 246
    · exact slice199 i (List.mem_range'_1.mpr (by omega))
    by_cases h300 : i < 300
    · exact slice246 i (List.mem_range'_1.mpr (by omega))
    by_cases h348 : i < 348
    · exact slice300 i (List.mem_range'_1.mpr (by omega))
    by_cases h388 : i < 388
    · exact slice348 i (List.mem_range'_1.mpr (by omega))
    by_cases h442 : i < 442
    · exact slice388 i (List.mem_range'_1.mpr (by omega))
    by_cases h449 : i < 449
    · exact slice442 i (List.mem_range'_1.mpr (by omega))
    by_cases h480 : i < 480
    · exact slice449 i (List.mem_range'_1.mpr (by omega))
    exact slice480 i (List.mem_range'_1.mpr (by omega))
  have right := hrowIt_ok 1 (i+1) (by omega)
  rw [List.getD_eq_getElem?_getD, right, Option.getD_some] at bound
  have eq_sum : ∀ r, r ≤ i → budget i r = ∑ j ∈ Finset.range r, gilbreath (b 2) (1+j) (i-j) := by
    intro r
    induction r with
    | zero => intro _; simp [budget]
    | succ r ih =>
      intro hr
      change budget i r + (rowIt (1+r)).getD (i-r) 0 = _
      rw [ih (by omega), Finset.sum_range_succ, List.getD_eq_getElem?_getD,
        hrowIt_ok (1+r) (i-r) (by omega), Option.getD_some]
  have cut : count i ≤ i := le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 36))) (by omega : 36 ≤ i)
  rw [eq_sum (count i) cut] at bound
  refine bound.trans (add_le_add_right ?_ _)
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
  intro j _ _
  exact row_nonneg (1+j) (i-j) (by omega)
