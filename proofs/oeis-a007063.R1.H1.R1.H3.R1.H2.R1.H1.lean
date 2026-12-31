import OMAReductions.R_oeis_a007063_R1_H1_R1_H3_R1_H2_R1

-- Credit: @vavo

private def walk : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | n+1, y, v => walk n (y+1)
      (if v = 0 ∨ v = y then 0 else if v < y then 2*(y-v) else 2*(v-y)-1)

private def check (i : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], y, v => decide (v = y)
  | w :: ws, y, v => decide (walk 200 y v = w) && check i ws (y+200) w

private theorem sound (i : ℕ) (f : ℕ → ℕ)
    (hf : ∀ t, f (t+1) = if f t = 0 ∨ f t = i+t then 0
      else if f t < i+t then 2*(i+t-f t) else 2*(f t-(i+t))-1)
    (ws : List ℕ) (t : ℕ) (h : check i ws (i+t) (f t) = true) :
    ∃ j, f j = i+j := by
  have run (n t : ℕ) : walk n (i+t) (f t) = f (t+n) := by
    induction n generalizing t with
    | zero => rfl
    | succ n ih =>
      rw [walk, ← hf, Nat.add_assoc, ih, show t+1+n=t+(n+1) by omega]
  induction ws generalizing t with
  | nil => exact ⟨t, of_decide_eq_true h⟩
  | cons w ws ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, run] at h
    exact ih (t+200) (by rw [h.1, ← Nat.add_assoc]; exact h.2)

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a007063_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro i hlo hhi hodd f _ h3 hf
  have start (n : ℕ) (ws : List ℕ)
      (h : check i ws (i+(3+n)) (walk n (i+3) (2*i-39)) = true) :
      ∃ j, f j = i+j := by
    have run (n t : ℕ) : walk n (i+t) (f t) = f (t+n) := by
      induction n generalizing t with
      | zero => rfl
      | succ n ih =>
        rw [walk, ← hf, Nat.add_assoc, ih, show t+1+n=t+(n+1) by omega]
    rw [← h3, run] at h
    exact sound i f hf ws _ h
  obtain ⟨k, hk⟩ := hodd
  have hl : 12 ≤ k := by omega
  have hu : k ≤ 22 := by omega
  subst i
  interval_cases k
  · exact start 27 [] (by decide +kernel)
  · exact start 20 [492, 198, 1245, 558, 688, 552, 1954, 1507, 347, 3612, 4170, 1107, 4352, 3487, 2365, 5367, 4266, 6418, 6815, 5544, 7212, 5897, 5956, 8650, 6758, 9216, 9273, 9732, 153, 7748, 9653, 8591, 9176, 119, 11749, 405, 8820, 12848, 4430, 2756, 2233, 4912, 6075, 11698, 11835, 3431, 9419, 16353, 11866, 18319, 14587, 1235, 15464, 13406, 395, 12224, 3482, 15406, 20525, 13324, 20348, 14214, 23974, 25630, 4573, 1121, 24454, 1112, 18823, 20021, 3083, 8372, 27882, 8488, 14612, 19277, 22973, 21943, 17383, 29672, 24580, 21058, 16650] (by decide +kernel)
  · exact start 14 [] (by decide +kernel)
  · exact start 169 [439, 529, 1571, 1658, 1766, 1622, 2682, 122, 3394, 3832, 2343, 3303, 437, 5890, 3944, 1735, 3174, 4669, 4062, 4258, 2101, 7611, 2346, 8950, 982, 4458, 9637, 6934, 689, 11526, 10756, 11200, 2015, 3490, 481, 8093, 2157, 3254, 6634, 10171, 13302, 14236, 5437, 2628, 16738, 889, 6516, 7301, 12119, 20287, 2845, 2030, 12952, 11872, 17685, 16006, 3435, 6666, 7886, 9337, 1383, 3407, 20714, 14530, 17247, 8666, 24170, 15355, 18002, 6367, 24850, 7240, 13172, 6774, 17886, 22731, 14342, 15803] (by decide +kernel)
  · exact start 2 [] (by decide +kernel)
  · exact start 57 [] (by decide +kernel)
  · exact start 79 [74, 927, 247, 1255, 1026, 2245, 2824, 131, 39, 832, 2319] (by decide +kernel)
  · exact start 172 [414] (by decide +kernel)
  · exact start 12 [] (by decide +kernel)
  · exact start 165 [] (by decide +kernel)
  · exact start 39 [345, 914, 1024, 1172, 381, 2539, 1193, 10, 2972, 47, 3478, 1025, 83, 4559, 668, 3303, 2027, 3052, 373, 7055, 6264, 1950, 3474, 1841, 989, 1412, 8156, 2546, 7558, 6998, 8880, 2570, 7151, 2380, 13261, 13099, 5735, 15311, 1307, 2400, 6651, 8487] (by decide +kernel)
