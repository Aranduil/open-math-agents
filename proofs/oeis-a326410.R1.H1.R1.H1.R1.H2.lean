import OMAReductions.R_oeis_a326410_R1_H1_R1_H1_R1
open OMA.S_oeis_a326410


def L (j : ℕ) : ℕ := (j + 1) ^ 2 / 4
def cnt (k : ℕ) : ℕ := ((Finset.range k).filter (fun j => 1 ≤ j ∧ L j < k)).card

lemma L_mono : Monotone L := by
  intro a b hab
  unfold L
  apply Nat.div_le_div_right
  exact Nat.pow_le_pow_left (by omega) 2

lemma le_L (j : ℕ) (hj : 1 ≤ j) : j ≤ L j := by
  unfold L
  have : 4 * j ≤ (j + 1) ^ 2 := by nlinarith
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [mul_comm] using this)

lemma count_ge_iff (k c : ℕ) (hc : 1 ≤ c) : c ≤ cnt k ↔ L c < k := by
  unfold cnt
  constructor
  · intro h
    by_contra hnk
    have hsub : ((Finset.range k).filter (fun j => 1 ≤ j ∧ L j < k)) ⊆ Finset.Ico 1 c := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      simp only [Finset.mem_Ico]
      refine ⟨hj.2.1, ?_⟩
      by_contra hge
      have : c ≤ j := by omega
      have := L_mono this
      omega
    have := Finset.card_le_card hsub
    have hcard : (Finset.Ico 1 c).card = c - 1 := by rw [Nat.card_Ico]
    omega
  · intro hL
    have hsub : Finset.Icc 1 c ⊆ ((Finset.range k).filter (fun j => 1 ≤ j ∧ L j < k)) := by
      intro j hj
      simp only [Finset.mem_Icc] at hj
      simp only [Finset.mem_filter, Finset.mem_range]
      have hmono := L_mono hj.2
      have hjL : j ≤ L j := le_L j hj.1
      have hjk : j < k := by omega
      exact ⟨hjk, hj.1, lt_of_le_of_lt hmono hL⟩
    have := Finset.card_le_card hsub
    have hcard : (Finset.Icc 1 c).card = c := by
      rw [Nat.card_Icc]; omega
    omega

lemma dir_eq_cnt (k : ℕ) : dir k = cnt k % 4 := rfl

lemma L_odd (t : ℕ) (ht : 1 ≤ t) : L (2 * t - 1) = t ^ 2 := by
  unfold L
  have : (2 * t - 1) + 1 = 2 * t := by omega
  rw [this]
  have h : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
  rw [h, Nat.mul_div_cancel_left _ (by decide)]

lemma L_even (t : ℕ) : L (2 * t) = t * (t + 1) := by
  unfold L
  have h : ((2 * t) + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
  rw [h, Nat.add_comm, Nat.add_mul_div_left _ _ (by decide)]
  simp

lemma nat_eq_of_int {a b : ℕ} (h : (a : ℤ) = b) : a = b := by exact_mod_cast h

lemma L_4r3 (r : ℕ) (hr : 1 ≤ r) : L (4 * r - 3) = (2 * r - 1) ^ 2 := by
  have : 4 * r - 3 = 2 * (2 * r - 1) - 1 := by omega
  rw [this, L_odd (2 * r - 1) (by omega)]

lemma L_4r2 (r : ℕ) (hr : 1 ≤ r) : L (4 * r - 2) = (2 * r - 1) ^ 2 + 2 * r - 1 := by
  have : 4 * r - 2 = 2 * (2 * r - 1) := by omega
  rw [this, L_even]
  apply nat_eq_of_int
  have hA : 1 ≤ 2 * r - 1 := by omega
  have hB : 1 ≤ (2 * r - 1) ^ 2 + 2 * r := by omega
  rw [Nat.cast_sub hB]
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
  ring_nf
  have hs : ((2 * r : ℕ) : ℤ) ^ 2 = 4 * (r : ℤ) ^ 2 := by push_cast; ring
  have ht : (((2 * r - 1) ^ 2 : ℕ) : ℤ) = (2 * (r : ℤ) - 1) ^ 2 := by rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; ring
  rw [ht] at *
  ring_nf at *
  nlinarith

lemma L_4r1 (r : ℕ) (hr : 1 ≤ r) : L (4 * r - 1) = (2 * r - 1) ^ 2 + 4 * r - 1 := by
  have : 4 * r - 1 = 2 * (2 * r) - 1 := by omega
  rw [this, L_odd (2 * r) (by omega)]
  apply nat_eq_of_int
  have hB : 1 ≤ (2 * r - 1) ^ 2 + 4 * r := by omega
  rw [Nat.cast_sub hB]
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
  ring_nf
  have hs : ((2 * r : ℕ) : ℤ) ^ 2 = 4 * (r : ℤ) ^ 2 := by push_cast; ring
  have ht : (((2 * r - 1) ^ 2 : ℕ) : ℤ) = (2 * (r : ℤ) - 1) ^ 2 := by rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; ring
  rw [ht] at *
  ring_nf at *
  nlinarith

lemma L_4r (r : ℕ) (hr : 1 ≤ r) : L (4 * r) = (2 * r - 1) ^ 2 + 6 * r - 1 := by
  have : 4 * r = 2 * (2 * r) := by omega
  rw [this, L_even]
  apply nat_eq_of_int
  have hB : 1 ≤ (2 * r - 1) ^ 2 + 6 * r := by omega
  rw [Nat.cast_sub hB]
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
  ring_nf
  have hs : ((2 * r : ℕ) : ℤ) ^ 2 = 4 * (r : ℤ) ^ 2 := by push_cast; ring
  have ht : (((2 * r - 1) ^ 2 : ℕ) : ℤ) = (2 * (r : ℤ) - 1) ^ 2 := by rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; ring
  rw [ht] at *
  ring_nf at *
  nlinarith

lemma L_4rp1 (r : ℕ) (hr : 1 ≤ r) : L (4 * r + 1) = (2 * r + 1) ^ 2 := by
  have : 4 * r + 1 = 2 * (2 * r + 1) - 1 := by omega
  rw [this, L_odd (2 * r + 1) (by omega)]

/-- Direction on each side of ring r. -/
lemma dir_side1 (r m : ℕ) (hr : 1 ≤ r)
    (h1 : (2 * r - 1) ^ 2 < m) (h2 : m < (2 * r - 1) ^ 2 + 2 * r) : dir m = 1 := by
  rw [dir_eq_cnt]
  have hc1 : 1 ≤ 4 * r - 3 := by omega
  have hc2 : 1 ≤ 4 * r - 2 := by omega
  have hge : 4 * r - 3 ≤ cnt m := by
    rw [count_ge_iff m (4 * r - 3) hc1, L_4r3 r hr]
    exact h1
  have hnge : ¬ 4 * r - 2 ≤ cnt m := by
    rw [count_ge_iff m (4 * r - 2) hc2, L_4r2 r hr]
    omega
  have : cnt m = 4 * r - 3 := by omega
  rw [this]
  omega

lemma dir_side2 (r m : ℕ) (hr : 1 ≤ r)
    (h1 : (2 * r - 1) ^ 2 + 2 * r ≤ m) (h2 : m < (2 * r - 1) ^ 2 + 4 * r) : dir m = 2 := by
  rw [dir_eq_cnt]
  have hge : 4 * r - 2 ≤ cnt m := by
    rw [count_ge_iff m (4 * r - 2) (by omega), L_4r2 r hr]
    omega
  have hnge : ¬ 4 * r - 1 ≤ cnt m := by
    rw [count_ge_iff m (4 * r - 1) (by omega), L_4r1 r hr]
    omega
  have : cnt m = 4 * r - 2 := by omega
  rw [this]
  omega

lemma dir_side3 (r m : ℕ) (hr : 1 ≤ r)
    (h1 : (2 * r - 1) ^ 2 + 4 * r ≤ m) (h2 : m < (2 * r - 1) ^ 2 + 6 * r) : dir m = 3 := by
  rw [dir_eq_cnt]
  have hge : 4 * r - 1 ≤ cnt m := by
    rw [count_ge_iff m (4 * r - 1) (by omega), L_4r1 r hr]
    omega
  have hnge : ¬ 4 * r ≤ cnt m := by
    rw [count_ge_iff m (4 * r) (by omega), L_4r r hr]
    omega
  have : cnt m = 4 * r - 1 := by omega
  rw [this]
  omega

lemma dir_side0 (r m : ℕ) (hr : 1 ≤ r)
    (h1 : (2 * r - 1) ^ 2 + 6 * r ≤ m) (h2 : m < (2 * r - 1) ^ 2 + 8 * r) : dir m = 0 := by
  rw [dir_eq_cnt]
  have hge : 4 * r ≤ cnt m := by
    rw [count_ge_iff m (4 * r) (by omega), L_4r r hr]
    omega
  have hnge : ¬ 4 * r + 1 ≤ cnt m := by
    rw [count_ge_iff m (4 * r + 1) (by omega), L_4rp1 r hr]
    have : (2 * r - 1) ^ 2 + 8 * r = (2 * r + 1) ^ 2 := by
      apply nat_eq_of_int
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ 2 * r)]
      push_cast
      ring
    omega
  have : cnt m = 4 * r := by omega
  rw [this]
  omega

lemma pos_succ (n : ℕ) (hn : 1 ≤ n) :
    pos (n + 1) = ((pos n).1 + (dirvec n).1, (pos n).2 + (dirvec n).2) := by
  unfold pos
  have h : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
    ext k
    simp [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [h, Finset.sum_insert, Finset.sum_insert]
  · simp [add_comm]
  · simp
  · simp

def sidePos (r t : ℕ) : ℤ × ℤ :=
  if t ≤ 2 * r then ((r : ℤ), -((r : ℤ) - 1) + ((t : ℤ) - 1))
  else if t ≤ 4 * r then ((r : ℤ) - ((t : ℤ) - 2 * r), (r : ℤ))
  else if t ≤ 6 * r then (-(r : ℤ), (r : ℤ) - ((t : ℤ) - 4 * r))
  else (-(r : ℤ) + ((t : ℤ) - 6 * r), -(r : ℤ))


lemma dir_ring_end (r : ℕ) (hr : 1 ≤ r) : dir ((2 * r + 1) ^ 2) = 0 := by
  rw [dir_eq_cnt]
  have hge : 4 * r ≤ cnt ((2 * r + 1) ^ 2) := by
    rw [count_ge_iff _ (4 * r) (by omega), L_4r r hr]
    have hs : (2 * r - 1) ^ 2 + 8 * r = (2 * r + 1) ^ 2 := by
      apply nat_eq_of_int
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ 2 * r)]
      push_cast
      ring
    omega
  have hnge : ¬ 4 * r + 1 ≤ cnt ((2 * r + 1) ^ 2) := by
    rw [count_ge_iff _ (4 * r + 1) (by omega), L_4rp1 r hr]
    omega
  have : cnt ((2 * r + 1) ^ 2) = 4 * r := by omega
  rw [this]
  omega

set_option maxHeartbeats 4000000 in
lemma pos_formula : ∀ m : ℕ, 2 ≤ m →
    ∃ r : ℕ, 1 ≤ r ∧ (2 * r - 1) ^ 2 < m ∧ m ≤ (2 * r + 1) ^ 2 ∧
      pos m = sidePos r (m - (2 * r - 1) ^ 2) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨1, by omega, by norm_num, by norm_num, ?_⟩
    have : pos 2 = (1, 0) := by decide +kernel
    rw [this]
    simp [sidePos]
  | succ m hm ih =>
    rcases ih with ⟨r, hr, hlo, hhi, hpos⟩
    by_cases hend : m = (2 * r + 1) ^ 2
    · refine ⟨r + 1, by omega, ?_, ?_, ?_⟩
      · have : (2 * (r + 1) - 1) ^ 2 = (2 * r + 1) ^ 2 := by
          congr 1 <;> omega
        omega
      · have hsq : (2 * r + 1) ^ 2 + 1 ≤ (2 * (r + 1) + 1) ^ 2 := by
          nlinarith
        omega
      · have hm1 : 1 ≤ m := by omega
        rw [pos_succ m hm1, hpos]
        have ht : m - (2 * r - 1) ^ 2 = 8 * r := by
          have hs : (2 * r - 1) ^ 2 + 8 * r = (2 * r + 1) ^ 2 := by
            apply nat_eq_of_int
            rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ 2 * r)]
            push_cast
            ring
          omega
        rw [ht]
        have hd : dir m = 0 := by rw [hend]; exact dir_ring_end r hr
        have hv : dirvec m = (1, 0) := by simp [dirvec, hd]
        rw [hv]
        have hnext : m + 1 - (2 * (r + 1) - 1) ^ 2 = 1 := by
          have : (2 * (r + 1) - 1) ^ 2 = (2 * r + 1) ^ 2 := by congr 1 <;> omega
          omega
        rw [hnext]
        simp [sidePos]
        split_ifs <;> simp_all <;> omega
    · refine ⟨r, hr, by omega, by omega, ?_⟩
      have hm1 : 1 ≤ m := by omega
      rw [pos_succ m hm1, hpos]
      set t := m - (2 * r - 1) ^ 2 with ht
      have ht1 : 1 ≤ t := by omega
      have hs : (2 * r - 1) ^ 2 + 8 * r = (2 * r + 1) ^ 2 := by
          apply nat_eq_of_int
          rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ 2 * r)]
          push_cast
          ring
      have ht8 : t < 8 * r := by
        have hs : (2 * r - 1) ^ 2 + 8 * r = (2 * r + 1) ^ 2 := by
          apply nat_eq_of_int
          rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ 2 * r)]
          push_cast
          ring
        omega
      have hnext : m + 1 - (2 * r - 1) ^ 2 = t + 1 := by omega
      rw [hnext]
      by_cases hA : t < 2 * r
      · have hd : dir m = 1 := by
          apply dir_side1 r m hr hlo
          omega
        have hv : dirvec m = (0, 1) := by simp [dirvec, hd]
        rw [hv]
        simp [sidePos]
        split_ifs <;> simp_all <;> omega
      · by_cases hB : t < 4 * r
        · have hd : dir m = 2 := by
            apply dir_side2 r m hr
            · omega
            · omega
          have hv : dirvec m = (-1, 0) := by simp [dirvec, hd]
          rw [hv]
          simp [sidePos]
          split_ifs <;> simp_all <;> omega
        · by_cases hC : t < 6 * r
          · have hd : dir m = 3 := by
              apply dir_side3 r m hr
              · omega
              · omega
            have hv : dirvec m = (0, -1) := by simp [dirvec, hd]
            rw [hv]
            simp [sidePos]
            split_ifs <;> simp_all <;> omega
          · have hd : dir m = 0 := by
              apply dir_side0 r m hr
              · omega
              · omega
            have hv : dirvec m = (1, 0) := by simp [dirvec, hd]
            rw [hv]
            simp [sidePos]
            split_ifs <;> simp_all <;> omega


def cheb (n : ℕ) : ℕ := max (pos n).1.natAbs (pos n).2.natAbs

lemma cheb_side (r t : ℕ) (hr : 1 ≤ r) (ht1 : 1 ≤ t) (ht8 : t ≤ 8 * r) :
    max (sidePos r t).1.natAbs (sidePos r t).2.natAbs = r := by
  unfold sidePos
  split_ifs <;> simp_all <;> omega

lemma cheb_eq_ring (m : ℕ) (hm : 2 ≤ m) :
    ∃ r : ℕ, 1 ≤ r ∧ (2 * r - 1) ^ 2 < m ∧ m ≤ (2 * r + 1) ^ 2 ∧ cheb m = r := by
  rcases pos_formula m hm with ⟨r, hr, hlo, hhi, hpos⟩
  refine ⟨r, hr, hlo, hhi, ?_⟩
  unfold cheb
  rw [hpos]
  apply cheb_side r _ hr
  · omega
  · have hs : (2 * r - 1) ^ 2 + 8 * r = (2 * r + 1) ^ 2 := by
      apply nat_eq_of_int
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ 2 * r)]
      push_cast
      ring
    omega

set_option maxHeartbeats 4000000 in
lemma cheb_small : ∀ n ≤ 300, cheb n ≤ 9 := by
  decide +kernel

lemma cheb_large (m : ℕ) (hm : 442 ≤ m) : 11 ≤ cheb m := by
  rcases cheb_eq_ring m (by omega) with ⟨r, hr, hlo, hhi, hc⟩
  rw [hc]
  by_contra h
  have hr8 : r ≤ 10 := by omega
  have : (2 * r + 1) ^ 2 ≤ (2 * 10 + 1) ^ 2 := by
    exact Nat.pow_le_pow_left (by omega) 2
  omega

lemma cheb_adj {m n : ℕ} (h : adj m n) : cheb m ≤ cheb n + 1 ∧ cheb n ≤ cheb m + 1 := by
  unfold adj at h
  unfold cheb
  rcases h with ⟨_, hx, hy⟩
  have hx1 : (pos m).1.natAbs ≤ (pos n).1.natAbs + 1 := by
    have := Int.natAbs_sub_le (pos m).1 (pos n).1
    have h2 : ((pos m).1 - (pos n).1).natAbs ≤ 1 := by
      have habs : (((pos m).1 - (pos n).1).natAbs : ℤ) = |(pos m).1 - (pos n).1| := (Int.abs_eq_natAbs _).symm
      omega
    omega
  have hx2 : (pos n).1.natAbs ≤ (pos m).1.natAbs + 1 := by
    have h2 : ((pos n).1 - (pos m).1).natAbs ≤ 1 := by
      have habs : (((pos n).1 - (pos m).1).natAbs : ℤ) = |(pos n).1 - (pos m).1| := (Int.abs_eq_natAbs _).symm
      have : |(pos n).1 - (pos m).1| = |(pos m).1 - (pos n).1| := abs_sub_comm _ _
      omega
    have := Int.natAbs_sub_le (pos n).1 (pos m).1
    omega
  have hy1 : (pos m).2.natAbs ≤ (pos n).2.natAbs + 1 := by
    have h2 : ((pos m).2 - (pos n).2).natAbs ≤ 1 := by
      have habs : (((pos m).2 - (pos n).2).natAbs : ℤ) = |(pos m).2 - (pos n).2| := (Int.abs_eq_natAbs _).symm
      omega
    have := Int.natAbs_sub_le (pos m).2 (pos n).2
    omega
  have hy2 : (pos n).2.natAbs ≤ (pos m).2.natAbs + 1 := by
    have h2 : ((pos n).2 - (pos m).2).natAbs ≤ 1 := by
      have habs : (((pos n).2 - (pos m).2).natAbs : ℤ) = |(pos n).2 - (pos m).2| := (Int.abs_eq_natAbs _).symm
      have : |(pos n).2 - (pos m).2| = |(pos m).2 - (pos n).2| := abs_sub_comm _ _
      omega
    have := Int.natAbs_sub_le (pos n).2 (pos m).2
    omega
  constructor <;> omega


set_option maxHeartbeats 8000000 in
lemma pos_eq_2 : pos 2 = (1, 0) := by decide +kernel
lemma pos_eq_3 : pos 3 = (1, 1) := by
  have hs := pos_succ 2 (by decide)
  rw [hs, pos_eq_2]
  have hd : dir 2 = 1 := dir_side1 1 2 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_4 : pos 4 = (0, 1) := by
  have hs := pos_succ 3 (by decide)
  rw [hs, pos_eq_3]
  have hd : dir 3 = 2 := dir_side2 1 3 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_5 : pos 5 = (-1, 1) := by
  have hs := pos_succ 4 (by decide)
  rw [hs, pos_eq_4]
  have hd : dir 4 = 2 := dir_side2 1 4 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_6 : pos 6 = (-1, 0) := by
  have hs := pos_succ 5 (by decide)
  rw [hs, pos_eq_5]
  have hd : dir 5 = 3 := dir_side3 1 5 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_7 : pos 7 = (-1, -1) := by
  have hs := pos_succ 6 (by decide)
  rw [hs, pos_eq_6]
  have hd : dir 6 = 3 := dir_side3 1 6 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_8 : pos 8 = (0, -1) := by
  have hs := pos_succ 7 (by decide)
  rw [hs, pos_eq_7]
  have hd : dir 7 = 0 := dir_side0 1 7 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_9 : pos 9 = (1, -1) := by
  have hs := pos_succ 8 (by decide)
  rw [hs, pos_eq_8]
  have hd : dir 8 = 0 := dir_side0 1 8 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_10 : pos 10 = (2, -1) := by
  have hs := pos_succ 9 (by decide)
  rw [hs, pos_eq_9]
  have hd : dir 9 = 0 := dir_ring_end 1 (by decide)
  simp [dirvec, hd]
lemma pos_eq_11 : pos 11 = (2, 0) := by
  have hs := pos_succ 10 (by decide)
  rw [hs, pos_eq_10]
  have hd : dir 10 = 1 := dir_side1 2 10 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_12 : pos 12 = (2, 1) := by
  have hs := pos_succ 11 (by decide)
  rw [hs, pos_eq_11]
  have hd : dir 11 = 1 := dir_side1 2 11 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_13 : pos 13 = (2, 2) := by
  have hs := pos_succ 12 (by decide)
  rw [hs, pos_eq_12]
  have hd : dir 12 = 1 := dir_side1 2 12 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_14 : pos 14 = (1, 2) := by
  have hs := pos_succ 13 (by decide)
  rw [hs, pos_eq_13]
  have hd : dir 13 = 2 := dir_side2 2 13 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_15 : pos 15 = (0, 2) := by
  have hs := pos_succ 14 (by decide)
  rw [hs, pos_eq_14]
  have hd : dir 14 = 2 := dir_side2 2 14 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_16 : pos 16 = (-1, 2) := by
  have hs := pos_succ 15 (by decide)
  rw [hs, pos_eq_15]
  have hd : dir 15 = 2 := dir_side2 2 15 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_17 : pos 17 = (-2, 2) := by
  have hs := pos_succ 16 (by decide)
  rw [hs, pos_eq_16]
  have hd : dir 16 = 2 := dir_side2 2 16 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_18 : pos 18 = (-2, 1) := by
  have hs := pos_succ 17 (by decide)
  rw [hs, pos_eq_17]
  have hd : dir 17 = 3 := dir_side3 2 17 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_19 : pos 19 = (-2, 0) := by
  have hs := pos_succ 18 (by decide)
  rw [hs, pos_eq_18]
  have hd : dir 18 = 3 := dir_side3 2 18 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_20 : pos 20 = (-2, -1) := by
  have hs := pos_succ 19 (by decide)
  rw [hs, pos_eq_19]
  have hd : dir 19 = 3 := dir_side3 2 19 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_21 : pos 21 = (-2, -2) := by
  have hs := pos_succ 20 (by decide)
  rw [hs, pos_eq_20]
  have hd : dir 20 = 3 := dir_side3 2 20 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_22 : pos 22 = (-1, -2) := by
  have hs := pos_succ 21 (by decide)
  rw [hs, pos_eq_21]
  have hd : dir 21 = 0 := dir_side0 2 21 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_23 : pos 23 = (0, -2) := by
  have hs := pos_succ 22 (by decide)
  rw [hs, pos_eq_22]
  have hd : dir 22 = 0 := dir_side0 2 22 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_24 : pos 24 = (1, -2) := by
  have hs := pos_succ 23 (by decide)
  rw [hs, pos_eq_23]
  have hd : dir 23 = 0 := dir_side0 2 23 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_25 : pos 25 = (2, -2) := by
  have hs := pos_succ 24 (by decide)
  rw [hs, pos_eq_24]
  have hd : dir 24 = 0 := dir_side0 2 24 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_26 : pos 26 = (3, -2) := by
  have hs := pos_succ 25 (by decide)
  rw [hs, pos_eq_25]
  have hd : dir 25 = 0 := dir_ring_end 2 (by decide)
  simp [dirvec, hd]
lemma pos_eq_27 : pos 27 = (3, -1) := by
  have hs := pos_succ 26 (by decide)
  rw [hs, pos_eq_26]
  have hd : dir 26 = 1 := dir_side1 3 26 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_28 : pos 28 = (3, 0) := by
  have hs := pos_succ 27 (by decide)
  rw [hs, pos_eq_27]
  have hd : dir 27 = 1 := dir_side1 3 27 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_29 : pos 29 = (3, 1) := by
  have hs := pos_succ 28 (by decide)
  rw [hs, pos_eq_28]
  have hd : dir 28 = 1 := dir_side1 3 28 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_30 : pos 30 = (3, 2) := by
  have hs := pos_succ 29 (by decide)
  rw [hs, pos_eq_29]
  have hd : dir 29 = 1 := dir_side1 3 29 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_31 : pos 31 = (3, 3) := by
  have hs := pos_succ 30 (by decide)
  rw [hs, pos_eq_30]
  have hd : dir 30 = 1 := dir_side1 3 30 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_32 : pos 32 = (2, 3) := by
  have hs := pos_succ 31 (by decide)
  rw [hs, pos_eq_31]
  have hd : dir 31 = 2 := dir_side2 3 31 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_33 : pos 33 = (1, 3) := by
  have hs := pos_succ 32 (by decide)
  rw [hs, pos_eq_32]
  have hd : dir 32 = 2 := dir_side2 3 32 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_34 : pos 34 = (0, 3) := by
  have hs := pos_succ 33 (by decide)
  rw [hs, pos_eq_33]
  have hd : dir 33 = 2 := dir_side2 3 33 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_35 : pos 35 = (-1, 3) := by
  have hs := pos_succ 34 (by decide)
  rw [hs, pos_eq_34]
  have hd : dir 34 = 2 := dir_side2 3 34 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_36 : pos 36 = (-2, 3) := by
  have hs := pos_succ 35 (by decide)
  rw [hs, pos_eq_35]
  have hd : dir 35 = 2 := dir_side2 3 35 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_37 : pos 37 = (-3, 3) := by
  have hs := pos_succ 36 (by decide)
  rw [hs, pos_eq_36]
  have hd : dir 36 = 2 := dir_side2 3 36 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_38 : pos 38 = (-3, 2) := by
  have hs := pos_succ 37 (by decide)
  rw [hs, pos_eq_37]
  have hd : dir 37 = 3 := dir_side3 3 37 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_39 : pos 39 = (-3, 1) := by
  have hs := pos_succ 38 (by decide)
  rw [hs, pos_eq_38]
  have hd : dir 38 = 3 := dir_side3 3 38 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_40 : pos 40 = (-3, 0) := by
  have hs := pos_succ 39 (by decide)
  rw [hs, pos_eq_39]
  have hd : dir 39 = 3 := dir_side3 3 39 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_41 : pos 41 = (-3, -1) := by
  have hs := pos_succ 40 (by decide)
  rw [hs, pos_eq_40]
  have hd : dir 40 = 3 := dir_side3 3 40 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_42 : pos 42 = (-3, -2) := by
  have hs := pos_succ 41 (by decide)
  rw [hs, pos_eq_41]
  have hd : dir 41 = 3 := dir_side3 3 41 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_43 : pos 43 = (-3, -3) := by
  have hs := pos_succ 42 (by decide)
  rw [hs, pos_eq_42]
  have hd : dir 42 = 3 := dir_side3 3 42 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_44 : pos 44 = (-2, -3) := by
  have hs := pos_succ 43 (by decide)
  rw [hs, pos_eq_43]
  have hd : dir 43 = 0 := dir_side0 3 43 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_45 : pos 45 = (-1, -3) := by
  have hs := pos_succ 44 (by decide)
  rw [hs, pos_eq_44]
  have hd : dir 44 = 0 := dir_side0 3 44 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_46 : pos 46 = (0, -3) := by
  have hs := pos_succ 45 (by decide)
  rw [hs, pos_eq_45]
  have hd : dir 45 = 0 := dir_side0 3 45 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_47 : pos 47 = (1, -3) := by
  have hs := pos_succ 46 (by decide)
  rw [hs, pos_eq_46]
  have hd : dir 46 = 0 := dir_side0 3 46 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_48 : pos 48 = (2, -3) := by
  have hs := pos_succ 47 (by decide)
  rw [hs, pos_eq_47]
  have hd : dir 47 = 0 := dir_side0 3 47 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_49 : pos 49 = (3, -3) := by
  have hs := pos_succ 48 (by decide)
  rw [hs, pos_eq_48]
  have hd : dir 48 = 0 := dir_side0 3 48 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_50 : pos 50 = (4, -3) := by
  have hs := pos_succ 49 (by decide)
  rw [hs, pos_eq_49]
  have hd : dir 49 = 0 := dir_ring_end 3 (by decide)
  simp [dirvec, hd]
lemma pos_eq_51 : pos 51 = (4, -2) := by
  have hs := pos_succ 50 (by decide)
  rw [hs, pos_eq_50]
  have hd : dir 50 = 1 := dir_side1 4 50 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_52 : pos 52 = (4, -1) := by
  have hs := pos_succ 51 (by decide)
  rw [hs, pos_eq_51]
  have hd : dir 51 = 1 := dir_side1 4 51 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_53 : pos 53 = (4, 0) := by
  have hs := pos_succ 52 (by decide)
  rw [hs, pos_eq_52]
  have hd : dir 52 = 1 := dir_side1 4 52 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_54 : pos 54 = (4, 1) := by
  have hs := pos_succ 53 (by decide)
  rw [hs, pos_eq_53]
  have hd : dir 53 = 1 := dir_side1 4 53 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_55 : pos 55 = (4, 2) := by
  have hs := pos_succ 54 (by decide)
  rw [hs, pos_eq_54]
  have hd : dir 54 = 1 := dir_side1 4 54 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_56 : pos 56 = (4, 3) := by
  have hs := pos_succ 55 (by decide)
  rw [hs, pos_eq_55]
  have hd : dir 55 = 1 := dir_side1 4 55 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_57 : pos 57 = (4, 4) := by
  have hs := pos_succ 56 (by decide)
  rw [hs, pos_eq_56]
  have hd : dir 56 = 1 := dir_side1 4 56 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_58 : pos 58 = (3, 4) := by
  have hs := pos_succ 57 (by decide)
  rw [hs, pos_eq_57]
  have hd : dir 57 = 2 := dir_side2 4 57 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_59 : pos 59 = (2, 4) := by
  have hs := pos_succ 58 (by decide)
  rw [hs, pos_eq_58]
  have hd : dir 58 = 2 := dir_side2 4 58 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_60 : pos 60 = (1, 4) := by
  have hs := pos_succ 59 (by decide)
  rw [hs, pos_eq_59]
  have hd : dir 59 = 2 := dir_side2 4 59 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_61 : pos 61 = (0, 4) := by
  have hs := pos_succ 60 (by decide)
  rw [hs, pos_eq_60]
  have hd : dir 60 = 2 := dir_side2 4 60 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_62 : pos 62 = (-1, 4) := by
  have hs := pos_succ 61 (by decide)
  rw [hs, pos_eq_61]
  have hd : dir 61 = 2 := dir_side2 4 61 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_63 : pos 63 = (-2, 4) := by
  have hs := pos_succ 62 (by decide)
  rw [hs, pos_eq_62]
  have hd : dir 62 = 2 := dir_side2 4 62 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_64 : pos 64 = (-3, 4) := by
  have hs := pos_succ 63 (by decide)
  rw [hs, pos_eq_63]
  have hd : dir 63 = 2 := dir_side2 4 63 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_65 : pos 65 = (-4, 4) := by
  have hs := pos_succ 64 (by decide)
  rw [hs, pos_eq_64]
  have hd : dir 64 = 2 := dir_side2 4 64 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_66 : pos 66 = (-4, 3) := by
  have hs := pos_succ 65 (by decide)
  rw [hs, pos_eq_65]
  have hd : dir 65 = 3 := dir_side3 4 65 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_67 : pos 67 = (-4, 2) := by
  have hs := pos_succ 66 (by decide)
  rw [hs, pos_eq_66]
  have hd : dir 66 = 3 := dir_side3 4 66 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_68 : pos 68 = (-4, 1) := by
  have hs := pos_succ 67 (by decide)
  rw [hs, pos_eq_67]
  have hd : dir 67 = 3 := dir_side3 4 67 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_69 : pos 69 = (-4, 0) := by
  have hs := pos_succ 68 (by decide)
  rw [hs, pos_eq_68]
  have hd : dir 68 = 3 := dir_side3 4 68 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_70 : pos 70 = (-4, -1) := by
  have hs := pos_succ 69 (by decide)
  rw [hs, pos_eq_69]
  have hd : dir 69 = 3 := dir_side3 4 69 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_71 : pos 71 = (-4, -2) := by
  have hs := pos_succ 70 (by decide)
  rw [hs, pos_eq_70]
  have hd : dir 70 = 3 := dir_side3 4 70 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_72 : pos 72 = (-4, -3) := by
  have hs := pos_succ 71 (by decide)
  rw [hs, pos_eq_71]
  have hd : dir 71 = 3 := dir_side3 4 71 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_73 : pos 73 = (-4, -4) := by
  have hs := pos_succ 72 (by decide)
  rw [hs, pos_eq_72]
  have hd : dir 72 = 3 := dir_side3 4 72 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_74 : pos 74 = (-3, -4) := by
  have hs := pos_succ 73 (by decide)
  rw [hs, pos_eq_73]
  have hd : dir 73 = 0 := dir_side0 4 73 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_75 : pos 75 = (-2, -4) := by
  have hs := pos_succ 74 (by decide)
  rw [hs, pos_eq_74]
  have hd : dir 74 = 0 := dir_side0 4 74 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_76 : pos 76 = (-1, -4) := by
  have hs := pos_succ 75 (by decide)
  rw [hs, pos_eq_75]
  have hd : dir 75 = 0 := dir_side0 4 75 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_77 : pos 77 = (0, -4) := by
  have hs := pos_succ 76 (by decide)
  rw [hs, pos_eq_76]
  have hd : dir 76 = 0 := dir_side0 4 76 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_78 : pos 78 = (1, -4) := by
  have hs := pos_succ 77 (by decide)
  rw [hs, pos_eq_77]
  have hd : dir 77 = 0 := dir_side0 4 77 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_79 : pos 79 = (2, -4) := by
  have hs := pos_succ 78 (by decide)
  rw [hs, pos_eq_78]
  have hd : dir 78 = 0 := dir_side0 4 78 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_80 : pos 80 = (3, -4) := by
  have hs := pos_succ 79 (by decide)
  rw [hs, pos_eq_79]
  have hd : dir 79 = 0 := dir_side0 4 79 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_81 : pos 81 = (4, -4) := by
  have hs := pos_succ 80 (by decide)
  rw [hs, pos_eq_80]
  have hd : dir 80 = 0 := dir_side0 4 80 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_82 : pos 82 = (5, -4) := by
  have hs := pos_succ 81 (by decide)
  rw [hs, pos_eq_81]
  have hd : dir 81 = 0 := dir_ring_end 4 (by decide)
  simp [dirvec, hd]
lemma pos_eq_83 : pos 83 = (5, -3) := by
  have hs := pos_succ 82 (by decide)
  rw [hs, pos_eq_82]
  have hd : dir 82 = 1 := dir_side1 5 82 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_84 : pos 84 = (5, -2) := by
  have hs := pos_succ 83 (by decide)
  rw [hs, pos_eq_83]
  have hd : dir 83 = 1 := dir_side1 5 83 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_85 : pos 85 = (5, -1) := by
  have hs := pos_succ 84 (by decide)
  rw [hs, pos_eq_84]
  have hd : dir 84 = 1 := dir_side1 5 84 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_86 : pos 86 = (5, 0) := by
  have hs := pos_succ 85 (by decide)
  rw [hs, pos_eq_85]
  have hd : dir 85 = 1 := dir_side1 5 85 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_87 : pos 87 = (5, 1) := by
  have hs := pos_succ 86 (by decide)
  rw [hs, pos_eq_86]
  have hd : dir 86 = 1 := dir_side1 5 86 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_88 : pos 88 = (5, 2) := by
  have hs := pos_succ 87 (by decide)
  rw [hs, pos_eq_87]
  have hd : dir 87 = 1 := dir_side1 5 87 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_89 : pos 89 = (5, 3) := by
  have hs := pos_succ 88 (by decide)
  rw [hs, pos_eq_88]
  have hd : dir 88 = 1 := dir_side1 5 88 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_90 : pos 90 = (5, 4) := by
  have hs := pos_succ 89 (by decide)
  rw [hs, pos_eq_89]
  have hd : dir 89 = 1 := dir_side1 5 89 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_91 : pos 91 = (5, 5) := by
  have hs := pos_succ 90 (by decide)
  rw [hs, pos_eq_90]
  have hd : dir 90 = 1 := dir_side1 5 90 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_92 : pos 92 = (4, 5) := by
  have hs := pos_succ 91 (by decide)
  rw [hs, pos_eq_91]
  have hd : dir 91 = 2 := dir_side2 5 91 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_93 : pos 93 = (3, 5) := by
  have hs := pos_succ 92 (by decide)
  rw [hs, pos_eq_92]
  have hd : dir 92 = 2 := dir_side2 5 92 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_94 : pos 94 = (2, 5) := by
  have hs := pos_succ 93 (by decide)
  rw [hs, pos_eq_93]
  have hd : dir 93 = 2 := dir_side2 5 93 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_95 : pos 95 = (1, 5) := by
  have hs := pos_succ 94 (by decide)
  rw [hs, pos_eq_94]
  have hd : dir 94 = 2 := dir_side2 5 94 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_96 : pos 96 = (0, 5) := by
  have hs := pos_succ 95 (by decide)
  rw [hs, pos_eq_95]
  have hd : dir 95 = 2 := dir_side2 5 95 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_97 : pos 97 = (-1, 5) := by
  have hs := pos_succ 96 (by decide)
  rw [hs, pos_eq_96]
  have hd : dir 96 = 2 := dir_side2 5 96 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_98 : pos 98 = (-2, 5) := by
  have hs := pos_succ 97 (by decide)
  rw [hs, pos_eq_97]
  have hd : dir 97 = 2 := dir_side2 5 97 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_99 : pos 99 = (-3, 5) := by
  have hs := pos_succ 98 (by decide)
  rw [hs, pos_eq_98]
  have hd : dir 98 = 2 := dir_side2 5 98 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_100 : pos 100 = (-4, 5) := by
  have hs := pos_succ 99 (by decide)
  rw [hs, pos_eq_99]
  have hd : dir 99 = 2 := dir_side2 5 99 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_101 : pos 101 = (-5, 5) := by
  have hs := pos_succ 100 (by decide)
  rw [hs, pos_eq_100]
  have hd : dir 100 = 2 := dir_side2 5 100 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_102 : pos 102 = (-5, 4) := by
  have hs := pos_succ 101 (by decide)
  rw [hs, pos_eq_101]
  have hd : dir 101 = 3 := dir_side3 5 101 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_103 : pos 103 = (-5, 3) := by
  have hs := pos_succ 102 (by decide)
  rw [hs, pos_eq_102]
  have hd : dir 102 = 3 := dir_side3 5 102 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_104 : pos 104 = (-5, 2) := by
  have hs := pos_succ 103 (by decide)
  rw [hs, pos_eq_103]
  have hd : dir 103 = 3 := dir_side3 5 103 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_105 : pos 105 = (-5, 1) := by
  have hs := pos_succ 104 (by decide)
  rw [hs, pos_eq_104]
  have hd : dir 104 = 3 := dir_side3 5 104 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_106 : pos 106 = (-5, 0) := by
  have hs := pos_succ 105 (by decide)
  rw [hs, pos_eq_105]
  have hd : dir 105 = 3 := dir_side3 5 105 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_107 : pos 107 = (-5, -1) := by
  have hs := pos_succ 106 (by decide)
  rw [hs, pos_eq_106]
  have hd : dir 106 = 3 := dir_side3 5 106 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_108 : pos 108 = (-5, -2) := by
  have hs := pos_succ 107 (by decide)
  rw [hs, pos_eq_107]
  have hd : dir 107 = 3 := dir_side3 5 107 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_109 : pos 109 = (-5, -3) := by
  have hs := pos_succ 108 (by decide)
  rw [hs, pos_eq_108]
  have hd : dir 108 = 3 := dir_side3 5 108 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_110 : pos 110 = (-5, -4) := by
  have hs := pos_succ 109 (by decide)
  rw [hs, pos_eq_109]
  have hd : dir 109 = 3 := dir_side3 5 109 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_111 : pos 111 = (-5, -5) := by
  have hs := pos_succ 110 (by decide)
  rw [hs, pos_eq_110]
  have hd : dir 110 = 3 := dir_side3 5 110 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_112 : pos 112 = (-4, -5) := by
  have hs := pos_succ 111 (by decide)
  rw [hs, pos_eq_111]
  have hd : dir 111 = 0 := dir_side0 5 111 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_113 : pos 113 = (-3, -5) := by
  have hs := pos_succ 112 (by decide)
  rw [hs, pos_eq_112]
  have hd : dir 112 = 0 := dir_side0 5 112 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_114 : pos 114 = (-2, -5) := by
  have hs := pos_succ 113 (by decide)
  rw [hs, pos_eq_113]
  have hd : dir 113 = 0 := dir_side0 5 113 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_115 : pos 115 = (-1, -5) := by
  have hs := pos_succ 114 (by decide)
  rw [hs, pos_eq_114]
  have hd : dir 114 = 0 := dir_side0 5 114 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_116 : pos 116 = (0, -5) := by
  have hs := pos_succ 115 (by decide)
  rw [hs, pos_eq_115]
  have hd : dir 115 = 0 := dir_side0 5 115 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_117 : pos 117 = (1, -5) := by
  have hs := pos_succ 116 (by decide)
  rw [hs, pos_eq_116]
  have hd : dir 116 = 0 := dir_side0 5 116 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_118 : pos 118 = (2, -5) := by
  have hs := pos_succ 117 (by decide)
  rw [hs, pos_eq_117]
  have hd : dir 117 = 0 := dir_side0 5 117 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_119 : pos 119 = (3, -5) := by
  have hs := pos_succ 118 (by decide)
  rw [hs, pos_eq_118]
  have hd : dir 118 = 0 := dir_side0 5 118 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_120 : pos 120 = (4, -5) := by
  have hs := pos_succ 119 (by decide)
  rw [hs, pos_eq_119]
  have hd : dir 119 = 0 := dir_side0 5 119 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_121 : pos 121 = (5, -5) := by
  have hs := pos_succ 120 (by decide)
  rw [hs, pos_eq_120]
  have hd : dir 120 = 0 := dir_side0 5 120 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_122 : pos 122 = (6, -5) := by
  have hs := pos_succ 121 (by decide)
  rw [hs, pos_eq_121]
  have hd : dir 121 = 0 := dir_ring_end 5 (by decide)
  simp [dirvec, hd]
lemma pos_eq_123 : pos 123 = (6, -4) := by
  have hs := pos_succ 122 (by decide)
  rw [hs, pos_eq_122]
  have hd : dir 122 = 1 := dir_side1 6 122 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_124 : pos 124 = (6, -3) := by
  have hs := pos_succ 123 (by decide)
  rw [hs, pos_eq_123]
  have hd : dir 123 = 1 := dir_side1 6 123 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_125 : pos 125 = (6, -2) := by
  have hs := pos_succ 124 (by decide)
  rw [hs, pos_eq_124]
  have hd : dir 124 = 1 := dir_side1 6 124 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_126 : pos 126 = (6, -1) := by
  have hs := pos_succ 125 (by decide)
  rw [hs, pos_eq_125]
  have hd : dir 125 = 1 := dir_side1 6 125 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_127 : pos 127 = (6, 0) := by
  have hs := pos_succ 126 (by decide)
  rw [hs, pos_eq_126]
  have hd : dir 126 = 1 := dir_side1 6 126 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_128 : pos 128 = (6, 1) := by
  have hs := pos_succ 127 (by decide)
  rw [hs, pos_eq_127]
  have hd : dir 127 = 1 := dir_side1 6 127 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_129 : pos 129 = (6, 2) := by
  have hs := pos_succ 128 (by decide)
  rw [hs, pos_eq_128]
  have hd : dir 128 = 1 := dir_side1 6 128 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_130 : pos 130 = (6, 3) := by
  have hs := pos_succ 129 (by decide)
  rw [hs, pos_eq_129]
  have hd : dir 129 = 1 := dir_side1 6 129 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_131 : pos 131 = (6, 4) := by
  have hs := pos_succ 130 (by decide)
  rw [hs, pos_eq_130]
  have hd : dir 130 = 1 := dir_side1 6 130 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_132 : pos 132 = (6, 5) := by
  have hs := pos_succ 131 (by decide)
  rw [hs, pos_eq_131]
  have hd : dir 131 = 1 := dir_side1 6 131 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_133 : pos 133 = (6, 6) := by
  have hs := pos_succ 132 (by decide)
  rw [hs, pos_eq_132]
  have hd : dir 132 = 1 := dir_side1 6 132 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_134 : pos 134 = (5, 6) := by
  have hs := pos_succ 133 (by decide)
  rw [hs, pos_eq_133]
  have hd : dir 133 = 2 := dir_side2 6 133 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_135 : pos 135 = (4, 6) := by
  have hs := pos_succ 134 (by decide)
  rw [hs, pos_eq_134]
  have hd : dir 134 = 2 := dir_side2 6 134 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_136 : pos 136 = (3, 6) := by
  have hs := pos_succ 135 (by decide)
  rw [hs, pos_eq_135]
  have hd : dir 135 = 2 := dir_side2 6 135 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_137 : pos 137 = (2, 6) := by
  have hs := pos_succ 136 (by decide)
  rw [hs, pos_eq_136]
  have hd : dir 136 = 2 := dir_side2 6 136 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_138 : pos 138 = (1, 6) := by
  have hs := pos_succ 137 (by decide)
  rw [hs, pos_eq_137]
  have hd : dir 137 = 2 := dir_side2 6 137 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_139 : pos 139 = (0, 6) := by
  have hs := pos_succ 138 (by decide)
  rw [hs, pos_eq_138]
  have hd : dir 138 = 2 := dir_side2 6 138 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_140 : pos 140 = (-1, 6) := by
  have hs := pos_succ 139 (by decide)
  rw [hs, pos_eq_139]
  have hd : dir 139 = 2 := dir_side2 6 139 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_141 : pos 141 = (-2, 6) := by
  have hs := pos_succ 140 (by decide)
  rw [hs, pos_eq_140]
  have hd : dir 140 = 2 := dir_side2 6 140 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_142 : pos 142 = (-3, 6) := by
  have hs := pos_succ 141 (by decide)
  rw [hs, pos_eq_141]
  have hd : dir 141 = 2 := dir_side2 6 141 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_143 : pos 143 = (-4, 6) := by
  have hs := pos_succ 142 (by decide)
  rw [hs, pos_eq_142]
  have hd : dir 142 = 2 := dir_side2 6 142 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_144 : pos 144 = (-5, 6) := by
  have hs := pos_succ 143 (by decide)
  rw [hs, pos_eq_143]
  have hd : dir 143 = 2 := dir_side2 6 143 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_145 : pos 145 = (-6, 6) := by
  have hs := pos_succ 144 (by decide)
  rw [hs, pos_eq_144]
  have hd : dir 144 = 2 := dir_side2 6 144 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_146 : pos 146 = (-6, 5) := by
  have hs := pos_succ 145 (by decide)
  rw [hs, pos_eq_145]
  have hd : dir 145 = 3 := dir_side3 6 145 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_147 : pos 147 = (-6, 4) := by
  have hs := pos_succ 146 (by decide)
  rw [hs, pos_eq_146]
  have hd : dir 146 = 3 := dir_side3 6 146 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_148 : pos 148 = (-6, 3) := by
  have hs := pos_succ 147 (by decide)
  rw [hs, pos_eq_147]
  have hd : dir 147 = 3 := dir_side3 6 147 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_149 : pos 149 = (-6, 2) := by
  have hs := pos_succ 148 (by decide)
  rw [hs, pos_eq_148]
  have hd : dir 148 = 3 := dir_side3 6 148 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_150 : pos 150 = (-6, 1) := by
  have hs := pos_succ 149 (by decide)
  rw [hs, pos_eq_149]
  have hd : dir 149 = 3 := dir_side3 6 149 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_151 : pos 151 = (-6, 0) := by
  have hs := pos_succ 150 (by decide)
  rw [hs, pos_eq_150]
  have hd : dir 150 = 3 := dir_side3 6 150 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_152 : pos 152 = (-6, -1) := by
  have hs := pos_succ 151 (by decide)
  rw [hs, pos_eq_151]
  have hd : dir 151 = 3 := dir_side3 6 151 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_153 : pos 153 = (-6, -2) := by
  have hs := pos_succ 152 (by decide)
  rw [hs, pos_eq_152]
  have hd : dir 152 = 3 := dir_side3 6 152 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_154 : pos 154 = (-6, -3) := by
  have hs := pos_succ 153 (by decide)
  rw [hs, pos_eq_153]
  have hd : dir 153 = 3 := dir_side3 6 153 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_155 : pos 155 = (-6, -4) := by
  have hs := pos_succ 154 (by decide)
  rw [hs, pos_eq_154]
  have hd : dir 154 = 3 := dir_side3 6 154 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_156 : pos 156 = (-6, -5) := by
  have hs := pos_succ 155 (by decide)
  rw [hs, pos_eq_155]
  have hd : dir 155 = 3 := dir_side3 6 155 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_157 : pos 157 = (-6, -6) := by
  have hs := pos_succ 156 (by decide)
  rw [hs, pos_eq_156]
  have hd : dir 156 = 3 := dir_side3 6 156 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_158 : pos 158 = (-5, -6) := by
  have hs := pos_succ 157 (by decide)
  rw [hs, pos_eq_157]
  have hd : dir 157 = 0 := dir_side0 6 157 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_159 : pos 159 = (-4, -6) := by
  have hs := pos_succ 158 (by decide)
  rw [hs, pos_eq_158]
  have hd : dir 158 = 0 := dir_side0 6 158 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_160 : pos 160 = (-3, -6) := by
  have hs := pos_succ 159 (by decide)
  rw [hs, pos_eq_159]
  have hd : dir 159 = 0 := dir_side0 6 159 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_161 : pos 161 = (-2, -6) := by
  have hs := pos_succ 160 (by decide)
  rw [hs, pos_eq_160]
  have hd : dir 160 = 0 := dir_side0 6 160 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_162 : pos 162 = (-1, -6) := by
  have hs := pos_succ 161 (by decide)
  rw [hs, pos_eq_161]
  have hd : dir 161 = 0 := dir_side0 6 161 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_163 : pos 163 = (0, -6) := by
  have hs := pos_succ 162 (by decide)
  rw [hs, pos_eq_162]
  have hd : dir 162 = 0 := dir_side0 6 162 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_164 : pos 164 = (1, -6) := by
  have hs := pos_succ 163 (by decide)
  rw [hs, pos_eq_163]
  have hd : dir 163 = 0 := dir_side0 6 163 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_165 : pos 165 = (2, -6) := by
  have hs := pos_succ 164 (by decide)
  rw [hs, pos_eq_164]
  have hd : dir 164 = 0 := dir_side0 6 164 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_166 : pos 166 = (3, -6) := by
  have hs := pos_succ 165 (by decide)
  rw [hs, pos_eq_165]
  have hd : dir 165 = 0 := dir_side0 6 165 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_167 : pos 167 = (4, -6) := by
  have hs := pos_succ 166 (by decide)
  rw [hs, pos_eq_166]
  have hd : dir 166 = 0 := dir_side0 6 166 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_168 : pos 168 = (5, -6) := by
  have hs := pos_succ 167 (by decide)
  rw [hs, pos_eq_167]
  have hd : dir 167 = 0 := dir_side0 6 167 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_169 : pos 169 = (6, -6) := by
  have hs := pos_succ 168 (by decide)
  rw [hs, pos_eq_168]
  have hd : dir 168 = 0 := dir_side0 6 168 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_170 : pos 170 = (7, -6) := by
  have hs := pos_succ 169 (by decide)
  rw [hs, pos_eq_169]
  have hd : dir 169 = 0 := dir_ring_end 6 (by decide)
  simp [dirvec, hd]
lemma pos_eq_171 : pos 171 = (7, -5) := by
  have hs := pos_succ 170 (by decide)
  rw [hs, pos_eq_170]
  have hd : dir 170 = 1 := dir_side1 7 170 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_172 : pos 172 = (7, -4) := by
  have hs := pos_succ 171 (by decide)
  rw [hs, pos_eq_171]
  have hd : dir 171 = 1 := dir_side1 7 171 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_173 : pos 173 = (7, -3) := by
  have hs := pos_succ 172 (by decide)
  rw [hs, pos_eq_172]
  have hd : dir 172 = 1 := dir_side1 7 172 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_174 : pos 174 = (7, -2) := by
  have hs := pos_succ 173 (by decide)
  rw [hs, pos_eq_173]
  have hd : dir 173 = 1 := dir_side1 7 173 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_175 : pos 175 = (7, -1) := by
  have hs := pos_succ 174 (by decide)
  rw [hs, pos_eq_174]
  have hd : dir 174 = 1 := dir_side1 7 174 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_176 : pos 176 = (7, 0) := by
  have hs := pos_succ 175 (by decide)
  rw [hs, pos_eq_175]
  have hd : dir 175 = 1 := dir_side1 7 175 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_177 : pos 177 = (7, 1) := by
  have hs := pos_succ 176 (by decide)
  rw [hs, pos_eq_176]
  have hd : dir 176 = 1 := dir_side1 7 176 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_178 : pos 178 = (7, 2) := by
  have hs := pos_succ 177 (by decide)
  rw [hs, pos_eq_177]
  have hd : dir 177 = 1 := dir_side1 7 177 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_179 : pos 179 = (7, 3) := by
  have hs := pos_succ 178 (by decide)
  rw [hs, pos_eq_178]
  have hd : dir 178 = 1 := dir_side1 7 178 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_180 : pos 180 = (7, 4) := by
  have hs := pos_succ 179 (by decide)
  rw [hs, pos_eq_179]
  have hd : dir 179 = 1 := dir_side1 7 179 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_181 : pos 181 = (7, 5) := by
  have hs := pos_succ 180 (by decide)
  rw [hs, pos_eq_180]
  have hd : dir 180 = 1 := dir_side1 7 180 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_182 : pos 182 = (7, 6) := by
  have hs := pos_succ 181 (by decide)
  rw [hs, pos_eq_181]
  have hd : dir 181 = 1 := dir_side1 7 181 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_183 : pos 183 = (7, 7) := by
  have hs := pos_succ 182 (by decide)
  rw [hs, pos_eq_182]
  have hd : dir 182 = 1 := dir_side1 7 182 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_184 : pos 184 = (6, 7) := by
  have hs := pos_succ 183 (by decide)
  rw [hs, pos_eq_183]
  have hd : dir 183 = 2 := dir_side2 7 183 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_185 : pos 185 = (5, 7) := by
  have hs := pos_succ 184 (by decide)
  rw [hs, pos_eq_184]
  have hd : dir 184 = 2 := dir_side2 7 184 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_186 : pos 186 = (4, 7) := by
  have hs := pos_succ 185 (by decide)
  rw [hs, pos_eq_185]
  have hd : dir 185 = 2 := dir_side2 7 185 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_187 : pos 187 = (3, 7) := by
  have hs := pos_succ 186 (by decide)
  rw [hs, pos_eq_186]
  have hd : dir 186 = 2 := dir_side2 7 186 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_188 : pos 188 = (2, 7) := by
  have hs := pos_succ 187 (by decide)
  rw [hs, pos_eq_187]
  have hd : dir 187 = 2 := dir_side2 7 187 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_189 : pos 189 = (1, 7) := by
  have hs := pos_succ 188 (by decide)
  rw [hs, pos_eq_188]
  have hd : dir 188 = 2 := dir_side2 7 188 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_190 : pos 190 = (0, 7) := by
  have hs := pos_succ 189 (by decide)
  rw [hs, pos_eq_189]
  have hd : dir 189 = 2 := dir_side2 7 189 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_191 : pos 191 = (-1, 7) := by
  have hs := pos_succ 190 (by decide)
  rw [hs, pos_eq_190]
  have hd : dir 190 = 2 := dir_side2 7 190 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_192 : pos 192 = (-2, 7) := by
  have hs := pos_succ 191 (by decide)
  rw [hs, pos_eq_191]
  have hd : dir 191 = 2 := dir_side2 7 191 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_193 : pos 193 = (-3, 7) := by
  have hs := pos_succ 192 (by decide)
  rw [hs, pos_eq_192]
  have hd : dir 192 = 2 := dir_side2 7 192 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_194 : pos 194 = (-4, 7) := by
  have hs := pos_succ 193 (by decide)
  rw [hs, pos_eq_193]
  have hd : dir 193 = 2 := dir_side2 7 193 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_195 : pos 195 = (-5, 7) := by
  have hs := pos_succ 194 (by decide)
  rw [hs, pos_eq_194]
  have hd : dir 194 = 2 := dir_side2 7 194 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_196 : pos 196 = (-6, 7) := by
  have hs := pos_succ 195 (by decide)
  rw [hs, pos_eq_195]
  have hd : dir 195 = 2 := dir_side2 7 195 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_197 : pos 197 = (-7, 7) := by
  have hs := pos_succ 196 (by decide)
  rw [hs, pos_eq_196]
  have hd : dir 196 = 2 := dir_side2 7 196 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_198 : pos 198 = (-7, 6) := by
  have hs := pos_succ 197 (by decide)
  rw [hs, pos_eq_197]
  have hd : dir 197 = 3 := dir_side3 7 197 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_199 : pos 199 = (-7, 5) := by
  have hs := pos_succ 198 (by decide)
  rw [hs, pos_eq_198]
  have hd : dir 198 = 3 := dir_side3 7 198 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_200 : pos 200 = (-7, 4) := by
  have hs := pos_succ 199 (by decide)
  rw [hs, pos_eq_199]
  have hd : dir 199 = 3 := dir_side3 7 199 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_201 : pos 201 = (-7, 3) := by
  have hs := pos_succ 200 (by decide)
  rw [hs, pos_eq_200]
  have hd : dir 200 = 3 := dir_side3 7 200 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_202 : pos 202 = (-7, 2) := by
  have hs := pos_succ 201 (by decide)
  rw [hs, pos_eq_201]
  have hd : dir 201 = 3 := dir_side3 7 201 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_203 : pos 203 = (-7, 1) := by
  have hs := pos_succ 202 (by decide)
  rw [hs, pos_eq_202]
  have hd : dir 202 = 3 := dir_side3 7 202 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_204 : pos 204 = (-7, 0) := by
  have hs := pos_succ 203 (by decide)
  rw [hs, pos_eq_203]
  have hd : dir 203 = 3 := dir_side3 7 203 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_205 : pos 205 = (-7, -1) := by
  have hs := pos_succ 204 (by decide)
  rw [hs, pos_eq_204]
  have hd : dir 204 = 3 := dir_side3 7 204 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_206 : pos 206 = (-7, -2) := by
  have hs := pos_succ 205 (by decide)
  rw [hs, pos_eq_205]
  have hd : dir 205 = 3 := dir_side3 7 205 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_207 : pos 207 = (-7, -3) := by
  have hs := pos_succ 206 (by decide)
  rw [hs, pos_eq_206]
  have hd : dir 206 = 3 := dir_side3 7 206 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_208 : pos 208 = (-7, -4) := by
  have hs := pos_succ 207 (by decide)
  rw [hs, pos_eq_207]
  have hd : dir 207 = 3 := dir_side3 7 207 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_209 : pos 209 = (-7, -5) := by
  have hs := pos_succ 208 (by decide)
  rw [hs, pos_eq_208]
  have hd : dir 208 = 3 := dir_side3 7 208 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_210 : pos 210 = (-7, -6) := by
  have hs := pos_succ 209 (by decide)
  rw [hs, pos_eq_209]
  have hd : dir 209 = 3 := dir_side3 7 209 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_211 : pos 211 = (-7, -7) := by
  have hs := pos_succ 210 (by decide)
  rw [hs, pos_eq_210]
  have hd : dir 210 = 3 := dir_side3 7 210 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_212 : pos 212 = (-6, -7) := by
  have hs := pos_succ 211 (by decide)
  rw [hs, pos_eq_211]
  have hd : dir 211 = 0 := dir_side0 7 211 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_213 : pos 213 = (-5, -7) := by
  have hs := pos_succ 212 (by decide)
  rw [hs, pos_eq_212]
  have hd : dir 212 = 0 := dir_side0 7 212 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_214 : pos 214 = (-4, -7) := by
  have hs := pos_succ 213 (by decide)
  rw [hs, pos_eq_213]
  have hd : dir 213 = 0 := dir_side0 7 213 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_215 : pos 215 = (-3, -7) := by
  have hs := pos_succ 214 (by decide)
  rw [hs, pos_eq_214]
  have hd : dir 214 = 0 := dir_side0 7 214 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_216 : pos 216 = (-2, -7) := by
  have hs := pos_succ 215 (by decide)
  rw [hs, pos_eq_215]
  have hd : dir 215 = 0 := dir_side0 7 215 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_217 : pos 217 = (-1, -7) := by
  have hs := pos_succ 216 (by decide)
  rw [hs, pos_eq_216]
  have hd : dir 216 = 0 := dir_side0 7 216 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_218 : pos 218 = (0, -7) := by
  have hs := pos_succ 217 (by decide)
  rw [hs, pos_eq_217]
  have hd : dir 217 = 0 := dir_side0 7 217 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_219 : pos 219 = (1, -7) := by
  have hs := pos_succ 218 (by decide)
  rw [hs, pos_eq_218]
  have hd : dir 218 = 0 := dir_side0 7 218 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_220 : pos 220 = (2, -7) := by
  have hs := pos_succ 219 (by decide)
  rw [hs, pos_eq_219]
  have hd : dir 219 = 0 := dir_side0 7 219 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_221 : pos 221 = (3, -7) := by
  have hs := pos_succ 220 (by decide)
  rw [hs, pos_eq_220]
  have hd : dir 220 = 0 := dir_side0 7 220 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_222 : pos 222 = (4, -7) := by
  have hs := pos_succ 221 (by decide)
  rw [hs, pos_eq_221]
  have hd : dir 221 = 0 := dir_side0 7 221 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_223 : pos 223 = (5, -7) := by
  have hs := pos_succ 222 (by decide)
  rw [hs, pos_eq_222]
  have hd : dir 222 = 0 := dir_side0 7 222 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_224 : pos 224 = (6, -7) := by
  have hs := pos_succ 223 (by decide)
  rw [hs, pos_eq_223]
  have hd : dir 223 = 0 := dir_side0 7 223 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_225 : pos 225 = (7, -7) := by
  have hs := pos_succ 224 (by decide)
  rw [hs, pos_eq_224]
  have hd : dir 224 = 0 := dir_side0 7 224 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_226 : pos 226 = (8, -7) := by
  have hs := pos_succ 225 (by decide)
  rw [hs, pos_eq_225]
  have hd : dir 225 = 0 := dir_ring_end 7 (by decide)
  simp [dirvec, hd]
lemma pos_eq_227 : pos 227 = (8, -6) := by
  have hs := pos_succ 226 (by decide)
  rw [hs, pos_eq_226]
  have hd : dir 226 = 1 := dir_side1 8 226 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_228 : pos 228 = (8, -5) := by
  have hs := pos_succ 227 (by decide)
  rw [hs, pos_eq_227]
  have hd : dir 227 = 1 := dir_side1 8 227 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_229 : pos 229 = (8, -4) := by
  have hs := pos_succ 228 (by decide)
  rw [hs, pos_eq_228]
  have hd : dir 228 = 1 := dir_side1 8 228 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_230 : pos 230 = (8, -3) := by
  have hs := pos_succ 229 (by decide)
  rw [hs, pos_eq_229]
  have hd : dir 229 = 1 := dir_side1 8 229 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_231 : pos 231 = (8, -2) := by
  have hs := pos_succ 230 (by decide)
  rw [hs, pos_eq_230]
  have hd : dir 230 = 1 := dir_side1 8 230 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_232 : pos 232 = (8, -1) := by
  have hs := pos_succ 231 (by decide)
  rw [hs, pos_eq_231]
  have hd : dir 231 = 1 := dir_side1 8 231 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_233 : pos 233 = (8, 0) := by
  have hs := pos_succ 232 (by decide)
  rw [hs, pos_eq_232]
  have hd : dir 232 = 1 := dir_side1 8 232 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_234 : pos 234 = (8, 1) := by
  have hs := pos_succ 233 (by decide)
  rw [hs, pos_eq_233]
  have hd : dir 233 = 1 := dir_side1 8 233 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_235 : pos 235 = (8, 2) := by
  have hs := pos_succ 234 (by decide)
  rw [hs, pos_eq_234]
  have hd : dir 234 = 1 := dir_side1 8 234 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_236 : pos 236 = (8, 3) := by
  have hs := pos_succ 235 (by decide)
  rw [hs, pos_eq_235]
  have hd : dir 235 = 1 := dir_side1 8 235 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_237 : pos 237 = (8, 4) := by
  have hs := pos_succ 236 (by decide)
  rw [hs, pos_eq_236]
  have hd : dir 236 = 1 := dir_side1 8 236 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_238 : pos 238 = (8, 5) := by
  have hs := pos_succ 237 (by decide)
  rw [hs, pos_eq_237]
  have hd : dir 237 = 1 := dir_side1 8 237 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_239 : pos 239 = (8, 6) := by
  have hs := pos_succ 238 (by decide)
  rw [hs, pos_eq_238]
  have hd : dir 238 = 1 := dir_side1 8 238 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_240 : pos 240 = (8, 7) := by
  have hs := pos_succ 239 (by decide)
  rw [hs, pos_eq_239]
  have hd : dir 239 = 1 := dir_side1 8 239 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_241 : pos 241 = (8, 8) := by
  have hs := pos_succ 240 (by decide)
  rw [hs, pos_eq_240]
  have hd : dir 240 = 1 := dir_side1 8 240 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_242 : pos 242 = (7, 8) := by
  have hs := pos_succ 241 (by decide)
  rw [hs, pos_eq_241]
  have hd : dir 241 = 2 := dir_side2 8 241 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_243 : pos 243 = (6, 8) := by
  have hs := pos_succ 242 (by decide)
  rw [hs, pos_eq_242]
  have hd : dir 242 = 2 := dir_side2 8 242 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_244 : pos 244 = (5, 8) := by
  have hs := pos_succ 243 (by decide)
  rw [hs, pos_eq_243]
  have hd : dir 243 = 2 := dir_side2 8 243 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_245 : pos 245 = (4, 8) := by
  have hs := pos_succ 244 (by decide)
  rw [hs, pos_eq_244]
  have hd : dir 244 = 2 := dir_side2 8 244 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_246 : pos 246 = (3, 8) := by
  have hs := pos_succ 245 (by decide)
  rw [hs, pos_eq_245]
  have hd : dir 245 = 2 := dir_side2 8 245 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_247 : pos 247 = (2, 8) := by
  have hs := pos_succ 246 (by decide)
  rw [hs, pos_eq_246]
  have hd : dir 246 = 2 := dir_side2 8 246 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_248 : pos 248 = (1, 8) := by
  have hs := pos_succ 247 (by decide)
  rw [hs, pos_eq_247]
  have hd : dir 247 = 2 := dir_side2 8 247 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_249 : pos 249 = (0, 8) := by
  have hs := pos_succ 248 (by decide)
  rw [hs, pos_eq_248]
  have hd : dir 248 = 2 := dir_side2 8 248 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_250 : pos 250 = (-1, 8) := by
  have hs := pos_succ 249 (by decide)
  rw [hs, pos_eq_249]
  have hd : dir 249 = 2 := dir_side2 8 249 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_251 : pos 251 = (-2, 8) := by
  have hs := pos_succ 250 (by decide)
  rw [hs, pos_eq_250]
  have hd : dir 250 = 2 := dir_side2 8 250 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_252 : pos 252 = (-3, 8) := by
  have hs := pos_succ 251 (by decide)
  rw [hs, pos_eq_251]
  have hd : dir 251 = 2 := dir_side2 8 251 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_253 : pos 253 = (-4, 8) := by
  have hs := pos_succ 252 (by decide)
  rw [hs, pos_eq_252]
  have hd : dir 252 = 2 := dir_side2 8 252 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_254 : pos 254 = (-5, 8) := by
  have hs := pos_succ 253 (by decide)
  rw [hs, pos_eq_253]
  have hd : dir 253 = 2 := dir_side2 8 253 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_255 : pos 255 = (-6, 8) := by
  have hs := pos_succ 254 (by decide)
  rw [hs, pos_eq_254]
  have hd : dir 254 = 2 := dir_side2 8 254 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_256 : pos 256 = (-7, 8) := by
  have hs := pos_succ 255 (by decide)
  rw [hs, pos_eq_255]
  have hd : dir 255 = 2 := dir_side2 8 255 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_257 : pos 257 = (-8, 8) := by
  have hs := pos_succ 256 (by decide)
  rw [hs, pos_eq_256]
  have hd : dir 256 = 2 := dir_side2 8 256 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_258 : pos 258 = (-8, 7) := by
  have hs := pos_succ 257 (by decide)
  rw [hs, pos_eq_257]
  have hd : dir 257 = 3 := dir_side3 8 257 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_259 : pos 259 = (-8, 6) := by
  have hs := pos_succ 258 (by decide)
  rw [hs, pos_eq_258]
  have hd : dir 258 = 3 := dir_side3 8 258 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_260 : pos 260 = (-8, 5) := by
  have hs := pos_succ 259 (by decide)
  rw [hs, pos_eq_259]
  have hd : dir 259 = 3 := dir_side3 8 259 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_261 : pos 261 = (-8, 4) := by
  have hs := pos_succ 260 (by decide)
  rw [hs, pos_eq_260]
  have hd : dir 260 = 3 := dir_side3 8 260 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_262 : pos 262 = (-8, 3) := by
  have hs := pos_succ 261 (by decide)
  rw [hs, pos_eq_261]
  have hd : dir 261 = 3 := dir_side3 8 261 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_263 : pos 263 = (-8, 2) := by
  have hs := pos_succ 262 (by decide)
  rw [hs, pos_eq_262]
  have hd : dir 262 = 3 := dir_side3 8 262 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_264 : pos 264 = (-8, 1) := by
  have hs := pos_succ 263 (by decide)
  rw [hs, pos_eq_263]
  have hd : dir 263 = 3 := dir_side3 8 263 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_265 : pos 265 = (-8, 0) := by
  have hs := pos_succ 264 (by decide)
  rw [hs, pos_eq_264]
  have hd : dir 264 = 3 := dir_side3 8 264 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_266 : pos 266 = (-8, -1) := by
  have hs := pos_succ 265 (by decide)
  rw [hs, pos_eq_265]
  have hd : dir 265 = 3 := dir_side3 8 265 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_267 : pos 267 = (-8, -2) := by
  have hs := pos_succ 266 (by decide)
  rw [hs, pos_eq_266]
  have hd : dir 266 = 3 := dir_side3 8 266 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_268 : pos 268 = (-8, -3) := by
  have hs := pos_succ 267 (by decide)
  rw [hs, pos_eq_267]
  have hd : dir 267 = 3 := dir_side3 8 267 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_269 : pos 269 = (-8, -4) := by
  have hs := pos_succ 268 (by decide)
  rw [hs, pos_eq_268]
  have hd : dir 268 = 3 := dir_side3 8 268 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_270 : pos 270 = (-8, -5) := by
  have hs := pos_succ 269 (by decide)
  rw [hs, pos_eq_269]
  have hd : dir 269 = 3 := dir_side3 8 269 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_271 : pos 271 = (-8, -6) := by
  have hs := pos_succ 270 (by decide)
  rw [hs, pos_eq_270]
  have hd : dir 270 = 3 := dir_side3 8 270 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_272 : pos 272 = (-8, -7) := by
  have hs := pos_succ 271 (by decide)
  rw [hs, pos_eq_271]
  have hd : dir 271 = 3 := dir_side3 8 271 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_273 : pos 273 = (-8, -8) := by
  have hs := pos_succ 272 (by decide)
  rw [hs, pos_eq_272]
  have hd : dir 272 = 3 := dir_side3 8 272 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_274 : pos 274 = (-7, -8) := by
  have hs := pos_succ 273 (by decide)
  rw [hs, pos_eq_273]
  have hd : dir 273 = 0 := dir_side0 8 273 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_275 : pos 275 = (-6, -8) := by
  have hs := pos_succ 274 (by decide)
  rw [hs, pos_eq_274]
  have hd : dir 274 = 0 := dir_side0 8 274 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_276 : pos 276 = (-5, -8) := by
  have hs := pos_succ 275 (by decide)
  rw [hs, pos_eq_275]
  have hd : dir 275 = 0 := dir_side0 8 275 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_277 : pos 277 = (-4, -8) := by
  have hs := pos_succ 276 (by decide)
  rw [hs, pos_eq_276]
  have hd : dir 276 = 0 := dir_side0 8 276 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_278 : pos 278 = (-3, -8) := by
  have hs := pos_succ 277 (by decide)
  rw [hs, pos_eq_277]
  have hd : dir 277 = 0 := dir_side0 8 277 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_279 : pos 279 = (-2, -8) := by
  have hs := pos_succ 278 (by decide)
  rw [hs, pos_eq_278]
  have hd : dir 278 = 0 := dir_side0 8 278 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_280 : pos 280 = (-1, -8) := by
  have hs := pos_succ 279 (by decide)
  rw [hs, pos_eq_279]
  have hd : dir 279 = 0 := dir_side0 8 279 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_281 : pos 281 = (0, -8) := by
  have hs := pos_succ 280 (by decide)
  rw [hs, pos_eq_280]
  have hd : dir 280 = 0 := dir_side0 8 280 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_282 : pos 282 = (1, -8) := by
  have hs := pos_succ 281 (by decide)
  rw [hs, pos_eq_281]
  have hd : dir 281 = 0 := dir_side0 8 281 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_283 : pos 283 = (2, -8) := by
  have hs := pos_succ 282 (by decide)
  rw [hs, pos_eq_282]
  have hd : dir 282 = 0 := dir_side0 8 282 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_284 : pos 284 = (3, -8) := by
  have hs := pos_succ 283 (by decide)
  rw [hs, pos_eq_283]
  have hd : dir 283 = 0 := dir_side0 8 283 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_285 : pos 285 = (4, -8) := by
  have hs := pos_succ 284 (by decide)
  rw [hs, pos_eq_284]
  have hd : dir 284 = 0 := dir_side0 8 284 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_286 : pos 286 = (5, -8) := by
  have hs := pos_succ 285 (by decide)
  rw [hs, pos_eq_285]
  have hd : dir 285 = 0 := dir_side0 8 285 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_287 : pos 287 = (6, -8) := by
  have hs := pos_succ 286 (by decide)
  rw [hs, pos_eq_286]
  have hd : dir 286 = 0 := dir_side0 8 286 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_288 : pos 288 = (7, -8) := by
  have hs := pos_succ 287 (by decide)
  rw [hs, pos_eq_287]
  have hd : dir 287 = 0 := dir_side0 8 287 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_289 : pos 289 = (8, -8) := by
  have hs := pos_succ 288 (by decide)
  rw [hs, pos_eq_288]
  have hd : dir 288 = 0 := dir_side0 8 288 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_290 : pos 290 = (9, -8) := by
  have hs := pos_succ 289 (by decide)
  rw [hs, pos_eq_289]
  have hd : dir 289 = 0 := dir_ring_end 8 (by decide)
  simp [dirvec, hd]
lemma pos_eq_291 : pos 291 = (9, -7) := by
  have hs := pos_succ 290 (by decide)
  rw [hs, pos_eq_290]
  have hd : dir 290 = 1 := dir_side1 9 290 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_292 : pos 292 = (9, -6) := by
  have hs := pos_succ 291 (by decide)
  rw [hs, pos_eq_291]
  have hd : dir 291 = 1 := dir_side1 9 291 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_293 : pos 293 = (9, -5) := by
  have hs := pos_succ 292 (by decide)
  rw [hs, pos_eq_292]
  have hd : dir 292 = 1 := dir_side1 9 292 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_294 : pos 294 = (9, -4) := by
  have hs := pos_succ 293 (by decide)
  rw [hs, pos_eq_293]
  have hd : dir 293 = 1 := dir_side1 9 293 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_295 : pos 295 = (9, -3) := by
  have hs := pos_succ 294 (by decide)
  rw [hs, pos_eq_294]
  have hd : dir 294 = 1 := dir_side1 9 294 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_296 : pos 296 = (9, -2) := by
  have hs := pos_succ 295 (by decide)
  rw [hs, pos_eq_295]
  have hd : dir 295 = 1 := dir_side1 9 295 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_297 : pos 297 = (9, -1) := by
  have hs := pos_succ 296 (by decide)
  rw [hs, pos_eq_296]
  have hd : dir 296 = 1 := dir_side1 9 296 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_298 : pos 298 = (9, 0) := by
  have hs := pos_succ 297 (by decide)
  rw [hs, pos_eq_297]
  have hd : dir 297 = 1 := dir_side1 9 297 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_299 : pos 299 = (9, 1) := by
  have hs := pos_succ 298 (by decide)
  rw [hs, pos_eq_298]
  have hd : dir 298 = 1 := dir_side1 9 298 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_300 : pos 300 = (9, 2) := by
  have hs := pos_succ 299 (by decide)
  rw [hs, pos_eq_299]
  have hd : dir 299 = 1 := dir_side1 9 299 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_301 : pos 301 = (9, 3) := by
  have hs := pos_succ 300 (by decide)
  rw [hs, pos_eq_300]
  have hd : dir 300 = 1 := dir_side1 9 300 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_302 : pos 302 = (9, 4) := by
  have hs := pos_succ 301 (by decide)
  rw [hs, pos_eq_301]
  have hd : dir 301 = 1 := dir_side1 9 301 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_303 : pos 303 = (9, 5) := by
  have hs := pos_succ 302 (by decide)
  rw [hs, pos_eq_302]
  have hd : dir 302 = 1 := dir_side1 9 302 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_304 : pos 304 = (9, 6) := by
  have hs := pos_succ 303 (by decide)
  rw [hs, pos_eq_303]
  have hd : dir 303 = 1 := dir_side1 9 303 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_305 : pos 305 = (9, 7) := by
  have hs := pos_succ 304 (by decide)
  rw [hs, pos_eq_304]
  have hd : dir 304 = 1 := dir_side1 9 304 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_306 : pos 306 = (9, 8) := by
  have hs := pos_succ 305 (by decide)
  rw [hs, pos_eq_305]
  have hd : dir 305 = 1 := dir_side1 9 305 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_307 : pos 307 = (9, 9) := by
  have hs := pos_succ 306 (by decide)
  rw [hs, pos_eq_306]
  have hd : dir 306 = 1 := dir_side1 9 306 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_308 : pos 308 = (8, 9) := by
  have hs := pos_succ 307 (by decide)
  rw [hs, pos_eq_307]
  have hd : dir 307 = 2 := dir_side2 9 307 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_309 : pos 309 = (7, 9) := by
  have hs := pos_succ 308 (by decide)
  rw [hs, pos_eq_308]
  have hd : dir 308 = 2 := dir_side2 9 308 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_310 : pos 310 = (6, 9) := by
  have hs := pos_succ 309 (by decide)
  rw [hs, pos_eq_309]
  have hd : dir 309 = 2 := dir_side2 9 309 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_311 : pos 311 = (5, 9) := by
  have hs := pos_succ 310 (by decide)
  rw [hs, pos_eq_310]
  have hd : dir 310 = 2 := dir_side2 9 310 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_312 : pos 312 = (4, 9) := by
  have hs := pos_succ 311 (by decide)
  rw [hs, pos_eq_311]
  have hd : dir 311 = 2 := dir_side2 9 311 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_313 : pos 313 = (3, 9) := by
  have hs := pos_succ 312 (by decide)
  rw [hs, pos_eq_312]
  have hd : dir 312 = 2 := dir_side2 9 312 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_314 : pos 314 = (2, 9) := by
  have hs := pos_succ 313 (by decide)
  rw [hs, pos_eq_313]
  have hd : dir 313 = 2 := dir_side2 9 313 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_315 : pos 315 = (1, 9) := by
  have hs := pos_succ 314 (by decide)
  rw [hs, pos_eq_314]
  have hd : dir 314 = 2 := dir_side2 9 314 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_316 : pos 316 = (0, 9) := by
  have hs := pos_succ 315 (by decide)
  rw [hs, pos_eq_315]
  have hd : dir 315 = 2 := dir_side2 9 315 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_317 : pos 317 = (-1, 9) := by
  have hs := pos_succ 316 (by decide)
  rw [hs, pos_eq_316]
  have hd : dir 316 = 2 := dir_side2 9 316 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_318 : pos 318 = (-2, 9) := by
  have hs := pos_succ 317 (by decide)
  rw [hs, pos_eq_317]
  have hd : dir 317 = 2 := dir_side2 9 317 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_319 : pos 319 = (-3, 9) := by
  have hs := pos_succ 318 (by decide)
  rw [hs, pos_eq_318]
  have hd : dir 318 = 2 := dir_side2 9 318 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_320 : pos 320 = (-4, 9) := by
  have hs := pos_succ 319 (by decide)
  rw [hs, pos_eq_319]
  have hd : dir 319 = 2 := dir_side2 9 319 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_321 : pos 321 = (-5, 9) := by
  have hs := pos_succ 320 (by decide)
  rw [hs, pos_eq_320]
  have hd : dir 320 = 2 := dir_side2 9 320 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_322 : pos 322 = (-6, 9) := by
  have hs := pos_succ 321 (by decide)
  rw [hs, pos_eq_321]
  have hd : dir 321 = 2 := dir_side2 9 321 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_323 : pos 323 = (-7, 9) := by
  have hs := pos_succ 322 (by decide)
  rw [hs, pos_eq_322]
  have hd : dir 322 = 2 := dir_side2 9 322 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_324 : pos 324 = (-8, 9) := by
  have hs := pos_succ 323 (by decide)
  rw [hs, pos_eq_323]
  have hd : dir 323 = 2 := dir_side2 9 323 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_325 : pos 325 = (-9, 9) := by
  have hs := pos_succ 324 (by decide)
  rw [hs, pos_eq_324]
  have hd : dir 324 = 2 := dir_side2 9 324 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_326 : pos 326 = (-9, 8) := by
  have hs := pos_succ 325 (by decide)
  rw [hs, pos_eq_325]
  have hd : dir 325 = 3 := dir_side3 9 325 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_327 : pos 327 = (-9, 7) := by
  have hs := pos_succ 326 (by decide)
  rw [hs, pos_eq_326]
  have hd : dir 326 = 3 := dir_side3 9 326 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_328 : pos 328 = (-9, 6) := by
  have hs := pos_succ 327 (by decide)
  rw [hs, pos_eq_327]
  have hd : dir 327 = 3 := dir_side3 9 327 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_329 : pos 329 = (-9, 5) := by
  have hs := pos_succ 328 (by decide)
  rw [hs, pos_eq_328]
  have hd : dir 328 = 3 := dir_side3 9 328 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_330 : pos 330 = (-9, 4) := by
  have hs := pos_succ 329 (by decide)
  rw [hs, pos_eq_329]
  have hd : dir 329 = 3 := dir_side3 9 329 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_331 : pos 331 = (-9, 3) := by
  have hs := pos_succ 330 (by decide)
  rw [hs, pos_eq_330]
  have hd : dir 330 = 3 := dir_side3 9 330 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_332 : pos 332 = (-9, 2) := by
  have hs := pos_succ 331 (by decide)
  rw [hs, pos_eq_331]
  have hd : dir 331 = 3 := dir_side3 9 331 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_333 : pos 333 = (-9, 1) := by
  have hs := pos_succ 332 (by decide)
  rw [hs, pos_eq_332]
  have hd : dir 332 = 3 := dir_side3 9 332 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_334 : pos 334 = (-9, 0) := by
  have hs := pos_succ 333 (by decide)
  rw [hs, pos_eq_333]
  have hd : dir 333 = 3 := dir_side3 9 333 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_335 : pos 335 = (-9, -1) := by
  have hs := pos_succ 334 (by decide)
  rw [hs, pos_eq_334]
  have hd : dir 334 = 3 := dir_side3 9 334 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_336 : pos 336 = (-9, -2) := by
  have hs := pos_succ 335 (by decide)
  rw [hs, pos_eq_335]
  have hd : dir 335 = 3 := dir_side3 9 335 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_337 : pos 337 = (-9, -3) := by
  have hs := pos_succ 336 (by decide)
  rw [hs, pos_eq_336]
  have hd : dir 336 = 3 := dir_side3 9 336 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_338 : pos 338 = (-9, -4) := by
  have hs := pos_succ 337 (by decide)
  rw [hs, pos_eq_337]
  have hd : dir 337 = 3 := dir_side3 9 337 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_339 : pos 339 = (-9, -5) := by
  have hs := pos_succ 338 (by decide)
  rw [hs, pos_eq_338]
  have hd : dir 338 = 3 := dir_side3 9 338 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_340 : pos 340 = (-9, -6) := by
  have hs := pos_succ 339 (by decide)
  rw [hs, pos_eq_339]
  have hd : dir 339 = 3 := dir_side3 9 339 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_341 : pos 341 = (-9, -7) := by
  have hs := pos_succ 340 (by decide)
  rw [hs, pos_eq_340]
  have hd : dir 340 = 3 := dir_side3 9 340 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_342 : pos 342 = (-9, -8) := by
  have hs := pos_succ 341 (by decide)
  rw [hs, pos_eq_341]
  have hd : dir 341 = 3 := dir_side3 9 341 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_343 : pos 343 = (-9, -9) := by
  have hs := pos_succ 342 (by decide)
  rw [hs, pos_eq_342]
  have hd : dir 342 = 3 := dir_side3 9 342 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_344 : pos 344 = (-8, -9) := by
  have hs := pos_succ 343 (by decide)
  rw [hs, pos_eq_343]
  have hd : dir 343 = 0 := dir_side0 9 343 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_345 : pos 345 = (-7, -9) := by
  have hs := pos_succ 344 (by decide)
  rw [hs, pos_eq_344]
  have hd : dir 344 = 0 := dir_side0 9 344 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_346 : pos 346 = (-6, -9) := by
  have hs := pos_succ 345 (by decide)
  rw [hs, pos_eq_345]
  have hd : dir 345 = 0 := dir_side0 9 345 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_347 : pos 347 = (-5, -9) := by
  have hs := pos_succ 346 (by decide)
  rw [hs, pos_eq_346]
  have hd : dir 346 = 0 := dir_side0 9 346 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_348 : pos 348 = (-4, -9) := by
  have hs := pos_succ 347 (by decide)
  rw [hs, pos_eq_347]
  have hd : dir 347 = 0 := dir_side0 9 347 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_349 : pos 349 = (-3, -9) := by
  have hs := pos_succ 348 (by decide)
  rw [hs, pos_eq_348]
  have hd : dir 348 = 0 := dir_side0 9 348 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_350 : pos 350 = (-2, -9) := by
  have hs := pos_succ 349 (by decide)
  rw [hs, pos_eq_349]
  have hd : dir 349 = 0 := dir_side0 9 349 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_351 : pos 351 = (-1, -9) := by
  have hs := pos_succ 350 (by decide)
  rw [hs, pos_eq_350]
  have hd : dir 350 = 0 := dir_side0 9 350 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_352 : pos 352 = (0, -9) := by
  have hs := pos_succ 351 (by decide)
  rw [hs, pos_eq_351]
  have hd : dir 351 = 0 := dir_side0 9 351 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_353 : pos 353 = (1, -9) := by
  have hs := pos_succ 352 (by decide)
  rw [hs, pos_eq_352]
  have hd : dir 352 = 0 := dir_side0 9 352 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_354 : pos 354 = (2, -9) := by
  have hs := pos_succ 353 (by decide)
  rw [hs, pos_eq_353]
  have hd : dir 353 = 0 := dir_side0 9 353 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_355 : pos 355 = (3, -9) := by
  have hs := pos_succ 354 (by decide)
  rw [hs, pos_eq_354]
  have hd : dir 354 = 0 := dir_side0 9 354 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_356 : pos 356 = (4, -9) := by
  have hs := pos_succ 355 (by decide)
  rw [hs, pos_eq_355]
  have hd : dir 355 = 0 := dir_side0 9 355 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_357 : pos 357 = (5, -9) := by
  have hs := pos_succ 356 (by decide)
  rw [hs, pos_eq_356]
  have hd : dir 356 = 0 := dir_side0 9 356 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_358 : pos 358 = (6, -9) := by
  have hs := pos_succ 357 (by decide)
  rw [hs, pos_eq_357]
  have hd : dir 357 = 0 := dir_side0 9 357 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_359 : pos 359 = (7, -9) := by
  have hs := pos_succ 358 (by decide)
  rw [hs, pos_eq_358]
  have hd : dir 358 = 0 := dir_side0 9 358 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_360 : pos 360 = (8, -9) := by
  have hs := pos_succ 359 (by decide)
  rw [hs, pos_eq_359]
  have hd : dir 359 = 0 := dir_side0 9 359 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_361 : pos 361 = (9, -9) := by
  have hs := pos_succ 360 (by decide)
  rw [hs, pos_eq_360]
  have hd : dir 360 = 0 := dir_side0 9 360 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_362 : pos 362 = (10, -9) := by
  have hs := pos_succ 361 (by decide)
  rw [hs, pos_eq_361]
  have hd : dir 361 = 0 := dir_ring_end 9 (by decide)
  simp [dirvec, hd]
lemma pos_eq_363 : pos 363 = (10, -8) := by
  have hs := pos_succ 362 (by decide)
  rw [hs, pos_eq_362]
  have hd : dir 362 = 1 := dir_side1 10 362 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_364 : pos 364 = (10, -7) := by
  have hs := pos_succ 363 (by decide)
  rw [hs, pos_eq_363]
  have hd : dir 363 = 1 := dir_side1 10 363 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_365 : pos 365 = (10, -6) := by
  have hs := pos_succ 364 (by decide)
  rw [hs, pos_eq_364]
  have hd : dir 364 = 1 := dir_side1 10 364 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_366 : pos 366 = (10, -5) := by
  have hs := pos_succ 365 (by decide)
  rw [hs, pos_eq_365]
  have hd : dir 365 = 1 := dir_side1 10 365 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_367 : pos 367 = (10, -4) := by
  have hs := pos_succ 366 (by decide)
  rw [hs, pos_eq_366]
  have hd : dir 366 = 1 := dir_side1 10 366 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_368 : pos 368 = (10, -3) := by
  have hs := pos_succ 367 (by decide)
  rw [hs, pos_eq_367]
  have hd : dir 367 = 1 := dir_side1 10 367 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_369 : pos 369 = (10, -2) := by
  have hs := pos_succ 368 (by decide)
  rw [hs, pos_eq_368]
  have hd : dir 368 = 1 := dir_side1 10 368 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_370 : pos 370 = (10, -1) := by
  have hs := pos_succ 369 (by decide)
  rw [hs, pos_eq_369]
  have hd : dir 369 = 1 := dir_side1 10 369 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_371 : pos 371 = (10, 0) := by
  have hs := pos_succ 370 (by decide)
  rw [hs, pos_eq_370]
  have hd : dir 370 = 1 := dir_side1 10 370 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_372 : pos 372 = (10, 1) := by
  have hs := pos_succ 371 (by decide)
  rw [hs, pos_eq_371]
  have hd : dir 371 = 1 := dir_side1 10 371 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_373 : pos 373 = (10, 2) := by
  have hs := pos_succ 372 (by decide)
  rw [hs, pos_eq_372]
  have hd : dir 372 = 1 := dir_side1 10 372 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_374 : pos 374 = (10, 3) := by
  have hs := pos_succ 373 (by decide)
  rw [hs, pos_eq_373]
  have hd : dir 373 = 1 := dir_side1 10 373 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_375 : pos 375 = (10, 4) := by
  have hs := pos_succ 374 (by decide)
  rw [hs, pos_eq_374]
  have hd : dir 374 = 1 := dir_side1 10 374 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_376 : pos 376 = (10, 5) := by
  have hs := pos_succ 375 (by decide)
  rw [hs, pos_eq_375]
  have hd : dir 375 = 1 := dir_side1 10 375 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_377 : pos 377 = (10, 6) := by
  have hs := pos_succ 376 (by decide)
  rw [hs, pos_eq_376]
  have hd : dir 376 = 1 := dir_side1 10 376 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_378 : pos 378 = (10, 7) := by
  have hs := pos_succ 377 (by decide)
  rw [hs, pos_eq_377]
  have hd : dir 377 = 1 := dir_side1 10 377 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_379 : pos 379 = (10, 8) := by
  have hs := pos_succ 378 (by decide)
  rw [hs, pos_eq_378]
  have hd : dir 378 = 1 := dir_side1 10 378 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_380 : pos 380 = (10, 9) := by
  have hs := pos_succ 379 (by decide)
  rw [hs, pos_eq_379]
  have hd : dir 379 = 1 := dir_side1 10 379 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_381 : pos 381 = (10, 10) := by
  have hs := pos_succ 380 (by decide)
  rw [hs, pos_eq_380]
  have hd : dir 380 = 1 := dir_side1 10 380 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_382 : pos 382 = (9, 10) := by
  have hs := pos_succ 381 (by decide)
  rw [hs, pos_eq_381]
  have hd : dir 381 = 2 := dir_side2 10 381 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_383 : pos 383 = (8, 10) := by
  have hs := pos_succ 382 (by decide)
  rw [hs, pos_eq_382]
  have hd : dir 382 = 2 := dir_side2 10 382 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_384 : pos 384 = (7, 10) := by
  have hs := pos_succ 383 (by decide)
  rw [hs, pos_eq_383]
  have hd : dir 383 = 2 := dir_side2 10 383 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_385 : pos 385 = (6, 10) := by
  have hs := pos_succ 384 (by decide)
  rw [hs, pos_eq_384]
  have hd : dir 384 = 2 := dir_side2 10 384 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_386 : pos 386 = (5, 10) := by
  have hs := pos_succ 385 (by decide)
  rw [hs, pos_eq_385]
  have hd : dir 385 = 2 := dir_side2 10 385 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_387 : pos 387 = (4, 10) := by
  have hs := pos_succ 386 (by decide)
  rw [hs, pos_eq_386]
  have hd : dir 386 = 2 := dir_side2 10 386 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_388 : pos 388 = (3, 10) := by
  have hs := pos_succ 387 (by decide)
  rw [hs, pos_eq_387]
  have hd : dir 387 = 2 := dir_side2 10 387 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_389 : pos 389 = (2, 10) := by
  have hs := pos_succ 388 (by decide)
  rw [hs, pos_eq_388]
  have hd : dir 388 = 2 := dir_side2 10 388 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_390 : pos 390 = (1, 10) := by
  have hs := pos_succ 389 (by decide)
  rw [hs, pos_eq_389]
  have hd : dir 389 = 2 := dir_side2 10 389 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_391 : pos 391 = (0, 10) := by
  have hs := pos_succ 390 (by decide)
  rw [hs, pos_eq_390]
  have hd : dir 390 = 2 := dir_side2 10 390 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_392 : pos 392 = (-1, 10) := by
  have hs := pos_succ 391 (by decide)
  rw [hs, pos_eq_391]
  have hd : dir 391 = 2 := dir_side2 10 391 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_393 : pos 393 = (-2, 10) := by
  have hs := pos_succ 392 (by decide)
  rw [hs, pos_eq_392]
  have hd : dir 392 = 2 := dir_side2 10 392 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_394 : pos 394 = (-3, 10) := by
  have hs := pos_succ 393 (by decide)
  rw [hs, pos_eq_393]
  have hd : dir 393 = 2 := dir_side2 10 393 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_395 : pos 395 = (-4, 10) := by
  have hs := pos_succ 394 (by decide)
  rw [hs, pos_eq_394]
  have hd : dir 394 = 2 := dir_side2 10 394 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_396 : pos 396 = (-5, 10) := by
  have hs := pos_succ 395 (by decide)
  rw [hs, pos_eq_395]
  have hd : dir 395 = 2 := dir_side2 10 395 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_397 : pos 397 = (-6, 10) := by
  have hs := pos_succ 396 (by decide)
  rw [hs, pos_eq_396]
  have hd : dir 396 = 2 := dir_side2 10 396 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_398 : pos 398 = (-7, 10) := by
  have hs := pos_succ 397 (by decide)
  rw [hs, pos_eq_397]
  have hd : dir 397 = 2 := dir_side2 10 397 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_399 : pos 399 = (-8, 10) := by
  have hs := pos_succ 398 (by decide)
  rw [hs, pos_eq_398]
  have hd : dir 398 = 2 := dir_side2 10 398 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_400 : pos 400 = (-9, 10) := by
  have hs := pos_succ 399 (by decide)
  rw [hs, pos_eq_399]
  have hd : dir 399 = 2 := dir_side2 10 399 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_401 : pos 401 = (-10, 10) := by
  have hs := pos_succ 400 (by decide)
  rw [hs, pos_eq_400]
  have hd : dir 400 = 2 := dir_side2 10 400 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_402 : pos 402 = (-10, 9) := by
  have hs := pos_succ 401 (by decide)
  rw [hs, pos_eq_401]
  have hd : dir 401 = 3 := dir_side3 10 401 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_403 : pos 403 = (-10, 8) := by
  have hs := pos_succ 402 (by decide)
  rw [hs, pos_eq_402]
  have hd : dir 402 = 3 := dir_side3 10 402 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_404 : pos 404 = (-10, 7) := by
  have hs := pos_succ 403 (by decide)
  rw [hs, pos_eq_403]
  have hd : dir 403 = 3 := dir_side3 10 403 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_405 : pos 405 = (-10, 6) := by
  have hs := pos_succ 404 (by decide)
  rw [hs, pos_eq_404]
  have hd : dir 404 = 3 := dir_side3 10 404 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_406 : pos 406 = (-10, 5) := by
  have hs := pos_succ 405 (by decide)
  rw [hs, pos_eq_405]
  have hd : dir 405 = 3 := dir_side3 10 405 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_407 : pos 407 = (-10, 4) := by
  have hs := pos_succ 406 (by decide)
  rw [hs, pos_eq_406]
  have hd : dir 406 = 3 := dir_side3 10 406 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_408 : pos 408 = (-10, 3) := by
  have hs := pos_succ 407 (by decide)
  rw [hs, pos_eq_407]
  have hd : dir 407 = 3 := dir_side3 10 407 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_409 : pos 409 = (-10, 2) := by
  have hs := pos_succ 408 (by decide)
  rw [hs, pos_eq_408]
  have hd : dir 408 = 3 := dir_side3 10 408 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_410 : pos 410 = (-10, 1) := by
  have hs := pos_succ 409 (by decide)
  rw [hs, pos_eq_409]
  have hd : dir 409 = 3 := dir_side3 10 409 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_411 : pos 411 = (-10, 0) := by
  have hs := pos_succ 410 (by decide)
  rw [hs, pos_eq_410]
  have hd : dir 410 = 3 := dir_side3 10 410 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_412 : pos 412 = (-10, -1) := by
  have hs := pos_succ 411 (by decide)
  rw [hs, pos_eq_411]
  have hd : dir 411 = 3 := dir_side3 10 411 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_413 : pos 413 = (-10, -2) := by
  have hs := pos_succ 412 (by decide)
  rw [hs, pos_eq_412]
  have hd : dir 412 = 3 := dir_side3 10 412 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_414 : pos 414 = (-10, -3) := by
  have hs := pos_succ 413 (by decide)
  rw [hs, pos_eq_413]
  have hd : dir 413 = 3 := dir_side3 10 413 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_415 : pos 415 = (-10, -4) := by
  have hs := pos_succ 414 (by decide)
  rw [hs, pos_eq_414]
  have hd : dir 414 = 3 := dir_side3 10 414 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_416 : pos 416 = (-10, -5) := by
  have hs := pos_succ 415 (by decide)
  rw [hs, pos_eq_415]
  have hd : dir 415 = 3 := dir_side3 10 415 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_417 : pos 417 = (-10, -6) := by
  have hs := pos_succ 416 (by decide)
  rw [hs, pos_eq_416]
  have hd : dir 416 = 3 := dir_side3 10 416 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_418 : pos 418 = (-10, -7) := by
  have hs := pos_succ 417 (by decide)
  rw [hs, pos_eq_417]
  have hd : dir 417 = 3 := dir_side3 10 417 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_419 : pos 419 = (-10, -8) := by
  have hs := pos_succ 418 (by decide)
  rw [hs, pos_eq_418]
  have hd : dir 418 = 3 := dir_side3 10 418 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_420 : pos 420 = (-10, -9) := by
  have hs := pos_succ 419 (by decide)
  rw [hs, pos_eq_419]
  have hd : dir 419 = 3 := dir_side3 10 419 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_421 : pos 421 = (-10, -10) := by
  have hs := pos_succ 420 (by decide)
  rw [hs, pos_eq_420]
  have hd : dir 420 = 3 := dir_side3 10 420 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_422 : pos 422 = (-9, -10) := by
  have hs := pos_succ 421 (by decide)
  rw [hs, pos_eq_421]
  have hd : dir 421 = 0 := dir_side0 10 421 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_423 : pos 423 = (-8, -10) := by
  have hs := pos_succ 422 (by decide)
  rw [hs, pos_eq_422]
  have hd : dir 422 = 0 := dir_side0 10 422 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_424 : pos 424 = (-7, -10) := by
  have hs := pos_succ 423 (by decide)
  rw [hs, pos_eq_423]
  have hd : dir 423 = 0 := dir_side0 10 423 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_425 : pos 425 = (-6, -10) := by
  have hs := pos_succ 424 (by decide)
  rw [hs, pos_eq_424]
  have hd : dir 424 = 0 := dir_side0 10 424 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_426 : pos 426 = (-5, -10) := by
  have hs := pos_succ 425 (by decide)
  rw [hs, pos_eq_425]
  have hd : dir 425 = 0 := dir_side0 10 425 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_427 : pos 427 = (-4, -10) := by
  have hs := pos_succ 426 (by decide)
  rw [hs, pos_eq_426]
  have hd : dir 426 = 0 := dir_side0 10 426 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_428 : pos 428 = (-3, -10) := by
  have hs := pos_succ 427 (by decide)
  rw [hs, pos_eq_427]
  have hd : dir 427 = 0 := dir_side0 10 427 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_429 : pos 429 = (-2, -10) := by
  have hs := pos_succ 428 (by decide)
  rw [hs, pos_eq_428]
  have hd : dir 428 = 0 := dir_side0 10 428 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_430 : pos 430 = (-1, -10) := by
  have hs := pos_succ 429 (by decide)
  rw [hs, pos_eq_429]
  have hd : dir 429 = 0 := dir_side0 10 429 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_431 : pos 431 = (0, -10) := by
  have hs := pos_succ 430 (by decide)
  rw [hs, pos_eq_430]
  have hd : dir 430 = 0 := dir_side0 10 430 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_432 : pos 432 = (1, -10) := by
  have hs := pos_succ 431 (by decide)
  rw [hs, pos_eq_431]
  have hd : dir 431 = 0 := dir_side0 10 431 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_433 : pos 433 = (2, -10) := by
  have hs := pos_succ 432 (by decide)
  rw [hs, pos_eq_432]
  have hd : dir 432 = 0 := dir_side0 10 432 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_434 : pos 434 = (3, -10) := by
  have hs := pos_succ 433 (by decide)
  rw [hs, pos_eq_433]
  have hd : dir 433 = 0 := dir_side0 10 433 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_435 : pos 435 = (4, -10) := by
  have hs := pos_succ 434 (by decide)
  rw [hs, pos_eq_434]
  have hd : dir 434 = 0 := dir_side0 10 434 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_436 : pos 436 = (5, -10) := by
  have hs := pos_succ 435 (by decide)
  rw [hs, pos_eq_435]
  have hd : dir 435 = 0 := dir_side0 10 435 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_437 : pos 437 = (6, -10) := by
  have hs := pos_succ 436 (by decide)
  rw [hs, pos_eq_436]
  have hd : dir 436 = 0 := dir_side0 10 436 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_438 : pos 438 = (7, -10) := by
  have hs := pos_succ 437 (by decide)
  rw [hs, pos_eq_437]
  have hd : dir 437 = 0 := dir_side0 10 437 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_439 : pos 439 = (8, -10) := by
  have hs := pos_succ 438 (by decide)
  rw [hs, pos_eq_438]
  have hd : dir 438 = 0 := dir_side0 10 438 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_440 : pos 440 = (9, -10) := by
  have hs := pos_succ 439 (by decide)
  rw [hs, pos_eq_439]
  have hd : dir 439 = 0 := dir_side0 10 439 (by decide) (by decide) (by decide)
  simp [dirvec, hd]
lemma pos_eq_441 : pos 441 = (10, -10) := by
  have hs := pos_succ 440 (by decide)
  rw [hs, pos_eq_440]
  have hd : dir 440 = 0 := dir_side0 10 440 (by decide) (by decide) (by decide)
  simp [dirvec, hd]

def px (m : ℕ) : ℤ :=
  if m < 442 then (if m < 221 then (if m < 110 then (if m < 55 then (if m < 27 then (if m < 13 then (if m < 6 then (if m < 3 then (if m < 1 then 0 else (if m < 2 then 0 else 1)) else (if m < 4 then 1 else (if m < 5 then 0 else (-1)))) else (if m < 9 then (if m < 7 then (-1) else (if m < 8 then (-1) else 0)) else (if m < 11 then (if m < 10 then 1 else 2) else (if m < 12 then 2 else 2)))) else (if m < 20 then (if m < 16 then (if m < 14 then 2 else (if m < 15 then 1 else 0)) else (if m < 18 then (if m < 17 then (-1) else (-2)) else (if m < 19 then (-2) else (-2)))) else (if m < 23 then (if m < 21 then (-2) else (if m < 22 then (-2) else (-1))) else (if m < 25 then (if m < 24 then 0 else 1) else (if m < 26 then 2 else 3))))) else (if m < 41 then (if m < 34 then (if m < 30 then (if m < 28 then 3 else (if m < 29 then 3 else 3)) else (if m < 32 then (if m < 31 then 3 else 3) else (if m < 33 then 2 else 1))) else (if m < 37 then (if m < 35 then 0 else (if m < 36 then (-1) else (-2))) else (if m < 39 then (if m < 38 then (-3) else (-3)) else (if m < 40 then (-3) else (-3))))) else (if m < 48 then (if m < 44 then (if m < 42 then (-3) else (if m < 43 then (-3) else (-3))) else (if m < 46 then (if m < 45 then (-2) else (-1)) else (if m < 47 then 0 else 1))) else (if m < 51 then (if m < 49 then 2 else (if m < 50 then 3 else 4)) else (if m < 53 then (if m < 52 then 4 else 4) else (if m < 54 then 4 else 4)))))) else (if m < 82 then (if m < 68 then (if m < 61 then (if m < 58 then (if m < 56 then 4 else (if m < 57 then 4 else 4)) else (if m < 59 then 3 else (if m < 60 then 2 else 1))) else (if m < 64 then (if m < 62 then 0 else (if m < 63 then (-1) else (-2))) else (if m < 66 then (if m < 65 then (-3) else (-4)) else (if m < 67 then (-4) else (-4))))) else (if m < 75 then (if m < 71 then (if m < 69 then (-4) else (if m < 70 then (-4) else (-4))) else (if m < 73 then (if m < 72 then (-4) else (-4)) else (if m < 74 then (-4) else (-3)))) else (if m < 78 then (if m < 76 then (-2) else (if m < 77 then (-1) else 0)) else (if m < 80 then (if m < 79 then 1 else 2) else (if m < 81 then 3 else 4))))) else (if m < 96 then (if m < 89 then (if m < 85 then (if m < 83 then 5 else (if m < 84 then 5 else 5)) else (if m < 87 then (if m < 86 then 5 else 5) else (if m < 88 then 5 else 5))) else (if m < 92 then (if m < 90 then 5 else (if m < 91 then 5 else 5)) else (if m < 94 then (if m < 93 then 4 else 3) else (if m < 95 then 2 else 1)))) else (if m < 103 then (if m < 99 then (if m < 97 then 0 else (if m < 98 then (-1) else (-2))) else (if m < 101 then (if m < 100 then (-3) else (-4)) else (if m < 102 then (-5) else (-5)))) else (if m < 106 then (if m < 104 then (-5) else (if m < 105 then (-5) else (-5))) else (if m < 108 then (if m < 107 then (-5) else (-5)) else (if m < 109 then (-5) else (-5)))))))) else (if m < 165 then (if m < 137 then (if m < 123 then (if m < 116 then (if m < 113 then (if m < 111 then (-5) else (if m < 112 then (-5) else (-4))) else (if m < 114 then (-3) else (if m < 115 then (-2) else (-1)))) else (if m < 119 then (if m < 117 then 0 else (if m < 118 then 1 else 2)) else (if m < 121 then (if m < 120 then 3 else 4) else (if m < 122 then 5 else 6)))) else (if m < 130 then (if m < 126 then (if m < 124 then 6 else (if m < 125 then 6 else 6)) else (if m < 128 then (if m < 127 then 6 else 6) else (if m < 129 then 6 else 6))) else (if m < 133 then (if m < 131 then 6 else (if m < 132 then 6 else 6)) else (if m < 135 then (if m < 134 then 6 else 5) else (if m < 136 then 4 else 3))))) else (if m < 151 then (if m < 144 then (if m < 140 then (if m < 138 then 2 else (if m < 139 then 1 else 0)) else (if m < 142 then (if m < 141 then (-1) else (-2)) else (if m < 143 then (-3) else (-4)))) else (if m < 147 then (if m < 145 then (-5) else (if m < 146 then (-6) else (-6))) else (if m < 149 then (if m < 148 then (-6) else (-6)) else (if m < 150 then (-6) else (-6))))) else (if m < 158 then (if m < 154 then (if m < 152 then (-6) else (if m < 153 then (-6) else (-6))) else (if m < 156 then (if m < 155 then (-6) else (-6)) else (if m < 157 then (-6) else (-6)))) else (if m < 161 then (if m < 159 then (-5) else (if m < 160 then (-4) else (-3))) else (if m < 163 then (if m < 162 then (-2) else (-1)) else (if m < 164 then 0 else 1)))))) else (if m < 193 then (if m < 179 then (if m < 172 then (if m < 168 then (if m < 166 then 2 else (if m < 167 then 3 else 4)) else (if m < 170 then (if m < 169 then 5 else 6) else (if m < 171 then 7 else 7))) else (if m < 175 then (if m < 173 then 7 else (if m < 174 then 7 else 7)) else (if m < 177 then (if m < 176 then 7 else 7) else (if m < 178 then 7 else 7)))) else (if m < 186 then (if m < 182 then (if m < 180 then 7 else (if m < 181 then 7 else 7)) else (if m < 184 then (if m < 183 then 7 else 7) else (if m < 185 then 6 else 5))) else (if m < 189 then (if m < 187 then 4 else (if m < 188 then 3 else 2)) else (if m < 191 then (if m < 190 then 1 else 0) else (if m < 192 then (-1) else (-2)))))) else (if m < 207 then (if m < 200 then (if m < 196 then (if m < 194 then (-3) else (if m < 195 then (-4) else (-5))) else (if m < 198 then (if m < 197 then (-6) else (-7)) else (if m < 199 then (-7) else (-7)))) else (if m < 203 then (if m < 201 then (-7) else (if m < 202 then (-7) else (-7))) else (if m < 205 then (if m < 204 then (-7) else (-7)) else (if m < 206 then (-7) else (-7))))) else (if m < 214 then (if m < 210 then (if m < 208 then (-7) else (if m < 209 then (-7) else (-7))) else (if m < 212 then (if m < 211 then (-7) else (-7)) else (if m < 213 then (-6) else (-5)))) else (if m < 217 then (if m < 215 then (-4) else (if m < 216 then (-3) else (-2))) else (if m < 219 then (if m < 218 then (-1) else 0) else (if m < 220 then 1 else 2)))))))) else (if m < 331 then (if m < 276 then (if m < 248 then (if m < 234 then (if m < 227 then (if m < 224 then (if m < 222 then 3 else (if m < 223 then 4 else 5)) else (if m < 225 then 6 else (if m < 226 then 7 else 8))) else (if m < 230 then (if m < 228 then 8 else (if m < 229 then 8 else 8)) else (if m < 232 then (if m < 231 then 8 else 8) else (if m < 233 then 8 else 8)))) else (if m < 241 then (if m < 237 then (if m < 235 then 8 else (if m < 236 then 8 else 8)) else (if m < 239 then (if m < 238 then 8 else 8) else (if m < 240 then 8 else 8))) else (if m < 244 then (if m < 242 then 8 else (if m < 243 then 7 else 6)) else (if m < 246 then (if m < 245 then 5 else 4) else (if m < 247 then 3 else 2))))) else (if m < 262 then (if m < 255 then (if m < 251 then (if m < 249 then 1 else (if m < 250 then 0 else (-1))) else (if m < 253 then (if m < 252 then (-2) else (-3)) else (if m < 254 then (-4) else (-5)))) else (if m < 258 then (if m < 256 then (-6) else (if m < 257 then (-7) else (-8))) else (if m < 260 then (if m < 259 then (-8) else (-8)) else (if m < 261 then (-8) else (-8))))) else (if m < 269 then (if m < 265 then (if m < 263 then (-8) else (if m < 264 then (-8) else (-8))) else (if m < 267 then (if m < 266 then (-8) else (-8)) else (if m < 268 then (-8) else (-8)))) else (if m < 272 then (if m < 270 then (-8) else (if m < 271 then (-8) else (-8))) else (if m < 274 then (if m < 273 then (-8) else (-8)) else (if m < 275 then (-7) else (-6))))))) else (if m < 303 then (if m < 289 then (if m < 282 then (if m < 279 then (if m < 277 then (-5) else (if m < 278 then (-4) else (-3))) else (if m < 280 then (-2) else (if m < 281 then (-1) else 0))) else (if m < 285 then (if m < 283 then 1 else (if m < 284 then 2 else 3)) else (if m < 287 then (if m < 286 then 4 else 5) else (if m < 288 then 6 else 7)))) else (if m < 296 then (if m < 292 then (if m < 290 then 8 else (if m < 291 then 9 else 9)) else (if m < 294 then (if m < 293 then 9 else 9) else (if m < 295 then 9 else 9))) else (if m < 299 then (if m < 297 then 9 else (if m < 298 then 9 else 9)) else (if m < 301 then (if m < 300 then 9 else 9) else (if m < 302 then 9 else 9))))) else (if m < 317 then (if m < 310 then (if m < 306 then (if m < 304 then 9 else (if m < 305 then 9 else 9)) else (if m < 308 then (if m < 307 then 9 else 9) else (if m < 309 then 8 else 7))) else (if m < 313 then (if m < 311 then 6 else (if m < 312 then 5 else 4)) else (if m < 315 then (if m < 314 then 3 else 2) else (if m < 316 then 1 else 0)))) else (if m < 324 then (if m < 320 then (if m < 318 then (-1) else (if m < 319 then (-2) else (-3))) else (if m < 322 then (if m < 321 then (-4) else (-5)) else (if m < 323 then (-6) else (-7)))) else (if m < 327 then (if m < 325 then (-8) else (if m < 326 then (-9) else (-9))) else (if m < 329 then (if m < 328 then (-9) else (-9)) else (if m < 330 then (-9) else (-9)))))))) else (if m < 386 then (if m < 358 then (if m < 344 then (if m < 337 then (if m < 334 then (if m < 332 then (-9) else (if m < 333 then (-9) else (-9))) else (if m < 335 then (-9) else (if m < 336 then (-9) else (-9)))) else (if m < 340 then (if m < 338 then (-9) else (if m < 339 then (-9) else (-9))) else (if m < 342 then (if m < 341 then (-9) else (-9)) else (if m < 343 then (-9) else (-9))))) else (if m < 351 then (if m < 347 then (if m < 345 then (-8) else (if m < 346 then (-7) else (-6))) else (if m < 349 then (if m < 348 then (-5) else (-4)) else (if m < 350 then (-3) else (-2)))) else (if m < 354 then (if m < 352 then (-1) else (if m < 353 then 0 else 1)) else (if m < 356 then (if m < 355 then 2 else 3) else (if m < 357 then 4 else 5))))) else (if m < 372 then (if m < 365 then (if m < 361 then (if m < 359 then 6 else (if m < 360 then 7 else 8)) else (if m < 363 then (if m < 362 then 9 else 10) else (if m < 364 then 10 else 10))) else (if m < 368 then (if m < 366 then 10 else (if m < 367 then 10 else 10)) else (if m < 370 then (if m < 369 then 10 else 10) else (if m < 371 then 10 else 10)))) else (if m < 379 then (if m < 375 then (if m < 373 then 10 else (if m < 374 then 10 else 10)) else (if m < 377 then (if m < 376 then 10 else 10) else (if m < 378 then 10 else 10))) else (if m < 382 then (if m < 380 then 10 else (if m < 381 then 10 else 10)) else (if m < 384 then (if m < 383 then 9 else 8) else (if m < 385 then 7 else 6)))))) else (if m < 414 then (if m < 400 then (if m < 393 then (if m < 389 then (if m < 387 then 5 else (if m < 388 then 4 else 3)) else (if m < 391 then (if m < 390 then 2 else 1) else (if m < 392 then 0 else (-1)))) else (if m < 396 then (if m < 394 then (-2) else (if m < 395 then (-3) else (-4))) else (if m < 398 then (if m < 397 then (-5) else (-6)) else (if m < 399 then (-7) else (-8))))) else (if m < 407 then (if m < 403 then (if m < 401 then (-9) else (if m < 402 then (-10) else (-10))) else (if m < 405 then (if m < 404 then (-10) else (-10)) else (if m < 406 then (-10) else (-10)))) else (if m < 410 then (if m < 408 then (-10) else (if m < 409 then (-10) else (-10))) else (if m < 412 then (if m < 411 then (-10) else (-10)) else (if m < 413 then (-10) else (-10)))))) else (if m < 428 then (if m < 421 then (if m < 417 then (if m < 415 then (-10) else (if m < 416 then (-10) else (-10))) else (if m < 419 then (if m < 418 then (-10) else (-10)) else (if m < 420 then (-10) else (-10)))) else (if m < 424 then (if m < 422 then (-10) else (if m < 423 then (-9) else (-8))) else (if m < 426 then (if m < 425 then (-7) else (-6)) else (if m < 427 then (-5) else (-4))))) else (if m < 435 then (if m < 431 then (if m < 429 then (-3) else (if m < 430 then (-2) else (-1))) else (if m < 433 then (if m < 432 then 0 else 1) else (if m < 434 then 2 else 3))) else (if m < 438 then (if m < 436 then 4 else (if m < 437 then 5 else 6)) else (if m < 440 then (if m < 439 then 7 else 8) else (if m < 441 then 9 else 10))))))))) else 0

def py (m : ℕ) : ℤ :=
  if m < 442 then (if m < 221 then (if m < 110 then (if m < 55 then (if m < 27 then (if m < 13 then (if m < 6 then (if m < 3 then (if m < 1 then 0 else (if m < 2 then 0 else 0)) else (if m < 4 then 1 else (if m < 5 then 1 else 1))) else (if m < 9 then (if m < 7 then 0 else (if m < 8 then (-1) else (-1))) else (if m < 11 then (if m < 10 then (-1) else (-1)) else (if m < 12 then 0 else 1)))) else (if m < 20 then (if m < 16 then (if m < 14 then 2 else (if m < 15 then 2 else 2)) else (if m < 18 then (if m < 17 then 2 else 2) else (if m < 19 then 1 else 0))) else (if m < 23 then (if m < 21 then (-1) else (if m < 22 then (-2) else (-2))) else (if m < 25 then (if m < 24 then (-2) else (-2)) else (if m < 26 then (-2) else (-2)))))) else (if m < 41 then (if m < 34 then (if m < 30 then (if m < 28 then (-1) else (if m < 29 then 0 else 1)) else (if m < 32 then (if m < 31 then 2 else 3) else (if m < 33 then 3 else 3))) else (if m < 37 then (if m < 35 then 3 else (if m < 36 then 3 else 3)) else (if m < 39 then (if m < 38 then 3 else 2) else (if m < 40 then 1 else 0)))) else (if m < 48 then (if m < 44 then (if m < 42 then (-1) else (if m < 43 then (-2) else (-3))) else (if m < 46 then (if m < 45 then (-3) else (-3)) else (if m < 47 then (-3) else (-3)))) else (if m < 51 then (if m < 49 then (-3) else (if m < 50 then (-3) else (-3))) else (if m < 53 then (if m < 52 then (-2) else (-1)) else (if m < 54 then 0 else 1)))))) else (if m < 82 then (if m < 68 then (if m < 61 then (if m < 58 then (if m < 56 then 2 else (if m < 57 then 3 else 4)) else (if m < 59 then 4 else (if m < 60 then 4 else 4))) else (if m < 64 then (if m < 62 then 4 else (if m < 63 then 4 else 4)) else (if m < 66 then (if m < 65 then 4 else 4) else (if m < 67 then 3 else 2)))) else (if m < 75 then (if m < 71 then (if m < 69 then 1 else (if m < 70 then 0 else (-1))) else (if m < 73 then (if m < 72 then (-2) else (-3)) else (if m < 74 then (-4) else (-4)))) else (if m < 78 then (if m < 76 then (-4) else (if m < 77 then (-4) else (-4))) else (if m < 80 then (if m < 79 then (-4) else (-4)) else (if m < 81 then (-4) else (-4)))))) else (if m < 96 then (if m < 89 then (if m < 85 then (if m < 83 then (-4) else (if m < 84 then (-3) else (-2))) else (if m < 87 then (if m < 86 then (-1) else 0) else (if m < 88 then 1 else 2))) else (if m < 92 then (if m < 90 then 3 else (if m < 91 then 4 else 5)) else (if m < 94 then (if m < 93 then 5 else 5) else (if m < 95 then 5 else 5)))) else (if m < 103 then (if m < 99 then (if m < 97 then 5 else (if m < 98 then 5 else 5)) else (if m < 101 then (if m < 100 then 5 else 5) else (if m < 102 then 5 else 4))) else (if m < 106 then (if m < 104 then 3 else (if m < 105 then 2 else 1)) else (if m < 108 then (if m < 107 then 0 else (-1)) else (if m < 109 then (-2) else (-3)))))))) else (if m < 165 then (if m < 137 then (if m < 123 then (if m < 116 then (if m < 113 then (if m < 111 then (-4) else (if m < 112 then (-5) else (-5))) else (if m < 114 then (-5) else (if m < 115 then (-5) else (-5)))) else (if m < 119 then (if m < 117 then (-5) else (if m < 118 then (-5) else (-5))) else (if m < 121 then (if m < 120 then (-5) else (-5)) else (if m < 122 then (-5) else (-5))))) else (if m < 130 then (if m < 126 then (if m < 124 then (-4) else (if m < 125 then (-3) else (-2))) else (if m < 128 then (if m < 127 then (-1) else 0) else (if m < 129 then 1 else 2))) else (if m < 133 then (if m < 131 then 3 else (if m < 132 then 4 else 5)) else (if m < 135 then (if m < 134 then 6 else 6) else (if m < 136 then 6 else 6))))) else (if m < 151 then (if m < 144 then (if m < 140 then (if m < 138 then 6 else (if m < 139 then 6 else 6)) else (if m < 142 then (if m < 141 then 6 else 6) else (if m < 143 then 6 else 6))) else (if m < 147 then (if m < 145 then 6 else (if m < 146 then 6 else 5)) else (if m < 149 then (if m < 148 then 4 else 3) else (if m < 150 then 2 else 1)))) else (if m < 158 then (if m < 154 then (if m < 152 then 0 else (if m < 153 then (-1) else (-2))) else (if m < 156 then (if m < 155 then (-3) else (-4)) else (if m < 157 then (-5) else (-6)))) else (if m < 161 then (if m < 159 then (-6) else (if m < 160 then (-6) else (-6))) else (if m < 163 then (if m < 162 then (-6) else (-6)) else (if m < 164 then (-6) else (-6))))))) else (if m < 193 then (if m < 179 then (if m < 172 then (if m < 168 then (if m < 166 then (-6) else (if m < 167 then (-6) else (-6))) else (if m < 170 then (if m < 169 then (-6) else (-6)) else (if m < 171 then (-6) else (-5)))) else (if m < 175 then (if m < 173 then (-4) else (if m < 174 then (-3) else (-2))) else (if m < 177 then (if m < 176 then (-1) else 0) else (if m < 178 then 1 else 2)))) else (if m < 186 then (if m < 182 then (if m < 180 then 3 else (if m < 181 then 4 else 5)) else (if m < 184 then (if m < 183 then 6 else 7) else (if m < 185 then 7 else 7))) else (if m < 189 then (if m < 187 then 7 else (if m < 188 then 7 else 7)) else (if m < 191 then (if m < 190 then 7 else 7) else (if m < 192 then 7 else 7))))) else (if m < 207 then (if m < 200 then (if m < 196 then (if m < 194 then 7 else (if m < 195 then 7 else 7)) else (if m < 198 then (if m < 197 then 7 else 7) else (if m < 199 then 6 else 5))) else (if m < 203 then (if m < 201 then 4 else (if m < 202 then 3 else 2)) else (if m < 205 then (if m < 204 then 1 else 0) else (if m < 206 then (-1) else (-2))))) else (if m < 214 then (if m < 210 then (if m < 208 then (-3) else (if m < 209 then (-4) else (-5))) else (if m < 212 then (if m < 211 then (-6) else (-7)) else (if m < 213 then (-7) else (-7)))) else (if m < 217 then (if m < 215 then (-7) else (if m < 216 then (-7) else (-7))) else (if m < 219 then (if m < 218 then (-7) else (-7)) else (if m < 220 then (-7) else (-7))))))))) else (if m < 331 then (if m < 276 then (if m < 248 then (if m < 234 then (if m < 227 then (if m < 224 then (if m < 222 then (-7) else (if m < 223 then (-7) else (-7))) else (if m < 225 then (-7) else (if m < 226 then (-7) else (-7)))) else (if m < 230 then (if m < 228 then (-6) else (if m < 229 then (-5) else (-4))) else (if m < 232 then (if m < 231 then (-3) else (-2)) else (if m < 233 then (-1) else 0)))) else (if m < 241 then (if m < 237 then (if m < 235 then 1 else (if m < 236 then 2 else 3)) else (if m < 239 then (if m < 238 then 4 else 5) else (if m < 240 then 6 else 7))) else (if m < 244 then (if m < 242 then 8 else (if m < 243 then 8 else 8)) else (if m < 246 then (if m < 245 then 8 else 8) else (if m < 247 then 8 else 8))))) else (if m < 262 then (if m < 255 then (if m < 251 then (if m < 249 then 8 else (if m < 250 then 8 else 8)) else (if m < 253 then (if m < 252 then 8 else 8) else (if m < 254 then 8 else 8))) else (if m < 258 then (if m < 256 then 8 else (if m < 257 then 8 else 8)) else (if m < 260 then (if m < 259 then 7 else 6) else (if m < 261 then 5 else 4)))) else (if m < 269 then (if m < 265 then (if m < 263 then 3 else (if m < 264 then 2 else 1)) else (if m < 267 then (if m < 266 then 0 else (-1)) else (if m < 268 then (-2) else (-3)))) else (if m < 272 then (if m < 270 then (-4) else (if m < 271 then (-5) else (-6))) else (if m < 274 then (if m < 273 then (-7) else (-8)) else (if m < 275 then (-8) else (-8))))))) else (if m < 303 then (if m < 289 then (if m < 282 then (if m < 279 then (if m < 277 then (-8) else (if m < 278 then (-8) else (-8))) else (if m < 280 then (-8) else (if m < 281 then (-8) else (-8)))) else (if m < 285 then (if m < 283 then (-8) else (if m < 284 then (-8) else (-8))) else (if m < 287 then (if m < 286 then (-8) else (-8)) else (if m < 288 then (-8) else (-8))))) else (if m < 296 then (if m < 292 then (if m < 290 then (-8) else (if m < 291 then (-8) else (-7))) else (if m < 294 then (if m < 293 then (-6) else (-5)) else (if m < 295 then (-4) else (-3)))) else (if m < 299 then (if m < 297 then (-2) else (if m < 298 then (-1) else 0)) else (if m < 301 then (if m < 300 then 1 else 2) else (if m < 302 then 3 else 4))))) else (if m < 317 then (if m < 310 then (if m < 306 then (if m < 304 then 5 else (if m < 305 then 6 else 7)) else (if m < 308 then (if m < 307 then 8 else 9) else (if m < 309 then 9 else 9))) else (if m < 313 then (if m < 311 then 9 else (if m < 312 then 9 else 9)) else (if m < 315 then (if m < 314 then 9 else 9) else (if m < 316 then 9 else 9)))) else (if m < 324 then (if m < 320 then (if m < 318 then 9 else (if m < 319 then 9 else 9)) else (if m < 322 then (if m < 321 then 9 else 9) else (if m < 323 then 9 else 9))) else (if m < 327 then (if m < 325 then 9 else (if m < 326 then 9 else 8)) else (if m < 329 then (if m < 328 then 7 else 6) else (if m < 330 then 5 else 4))))))) else (if m < 386 then (if m < 358 then (if m < 344 then (if m < 337 then (if m < 334 then (if m < 332 then 3 else (if m < 333 then 2 else 1)) else (if m < 335 then 0 else (if m < 336 then (-1) else (-2)))) else (if m < 340 then (if m < 338 then (-3) else (if m < 339 then (-4) else (-5))) else (if m < 342 then (if m < 341 then (-6) else (-7)) else (if m < 343 then (-8) else (-9))))) else (if m < 351 then (if m < 347 then (if m < 345 then (-9) else (if m < 346 then (-9) else (-9))) else (if m < 349 then (if m < 348 then (-9) else (-9)) else (if m < 350 then (-9) else (-9)))) else (if m < 354 then (if m < 352 then (-9) else (if m < 353 then (-9) else (-9))) else (if m < 356 then (if m < 355 then (-9) else (-9)) else (if m < 357 then (-9) else (-9)))))) else (if m < 372 then (if m < 365 then (if m < 361 then (if m < 359 then (-9) else (if m < 360 then (-9) else (-9))) else (if m < 363 then (if m < 362 then (-9) else (-9)) else (if m < 364 then (-8) else (-7)))) else (if m < 368 then (if m < 366 then (-6) else (if m < 367 then (-5) else (-4))) else (if m < 370 then (if m < 369 then (-3) else (-2)) else (if m < 371 then (-1) else 0)))) else (if m < 379 then (if m < 375 then (if m < 373 then 1 else (if m < 374 then 2 else 3)) else (if m < 377 then (if m < 376 then 4 else 5) else (if m < 378 then 6 else 7))) else (if m < 382 then (if m < 380 then 8 else (if m < 381 then 9 else 10)) else (if m < 384 then (if m < 383 then 10 else 10) else (if m < 385 then 10 else 10)))))) else (if m < 414 then (if m < 400 then (if m < 393 then (if m < 389 then (if m < 387 then 10 else (if m < 388 then 10 else 10)) else (if m < 391 then (if m < 390 then 10 else 10) else (if m < 392 then 10 else 10))) else (if m < 396 then (if m < 394 then 10 else (if m < 395 then 10 else 10)) else (if m < 398 then (if m < 397 then 10 else 10) else (if m < 399 then 10 else 10)))) else (if m < 407 then (if m < 403 then (if m < 401 then 10 else (if m < 402 then 10 else 9)) else (if m < 405 then (if m < 404 then 8 else 7) else (if m < 406 then 6 else 5))) else (if m < 410 then (if m < 408 then 4 else (if m < 409 then 3 else 2)) else (if m < 412 then (if m < 411 then 1 else 0) else (if m < 413 then (-1) else (-2)))))) else (if m < 428 then (if m < 421 then (if m < 417 then (if m < 415 then (-3) else (if m < 416 then (-4) else (-5))) else (if m < 419 then (if m < 418 then (-6) else (-7)) else (if m < 420 then (-8) else (-9)))) else (if m < 424 then (if m < 422 then (-10) else (if m < 423 then (-10) else (-10))) else (if m < 426 then (if m < 425 then (-10) else (-10)) else (if m < 427 then (-10) else (-10))))) else (if m < 435 then (if m < 431 then (if m < 429 then (-10) else (if m < 430 then (-10) else (-10))) else (if m < 433 then (if m < 432 then (-10) else (-10)) else (if m < 434 then (-10) else (-10)))) else (if m < 438 then (if m < 436 then (-10) else (if m < 437 then (-10) else (-10))) else (if m < 440 then (if m < 439 then (-10) else (-10)) else (if m < 441 then (-10) else (-10)))))))))) else 0

lemma pos_eq_0 : pos 0 = (0, 0) := by decide +kernel
lemma pos_eq_1 : pos 1 = (0, 0) := by decide +kernel


def adjB (m n : ℕ) : Bool :=
  m != n && (px m - px n).natAbs ≤ 1 && (py m - py n).natAbs ≤ 1

set_option maxHeartbeats 4000000 in
lemma pxok_0 : ∀ m : ℕ, 0 ≤ m → m ≤ 39 → (pos m).1 = px m ∧ (pos m).2 = py m := by
  intro m h1 h2
  interval_cases m
  · rw [pos_eq_0]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_1]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_2]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_3]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_4]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_5]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_6]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_7]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_8]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_9]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_10]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_11]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_12]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_13]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_14]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_15]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_16]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_17]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_18]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_19]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_20]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_21]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_22]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_23]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_24]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_25]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_26]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_27]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_28]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_29]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_30]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_31]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_32]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_33]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_34]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_35]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_36]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_37]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_38]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_39]; exact ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000 in
lemma pxok_40 : ∀ m : ℕ, 40 ≤ m → m ≤ 79 → (pos m).1 = px m ∧ (pos m).2 = py m := by
  intro m h1 h2
  interval_cases m
  · rw [pos_eq_40]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_41]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_42]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_43]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_44]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_45]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_46]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_47]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_48]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_49]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_50]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_51]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_52]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_53]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_54]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_55]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_56]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_57]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_58]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_59]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_60]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_61]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_62]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_63]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_64]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_65]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_66]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_67]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_68]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_69]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_70]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_71]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_72]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_73]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_74]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_75]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_76]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_77]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_78]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_79]; exact ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000 in
lemma pxok_80 : ∀ m : ℕ, 80 ≤ m → m ≤ 119 → (pos m).1 = px m ∧ (pos m).2 = py m := by
  intro m h1 h2
  interval_cases m
  · rw [pos_eq_80]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_81]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_82]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_83]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_84]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_85]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_86]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_87]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_88]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_89]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_90]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_91]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_92]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_93]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_94]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_95]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_96]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_97]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_98]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_99]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_100]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_101]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_102]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_103]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_104]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_105]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_106]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_107]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_108]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_109]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_110]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_111]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_112]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_113]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_114]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_115]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_116]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_117]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_118]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_119]; exact ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000 in
lemma pxok_120 : ∀ m : ℕ, 120 ≤ m → m ≤ 159 → (pos m).1 = px m ∧ (pos m).2 = py m := by
  intro m h1 h2
  interval_cases m
  · rw [pos_eq_120]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_121]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_122]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_123]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_124]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_125]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_126]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_127]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_128]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_129]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_130]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_131]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_132]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_133]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_134]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_135]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_136]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_137]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_138]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_139]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_140]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_141]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_142]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_143]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_144]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_145]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_146]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_147]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_148]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_149]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_150]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_151]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_152]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_153]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_154]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_155]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_156]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_157]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_158]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_159]; exact ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000 in
lemma pxok_160 : ∀ m : ℕ, 160 ≤ m → m ≤ 199 → (pos m).1 = px m ∧ (pos m).2 = py m := by
  intro m h1 h2
  interval_cases m
  · rw [pos_eq_160]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_161]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_162]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_163]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_164]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_165]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_166]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_167]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_168]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_169]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_170]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_171]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_172]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_173]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_174]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_175]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_176]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_177]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_178]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_179]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_180]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_181]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_182]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_183]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_184]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_185]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_186]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_187]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_188]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_189]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_190]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_191]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_192]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_193]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_194]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_195]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_196]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_197]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_198]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_199]; exact ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000 in
lemma pxok_200 : ∀ m : ℕ, 200 ≤ m → m ≤ 239 → (pos m).1 = px m ∧ (pos m).2 = py m := by
  intro m h1 h2
  interval_cases m
  · rw [pos_eq_200]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_201]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_202]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_203]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_204]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_205]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_206]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_207]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_208]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_209]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_210]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_211]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_212]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_213]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_214]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_215]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_216]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_217]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_218]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_219]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_220]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_221]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_222]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_223]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_224]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_225]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_226]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_227]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_228]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_229]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_230]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_231]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_232]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_233]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_234]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_235]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_236]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_237]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_238]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_239]; exact ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000 in
lemma pxok_240 : ∀ m : ℕ, 240 ≤ m → m ≤ 279 → (pos m).1 = px m ∧ (pos m).2 = py m := by
  intro m h1 h2
  interval_cases m
  · rw [pos_eq_240]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_241]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_242]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_243]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_244]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_245]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_246]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_247]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_248]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_249]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_250]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_251]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_252]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_253]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_254]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_255]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_256]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_257]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_258]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_259]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_260]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_261]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_262]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_263]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_264]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_265]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_266]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_267]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_268]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_269]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_270]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_271]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_272]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_273]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_274]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_275]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_276]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_277]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_278]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_279]; exact ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000 in
lemma pxok_280 : ∀ m : ℕ, 280 ≤ m → m ≤ 319 → (pos m).1 = px m ∧ (pos m).2 = py m := by
  intro m h1 h2
  interval_cases m
  · rw [pos_eq_280]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_281]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_282]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_283]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_284]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_285]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_286]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_287]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_288]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_289]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_290]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_291]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_292]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_293]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_294]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_295]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_296]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_297]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_298]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_299]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_300]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_301]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_302]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_303]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_304]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_305]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_306]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_307]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_308]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_309]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_310]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_311]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_312]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_313]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_314]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_315]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_316]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_317]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_318]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_319]; exact ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000 in
lemma pxok_320 : ∀ m : ℕ, 320 ≤ m → m ≤ 359 → (pos m).1 = px m ∧ (pos m).2 = py m := by
  intro m h1 h2
  interval_cases m
  · rw [pos_eq_320]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_321]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_322]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_323]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_324]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_325]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_326]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_327]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_328]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_329]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_330]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_331]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_332]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_333]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_334]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_335]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_336]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_337]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_338]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_339]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_340]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_341]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_342]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_343]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_344]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_345]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_346]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_347]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_348]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_349]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_350]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_351]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_352]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_353]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_354]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_355]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_356]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_357]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_358]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_359]; exact ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000 in
lemma pxok_360 : ∀ m : ℕ, 360 ≤ m → m ≤ 399 → (pos m).1 = px m ∧ (pos m).2 = py m := by
  intro m h1 h2
  interval_cases m
  · rw [pos_eq_360]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_361]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_362]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_363]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_364]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_365]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_366]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_367]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_368]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_369]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_370]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_371]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_372]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_373]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_374]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_375]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_376]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_377]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_378]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_379]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_380]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_381]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_382]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_383]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_384]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_385]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_386]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_387]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_388]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_389]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_390]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_391]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_392]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_393]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_394]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_395]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_396]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_397]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_398]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_399]; exact ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000 in
lemma pxok_400 : ∀ m : ℕ, 400 ≤ m → m ≤ 439 → (pos m).1 = px m ∧ (pos m).2 = py m := by
  intro m h1 h2
  interval_cases m
  · rw [pos_eq_400]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_401]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_402]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_403]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_404]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_405]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_406]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_407]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_408]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_409]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_410]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_411]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_412]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_413]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_414]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_415]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_416]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_417]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_418]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_419]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_420]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_421]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_422]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_423]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_424]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_425]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_426]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_427]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_428]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_429]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_430]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_431]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_432]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_433]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_434]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_435]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_436]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_437]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_438]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_439]; exact ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000 in
lemma pxok_440 : ∀ m : ℕ, 440 ≤ m → m ≤ 441 → (pos m).1 = px m ∧ (pos m).2 = py m := by
  intro m h1 h2
  interval_cases m
  · rw [pos_eq_440]; exact ⟨rfl, rfl⟩
  · rw [pos_eq_441]; exact ⟨rfl, rfl⟩

lemma pos_px (m : ℕ) (hm : m ≤ 441) : (pos m).1 = px m ∧ (pos m).2 = py m := by
  by_cases h_0 : m ≤ 39
  · exact pxok_0 m (by omega) h_0
  by_cases h_40 : m ≤ 79
  · exact pxok_40 m (by omega) h_40
  by_cases h_80 : m ≤ 119
  · exact pxok_80 m (by omega) h_80
  by_cases h_120 : m ≤ 159
  · exact pxok_120 m (by omega) h_120
  by_cases h_160 : m ≤ 199
  · exact pxok_160 m (by omega) h_160
  by_cases h_200 : m ≤ 239
  · exact pxok_200 m (by omega) h_200
  by_cases h_240 : m ≤ 279
  · exact pxok_240 m (by omega) h_240
  by_cases h_280 : m ≤ 319
  · exact pxok_280 m (by omega) h_280
  by_cases h_320 : m ≤ 359
  · exact pxok_320 m (by omega) h_320
  by_cases h_360 : m ≤ 399
  · exact pxok_360 m (by omega) h_360
  by_cases h_400 : m ≤ 439
  · exact pxok_400 m (by omega) h_400
  exact pxok_440 m (by omega) hm

lemma abs_natAbs (a b : ℤ) : |a - b| ≤ 1 ↔ (a - b).natAbs ≤ 1 := by
  have h : ((a - b).natAbs : ℤ) = |a - b| := (Int.abs_eq_natAbs _).symm
  omega

lemma adj_iff_adjB (m n : ℕ) (hm : m ≤ 441) (hn : n ≤ 441) : adj m n ↔ adjB m n = true := by
  obtain ⟨hx1, hy1⟩ := pos_px m hm
  obtain ⟨hx2, hy2⟩ := pos_px n hn
  unfold adj adjB
  rw [hx1, hy1, hx2, hy2]
  simp [abs_natAbs, and_assoc]
def nbT (n : ℕ) : List ℕ :=
  match n with
  | 151 => [105, 106, 107, 150, 152, 203, 204, 205]
  | 152 => [106, 107, 108, 151, 153, 204, 205, 206]
  | 153 => [107, 108, 109, 152, 154, 205, 206, 207]
  | 154 => [108, 109, 110, 153, 155, 206, 207, 208]
  | 155 => [109, 110, 111, 154, 156, 207, 208, 209]
  | 156 => [110, 111, 155, 157, 158, 208, 209, 210]
  | 157 => [111, 156, 158, 209, 210, 211, 212, 213]
  | 158 => [111, 112, 156, 157, 159, 212, 213, 214]
  | 159 => [111, 112, 113, 158, 160, 213, 214, 215]
  | 160 => [112, 113, 114, 159, 161, 214, 215, 216]
  | 161 => [113, 114, 115, 160, 162, 215, 216, 217]
  | 162 => [114, 115, 116, 161, 163, 216, 217, 218]
  | 163 => [115, 116, 117, 162, 164, 217, 218, 219]
  | 164 => [116, 117, 118, 163, 165, 218, 219, 220]
  | 165 => [117, 118, 119, 164, 166, 219, 220, 221]
  | 166 => [118, 119, 120, 165, 167, 220, 221, 222]
  | 167 => [119, 120, 121, 166, 168, 221, 222, 223]
  | 168 => [120, 121, 122, 167, 169, 222, 223, 224]
  | 169 => [121, 122, 168, 170, 171, 223, 224, 225]
  | 170 => [122, 169, 171, 224, 225, 226, 227, 228]
  | 171 => [122, 123, 169, 170, 172, 227, 228, 229]
  | 172 => [122, 123, 124, 171, 173, 228, 229, 230]
  | 173 => [123, 124, 125, 172, 174, 229, 230, 231]
  | 174 => [124, 125, 126, 173, 175, 230, 231, 232]
  | 175 => [125, 126, 127, 174, 176, 231, 232, 233]
  | 176 => [126, 127, 128, 175, 177, 232, 233, 234]
  | 177 => [127, 128, 129, 176, 178, 233, 234, 235]
  | 178 => [128, 129, 130, 177, 179, 234, 235, 236]
  | 179 => [129, 130, 131, 178, 180, 235, 236, 237]
  | 180 => [130, 131, 132, 179, 181, 236, 237, 238]
  | 181 => [131, 132, 133, 180, 182, 237, 238, 239]
  | 182 => [132, 133, 181, 183, 184, 238, 239, 240]
  | 183 => [133, 182, 184, 239, 240, 241, 242, 243]
  | 184 => [133, 134, 182, 183, 185, 242, 243, 244]
  | 185 => [133, 134, 135, 184, 186, 243, 244, 245]
  | 186 => [134, 135, 136, 185, 187, 244, 245, 246]
  | 187 => [135, 136, 137, 186, 188, 245, 246, 247]
  | 188 => [136, 137, 138, 187, 189, 246, 247, 248]
  | 189 => [137, 138, 139, 188, 190, 247, 248, 249]
  | 190 => [138, 139, 140, 189, 191, 248, 249, 250]
  | 191 => [139, 140, 141, 190, 192, 249, 250, 251]
  | 192 => [140, 141, 142, 191, 193, 250, 251, 252]
  | 193 => [141, 142, 143, 192, 194, 251, 252, 253]
  | 194 => [142, 143, 144, 193, 195, 252, 253, 254]
  | 195 => [143, 144, 145, 194, 196, 253, 254, 255]
  | 196 => [144, 145, 195, 197, 198, 254, 255, 256]
  | 197 => [145, 196, 198, 255, 256, 257, 258, 259]
  | 198 => [145, 146, 196, 197, 199, 258, 259, 260]
  | 199 => [145, 146, 147, 198, 200, 259, 260, 261]
  | 200 => [146, 147, 148, 199, 201, 260, 261, 262]
  | 201 => [147, 148, 149, 200, 202, 261, 262, 263]
  | 202 => [148, 149, 150, 201, 203, 262, 263, 264]
  | 203 => [149, 150, 151, 202, 204, 263, 264, 265]
  | 204 => [150, 151, 152, 203, 205, 264, 265, 266]
  | 205 => [151, 152, 153, 204, 206, 265, 266, 267]
  | 206 => [152, 153, 154, 205, 207, 266, 267, 268]
  | 207 => [153, 154, 155, 206, 208, 267, 268, 269]
  | 208 => [154, 155, 156, 207, 209, 268, 269, 270]
  | 209 => [155, 156, 157, 208, 210, 269, 270, 271]
  | 210 => [156, 157, 209, 211, 212, 270, 271, 272]
  | 211 => [157, 210, 212, 271, 272, 273, 274, 275]
  | 212 => [157, 158, 210, 211, 213, 274, 275, 276]
  | 213 => [157, 158, 159, 212, 214, 275, 276, 277]
  | 214 => [158, 159, 160, 213, 215, 276, 277, 278]
  | 215 => [159, 160, 161, 214, 216, 277, 278, 279]
  | 216 => [160, 161, 162, 215, 217, 278, 279, 280]
  | 217 => [161, 162, 163, 216, 218, 279, 280, 281]
  | 218 => [162, 163, 164, 217, 219, 280, 281, 282]
  | 219 => [163, 164, 165, 218, 220, 281, 282, 283]
  | 220 => [164, 165, 166, 219, 221, 282, 283, 284]
  | 221 => [165, 166, 167, 220, 222, 283, 284, 285]
  | 222 => [166, 167, 168, 221, 223, 284, 285, 286]
  | 223 => [167, 168, 169, 222, 224, 285, 286, 287]
  | 224 => [168, 169, 170, 223, 225, 286, 287, 288]
  | 225 => [169, 170, 224, 226, 227, 287, 288, 289]
  | 226 => [170, 225, 227, 288, 289, 290, 291, 292]
  | 227 => [170, 171, 225, 226, 228, 291, 292, 293]
  | 228 => [170, 171, 172, 227, 229, 292, 293, 294]
  | 229 => [171, 172, 173, 228, 230, 293, 294, 295]
  | 230 => [172, 173, 174, 229, 231, 294, 295, 296]
  | 231 => [173, 174, 175, 230, 232, 295, 296, 297]
  | 232 => [174, 175, 176, 231, 233, 296, 297, 298]
  | 233 => [175, 176, 177, 232, 234, 297, 298, 299]
  | 234 => [176, 177, 178, 233, 235, 298, 299, 300]
  | 235 => [177, 178, 179, 234, 236, 299, 300, 301]
  | 236 => [178, 179, 180, 235, 237, 300, 301, 302]
  | 237 => [179, 180, 181, 236, 238, 301, 302, 303]
  | 238 => [180, 181, 182, 237, 239, 302, 303, 304]
  | 239 => [181, 182, 183, 238, 240, 303, 304, 305]
  | 240 => [182, 183, 239, 241, 242, 304, 305, 306]
  | 241 => [183, 240, 242, 305, 306, 307, 308, 309]
  | 242 => [183, 184, 240, 241, 243, 308, 309, 310]
  | 243 => [183, 184, 185, 242, 244, 309, 310, 311]
  | 244 => [184, 185, 186, 243, 245, 310, 311, 312]
  | 245 => [185, 186, 187, 244, 246, 311, 312, 313]
  | 246 => [186, 187, 188, 245, 247, 312, 313, 314]
  | 247 => [187, 188, 189, 246, 248, 313, 314, 315]
  | 248 => [188, 189, 190, 247, 249, 314, 315, 316]
  | 249 => [189, 190, 191, 248, 250, 315, 316, 317]
  | 250 => [190, 191, 192, 249, 251, 316, 317, 318]
  | 251 => [191, 192, 193, 250, 252, 317, 318, 319]
  | 252 => [192, 193, 194, 251, 253, 318, 319, 320]
  | 253 => [193, 194, 195, 252, 254, 319, 320, 321]
  | 254 => [194, 195, 196, 253, 255, 320, 321, 322]
  | 255 => [195, 196, 197, 254, 256, 321, 322, 323]
  | 256 => [196, 197, 255, 257, 258, 322, 323, 324]
  | 257 => [197, 256, 258, 323, 324, 325, 326, 327]
  | 258 => [197, 198, 256, 257, 259, 326, 327, 328]
  | 259 => [197, 198, 199, 258, 260, 327, 328, 329]
  | 260 => [198, 199, 200, 259, 261, 328, 329, 330]
  | 261 => [199, 200, 201, 260, 262, 329, 330, 331]
  | 262 => [200, 201, 202, 261, 263, 330, 331, 332]
  | 263 => [201, 202, 203, 262, 264, 331, 332, 333]
  | 264 => [202, 203, 204, 263, 265, 332, 333, 334]
  | 265 => [203, 204, 205, 264, 266, 333, 334, 335]
  | 266 => [204, 205, 206, 265, 267, 334, 335, 336]
  | 267 => [205, 206, 207, 266, 268, 335, 336, 337]
  | 268 => [206, 207, 208, 267, 269, 336, 337, 338]
  | 269 => [207, 208, 209, 268, 270, 337, 338, 339]
  | 270 => [208, 209, 210, 269, 271, 338, 339, 340]
  | 271 => [209, 210, 211, 270, 272, 339, 340, 341]
  | 272 => [210, 211, 271, 273, 274, 340, 341, 342]
  | 273 => [211, 272, 274, 341, 342, 343, 344, 345]
  | 274 => [211, 212, 272, 273, 275, 344, 345, 346]
  | 275 => [211, 212, 213, 274, 276, 345, 346, 347]
  | 276 => [212, 213, 214, 275, 277, 346, 347, 348]
  | 277 => [213, 214, 215, 276, 278, 347, 348, 349]
  | 278 => [214, 215, 216, 277, 279, 348, 349, 350]
  | 279 => [215, 216, 217, 278, 280, 349, 350, 351]
  | 280 => [216, 217, 218, 279, 281, 350, 351, 352]
  | 281 => [217, 218, 219, 280, 282, 351, 352, 353]
  | 282 => [218, 219, 220, 281, 283, 352, 353, 354]
  | 283 => [219, 220, 221, 282, 284, 353, 354, 355]
  | 284 => [220, 221, 222, 283, 285, 354, 355, 356]
  | 285 => [221, 222, 223, 284, 286, 355, 356, 357]
  | 286 => [222, 223, 224, 285, 287, 356, 357, 358]
  | 287 => [223, 224, 225, 286, 288, 357, 358, 359]
  | 288 => [224, 225, 226, 287, 289, 358, 359, 360]
  | 289 => [225, 226, 288, 290, 291, 359, 360, 361]
  | 290 => [226, 289, 291, 360, 361, 362, 363, 364]
  | 291 => [226, 227, 289, 290, 292, 363, 364, 365]
  | 292 => [226, 227, 228, 291, 293, 364, 365, 366]
  | 293 => [227, 228, 229, 292, 294, 365, 366, 367]
  | 294 => [228, 229, 230, 293, 295, 366, 367, 368]
  | 295 => [229, 230, 231, 294, 296, 367, 368, 369]
  | 296 => [230, 231, 232, 295, 297, 368, 369, 370]
  | 297 => [231, 232, 233, 296, 298, 369, 370, 371]
  | 298 => [232, 233, 234, 297, 299, 370, 371, 372]
  | 299 => [233, 234, 235, 298, 300, 371, 372, 373]
  | 300 => [234, 235, 236, 299, 301, 372, 373, 374]
  | _ => []

def chkN (n : ℕ) : Bool :=
  (nbT n).length == 8 && (nbT n).Nodup && (nbT n).all (fun k => decide (1 ≤ k ∧ k < 442)) &&
  (List.range 442).all (fun m => adjB m n == (nbT n).contains m)

set_option maxHeartbeats 20000000 in
lemma chk_all : (List.range 301).all (fun n => !(decide (150 < n)) || chkN n) = true := by
  decide +kernel

lemma chk_of (n : ℕ) (hlo : 150 < n) (hhi : n ≤ 300) : chkN n = true := by
  have h := List.all_eq_true.mp chk_all n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h
  rcases h with h | h
  · omega
  · exact h

lemma chk_parts (n : ℕ) (h : chkN n = true) :
    (nbT n).length = 8 ∧ (nbT n).Nodup ∧ (∀ k ∈ nbT n, 1 ≤ k ∧ k < 442) ∧
    (∀ m < 442, (adjB m n = true ↔ m ∈ nbT n)) := by
  unfold chkN at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  intro m hm
  rw [h4 m hm]
  simp

theorem OMA.solution : OMA.R_oeis_a326410_R1_H1_R1_H1_R1.H2 := by
  intro n hlo hhi
  obtain ⟨hlen, hnd, hbnd, hchk⟩ := chk_parts n (chk_of n hlo hhi)
  refine ⟨fun i => (nbT n)[i.1]'(by rw [hlen]; exact i.2), ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hval := hinj (a₁ := ⟨i.1, by rw [hlen]; exact i.2⟩) (a₂ := ⟨j.1, by rw [hlen]; exact j.2⟩) hij
    exact Fin.ext (by simpa using congrArg (fun x : Fin (nbT n).length => x.1) hval)
  · intro i
    exact (hbnd _ (List.getElem_mem _)).1
  · intro i
    dsimp only
    have := (hbnd ((nbT n)[i.1]'(by rw [hlen]; exact i.2)) (List.getElem_mem _)).2
    omega
  · intro m
    constructor
    · intro hadj
      by_cases hbig : 442 ≤ m
      · exfalso
        have h1 := cheb_large m hbig
        have h2 : cheb n ≤ 9 := cheb_small n (by omega)
        have h3 := cheb_adj hadj
        omega
      · have hb : adjB m n = true := (adj_iff_adjB m n (by omega) (by omega)).1 hadj
        have hmem : m ∈ nbT n := (hchk m (by omega)).1 hb
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨k, by omega⟩, hget⟩
    · intro hex
      obtain ⟨i, hi⟩ := hex
      have hmem : m ∈ nbT n := by
        rw [← hi]
        exact List.getElem_mem _
      have hmlt : m < 442 := (hbnd m hmem).2
      have hb : adjB m n = true := (hchk m hmlt).2 hmem
      exact (adj_iff_adjB m n (by omega) (by omega)).2 hb
