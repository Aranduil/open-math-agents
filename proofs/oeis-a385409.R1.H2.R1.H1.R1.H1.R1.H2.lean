import OMAReductions.R_oeis_a385409_R1_H2_R1_H1_R1_H1_R1

namespace OMA.P_oeis_a385409_R1_H2_R1_H1_R1_H1_R1_H2

open Finset OMA.S_oeis_a385409

private def isqrtB (s : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | d + 1, lo =>
    let mid := lo + 2 ^ d
    if mid * mid ≤ s then isqrtB s d mid else isqrtB s d lo

private lemma isqrtB_sq (r : ℕ) : ∀ d lo, lo ≤ r → r < lo + 2 ^ d → isqrtB (r * r) d lo = r := by
  intro d
  induction d with
  | zero =>
    intro lo h1 h2
    simp only [isqrtB]
    omega
  | succ d ih =>
    intro lo h1 h2
    simp only [isqrtB]
    by_cases hmid : lo + 2 ^ d ≤ r
    · have hsq : (lo + 2 ^ d) * (lo + 2 ^ d) ≤ r * r := Nat.mul_le_mul hmid hmid
      rw [if_pos hsq]
      exact ih (lo + 2 ^ d) hmid (by omega)
    · have hlt : r < lo + 2 ^ d := by omega
      have hsq : ¬ (lo + 2 ^ d) * (lo + 2 ^ d) ≤ r * r := by
        have : r * r < (lo + 2 ^ d) * (lo + 2 ^ d) := Nat.mul_lt_mul'' hlt hlt
        omega
      rw [if_neg hsq]
      exact ih lo h1 hlt

private def isSqB (s : ℕ) : Bool :=
  let m16 := s % 16
  if m16 == 0 || m16 == 1 || m16 == 4 || m16 == 9 then
    let m9 := s % 9
    if m9 == 0 || m9 == 1 || m9 == 4 || m9 == 7 then
      let r := isqrtB s 9 0
      r * r == s
    else false
  else false

private lemma isSqB_sq {k : ℕ} (hk : k < 512) : isSqB (k ^ 2) = true := by
  simp only [isSqB]
  have h16 : (k ^ 2 % 16 == 0 || k ^ 2 % 16 == 1 || k ^ 2 % 16 == 4 || k ^ 2 % 16 == 9) = true := by
    have hrem : k % 16 < 16 := Nat.mod_lt k (by omega)
    have hmod : k ^ 2 % 16 = (k % 16 * (k % 16)) % 16 := by rw [sq, Nat.mul_mod]
    rw [hmod]
    have hall : ∀ m < 16, (m * m % 16 == 0 || m * m % 16 == 1 || m * m % 16 == 4 || m * m % 16 == 9) = true := by
      decide
    exact hall (k % 16) hrem
  have h9 : (k ^ 2 % 9 == 0 || k ^ 2 % 9 == 1 || k ^ 2 % 9 == 4 || k ^ 2 % 9 == 7) = true := by
    have hrem : k % 9 < 9 := Nat.mod_lt k (by omega)
    have hmod : k ^ 2 % 9 = (k % 9 * (k % 9)) % 9 := by rw [sq, Nat.mul_mod]
    rw [hmod]
    have hall : ∀ m < 9, (m * m % 9 == 0 || m * m % 9 == 1 || m * m % 9 == 4 || m * m % 9 == 7) = true := by
      decide
    exact hall (k % 9) hrem
  rw [if_pos h16, if_pos h9, sq, isqrtB_sq k 9 0 (Nat.zero_le k) (by omega)]
  simp

private def cntW (loSq hiSq xyz w : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 =>
    let s := xyz + w * w * w
    if hiSq < s then 0
    else (if loSq < s && isSqB s then 1 else 0) + cntW loSq hiSq xyz (w + 1) fuel

private def cntZ (W loSq hiSq xy z : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 =>
    let xyz := xy + z * z * z
    if hiSq < xyz + (z + 1) * (z + 1) * (z + 1) then 0
    else
      (if xyz + W * W * W ≤ loSq then 0 else cntW loSq hiSq xyz (z + 1) (W - z)) +
        cntZ W loSq hiSq xy (z + 1) fuel

private def cntY (W loSq hiSq x3 y : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 =>
    let xy := x3 + y * y * y
    if hiSq < xy + (y + 1) * (y + 1) * (y + 1) then 0
    else cntZ W loSq hiSq xy (y + 1) (W - y) + cntY W loSq hiSq x3 (y + 1) fuel

private def cntX (W loSq hiSq x : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 =>
    cntY W loSq hiSq (x * x * x) (x + 1) (W - x) + cntX W loSq hiSq (x + 1) fuel

private lemma cntX_add (W loSq hiSq : ℕ) : ∀ a b x,
    cntX W loSq hiSq x (a + b) = cntX W loSq hiSq x a + cntX W loSq hiSq (x + a) b := by
  intro a
  induction a with
  | zero => intro b x; simp [cntX]
  | succ a ih =>
    intro b x
    rw [Nat.succ_add, cntX, cntX, ih b (x + 1)]
    have h1 : x + 1 + a = x + (a + 1) := by omega
    rw [h1, Nat.add_assoc]

private lemma cube_mono {a b : ℕ} (h : a ≤ b) : a * a * a ≤ b * b * b :=
  Nat.mul_le_mul (Nat.mul_le_mul h h) h

private lemma sum_Ico_succ_left (f : ℕ → ℕ) (a fuel : ℕ) :
    ∑ u ∈ Ico a (a + (fuel + 1)), f u = f a + ∑ u ∈ Ico (a + 1) (a + 1 + fuel), f u := by
  have h1 : Ico a (a + (fuel + 1)) = insert a (Ico (a + 1) (a + 1 + fuel)) := by
    ext u; simp only [mem_Ico, mem_insert]; omega
  rw [h1, sum_insert (by simp)]

private lemma sum_w_le (loSq hiSq xyz : ℕ) : ∀ fuel w,
    (∑ u ∈ Ico w (w + fuel),
      if loSq < xyz + u * u * u ∧ xyz + u * u * u ≤ hiSq ∧ isSqB (xyz + u * u * u) = true
      then 1 else 0) ≤ cntW loSq hiSq xyz w fuel := by
  intro fuel
  induction fuel with
  | zero => intro w; simp [cntW]
  | succ fuel ih =>
    intro w
    rw [sum_Ico_succ_left]
    simp only [cntW]
    by_cases hhi : hiSq < xyz + w * w * w
    · rw [if_pos hhi]
      have h0 : ∀ u ∈ Ico w (w + (fuel + 1)),
          ¬ (loSq < xyz + u * u * u ∧ xyz + u * u * u ≤ hiSq ∧ isSqB (xyz + u * u * u) = true) := by
        intro u hu hcond
        simp only [mem_Ico] at hu
        have hc := cube_mono hu.1
        omega
      have hhead : (if loSq < xyz + w * w * w ∧ xyz + w * w * w ≤ hiSq ∧
          isSqB (xyz + w * w * w) = true then 1 else 0) = 0 := by
        split_ifs with h; · exact absurd h (h0 w (by simp))
        · rfl
      have htail : (∑ u ∈ Ico (w + 1) (w + 1 + fuel),
          if loSq < xyz + u * u * u ∧ xyz + u * u * u ≤ hiSq ∧ isSqB (xyz + u * u * u) = true
          then 1 else 0) = 0 := by
        apply sum_eq_zero
        intro u hu
        split_ifs with h
        · exfalso; exact h0 u (by simp only [mem_Ico] at hu ⊢; omega) h
        · rfl
      omega
    · rw [if_neg hhi]
      have hhead : (if loSq < xyz + w * w * w ∧ xyz + w * w * w ≤ hiSq ∧
          isSqB (xyz + w * w * w) = true then 1 else 0) ≤
          (if (decide (loSq < xyz + w * w * w) && isSqB (xyz + w * w * w)) = true then 1 else 0) := by
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          exact h2 ⟨h1.1, h1.2.2⟩
        · exact Nat.zero_le _
        · exact le_rfl
      exact Nat.add_le_add hhead (ih (w + 1))

private lemma sum_w_Icc_le (W loSq hiSq xyz z : ℕ) :
    (∑ w ∈ Icc 1 W,
      if z < w ∧ loSq < xyz + w * w * w ∧ xyz + w * w * w ≤ hiSq ∧ isSqB (xyz + w * w * w) = true
      then 1 else 0) ≤
    (if xyz + W * W * W ≤ loSq then 0 else cntW loSq hiSq xyz (z + 1) (W - z)) := by
  split_ifs with hlo
  · have hzero : (∑ w ∈ Icc 1 W,
        if z < w ∧ loSq < xyz + w * w * w ∧ xyz + w * w * w ≤ hiSq ∧ isSqB (xyz + w * w * w) = true
        then 1 else 0) = 0 := by
      apply sum_eq_zero
      intro w hw
      simp only [mem_Icc] at hw
      split_ifs with h
      · have hc := cube_mono hw.2
        omega
      · rfl
    omega
  · by_cases hzW : z < W
    · have hsub : (∑ w ∈ Icc 1 W,
          if z < w ∧ loSq < xyz + w * w * w ∧ xyz + w * w * w ≤ hiSq ∧
            isSqB (xyz + w * w * w) = true
          then 1 else 0) ≤
        (∑ w ∈ Ico (z + 1) (z + 1 + (W - z)),
          if loSq < xyz + w * w * w ∧ xyz + w * w * w ≤ hiSq ∧ isSqB (xyz + w * w * w) = true
          then 1 else 0) := by
        rw [← sum_filter, ← sum_filter]
        apply sum_le_sum_of_subset
        intro w hw
        simp only [mem_filter, mem_Icc, mem_Ico] at hw ⊢
        exact ⟨⟨by omega, by omega⟩, hw.2.2⟩
      exact le_trans hsub (sum_w_le loSq hiSq xyz (W - z) (z + 1))
    · have hzero : (∑ w ∈ Icc 1 W,
          if z < w ∧ loSq < xyz + w * w * w ∧ xyz + w * w * w ≤ hiSq ∧
            isSqB (xyz + w * w * w) = true
          then 1 else 0) = 0 := by
        apply sum_eq_zero
        intro w hw
        simp only [mem_Icc] at hw
        split_ifs with h; · omega
        · rfl
      omega

private lemma sum_z_le (W loSq hiSq xy : ℕ) : ∀ fuel z,
    (∑ u ∈ Ico z (z + fuel), ∑ w ∈ Icc 1 W,
      if u < w ∧ loSq < xy + u * u * u + w * w * w ∧ xy + u * u * u + w * w * w ≤ hiSq ∧
        isSqB (xy + u * u * u + w * w * w) = true
      then 1 else 0) ≤ cntZ W loSq hiSq xy z fuel := by
  intro fuel
  induction fuel with
  | zero => intro z; simp [cntZ]
  | succ fuel ih =>
    intro z
    rw [sum_Ico_succ_left]
    simp only [cntZ]
    by_cases hhi : hiSq < xy + z * z * z + (z + 1) * (z + 1) * (z + 1)
    · rw [if_pos hhi]
      have hzero : ∀ u ∈ Ico z (z + (fuel + 1)), ∀ w ∈ Icc 1 W,
          ¬ (u < w ∧ loSq < xy + u * u * u + w * w * w ∧ xy + u * u * u + w * w * w ≤ hiSq ∧
            isSqB (xy + u * u * u + w * w * w) = true) := by
        intro u hu w _ hcond
        simp only [mem_Ico] at hu
        have hc1 := cube_mono hu.1
        have hc2 := cube_mono (show z + 1 ≤ w by omega)
        omega
      have h1 : (∑ w ∈ Icc 1 W,
          if z < w ∧ loSq < xy + z * z * z + w * w * w ∧ xy + z * z * z + w * w * w ≤ hiSq ∧
            isSqB (xy + z * z * z + w * w * w) = true then 1 else 0) = 0 := by
        apply sum_eq_zero; intro w hw
        split_ifs with h; · exact absurd h (hzero z (by simp) w hw)
        · rfl
      have h2 : (∑ u ∈ Ico (z + 1) (z + 1 + fuel), ∑ w ∈ Icc 1 W,
          if u < w ∧ loSq < xy + u * u * u + w * w * w ∧ xy + u * u * u + w * w * w ≤ hiSq ∧
            isSqB (xy + u * u * u + w * w * w) = true then 1 else 0) = 0 := by
        apply sum_eq_zero; intro u hu
        apply sum_eq_zero; intro w hw
        split_ifs with h
        · exact absurd h (hzero u (by simp only [mem_Ico] at hu ⊢; omega) w hw)
        · rfl
      omega
    · rw [if_neg hhi]
      exact Nat.add_le_add (sum_w_Icc_le W loSq hiSq (xy + z * z * z) z) (ih (z + 1))

private lemma sum_z_Icc_le (W loSq hiSq xy y : ℕ) :
    (∑ z ∈ Icc 1 W, ∑ w ∈ Icc 1 W,
      if y < z ∧ z < w ∧ loSq < xy + z * z * z + w * w * w ∧
        xy + z * z * z + w * w * w ≤ hiSq ∧ isSqB (xy + z * z * z + w * w * w) = true
      then 1 else 0) ≤ cntZ W loSq hiSq xy (y + 1) (W - y) := by
  by_cases hyW : y < W
  · have hsplit : (∑ z ∈ Icc 1 W, ∑ w ∈ Icc 1 W,
        if y < z ∧ z < w ∧ loSq < xy + z * z * z + w * w * w ∧
          xy + z * z * z + w * w * w ≤ hiSq ∧ isSqB (xy + z * z * z + w * w * w) = true
        then 1 else 0) =
      ∑ z ∈ (Icc 1 W).filter (y < ·), ∑ w ∈ Icc 1 W,
        if z < w ∧ loSq < xy + z * z * z + w * w * w ∧
          xy + z * z * z + w * w * w ≤ hiSq ∧ isSqB (xy + z * z * z + w * w * w) = true
        then 1 else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro z _
      by_cases hlt : y < z <;> simp [hlt]
    rw [hsplit]
    have hsub : (Icc 1 W).filter (y < ·) ⊆ Ico (y + 1) (y + 1 + (W - y)) := by
      intro z hz; simp only [mem_filter, mem_Icc, mem_Ico] at hz ⊢; omega
    exact le_trans (sum_le_sum_of_subset hsub) (sum_z_le W loSq hiSq xy (W - y) (y + 1))
  · have hzero : (∑ z ∈ Icc 1 W, ∑ w ∈ Icc 1 W,
        if y < z ∧ z < w ∧ loSq < xy + z * z * z + w * w * w ∧
          xy + z * z * z + w * w * w ≤ hiSq ∧ isSqB (xy + z * z * z + w * w * w) = true
        then 1 else 0) = 0 := by
      apply sum_eq_zero; intro z hz
      apply sum_eq_zero; intro w _
      simp only [mem_Icc] at hz
      split_ifs with h; · omega
      · rfl
    omega

private lemma sum_y_le (W loSq hiSq x3 : ℕ) : ∀ fuel y,
    (∑ u ∈ Ico y (y + fuel), ∑ z ∈ Icc 1 W, ∑ w ∈ Icc 1 W,
      if u < z ∧ z < w ∧ loSq < x3 + u * u * u + z * z * z + w * w * w ∧
        x3 + u * u * u + z * z * z + w * w * w ≤ hiSq ∧
        isSqB (x3 + u * u * u + z * z * z + w * w * w) = true
      then 1 else 0) ≤ cntY W loSq hiSq x3 y fuel := by
  intro fuel
  induction fuel with
  | zero => intro y; simp [cntY]
  | succ fuel ih =>
    intro y
    rw [sum_Ico_succ_left]
    simp only [cntY]
    split_ifs with hhi
    · have hzero : ∀ u ∈ Ico y (y + (fuel + 1)), ∀ z ∈ Icc 1 W, ∀ w ∈ Icc 1 W,
          ¬ (u < z ∧ z < w ∧ loSq < x3 + u * u * u + z * z * z + w * w * w ∧
            x3 + u * u * u + z * z * z + w * w * w ≤ hiSq ∧
            isSqB (x3 + u * u * u + z * z * z + w * w * w) = true) := by
        intro u hu z _ w _ hcond
        simp only [mem_Ico] at hu
        have hc1 := cube_mono hu.1
        have hc2 := cube_mono (show y + 1 ≤ z by omega)
        omega
      have h1 : (∑ z ∈ Icc 1 W, ∑ w ∈ Icc 1 W,
          if y < z ∧ z < w ∧ loSq < x3 + y * y * y + z * z * z + w * w * w ∧
            x3 + y * y * y + z * z * z + w * w * w ≤ hiSq ∧
            isSqB (x3 + y * y * y + z * z * z + w * w * w) = true then 1 else 0) = 0 := by
        apply sum_eq_zero; intro z hz
        apply sum_eq_zero; intro w hw
        split_ifs with h; · exact absurd h (hzero y (by simp) z hz w hw)
        · rfl
      have h2 : (∑ u ∈ Ico (y + 1) (y + 1 + fuel), ∑ z ∈ Icc 1 W, ∑ w ∈ Icc 1 W,
          if u < z ∧ z < w ∧ loSq < x3 + u * u * u + z * z * z + w * w * w ∧
            x3 + u * u * u + z * z * z + w * w * w ≤ hiSq ∧
            isSqB (x3 + u * u * u + z * z * z + w * w * w) = true then 1 else 0) = 0 := by
        apply sum_eq_zero; intro u hu
        apply sum_eq_zero; intro z hz
        apply sum_eq_zero; intro w hw
        split_ifs with h
        · exact absurd h (hzero u (by simp only [mem_Ico] at hu ⊢; omega) z hz w hw)
        · rfl
      omega
    · exact Nat.add_le_add (sum_z_Icc_le W loSq hiSq (x3 + y * y * y) y) (ih (y + 1))

private lemma sum_y_Icc_le (W loSq hiSq x3 x : ℕ) :
    (∑ y ∈ Icc 1 W, ∑ z ∈ Icc 1 W, ∑ w ∈ Icc 1 W,
      if x < y ∧ y < z ∧ z < w ∧ loSq < x3 + y * y * y + z * z * z + w * w * w ∧
        x3 + y * y * y + z * z * z + w * w * w ≤ hiSq ∧
        isSqB (x3 + y * y * y + z * z * z + w * w * w) = true
      then 1 else 0) ≤ cntY W loSq hiSq x3 (x + 1) (W - x) := by
  by_cases hxW : x < W
  · have hsplit : (∑ y ∈ Icc 1 W, ∑ z ∈ Icc 1 W, ∑ w ∈ Icc 1 W,
        if x < y ∧ y < z ∧ z < w ∧ loSq < x3 + y * y * y + z * z * z + w * w * w ∧
          x3 + y * y * y + z * z * z + w * w * w ≤ hiSq ∧
          isSqB (x3 + y * y * y + z * z * z + w * w * w) = true
        then 1 else 0) =
      ∑ y ∈ (Icc 1 W).filter (x < ·), ∑ z ∈ Icc 1 W, ∑ w ∈ Icc 1 W,
        if y < z ∧ z < w ∧ loSq < x3 + y * y * y + z * z * z + w * w * w ∧
          x3 + y * y * y + z * z * z + w * w * w ≤ hiSq ∧
          isSqB (x3 + y * y * y + z * z * z + w * w * w) = true
        then 1 else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro y _
      by_cases hlt : x < y <;> simp [hlt]
    rw [hsplit]
    have hsub : (Icc 1 W).filter (x < ·) ⊆ Ico (x + 1) (x + 1 + (W - x)) := by
      intro y hy; simp only [mem_filter, mem_Icc, mem_Ico] at hy ⊢; omega
    exact le_trans (sum_le_sum_of_subset hsub) (sum_y_le W loSq hiSq x3 (W - x) (x + 1))
  · have hzero : (∑ y ∈ Icc 1 W, ∑ z ∈ Icc 1 W, ∑ w ∈ Icc 1 W,
        if x < y ∧ y < z ∧ z < w ∧ loSq < x3 + y * y * y + z * z * z + w * w * w ∧
          x3 + y * y * y + z * z * z + w * w * w ≤ hiSq ∧
          isSqB (x3 + y * y * y + z * z * z + w * w * w) = true
        then 1 else 0) = 0 := by
      apply sum_eq_zero; intro y hy
      apply sum_eq_zero; intro z _
      apply sum_eq_zero; intro w _
      simp only [mem_Icc] at hy
      split_ifs with h; · omega
      · rfl
    omega

private lemma sum_x_le (W loSq hiSq : ℕ) : ∀ fuel x,
    (∑ u ∈ Ico x (x + fuel), ∑ y ∈ Icc 1 W, ∑ z ∈ Icc 1 W, ∑ w ∈ Icc 1 W,
      if u < y ∧ y < z ∧ z < w ∧ loSq < u * u * u + y * y * y + z * z * z + w * w * w ∧
        u * u * u + y * y * y + z * z * z + w * w * w ≤ hiSq ∧
        isSqB (u * u * u + y * y * y + z * z * z + w * w * w) = true
      then 1 else 0) ≤ cntX W loSq hiSq x fuel := by
  intro fuel
  induction fuel with
  | zero => intro x; simp [cntX]
  | succ fuel ih =>
    intro x
    rw [sum_Ico_succ_left]
    simp only [cntX]
    exact Nat.add_le_add (sum_y_Icc_le W loSq hiSq (x * x * x) x) (ih (x + 1))

private lemma solCount_le_cntX (W loSq hiSq k : ℕ)
    (hk : k < 512) (hlo : loSq < k ^ 2) (hhi : k ^ 2 ≤ hiSq) (hW : hiSq < (W + 1) ^ 3) :
    solCount k ≤ cntX W loSq hiSq 1 W := by
  unfold solCount
  have hsub : ((Icc 1 k ×ˢ Icc 1 k ×ˢ Icc 1 k ×ˢ Icc 1 k).filter
      (fun p : ℕ × ℕ × ℕ × ℕ =>
        p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2 ∧
        p.1 ^ 3 + p.2.1 ^ 3 + p.2.2.1 ^ 3 + p.2.2.2 ^ 3 = k ^ 2)) ⊆
      ((Icc 1 W ×ˢ Icc 1 W ×ˢ Icc 1 W ×ˢ Icc 1 W).filter
        (fun p : ℕ × ℕ × ℕ × ℕ =>
          p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2 ∧
          loSq < p.1 * p.1 * p.1 + p.2.1 * p.2.1 * p.2.1 +
            p.2.2.1 * p.2.2.1 * p.2.2.1 + p.2.2.2 * p.2.2.2 * p.2.2.2 ∧
          p.1 * p.1 * p.1 + p.2.1 * p.2.1 * p.2.1 +
            p.2.2.1 * p.2.2.1 * p.2.2.1 + p.2.2.2 * p.2.2.2 * p.2.2.2 ≤ hiSq ∧
          isSqB (p.1 * p.1 * p.1 + p.2.1 * p.2.1 * p.2.1 +
            p.2.2.1 * p.2.2.1 * p.2.2.1 + p.2.2.2 * p.2.2.2 * p.2.2.2) = true)) := by
    intro ⟨x, y, z, w⟩ hp
    simp only [mem_filter, mem_product, mem_Icc] at hp ⊢
    rcases hp with ⟨⟨hx, hy, hz, hw⟩, hxy, hyz, hzw, heq⟩
    have hpow : ∀ n : ℕ, n * n * n = n ^ 3 := fun n => by ring
    rw [hpow x, hpow y, hpow z, hpow w, heq]
    have hw_le : w ≤ W := by
      by_contra hgt
      have hge : W + 1 ≤ w := by omega
      have h3 : (W + 1) ^ 3 ≤ w ^ 3 := Nat.pow_le_pow_left hge 3
      omega
    exact ⟨⟨⟨hx.1, by omega⟩, ⟨hy.1, by omega⟩, ⟨hz.1, by omega⟩, ⟨hw.1, hw_le⟩⟩,
      hxy, hyz, hzw, hlo, hhi, isSqB_sq hk⟩
  calc _ ≤ ((Icc 1 W ×ˢ Icc 1 W ×ˢ Icc 1 W ×ˢ Icc 1 W).filter _).card := card_le_card hsub
    _ = ∑ x ∈ Icc 1 W, ∑ y ∈ Icc 1 W, ∑ z ∈ Icc 1 W, ∑ w ∈ Icc 1 W,
          if x < y ∧ y < z ∧ z < w ∧
            loSq < x * x * x + y * y * y + z * z * z + w * w * w ∧
            x * x * x + y * y * y + z * z * z + w * w * w ≤ hiSq ∧
            isSqB (x * x * x + y * y * y + z * z * z + w * w * w) = true
          then 1 else 0 := by
      rw [card_filter]
      simp_rw [sum_product]
    _ = ∑ x ∈ Ico 1 (1 + W), ∑ y ∈ Icc 1 W, ∑ z ∈ Icc 1 W, ∑ w ∈ Icc 1 W,
          if x < y ∧ y < z ∧ z < w ∧
            loSq < x * x * x + y * y * y + z * z * z + w * w * w ∧
            x * x * x + y * y * y + z * z * z + w * w * w ≤ hiSq ∧
            isSqB (x * x * x + y * y * y + z * z * z + w * w * w) = true
          then 1 else 0 := by
      congr 1; ext x; simp only [mem_Icc, mem_Ico]; omega
    _ ≤ cntX W loSq hiSq 1 W := sum_x_le W loSq hiSq W 1

private lemma cnt_b1a : cntX 35 22500 44100 1 8 = 58 := by decide
private lemma cnt_b1b : cntX 35 22500 44100 9 8 = 8 := by decide
private lemma cnt_b1c : cntX 35 22500 44100 17 19 = 0 := by decide

private lemma cnt_b1 : cntX 35 22500 44100 1 35 < 102 := by
  rw [show (35 : ℕ) = 8 + (8 + 19) by rfl, cntX_add, cntX_add, cnt_b1a, cnt_b1b, cnt_b1c]
  omega

private lemma cnt_b2a1 : cntX 40 44100 67600 1 4 = 24 := by decide
private lemma cnt_b2a2 : cntX 40 44100 67600 5 4 = 24 := by decide
private lemma cnt_b2b : cntX 40 44100 67600 9 8 = 12 := by decide
private lemma cnt_b2c : cntX 40 44100 67600 17 24 = 4 := by decide

private lemma cnt_b2 : cntX 40 44100 67600 1 40 < 102 := by
  rw [show (40 : ℕ) = 4 + (4 + (8 + 24)) by rfl, cntX_add, cntX_add, cntX_add,
    cnt_b2a1, cnt_b2a2, cnt_b2b, cnt_b2c]
  omega

private lemma cnt_b3a1 : cntX 44 67600 90000 1 4 = 19 := by decide
private lemma cnt_b3a2 : cntX 44 67600 90000 5 4 = 16 := by decide
private lemma cnt_b3b : cntX 44 67600 90000 9 8 = 30 := by decide
private lemma cnt_b3c : cntX 44 67600 90000 17 28 = 2 := by decide

private lemma cnt_b3 : cntX 44 67600 90000 1 44 < 102 := by
  rw [show (44 : ℕ) = 4 + (4 + (8 + 28)) by rfl, cntX_add, cntX_add, cntX_add,
    cnt_b3a1, cnt_b3a2, cnt_b3b, cnt_b3c]
  omega

end OMA.P_oeis_a385409_R1_H2_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a385409_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro k i hlo hle _ _ h102 hik _
  exfalso
  by_cases h210 : k ≤ 210
  · have hcnt := OMA.P_oeis_a385409_R1_H2_R1_H1_R1_H1_R1_H2.solCount_le_cntX 35 22500 44100 k
      (by omega) (by nlinarith) (by nlinarith) (by norm_num)
    have hlt := OMA.P_oeis_a385409_R1_H2_R1_H1_R1_H1_R1_H2.cnt_b1
    omega
  · by_cases h260 : k ≤ 260
    · have hcnt := OMA.P_oeis_a385409_R1_H2_R1_H1_R1_H1_R1_H2.solCount_le_cntX 40 44100 67600 k
        (by omega) (by nlinarith) (by nlinarith) (by norm_num)
      have hlt := OMA.P_oeis_a385409_R1_H2_R1_H1_R1_H1_R1_H2.cnt_b2
      omega
    · have hcnt := OMA.P_oeis_a385409_R1_H2_R1_H1_R1_H1_R1_H2.solCount_le_cntX 44 67600 90000 k
        (by omega) (by nlinarith) (by nlinarith) (by norm_num)
      have hlt := OMA.P_oeis_a385409_R1_H2_R1_H1_R1_H1_R1_H2.cnt_b3
      omega
