import OMAStatements.S_oeis_a290528_c2

open OMA.S_oeis_a290528_c2
open PowerSeries

private def mDist (i j : ℤ) : ℤ := max i (-i) + max j (-j)

private theorem bounds (i j : ℤ) :
    mDist i j - 1 ≤ mDist (i + 1) j ∧ mDist i j - 1 ≤ mDist (i - 1) j ∧
    mDist i j - 1 ≤ mDist i (j + 1) ∧ mDist i j - 1 ≤ mDist i (j - 1) := by
  simp only [mDist]
  omega

private theorem outside (t : ℕ) (i j : ℤ) (ht : 1 ≤ t) (h : (t : ℤ) < mDist i j) :
    cell 833 t i j = true := by
  induction t generalizing i j with
  | zero => omega
  | succ t ih =>
    obtain ⟨b₁, b₂, b₃, b₄⟩ := bounds i j
    by_cases ht' : t = 0
    · subst t
      have off (a b : ℤ) (hd : 0 < mDist a b) : cell 833 0 a b = false := by
        rw [cell, decide_eq_false_iff_not]
        rintro ⟨rfl, rfl⟩
        simp [mDist] at hd
      rw [cell]
      dsimp only
      rw [off i j (by omega), off _ _ (by omega), off _ _ (by omega),
        off _ _ (by omega), off _ _ (by omega)]
      decide
    · rw [cell]
      dsimp only
      rw [ih i j (by omega) (by omega), ih (i+1) j (by omega) (by omega),
        ih (i-1) j (by omega) (by omega), ih i (j+1) (by omega) (by omega),
        ih i (j-1) (by omega) (by omega)]
      decide

private theorem boolIf (P : Prop) [Decidable P] :
    (if P then true else false) = decide P := by
  by_cases h : P <;> simp [h]

private theorem steps (i j : ℤ) :
    mDist (i + 1) j = mDist i j + (if 0 ≤ i then 1 else -1) ∧
    mDist (i - 1) j = mDist i j + (if i ≤ 0 then 1 else -1) ∧
    mDist i (j + 1) = mDist i j + (if 0 ≤ j then 1 else -1) ∧
    mDist i (j - 1) = mDist i j + (if j ≤ 0 then 1 else -1) := by
  unfold mDist
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

private theorem pattern (t : ℕ) (ht : 3 ≤ t) (i j : ℤ) :
    cell 833 t i j = decide ((t : ℤ) < mDist i j ∨ (mDist i j + t) % 2 = 1) := by
  induction t generalizing i j with
  | zero => omega
  | succ t ih =>
    by_cases hout : (t : ℤ) + 1 < mDist i j
    · rw [outside _ _ _ (by omega) (by omega)]
      symm
      exact decide_eq_true (Or.inl (by omega))
    by_cases ht' : t = 2
    · subst t
      have hi : -3 ≤ i ∧ i ≤ 3 := by
        simp only [mDist] at hout
        omega
      have hj : -3 ≤ j ∧ j ≤ 3 := by
        simp only [mDist] at hout
        omega
      obtain ⟨_, _⟩ := hi
      obtain ⟨_, _⟩ := hj
      interval_cases i <;> interval_cases j <;> decide
    rw [cell]
    dsimp only
    rw [ih (by omega) i j, ih (by omega) (i+1) j, ih (by omega) (i-1) j,
      ih (by omega) i (j+1), ih (by omega) i (j-1)]
    push_cast
    simp only [← boolIf]
    obtain ⟨u, v, w, x⟩ := steps i j
    set d := mDist i j
    have du : mDist (i+1) j = d+1 ∨ mDist (i+1) j = d-1 := by rw [u]; split_ifs <;> omega
    have dv : mDist (i-1) j = d+1 ∨ mDist (i-1) j = d-1 := by rw [v]; split_ifs <;> omega
    have dw : mDist i (j+1) = d+1 ∨ mDist i (j+1) = d-1 := by rw [w]; split_ifs <;> omega
    have dx : mDist i (j-1) = d+1 ∨ mDist i (j-1) = d-1 := by rw [x]; split_ifs <;> omega
    rcases lt_trichotomy d (t : ℤ) with h | h | h
    · have near (e : ℤ) (he : e = d+1 ∨ e = d-1) :
          ((t : ℤ) < e ∨ (e + t) % 2 = 1) ↔ (d + t) % 2 ≠ 1 := by omega
      simp only [near _ du, near _ dv, near _ dw, near _ dx]
      by_cases hp : (d + t) % 2 = 1
      · have hc : ((t : ℤ) < d ∨ (d + t) % 2 = 1) := Or.inr hp
        have hn : ¬ ((t : ℤ) + 1 < d ∨ (d + (t + 1)) % 2 = 1) := by omega
        rw [if_pos hc, if_neg hn, if_neg (show ¬ ((d + t) % 2 ≠ 1) from fun hh => hh hp)] <;> decide
      · have hc : ¬ ((t : ℤ) < d ∨ (d + t) % 2 = 1) := by omega
        have hn : ((t : ℤ) + 1 < d ∨ (d + (t + 1)) % 2 = 1) := by omega
        rw [if_neg hc, if_pos hn, if_pos hp] <;> decide
    · have hc : ¬ ((t : ℤ) < d ∨ (d + t) % 2 = 1) := by omega
      have hn : ((t : ℤ) + 1 < d ∨ (d + (t + 1)) % 2 = 1) := by omega
      have near (e : ℤ) (he : e = d+1 ∨ e = d-1) :
          ((t : ℤ) < e ∨ (e + t) % 2 = 1) := by omega
      simp only [near _ du, near _ dv, near _ dw, near _ dx, hc, hn, if_true, if_false]
      decide
    · have hc : ((t : ℤ) < d ∨ (d + t) % 2 = 1) := Or.inl h
      have hn : ¬ ((t : ℤ) + 1 < d ∨ (d + (t + 1)) % 2 = 1) := by omega
      have near (e : ℤ) (he : e = d+1 ∨ e = d-1) :
          ((t : ℤ) < e ∨ (e + t) % 2 = 1) ↔ e = d+1 := by omega
      have nz : ¬ (i = 0 ∧ j = 0) := by
        rintro ⟨rfl, rfl⟩
        have hd : d = 0 := by simp [d, mDist]
        omega
      simp only [near _ du, near _ dv, near _ dw, near _ dx, u, v, w, x, hc, hn, if_true, if_false]
      by_cases hi : 0 ≤ i <;> by_cases hi' : i ≤ 0 <;>
        by_cases hj : 0 ≤ j <;> by_cases hj' : j ≤ 0 <;>
        first | (exfalso; apply nz; omega) | (exfalso; omega) |
          (simp only [hi, hi', hj, hj', if_true, if_false]; simp (disch := omega) only [if_pos, if_neg]; decide)

private theorem tailSum (n m : ℕ) (h : m ≤ n + 1) :
    (∑ k ∈ Finset.range (n+1), if m ≤ k then (2 : ℤ)^(n-k) else 0) =
      2^(n+1-m)-1 := by
  induction n with
  | zero =>
    have hm : m = 0 ∨ m = 1 := by omega
    rcases hm with rfl | rfl <;> decide
  | succ n ih =>
    by_cases hm : m ≤ n+1
    · rw [Finset.sum_range_succ]
      simp only [if_pos hm, Nat.sub_self, pow_zero]
      have hf : (∑ k ∈ Finset.range (n+1), if m ≤ k then (2 : ℤ)^(n+1-k) else 0) =
          ∑ k ∈ Finset.range (n+1), 2 * (if m ≤ k then (2 : ℤ)^(n-k) else 0) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [show n+1-k = n-k+1 by omega, pow_succ]
        split_ifs <;> ring
      rw [hf, ← Finset.mul_sum, ih hm, show n+1+1-m = n+1-m+1 by omega, pow_succ]
      ring
    · have he : n+1+1-m = 0 := by omega
      rw [he, pow_zero, sub_self]
      apply Finset.sum_eq_zero
      intro k hk
      have hk' := Finset.mem_range.mp hk
      exact if_neg (by omega)

private theorem evenVal (n : ℕ) (hn : 2 < n) (he : Even n) :
    (a n : ℚ) = 2^(n/2)-1 := by
  have H : a n = (2 : ℤ)^(n/2)-1 := by
    unfold a
    have hs := tailSum n (n/2+1) (by omega)
    obtain ⟨x, hx⟩ := he
    rw [show n+1-(n/2+1) = n/2 by omega] at hs
    rw [← hs]
    apply Finset.sum_congr rfl
    intro k _
    rw [pattern n (by omega)]
    simp only [mDist, max_eq_left (show -(k : ℤ) ≤ k by omega), decide_eq_true_eq]
    have hx' : (n : ℤ) = (x : ℤ) + x := by exact_mod_cast hx
    congr 1
    apply propext
    omega
  exact_mod_cast H

private theorem oddVal (n : ℕ) (hn : 2 < n) (ho : Odd n) :
    (a n : ℚ) = 2^(n+1)-1 := by
  have H : a n = (2 : ℤ)^(n+1)-1 := by
    unfold a
    rw [← (by simpa only [Nat.sub_zero] using tailSum n 0 (by omega) : _ = (2 : ℤ)^(n+1)-1)]
    apply Finset.sum_congr rfl
    intro k _
    rw [pattern n (by omega)]
    simp only [mDist, max_eq_left (show -(k : ℤ) ≤ k by omega), decide_eq_true_eq, Nat.zero_le, if_true]
    rw [if_pos]
    obtain ⟨x, hx⟩ := ho
    have hx' : (n : ℤ) = 2 * (x : ℤ) + 1 := by exact_mod_cast hx
    omega
  exact_mod_cast H

private theorem recur (n : ℕ) (hn : 7 < n) : (a n : ℚ) =
    a (n - 1) + 6 * a (n - 2) - 6 * a (n - 3) - 8 * a (n - 4) + 8 * a (n - 5) := by
  let m := (n-8)/2
  have hm : n = 2 * m + 8 ∨ n = 2 * m + 9 := by dsimp [m]; omega
  rcases hm with h | h <;> rw [h]
  · rw [evenVal _ (by omega) ⟨m + 4, by omega⟩,
      show (2 * m + 8) / 2 = m + 4 by omega]
    rw [oddVal (2 * m + 8 - 1) (by omega) ⟨m + 3, by change 2 * m + 8 - 1 = 2 * (m + 3) + 1; omega⟩,
      show (2 * m + 8 - 1) + 1 = 2 * m + 8 by omega]
    rw [evenVal (2 * m + 8 - 2) (by omega) ⟨m + 3, by change 2 * m + 8 - 2 = m + 3 + (m + 3); omega⟩,
      show (2 * m + 8 - 2) / 2 = m + 3 by omega]
    rw [oddVal (2 * m + 8 - 3) (by omega) ⟨m + 2, by change 2 * m + 8 - 3 = 2 * (m + 2) + 1; omega⟩,
      show (2 * m + 8 - 3) + 1 = 2 * m + 6 by omega]
    rw [evenVal (2 * m + 8 - 4) (by omega) ⟨m + 2, by change 2 * m + 8 - 4 = m + 2 + (m + 2); omega⟩,
      show (2 * m + 8 - 4) / 2 = m + 2 by omega]
    rw [oddVal (2 * m + 8 - 5) (by omega) ⟨m + 1, by change 2 * m + 8 - 5 = 2 * (m + 1) + 1; omega⟩,
      show (2 * m + 8 - 5) + 1 = 2 * m + 4 by omega]
    simp only [pow_add]
    ring
  · rw [oddVal _ (by omega) ⟨m + 4, by omega⟩,
      show (2 * m + 9) + 1 = 2 * m + 10 by omega]
    rw [evenVal (2 * m + 9 - 1) (by omega) ⟨m + 4, by change 2 * m + 9 - 1 = m + 4 + (m + 4); omega⟩,
      show (2 * m + 9 - 1) / 2 = m + 4 by omega]
    rw [oddVal (2 * m + 9 - 2) (by omega) ⟨m + 3, by change 2 * m + 9 - 2 = 2 * (m + 3) + 1; omega⟩,
      show (2 * m + 9 - 2) + 1 = 2 * m + 8 by omega]
    rw [evenVal (2 * m + 9 - 3) (by omega) ⟨m + 3, by change 2 * m + 9 - 3 = m + 3 + (m + 3); omega⟩,
      show (2 * m + 9 - 3) / 2 = m + 3 by omega]
    rw [oddVal (2 * m + 9 - 4) (by omega) ⟨m + 2, by change 2 * m + 9 - 4 = 2 * (m + 2) + 1; omega⟩,
      show (2 * m + 9 - 4) + 1 = 2 * m + 6 by omega]
    rw [evenVal (2 * m + 9 - 5) (by omega) ⟨m + 2, by change 2 * m + 9 - 5 = m + 2 + (m + 2); omega⟩,
      show (2 * m + 9 - 5) / 2 = m + 2 by omega]
    simp only [pow_add]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a290528_c2.main := by
  refine ⟨?_, evenVal, oddVal, recur⟩
  let A := PowerSeries.mk (fun n => (a n : ℚ))
  change A * _ = _
  have den : ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2) : PowerSeries ℚ) =
      1 - X - C 6 * X^2 + C 6 * X^3 + C 8 * X^4 - C 8 * X^5 := by
    simp only [map_ofNat]
    ring
  have num : (1 - 2 * X ^ 2 + 10 * X ^ 3 - 28 * X ^ 4 + 48 * X ^ 6 - 32 * X ^ 7 :
      PowerSeries ℚ) = 1 - C 2 * X^2 + C 10 * X^3 - C 28 * X^4 + C 48 * X^6 - C 32 * X^7 := by
    simp only [map_ofNat]
  rw [den]
  have mulDen : A * (1 - X - C 6 * X^2 + C 6 * X^3 + C 8 * X^4 - C 8 * X^5) =
      A - A * X^1 - C 6 * (A * X^2) + C 6 * (A * X^3) + C 8 * (A * X^4) -
        C 8 * (A * X^5) := by ring
  rw [mulDen, num]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_one, A, coeff_mk]
  by_cases hn : 7 < n
  · simp (disch := omega) only [if_pos, if_neg]
    linarith [recur n hn]
  · have hb : n ≤ 7 := by omega
    have h0 : a 0 = 1 := by decide
    have h1 : a 1 = 1 := by decide
    have h2 : a 2 = 5 := by decide
    have h3 : (a 3 : ℚ) = 15 := by
      have h := oddVal 3 (by decide) (by decide)
      norm_num at h
      exact h
    have h4 : (a 4 : ℚ) = 3 := by
      have h := evenVal 4 (by decide) (by decide)
      norm_num at h
      exact h
    have h5 : (a 5 : ℚ) = 63 := by
      have h := oddVal 5 (by decide) (by decide)
      norm_num at h
      exact h
    have h6 : (a 6 : ℚ) = 7 := by
      have h := evenVal 6 (by decide) (by decide)
      norm_num at h
      exact h
    have h7 : (a 7 : ℚ) = 255 := by
      have h := oddVal 7 (by decide) (by decide)
      norm_num at h
      exact h
    interval_cases n <;> norm_num [h0, h1, h2, h3, h4, h5, h6, h7]
