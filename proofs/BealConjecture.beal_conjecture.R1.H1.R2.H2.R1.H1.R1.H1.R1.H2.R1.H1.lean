import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1

def OMABeal600_cbrtAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if ((lo + hi) / 2) ^ 3 ≤ n then OMABeal600_cbrtAux n f ((lo + hi) / 2) hi
       else OMABeal600_cbrtAux n f lo ((lo + hi) / 2))
    else lo

def OMABeal600_cbrt (n : ℕ) : ℕ := OMABeal600_cbrtAux n 64 0 (n + 1)

def OMABeal600_good (u v : ℕ) : Bool :=
  decide (OMABeal600_cbrt ((u ^ 5 + v ^ 5) / (u + v)) ^ 3 < (u ^ 5 + v ^ 5) / (u + v)) &&
  decide ((u ^ 5 + v ^ 5) / (u + v) < (OMABeal600_cbrt ((u ^ 5 + v ^ 5) / (u + v)) + 1) ^ 3)

def OMABeal600_chk : Bool :=
  (List.range 11).all fun s => (List.range 601).all fun u =>
    if 7 ≤ s ∧ 300 < u ∧ u < s ^ 3 ∧ s ^ 3 < 2 * u ∧ Nat.gcd u (s ^ 3 - u) = 1 then
      OMABeal600_good u (s ^ 3 - u)
    else true

theorem OMABeal600_chk_true : OMABeal600_chk = true := by decide +kernel

theorem OMABeal600_check (s u : ℕ) (hs : s < 11) (hu : u < 601)
    (h : 7 ≤ s ∧ 300 < u ∧ u < s ^ 3 ∧ s ^ 3 < 2 * u ∧ Nat.gcd u (s ^ 3 - u) = 1) :
    OMABeal600_good u (s ^ 3 - u) = true := by
  have hc := OMABeal600_chk_true
  unfold OMABeal600_chk at hc
  rw [List.all_eq_true] at hc
  have h1 := hc s (List.mem_range.mpr hs)
  try dsimp only at h1
  rw [List.all_eq_true] at h1
  have h2 := h1 u (List.mem_range.mpr hu)
  try dsimp only at h2
  rw [if_pos h] at h2
  exact h2

theorem OMABeal600_not_cube {N r t : ℕ} (h1 : r ^ 3 < N) (h2 : N < (r + 1) ^ 3) :
    N ≠ t ^ 3 := by
  intro h
  subst h
  rcases le_or_gt t r with h | h
  · have := Nat.pow_le_pow_left h 3
    omega
  · have := Nat.pow_le_pow_left (show r + 1 ≤ t by omega) 3
    omega

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  rintro u v s t hlo hhi hv hvu hcop hs7 - - - - - - - - - - - hS - - - hQ
  have hs11 : s < 11 := by
    by_contra h
    have h3 : 11 ^ 3 ≤ s ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at h3
    omega
  have hv' : s ^ 3 - u = v := by omega
  have hc := OMABeal600_check s u hs11 (by omega)
    ⟨hs7, hlo, by omega, by omega, by rw [hv']; exact hcop.gcd_eq_one⟩
  rw [hv'] at hc
  simp only [OMABeal600_good, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact OMABeal600_not_cube hc.1 hc.2 hQ
