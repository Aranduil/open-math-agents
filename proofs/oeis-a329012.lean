import OMAStatements.S_oeis_a329012

open OMA.S_oeis_a329012

private lemma content_pow5 (s : ℕ) : content (5 ^ s) = 6 := by
  let n := 5 ^ s
  have hn : 0 < n := by positivity
  have ho : n % 2 = 1 := by dsimp [n]; rw [Nat.pow_mod]; simp
  have h5 : ∀ k, 5 ^ k % 6 = if k % 2 = 0 then 1 else 5 := fun k => by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases h : k % 2 = 0
      · simp [h, show (k + 1) % 2 ≠ 0 by omega]
      · simp [h, show (k + 1) % 2 = 0 by omega]
  have h6 : 6 ∣ content n := Finset.dvd_gcd fun k _ => by
    unfold coeff; exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by
      have hm := h5 k; have hp : 0 < 5 ^ k := by positivity
      by_cases hk : k % 2 = 0 <;> simp [hk] at hm ⊢ <;> omega)) _
  have h1 : content n ∣ coeff n 1 := Finset.gcd_dvd (by simp; omega : 1 ∈ Finset.range (n + 1))
  have h2 : content n ∣ coeff n n := Finset.gcd_dvd (by simp : n ∈ Finset.range (n + 1))
  have h1' : content n ∣ 6 * 5 ^ (s + (n - 1)) := by
    simpa [coeff, Nat.choose_one_right, n, pow_add, mul_assoc, mul_comm, mul_left_comm] using h1
  have h2' : content n ∣ 5 ^ n + 1 := by simpa [coeff, ho] using h2
  have hc : (5 ^ n + 1).Coprime 5 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod, hk, pow_succ, Nat.mul_mod]; simp
  exact Nat.dvd_antisymm (((Nat.Coprime.coprime_dvd_left h2' hc).pow_right _).dvd_of_dvd_mul_right h1') h6

private lemma block_digit (n t : ℕ) (ht : t + 2 ≤ n) (he : 4 ^ n < 10 ^ t) :
    ((10 ^ n - 4 ^ n) / 6 / 10 ^ t) % 10 = 6 := by
  have h10 : ∀ k, 2 ≤ k → 10 ^ k % 60 = 40 := fun k hk => by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : k = 1
      · subst k; decide
      · rw [pow_succ, Nat.mul_mod, ih (by omega)]
  set k := n - t; set q := 10 ^ k / 60
  have hpow : 10 ^ n = 10 ^ k * 10 ^ t := by rw [← pow_add, show k + t = n by omega]
  have hq : 10 ^ k = 60 * q + 40 := by have := h10 k (by omega); have := Nat.mod_add_div (10 ^ k) 60; omega
  have hp : 0 < 10 ^ t := by positivity
  rw [Nat.div_div_eq_div_mul, show (10 ^ n - 4 ^ n) / (6 * 10 ^ t) = 10 * q + 6 by
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [hpow, hq, show (10 * q + 6) * (6 * 10 ^ t) = 60 * q * 10 ^ t + 36 * 10 ^ t by ring,
        show (60 * q + 40) * 10 ^ t = 60 * q * 10 ^ t + 40 * 10 ^ t by ring]; omega
    · rw [hpow, hq, show (10 * q + 6 + 1) * (6 * 10 ^ t) = 60 * q * 10 ^ t + 42 * 10 ^ t by ring,
        show (60 * q + 40) * 10 ^ t = 60 * q * 10 ^ t + 40 * 10 ^ t by ring]
      exact (Nat.sub_le _ _).trans_lt (by omega)]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a329012.main := fun L hL => by
  have hn : ∀ m, 4 * (m + 1) ≤ 5 ^ (m + 2) := fun m => by
    induction m with
    | zero => decide
    | succ m ih => rw [show m + 1 + 2 = m + 2 + 1 by omega, pow_succ]; omega
  let n := 5 ^ (L + 2)
  have hnl : 4 * (L + 1) ≤ n := hn L
  let j := n - (L + 1)
  have hp : 10 ^ (L + 1) ≤ 2 ^ n := calc
    10 ^ (L + 1) ≤ 16 ^ (L + 1) := Nat.pow_le_pow_left (by decide) _
    _ = 2 ^ (4 * (L + 1)) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hnl
  have h4 : 4 ^ n < 10 ^ j := Nat.lt_of_mul_lt_mul_right <| calc
    4 ^ n * 10 ^ (L + 1) ≤ 4 ^ n * 2 ^ n := Nat.mul_le_mul_left _ hp
    _ = 8 ^ n := by rw [← mul_pow]; norm_num
    _ < 10 ^ n := Nat.pow_lt_pow_left (by decide) (by omega)
    _ = 10 ^ j * 10 ^ (L + 1) := by rw [← pow_add, show j + (L + 1) = n by dsimp [j]; omega]
  have hdig (t : ℕ) (ht1 : j ≤ t) (ht2 : t + 2 ≤ n) : a n / 10 ^ t % 10 = 6 := by
    rw [a, content_pow5 (L + 2)]
    exact block_digit n t ht2 (h4.trans_le (Nat.pow_le_pow_right (by decide) ht1))
  refine ⟨n, by omega, j, 6, by decide, ?_, fun i hi => hdig (j + i) (by omega) (by omega)⟩
  have hd := hdig (j + L - 1) (by omega) (by omega)
  by_contra! hc; rw [Nat.div_eq_of_lt hc] at hd; simp at hd
