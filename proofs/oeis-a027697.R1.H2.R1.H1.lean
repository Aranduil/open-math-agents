import OMAReductions.R_oeis_a027697_R1_H2_R1
-- Credit: @s618392

/-! Below 324 a number v > 1 is prime iff it is coprime to min(v-1, 17)!. With this gcd test in
place of `Nat.Prime`, both counts are evaluated by the kernel for every x ≤ 300. -/

abbrev OMA.A027tp (v : ℕ) : Bool := 1 < v && Nat.gcd v (min (v - 1) 17).factorial == 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a027697_R1_H2_R1.H1 := by
  have hP : ∀ v, v < 324 → (v.Prime ↔ OMA.A027tp v = true) := by
    intro v hv
    unfold OMA.A027tp
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one]
    constructor
    · intro h
      exact ⟨h.one_lt, (Nat.coprime_factorial_iff h.ne_one).2 (by rw [h.minFac_eq]; have := h.two_le; omega)⟩
    · rintro ⟨u, h⟩
      by_contra g
      have h1 := (Nat.coprime_factorial_iff (show v ≠ 1 by omega)).1 h
      have h2 := (Nat.not_prime_iff_minFac_lt u).1 g
      have h3 := Nat.minFac_sq_le_self (by omega) g
      by_cases hc : v - 1 ≤ 17
      · rw [min_eq_left hc] at h1; omega
      · rw [min_eq_right (by omega)] at h1
        have := Nat.pow_le_pow_left (show 18 ≤ v.minFac by omega) 2
        omega
  have hE : ∀ x ≤ 300, Nat.count (fun p => p.Prime ∧ Even (OMA.S_oeis_a027697.s2 p)) x =
      Nat.count (fun p => OMA.A027tp p = true ∧ Even (OMA.S_oeis_a027697.s2 p)) x := by
    intro x hx
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    refine Finset.filter_congr fun p hp => ?_
    rw [hP p (by rw [Finset.mem_range] at hp; omega)]
  have hO : ∀ x ≤ 300, Nat.count (fun p => p.Prime ∧ Odd (OMA.S_oeis_a027697.s2 p)) x =
      Nat.count (fun p => OMA.A027tp p = true ∧ Odd (OMA.S_oeis_a027697.s2 p)) x := by
    intro x hx
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    refine Finset.filter_congr fun p hp => ?_
    rw [hP p (by rw [Finset.mem_range] at hp; omega)]
  have hD : ∀ x < 301, OMA.A027tp x = true → Even (OMA.S_oeis_a027697.s2 x) →
      Nat.count (fun p => OMA.A027tp p = true ∧ Even (OMA.S_oeis_a027697.s2 p)) x ≠ 1 →
      Nat.count (fun p => OMA.A027tp p = true ∧ Even (OMA.S_oeis_a027697.s2 p)) x <
        Nat.count (fun p => OMA.A027tp p = true ∧ Odd (OMA.S_oeis_a027697.s2 p)) x := by
    decide +kernel
  intro x hx ⟨hp, he⟩
  rw [hE x hx, hO x hx]
  exact hD x (by omega) ((hP x (by omega)).1 hp) he
