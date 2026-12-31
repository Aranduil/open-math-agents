import OMAReductions.R_oeis_a349500_c2_R1

/-!
# No square of a prime is an Ore harmonic number (`R1.H2`)

For a prime `p`, `(p ^ 2).divisors = {1, p, p ^ 2}`, so `σ(p ^ 2) = 1 + p + p ^ 2` and
`τ(p ^ 2) = 3`. Since `gcd(1 + p + p ^ 2, p ^ 2) = 1`, `1 + p + p ^ 2 ∣ 3 * p ^ 2` forces
`1 + p + p ^ 2 ∣ 3`, impossible since `p >= 2` gives `1 + p + p ^ 2 >= 7`.
-/

open OMA.S_oeis_a349500_c2

theorem OMA.solution : OMA.R_oeis_a349500_c2_R1.H2 := by
  intro p hp hh
  have hdiv : (p ^ 2).divisors = {1, p, p ^ 2} := by
    rw [Nat.divisors_prime_pow hp]
    ext d
    simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨1, by omega, by simp⟩
      · exact ⟨2, by omega, by simp⟩
  have hdvd := hh.2
  rw [hdiv] at hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have h1p : (1 : ℕ) ≠ p := by omega
  have h1p2 : (1 : ℕ) ≠ p ^ 2 := by nlinarith
  have hpp2 : p ≠ p ^ 2 := by nlinarith
  have hsum : ({1, p, p ^ 2} : Finset ℕ).sum (fun d => d) = 1 + p + p ^ 2 := by
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · ring
    · simp [hpp2]
    · simp [h1p, h1p2]
  have hcard : ({1, p, p ^ 2} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hpp2]
    · simp [h1p, h1p2]
  rw [hsum, hcard] at hdvd
  have hcop_p : Nat.Coprime (1 + p + p ^ 2) p := by
    have : 1 + p + p ^ 2 = p * (1 + p) + 1 := by ring
    rw [this]
    exact (Nat.coprime_mul_left_add_left 1 p (1 + p)).mpr (Nat.coprime_one_left p)
  have hcop : Nat.Coprime (1 + p + p ^ 2) (p ^ 2) := hcop_p.pow_right 2
  have hdvd3 : 1 + p + p ^ 2 ∣ 3 := by
    rw [mul_comm] at hdvd
    exact hcop.dvd_of_dvd_mul_right hdvd
  have hle : 1 + p + p ^ 2 ≤ 3 := Nat.le_of_dvd (by omega) hdvd3
  nlinarith
