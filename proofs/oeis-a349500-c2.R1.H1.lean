import OMAReductions.R_oeis_a349500_c2_R1

/-!
# No prime is an Ore harmonic number (`R1.H1`)

For a prime `p`, `p.divisors = {1, p}`, so `σ(p) = p + 1` and `τ(p) = 2`.
Since `gcd(p + 1, p) = 1`, `p + 1 ∣ 2 * p` forces `p + 1 ∣ 2`, impossible since `p >= 2`.
-/

open OMA.S_oeis_a349500_c2

theorem OMA.solution : OMA.R_oeis_a349500_c2_R1.H1 := by
  intro p hp hh
  have hdiv : p.divisors = {1, p} := hp.divisors
  have hdvd := hh.2
  rw [hdiv] at hdvd
  have hne : (1 : ℕ) ≠ p := hp.ne_one.symm
  simp only [Finset.sum_pair hne, Finset.card_pair hne] at hdvd
  have hcop : Nat.Coprime (1 + p) p := by
    simpa [add_comm] using (Nat.coprime_self_add_left (m := p) (n := 1)).mpr (Nat.coprime_one_left p)
  have hdvd2 : 1 + p ∣ 2 := by
    rw [mul_comm] at hdvd
    exact hcop.dvd_of_dvd_mul_right hdvd
  have hle : 1 + p ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
  have := hp.two_le
  omega
