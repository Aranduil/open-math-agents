import OMAReductions.R_oeis_a227759_R1_H2_R1_H1_R1_H1_R1

namespace A227759EvenSigma

open ArithmeticFunction OMA.S_oeis_a227759

private theorem sum_powers_mod_two {q : ℕ} (hq : q % 2 = 1) (k : ℕ) :
    (∑ i ∈ Finset.range k, q ^ i) % 2 = k % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hpow : q ^ k % 2 = 1 := by
        rw [Nat.pow_mod, hq, one_pow]
        rfl
      rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow]
      exact (Nat.add_mod k 1 2).symm

private theorem odd_prime_factor {n q : ℕ} (hn : Odd n) (hq : q ∈ n.primeFactors) :
    q % 2 = 1 := by
  rcases Odd.of_dvd_nat hn (Nat.dvd_of_mem_primeFactors hq) with ⟨k, hk⟩
  omega

private theorem square_of_odd_sigma {n : ℕ} (hn : Odd n) (hs : Odd (sigma 1 n)) : IsSquare n := by
  have hn0 : n ≠ 0 := by obtain ⟨k, hk⟩ := hn; omega
  have hσ := Nat.odd_iff.mp hs
  have factor : n = ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
    Nat.prod_primeFactors_pow_factorization hn0
  rw [factor]
  apply Finset.isSquare_prod
  intro q hq
  have heven : Even (n.factorization q) := by
    apply Nat.even_iff.mpr
    by_contra he
    have hsum : (∑ i ∈ Finset.range (n.factorization q + 1), q ^ i) % 2 = 0 := by
      rw [sum_powers_mod_two (odd_prime_factor hn hq)]
      omega
    have hd : (∑ i ∈ Finset.range (n.factorization q + 1), q ^ i) ∣ sigma 1 n := by
      rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn0]
      simp only [mul_one]
      exact Finset.dvd_prod_of_mem _ hq
    have hz := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero hsum).trans hd)
    omega
  obtain ⟨k, hk⟩ := heven
  exact ⟨q ^ k, by rw [hk, pow_add]⟩

private theorem odd_sigma_of_square {n : ℕ} (hn : Odd n) (hs : IsSquare n) :
    Odd (sigma 1 n) := by
  have hn0 : n ≠ 0 := by obtain ⟨k, hk⟩ := hn; omega
  obtain ⟨r, hr⟩ := hs
  have hr' : n = r^2 := by simpa [pow_two] using hr
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn0]
  simp only [mul_one]
  refine Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) (by decide) ?_
  intro q hq
  apply Nat.odd_iff.mpr
  rw [sum_powers_mod_two (odd_prime_factor hn hq), hr', Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul]
  omega

private theorem sigma_two_pow (a : ℕ) : sigma 1 (2^a) + 1 = 2 * 2^a := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction a with
  | zero => decide
  | succ a ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega

private theorem split_sigma (n : ℕ) (hn : 0 < n) :
    let c := 2^(n.factorization 2)
    let v := n / c
    Odd v ∧ 0 < v ∧ n = c*v ∧ sigma 1 n = (2*c-1)*sigma 1 v := by
  let a := n.factorization 2
  let c := 2^a
  let v := ordCompl[2] n
  change Odd v ∧ 0 < v ∧ n = c*v ∧ sigma 1 n = (2*c-1)*sigma 1 v
  have ho : Odd v := Nat.not_even_iff_odd.mp
    (fun h => Nat.not_dvd_ordCompl Nat.prime_two hn.ne' (even_iff_two_dvd.mp h))
  have hpos : 0 < v := Nat.ordCompl_pos 2 hn.ne'
  have he : c*v = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hc : c.Coprime v := (Nat.coprime_ordCompl Nat.prime_two hn.ne').pow_left _
  refine ⟨ho, hpos, he.symm, ?_⟩
  rw [← he, isMultiplicative_sigma.map_mul_of_coprime hc]
  have ht := sigma_two_pow a
  change sigma 1 c + 1 = 2*c at ht
  rw [show sigma 1 c = 2*c - 1 by omega]

private theorem odd_sigma_iff (n : ℕ) (hn : 0 < n) :
    Odd (sigma 1 n) ↔ IsSquare (n / 2^(n.factorization 2)) := by
  obtain ⟨ho, _, _, he⟩ := split_sigma n hn
  rw [he, Nat.odd_mul]
  have hc : Odd (2 * 2^n.factorization 2 - 1) := by
    have hpos : 0 < (2 : ℕ)^n.factorization 2 := by positivity
    exact Nat.odd_iff.mpr (by omega)
  exact ⟨fun h => square_of_odd_sigma ho h.2, fun h => ⟨hc, odd_sigma_of_square ho h⟩⟩

private theorem sigma_ge_succ {n : ℕ} (hn : 1 < n) : n+1 ≤ sigma 1 n := by
  have hn0 : n ≠ 0 := by omega
  have hs : ({n, 1} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_divisors_self _ hn0
    · exact Nat.one_mem_divisors.mpr hn0
  rw [sigma_one_apply]
  have hsum : (∑ x ∈ ({n, 1} : Finset ℕ), x) ≤ ∑ x ∈ n.divisors, x :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  simpa [Finset.sum_insert, show n ≠ 1 by omega] using hsum

private theorem sum_even_geometric (b : ℕ) :
    (∑ i ∈ Finset.range (2*b+1), (-1 : ZMod 4)^i) = 1 := by
  induction b with
  | zero => decide +kernel
  | succ b ih =>
      rw [show 2*(b+1)+1 = (2*b+1)+1+1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp only [pow_succ, pow_mul]
      norm_num

private theorem sigma_square_of_three {r : ℕ} (hr : 0 < r)
    (hs : ∀ q : ℕ, q.Prime → q ∣ r → q % 4 = 3) : (sigma 1 (r^2) : ZMod 4) = 1 := by
  have hne : r^2 ≠ 0 := pow_ne_zero 2 hr.ne'
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hne, Nat.cast_prod]
  refine Finset.prod_eq_one ?_
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hd := hqp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hq)
  have hmod := hs q hqp hd
  have hq4 : (q : ZMod 4) = -1 := by
    rw [← ZMod.natCast_mod q 4, hmod]
    decide
  rw [Nat.cast_sum, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  push_cast
  simpa [hq4] using sum_even_geometric (r.factorization q)

private theorem square_mod_four {n : ℕ} (ho : Odd n) (hs : IsSquare n) :
    (n : ZMod 4) = 1 := by
  obtain ⟨r, hr⟩ := hs
  have hor := Nat.odd_iff.mp (Odd.of_dvd_nat ho ⟨r, hr⟩)
  have h : r % 4 = 1 ∨ r % 4 = 3 := by omega
  rw [hr, Nat.cast_mul, ← ZMod.natCast_mod r 4]
  rcases h with h | h <;> rw [h] <;> decide

private theorem odd_sum_factor {n : ℕ} (hn : 0 < n) (he : Even n)
    (ho : Odd (sigma 1 n)) (hs : IsSquare (sigma 1 n)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 4 = 1 := by
  by_contra! h
  let a := n.factorization 2
  let c := 2^a
  let v := n/c
  obtain ⟨hov, hv, heq, hσ⟩ := split_sigma n hn
  change Odd v at hov
  change 0 < v at hv
  change n = c*v at heq
  change sigma 1 n = (2*c-1)*sigma 1 v at hσ
  obtain ⟨r, hr⟩ := (odd_sigma_iff n hn).mp ho
  change v = r*r at hr
  have hr' : v = r^2 := by simpa [pow_two] using hr
  have hr0 : 0 < r := by
    by_contra! h0
    have : r = 0 := by omega
    simp [this] at hr
    omega
  have hvσ : (sigma 1 v : ZMod 4) = 1 := by
    rw [hr']
    apply sigma_square_of_three hr0
    intro q hq hqd
    have hqv : q ∣ v := by rw [hr]; exact hqd.trans (dvd_mul_right r r)
    have hqn : q ∣ n := by rw [heq]; exact dvd_mul_of_dvd_right hqv c
    have hodd := Nat.odd_iff.mp (Odd.of_dvd_nat hov hqv)
    have hnot := h q hq hqn
    omega
  have ha : 0 < a :=
    (Nat.prime_two.dvd_iff_one_le_factorization hn.ne').mp he.two_dvd
  have hc4 : ((2*c : ℕ) : ZMod 4) = 0 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    obtain ⟨k, hk⟩ : ∃ k : ℕ, a = k+1 := ⟨a-1, by omega⟩
    dsimp only [c]
    rw [hk, pow_succ]
    exact ⟨2^k, by ring⟩
  have hc1 : 1 ≤ 2*c := by
    have hcpos : 0 < c := by dsimp [c]; positivity
    omega
  have hv₄ := square_mod_four ho hs
  rw [hσ, Nat.cast_mul, hvσ, mul_one, Nat.cast_sub hc1, hc4, Nat.cast_one] at hv₄
  exact (by decide : (0 : ZMod 4) - 1 ≠ 1) hv₄

end A227759EvenSigma

open ArithmeticFunction OMA.S_oeis_a227759 A227759EvenSigma in
theorem OMA.solution : OMA.R_oeis_a227759_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n hn he hz
  let s := sigma 1 n
  let v := n / 2^(n.factorization 2)
  change (Odd s ∧ IsSquare v ∧ IsSquare s ∧ ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 4 = 1) ∨
    (∃ a r : ℕ, 0 < a ∧ Odd r ∧ 1 < r ∧ s = 2^a * r ∧
      ¬ IsSquare v ∧ ¬ IsSquare r ∧ s + (2 * 2^a - 1) ≤ n + r ∧ s < 2*n)
  have hs0 : 0 < s := sigma_pos 1 n hn.ne'
  have hσ : sigma 1 s = s + n := by
    change ((sigma 1 s : ℕ) : ℤ) - (s : ℤ) - n = 0 at hz
    omega
  rcases Nat.even_or_odd s with hs | hs
  · right
    let a := s.factorization 2
    let c := 2^a
    let r := s/c
    obtain ⟨hor, hrpos, hsr, hσr⟩ := split_sigma s hs0
    change Odd r at hor
    change 0 < r at hrpos
    change s = c*r at hsr
    change sigma 1 s = (2*c-1)*sigma 1 r at hσr
    have ha : 0 < a :=
      (Nat.prime_two.dvd_iff_one_le_factorization hs0.ne').mp hs.two_dvd
    have hr : ¬ IsSquare r := by
      intro h
      have ho := (odd_sigma_iff s hs0).mpr h
      rw [hσ] at ho
      exact (Nat.not_even_iff_odd.mpr ho) (hs.add he)
    have hv : ¬ IsSquare v := fun h =>
      (Nat.not_even_iff_odd.mpr ((odd_sigma_iff n hn).mpr h)) hs
    have hr1 : 1 < r := by
      by_contra! h
      have h1 : r = 1 := by omega
      exact hr ⟨1, by simp [h1]⟩
    have hmul := Nat.mul_le_mul_left (2*c-1) (sigma_ge_succ hr1)
    rw [← hσr, hσ] at hmul
    have hc : 2 ≤ c := by
      change 2^1 ≤ 2^a
      exact Nat.pow_le_pow_right (by decide) ha
    have hcsub : 2*c-1+1 = 2*c := by omega
    have heq : (2*c-1)*(r+1) + r = 2*s + (2*c-1) := calc
      _ = (2*c-1+1)*r + (2*c-1) := by ring
      _ = _ := by rw [hcsub, hsr]; ring
    have hstrong : s + (2*c-1) ≤ n + r := by omega
    have h2r : 2*r ≤ s := by rw [hsr]; exact Nat.mul_le_mul_right r hc
    exact ⟨a, r, ha, hor, hr1, hsr, hv, hr, hstrong, by omega⟩
  · left
    have hh : Odd (sigma 1 s) := by rw [hσ]; exact hs.add_even he
    have hsq := square_of_odd_sigma hs hh
    exact ⟨hs, (odd_sigma_iff n hn).mp hs, hsq, odd_sum_factor hn he hs hsq⟩
