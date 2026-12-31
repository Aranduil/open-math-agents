import OMAStatements.S_oeis_a262228

-- Reduction oeis-a262228.R1 of A262228: Deficiency sequence: a(0) = 1, a(n) is the smallest prime p > a(n-1) such that the product of a(i), 1 <= i < n, is deficient (belo
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Write `P_k = (state k).2`, `s_k = σ(P_k)` (sum of divisors), `D_k = 2 P_k - s_k > 0` and
`x_k = s_k / D_k`. `P_k` is the product of the distinct primes `a_1 < ... < a_k`, so for a prime
`p > a_k` the number `P_k p` is deficient iff `s_k (p + 1) < 2 P_k p` iff `p > x_k`. Hence
`a_{k+1}` is the least prime `> max(a_k, x_k)`, and with `g_k = a_{k+1} - x_k > 0`:
* `x_{k+1} = x_k (x_k + g_k + 1) / g_k`;
* `D_{k+1} = a_{k+1} D_k - s_k = D_k g_k`, so `∏_{j ≤ k} g_j = D_{k+1}` is a positive integer;
* Bertrand gives `a_{k+1} ≤ 2 x_k`, which keeps `x_k ≥ a_k ≥ 1`.
Then `log x_{k+1} = 2 log x_k + O(1) - log g_k`, and `log a(n) ~ L 2^(n-1)`, i.e. the target holds with
`u = log 2` and `v = log (L / 2)`, as soon as `|log g_k|` is polynomial in `k`. Numerically
`log a(n) / 2^n` = 0.1429, 0.1422, 0.1419, 0.1417 at n = 12..15, so `u = log 2 ≈ 0.693`, not
the OEIS fit 0.6.

* `H1` (open, a weak Cramér conjecture): prime gaps are polylogarithmic. With the minimality
  of `a_{k+1}` it gives `g_k ≤ (log x_k + 2)^C`.
* `H2` (provable, real analysis): the growth lemma. Its last hypothesis is the integrality of
  `D_{k+1}`, which bounds `g_k` from below by `1 / ∏_{j<k} g_j`.
`main` does the divisor-sum algebra, the Bertrand invariant, the minimality argument, the
product identity and the final change of normalisation.
-/

namespace OMA.R_oeis_a262228_R1

open OMA.S_oeis_a262228
/-- H1: polylogarithmic prime gaps (a weak form of Cramér's conjecture). -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ x : ℝ, 1 ≤ x →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + (Real.log x + 2) ^ C

/-- H2: growth lemma for the real recurrence. -/
def H2 : Prop :=
  ∀ (C : ℕ) (x g : ℕ → ℝ),
    (∀ k, 1 ≤ x k) → (∀ k, 0 < g k) →
    (∀ k, x (k + 1) = x k * (x k + g k + 1) / g k) →
    (∀ k, g k ≤ (Real.log (x k) + 2) ^ C) →
    (∀ k, 1 ≤ ∏ j ∈ Finset.range (k + 1), g j) →
    ∃ L : ℝ, 0 < L ∧
      Filter.Tendsto (fun k : ℕ => Real.log (x k + g k) / 2 ^ k) Filter.atTop (nhds L)

theorem state_succ (n : ℕ) :
    state (n + 1) = (next (state n).1 (state n).2,
      (state n).2 * next (state n).1 (state n).2) := rfl

theorem sum_divisors_mul_prime {P q : ℕ} (hq : q.Prime) (hcop : Nat.Coprime P q) :
    ∑ d ∈ (P * q).divisors, d = (∑ d ∈ P.divisors, d) * (q + 1) := by
  rw [Nat.Coprime.sum_divisors_mul hcop, Nat.Prime.divisors hq,
    Finset.sum_pair hq.one_lt.ne]
  ring

theorem mem_iff {a P q : ℕ} (hdef : (∑ d ∈ P.divisors, d) < 2 * P)
    (hfac : ∀ r, r.Prime → r ∣ P → r ≤ a) (hq : q.Prime) (haq : a < q) :
    (a < q ∧ q.Prime ∧ (∑ d ∈ (P * q).properDivisors, d) < P * q) ↔
      (∑ d ∈ P.divisors, d) < q * (2 * P - ∑ d ∈ P.divisors, d) := by
  have hcop : Nat.Coprime P q := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
    intro hdvd
    have := hfac q hq hdvd
    omega
  have h1 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := P * q)
  rw [sum_divisors_mul_prime hq hcop] at h1
  set s := ∑ d ∈ P.divisors, d
  set A := ∑ d ∈ (P * q).properDivisors, d
  obtain ⟨D, hD⟩ : ∃ D, 2 * P = s + D := ⟨2 * P - s, by omega⟩
  have hD' : 2 * P - s = D := by omega
  rw [hD']
  have e1 : 2 * (P * q) = s * q + q * D := by
    rw [← mul_assoc, hD]; ring
  have e2 : s * (q + 1) = s * q + s := by ring
  constructor
  · rintro ⟨-, -, h⟩
    omega
  · intro h
    exact ⟨haq, hq, by omega⟩

theorem next_spec {a P : ℕ} (hdef : (∑ d ∈ P.divisors, d) < 2 * P)
    (hfac : ∀ r, r.Prime → r ∣ P → r ≤ a) (ha : 1 ≤ a)
    (hle : a * (2 * P - ∑ d ∈ P.divisors, d) ≤ ∑ d ∈ P.divisors, d) :
    (next a P).Prime ∧ a < next a P ∧
    (∑ d ∈ P.divisors, d) < next a P * (2 * P - ∑ d ∈ P.divisors, d) ∧
    next a P * (2 * P - ∑ d ∈ P.divisors, d) ≤ 2 * ∑ d ∈ P.divisors, d ∧
    (∀ q, q.Prime → a < q → (∑ d ∈ P.divisors, d) < q * (2 * P - ∑ d ∈ P.divisors, d) →
      next a P ≤ q) := by
  have hmem := fun q (hq : q.Prime) (haq : a < q) => mem_iff hdef hfac hq haq
  set s := ∑ d ∈ P.divisors, d with hs
  set D := 2 * P - s with hD
  have hDpos : 0 < D := by omega
  set S := {p : ℕ | a < p ∧ p.Prime ∧ (∑ d ∈ (P * p).properDivisors, d) < P * p} with hS
  have hnext : next a P = sInf S := rfl
  have haD : a ≤ s / D := (Nat.le_div_iff_mul_le hDpos).2 hle
  obtain ⟨q, hq, hnq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul (s / D) (by omega)
  have haq : a < q := by omega
  have hsq : s < q * D := by
    have h1 : s < D * (s / D + 1) := Nat.lt_mul_div_succ s hDpos
    have h2 : D * (s / D + 1) ≤ D * q := Nat.mul_le_mul_left D hnq
    rw [mul_comm q D]; omega
  have hqS : q ∈ S := (hmem q hq haq).2 hsq
  have hpS : sInf S ∈ S := Nat.sInf_mem ⟨q, hqS⟩
  have hpq : sInf S ≤ q := Nat.sInf_le hqS
  rw [hnext]
  obtain ⟨hap, hpp, hdefp⟩ := hpS
  refine ⟨hpp, hap, (hmem _ hpp hap).1 ⟨hap, hpp, hdefp⟩, ?_, ?_⟩
  · calc sInf S * D ≤ q * D := Nat.mul_le_mul_right _ hpq
      _ ≤ 2 * (s / D) * D := Nat.mul_le_mul_right _ hq2
      _ = 2 * ((s / D) * D) := by ring
      _ ≤ 2 * s := Nat.mul_le_mul_left _ (Nat.div_mul_le_self s D)
  · intro r hr har hsr
    exact Nat.sInf_le ((hmem r hr har).2 hsr)

theorem inv (k : ℕ) :
    0 < (state k).2 ∧ (∑ d ∈ (state k).2.divisors, d) < 2 * (state k).2 ∧
    (∀ r, r.Prime → r ∣ (state k).2 → r ≤ (state k).1) ∧ 1 ≤ (state k).1 ∧
    (state k).1 * (2 * (state k).2 - ∑ d ∈ (state k).2.divisors, d) ≤
      ∑ d ∈ (state k).2.divisors, d := by
  induction k with
  | zero =>
    refine ⟨by simp [state], by simp [state], ?_, by simp [state], by simp [state]⟩
    intro r hr hdvd
    simp only [state, Nat.dvd_one] at hdvd
    exact absurd hdvd hr.ne_one
  | succ k ih =>
    obtain ⟨hP, hdef, hfac, ha, hle⟩ := ih
    obtain ⟨hpp, hap, hsp, hp2, -⟩ := next_spec hdef hfac ha hle
    rw [state_succ]
    have hcop : Nat.Coprime (state k).2 (next (state k).1 (state k).2) := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hpp]
      intro hdvd
      have := hfac _ hpp hdvd
      omega
    simp only
    rw [sum_divisors_mul_prime hpp hcop]
    set a := (state k).1
    set P := (state k).2
    set p := next a P
    set s := ∑ d ∈ P.divisors, d
    obtain ⟨D, hD⟩ : ∃ D, 2 * P = s + D := ⟨2 * P - s, by omega⟩
    have hD' : 2 * P - s = D := by omega
    rw [hD'] at hsp hp2
    have e1 : 2 * (P * p) = s * p + p * D := by
      rw [← mul_assoc, hD]; ring
    have e2 : s * (p + 1) = s * p + s := by ring
    refine ⟨Nat.mul_pos hP hpp.pos, by omega, ?_, hpp.one_lt.le, ?_⟩
    · intro r hr hdvd
      rcases (Nat.Prime.dvd_mul hr).1 hdvd with h | h
      · exact (hfac r hr h).trans hap.le
      · exact ((Nat.prime_dvd_prime_iff_eq hr hpp).1 h).le
    · have hE : 2 * (P * p) - s * (p + 1) ≤ s := by omega
      calc p * (2 * (P * p) - s * (p + 1)) ≤ p * s := Nat.mul_le_mul_left p hE
        _ ≤ s * (p + 1) := by nlinarith

theorem cast_D (k : ℕ) :
    ((2 * (state k).2 - ∑ d ∈ (state k).2.divisors, d : ℕ) : ℝ) =
      2 * ((state k).2 : ℝ) - ∑ d ∈ (state k).2.divisors, (d : ℝ) := by
  obtain ⟨-, hdef, -⟩ := inv k
  rw [Nat.cast_sub hdef.le]
  push_cast
  ring

theorem real_facts (k : ℕ) :
    1 ≤ 2 * ((state k).2 : ℝ) - ∑ d ∈ (state k).2.divisors, (d : ℝ) ∧
    ((state k).1 : ℝ) ≤ (∑ d ∈ (state k).2.divisors, (d : ℝ)) /
      (2 * ((state k).2 : ℝ) - ∑ d ∈ (state k).2.divisors, (d : ℝ)) ∧
    (∑ d ∈ (state k).2.divisors, (d : ℝ)) /
      (2 * ((state k).2 : ℝ) - ∑ d ∈ (state k).2.divisors, (d : ℝ)) <
      ((state (k + 1)).1 : ℝ) ∧
    ((state (k + 1)).2 : ℝ) = ((state k).2 : ℝ) * ((state (k + 1)).1 : ℝ) ∧
    ∑ d ∈ (state (k + 1)).2.divisors, (d : ℝ) =
      (∑ d ∈ (state k).2.divisors, (d : ℝ)) * ((state (k + 1)).1 + 1) := by
  obtain ⟨hP, hdef, hfac, ha, hle⟩ := inv k
  obtain ⟨hpp, hap, hsp, hp2, -⟩ := next_spec hdef hfac ha hle
  have hcop : Nat.Coprime (state k).2 (next (state k).1 (state k).2) := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hpp]
    intro hdvd
    have := hfac _ hpp hdvd
    omega
  have hsig := sum_divisors_mul_prime hpp hcop
  have hcast := cast_D k
  have hD1 : 1 ≤ 2 * ((state k).2 : ℝ) - ∑ d ∈ (state k).2.divisors, (d : ℝ) := by
    rw [← hcast]
    exact_mod_cast (by omega : 1 ≤ 2 * (state k).2 - ∑ d ∈ (state k).2.divisors, d)
  have hDpos : 0 < 2 * ((state k).2 : ℝ) - ∑ d ∈ (state k).2.divisors, (d : ℝ) := by linarith
  refine ⟨hD1, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hDpos, ← hcast, ← Nat.cast_sum]
    exact_mod_cast hle
  · rw [div_lt_iff₀ hDpos, ← hcast, ← Nat.cast_sum]
    simp only [state_succ]
    exact_mod_cast hsp
  · simp only [state_succ]
    push_cast
    ring
  · simp only [state_succ]
    have := congrArg (Nat.cast : ℕ → ℝ) hsig
    push_cast at this
    exact this

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262228.main := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h1
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, ∀ k, s k = ∑ d ∈ (state k).2.divisors, (d : ℝ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ, ∀ k, P k = ((state k).2 : ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, ∀ k, A k = ((state k).1 : ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, ∀ k, x k = s k / (2 * P k - s k) := ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ k, g k = A (k + 1) - x k := ⟨_, fun _ => rfl⟩
  have hF : ∀ k, 1 ≤ 2 * P k - s k ∧ A k ≤ x k ∧ x k < A (k + 1) ∧
      P (k + 1) = P k * A (k + 1) ∧ s (k + 1) = s k * (A (k + 1) + 1) := by
    intro k
    simpa only [hs, hP, hA, hx] using real_facts k
  have hx1 : ∀ k, 1 ≤ x k := by
    intro k
    obtain ⟨-, hle, -⟩ := hF k
    obtain ⟨-, -, -, ha, -⟩ := inv k
    have : (1 : ℝ) ≤ A k := by rw [hA]; exact_mod_cast ha
    linarith
  have hg0 : ∀ k, 0 < g k := by
    intro k
    obtain ⟨-, -, hlt, -⟩ := hF k
    rw [hg]
    linarith
  have hrec : ∀ k, x (k + 1) = x k * (x k + g k + 1) / g k := by
    intro k
    obtain ⟨hD1, -, hlt, hP1, hs1⟩ := hF k
    have hgk := hg0 k
    rw [hg] at hgk ⊢
    have hD : 2 * P k - s k ≠ 0 := by linarith
    have e1 : x k + (A (k + 1) - x k) + 1 = A (k + 1) + 1 := by ring
    rw [e1, hx (k + 1), hP1, hs1]
    rw [hx k] at hgk ⊢
    have hden : 2 * (P k * A (k + 1)) - s k * (A (k + 1) + 1) =
        (2 * P k - s k) * (A (k + 1) - s k / (2 * P k - s k)) := by
      field_simp
      ring
    rw [hden]
    field_simp
  have hgap : ∀ k, g k ≤ (Real.log (x k) + 2) ^ C := by
    intro k
    obtain ⟨q, hq, hxq, hqle⟩ := hC (x k) (hx1 k)
    obtain ⟨hD1, hle, hlt, -⟩ := hF k
    obtain ⟨-, hdef, hfac, ha, hle'⟩ := inv k
    obtain ⟨-, -, -, -, hmin⟩ := next_spec hdef hfac ha hle'
    have hDpos : 0 < 2 * P k - s k := by linarith
    have haq : (state k).1 < q := by
      have : A k < q := lt_of_le_of_lt hle hxq
      rw [hA] at this
      exact_mod_cast this
    have hsq : (∑ d ∈ (state k).2.divisors, d) <
        q * (2 * (state k).2 - ∑ d ∈ (state k).2.divisors, d) := by
      have h1 : x k < q := hxq
      rw [hx k, div_lt_iff₀ hDpos, hs, hP, ← cast_D, ← Nat.cast_sum] at h1
      exact_mod_cast h1
    have hpq : next (state k).1 (state k).2 ≤ q := hmin q hq haq hsq
    have hpq' : A (k + 1) ≤ q := by
      rw [hA]
      simp only [state_succ]
      exact_mod_cast hpq
    rw [hg]
    linarith
  have hprod : ∀ k, ∏ j ∈ Finset.range k, g j = 2 * P k - s k := by
    intro k
    induction k with
    | zero =>
      rw [hP, hs]
      simp [state]
      norm_num
    | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      obtain ⟨hD1, -, -, hP1, hs1⟩ := hF k
      have hD : 2 * P k - s k ≠ 0 := by linarith
      rw [hg, hx, hP1, hs1]
      field_simp
      ring
  have hprod1 : ∀ k, 1 ≤ ∏ j ∈ Finset.range (k + 1), g j := by
    intro k
    rw [hprod]
    exact (hF (k + 1)).1
  obtain ⟨L, hL, hlim⟩ := h2 C x g hx1 hg0 hrec hgap hprod1
  have hxg : ∀ k, x k + g k = ((state (k + 1)).1 : ℝ) := by
    intro k
    rw [hg, hA]
    ring
  simp only [hxg] at hlim
  refine ⟨Real.log 2, Real.log (L / 2), Real.log_pos (by norm_num), ?_⟩
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hfun : (fun n : ℕ => Real.log ((state (n + 1)).1 : ℝ) /
      Real.exp (Real.log 2 * ((n + 1 : ℕ) : ℝ) + Real.log (L / 2))) =
      fun n : ℕ => (Real.log ((state (n + 1)).1 : ℝ) / 2 ^ n) / L := by
    funext n
    rw [Real.exp_add, Real.exp_log (by positivity), mul_comm (Real.log 2), Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
    field_simp
    ring
  rw [hfun]
  have := hlim.div_const L
  rwa [div_self hL.ne'] at this


end OMA.R_oeis_a262228_R1
