import OMAReductions.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R1_H2_R1

-- J_7 is finite: J_7 = {6, 42, 48, 295, 299, 337, 341, 2096, 2390, 14675, 16731, 16735, 102728}
-- (Eswarathasan and Levine, 1991; Boyd, 1994).
-- Write |.| for the 7-adic norm. 7 divides the numerator of q exactly when |q| < 1 (dvd_num_iff).
-- Descent: if |H_n| < 1 then |H_(n/7)| < 1, so every n in J_7 is 7m + k with k < 7 and m in J_7 or m = 0.
-- Exactly: H_(7m+k) = H_m / 7 + sum_(q<m) B(q) + sum_(i=1..k) 1/(7m+i) with B(q) = sum_(r=1..6) 1/(7q+r).
-- Expanding 1/(7q+r) to order 7 in 7q gives a polynomial P7 with |B(q) - P7(q)| <= 7^-7, and
-- sum_(q<m) P7(q) = Q7(m) is an explicit degree 7 polynomial (Q7_succ, by ring). So from an approximation
-- a of H_m to precision 7^-s we get the approximation a/7 + Q7(m) + sum 1/(7m+i) of H_(7m+k) to precision
-- 7^-(s-1) (step). Starting from H_0 = 0 to precision 7^-8 and walking down the descent tree (depth at most 7)
-- every candidate n outside the list gets an explicit rational approximation of norm >= 1 with error < 1,
-- so |H_n| >= 1 (bad). All arithmetic is evaluated by norm_num on concrete rationals.

namespace OMA.EswLev7

instance fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

-- Source: proofs/EswarathasanLevineConjecture.eswarathasan_levine_harmonic_conjecture.R1.H1.lean
-- (lefttosolve2/open-math-agents, main at 143ca6ef9eb3): norm_inv, dvd_num_iff, diff_norm, descent.
-- Credit: Marcus Buffett (original proof) and Hafidh Soekma Ardiansyah (current version).
theorem norm_inv (p : ℕ) [Fact p.Prime] (x : ℚ) : padicNorm p x⁻¹ = (padicNorm p x)⁻¹ := by
  rw [inv_eq_one_div, padicNorm.div, padicNorm.one, one_div]

theorem norm_pow (p : ℕ) [Fact p.Prime] (x : ℚ) (n : ℕ) : padicNorm p (x ^ n) = (padicNorm p x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, padicNorm.mul, ih, pow_succ]

theorem dvd_num_iff (p : ℕ) [Fact p.Prime] (q : ℚ) :
    (p : ℤ) ∣ q.num ↔ padicNorm p q < 1 := by
  have hp : p.Prime := Fact.out
  have hq : padicNorm p q = padicNorm p (q.num : ℚ) / padicNorm p (q.den : ℚ) := by
    rw [← padicNorm.div, Rat.num_div_den]
  constructor
  · intro h
    have h1 : padicNorm p (q.num : ℚ) < 1 := (padicNorm.int_lt_one_iff q.num).mpr h
    have h2 : ¬ p ∣ q.den := by
      intro hd
      have hcop : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
      have h3 := Nat.dvd_gcd (Int.natCast_dvd.mp h) hd
      rw [hcop] at h3
      exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
    rw [hq, (padicNorm.nat_eq_one_iff q.den).mpr h2, div_one]
    exact h1
  · intro h
    rw [hq] at h
    have hden0 : padicNorm p (q.den : ℚ) ≠ 0 :=
      padicNorm.nonzero (by exact_mod_cast q.den_nz)
    have hpos : 0 < padicNorm p (q.den : ℚ) := lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm hden0)
    have h1 : padicNorm p (q.num : ℚ) < padicNorm p (q.den : ℚ) := by
      rwa [div_lt_one hpos] at h
    exact (padicNorm.int_lt_one_iff q.num).mp (lt_of_lt_of_le h1 (padicNorm.of_nat _))

/-- The harmonic number minus the part coming from multiples of `p` is `p`-integral. -/
theorem diff_norm (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicNorm p (harmonic n - (p : ℚ)⁻¹ * harmonic (n / p)) ≤ 1 := by
  have hp : p.Prime := Fact.out
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hd : p ∣ n + 1
    · have e1 : (n + 1) / p = n / p + 1 := Nat.succ_div_of_dvd hd
      have e2 : ((n + 1 : ℕ) : ℚ) = (p : ℚ) * ((n / p + 1 : ℕ) : ℚ) := by
        rw [← e1]
        exact_mod_cast (Nat.mul_div_cancel' hd).symm
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have e3 : harmonic (n + 1) - (p : ℚ)⁻¹ * harmonic ((n + 1) / p) =
          harmonic n - (p : ℚ)⁻¹ * harmonic (n / p) := by
        rw [e1, harmonic_succ, harmonic_succ, e2, mul_inv]
        ring
      rw [e3]
      exact ih
    · have e1 : (n + 1) / p = n / p := Nat.succ_div_of_not_dvd hd
      have e3 : harmonic (n + 1) - (p : ℚ)⁻¹ * harmonic ((n + 1) / p) =
          (harmonic n - (p : ℚ)⁻¹ * harmonic (n / p)) + ((n + 1 : ℕ) : ℚ)⁻¹ := by
        rw [e1, harmonic_succ]
        ring
      rw [e3]
      refine le_trans padicNorm.nonarchimedean (max_le ih ?_)
      rw [norm_inv, (padicNorm.nat_eq_one_iff (n + 1)).mpr hd, inv_one]

/-- Descent: if `p` divides the numerator of `H_n` (in norm form) and `n ≥ p`, the same holds for
`H_(n / p)`. -/
theorem descent (p : ℕ) [Fact p.Prime] (n : ℕ) (h : padicNorm p (harmonic n) < 1) :
    padicNorm p (harmonic (n / p)) < 1 := by
  have hp : p.Prime := Fact.out
  have h1 : padicNorm p ((p : ℚ)⁻¹ * harmonic (n / p)) ≤ 1 := by
    have e : (p : ℚ)⁻¹ * harmonic (n / p) =
        harmonic n - (harmonic n - (p : ℚ)⁻¹ * harmonic (n / p)) := by ring
    rw [e]
    exact le_trans (padicNorm.sub) (max_le h.le (diff_norm p n))
  rw [padicNorm.mul, norm_inv, padicNorm.padicNorm_p_of_prime, inv_inv] at h1
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  have hnn : 0 ≤ padicNorm p (harmonic (n / p)) := padicNorm.nonneg _
  nlinarith

/-- Truncated expansion of `∑_{r=1}^{6} 1/(7q+r)` in powers of `7q`. -/
def P7 (q : ℚ) : ℚ := ∑ r ∈ Finset.range 6, ∑ t ∈ Finset.range 7, (-7 * q) ^ t / ((r : ℚ) + 1) ^ (t + 1)

/-- `Q7 m = ∑_{q<m} P7 q` in closed form. -/
def Q7 (m : ℚ) : ℚ := (15446651383542547 / 5598720000000) * m ^ 1 +
    (726580568987063 / 559872000000) * m ^ 2 +
    (-104904375818464789 / 5598720000000) * m ^ 3 +
    (-947485339965647 / 111974400000) * m ^ 4 +
    (127580805218082209 / 1866240000000) * m ^ 5 +
    (-348045648044338027 / 5598720000000) * m ^ 6 +
    (15813855832904227 / 933120000000) * m ^ 7

theorem Q7_succ (m : ℚ) : Q7 (m + 1) - Q7 m = P7 m := by
  simp only [Q7, P7, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

theorem Q7_sum (m : ℕ) : ∑ q ∈ Finset.range m, P7 q = Q7 m := by
  induction m with
  | zero => simp [Q7]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, ← Q7_succ]
    push_cast
    ring

/-- The block `∑_{r=1}^{6} 1/(7q+r)`. -/
def B7 (q : ℕ) : ℚ := ∑ r ∈ Finset.range 6, ((7 * q + r + 1 : ℕ) : ℚ)⁻¹

theorem term_eq (x r : ℚ) (hr : r ≠ 0) (hx : x + r ≠ 0) :
    (x + r)⁻¹ - ∑ t ∈ Finset.range 7, (-x) ^ t / r ^ (t + 1) = (-x) ^ 7 / (r ^ 7 * (x + r)) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  field_simp
  ring

theorem term_norm (q r : ℕ) (hr : r < 6) :
    padicNorm 7 ((-(7 * (q : ℚ))) ^ 7 / (((r : ℚ) + 1) ^ 7 * (7 * (q : ℚ) + ((r : ℚ) + 1)))) ≤
      (7 : ℚ) ^ (-(7 : ℤ)) := by
  have h1 : padicNorm 7 ((r : ℚ) + 1) = 1 := by
    have : ((r : ℚ) + 1) = ((r + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [this, padicNorm.nat_eq_one_iff]
    omega
  have h2 : padicNorm 7 (7 * (q : ℚ) + ((r : ℚ) + 1)) = 1 := by
    have : (7 * (q : ℚ) + ((r : ℚ) + 1)) = ((7 * q + r + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [this, padicNorm.nat_eq_one_iff]
    omega
  have h3 : padicNorm 7 (-(7 * (q : ℚ))) ≤ (7 : ℚ)⁻¹ := by
    rw [padicNorm.neg, padicNorm.mul]
    have h7 : padicNorm 7 (7 : ℚ) = (7 : ℚ)⁻¹ := by
      have := padicNorm.padicNorm_p_of_prime (p := 7)
      exact_mod_cast this
    rw [h7]
    have := padicNorm.of_nat (p := 7) q
    have h0 : (0 : ℚ) ≤ (7 : ℚ)⁻¹ := by norm_num
    nlinarith
  rw [padicNorm.div, padicNorm.mul, norm_pow, norm_pow, h1, h2, one_pow, mul_one, div_one]
  have h0 := padicNorm.nonneg (p := 7) (-(7 * (q : ℚ)))
  calc padicNorm 7 (-(7 * (q : ℚ))) ^ 7 ≤ ((7 : ℚ)⁻¹) ^ 7 := pow_le_pow_left₀ h0 h3 7
    _ = (7 : ℚ) ^ (-(7 : ℤ)) := by norm_num

theorem block_err (q : ℕ) : padicNorm 7 (B7 q - P7 q) ≤ (7 : ℚ) ^ (-(7 : ℤ)) := by
  have e : B7 q - P7 q = ∑ r ∈ Finset.range 6,
      (-(7 * (q : ℚ))) ^ 7 / (((r : ℚ) + 1) ^ 7 * (7 * (q : ℚ) + ((r : ℚ) + 1))) := by
    rw [B7, P7, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hr : ((r : ℚ) + 1) ≠ 0 := by positivity
    have hx : 7 * (q : ℚ) + ((r : ℚ) + 1) ≠ 0 := by positivity
    rw [← term_eq _ _ hr hx]
    push_cast
    congr 1
    · ring_nf
    · refine Finset.sum_congr rfl (fun t _ => ?_)
      ring_nf
  rw [e]
  exact padicNorm.sum_le' (fun r hr => term_norm q r (Finset.mem_range.mp hr)) (by positivity)

theorem harmonic_add (n k : ℕ) :
    harmonic (n + k) = harmonic n + ∑ i ∈ Finset.range k, ((n + i + 1 : ℕ) : ℚ)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, harmonic_succ, ih, Finset.sum_range_succ]
    push_cast
    ring

theorem harmonic_seven (m : ℕ) :
    harmonic (7 * m) = (7 : ℚ)⁻¹ * harmonic m + ∑ q ∈ Finset.range m, B7 q := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : 7 * (m + 1) = 7 * m + 7 := by ring
    rw [e, harmonic_add, ih, harmonic_succ, Finset.sum_range_succ, Finset.sum_range_succ B7, B7]
    push_cast
    have h0 : ((m : ℚ) + 1) ≠ 0 := by positivity
    field_simp
    ring

theorem err_sum (m : ℕ) :
    padicNorm 7 (∑ q ∈ Finset.range m, B7 q - Q7 m) ≤ (7 : ℚ) ^ (-(7 : ℤ)) := by
  rw [← Q7_sum, ← Finset.sum_sub_distrib]
  exact padicNorm.sum_le' (fun q _ => block_err q) (by positivity)

/-- `H_n` agrees with `a` up to `7`-adic norm `7^(-s)`. -/
def Ap (n : ℕ) (a : ℚ) (s : ℤ) : Prop := padicNorm 7 (harmonic n - a) ≤ (7 : ℚ) ^ (-s)

theorem ap_zero : Ap 0 0 8 := by
  simp [Ap]

theorem step (m k : ℕ) (a a' : ℚ) (s s' : ℤ) (h : Ap m a s) (hs : s' ≤ s - 1) (hs7 : s' ≤ 7)
    (ha : a / 7 + Q7 m + ∑ i ∈ Finset.range k, ((7 * m + i + 1 : ℕ) : ℚ)⁻¹ = a') :
    Ap (7 * m + k) a' s' := by
  unfold Ap at *
  have e : harmonic (7 * m + k) - a' =
      (7 : ℚ)⁻¹ * (harmonic m - a) + (∑ q ∈ Finset.range m, B7 q - Q7 m) := by
    rw [harmonic_add, harmonic_seven, ← ha]
    ring
  rw [e]
  refine le_trans padicNorm.nonarchimedean (max_le ?_ ?_)
  · rw [padicNorm.mul, norm_inv]
    have h7 : padicNorm 7 (7 : ℚ) = (7 : ℚ)⁻¹ := by
      have := padicNorm.padicNorm_p_of_prime (p := 7)
      exact_mod_cast this
    rw [h7, inv_inv]
    calc 7 * padicNorm 7 (harmonic m - a) ≤ 7 * (7 : ℚ) ^ (-s) := by linarith
      _ = (7 : ℚ) ^ (-(s - 1)) := by
        rw [show -(s - 1) = -s + 1 by ring, zpow_add₀ (by norm_num), zpow_one]; ring
      _ ≤ (7 : ℚ) ^ (-s') := zpow_le_zpow_right₀ (by norm_num) (by omega)
  · exact le_trans (err_sum m) (zpow_le_zpow_right₀ (by norm_num) (by omega))

theorem bad (m k : ℕ) (a : ℚ) (s : ℤ) (h : Ap m a s) (hs : 2 ≤ s) (A : ℤ) (B : ℕ)
    (ha : a / 7 + Q7 m + ∑ i ∈ Finset.range k, ((7 * m + i + 1 : ℕ) : ℚ)⁻¹ = (A : ℚ) / (B : ℚ))
    (hB : B ≠ 0) (hA : ¬ (7 : ℤ) ∣ A) : ¬ padicNorm 7 (harmonic (7 * m + k)) < 1 := by
  have h1 := step m k a _ s 1 h (by omega) (by omega) ha
  unfold Ap at h1
  intro hlt
  have hR : padicNorm 7 ((A : ℚ) / (B : ℚ)) < 1 := by
    have e : (A : ℚ) / (B : ℚ) = harmonic (7 * m + k) - (harmonic (7 * m + k) - (A : ℚ) / (B : ℚ)) := by
      ring
    rw [e]
    refine lt_of_le_of_lt padicNorm.sub (max_lt hlt (lt_of_le_of_lt h1 (by norm_num)))
  rw [padicNorm.div] at hR
  have hA1 : padicNorm 7 (A : ℚ) = 1 := by
    rcases (le_iff_lt_or_eq.mp (padicNorm.of_int (p := 7) A)) with h' | h'
    · exact absurd ((padicNorm.int_lt_one_iff A).mp h') (by exact_mod_cast hA)
    · exact h'
  rw [hA1] at hR
  have hden0 : padicNorm 7 (B : ℚ) ≠ 0 := padicNorm.nonzero (by exact_mod_cast hB)
  have hpos : 0 < padicNorm 7 (B : ℚ) := lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm hden0)
  rw [div_lt_one hpos] at hR
  exact absurd (padicNorm.of_nat (p := 7) B) (not_le.mpr hR)


/-- The known elements of `J_7`. -/
def Jl : Finset ℕ := {6, 42, 48, 295, 299, 337, 341, 2096, 2390, 14675, 16731, 16735, 102728}

theorem b_1 : ¬ padicNorm 7 (harmonic 1) < 1 :=
  bad 0 1 (0 : ℚ) 8 ap_zero (by norm_num) (1) 1
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2 : ¬ padicNorm 7 (harmonic 2) < 1 :=
  bad 0 2 (0 : ℚ) 8 ap_zero (by norm_num) (3) 2
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_3 : ¬ padicNorm 7 (harmonic 3) < 1 :=
  bad 0 3 (0 : ℚ) 8 ap_zero (by norm_num) (11) 6
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_4 : ¬ padicNorm 7 (harmonic 4) < 1 :=
  bad 0 4 (0 : ℚ) 8 ap_zero (by norm_num) (25) 12
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_5 : ¬ padicNorm 7 (harmonic 5) < 1 :=
  bad 0 5 (0 : ℚ) 8 ap_zero (by norm_num) (137) 60
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem ap_6 : Ap 6 ((49 : ℚ) / 20) 7 :=
  step 0 6 (0 : ℚ) _ 8 7 ap_zero (by norm_num) (by norm_num)
    (by norm_num [Q7, Finset.sum_range_succ])

theorem ap_42 : Ap 42 ((440509680109205973287 : ℚ) / 186624000000) 6 :=
  step 6 0 ((49 : ℚ) / 20) _ 7 6 ap_6 (by norm_num) (by norm_num)
    (by norm_num [Q7, Finset.sum_range_succ])

theorem b_43 : ¬ padicNorm 7 (harmonic 43) < 1 :=
  bad 6 1 ((49 : ℚ) / 20) 7 ap_6 (by norm_num) (18941916244882480851341) 8024832000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_44 : ¬ padicNorm 7 (harmonic 44) < 1 :=
  bad 6 2 ((49 : ℚ) / 20) 7 ap_6 (by norm_num) (208361078695713497364751) 88273152000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_45 : ¬ padicNorm 7 (harmonic 45) < 1 :=
  bad 6 3 ((49 : ℚ) / 20) 7 ap_6 (by norm_num) (208361078697675122964751) 88273152000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_46 : ¬ padicNorm 7 (harmonic 46) < 1 :=
  bad 6 4 ((49 : ℚ) / 20) 7 ap_6 (by norm_num) (4792304810090664404189273) 2030282496000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_47 : ¬ padicNorm 7 (harmonic 47) < 1 :=
  bad 6 5 ((49 : ℚ) / 20) 7 ap_6 (by norm_num) (225238326076291509492895831) 95423277312000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem ap_48 : Ap 48 ((225238326078279494436895831 : ℚ) / 95423277312000000) 6 :=
  step 6 6 ((49 : ℚ) / 20) _ 7 6 ap_6 (by norm_num) (by norm_num)
    (by norm_num [Q7, Finset.sum_range_succ])

theorem b_294 : ¬ padicNorm 7 (harmonic 294) < 1 :=
  bad 42 0 ((440509680109205973287 : ℚ) / 186624000000) 6 ap_42 (by norm_num) (1667810738420188024087523137) 466560000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem ap_295 : Ap 295 ((98400833566791093514475865083 : ℚ) / 27527040000000) 5 :=
  step 42 1 ((440509680109205973287 : ℚ) / 186624000000) _ 6 5 ap_42 (by norm_num) (by norm_num)
    (by norm_num [Q7, Finset.sum_range_succ])

theorem b_296 : ¬ padicNorm 7 (harmonic 296) < 1 :=
  bad 42 2 ((440509680109205973287 : ℚ) / 186624000000) 6 ap_42 (by norm_num) (3640830841971270463476487008071) 1018500480000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_297 : ¬ padicNorm 7 (harmonic 297) < 1 :=
  bad 42 3 ((440509680109205973287 : ℚ) / 186624000000) 6 ap_42 (by norm_num) (40049139261683975135963597088781) 11203505280000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_298 : ¬ padicNorm 7 (harmonic 298) < 1 :=
  bad 42 4 ((440509680109205973287 : ℚ) / 186624000000) 6 ap_42 (by norm_num) (5967321749990912300860328606228369) 1669322286720000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem ap_299 : Ap 299 ((1784229203247282779626560539982282331 : ℚ) / 499127363729280000000) 5 :=
  step 42 5 ((440509680109205973287 : ℚ) / 186624000000) _ 6 5 ap_42 (by norm_num) (by norm_num)
    (by norm_num [Q7, Finset.sum_range_succ])

theorem b_300 : ¬ padicNorm 7 (harmonic 300) < 1 :=
  bad 42 6 ((440509680109205973287 : ℚ) / 186624000000) 6 ap_42 (by norm_num) (1784229203247282781290318419079882331) 499127363729280000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_336 : ¬ padicNorm 7 (harmonic 336) < 1 :=
  bad 48 0 ((225238326078279494436895831 : ℚ) / 95423277312000000) 6 ap_48 (by norm_num) (97610303332835949840665033931361) 10602586368000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem ap_337 : Ap 337 ((32894672223165715106906702802868657 : ℚ) / 3573071606016000000) 5 :=
  step 48 1 ((225238326078279494436895831 : ℚ) / 95423277312000000) _ 6 5 ap_48 (by norm_num) (by norm_num)
    (by norm_num [Q7, Finset.sum_range_succ])

theorem b_338 : ¬ padicNorm 7 (harmonic 338) < 1 :=
  bad 48 2 ((225238326078279494436895831 : ℚ) / 95423277312000000) 6 ap_48 (by norm_num) (5559199605715005854853768576692803033) 603849101416704000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_339 : ¬ padicNorm 7 (harmonic 339) < 1 :=
  bad 48 3 ((225238326078279494436895831 : ℚ) / 95423277312000000) 6 ap_48 (by norm_num) (628189555445795661799758882971854742729) 68234948460087552000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_340 : ¬ padicNorm 7 (harmonic 340) < 1 :=
  bad 48 4 ((225238326078279494436895831 : ℚ) / 95423277312000000) 6 ap_48 (by norm_num) (10679222442578526254007648433525908226393) 1159994123821488384000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem ap_341 : Ap 341 ((331055895719934313979691112695802099018183 : ℚ) / 35959817838466139904000000) 5 :=
  step 48 5 ((225238326078279494436895831 : ℚ) / 95423277312000000) _ 6 5 ap_48 (by norm_num) (by norm_num)
    (by norm_num [Q7, Finset.sum_range_succ])

theorem b_342 : ¬ padicNorm 7 (harmonic 342) < 1 :=
  bad 48 6 ((225238326078279494436895831 : ℚ) / 95423277312000000) 6 ap_48 (by norm_num) (6290062018678751967611898798912803209345477) 683236538930856658176000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2065 : ¬ padicNorm 7 (harmonic 2065) < 1 :=
  bad 295 0 ((98400833566791093514475865083 : ℚ) / 27527040000000) 5 ap_295 (by norm_num) (59718520080587121667461885588355241) 18351360000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2066 : ¬ padicNorm 7 (harmonic 2066) < 1 :=
  bad 295 1 ((98400833566791093514475865083 : ℚ) / 27527040000000) 5 ap_295 (by norm_num) (61689231243246496682488136988450963953) 18956954880000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2067 : ¬ padicNorm 7 (harmonic 2067) < 1 :=
  bad 295 2 ((98400833566791093514475865083 : ℚ) / 27527040000000) 5 ap_295 (by norm_num) (42503880326596836214234332704027674163617) 13061341912320000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2068 : ¬ padicNorm 7 (harmonic 2068) < 1 :=
  bad 295 3 ((98400833566791093514475865083 : ℚ) / 27527040000000) 5 ap_295 (by norm_num) (21974506128850564322759153273317785622589989) 6752713768669440000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2069 : ¬ padicNorm 7 (harmonic 2069) < 1 :=
  bad 295 4 ((98400833566791093514475865083 : ℚ) / 27527040000000) 5 ap_295 (by norm_num) (45465253180591817583788694875208267122578687241) 13971364787377071360000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2070 : ¬ padicNorm 7 (harmonic 2070) < 1 :=
  bad 295 5 ((98400833566791093514475865083 : ℚ) / 27527040000000) 5 ap_295 (by norm_num) (1045700823153611804427140137367176670231213806543) 321341390109672641280000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2071 : ¬ padicNorm 7 (harmonic 2071) < 1 :=
  bad 295 6 ((98400833566791093514475865083 : ℚ) / 27527040000000) 5 ap_295 (by norm_num) (2165646404751130046968607545828812993721485073350553) 665498018917132040090880000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2093 : ¬ padicNorm 7 (harmonic 2093) < 1 :=
  bad 299 0 ((1784229203247282779626560539982282331 : ℚ) / 499127363729280000000) 5 ap_299 (by norm_num) (3570252729073110106863529751826157373594729) 998254727458560000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2094 : ¬ padicNorm 7 (harmonic 2094) < 1 :=
  bad 299 1 ((1784229203247282779626560539982282331 : ℚ) / 499127363729280000000) 5 ap_299 (by norm_num) (1246018202446515427295372049763116833144560421) 348390899883037440000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2095 : ¬ padicNorm 7 (harmonic 2095) < 1 :=
  bad 299 2 ((1784229203247282779626560539982282331 : ℚ) / 499127363729280000000) 5 ap_299 (by norm_num) (522081626825089964036760958528925929695058816399) 145975787050992687360000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem ap_2096 : Ap 2096 ((68392693114086785288815694690775987477095664948269 : ℚ) / 19122828103680042044160000000) 4 :=
  step 299 3 ((1784229203247282779626560539982282331 : ℚ) / 499127363729280000000) _ 5 4 ap_299 (by norm_num) (by norm_num)
    (by norm_num [Q7, Finset.sum_range_succ])

theorem b_2097 : ¬ padicNorm 7 (harmonic 2097) < 1 :=
  bad 299 4 ((1784229203247282779626560539982282331 : ℚ) / 499127363729280000000) 5 ap_299 (by norm_num) (15935497495582220972294058987709483268834628172946677) 4455618948157449796289280000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2098 : ¬ padicNorm 7 (harmonic 2098) < 1 :=
  bad 299 5 ((1784229203247282779626560539982282331 : ℚ) / 499127363729280000000) 5 ap_299 (by norm_num) (16716336872865749799936470105916722027732423098061064173) 4673944276617164836307454720000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2099 : ¬ padicNorm 7 (harmonic 2099) < 1 :=
  bad 299 6 ((1784229203247282779626560539982282331 : ℚ) / 499127363729280000000) 5 ap_299 (by norm_num) (35087591096145208830066655426263476153375192390284893699127) 9810609036619428991409347457280000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2359 : ¬ padicNorm 7 (harmonic 2359) < 1 :=
  bad 337 0 ((32894672223165715106906702802868657 : ℚ) / 3573071606016000000) 5 ap_337 (by norm_num) (1330535253439118142328395179944277447927779) 160788222270720000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2360 : ¬ padicNorm 7 (harmonic 2360) < 1 :=
  bad 337 1 ((32894672223165715106906702802868657 : ℚ) / 3573071606016000000) 5 ap_337 (by norm_num) (78501579952907970397375319636417926195738961) 9486505113972480000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2361 : ¬ padicNorm 7 (harmonic 2361) < 1 :=
  bad 337 2 ((32894672223165715106906702802868657 : ℚ) / 3573071606016000000) 5 ap_337 (by norm_num) (61780743422938572702734379716029279240206562307) 7465879524696341760000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2362 : ¬ padicNorm 7 (harmonic 2362) < 1 :=
  bad 337 3 ((32894672223165715106906702802868657 : ℚ) / 3573071606016000000) 5 ap_337 (by norm_num) (72963057982490454361929306177570341130854830084567) 8817203718666379618560000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2363 : ¬ padicNorm 7 (harmonic 2363) < 1 :=
  bad 337 4 ((32894672223165715106906702802868657 : ℚ) / 3573071606016000000) 5 ap_337 (by norm_num) (172411706012624943657238959314802434758589582049831821) 20835052387208655038657280000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2364 : ¬ padicNorm 7 (harmonic 2364) < 1 :=
  bad 337 5 ((32894672223165715106906702802868657 : ℚ) / 3573071606016000000) 5 ap_337 (by norm_num) (33965106084487113900476076721270445248163400885256868737) 4104505320280105042615484160000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2365 : ¬ padicNorm 7 (harmonic 2365) < 1 :=
  bad 337 6 ((32894672223165715106906702802868657 : ℚ) / 3573071606016000000) 5 ap_337 (by norm_num) (33965106084487113900476078456790665239751156748040868737) 4104505320280105042615484160000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2387 : ¬ padicNorm 7 (harmonic 2387) < 1 :=
  bad 341 0 ((331055895719934313979691112695802099018183 : ℚ) / 35959817838466139904000000) 5 ap_341 (by norm_num) (581820707106074259852841015350556109102035419419) 64727672109239051827200000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2388 : ¬ padicNorm 7 (harmonic 2388) < 1 :=
  bad 341 1 ((331055895719934313979691112695802099018183 : ℚ) / 35959817838466139904000000) 5 ap_341 (by norm_num) (115782320714108777710715367448733341481226034064381) 12880806749738571313612800000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2389 : ¬ padicNorm 7 (harmonic 2389) < 1 :=
  bad 341 2 ((331055895719934313979691112695802099018183 : ℚ) / 35959817838466139904000000) 5 ap_341 (by norm_num) (276603964186005869950899025715830702537220308992606209) 30772247325125446868220979200000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem ap_2390 : Ap 2390 ((66108347440455402918264870223308270418940340671330803951 : ℚ) / 7354567110704981801504814028800000) 4 :=
  step 341 3 ((331055895719934313979691112695802099018183 : ℚ) / 35959817838466139904000000) _ 5 4 ap_341 (by norm_num) (by norm_num)
    (by norm_num [Q7, Finset.sum_range_succ])

theorem b_2391 : ¬ padicNorm 7 (harmonic 2391) < 1 :=
  bad 341 4 ((331055895719934313979691112695802099018183 : ℚ) / 35959817838466139904000000) 5 ap_341 (by norm_num) (52688352910042956125857104019499061758889385349988660348947) 5861589987231870495799336780953600000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2392 : ¬ padicNorm 7 (harmonic 2392) < 1 :=
  bad 341 5 ((331055895719934313979691112695802099018183 : ℚ) / 35959817838466139904000000) 5 ap_341 (by norm_num) (52688352910042956125857106469996548059838589279477281148947) 5861589987231870495799336780953600000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_2393 : ¬ padicNorm 7 (harmonic 2393) < 1 :=
  bad 341 6 ((331055895719934313979691112695802099018183 : ℚ) / 35959817838466139904000000) 5 ap_341 (by norm_num) (126083228513732794009176061644291726739064239945125914743030171) 14026784839445866096447812916821964800000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_14672 : ¬ padicNorm 7 (harmonic 14672) < 1 :=
  bad 2096 0 ((68392693114086785288815694690775987477095664948269 : ℚ) / 19122828103680042044160000000) 4 ap_2096 (by norm_num) (6388348471042555016083475261745779994454734288595544443) 2124758678186671338240000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_14673 : ¬ padicNorm 7 (harmonic 14673) < 1 :=
  bad 2096 1 ((68392693114086785288815694690775987477095664948269 : ℚ) / 19122828103680042044160000000) 4 ap_2096 (by norm_num) (31245412371869136583664277505199318205770834295966887870713) 10392194695011009515331840000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_14674 : ¬ padicNorm 7 (harmonic 14674) < 1 :=
  bad 2096 2 ((68392693114086785288815694690775987477095664948269 : ℚ) / 19122828103680042044160000000) 4 ap_2096 (by norm_num) (906116958784204960926264047650800765901534058238208388250677) 301373646155319275944623360000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem ap_14675 : Ap 14675 ((531890654806328312063716995971032104530046704956866108837547399 : ℚ) / 176906330293172414979493912320000000) 3 :=
  step 2096 3 ((68392693114086785288815694690775987477095664948269 : ℚ) / 19122828103680042044160000000) _ 4 3 ap_2096 (by norm_num) (by norm_num)
    (by norm_num [Q7, Finset.sum_range_succ])

theorem b_14676 : ¬ padicNorm 7 (harmonic 14676) < 1 :=
  bad 2096 4 ((68392693114086785288815694690775987477095664948269 : ℚ) / 19122828103680042044160000000) 4 ap_2096 (by norm_num) (650502270828139525653925886072587006034438217863495542267680468977) 216356441948549863519921054767360000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_14677 : ¬ padicNorm 7 (harmonic 14677) < 1 :=
  bad 2096 5 ((68392693114086785288815694690775987477095664948269 : ℚ) / 19122828103680042044160000000) 4 ap_2096 (by norm_num) (734417063764969524463282325375967372616107559495849538070577969475033) 244266422959912795913990870832349440000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_14678 : ¬ padicNorm 7 (harmonic 14678) < 1 :=
  bad 2096 6 ((68392693114086785288815694690775987477095664948269 : ℚ) / 19122828103680042044160000000) 4 ap_2096 (by norm_num) (5389886830971111340036028985934346680841093335537996755335387892697267187) 1792671278102800009212779001038612540160000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_16730 : ¬ padicNorm 7 (harmonic 16730) < 1 :=
  bad 2390 0 ((66108347440455402918264870223308270418940340671330803951 : ℚ) / 7354567110704981801504814028800000) 4 ap_2390 (by norm_num) (15398326223366036011889394092527163741475863382997487119052017) 2042935308529161611529115008000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem ap_16731 : Ap 16731 ((15398326223366036011889394092527285846269870266125305487052017 : ℚ) / 2042935308529161611529115008000000) 3 :=
  step 2390 1 ((66108347440455402918264870223308270418940340671330803951 : ℚ) / 7354567110704981801504814028800000) _ 4 3 ap_2390 (by norm_num) (by norm_num)
    (by norm_num [Q7, Finset.sum_range_succ])

theorem b_16732 : ¬ padicNorm 7 (harmonic 16732) < 1 :=
  bad 2390 2 ((66108347440455402918264870223308270418940340671330803951 : ℚ) / 7354567110704981801504814028800000) 4 ap_2390 (by norm_num) (1370451033879577205058156074234939306995191481140532662363629513) 181821242459095383426091235712000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_16733 : ¬ padicNorm 7 (harmonic 16733) < 1 :=
  bad 2390 3 ((66108347440455402918264870223308270418940340671330803951 : ℚ) / 7354567110704981801504814028800000) 4 ap_2390 (by norm_num) (22931757149906965372238125590173421245192998149307959130566324641029) 3042414850068043050868784647168896000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_16734 : ¬ padicNorm 7 (harmonic 16734) < 1 :=
  bad 2390 4 ((66108347440455402918264870223308270418940340671330803951 : ℚ) / 7354567110704981801504814028800000) 4 ap_2390 (by norm_num) (63956670691090526423172132270994178921984949845595042812590674239829881) 8485295016839772068873040380954050944000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem ap_16735 : Ap 16735 ((214062976803079991938357126711019213910886995087620382901817177490899411707 : ℚ) / 28400282421362717114518066155053208509568000000) 3 :=
  step 2390 5 ((66108347440455402918264870223308270418940340671330803951 : ℚ) / 7354567110704981801504814028800000) _ 4 3 ap_2390 (by norm_num) (by norm_num)
    (by norm_num [Q7, Finset.sum_range_succ])

theorem b_16736 : ¬ padicNorm 7 (harmonic 16736) < 1 :=
  bad 2390 6 ((66108347440455402918264870223308270418940340671330803951 : ℚ) / 7354567110704981801504814028800000) 4 ap_2390 (by norm_num) (111954936868010835783760777269863936384219566015735288947217729240506316322761) 14853347706372701050892948599092828050504064000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_102725 : ¬ padicNorm 7 (harmonic 102725) < 1 :=
  bad 14675 0 ((531890654806328312063716995971032104530046704956866108837547399 : ℚ) / 176906330293172414979493912320000000) 3 ap_14675 (by norm_num) (988472183286527117175923624789918756924388503957052569959045951971947) 398039243159637933703861302720000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_102726 : ¬ padicNorm 7 (harmonic 102726) < 1 :=
  bad 14675 1 ((531890654806328312063716995971032104530046704956866108837547399 : ℚ) / 176906330293172414979493912320000000) 3 ap_14675 (by norm_num) (433939288462785404440230471282774334291507575643811197586823998995684733) 174739227747081052895995111894080000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_102727 : ¬ padicNorm 7 (harmonic 102727) < 1 :=
  bad 14675 2 ((531890654806328312063716995971032104530046704956866108837547399 : ℚ) / 176906330293172414979493912320000000) 3 ap_14675 (by norm_num) (44577281285916556241931555623465559038938437950908873947397664056723785566891) 17950436648774395320846889859543156160000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem ap_102728 : Ap 102728 ((572416868992454498702643105760921243621252286308717649773639265384833024984447331 : ℚ) / 230501557006912010314994912686393668250560000000) 2 :=
  step 14675 3 ((531890654806328312063716995971032104530046704956866108837547399 : ℚ) / 176906330293172414979493912320000000) _ 3 2 ap_14675 (by norm_num) (by norm_num)
    (by norm_num [Q7, Finset.sum_range_succ])

theorem b_102729 : ¬ padicNorm 7 (harmonic 102729) < 1 :=
  bad 14675 4 ((531890654806328312063716995971032104530046704956866108837547399 : ℚ) / 176906330293172414979493912320000000) 3 ap_14675 (by norm_num) (1781933713173510854461327988233747831399943262945914165270035848678936530056904541403) 717551346962517088110579163192743489263993280000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_102730 : ¬ padicNorm 7 (harmonic 102730) < 1 :=
  bad 14675 5 ((531890654806328312063716995971032104530046704956866108837547399 : ℚ) / 176906330293172414979493912320000000) 3 ap_14675 (by norm_num) (18305805035431477007881222423125291472043372274939627928630136189797989322200979681833019) 7371404987345938046159979743479053865209002965440000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_102731 : ¬ padicNorm 7 (harmonic 102731) < 1 :=
  bad 14675 6 ((531890654806328312063716995971032104530046704956866108837547399 : ℚ) / 176906330293172414979493912320000000) 3 ap_14675 (by norm_num) (1880573657094911064496645860750084318221859082164168854782262500657616294924237846659827874889) 757271805755035561420060879027346682626786083642616640000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_117117 : ¬ padicNorm 7 (harmonic 117117) < 1 :=
  bad 16731 0 ((15398326223366036011889394092527285846269870266125305487052017 : ℚ) / 2042935308529161611529115008000000) 3 ap_16731 (by norm_num) (15243836688208598016542234067189262755805896588555243860860890500743) 2451522370234993933834938009600000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_117118 : ¬ padicNorm 7 (harmonic 117118) < 1 :=
  bad 16731 1 ((15398326223366036011889394092527285846269870266125305487052017 : ℚ) / 2042935308529161611529115008000000) 3 ap_16731 (by norm_num) (28795607504026041653248280152920517345756879339171742652099043736703527) 4630925757373903541014197900134400000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_117119 : ¬ padicNorm 7 (harmonic 117119) < 1 :=
  bad 16731 2 ((15398326223366036011889394092527285846269870266125305487052017 : ℚ) / 2042935308529161611529115008000000) 3 ap_16731 (by norm_num) (3372512755264025972386785323229898071022330877081829231212202101299114778713) 542369393777874208820041843865840793600000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_117120 : ¬ padicNorm 7 (harmonic 117120) < 1 :=
  bad 16731 3 ((15398326223366036011889394092527285846269870266125305487052017 : ℚ) / 2042935308529161611529115008000000) 3 ap_16731 (by norm_num) (205723278071105584315593904717023782332644667561250892587704766639592793581493) 33084533020450326738022552475816288409600000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_117121 : ¬ padicNorm 7 (harmonic 117121) < 1 :=
  bad 16731 4 ((15398326223366036011889394092527285846269870266125305487052017 : ℚ) / 2042935308529161611529115008000000) 3 ap_16731 (by norm_num) (24094516050965957140626673714362542410614760642461716117502592526071563865467641653) 3874893591888162717883939368520079514820761600000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_117122 : ¬ padicNorm 7 (harmonic 117122) < 1 :=
  bad 16731 5 ((15398326223366036011889394092527285846269870266125305487052017 : ℚ) / 2042935308529161611529115008000000) 3 ap_16731 (by norm_num) (1410998954460617416112238639386784846109948444779144638916011290603536891283060943641333) 226917643634562696922001373359904376467418620057600000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_117123 : ¬ padicNorm 7 (harmonic 117123) < 1 :=
  bad 16731 6 ((15398326223366036011889394092527285846269870266125305487052017 : ℚ) / 2042935308529161611529115008000000) 3 ap_16731 (by norm_num) (55086810181096964542437908720299467177054136447167440080227330587572651898071121840720481653) 8859091725136962250531855617344026761664490345668761600000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_117145 : ¬ padicNorm 7 (harmonic 117145) < 1 :=
  bad 16735 0 ((214062976803079991938357126711019213910886995087620382901817177490899411707 : ℚ) / 28400282421362717114518066155053208509568000000) 3 ap_16735 (by norm_num) (3184053349248961385517329288275212925704873554143752774726038080002938751957907957) 511205083584528908061325190790957753172224000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_117146 : ¬ padicNorm 7 (harmonic 117146) < 1 :=
  bad 16735 1 ((214062976803079991938357126711019213910886995087620382901817177490899411707 : ℚ) / 28400282421362717114518066155053208509568000000) 3 ap_16735 (by norm_num) (186499556825559415233906528402144046697567161228654295728058891055407610395016654765361) 29942815360796611731876000400198768476556676352000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_117147 : ¬ padicNorm 7 (harmonic 117147) < 1 :=
  bad 16735 2 ((214062976803079991938357126711019213910886995087620382901817177490899411707 : ℚ) / 28400282421362717114518066155053208509568000000) 3 ap_16735 (by norm_num) (428389482028309976792283295739724875264898883368901203791897860997412433400422994748034217) 68778646883749817148119172919256571190650685580544000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_117148 : ¬ padicNorm 7 (harmonic 117148) < 1 :=
  bad 16735 3 ((214062976803079991938357126711019213910886995087620382901817177490899411707 : ℚ) / 28400282421362717114518066155053208509568000000) 3 ap_16735 (by norm_num) (12546242760163114290315600882329322421900288258945947009740342448261032079795850918580814113279) 2014320231284380894816966217286267200460586628597392128000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_117149 : ¬ padicNorm 7 (harmonic 117149) < 1 :=
  bad 16735 4 ((214062976803079991938357126711019213910886995087620382901817177490899411707 : ℚ) / 28400282421362717114518066155053208509568000000) 3 ap_16735 (by norm_num) (47412251390656408903102655734322509432426167402533649262544785280277997236014991157723264022081341) 7612116154023675401513315335124803750540556869469544851712000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_117150 : ¬ padicNorm 7 (harmonic 117150) < 1 :=
  bad 16735 5 ((214062976803079991938357126711019213910886995087620382901817177490899411707 : ℚ) / 28400282421362717114518066155053208509568000000) 3 ap_16735 (by norm_num) (3366269848736605032120288557136898169706871289309600416065839339951328593908907133937424196993055211) 540460246935680953507445388793861066288379537732337684471552000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_117151 : ¬ padicNorm 7 (harmonic 117151) < 1 :=
  bad 16735 6 ((214062976803079991938357126711019213910886995087620382901817177490899411707 : ℚ) / 28400282421362717114518066155053208509568000000) 3 ap_16735 (by norm_num) (394361879049342016117923924757144757479870138660844679296036589903431957171310759185635519786404963023861) 63315458388761959384350734742589617776749951224881092073526788352000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_719096 : ¬ padicNorm 7 (harmonic 719096) < 1 :=
  bad 102728 0 ((572416868992454498702643105760921243621252286308717649773639265384833024984447331 : ℚ) / 230501557006912010314994912686393668250560000000) 2 ap_102728 (by norm_num) (58950915229992943057076682957498393304311150597872143691955029290390698629182905872731) 28812694625864001289374364085799208531320000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_719097 : ¬ padicNorm 7 (harmonic 719097) < 1 :=
  bad 102728 1 ((572416868992454498702643105760921243621252286308717649773639265384833024984447331 : ℚ) / 230501557006912010314994912686393668250560000000) 2 ap_102728 (by norm_num) (14130475429714078457838223828229407376650078496763586512772595662335481432649582865227747969) 6906374089124975245061745697001984485748872680000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_719098 : ¬ padicNorm 7 (harmonic 719098) < 1 :=
  bad 102728 2 ((572416868992454498702643105760921243621252286308717649773639265384833024984447331 : ℚ) / 230501557006912010314994912686393668250560000000) 2 ap_102728 (by norm_num) (5080598310278267195437275539216055192867159076886037811643361620327932862128717112484207894505981) 2483179897370795724386705603611366519866521423221320000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_719099 : ¬ padicNorm 7 (harmonic 719099) < 1 :=
  bad 102728 3 ((572416868992454498702643105760921243621252286308717649773639265384833024984447331 : ℚ) / 230501557006912010314994912686393668250560000000) 2 ap_102728 (by norm_num) (3653453164322791661971749402974726073135581227512852801685725422202901796835264866736802835952676431119) 1785652181019441834610755612851330053069495688917027990680000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_719100 : ¬ padicNorm 7 (harmonic 719100) < 1 :=
  bad 102728 4 ((572416868992454498702643105760921243621252286308717649773639265384833024984447331 : ℚ) / 230501557006912010314994912686393668250560000000) 2 ap_102728 (by norm_num) (2919109078293910537915427772976806132435329402766827367457385539685402549950632243044367342500664013664081) 1426736092634534025853993734668212712402527055444705364553320000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_719101 : ¬ padicNorm 7 (harmonic 719101) < 1 :=
  bad 102728 5 ((572416868992454498702643105760921243621252286308717649773639265384833024984447331 : ℚ) / 230501557006912010314994912686393668250560000000) 2 ap_102728 (by norm_num) (2099134257310229361725522026975394266640377810285764419400507424827306393740262309007974655804275357443174311181) 1025967350949586052525632748593646429701369608097343072355656965320000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem b_719102 : ¬ padicNorm 7 (harmonic 719102) < 1 :=
  bad 102728 6 ((572416868992454498702643105760921243621252286308717649773639265384833024984447331 : ℚ) / 230501557006912010314994912686393668250560000000) 2 ap_102728 (by norm_num) (754745821350150277237773170321029983964814482579040558234664871366899215472528268316811099517754545221879249419439731) 368887587001274614771643780389594167445557143961007799008548817537771320000000
    (by norm_num [Q7, Finset.sum_range_succ]) (by norm_num) (by norm_num)

theorem blk_0 (k : ℕ) (hk : k < 7) (h1 : 1 ≤ k) (h : padicNorm 7 (harmonic (7 * 0 + k)) < 1) :
    7 * 0 + k ∈ Jl := by
  interval_cases k
  · exact absurd h b_1
  · exact absurd h b_2
  · exact absurd h b_3
  · exact absurd h b_4
  · exact absurd h b_5
  · simp [Jl]

theorem blk_6 (k : ℕ) (hk : k < 7) (h : padicNorm 7 (harmonic (7 * 6 + k)) < 1) :
    7 * 6 + k ∈ Jl := by
  interval_cases k
  · simp [Jl]
  · exact absurd h b_43
  · exact absurd h b_44
  · exact absurd h b_45
  · exact absurd h b_46
  · exact absurd h b_47
  · simp [Jl]

theorem blk_42 (k : ℕ) (hk : k < 7) (h : padicNorm 7 (harmonic (7 * 42 + k)) < 1) :
    7 * 42 + k ∈ Jl := by
  interval_cases k
  · exact absurd h b_294
  · simp [Jl]
  · exact absurd h b_296
  · exact absurd h b_297
  · exact absurd h b_298
  · simp [Jl]
  · exact absurd h b_300

theorem blk_48 (k : ℕ) (hk : k < 7) (h : padicNorm 7 (harmonic (7 * 48 + k)) < 1) :
    7 * 48 + k ∈ Jl := by
  interval_cases k
  · exact absurd h b_336
  · simp [Jl]
  · exact absurd h b_338
  · exact absurd h b_339
  · exact absurd h b_340
  · simp [Jl]
  · exact absurd h b_342

theorem blk_295 (k : ℕ) (hk : k < 7) (h : padicNorm 7 (harmonic (7 * 295 + k)) < 1) :
    7 * 295 + k ∈ Jl := by
  interval_cases k
  · exact absurd h b_2065
  · exact absurd h b_2066
  · exact absurd h b_2067
  · exact absurd h b_2068
  · exact absurd h b_2069
  · exact absurd h b_2070
  · exact absurd h b_2071

theorem blk_299 (k : ℕ) (hk : k < 7) (h : padicNorm 7 (harmonic (7 * 299 + k)) < 1) :
    7 * 299 + k ∈ Jl := by
  interval_cases k
  · exact absurd h b_2093
  · exact absurd h b_2094
  · exact absurd h b_2095
  · simp [Jl]
  · exact absurd h b_2097
  · exact absurd h b_2098
  · exact absurd h b_2099

theorem blk_337 (k : ℕ) (hk : k < 7) (h : padicNorm 7 (harmonic (7 * 337 + k)) < 1) :
    7 * 337 + k ∈ Jl := by
  interval_cases k
  · exact absurd h b_2359
  · exact absurd h b_2360
  · exact absurd h b_2361
  · exact absurd h b_2362
  · exact absurd h b_2363
  · exact absurd h b_2364
  · exact absurd h b_2365

theorem blk_341 (k : ℕ) (hk : k < 7) (h : padicNorm 7 (harmonic (7 * 341 + k)) < 1) :
    7 * 341 + k ∈ Jl := by
  interval_cases k
  · exact absurd h b_2387
  · exact absurd h b_2388
  · exact absurd h b_2389
  · simp [Jl]
  · exact absurd h b_2391
  · exact absurd h b_2392
  · exact absurd h b_2393

theorem blk_2096 (k : ℕ) (hk : k < 7) (h : padicNorm 7 (harmonic (7 * 2096 + k)) < 1) :
    7 * 2096 + k ∈ Jl := by
  interval_cases k
  · exact absurd h b_14672
  · exact absurd h b_14673
  · exact absurd h b_14674
  · simp [Jl]
  · exact absurd h b_14676
  · exact absurd h b_14677
  · exact absurd h b_14678

theorem blk_2390 (k : ℕ) (hk : k < 7) (h : padicNorm 7 (harmonic (7 * 2390 + k)) < 1) :
    7 * 2390 + k ∈ Jl := by
  interval_cases k
  · exact absurd h b_16730
  · simp [Jl]
  · exact absurd h b_16732
  · exact absurd h b_16733
  · exact absurd h b_16734
  · simp [Jl]
  · exact absurd h b_16736

theorem blk_14675 (k : ℕ) (hk : k < 7) (h : padicNorm 7 (harmonic (7 * 14675 + k)) < 1) :
    7 * 14675 + k ∈ Jl := by
  interval_cases k
  · exact absurd h b_102725
  · exact absurd h b_102726
  · exact absurd h b_102727
  · simp [Jl]
  · exact absurd h b_102729
  · exact absurd h b_102730
  · exact absurd h b_102731

theorem blk_16731 (k : ℕ) (hk : k < 7) (h : padicNorm 7 (harmonic (7 * 16731 + k)) < 1) :
    7 * 16731 + k ∈ Jl := by
  interval_cases k
  · exact absurd h b_117117
  · exact absurd h b_117118
  · exact absurd h b_117119
  · exact absurd h b_117120
  · exact absurd h b_117121
  · exact absurd h b_117122
  · exact absurd h b_117123

theorem blk_16735 (k : ℕ) (hk : k < 7) (h : padicNorm 7 (harmonic (7 * 16735 + k)) < 1) :
    7 * 16735 + k ∈ Jl := by
  interval_cases k
  · exact absurd h b_117145
  · exact absurd h b_117146
  · exact absurd h b_117147
  · exact absurd h b_117148
  · exact absurd h b_117149
  · exact absurd h b_117150
  · exact absurd h b_117151

theorem blk_102728 (k : ℕ) (hk : k < 7) (h : padicNorm 7 (harmonic (7 * 102728 + k)) < 1) :
    7 * 102728 + k ∈ Jl := by
  interval_cases k
  · exact absurd h b_719096
  · exact absurd h b_719097
  · exact absurd h b_719098
  · exact absurd h b_719099
  · exact absurd h b_719100
  · exact absurd h b_719101
  · exact absurd h b_719102

theorem key (m k : ℕ) (hk : k < 7) (hm : m ∈ Jl) (h : padicNorm 7 (harmonic (7 * m + k)) < 1) :
    7 * m + k ∈ Jl := by
  simp only [Jl, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact blk_6 k hk h
  · exact blk_42 k hk h
  · exact blk_48 k hk h
  · exact blk_295 k hk h
  · exact blk_299 k hk h
  · exact blk_337 k hk h
  · exact blk_341 k hk h
  · exact blk_2096 k hk h
  · exact blk_2390 k hk h
  · exact blk_14675 k hk h
  · exact blk_16731 k hk h
  · exact blk_16735 k hk h
  · exact blk_102728 k hk h

theorem tree (n : ℕ) (hn : 1 ≤ n) (h : padicNorm 7 (harmonic n) < 1) : n ∈ Jl := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have e : 7 * (n / 7) + n % 7 = n := Nat.div_add_mod n 7
    have hk : n % 7 < 7 := Nat.mod_lt _ (by norm_num)
    by_cases h7 : n < 7
    · have h0 : n / 7 = 0 := by omega
      have := blk_0 (n % 7) hk (by omega) (by rw [← h0, e]; exact h)
      rwa [← h0, e] at this
    · have hd := descent 7 n h
      have hm := ih (n / 7) (by omega) (by omega) hd
      have := key (n / 7) (n % 7) hk hm (by rw [e]; exact h)
      rwa [e] at this

theorem finite7 : (EswarathasanLevineConjecture.harmonicNumDivisibleSet 7).Finite := by
  refine Set.Finite.subset (Jl.finite_toSet) ?_
  intro n hn
  obtain ⟨h1, h2⟩ := hn
  exact tree n h1 ((dvd_num_iff 7 (harmonic n)).mp h2)

end OMA.EswLev7

theorem OMA.solution :
    OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R1_H2_R1.H1 := by
  intro p _ _ h
  subst h
  exact OMA.EswLev7.finite7
