import OMAReductions.R_oeis_a323250_R3

-- Reduction oeis-a323250.R3.H2.R2 of step oeis-a323250.R3.H2
-- Credit: @kumagi

namespace OMA.R_oeis_a323250_R3_H2_R2

/-- The ternary test forces a positive quotient in one residue class. -/
def H1 : Prop :=
  ∀ a m : ℕ, 0 < a → 0 < m → Odd m → ¬ 3 ∣ m →
    (m^6 ≡ 27*(2*a+1)*(m^2).divisors.card [MOD ∑ j ∈ Finset.range (2*a+1), 3^j]) →
    ∃ r : ℕ, m^6 = 27*(2*a+1)*(m^2).divisors.card +
      (∑ j ∈ Finset.range (2*a+1), 3^j) * (18*r+16)

/-- A test using only the divisor sum of the cofactor as modulus. -/
def H2 : Prop :=
  ∀ a m r : ℕ, 0 < a → 0 < m → Odd m → ¬ 3 ∣ m →
    m^6 = 27*(2*a+1)*(m^2).divisors.card +
      (∑ j ∈ Finset.range (2*a+1), 3^j) * (18*r+16) →
    ¬ (∑ d ∈ (m^2).divisors, d) ∣
      (3^(2*a))^3 * (18*r+16) +
        2*((3^(2*a+1))^2 + 3^(2*a+1) + 1)*((2*a+1)*(m^2).divisors.card)

theorem geom (a : ℕ) :
    3^(2*a+1) = 2*(∑ j ∈ Finset.range (2*a+1), 3^j) + 1 := by
  have h := geom_sum_mul_of_one_le (show (1:ℕ) ≤ 3 by decide) (2*a+1)
  have hp : 0 < (3:ℕ)^(2*a+1) := by positivity
  omega

theorem growth (a : ℕ) (ha : 6 ≤ a) :
    (27*(2*a+1))^2 < ∑ j ∈ Finset.range (2*a+1), 3^j := by
  suffices 2*(27*(2*a+1))^2 + 1 < (3:ℕ)^(2*a+1) by
    have := geom a
    omega
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    rw [show 2*(a+1)+1 = (2*a+1)+2 by omega, pow_add]
    nlinarith

theorem sixth {m : ℕ} (ho : Odd m) (h3 : ¬ 3 ∣ m) : m^6 % 18 = 1 := by
  rw [Nat.pow_mod]
  rw [Nat.odd_iff] at ho
  rw [Nat.dvd_iff_mod_eq_zero] at h3
  have h : m%18 = 1 ∨ m%18 = 5 ∨ m%18 = 7 ∨ m%18 = 11 ∨ m%18 = 13 ∨ m%18 = 17 := by omega
  rcases h with h|h|h|h|h|h <;> rw [h]

theorem tau_odd {m : ℕ} (hm : 0 < m) : Odd (m^2).divisors.card := by
  rw [Nat.card_divisors (by positivity : m^2 ≠ 0)]
  refine Finset.prod_induction _ Odd (fun _ _ => Odd.mul) (by decide) ?_
  intro p _
  simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact ⟨m.factorization p, rfl⟩

theorem upper {a m : ℕ} (ha : 0 < a) (hm : 0 < m) (ho : Odd m) (h3 : ¬ 3 ∣ m)
    (hc : m^6 ≡ 27*(2*a+1)*(m^2).divisors.card [MOD ∑ j ∈ Finset.range (2*a+1), 3^j]) :
    27*(2*a+1)*(m^2).divisors.card ≤ m^6 := by
  have ht := Nat.card_divisors_le_self (m^2)
  have hb := Nat.mul_le_mul_left (27*(2*a+1)) ht
  by_cases easy : 27*(2*a+1) ≤ m^4
  · exact hb.trans ((Nat.mul_le_mul_right _ easy).trans_eq (by ring))
  have lt : m^4 < 27*(2*a+1) := by omega
  by_cases large : 6 ≤ a
  · have h2 : m^2 ≤ 27*(2*a+1) :=
      (Nat.pow_le_pow_right hm (by decide : 2 ≤ 4)).trans lt.le
    have small := hb.trans ((Nat.mul_le_mul_left _ h2).trans_eq
      (sq (27*(2*a+1))).symm)
    have bd := small.trans_lt (growth a large)
    by_contra! bad
    exact (ne_of_lt bad) (hc.eq_of_lt_of_lt (bad.trans bd) bd)
  have tiny : m < 5 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 4
    norm_num at this
    omega
  obtain rfl : m = 1 := by
    rw [Nat.odd_iff] at ho
    rw [Nat.dvd_iff_mod_eq_zero] at h3
    omega
  have h5 : a ≤ 5 := by omega
  interval_cases a <;> exfalso <;> exact (by decide : ¬ _) hc

theorem normalized : H1 := by
  intro a m ha hm ho h3 hc
  have le := upper ha hm ho h3 hc
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' le).mp hc.symm
  have e := Nat.sub_eq_iff_eq_add le |>.mp ht
  let D := ∑ j ∈ Finset.range (2*a+1), 3^j
  have hD : D % 18 = 13 := by
    have pow : (3:ℕ)^(2*a+1) % 36 = 27 := by
      clear D e ht le hc
      induction a, ha using Nat.le_induction with
      | base => decide
      | succ a ha ih =>
        rw [show 2*(a+1)+1 = (2*a+1)+2 by omega, pow_add, Nat.mul_mod, ih]
        decide
    have h : 3^(2*a+1) = 2*D + 1 := geom a
    omega
  have hT : Odd ((2*a+1)*(m^2).divisors.card) :=
    Odd.mul ⟨a, rfl⟩ (tau_odd hm)
  have h9 : 27*(2*a+1)*(m^2).divisors.card % 18 = 9 := by
    rw [mul_assoc]
    obtain ⟨s, hs⟩ := hT
    omega
  have h : (D*t + 27*(2*a+1)*(m^2).divisors.card) % 18 = 1 := e ▸ sixth ho h3
  rw [Nat.add_mod, h9, Nat.mul_mod D, hD] at h
  have ht' : t = 18*(t/18)+16 := by omega
  exact ⟨t/18, by rw [← ht', add_comm]; exact e⟩

/-- In particular the sixth power exceeds 24 times the square of the ternary part. -/
theorem size_bound {a m : ℕ} (ha : 0 < a) (hm : 0 < m) (ho : Odd m) (h3 : ¬ 3 ∣ m)
    (hc : m^6 ≡ 27*(2*a+1)*(m^2).divisors.card [MOD ∑ j ∈ Finset.range (2*a+1), 3^j]) :
    24 * (3^a)^2 < m^6 := by
  obtain ⟨r, hr⟩ := normalized a m ha hm ho h3 hc
  have g := geom a
  rw [pow_succ] at g
  rw [← pow_mul, mul_comm a 2]
  obtain ⟨s, hs⟩ := tau_odd hm
  rw [hs] at hr
  rw [hr]
  nlinarith [Nat.zero_le (a*s),
    Nat.zero_le ((∑ j ∈ Finset.range (2*a+1), 3^j) * r)]

/-- Two distinct passing exponents force the earlier geometric sum to
be less than four times the cube of the cofactor. -/
theorem separation {a b m : ℕ} (ha : 0 < a) (hab : a < b)
    (hm : 0 < m) (ho : Odd m) (h3 : ¬ 3 ∣ m)
    (ca : m^6 ≡ 27*(2*a+1)*(m^2).divisors.card [MOD ∑ j ∈ Finset.range (2*a+1), 3^j])
    (cb : m^6 ≡ 27*(2*b+1)*(m^2).divisors.card [MOD ∑ j ∈ Finset.range (2*b+1), 3^j]) :
    (∑ j ∈ Finset.range (2*a+1), 3^j) < 4*m^3 := by
  have bm : b ≤ m := by
    have sz := size_bound (ha.trans hab) hm ho h3 cb
    by_contra! bad
    have cube : m^3 ≤ 3^(m+1) := by
      have growth' (n : ℕ) (hn : 3 ≤ n) : n^3 ≤ 3^(n+1) := by
        induction n, hn using Nat.le_induction with
        | base => decide
        | succ n hn ih =>
          rw [pow_succ (3:ℕ) (n+1)]
          nlinarith [Nat.mul_le_mul_left (n^2) hn, Nat.mul_le_mul_left n hn]
      by_cases h : 3 ≤ m
      · exact growth' m h
      · interval_cases m <;> decide
    have le := Nat.pow_le_pow_left (cube.trans
      (Nat.pow_le_pow_right (by decide : 0 < 3) bad)) 2
    rw [← pow_mul, show 3 * 2 = (6 : ℕ) by rfl] at le
    omega
  let A := ∑ j ∈ Finset.range (2*a+1), 3^j
  let B := ∑ j ∈ Finset.range (2*b+1), 3^j
  let d := b - a
  let Q := (3:ℕ)^(2*d)
  let T := (m^2).divisors.card
  obtain ⟨r, er⟩ := normalized a m ha hm ho h3 ca
  obtain ⟨s, es⟩ := normalized b m (ha.trans hab) hm ho h3 cb
  let u := 18*r+16
  let v := 18*s+16
  change m^6 = 27*(2*a+1)*T + A*u at er
  change m^6 = 27*(2*b+1)*T + B*v at es
  have rel : 2*B+1 = Q*(2*A+1) := by
    have ga : 3^(2*a+1) = 2*A+1 := geom a
    have gb : 3^(2*b+1) = 2*B+1 := geom b
    rw [← ga, ← gb]
    unfold Q
    rw [← pow_add, show 2*d+(2*a+1) = 2*b+1 by unfold d; omega]
  have q9 : 9 ∣ Q := by
    exact pow_dvd_pow 3 (by unfold d; omega : 2 ≤ 2*d)
  have q1 : 0 < Q := by unfold Q; positivity
  let F := (Q-1)/2
  have split : B = Q*A + F := by
    rw [mul_add, ← mul_assoc, mul_one, mul_comm Q 2, mul_assoc] at rel
    unfold F
    omega
  have tt : 0 < T := by
    obtain ⟨k, hk⟩ := tau_odd hm
    unfold T
    omega
  have key : A*u = A*(Q*v) + (54*d*T + F*v) := by
    rw [split, show b = a+d by unfold d; omega] at es
    nlinarith only [er, es]
  have big : Q*v < u := by
    by_contra! he
    have hd : 0 < d := by unfold d; omega
    have pos : 0 < 54*d*T := by positivity
    have := Nat.mul_le_mul_left A he
    omega
  have step : Q*v + 16 ≤ u := by
    have dvd : 18 ∣ Q*v := by
      obtain ⟨z, hz⟩ := q9
      exact ⟨z*(9*s+8), by unfold v; rw [hz]; ring⟩
    unfold u at *
    omega
  have lower : A*16 ≤ 54*d*T + F*v := by
    have h := Nat.mul_le_mul_left A step
    rw [mul_add] at h
    omega
  have upperF : A*(F*v) ≤ m^6 := by
    have af : A*F ≤ B := calc
      A*F ≤ A*Q := Nat.mul_le_mul_left _ (by unfold F; omega)
      _ ≤ B := by rw [split, mul_comm A Q]; omega
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right v af).trans (by omega)
  have small : 54*d*T ≤ 54*m^3 := by
    have le := Nat.mul_le_mul (show d ≤ m by unfold d; omega) (Nat.card_divisors_le_self (m^2))
    unfold T
    nlinarith
  change A < 4*m^3
  by_contra! large
  have h := Nat.mul_le_mul_left A lower
  have h1 := Nat.mul_le_mul_left A small
  have h2 := Nat.mul_le_mul_left A large
  have h3' := Nat.mul_le_mul_right (m^3) large
  have pos : 0 < m^6 := by positivity
  nlinarith only [h, h1, h2, h3', pos, upperF]

/-- Divide before passing to the smaller modulus. No coprimality between
the two divisor sums is needed, even when they share prime factors. -/
theorem residual_iff {a m t : ℕ} (h3 : ¬ 3 ∣ m)
    (eq : m^6 = 27*(2*a+1)*(m^2).divisors.card +
      (∑ j ∈ Finset.range (2*a+1), 3^j) * t) :
    (((3^a*m)^2)^3 ≡ ((3^a*m)^2).divisors.card [MOD ∑ d ∈ ((3^a*m)^2).divisors, d]) ↔
      (∑ d ∈ (m^2).divisors, d) ∣ (3^(2*a))^3 * t +
        2*((3^(2*a+1))^2 + 3^(2*a+1) + 1)*((2*a+1)*(m^2).divisors.card) := by
  let D := ∑ j ∈ Finset.range (2*a+1), 3^j
  let T := (2*a+1)*(m^2).divisors.card
  let Y := (3^(2*a))^3 * t + 2*((3^(2*a+1))^2 + 3^(2*a+1) + 1)*T
  have hd : 0 < D := by
    have g : 3^(2*a+1) = 2*D+1 := geom a
    have hp : (1:ℕ) < 3^(2*a+1) := one_lt_pow₀ (by decide) (by omega)
    omega
  have cp : Nat.Coprime (3^(2*a)) (m^2) :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left _).pow_right _
  have sqn : (3^a*m)^2 = 3^(2*a)*m^2 := by rw [mul_pow, ← pow_mul, mul_comm a 2]
  have s : (∑ d ∈ (3^(2*a)).divisors, d) = D := by
    rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three]
  have c : (3^(2*a)).divisors.card = 2*a+1 := by
    rw [← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_three]
  have g : 3^(2*a+1) = 2*D + 1 := geom a
  have e : (3^(2*a)*m^2)^3 = T + D*Y := by
    calc
      _ = (3^(2*a))^3 * m^6 := by ring
      _ = (3^(2*a+1))^3 * T + (3^(2*a))^3 * D * t := by
        rw [eq, pow_succ (3:ℕ) (2*a)]
        unfold T D
        ring
      _ = T + D*Y := by unfold Y; rw [g]; ring
  rw [sqn, cp.sum_divisors_mul, cp.card_divisors_mul, s, c, e]
  change T + D*Y ≡ T [MOD D * (∑ d ∈ (m^2).divisors, d)] ↔ _ ∣ Y
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.le_add_right T (D*Y)),
    Nat.add_sub_cancel_left, Nat.mul_dvd_mul_iff_left hd]

theorem main : H1 → H2 → OMA.R_oeis_a323250_R3.H2 := by
  intro first residual a m ha hm ho h3 test _ full
  obtain ⟨r, hr⟩ := first a m ha hm ho h3 test
  exact residual a m r ha hm ho h3 hr ((residual_iff h3 hr).mp full)

theorem residual_exact : OMA.R_oeis_a323250_R3.H2 ↔ H2 := by
  refine ⟨?_, main normalized⟩
  intro h a m r ha hm ho h3 eq hd
  have full := (residual_iff h3 eq).mpr hd
  exact h a m ha hm ho h3 (WangDensity.ternary_test h3 full)
    (fun _ hl => WangSieve.root_budget (by positivity) hl full) full

end OMA.R_oeis_a323250_R3_H2_R2
