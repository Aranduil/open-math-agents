import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @walterreade (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/019055df7be83c46fe66609c0c3c83f85a6212cb/reductions/OeisA56777.comesFromPrimeQuadruple_of_a.R2.H2.R1.H3.R1.H2.R1.H1.R1.lean
-- Source: https://lefttosolve.com/r/168008#reductions/OeisA56777.comesFromPrimeQuadruple_of_a.R2.H2.R1.H3.R1.H2.R1.H1.R1.lean

-- Credit: Browser ChatGPT suggested combining the two divisor identities
-- to bound a quotient. GPT-6 adapted the factor test in @charlesbreeze's
-- H1 draft (8f4c6a04417d5f7c9680d063eff62d55e9fa250e) to the next range,
-- using distinctness for a stronger bound on the product and sum.

open ArithmeticFunction

namespace FivePrimeFactors

-- After the size estimate the search is only over p, a small quotient h
-- and the two signs of the difference. Recover the unordered pair r,s
-- from the least prime factor of the quotient D / h.
private def rejects (p h D : ℕ) : Bool :=
  if h ∣ D then
    let R := D / h
    let r := R.minFac
    let s := R / r
    decide (s ≤ 1 ∨ R ≤ p * (r + s) ∨
      ¬ (R - p * (r + s - 1)) ∣ (p * ((r - 1) * (s - 1)) - h))
  else true

private def row (p : ℕ) : Bool :=
  (List.range' 1 (p / 4)).all fun h =>
    rejects p h (p^2 * (p-1) - 12) && rejects p h (p^2 * (p-1) + 12)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma verified : (List.range' 151 150).all row = true := by
  decide +kernel

private lemma residue (p h r s t : ℕ) (hr : r.Prime) (hs : s.Prime)
    (hh : 0 < h) (hb : p * (r+s) < r*s)
    (he : p * ((r+s-1)*t + (r-1)*(s-1)) = r*s*t + h)
    (hc : rejects p h (r*s*h) = true) : False := by
  unfold rejects at hc
  rw [if_pos (dvd_mul_left h (r*s)), Nat.mul_div_cancel _ hh] at hc
  have hj : (r*s).minFac = r ∨ (r*s).minFac = s := by
    have hf := Nat.minFac_prime (show r*s ≠ 1 by nlinarith [hr.two_le, hs.two_le])
    rcases hf.dvd_mul.mp (Nat.minFac_dvd (r*s)) with h | h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hf hr).mp h)
    · exact .inr ((Nat.prime_dvd_prime_iff_eq hf hs).mp h)
  have hd : (r*s - p*(r+s-1)) ∣ (p*((r-1)*(s-1)) - h) := by
    refine ⟨t, ?_⟩
    rw [Nat.sub_mul (r*s) (p*(r+s-1)) t, mul_assoc p]
    rw [mul_add] at he
    omega
  rcases hj with h₁ | h₂
  · simp only [h₁, Nat.mul_div_cancel_left _ hr.pos, decide_eq_true_eq] at hc
    exact hc.elim (not_le.mpr hs.one_lt) (fun h => h.elim (not_le.mpr hb) (fun h' => h' hd))
  · simp only [h₂, Nat.mul_div_cancel _ hs.pos, decide_eq_true_eq] at hc
    rw [add_comm s r, mul_comm (s-1) (r-1)] at hc
    exact hc.elim (not_le.mpr hr.one_lt) (fun h => h.elim (not_le.mpr hb) (fun h' => h' hd))

-- Write R = r*s, X = r+s. Adding the sigma and totient relations
-- leaves the small linear equation below after removing twice each input.
private lemma size (p q R X t : ℕ) (lp : 5 ≤ p) (up : p ≤ 300)
    (lr : 30 ≤ R) (lx : 11 ≤ X)
    (gap : p^2*q ≤ R^2*t + 12)
    (eq : q + 2*p + 1 = (X^2+X+1)*(t+1) + 2*R*(X-1)) :
    p * X < R := by
  have h₁ : 600 ≤ 2 * R * (X-1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 lr) (by omega : 10 ≤ X-1)
  have h₂ : X ^ 2 * t < q := by
    nlinarith only [up, lx, eq, h₁, Nat.zero_le X, Nat.zero_le (X*t), Nat.zero_le t,
      Nat.zero_le (X^2)]
  by_contra! h
  have h₃ := Nat.mul_le_mul_left (p^2) h₂
  have h₄ := Nat.mul_le_mul_right t (Nat.pow_le_pow_left h 2)
  nlinarith only [gap, h₃, h₄, show 12 < p^2 by nlinarith]

private lemma combine (p q r s t : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hφ : p*(p-1)*(q-1) + r^2*s^2*t = r*(r-1)*(s*(s-1))*(t-1) + p^2*q)
    (hσ : (1+p+p^2)*(1+q) + r^2*s^2*t =
        (1+r+r^2)*(1+s+s^2)*(1+t) + p^2*q) :
    q + 2*p + 1 = ((r+s)^2+(r+s)+1)*(t+1) + 2*(r*s)*(r+s-1) ∧
    (r*s) * (p * ((r+s-1)*t + (r-1)*(s-1))) =
      p^2*q + p^2*(p-1) := by
  constructor
  · zify [hp,hq,hr,hs,ht,show 1 ≤ r+s by omega] at hφ hσ ⊢
    linarith only [hφ, hσ]
  · zify [hp,hq,hr,hs,ht,show 1 ≤ r+s by omega] at hφ ⊢
    linear_combination p * hφ

-- The products are twelve apart and coprime, hence none of their
-- prime factors can divide twelve.
private lemma big {n m a : ℕ} (cop : n.Coprime m) (gap : n+12 = m ∨ m+12 = n)
    (ha : a.Prime) (hd : a ∣ n) : 5 ≤ a := by
  by_contra! h
  have l := ha.two_le
  have ht : a ∣ 12 := by interval_cases a <;> decide
  have hd' : a ∣ m := by
    rcases gap with h₁|h₁
    · rw [← h₁]
      exact dvd_add hd ht
    · rw [← h₁] at hd
      exact (Nat.dvd_add_left ht).mp hd
  exact ha.ne_one (Nat.eq_one_of_dvd_coprimes cop hd hd')

private lemma finish (p q r s t : ℕ) (lp : 151 ≤ p) (up : p ≤ 300)
    (hr : r.Prime) (hs : s.Prime)
    (gap : p^2*q + 12 = r^2*s^2*t ∨ r^2*s^2*t + 12 = p^2*q)
    (hb : p*(r+s) < r*s)
    (eq : (r*s) * (p * ((r+s-1)*t + (r-1)*(s-1))) = p^2*q + p^2*(p-1)) :
    False := by
  let R := r*s
  let a := p * ((r+s-1)*t + (r-1)*(s-1))
  let D := p^2*(p-1)
  have hR : 4*p^2 < R := by
    have hs₁ : 4*R ≤ (r+s)^2 := by
      unfold R
      zify
      nlinarith [sq_nonneg ((r:ℤ)-s)]
    have hs₂ : (p*(r+s))^2 < R^2 := Nat.pow_lt_pow_left hb (by decide)
    rw [mul_pow] at hs₂
    have h : 4*p^2 * R < R * R := by
      rw [show 4*p^2 * R = p^2 * (4*R) by ring, ← pow_two R]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hs₁) hs₂
    exact Nat.lt_of_mul_lt_mul_right h
  have dpos : 12 < D := by
    have := Nat.mul_le_mul (Nat.pow_le_pow_left (show 5 ≤ p by omega) 2) (show 4 ≤ p-1 by omega)
    exact lt_of_lt_of_le (by decide : 12 < 5^2*4) this
  have dp : D+12 ≤ p^3 := by
    have he : p^2 * (p-1) + p^2 = p^3 := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ p by omega)]
      ring
    unfold D
    have : 12 ≤ p^2 := by nlinarith
    omega
  change R * a = p^2*q + D at eq
  have mm : r^2*s^2*t = R*(R*t) := by unfold R; ring
  rw [mm] at gap
  have hlt : R*t < a := by
    exact Nat.lt_of_mul_lt_mul_left (show R * (R*t) < R*a by omega)
  let h := a - R*t
  have hh : 0 < h := Nat.sub_pos_of_lt hlt
  have hh' : a = R*t + h := (Nat.add_sub_of_le hlt.le).symm
  have factor : R*h = D - 12 ∨ R*h = D + 12 := by
    rw [hh', mul_add] at eq
    omega
  have small : 4*h ≤ p := by
    have hle : p^2 * (4*h) ≤ p^2 * p := by
      rw [show p^2 * (4*h) = (4*p^2)*h by ring, ← pow_succ]
      change _ ≤ p^3
      exact le_trans (Nat.mul_le_mul_right h hR.le) (by omega)
    exact Nat.le_of_mul_le_mul_left hle (by positivity)
  have hc := List.all_eq_true.mp verified p (List.mem_range'_1.mpr (by omega))
  have hw := List.all_eq_true.mp hc h (List.mem_range'_1.mpr (by omega))
  apply residue p h r s t hr hs hh hb hh'
  change rejects p h (R*h) = true
  rcases factor with hf|hf
  · rw [hf]
    exact (Bool.and_eq_true _ _ |>.mp hw).1
  · rw [hf]
    exact (Bool.and_eq_true _ _ |>.mp hw).2

private lemma sum1 (p : ℕ) (h : p.Prime) : sigma 1 p = 1+p := by
  rw [sigma_one_apply, h.divisors, Finset.sum_pair h.ne_one.symm]

private lemma sum2 (p : ℕ) (h : p.Prime) : sigma 1 (p^2) = 1+p+p^2 := by
  rw [sigma_one_apply_prime_pow h]
  simp [Finset.sum_range_succ]

end FivePrimeFactors

open FivePrimeFactors

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro p q m low up hp hq _ _ pq _ _ _ gap hφ hσ cop _ _ hm
  obtain ⟨r,s,t,hr,hs,ht,rs,rt,st,rfl⟩ := hm
  have lp := big cop gap hp (dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) q)
  have lr := big cop.symm (Or.symm gap) hr
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self r (by decide : 2 ≠ 0)) (s^2)) t)
  have ls := big cop.symm (Or.symm gap) hs
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self s (by decide : 2 ≠ 0)) (r^2)) t)
  have a : (p^2).Coprime q := ((Nat.coprime_primes hp hq).mpr pq).pow_left _
  have b : (r^2).Coprime (s^2) := (((Nat.coprime_primes hr hs).mpr rs).pow_left _).pow_right _
  have c : (r^2*s^2).Coprime t :=
    (((Nat.coprime_primes hr ht).mpr rt).pow_left _).mul_left
      (((Nat.coprime_primes hs ht).mpr st).pow_left _)
  rw [Nat.totient_mul a, Nat.totient_mul c, Nat.totient_mul b,
    Nat.totient_prime_pow_succ hp 1, Nat.totient_prime_pow_succ hr 1,
    Nat.totient_prime_pow_succ hs 1, Nat.totient_prime hq, Nat.totient_prime ht] at hφ
  simp only [pow_one] at hφ
  rw [isMultiplicative_sigma.map_mul_of_coprime a, isMultiplicative_sigma.map_mul_of_coprime c,
    isMultiplicative_sigma.map_mul_of_coprime b,
    sum1 _ hq, sum1 _ ht, sum2 _ hp, sum2 _ hr, sum2 _ hs] at hσ
  obtain ⟨hqeq, hprod⟩ := combine p q r s t hp.pos hq.pos hr.pos hs.pos ht.pos hφ hσ
  have bound : 30 ≤ r*s := by
    rcases lt_or_gt_of_ne rs with h|h
    · exact Nat.mul_le_mul lr (show 6 ≤ s by omega)
    · exact Nat.mul_le_mul (show 6 ≤ r by omega) ls
  have hb := size p q (r*s) (r+s) t lp up bound (by omega)
    (by rw [mul_pow]; omega) hqeq
  exact finish p q r s t low up hr hs gap hb hprod
