import OMAStatements.S_oeis_a220290
import Mathlib

/-!
# A divisibility sieve on the part coprime to 5

Source: https://oeis.org/A220290, conjecture in the comments.
Write n = 5^a m and d = σ(m) - m. The equation becomes
(5^(a+1) - 1) d = m + 3. Outside the excluded family d > 1.
A proper-divisor estimate bounds the quotient by the least prime of m.
Excluding semiprime cores lets us sieve only up to the cube root of m.
-/

namespace OMA.R_oeis_a220290_R2

open ArithmeticFunction Finset OMA.S_oeis_a220290

/-- Bound any integral quotient above 4 by the least prime of the core. -/
def H1 : Prop := ∀ m d t : ℕ, 1 < m → 1 < d → 5 ≤ t →
    ArithmeticFunction.sigma 1 m = m + d → t * d = m + d + 3 → t ≤ m.minFac

/-- Only the 5-free core is searched. No exponent has to be specified. -/
def H2 : Prop := ∀ B : ℕ, ∃ m d : ℕ, B < m ∧ 27 ≤ m ∧ m.Coprime 5 ∧
    1 < d ∧ ArithmeticFunction.sigma 1 m = m + d ∧ d ∣ m + 3 ∧ 4 * d ≤ m + 3 ∧
    ∀ r : ℕ, r.Prime → r ^ 3 ≤ m → r ≠ 5 → ¬ r * d ∣ m + d + 3

lemma balance {a m d : ℕ} (hm : 0 < m) (hc : m.Coprime 5)
    (hs : ArithmeticFunction.sigma 1 m = m + d) :
    IsFourHyperperfect (5 ^ a * m) ↔ 5 ^ (a + 1) * d = m + d + 3 := by
  have hgeom : ArithmeticFunction.sigma 1 (5 ^ a) * 4 + 1 = 5 ^ (a + 1) := by
    rw [sigma_one_apply_prime_pow Nat.prime_five]
    exact geom_sum_mul_add 4 (a + 1)
  have he : 4 * ArithmeticFunction.sigma 1 (5 ^ a * m) + (m + d) =
      5 * (5 ^ a * m) + 5 ^ (a + 1) * d := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.symm.pow_left a), hs]
    rw [show 4 * (ArithmeticFunction.sigma 1 (5 ^ a) * (m + d)) + (m + d) =
          (ArithmeticFunction.sigma 1 (5 ^ a) * 4 + 1) * (m + d) by ring, hgeom, pow_succ]
    ring
  unfold IsFourHyperperfect
  rw [and_iff_right (by positivity : 0 < 5 ^ a * m)]
  omega

lemma core_not_prime {m d : ℕ} (hs : ArithmeticFunction.sigma 1 m = m + d)
    (hd : 1 < d) : ¬m.Prime := by
  intro hp
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    hp.properDivisors, sum_singleton] at hs
  omega

theorem H1_holds : H1 := by
  intro m d t hm hd ht hs he
  let p := m.minFac
  let b := m / p
  have hp : 2 ≤ p := (Nat.minFac_prime (by omega : m ≠ 1)).two_le
  have hb : p ≤ b := Nat.minFac_le_div (by omega) (core_not_prime hs hd)
  have hmb : p * b = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hsub : ({1, b} : Finset ℕ) ⊆ m.properDivisors := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Nat.one_mem_properDivisors_iff_one_lt.mpr hm
    · apply Nat.mem_properDivisors.mpr
      exact ⟨⟨p, by rw [mul_comm, hmb]⟩, by nlinarith⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => i) hsub
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair (by omega : 1 ≠ b)] at hsum
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  have hbd : 1 + b ≤ d := by omega
  change t ≤ p
  by_contra! h
  have hle := Nat.mul_le_mul (show p + 1 ≤ t by omega) hbd
  nlinarith

lemma valuation_five {a m : ℕ} (hm : 0 < m) (h : ¬5 ∣ m) :
    (5 ^ a * m).factorization 5 = a := by
  rw [Nat.factorization_mul (by positivity) hm.ne', Nat.factorization_pow]
  simp [Nat.prime_five.factorization_self, Nat.factorization_eq_zero_of_not_dvd h]

lemma outside {a m d : ℕ} (hm : 1 < m) (hc : m.Coprime 5) (hd : 1 < d)
    (he : 5 ^ (a + 1) * d = m + d + 3) :
    ∀ k : ℕ, 1 ≤ k → 5 ^ a * m ≠ (5 ^ k - 4) * 5 ^ (k - 1) := by
  rintro (_ | k) hk heq
  · omega
  rw [Nat.add_sub_cancel, mul_comm (5 ^ (k + 1) - 4)] at heq
  have h5 : 5 ≤ 5 ^ (k + 1) := by
    rw [pow_succ]
    have : 0 < (5 : ℕ) ^ k := by positivity
    omega
  have hn : ¬5 ∣ 5 ^ (k + 1) - 4 := by
    intro h
    have hv : 5 ∣ 5 ^ (k + 1) := dvd_pow_self _ (Nat.succ_ne_zero _)
    omega
  have hv := congrArg (fun n : ℕ => n.factorization 5) heq
  rw [valuation_five (by omega) (Nat.prime_five.coprime_iff_not_dvd.mp hc.symm),
      valuation_five (by omega) hn] at hv
  subst a
  have hme := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (5 : ℕ) ^ k) heq
  have hsum : m + 4 = 5 ^ (k + 1) := by omega
  rw [← hsum] at he
  nlinarith

/-- Adapted from the elementary semiprime argument in #420059. -/
lemma balanced {p : ℕ} (hp : 1 < p) (hnp : ¬p.Prime) (hrough : p < p.minFac ^ 3) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧ s < r ^ 2 ∧ p = r * s := by
  let r := p.minFac
  let s := p / r
  have hr : r.Prime := Nat.minFac_prime hp.ne'
  have hrs : r ≤ s := Nat.minFac_le_div (by omega) hnp
  have he : r * s = p := Nat.mul_div_cancel' (Nat.minFac_dvd p)
  have hs : s < r ^ 2 := by
    apply (Nat.mul_lt_mul_left hr.pos).mp
    rw [he, show r * r ^ 2 = r ^ 3 by ring]
    exact hrough
  refine ⟨r, s, hr, ?_, hrs, hs, he.symm⟩
  by_contra h
  have hsp := hr.two_le.trans hrs
  have hsm := Nat.minFac_prime (by omega : s ≠ 1)
  have hd : s ∣ p := ⟨r, by rw [mul_comm, he]⟩
  have hle : r ≤ s.minFac := Nat.minFac_le_of_dvd hsm.two_le ((Nat.minFac_dvd s).trans hd)
  exact (not_le_of_gt hs) ((Nat.pow_le_pow_left hle 2).trans
    (Nat.minFac_sq_le_self (by omega) h))

lemma prime_sum {p : ℕ} (hp : p.Prime) : ArithmeticFunction.sigma 1 p = p + 1 := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    hp.properDivisors, sum_singleton, add_comm]

/-- The quotient cannot be supported by a semiprime core. Distinct
primes give a contradiction modulo three, and a square forces r+1 ∣ 4. -/
lemma cube_gap {m d t : ℕ} (hm : 1 < m) (hd : 1 < d) (ht : 5 ≤ t)
    (hs : ArithmeticFunction.sigma 1 m = m + d) (he : t * d = m + d + 3)
    (h3 : ¬3 ∣ t) (hle : t ≤ m.minFac) : t ^ 3 ≤ m := by
  by_contra! hlt
  obtain ⟨r, s, hr, hs', hrs, _, hprod⟩ :=
    balanced hm (core_not_prime hs hd) (hlt.trans_le (Nat.pow_le_pow_left hle 3))
  have hr5 : 5 ≤ r := ht.trans (hle.trans
    (Nat.minFac_le_of_dvd hr.two_le ⟨s, hprod⟩))
  have hs5 : 5 ≤ s := hr5.trans hrs
  subst m
  by_cases heq : r = s
  · subst s
    have hd' : d = r + 1 := by
      rw [← sq, sigma_one_apply_prime_pow hr, sum_range_succ, sum_range_succ,
        sum_range_one, pow_zero, pow_one] at hs
      nlinarith
    rw [hd'] at he
    have hdvd : r + 1 ∣ 4 := by
      have hw : t * (r + 1) = r * (r + 1) + 4 := by nlinarith
      exact (Nat.dvd_add_iff_right (dvd_mul_left (r + 1) r)).mpr
        (hw ▸ dvd_mul_left (r + 1) t)
    have := Nat.le_of_dvd (by decide : 0 < 4) hdvd
    omega
  · have hc : r.Coprime s := hr.coprime_iff_not_dvd.mpr fun h =>
      heq ((Nat.prime_dvd_prime_iff_eq hr hs').mp h)
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, prime_sum hr, prime_sum hs'] at hs
    have he' : t * (r + s + 1) = r * s + (r + s + 1) + 3 := by
      rw [show r + s + 1 = d by nlinarith]
      exact he
    have hr3 : ¬3 ∣ r := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h
      omega
    have hs3 : ¬3 ∣ s := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hs').mp h
      omega
    have ht3 : t % 3 = 1 ∨ t % 3 = 2 := by omega
    have hx : r % 3 = 1 ∨ r % 3 = 2 := by omega
    have hy : s % 3 = 1 ∨ s % 3 = 2 := by omega
    have hmod := congrArg (fun x : ℕ => x % 3) he'
    change (t * (r+s+1)) % 3 = (r*s+(r+s+1)+3)%3 at hmod
    rw [Nat.mul_mod t, Nat.add_mod (r*s+(r+s+1)) 3, Nat.add_mod (r*s) (r+s+1),
      Nat.mul_mod r s, show (r+s+1)%3 = (r%3+s%3+1)%3 by omega] at hmod
    rcases ht3 with ht' | ht' <;> rcases hx with hx' | hx' <;> rcases hy with hy' | hy' <;>
      norm_num [ht', hx', hy'] at hmod

/-- Every exceptional term gives a core in H2. The estimate n ≤ m²
prevents the passage to cores from collapsing an unbounded sequence. -/
theorem necessary (hinf : {n : ℕ | IsFourHyperperfect n ∧
    ∀ k : ℕ, 1 ≤ k → n ≠ (5 ^ k - 4) * 5 ^ (k - 1)}.Infinite) : H2 := by
  intro B
  obtain ⟨n, ⟨h, hex⟩, hn⟩ := hinf.exists_gt ((max B 27) ^ 2)
  obtain ⟨a, m, h5, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h.1.ne' 5 (by decide)
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun e => h.1.ne' (by rw [e, mul_zero]))
  have hc := (Nat.prime_five.coprime_iff_not_dvd.mpr h5).symm
  let d := ∑ i ∈ m.properDivisors, i
  have hs : ArithmeticFunction.sigma 1 m = m + d := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, add_comm]
  have he := (balance hm0 hc hs).mp h
  have hd : 1 < d := by
    by_contra! hle
    have hd1 : d = 1 := by
      by_contra hne
      rw [show d = 0 by omega, mul_zero] at he
      omega
    rw [hd1, mul_one] at he
    apply hex (a + 1) (by omega)
    rw [Nat.add_sub_cancel, show 5 ^ (a + 1) - 4 = m by omega, mul_comm]
  have hm : 1 < m := by
    by_contra! hle
    rw [show m = 1 by omega, isMultiplicative_sigma.map_one] at hs
    omega
  have hpow : 0 < (5 : ℕ) ^ a := by positivity
  have hA : 5 ≤ 5 ^ (a + 1) := by rw [pow_succ]; omega
  have bound := H1_holds m d _ hm hd hA hs he
  have hmB : max B 27 < m := by
    have hle := bound.trans (Nat.minFac_le hm0)
    rw [pow_succ] at hle
    by_contra! hsmall
    nlinarith
  refine ⟨m, d, by omega, by omega, hc, hd, hs, ?_, ?_, ?_⟩
  · exact ⟨5 ^ (a + 1) - 1, by rw [Nat.mul_sub, mul_one, mul_comm d, he]; omega⟩
  · nlinarith
  · intro r hr _ hr5 hdiv
    rw [← he] at hdiv
    have hrd : r ∣ 5 ^ (a + 1) := Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < d) hdiv
    exact hr5 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).mp (hr.dvd_of_dvd_pow hrd))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220290.main := by
  intro h1 h2
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨m, d, hB, hm27, hc, hd, hs, ⟨w, hw⟩, hmin, htest⟩ := h2 B
  have hm : 1 < m := by omega
  let t := w + 1
  have ht : 5 ≤ t := by
    unfold t
    by_contra! hh
    nlinarith
  have he : t * d = m + d + 3 := by unfold t; nlinarith
  have hle := h1 m d t hm hd ht hs he
  have h3 : ¬3 ∣ t := by
    intro hv
    exact htest 3 Nat.prime_three (by simpa using hm27) (by decide) (he ▸ Nat.mul_dvd_mul_right hv d)
  have hcube := cube_gap hm hd ht hs he h3 hle
  obtain ⟨e, u, hu, htu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : t ≠ 0) 5 (by decide)
  have hu1 : u = 1 := by
    by_contra h
    have hp := Nat.minFac_prime h
    have hv : u.minFac ∣ t := (Nat.minFac_dvd u).trans (dvd_mul_left u (5 ^ e) |>.trans
      (dvd_of_eq htu.symm))
    have hp5 : u.minFac ≠ 5 := by intro heq; exact hu (heq ▸ Nat.minFac_dvd u)
    exact htest _ hp ((Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hv) 3).trans hcube) hp5
      (he ▸ Nat.mul_dvd_mul_right hv d)
  rw [hu1, mul_one] at htu
  cases e with
  | zero => simp at htu; omega
  | succ a =>
    rw [htu] at he
    have hpow : 0 < (5 : ℕ) ^ a := by positivity
    refine ⟨5 ^ a * m, ⟨(balance (by omega) hc hs).mpr he, outside hm hc hd he⟩, ?_⟩
    exact hB.trans_le (Nat.le_mul_of_pos_left _ hpow)

end OMA.R_oeis_a220290_R2
