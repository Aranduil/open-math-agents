import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-
Proof of mse-1595838.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1:
For 8 < n <= 150 and n + 2 <= m < 2 * n with m neither prime nor twice a prime:
1. Since 2 * m < 600 < (7 / 6) ^ 42 <= exp 7, we have log (2 * m) < 7, so
   Nat.fib (m - n + 1) < 60 < 89 = Nat.fib 11, giving m - n <= 9 and m <= 159.
2. Using trial-division totient ratio bounds totRatio (fibFast m) B:
   - At B = 30, every qualifying m in [11, 159] satisfies Nat.fib m <= 8 * (Nat.fib m).totient,
     ruling out m - n + 1 >= 6 via Nat.fib (m - n + 1) * (Nat.fib m).totient < Nat.fib m.
   - For the remaining offsets m - n in {2, 3, 4}, every qualifying pair (n, m) is eliminated
     at B = 30, 100, or 300 either by the ratio lower bound against
     Nat.fib (m - n + 1) * (Nat.fib m).totient < Nat.fib m or by disjoint totient intervals.
-/

namespace OMA.Mse1595838_H1_150_Proof

open Finset

/- Fast linear Fibonacci for kernel evaluation. -/

private def fibFastLoop : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | k + 1, a, b => fibFastLoop k b (a + b)

private lemma fibFastLoop_eq (k : ℕ) :
    ∀ i a b, a = Nat.fib i → b = Nat.fib (i + 1) → fibFastLoop k a b = Nat.fib (i + k) := by
  induction k with
  | zero => intro i a b ha _; simpa [fibFastLoop] using ha
  | succ k ih =>
    intro i a b ha hb
    change fibFastLoop k b (a + b) = Nat.fib (i + (k + 1))
    rw [ih (i + 1) b (a + b) hb (by rw [ha, hb, Nat.fib_add_two, add_comm])]
    congr 1; omega

private def fibFast (n : ℕ) : ℕ := fibFastLoop n 0 1

private lemma fibFast_eq (n : ℕ) : fibFast n = Nat.fib n := by
  simpa [fibFast] using fibFastLoop_eq n 0 0 1 rfl rfl

/- Strip all powers of a divisor d >= 2 from a positive integer rem. -/

private def stripPow : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, rem, acc => (rem, acc)
  | fuel + 1, d, rem, acc =>
    if rem % d = 0 then stripPow fuel d (rem / d) (acc * d)
    else (rem, acc)

private lemma stripPow_spec (fuel d : ℕ) (hd : 2 ≤ d) :
    ∀ rem acc, 0 < rem → rem ≤ fuel →
      let res := stripPow fuel d rem acc
      res.1 * res.2 = rem * acc ∧ 0 < res.1 ∧ ¬ d ∣ res.1 ∧
      ∃ e : ℕ, res.2 = acc * d ^ e := by
  induction fuel with
  | zero =>
    intro rem acc hpos hle
    omega
  | succ fuel ih =>
    intro rem acc hpos hle
    unfold stripPow
    by_cases hdiv : rem % d = 0
    · simp only [hdiv, ↓reduceIte]
      have hdvd : d ∣ rem := Nat.dvd_of_mod_eq_zero hdiv
      have hpos' : 0 < rem / d := Nat.div_pos (Nat.le_of_dvd hpos hdvd) (by omega)
      have hlt' : rem / d < rem := Nat.div_lt_self hpos (by omega)
      have hspec := ih (rem / d) (acc * d) hpos' (by omega)
      rcases hspec with ⟨hmul, hrpos, hndvd, e, he⟩
      refine ⟨?_, hrpos, hndvd, e + 1, ?_⟩
      · calc (stripPow fuel d (rem / d) (acc * d)).1 * (stripPow fuel d (rem / d) (acc * d)).2
            = (rem / d) * (acc * d) := hmul
          _ = (d * (rem / d)) * acc := by ring
          _ = rem * acc := by rw [Nat.mul_div_cancel' hdvd]
      · rw [he]; ring
    · simp only [hdiv, ↓reduceIte]
      refine ⟨trivial, hpos, fun h => hdiv (Nat.mod_eq_zero_of_dvd h), 0, by simp⟩

/- Trial-division loop over d = 2, 3, ..., limit - 1. -/

private def trialLoop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _, rem, num, den => (rem, num, den)
  | steps + 1, d, rem, num, den =>
    if rem % d = 0 then
      let res := stripPow rem d rem 1
      trialLoop steps (d + 1) res.1 (num * (d - 1)) (den * d)
    else
      trialLoop steps (d + 1) rem num den

private lemma trialLoop_spec (steps : ℕ) :
    ∀ d m rem num den, 2 ≤ d → 0 < rem → 0 < den → rem ∣ m →
      Nat.Coprime (m / rem) rem →
      (m / rem).totient * den = (m / rem) * num →
      (∀ q : ℕ, q.Prime → q < d → ¬ q ∣ rem) →
      let out := trialLoop steps d rem num den
      0 < out.1 ∧ 0 < out.2.2 ∧ out.1 ∣ m ∧
      Nat.Coprime (m / out.1) out.1 ∧
      (m / out.1).totient * out.2.2 = (m / out.1) * out.2.1 ∧
      (∀ q : ℕ, q.Prime → q < d + steps → ¬ q ∣ out.1) := by
  induction steps with
  | zero =>
    intro d m rem num den _ hpos hden hdvd hcop htot hrough
    exact ⟨hpos, hden, hdvd, hcop, htot, hrough⟩
  | succ steps ih =>
    intro d m rem num den hd hpos hden hdvd hcop htot hrough
    unfold trialLoop
    by_cases hdiv : rem % d = 0
    · simp only [hdiv, ↓reduceIte]
      have hddvd : d ∣ rem := Nat.dvd_of_mod_eq_zero hdiv
      have hd_prime : d.Prime := by
        have hmin_p := Nat.minFac_prime (by omega : d ≠ 1)
        have hmin_le := Nat.minFac_le (by omega : 0 < d)
        have hmin_dvd : d.minFac ∣ rem := (Nat.minFac_dvd d).trans hddvd
        have hge : d ≤ d.minFac := by
          by_contra hlt
          exact hrough d.minFac hmin_p (by omega) hmin_dvd
        have heq : d.minFac = d := le_antisymm hmin_le hge
        exact heq ▸ hmin_p
      have hsp := stripPow_spec rem d hd rem 1 hpos le_rfl
      rcases hsp with ⟨hmul, hpos', hndvd, e, he⟩
      rw [mul_one] at hmul
      rw [one_mul] at he
      set rem' := (stripPow rem d rem 1).1
      set pw := (stripPow rem d rem 1).2
      have he_pos : 1 ≤ e := by
        by_contra h0
        have he0 : e = 0 := by omega
        rw [he0, pow_zero] at he
        rw [he, mul_one] at hmul
        rw [← hmul] at hddvd
        exact hndvd hddvd
      have hrem_eq : rem = rem' * d ^ e := by rw [← he, hmul]
      have hdvd' : rem' ∣ m := dvd_trans ⟨d ^ e, hrem_eq⟩ hdvd
      have hdiv_eq : m / rem' = (m / rem) * d ^ e := by
        apply Nat.eq_of_mul_eq_mul_right hpos'
        calc (m / rem') * rem' = m := Nat.div_mul_cancel hdvd'
          _ = (m / rem) * rem := (Nat.div_mul_cancel hdvd).symm
          _ = (m / rem) * (rem' * d ^ e) := by rw [hrem_eq]
          _ = (m / rem) * d ^ e * rem' := by ring
      have hcop_de_rem' : Nat.Coprime (d ^ e) rem' :=
        (hd_prime.coprime_iff_not_dvd.mpr hndvd).pow_left e
      have hcop_s_rem' : Nat.Coprime (m / rem) rem' :=
        hcop.coprime_dvd_right ⟨d ^ e, hrem_eq⟩
      have hcop_s_de : Nat.Coprime (m / rem) (d ^ e) :=
        hcop.coprime_dvd_right ⟨rem', by rw [hrem_eq, mul_comm]⟩
      have hcop' : Nat.Coprime (m / rem') rem' := by
        rw [hdiv_eq]
        exact hcop_s_rem'.mul_left hcop_de_rem'
      have htot_de : (d ^ e).totient * d = d ^ e * (d - 1) := by
        rw [Nat.totient_prime_pow hd_prime (by omega)]
        calc d ^ (e - 1) * (d - 1) * d = (d ^ (e - 1) * d) * (d - 1) := by ring
          _ = d ^ ((e - 1) + 1) * (d - 1) := by rw [pow_succ]
          _ = d ^ e * (d - 1) := by rw [Nat.sub_add_cancel he_pos]
      have htot' : (m / rem').totient * (den * d) = (m / rem') * (num * (d - 1)) := by
        rw [hdiv_eq, Nat.totient_mul hcop_s_de]
        calc (m / rem).totient * (d ^ e).totient * (den * d)
            = ((m / rem).totient * den) * ((d ^ e).totient * d) := by ring
          _ = ((m / rem) * num) * (d ^ e * (d - 1)) := by rw [htot, htot_de]
          _ = (m / rem) * d ^ e * (num * (d - 1)) := by ring
      have hrough' : ∀ q : ℕ, q.Prime → q < d + 1 → ¬ q ∣ rem' := by
        intro q hqp hqlt hqdvd
        by_cases hqd : q = d
        · subst hqd; exact hndvd hqdvd
        · exact hrough q hqp (by omega) (hqdvd.trans ⟨d ^ e, hrem_eq⟩)
      have hnext := ih (d + 1) m rem' (num * (d - 1)) (den * d) (by omega) hpos' (by positivity) hdvd' hcop' htot' hrough'
      have hstep_eq : d + 1 + steps = d + (steps + 1) := by omega
      rw [hstep_eq] at hnext
      exact hnext
    · simp only [hdiv, ↓reduceIte]
      have hrough' : ∀ q : ℕ, q.Prime → q < d + 1 → ¬ q ∣ rem := by
        intro q hqp hqlt hqdvd
        by_cases hqd : q = d
        · subst hqd; exact hdiv (Nat.mod_eq_zero_of_dvd hqdvd)
        · exact hrough q hqp (by omega) hqdvd
      have hnext := ih (d + 1) m rem num den (by omega) hpos hden hdvd hcop htot hrough'
      have hstep_eq : d + 1 + steps = d + (steps + 1) := by omega
      rw [hstep_eq] at hnext
      exact hnext

/- Lower bound on totient for B-rough numbers with rem < B ^ (k + 1). -/

private lemma totient_ge_of_rough {rem B k : ℕ} (hB : 2 ≤ B) (hpos : 0 < rem)
    (hrough : ∀ q : ℕ, q.Prime → q < B → ¬ q ∣ rem) (hlt : rem < B ^ (k + 1)) :
    rem * (B - 1) ^ k ≤ rem.totient * B ^ k := by
  have hgeB : ∀ q ∈ rem.primeFactors, B ≤ q := by
    intro q hq
    by_contra hltq
    exact hrough q (Nat.prime_of_mem_primeFactors hq) (by omega) (Nat.dvd_of_mem_primeFactors hq)
  have hcard_le : rem.primeFactors.card ≤ k := by
    by_contra hgt
    have hk1 : k + 1 ≤ rem.primeFactors.card := by omega
    have hpow_le : B ^ (k + 1) ≤ ∏ q ∈ rem.primeFactors, q := by
      calc B ^ (k + 1) ≤ B ^ rem.primeFactors.card := Nat.pow_le_pow_right (by omega) hk1
        _ = ∏ _q ∈ rem.primeFactors, B := by rw [Finset.prod_const]
        _ ≤ ∏ q ∈ rem.primeFactors, q := Finset.prod_le_prod' (fun q hq => hgeB q hq)
    have hprod_le : ∏ q ∈ rem.primeFactors, q ≤ rem := by
      have hdvd : ∏ q ∈ rem.primeFactors, q ∣ rem := Nat.prod_primeFactors_dvd rem
      exact Nat.le_of_dvd hpos hdvd
    omega
  have htot_eq := Nat.totient_mul_prod_primeFactors rem
  have hprod_pos : 0 < ∏ q ∈ rem.primeFactors, q :=
    Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
  have hterm : (B - 1) ^ rem.primeFactors.card * ∏ q ∈ rem.primeFactors, q ≤
      B ^ rem.primeFactors.card * ∏ q ∈ rem.primeFactors, (q - 1) := by
    rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro q hq
    have hqB : B ≤ q := hgeB q hq
    zify [show 1 ≤ B by omega, show 1 ≤ q by omega]
    nlinarith
  have htail : (B - 1) ^ (k - rem.primeFactors.card) ≤ B ^ (k - rem.primeFactors.card) :=
    Nat.pow_le_pow_left (by omega) _
  have hfull : (rem * (B - 1) ^ k) * ∏ q ∈ rem.primeFactors, q ≤
      (rem.totient * B ^ k) * ∏ q ∈ rem.primeFactors, q := by
    have hk_eq : k = rem.primeFactors.card + (k - rem.primeFactors.card) := (Nat.add_sub_of_le hcard_le).symm
    conv_lhs => rw [hk_eq, pow_add]
    conv_rhs => rw [hk_eq, pow_add]
    calc rem * ((B - 1) ^ rem.primeFactors.card * (B - 1) ^ (k - rem.primeFactors.card)) *
            ∏ q ∈ rem.primeFactors, q
        = rem * ((B - 1) ^ rem.primeFactors.card * ∏ q ∈ rem.primeFactors, q) *
            (B - 1) ^ (k - rem.primeFactors.card) := by ring
      _ ≤ rem * (B ^ rem.primeFactors.card * ∏ q ∈ rem.primeFactors, (q - 1)) *
            B ^ (k - rem.primeFactors.card) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left rem hterm) htail
      _ = (rem * ∏ q ∈ rem.primeFactors, (q - 1)) *
            (B ^ rem.primeFactors.card * B ^ (k - rem.primeFactors.card)) := by ring
      _ = (rem.totient * ∏ q ∈ rem.primeFactors, q) *
            (B ^ rem.primeFactors.card * B ^ (k - rem.primeFactors.card)) := by rw [← htot_eq]
      _ = rem.totient * (B ^ rem.primeFactors.card * B ^ (k - rem.primeFactors.card)) *
            ∏ q ∈ rem.primeFactors, q := by ring
  exact Nat.le_of_mul_le_mul_right hfull hprod_pos

/- Count minimal k such that rem < B ^ (k + 1). -/

private def countPowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | fuel + 1, rem, B, pw =>
    if rem < pw then 0
    else 1 + countPowAux fuel rem B (pw * B)

private lemma countPowAux_spec (fuel rem B : ℕ) (hB : 2 ≤ B) :
    ∀ pw, 0 < pw → rem < pw * B ^ fuel →
      rem < pw * B ^ (countPowAux fuel rem B pw) := by
  induction fuel with
  | zero =>
    intro pw _ hlt
    simpa [countPowAux] using hlt
  | succ fuel ih =>
    intro pw hpw hlt
    unfold countPowAux
    by_cases h : rem < pw
    · simp only [h, ↓reduceIte, pow_zero, mul_one]
    · simp only [h, ↓reduceIte]
      have hpw' : 0 < pw * B := by positivity
      have hlt' : rem < (pw * B) * B ^ fuel := by
        calc rem < pw * B ^ (fuel + 1) := hlt
          _ = (pw * B) * B ^ fuel := by rw [pow_succ']; ring
      have hrec := ih (pw * B) hpw' hlt'
      calc rem < (pw * B) * B ^ countPowAux fuel rem B (pw * B) := hrec
        _ = pw * B ^ (1 + countPowAux fuel rem B (pw * B)) := by rw [add_comm, pow_succ']; ring

private def countPow (rem B : ℕ) : ℕ := countPowAux (Nat.log2 rem + 1) rem B B

private lemma countPow_spec (rem B : ℕ) (hB : 2 ≤ B) :
    rem < B ^ (countPow rem B + 1) := by
  have hlog : rem < 2 ^ (Nat.log2 rem + 1) := by
    by_cases h0 : rem = 0
    · subst h0; decide
    · exact Nat.lt_log2_self
  have hlt : rem < B * B ^ (Nat.log2 rem + 1) := by
    have h1 : 2 ^ (Nat.log2 rem + 1) ≤ B ^ (Nat.log2 rem + 1) := Nat.pow_le_pow_left hB _
    have h2 : B ^ (Nat.log2 rem + 1) ≤ B * B ^ (Nat.log2 rem + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h := countPowAux_spec (Nat.log2 rem + 1) rem B hB B (by omega) hlt
  calc rem < B * B ^ countPow rem B := h
    _ = B ^ (countPow rem B + 1) := by rw [pow_succ']

/- Ratio interval bounds for m.totient / m from trial division up to B. -/

private def totRatio (m B : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (rem, num, den) := trialLoop (B - 2) 2 m 1 1
  let k := countPow rem B
  (num * (B - 1) ^ k, den * B ^ k, num, den)

private lemma totRatio_spec {m B : ℕ} (hm : 0 < m) (hB : 2 ≤ B) :
    let (rn, rd, un, ud) := totRatio m B
    m * rn ≤ m.totient * rd ∧ m.totient * ud ≤ m * un ∧ 0 < rd ∧ 0 < ud := by
  have htr := trialLoop_spec (B - 2) 2 m m 1 1 le_rfl hm one_pos dvd_rfl
    (by rw [Nat.div_self hm]; exact Nat.coprime_one_left m)
    (by rw [Nat.div_self hm]; simp)
    (fun q hqp hqlt => absurd hqlt (not_lt.mpr hqp.two_le))
  have hstep : 2 + (B - 2) = B := by omega
  rw [hstep] at htr
  rcases htr with ⟨hrem_pos, hden_pos, hrem_dvd, hcop, htot, hrough⟩
  set out := trialLoop (B - 2) 2 m 1 1
  set rem := out.1
  set num := out.2.1
  set den := out.2.2
  set k := countPow rem B
  have hm_eq : m = (m / rem) * rem := (Nat.div_mul_cancel hrem_dvd).symm
  have hmtot : m.totient = (m / rem).totient * rem.totient := by
    conv_lhs => rw [hm_eq]
    exact Nat.totient_mul hcop
  have hub : m.totient * den ≤ m * num := by
    rw [hmtot]
    calc (m / rem).totient * rem.totient * den
        = ((m / rem).totient * den) * rem.totient := by ring
      _ = ((m / rem) * num) * rem.totient := by rw [htot]
      _ ≤ ((m / rem) * num) * rem := Nat.mul_le_mul_left _ (Nat.totient_le rem)
      _ = ((m / rem) * rem) * num := by ring
      _ = m * num := by rw [← hm_eq]
  have hlb_rem := totient_ge_of_rough hB hrem_pos hrough (countPow_spec rem B hB)
  have hlb : m * (num * (B - 1) ^ k) ≤ m.totient * (den * B ^ k) := by
    rw [hmtot]
    calc m * (num * (B - 1) ^ k)
        = ((m / rem) * rem) * (num * (B - 1) ^ k) := by rw [← hm_eq]
      _ = ((m / rem) * num) * (rem * (B - 1) ^ k) := by ring
      _ ≤ ((m / rem) * num) * (rem.totient * B ^ k) := Nat.mul_le_mul_left _ hlb_rem
      _ = ((m / rem).totient * den) * (rem.totient * B ^ k) := by rw [← htot]
      _ = (m / rem).totient * rem.totient * (den * B ^ k) := by ring
  exact ⟨hlb, hub, Nat.mul_pos hden_pos (pow_pos (by omega) k), hden_pos⟩

private def ratioKills (d m B : ℕ) : Bool :=
  let (rn, rd, _, _) := totRatio (fibFast m) B
  decide (rd ≤ fibFast d * rn)

private lemma not_fib_mul_totient_lt_of_ratioKills {d m B : ℕ} (hm : 1 ≤ m) (hB : 2 ≤ B)
    (hk : ratioKills d m B = true) :
    ¬ (Nat.fib d * (Nat.fib m).totient < Nat.fib m) := by
  intro hlt
  have hfm : 0 < Nat.fib m := Nat.fib_pos.mpr (by omega)
  have hb := totRatio_spec hfm hB
  unfold ratioKills at hk
  rw [fibFast_eq, fibFast_eq, decide_eq_true_eq] at hk
  rcases heq : totRatio (Nat.fib m) B with ⟨rn, rd, un, ud⟩
  rw [heq] at hb hk
  dsimp only at hb hk
  rcases hb with ⟨hlb, _, hrd_pos, _⟩
  have h1 : Nat.fib m * rd ≤ (Nat.fib d * (Nat.fib m).totient) * rd := by
    calc Nat.fib m * rd ≤ Nat.fib m * (Nat.fib d * rn) := Nat.mul_le_mul_left _ hk
      _ = Nat.fib d * (Nat.fib m * rn) := by ring
      _ ≤ Nat.fib d * ((Nat.fib m).totient * rd) := Nat.mul_le_mul_left _ hlb
      _ = (Nat.fib d * (Nat.fib m).totient) * rd := by ring
  have h2 : Nat.fib m ≤ Nat.fib d * (Nat.fib m).totient := Nat.le_of_mul_le_mul_right h1 hrd_pos
  omega

private def pairKilledAt (n m B : ℕ) : Bool :=
  let Fm := fibFast m
  let (r2n, r2d, u2n, u2d) := totRatio Fm B
  if r2d ≤ fibFast (m - n + 1) * r2n then true
  else
    let Fn := fibFast n
    let (r1n, r1d, u1n, u1d) := totRatio Fn B
    decide (Fn * u1n * r2d < Fm * r2n * u1d ∨ Fm * u2n * r1d < Fn * r1n * u2d)

private lemma totient_fib_ne_of_pairKilledAt {n m B : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hB : 2 ≤ B)
    (hfib_tot : Nat.fib (m - n + 1) * (Nat.fib m).totient < Nat.fib m)
    (hk : pairKilledAt n m B = true) :
    (Nat.fib n).totient ≠ (Nat.fib m).totient := by
  intro heq
  have hf1 : 0 < Nat.fib n := Nat.fib_pos.mpr (by omega)
  have hf2 : 0 < Nat.fib m := Nat.fib_pos.mpr (by omega)
  have hb1 := totRatio_spec hf1 hB
  have hb2 := totRatio_spec hf2 hB
  unfold pairKilledAt at hk
  dsimp only at hk
  rw [fibFast_eq, fibFast_eq, fibFast_eq] at hk
  rcases h2eq : totRatio (Nat.fib m) B with ⟨r2n, r2d, u2n, u2d⟩
  rw [h2eq] at hb2 hk
  dsimp only at hb2 hk
  rcases hb2 with ⟨hl2, hu2, hr2d_pos, _⟩
  by_cases hrat : r2d ≤ Nat.fib (m - n + 1) * r2n
  · have h1 : Nat.fib m * r2d ≤ (Nat.fib (m - n + 1) * (Nat.fib m).totient) * r2d := by
      calc Nat.fib m * r2d ≤ Nat.fib m * (Nat.fib (m - n + 1) * r2n) := Nat.mul_le_mul_left _ hrat
        _ = Nat.fib (m - n + 1) * (Nat.fib m * r2n) := by ring
        _ ≤ Nat.fib (m - n + 1) * ((Nat.fib m).totient * r2d) := Nat.mul_le_mul_left _ hl2
        _ = (Nat.fib (m - n + 1) * (Nat.fib m).totient) * r2d := by ring
    have h2 : Nat.fib m ≤ Nat.fib (m - n + 1) * (Nat.fib m).totient :=
      Nat.le_of_mul_le_mul_right h1 hr2d_pos
    omega
  · simp only [hrat, ↓reduceIte] at hk
    rcases h1eq : totRatio (Nat.fib n) B with ⟨r1n, r1d, u1n, u1d⟩
    rw [h1eq] at hb1 hk
    dsimp only at hb1 hk
    rw [decide_eq_true_eq] at hk
    rcases hb1 with ⟨hl1, hu1, _, _⟩
    rcases hk with hlt | hlt
    · have h1 : (Nat.fib n).totient * (u1d * r2d) ≤ Nat.fib n * u1n * r2d := by
        calc (Nat.fib n).totient * (u1d * r2d) = ((Nat.fib n).totient * u1d) * r2d := by ring
          _ ≤ (Nat.fib n * u1n) * r2d := Nat.mul_le_mul_right r2d hu1
      have h2 : Nat.fib m * r2n * u1d ≤ (Nat.fib n).totient * (u1d * r2d) := by
        calc Nat.fib m * r2n * u1d ≤ ((Nat.fib m).totient * r2d) * u1d := Nat.mul_le_mul_right u1d hl2
          _ = (Nat.fib n).totient * (u1d * r2d) := by rw [← heq]; ring
      exact absurd (h2.trans h1) (not_le_of_gt hlt)
    · have h1 : (Nat.fib m).totient * (u2d * r1d) ≤ Nat.fib m * u2n * r1d := by
        calc (Nat.fib m).totient * (u2d * r1d) = ((Nat.fib m).totient * u2d) * r1d := by ring
          _ ≤ (Nat.fib m * u2n) * r1d := Nat.mul_le_mul_right r1d hu2
      have h2 : Nat.fib n * r1n * u2d ≤ (Nat.fib m).totient * (u2d * r1d) := by
        calc Nat.fib n * r1n * u2d ≤ ((Nat.fib n).totient * r1d) * u2d := Nat.mul_le_mul_right u2d hl1
          _ = (Nat.fib m).totient * (u2d * r1d) := by rw [heq]; ring
      exact absurd (h2.trans h1) (not_le_of_gt hlt)

private def isSmallPrime (m : ℕ) : Bool :=
  decide (m.Prime)

private def isQualifyingM (m : ℕ) : Bool :=
  !(isSmallPrime m) && !(m % 2 == 0 && isSmallPrime (m / 2))

private def pairKilledAdaptive (n m : ℕ) : Bool :=
  if pairKilledAt n m 30 then true
  else if pairKilledAt n m 100 then true
  else pairKilledAt n m 300

private lemma all_d6_killed :
    ∀ m ∈ Finset.Icc 11 159, isQualifyingM m = true → ratioKills 6 m 30 = true := by
  decide +kernel

private lemma all_pairs_killed :
    ∀ n ∈ Finset.Icc 9 150, ∀ k ∈ Finset.Icc 2 4,
      isQualifyingM (n + k) = true → pairKilledAdaptive n (n + k) = true := by
  decide +kernel

private lemma log_two_mul_lt_seven {m : ℕ} (hm_pos : 0 < m) (hm_le : m ≤ 299) :
    Real.log (2 * (m : ℝ)) < 7 := by
  have hm_real_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  rw [Real.log_lt_iff_lt_exp hm_real_pos]
  have h1 : (7 / 6 : ℝ) ≤ Real.exp (1 / 6 : ℝ) := by
    have h := Real.add_one_le_exp (1 / 6 : ℝ)
    linarith
  have hpow : ((7 / 6 : ℝ) ^ 42) ≤ (Real.exp (1 / 6 : ℝ)) ^ 42 :=
    pow_le_pow_left₀ (by norm_num) h1 42
  have hexp : (Real.exp (1 / 6 : ℝ)) ^ 42 = Real.exp 7 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp] at hpow
  have h600 : (600 : ℝ) < (7 / 6 : ℝ) ^ 42 := by norm_num
  have hm_cast : (m : ℝ) ≤ 299 := by exact_mod_cast hm_le
  linarith

end OMA.Mse1595838_H1_150_Proof

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n m p hn150 hn8 hmn2 hm2n hnotp hnot2r _ _ _ _ _ _ _ hfib_tot hfib_log _ _ _
  have hlog : Real.log (2 * (m : ℝ)) < 7 :=
    OMA.Mse1595838_H1_150_Proof.log_two_mul_lt_seven (by omega) (by omega)
  have hfib_lt_real : (Nat.fib (m - n + 1) : ℝ) < 60 := by linarith
  have hfib_lt : Nat.fib (m - n + 1) < 60 := by exact_mod_cast hfib_lt_real
  have hd_lt_11 : m - n + 1 < 11 := by
    by_contra hge
    have h11 : 11 ≤ m - n + 1 := by omega
    have hmono : Nat.fib 11 ≤ Nat.fib (m - n + 1) := Nat.fib_mono h11
    have hf11 : Nat.fib 11 = 89 := by decide
    omega
  have hm_mem : m ∈ Finset.Icc 11 159 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hqm : OMA.Mse1595838_H1_150_Proof.isQualifyingM m = true := by
    unfold OMA.Mse1595838_H1_150_Proof.isQualifyingM OMA.Mse1595838_H1_150_Proof.isSmallPrime
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne]
    refine ⟨hnotp, ?_⟩
    by_cases heven : m % 2 = 0
    · right
      intro hp2
      exact hnot2r (m / 2) hp2 (by omega)
    · left; exact heven
  have hd_lt_6 : m - n + 1 < 6 := by
    by_contra hge
    have h6 : 6 ≤ m - n + 1 := by omega
    have hmono : Nat.fib 6 ≤ Nat.fib (m - n + 1) := Nat.fib_mono h6
    have hkill := OMA.Mse1595838_H1_150_Proof.all_d6_killed m hm_mem hqm
    have hnotlt := OMA.Mse1595838_H1_150_Proof.not_fib_mul_totient_lt_of_ratioKills
      (by omega) (by decide) hkill
    have h6lt : Nat.fib 6 * (Nat.fib m).totient < Nat.fib m :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hmono) hfib_tot
    exact hnotlt h6lt
  have hn_mem : n ∈ Finset.Icc 9 150 := Finset.mem_Icc.mpr ⟨by omega, hn150⟩
  have hk_mem : m - n ∈ Finset.Icc 2 4 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmk : n + (m - n) = m := by omega
  have hqm' : OMA.Mse1595838_H1_150_Proof.isQualifyingM (n + (m - n)) = true := by
    rwa [hmk]
  have hpair := OMA.Mse1595838_H1_150_Proof.all_pairs_killed n hn_mem (m - n) hk_mem hqm'
  rw [hmk] at hpair
  unfold OMA.Mse1595838_H1_150_Proof.pairKilledAdaptive at hpair
  split_ifs at hpair with h30 h100
  · exact OMA.Mse1595838_H1_150_Proof.totient_fib_ne_of_pairKilledAt
      (by omega) (by omega) (by decide) hfib_tot h30
  · exact OMA.Mse1595838_H1_150_Proof.totient_fib_ne_of_pairKilledAt
      (by omega) (by omega) (by decide) hfib_tot h100
  · exact OMA.Mse1595838_H1_150_Proof.totient_fib_ne_of_pairKilledAt
      (by omega) (by omega) (by decide) hfib_tot hpair
