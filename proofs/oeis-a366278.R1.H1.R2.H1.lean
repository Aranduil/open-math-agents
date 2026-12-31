import OMAReductions.R_oeis_a366278_R1_H1_R2
import Mathlib

namespace OMA.P_oeis_a366278_R1_H1_R2_H1

open OMA.S_oeis_a366278 Finset

private theorem dvd_exponent {d n : ℕ} :
    d ∣ powerExponent n ↔ ∀ p : ℕ, d ∣ n.factorization p := by
  rw [powerExponent, Finset.dvd_gcd_iff]
  constructor
  · intro h p
    by_cases hp : p ∈ n.primeFactors
    · exact h p hp
    · have hz : n.factorization p = 0 := by
        simpa [Nat.support_factorization] using (Finsupp.notMem_support_iff.mp
          (show p ∉ n.factorization.support by simpa [Nat.support_factorization] using hp))
      simp [hz]
  · intro h p _; exact h p

private theorem fourth {m : ℕ} (hm : 0 < m) (h : 4 ∣ powerExponent m) :
    ∃ x : ℕ, m = x ^ 4 := by
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 4), ?_⟩
  rw [← prod_pow]
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self hm.ne').symm
    _ = _ := by
      apply prod_congr rfl
      intro p _
      rw [← pow_mul, Nat.div_mul_cancel (dvd_exponent.mp h p)]

private noncomputable def nextPrime (p : ℕ) : ℕ :=
  sInf {q : ℕ | p < q ∧ q.Prime}

private theorem nextPrime_spec (p : ℕ) : p < nextPrime p ∧ (nextPrime p).Prime := by
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (p + 1)
  exact Nat.sInf_mem (s := {q : ℕ | p < q ∧ q.Prime}) ⟨q, hq, hp⟩

private theorem nextPrime_inj {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (he : nextPrime p = nextPrime r) : p = r := by
  have hle {i j : ℕ} (hj : j.Prime) (hij : i < j) : nextPrime i ≤ j :=
    Nat.sInf_le (show j ∈ {q : ℕ | i < q ∧ q.Prime} from ⟨hij, hj⟩)
  rcases lt_trichotomy p r with h | h | h
  · have := hle hr h
    have := (nextPrime_spec r).1
    omega
  · exact h
  · have := hle hp h
    have := (nextPrime_spec p).1
    omega

private theorem nextPrime_two : nextPrime 2 = 3 := by
  apply le_antisymm
  · exact Nat.sInf_le (show (3 : ℕ) ∈ {q : ℕ | 2 < q ∧ q.Prime} from ⟨by decide, by decide⟩)
  · have h := (nextPrime_spec 2).1
    omega

private theorem shiftPrimes_pos (n : ℕ) : 0 < shiftPrimes n := by
  unfold shiftPrimes
  apply Finset.prod_pos
  intro p _
  exact pow_pos (nextPrime_spec p).2.pos _

private theorem hasPermutationRule_pos {f : ℕ → ℕ} (hf : HasPermutationRule f) :
    ∀ k : ℕ, 0 < f k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · rw [hf.1]; decide
    · rw [hf.2.1]; decide
    · have hk : 0 < (k + 2) / 2 := by omega
      have hlt : (k + 2) / 2 < k + 2 := by omega
      have ihk := ih ((k + 2) / 2) hlt
      rcases Nat.even_or_odd (k + 2) with ⟨t, ht⟩ | ⟨t, ht⟩
      · have ht_pos : 0 < t := by omega
        have heq : k + 2 = 2 * t := by omega
        rw [heq, (hf.2.2 t ht_pos).1]
        have : (k + 2) / 2 = t := by omega
        rw [this] at ihk
        omega
      · have ht_pos : 0 < t := by omega
        have heq : k + 2 = 2 * t + 1 := by omega
        rw [heq, (hf.2.2 t ht_pos).2]
        exact shiftPrimes_pos (f t)

private theorem shiftPrimes_factorization_two (n : ℕ) :
    (shiftPrimes n).factorization 2 = 0 := by
  classical
  let g : ℕ → ℕ := fun p => nextPrime p ^ n.factorization p
  have hsp : shiftPrimes n = ∏ p ∈ n.primeFactors, g p := rfl
  have hnz : ∀ p ∈ n.primeFactors, g p ≠ 0 :=
    fun p _ => pow_ne_zero _ (nextPrime_spec p).2.ne_zero
  rw [hsp, Nat.factorization_prod_apply hnz]
  apply Finset.sum_eq_zero
  intro p hp
  have h2lt : 2 < nextPrime p :=
    lt_of_le_of_lt (Nat.prime_of_mem_primeFactors hp).two_le (nextPrime_spec p).1
  dsimp only [g]
  rw [(nextPrime_spec p).2.factorization_pow, Finsupp.single_apply, if_neg h2lt.ne']

private theorem shiftPrimes_factorization_nextPrime {n p : ℕ} (hp : p.Prime)
    (hmem : p ∈ n.primeFactors) :
    (shiftPrimes n).factorization (nextPrime p) = n.factorization p := by
  classical
  let g : ℕ → ℕ := fun r => nextPrime r ^ n.factorization r
  have hsp : shiftPrimes n = ∏ r ∈ n.primeFactors, g r := rfl
  have hnz : ∀ r ∈ n.primeFactors, g r ≠ 0 :=
    fun r _ => pow_ne_zero _ (nextPrime_spec r).2.ne_zero
  rw [hsp, Nat.factorization_prod_apply hnz, Finset.sum_eq_single p]
  · dsimp only [g]
    rw [(nextPrime_spec p).2.factorization_pow, Finsupp.single_eq_same]
  · intro r hr hne
    have hpr : nextPrime p ≠ nextPrime r :=
      fun he => hne (nextPrime_inj hp (Nat.prime_of_mem_primeFactors hr) he).symm
    dsimp only [g]
    rw [(nextPrime_spec r).2.factorization_pow, Finsupp.single_eq_of_ne hpr]
  · intro hnot
    exact (hnot hmem).elim

private theorem odd_prime_factor_step {f : ℕ → ℕ} (hf : HasPermutationRule f) :
    ∀ a r : ℕ, 0 < r / 2 ^ a →
      (∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ (f (r / 2 ^ a)).factorization p = 1) →
      ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ (f r).factorization q = 1 := by
  intro a
  induction a with
  | zero =>
    intro r _ h
    simpa using h
  | succ a ih =>
    intro r hr h
    have hdiv : r / 2 ^ (a + 1) = (r / 2) / 2 ^ a := by
      rw [Nat.div_div_eq_div_mul, mul_comm, ← pow_succ]
    rw [hdiv] at hr h
    obtain ⟨p, hp, hp3, hfac⟩ := ih (r / 2) hr h
    have hr2_pos : 0 < r / 2 := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hr)
    have hfr2_pos : 0 < f (r / 2) := hasPermutationRule_pos hf (r / 2)
    rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
    · have ht_eq : r / 2 = t := by omega
      have hr_eq : r = 2 * (r / 2) := by omega
      rw [hr_eq, (hf.2.2 (r / 2) hr2_pos).1]
      refine ⟨p, hp, hp3, ?_⟩
      rw [Nat.factorization_mul (by decide) hfr2_pos.ne', Finsupp.add_apply,
        Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (by omega),
        zero_add, hfac]
    · have hr_eq : r = 2 * (r / 2) + 1 := by omega
      rw [hr_eq, (hf.2.2 (r / 2) hr2_pos).2]
      have hmem : p ∈ (f (r / 2)).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_of_factorization_pos (by omega), hfr2_pos.ne'⟩
      refine ⟨nextPrime p, (nextPrime_spec p).2, ?_, ?_⟩
      · have := (nextPrime_spec p).1; omega
      · rw [shiftPrimes_factorization_nextPrime hp hmem, hfac]

private theorem factor_three_at_pattern {f : ℕ → ℕ} (hf : HasPermutationRule f)
    (u : ℕ) (hu : 0 < u) :
    (f (8 * u + 5)).factorization 3 = 1 := by
  have hw_pos : 0 < 2 * u + 1 := by omega
  have hw2_pos : 0 < 4 * u + 2 := by omega
  have h1 : f (2 * u + 1) = shiftPrimes (f u) := (hf.2.2 u hu).2
  have h2 : f (4 * u + 2) = 2 * f (2 * u + 1) := by
    rw [show 4 * u + 2 = 2 * (2 * u + 1) by omega]
    exact (hf.2.2 (2 * u + 1) hw_pos).1
  have h3 : f (8 * u + 5) = shiftPrimes (f (4 * u + 2)) := by
    rw [show 8 * u + 5 = 2 * (4 * u + 2) + 1 by omega]
    exact (hf.2.2 (4 * u + 2) hw2_pos).2
  have hodd : (f (2 * u + 1)).factorization 2 = 0 := by
    rw [h1]
    exact shiftPrimes_factorization_two (f u)
  have hpos1 : 0 < f (2 * u + 1) := hasPermutationRule_pos hf (2 * u + 1)
  have hfac2 : (f (4 * u + 2)).factorization 2 = 1 := by
    rw [h2, Nat.factorization_mul (by decide) hpos1.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, hodd]
  have hpos2 : 0 < f (4 * u + 2) := hasPermutationRule_pos hf (4 * u + 2)
  have hmem2 : 2 ∈ (f (4 * u + 2)).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hpos2.ne'⟩
  rw [h3, ← nextPrime_two, shiftPrimes_factorization_nextPrime Nat.prime_two hmem2, hfac2]

private theorem testBit_ofDigits_two (l : List ℕ) (hl : ∀ d ∈ l, d < 2) (i : ℕ) :
    (Nat.ofDigits 2 l).testBit i = (l.getD i 0 == 1) := by
  induction l generalizing i with
  | nil => simp [Nat.ofDigits_nil]
  | cons d tl ih =>
    have hd : d < 2 := hl d (List.mem_cons_self)
    have htl : ∀ x ∈ tl, x < 2 := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [Nat.ofDigits_cons]
    cases i with
    | zero =>
      simp only [List.getD_cons_zero]
      have htb : (d + 2 * Nat.ofDigits 2 tl).testBit 0 = decide ((d + 2 * Nat.ofDigits 2 tl) % 2 = 1) := by
        simp [Nat.testBit_zero]
      rw [htb]
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp
    | succ i =>
      simp only [List.getD_cons_succ]
      rw [Nat.testBit_succ]
      have hdiv : (d + 2 * Nat.ofDigits 2 tl) / 2 = Nat.ofDigits 2 tl := by omega
      rw [hdiv]
      exact ih htl i

private theorem reverseOddPart_of_odd {m : ℕ} (hm : Odd m) :
    reverseOddPart m = Nat.ofDigits 2 (Nat.digits 2 m).reverse := by
  unfold reverseOddPart
  have hnot : ¬ 2 ∣ m := by
    intro h
    have := Nat.dvd_iff_mod_eq_zero.mp h
    have := Nat.odd_iff.mp hm
    omega
  have hfac : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnot
  simp [hfac]

private theorem testBit_eq_decide_div_mod (x k : ℕ) :
    x.testBit k = decide ((x / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]

private theorem testBit_digits_two {m i : ℕ} (hi : i < (Nat.digits 2 m).length) :
    (Nat.digits 2 m)[i] = if m.testBit i then 1 else 0 := by
  have hm_eq : Nat.ofDigits 2 (Nat.digits 2 m) = m := Nat.ofDigits_digits 2 m
  have hd_lt : ∀ b ∈ Nat.digits 2 m, b < 2 := fun b hb => Nat.digits_lt_base (by decide) hb
  have htb : m.testBit i = ((Nat.digits 2 m).getD i 0 == 1) := by
    conv_lhs => rw [← hm_eq]
    exact testBit_ofDigits_two (Nat.digits 2 m) hd_lt i
  rw [List.getD_eq_getElem _ _ hi] at htb
  have hlt : (Nat.digits 2 m)[i] < 2 := hd_lt _ (List.getElem_mem hi)
  rw [htb]
  rcases (show (Nat.digits 2 m)[i] = 0 ∨ (Nat.digits 2 m)[i] = 1 by omega) with h | h <;> simp [h]

theorem solution : OMA.R_oeis_a366278_R1_H1_R2.H1 := by
  intro f hf m hm1 hm_odd h4m h4r
  obtain ⟨x, hmx⟩ := fourth (by omega) h4m
  have hx1 : 1 < x := by
    by_contra h
    have hx_le : x ≤ 1 := by omega
    have := Nat.pow_le_pow_left hx_le 4
    omega
  have hx_odd : Odd x := by
    by_contra hx_even
    rw [Nat.not_odd_iff_even] at hx_even
    have hev : Even (x ^ 4) := hx_even.pow_of_ne_zero (by decide)
    rw [← hmx] at hev
    exact (Nat.not_even_iff_odd.mpr hm_odd) hev
  refine ⟨x, hx1, hx_odd, hmx, ?_⟩
  intro j hj h5
  set k := 2 * j with hk_def
  have hk6 : 6 ≤ k := by omega
  have hk_pow : (2 ^ j) ^ 2 = 2 ^ k := by rw [← pow_mul]; congr 1; omega
  rw [hk_pow] at h5
  set d := Nat.digits 2 m with hd_def
  have hm_pos : 0 < m := by omega
  have hd_ne : d ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm_pos.ne'
  have hd_lt : ∀ b ∈ d, b < 2 := fun b hb => Nat.digits_lt_base (by decide) hb
  have hd_rev_lt : ∀ b ∈ d.reverse, b < 2 := fun b hb => hd_lt b (List.mem_reverse.mp hb)
  have h5_ge : 5 * 2 ^ k ≤ m := by
    have hq : 8 * (m / 2 ^ k / 8) + (m / 2 ^ k) % 8 = m / 2 ^ k := Nat.div_add_mod (m / 2 ^ k) 8
    have h5_le : 5 ≤ m / 2 ^ k := by omega
    calc 5 * 2 ^ k ≤ (m / 2 ^ k) * 2 ^ k := Nat.mul_le_mul_right _ h5_le
      _ ≤ m := Nat.div_mul_le_self _ _
  have hm_lt_pow : m < 2 ^ d.length := Nat.lt_base_pow_length_digits (by decide)
  have hk2_lt_len : k + 2 < d.length := by
    by_contra! hle
    have h1 : 2 ^ d.length ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) hle
    have h2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
    linarith
  set L := d.length with hL_def
  set a := L - 1 - (k + 2) with ha_def
  set r := reverseOddPart m with hr_def
  have hr_eq : r = Nat.ofDigits 2 d.reverse := reverseOddPart_of_odd hm_odd
  have h_rev_getD : ∀ i < L, d.reverse.getD i 0 = if m.testBit (L - 1 - i) then 1 else 0 := by
    intro i hi
    have hlt_rev : i < d.reverse.length := by simpa [List.length_reverse, hL_def] using hi
    have hlt_d : d.length - 1 - i < d.length := by rw [← hL_def]; omega
    rw [List.getD_eq_getElem _ _ hlt_rev, List.getElem_reverse]
    exact testBit_digits_two hlt_d
  have hr_bit : ∀ i < L, r.testBit i = m.testBit (L - 1 - i) := by
    intro i hi
    rw [hr_eq, testBit_ofDigits_two d.reverse hd_rev_lt i, h_rev_getD i hi]
    cases m.testBit (L - 1 - i) <;> simp
  have hm_bit0 : m.testBit 0 = true := by
    rw [Nat.testBit_zero]
    exact decide_eq_true (Nat.odd_iff.mp hm_odd)
  have hm_bit_k0 : m.testBit k = true := by
    rw [testBit_eq_decide_div_mod, decide_eq_true_eq]
    omega
  have hm_bit_k1 : m.testBit (k + 1) = false := by
    rw [testBit_eq_decide_div_mod, decide_eq_false_iff_not]
    have hdiv1 : m / 2 ^ (k + 1) = (m / 2 ^ k) / 2 := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [hdiv1]
    omega
  have hm_bit_k2 : m.testBit (k + 2) = true := by
    rw [testBit_eq_decide_div_mod, decide_eq_true_eq]
    have hdiv2 : m / 2 ^ (k + 2) = (m / 2 ^ k) / 4 := by
      rw [Nat.div_div_eq_div_mul, pow_add]; norm_num
    rw [hdiv2]
    omega
  set t := r / 2 ^ a with ht_def
  have ht_bit : ∀ s, t.testBit s = r.testBit (a + s) := by
    intro s
    rw [ht_def, testBit_eq_decide_div_mod, testBit_eq_decide_div_mod,
      Nat.div_div_eq_div_mul, ← pow_add, add_comm a s]
  have ht0 : t.testBit 0 = true := by
    rw [ht_bit 0, add_zero, hr_bit a (by omega)]
    convert hm_bit_k2 using 2; omega
  have ht1 : t.testBit 1 = false := by
    rw [ht_bit 1, hr_bit (a + 1) (by omega)]
    convert hm_bit_k1 using 2; omega
  have ht2 : t.testBit 2 = true := by
    rw [ht_bit 2, hr_bit (a + 2) (by omega)]
    convert hm_bit_k0 using 2; omega
  have ht_hi : t.testBit (k + 2) = true := by
    rw [ht_bit (k + 2), hr_bit (a + (k + 2)) (by omega)]
    convert hm_bit0 using 2; omega
  have ht_ge8 : 8 ≤ t := by
    have hpow_le : 2 ^ (k + 2) ≤ t := by
      have := Nat.ge_two_pow_of_testBit ht_hi
      exact this
    have h8 : 8 ≤ 2 ^ (k + 2) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ht_mod8 : t % 8 = 5 := by
    have hb0 : t % 2 = 1 := by
      have := ht0; rw [Nat.testBit_zero] at this; exact of_decide_eq_true this
    have hb1 : (t / 2) % 2 = 0 := by
      have := ht1; rw [testBit_eq_decide_div_mod] at this
      simpa [pow_one] using this
    have hb2 : (t / 4) % 2 = 1 := by
      have := ht2; rw [testBit_eq_decide_div_mod] at this
      simpa [show (2 : ℕ) ^ 2 = 4 by norm_num] using this
    omega
  set u := t / 8 with hu_def
  have hu_pos : 0 < u := by omega
  have ht_eq : t = 8 * u + 5 := by omega
  have ht_pos : 0 < t := by omega
  have hfac3 : (f t).factorization 3 = 1 := by
    rw [ht_eq]
    exact factor_three_at_pattern hf u hu_pos
  obtain ⟨q, hq, _, hqfac⟩ :=
    odd_prime_factor_step hf a r ht_pos ⟨3, by decide, by decide, hfac3⟩
  have h4q := dvd_exponent.mp h4r q
  rw [hqfac] at h4q
  omega

end OMA.P_oeis_a366278_R1_H1_R2_H1

theorem OMA.solution : OMA.R_oeis_a366278_R1_H1_R2.H1 :=
  OMA.P_oeis_a366278_R1_H1_R2_H1.solution
