import OMAStatements.S_oeis_a355885
import Mathlib

/-!
# Many simultaneous de Polignac shifts for every finite prefix

Thomas Ordowski, https://oeis.org/A355885. Statement by Sudharsan Rajendiran.

The first conjunct is proved without hypotheses. For every fixed n there
are a B > 0 and unbounded X such that at least X/(32B) odd k in (X,4X]
make all k + 2^m, 1 ≤ m ≤ n, de Polignac numbers. See many and finitePrefix.

For each of finitely many prime exponents q, take a prime factor b of
2^q - 1. Put T = product q, B = product b. If B divides k and
k + 2^m = p + 2^j with p prime greater than B, then j-m is coprime
to T. The remaining exponent classes and their prime progressions can
be made sparse together because B φ(T)/(T φ(B)) can be arbitrarily
small. We bound all progressions simultaneously on suitable dyadic
blocks using the pole of their von Mangoldt Dirichlet series. We count
only an interior interval of offsets so that p stays on the same scale.

Desk note #1669375 by @idontlikefruit recognized that finite existence also follows on paper
from Kalmynin and Konyagin, Large gaps between Romanov numbers (2026),
https://doi.org/10.22405/2226-8383-2026-27-2-180-186. This file proves
the bound directly. The analytic estimate adapts Michael Stoll's proof
in Mathlib/NumberTheory/LSeries/PrimesInAP.lean, as noted below.

For stabilization we give a sufficient finite certificate. H1 is an
elementary lifting and spacing statement. H2 asks for a table of residue
classes modulo odd primes with at most as many uncovered cells as spare
primes. An injection assigns a different spare prime to each such cell.
The spacing condition follows a suggestion by @pankajarm on the desk.
We do not know that a finite covering exists or is necessary. Desk
notes #1669732 and subsequent bounds exclude small searches.
-/

namespace OMA.R_oeis_a355885_R2

open Finset OMA.S_oeis_a355885


namespace Period

lemma prime_b (q : Nat.Primes) : (Nat.minFac (2^q.val - 1)).Prime := by
  have h : 2^2 ≤ (2:ℕ)^q.val := Nat.pow_le_pow_right (by decide) q.property.two_le
  exact Nat.minFac_prime (by omega)

lemma pow_iff {d n : ℕ} : (2 : ZMod d)^n = 1 ↔ d ∣ 2^n-1 := by
  have h : 1 ≤ (2:ℕ)^n := Nat.one_le_pow _ _ (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, sub_eq_zero]

lemma pow_b (q : Nat.Primes) : (2 : ZMod (Nat.minFac (2^q.val - 1)))^q.val = 1 :=
  pow_iff.mpr (Nat.minFac_dvd _)

lemma two_ne (q : Nat.Primes) : (2 : ZMod (Nat.minFac (2^q.val - 1))) ≠ 0 := by
  let : Fact (Nat.minFac (2^q.val - 1)).Prime := ⟨prime_b q⟩
  intro h
  have e := pow_b q
  rw [h, zero_pow q.property.ne_zero] at e
  exact zero_ne_one e

lemma odd_b (q : Nat.Primes) : Odd (Nat.minFac (2^q.val - 1)) := by
  apply (prime_b q).odd_of_ne_two
  intro h
  apply two_ne q
  have hd : Nat.minFac (2^q.val - 1) ∣ 2 := by rw [h]
  simpa only [Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff 2 (Nat.minFac (2^q.val - 1))).mpr hd

lemma order_b (q : Nat.Primes) : orderOf (2 : ZMod (Nat.minFac (2^q.val - 1))) = q.val := by
  let : Fact q.val.Prime := ⟨q.property⟩
  let : Fact (Nat.minFac (2^q.val - 1)).Prime := ⟨prime_b q⟩
  apply orderOf_eq_prime (pow_b q)
  intro h
  have h' : (1 : ZMod (Nat.minFac (2^q.val - 1))) + 1 = 0 + 1 := by simpa only [one_add_one_eq_two, zero_add]
  exact one_ne_zero (add_right_cancel h')

lemma b_inj : Function.Injective
    (fun q : Nat.Primes => Nat.minFac (2^q.val - 1)) := by
  intro q v e
  apply Subtype.ext
  exact (order_b q).symm.trans ((congrArg (fun x => orderOf (2 : ZMod x)) e).trans (order_b v))

lemma b_size (q : Nat.Primes) : 2*q.val^2 ≤ (q.val+1)*Nat.minFac (2^q.val - 1) := by
  let : Fact (Nat.minFac (2^q.val - 1)).Prime := ⟨prime_b q⟩
  have hd : q.val ∣ Nat.minFac (2^q.val - 1) - 1 := by
    simpa only [order_b] using ZMod.orderOf_dvd_card_sub_one (two_ne q)
  have hb := (prime_b q).two_le
  obtain ⟨u,hu⟩ := odd_b q
  by_cases e : q.val = 2
  · rw [e] at hu hb ⊢
    omega
  obtain ⟨v,hv⟩ := q.property.odd_of_ne_two e
  obtain ⟨d,hd⟩ := hd
  have h : 2 ≤ d := by
    by_contra! h
    interval_cases d <;> simp only [mul_zero, mul_one] at hd <;> omega
  have hh := Nat.mul_le_mul_left q.val h
  have hx : 2 * q.val ≤ Nat.minFac (2^q.val - 1) := by omega
  nlinarith [Nat.mul_le_mul_right q.val hx]

lemma cop_b {q : Nat.Primes} {s : Finset Nat.Primes} (h : q ∉ s) :
    (Nat.minFac (2^q.val - 1)).Coprime (∏ v ∈ s, Nat.minFac (2^v.val - 1)) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro v hv
  apply (Nat.coprime_primes (prime_b q) (prime_b v)).mpr
  exact fun e => h (b_inj e ▸ hv)

lemma cop_q {q : Nat.Primes} {s : Finset Nat.Primes} (h : q ∉ s) :
    q.val.Coprime (∏ v ∈ s, v.val) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro v hv
  apply (Nat.coprime_primes q.property v.property).mpr
  exact fun e => h ((show q = v from Subtype.ext e) ▸ hv)

lemma odd_base (s : Finset Nat.Primes) : Odd (∏ v ∈ s, Nat.minFac (2^v.val - 1)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s h ih => rw [prod_insert h]; exact (odd_b q).mul ih

lemma divides (s : Finset Nat.Primes) (n : ℕ)
    (hs : ∀ q ∈ s, q.val ∣ n) : (∏ v ∈ s, Nat.minFac (2^v.val - 1)) ∣ 2^n - 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s h ih =>
    rw [show (∏ v ∈ insert q s, Nat.minFac (2^v.val - 1)) = Nat.minFac (2^q.val - 1) * (∏ v ∈ s, Nat.minFac (2^v.val - 1)) from prod_insert h]
    apply (cop_b h).mul_dvd_of_dvd_of_dvd
    · rw [← pow_iff, ← orderOf_dvd_iff_pow_eq_one, order_b]
      exact hs q (mem_insert_self _ _)
    · exact ih fun v hv => hs v (mem_insert_of_mem hv)

lemma base_pow (s : Finset Nat.Primes) : (2 : ZMod (∏ v ∈ s, Nat.minFac (2^v.val - 1)))^(∏ v ∈ s, v.val) = 1 :=
  pow_iff.mpr (divides s (∏ v ∈ s, v.val) (fun _ h => dvd_prod_of_mem _ h))

lemma large_sum (C : ℕ) :
    ∃ s : Finset Nat.Primes, 2 * (C : ℝ) < ∑ q ∈ s, (1 / q : ℝ) := by
  by_contra! h
  exact Nat.Primes.not_summable_one_div
    (summable_of_sum_le (fun _ => by positivity) h)

lemma gain (q : Nat.Primes) (z : ℝ) (hz : 2 ≤ z) :
    (z + 1 / (q : ℝ)) * (Nat.minFac (2^q.val - 1) : ℝ) * (q.val.totient : ℝ) ≤
      z * (q : ℝ) * ((Nat.minFac (2^q.val - 1)).totient : ℝ) := by
  have he : 2 * (q : ℝ)^2 ≤ ((q : ℝ)+1) * (Nat.minFac (2^q.val - 1) : ℝ) := by exact_mod_cast b_size q
  have hq : (1:ℝ) ≤ (q : ℝ) := by exact_mod_cast q.property.pos
  have hq' : 0 < (q : ℝ) := by linarith
  rw [Nat.totient_prime q.property, Nat.totient_prime (prime_b q),
    Nat.cast_sub q.property.pos, Nat.cast_sub (prime_b q).pos, Nat.cast_one]
  have hx := mul_le_mul_of_nonneg_right hz
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.minFac (2^q.val - 1))) (sub_nonneg.mpr hq))
  have hy := mul_le_mul_of_nonneg_left he (show 0 ≤ z by linarith)
  field_simp
  linarith

lemma ratio (s : Finset Nat.Primes) :
    (2 + ∑ q ∈ s, (1 / q : ℝ)) * ((∏ v ∈ s, Nat.minFac (2^v.val - 1) : ℕ) : ℝ) * ((∏ v ∈ s, v.val).totient : ℝ) ≤
      2 * ((∏ v ∈ s, v.val : ℕ) : ℝ) * ((∏ v ∈ s, Nat.minFac (2^v.val - 1)).totient : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s h ih =>
    let z := 2 + ∑ v ∈ s, (1 / v : ℝ)
    have hz : 2 ≤ z := le_add_of_nonneg_right (by positivity)
    rw [show (∏ v ∈ insert q s, Nat.minFac (2^v.val - 1)) = Nat.minFac (2^q.val - 1) * (∏ v ∈ s, Nat.minFac (2^v.val - 1)) from prod_insert h,
      show (∏ v ∈ insert q s, v.val) = q.val * (∏ v ∈ s, v.val) from prod_insert h,
      Nat.totient_mul (cop_q h), Nat.totient_mul (cop_b h), sum_insert h,
      add_comm (1 / (q : ℝ)) _, ← add_assoc]
    simp only [Nat.cast_mul]
    calc
      _ = ((z + 1 / (q : ℝ)) * (Nat.minFac (2^q.val - 1) : ℝ) * (q.val.totient : ℝ)) *
          (((∏ v ∈ s, Nat.minFac (2^v.val - 1) : ℕ) : ℝ) * ((∏ v ∈ s, v.val).totient : ℝ)) := by unfold z; ring
      _ ≤ (z * (q : ℝ) * ((Nat.minFac (2^q.val - 1)).totient : ℝ)) *
          (((∏ v ∈ s, Nat.minFac (2^v.val - 1) : ℕ) : ℝ) * ((∏ v ∈ s, v.val).totient : ℝ)) :=
        mul_le_mul_of_nonneg_right (gain q z hz) (by positivity)
      _ = (z * ((∏ v ∈ s, Nat.minFac (2^v.val - 1) : ℕ) : ℝ) * ((∏ v ∈ s, v.val).totient : ℝ)) *
          ((q : ℝ) * ((Nat.minFac (2^q.val - 1)).totient : ℝ)) := by ring
      _ ≤ (2 * ((∏ v ∈ s, v.val : ℕ) : ℝ) * ((∏ v ∈ s, Nat.minFac (2^v.val - 1)).totient : ℝ)) *
          ((q : ℝ) * ((Nat.minFac (2^q.val - 1)).totient : ℝ)) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      _ = _ := by ring

lemma period_pos (s : Finset Nat.Primes) : 0 < (∏ v ∈ s, v.val) :=
  prod_pos fun q _ => q.property.pos

lemma base_pos (s : Finset Nat.Primes) : 0 < (∏ v ∈ s, Nat.minFac (2^v.val - 1)) :=
  prod_pos fun q _ => (prime_b q).pos

lemma small (C : ℕ) (s : Finset Nat.Primes)
    (hs : 2 * (C : ℝ) < ∑ q ∈ s, (1 / q : ℝ)) :
    C * (∏ v ∈ s, Nat.minFac (2^v.val - 1)) * (∏ v ∈ s, v.val).totient < (∏ v ∈ s, v.val) * (∏ v ∈ s, Nat.minFac (2^v.val - 1)).totient := by
  have hb : (0 : ℝ) < (∏ v ∈ s, Nat.minFac (2^v.val - 1) : ℕ) := by exact_mod_cast base_pos s
  have ht : (0 : ℝ) < (∏ v ∈ s, v.val).totient := by
    exact_mod_cast Nat.totient_pos.mpr (period_pos s)
  have he : 2 * (C : ℝ) < 2 + ∑ q ∈ s, (1 / q : ℝ) := by linarith
  have h := (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he hb) ht).trans_le (ratio s)
  have h' : (C : ℝ) * ((∏ v ∈ s, Nat.minFac (2^v.val - 1) : ℕ) : ℝ) * ((∏ v ∈ s, v.val).totient : ℝ) <
      ((∏ v ∈ s, v.val : ℕ) : ℝ) * ((∏ v ∈ s, Nat.minFac (2^v.val - 1)).totient : ℝ) := by linarith
  exact_mod_cast h'

lemma rem {d T : ℕ} (h : (2 : ZMod d)^T = 1) (j : ℕ) :
    (2 : ZMod d)^(j % T) = 2^j := by
  calc
    _ = (2 : ZMod d)^(j % T) * ((2 : ZMod d)^T)^(j / T) := by rw [h, one_pow, mul_one]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

lemma cast_eq {d k m p j : ℕ} (hd : d ∣ k) (e : k + 2^m = p + 2^j) :
    (p : ZMod d) = 2^m - 2^j := by
  have he := congrArg (fun x : ℕ => (x : ZMod d)) e
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
    (ZMod.natCast_eq_zero_iff k d).mpr hd, zero_add] at he
  exact eq_sub_iff_add_eq.mpr he.symm

lemma allowed {s : Finset Nat.Primes} {m j k p u : ℕ}
    (hu : (m + u) % (∏ v ∈ s, v.val) = j % (∏ v ∈ s, v.val))
    (dk : (∏ v ∈ s, Nat.minFac (2^v.val - 1)) ∣ k) (hp : p.Prime) (hbig : (∏ v ∈ s, Nat.minFac (2^v.val - 1)) < p)
    (e : k + 2^m = p + 2^j) : (∏ v ∈ s, v.val).Coprime u := by
  apply Nat.coprime_prod_left_iff.mpr
  intro q hq
  apply q.property.coprime_iff_not_dvd.mpr
  intro dh
  have db : Nat.minFac (2^q.val - 1) ∣ (∏ v ∈ s, Nat.minFac (2^v.val - 1)) := dvd_prod_of_mem _ hq
  have ht : (2 : ZMod (Nat.minFac (2^q.val - 1)))^(∏ v ∈ s, v.val) = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, order_b]
    exact dvd_prod_of_mem _ hq
  have hx : (2 : ZMod (Nat.minFac (2^q.val - 1)))^u = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, order_b]
    exact dh
  have dp : Nat.minFac (2^q.val - 1) ∣ p := by
    rw [← ZMod.natCast_eq_zero_iff, cast_eq (db.trans dk) e, ← rem ht j, ← hu,
      rem ht, pow_add, hx, mul_one, sub_self]
  have hle := Nat.le_of_dvd (base_pos s) db
  have he := (Nat.prime_dvd_prime_iff_eq (prime_b q) hp).mp dp
  omega

lemma shift {T : ℕ} (hT : 0 < T) (m j : ℕ) :
    ∃ u < T, (m + u) % T = j % T := by
  refine ⟨(j + T - m % T) % T, Nat.mod_lt _ hT, ?_⟩
  have h := Nat.mod_lt m hT
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
    show m % T + (j + T - m % T) = j + T by omega]
  simp

end Period

open Period in
lemma sievePeriod (C : ℕ) :
    ∃ B T : ℕ, 0 < B ∧ Odd B ∧ 0 < T ∧
      C * B * T.totient < T * B.totient ∧
      ∀ m : ℕ, ∃ J : Finset ℕ, J.card ≤ T.totient ∧
        ∀ j k p : ℕ, B ∣ k → p.Prime → B < p → k + 2^m = p + 2^j →
          j % T ∈ J ∧ (p : ZMod B) = 2^(m : ℕ) - 2^(j % T) := by
  obtain ⟨s,hs⟩ := large_sum C
  refine ⟨(∏ v ∈ s, Nat.minFac (2^v.val - 1)), (∏ v ∈ s, v.val), base_pos s, odd_base s, period_pos s, small C s hs, ?_⟩
  intro m
  let U := (range (∏ v ∈ s, v.val)).filter (fun u => (∏ v ∈ s, v.val).Coprime u)
  refine ⟨U.image (fun u => (m + u) % (∏ v ∈ s, v.val)), card_image_le, ?_⟩
  intro j k p dk hp hbig e
  obtain ⟨u,hlt,hu⟩ := shift (period_pos s) m j
  refine ⟨mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_range.mpr hlt,
    allowed hu dk hp hbig e⟩, hu⟩, ?_⟩
  rw [rem (base_pow s) j]
  exact cast_eq dk e

namespace AP

open ArithmeticFunction ArithmeticFunction.vonMangoldt LSeries Complex

/- The compactness and real-axis identity below adapt Michael Stoll’s
LSeries_residueClass_lower_bound from Mathlib/NumberTheory/LSeries/PrimesInAP.lean
(Copyright 2024 Michael Stoll, Apache 2.0). We need the other inequality,
including a bound for finite sets of primes and the nonunit case. -/
lemma upper {B : ℕ} (hB : 0 < B) (a : ZMod B) :
    ∃ C : ℝ, ∀ {s : ℝ}, s ∈ Set.Ioc 1 2 → ∀ P : Finset ℕ,
      (∀ p ∈ P, B < p ∧ p.Prime ∧ (p : ZMod B) = a) →
      (∑ p ∈ P, Real.log p / (p : ℝ) ^ s) ≤ C + (B.totient : ℝ)⁻¹ / (s - 1) := by
  let _ : NeZero B := ⟨hB.ne'⟩
  by_cases ha : IsUnit a
  swap
  · refine ⟨0, ?_⟩
    intro s hs P hp
    have hP : P = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p h
      obtain ⟨hlt,hprime,he⟩ := hp p h
      apply ha
      rw [← he, ZMod.isUnit_iff_coprime, hprime.coprime_iff_not_dvd]
      exact fun hd => hlt.not_ge (Nat.le_of_dvd hB hd)
    rw [hP, sum_empty, zero_add]
    exact div_nonneg (by positivity) (sub_nonneg.mpr hs.1.le)
  have hc : ContinuousOn (fun x : ℝ => (LFunctionResidueClassAux a x).re) (Set.Icc 1 2) :=
    continuous_re.continuousOn.comp (t := Set.univ) (continuousOn_LFunctionResidueClassAux a)
      (fun ⦃x⦄ _ => trivial) |>.comp continuous_ofReal.continuousOn fun x hx => by
        simpa only [Set.mem_ofPred_eq, ofReal_re] using hx.1
  obtain ⟨C,hC⟩ := bddAbove_def.mp (IsCompact.bddAbove_image isCompact_Icc hc)
  refine ⟨C, ?_⟩
  intro s hs P hp
  have H : ∑' n, residueClass a n / (n : ℝ) ^ s =
      (LFunctionResidueClassAux a s).re + (B.totient : ℝ)⁻¹ / (s - 1) := by
    refine ofReal_injective ?_
    simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
      ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
    simp_rw [← LFunctionResidueClassAux_real ha hs.1,
      eqOn_LFunctionResidueClassAux ha (Set.mem_ofPred.mpr (ofReal_re s ▸ hs.1)), sub_add_cancel,
      LSeries, term]
    refine tsum_congr fun n => ?_
    split_ifs with hn
    · simp only [hn, residueClass_apply_zero, ofReal_zero, zero_div]
    · rfl
  have hsum : Summable (fun n => residueClass a n / (n : ℝ) ^ s) :=
    summable_real_of_abscissaOfAbsConv_lt
      ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hs.1))
  calc
    _ = ∑ n ∈ P, residueClass a n / (n : ℝ) ^ s := by
      refine Finset.sum_congr rfl fun p h => ?_
      obtain ⟨_,hprime,he⟩ := hp p h
      simp only [residueClass, Set.indicator_apply, Set.mem_ofPred_eq, he, ↓reduceIte,
        vonMangoldt_apply_prime hprime]
    _ ≤ ∑' n, residueClass a n / (n : ℝ) ^ s :=
      hsum.sum_le_tsum P fun n _ => div_nonneg (residueClass_nonneg a n) (by positivity)
    _ ≤ _ := by
      rw [H]
      exact add_le_add_left (hC _ ⟨s, Set.mem_Icc_of_Ioc hs, rfl⟩) _

/-- Each prime in a block supplies a uniform amount of the weighted sum. -/
lemma weight {h p m : ℕ} (hm : 0 < m) (hh : h + 2 ≤ m)
    (lo : 2^h ≤ p) (hi : p < 2^(h+2)) :
    (h : ℝ) ≤ 16 * 2^h * (Real.log p / (p : ℝ) ^ (1 + (m : ℝ)⁻¹)) := by
  have hl : (2 : ℝ)^h ≤ p := by exact_mod_cast lo
  have hu : (p : ℝ) ≤ 2^(h+2) := by exact_mod_cast hi.le
  have hp : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hl
  have hr : (p : ℝ) ^ (m : ℝ)⁻¹ ≤ 2 := by
    have hb : (p : ℝ) ≤ 2^m := hu.trans (pow_le_pow_right₀ (by norm_num) hh)
    exact (Real.rpow_le_rpow hp.le hb (by positivity)).trans_eq
      (Real.pow_rpow_inv_natCast (by norm_num) hm.ne')
  have hp' : (p : ℝ) ^ (1 + (m : ℝ)⁻¹) ≤ 8 * 2^h := by
    rw [Real.rpow_add hp, Real.rpow_one]
    calc
      _ ≤ 2^(h+2) * (2 : ℝ) := mul_le_mul hu hr (by positivity) (by positivity)
      _ = _ := by ring
  have hg : (h : ℝ) ≤ 2 * Real.log p := by
    have hx := Real.log_le_log (by positivity) hl
    rw [Real.log_pow] at hx
    have h2 : (1:ℝ)/2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    linarith only [hx, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg h : (0:ℝ) ≤ h)]
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg h : (0:ℝ) ≤ h)
  linarith only [he, mul_le_mul_of_nonneg_left hg (by positivity : (0:ℝ) ≤ 2^h)]


lemma modulus_upper {B : ℕ} (hB : 0 < B) (a : ZMod B) :
    ∃ C : ℝ, ∀ {m : ℕ}, 0 < m → ∀ P : Finset ℕ,
      (∀ p ∈ P, B < p ∧ p.Prime ∧ (p : ZMod B) = a) →
      (B.totient : ℝ) * (∑ p ∈ P, Real.log p / (p : ℝ) ^ (1 + (m : ℝ)⁻¹)) ≤ C + m := by
  obtain ⟨C,hC⟩ := upper hB a
  refine ⟨B.totient * C, ?_⟩
  intro m hm P hp
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs : 1 + (m : ℝ)⁻¹ ∈ Set.Ioc (1:ℝ) 2 :=
    ⟨lt_add_of_pos_right _ (by positivity), by linarith only [inv_le_one_of_one_le₀ hm']⟩
  have ht : (0:ℝ) < B.totient := by exact_mod_cast Nat.totient_pos.mpr hB
  have hu := mul_le_mul_of_nonneg_left (hC hs P hp) ht.le
  rw [add_sub_cancel_left, div_inv_eq_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ ht.ne',
    one_mul] at hu
  exact hu

lemma block_lower {ι : Type*} (S : Finset ι) (A : ι → Finset ℕ)
    {m h t : ℕ} (hm : 0 < m) (hh : h + 2 ≤ m)
    (bounds : ∀ i ∈ S, ∀ p ∈ A i, 2^h ≤ p ∧ p < 2^(h+2))
    (many : 1000 * S.card * 2^h < t * h * (∑ i ∈ S, (A i).card)) :
    1000 * (S.card : ℝ) <
      16 * (t * ∑ i ∈ S, ∑ p ∈ A i, Real.log p / (p : ℝ) ^ (1 + (m : ℝ)⁻¹)) := by
  have cast : 1000 * (S.card : ℝ) * 2^h <
      (t : ℝ) * h * (∑ i ∈ S, ((A i).card : ℝ)) := by exact_mod_cast many
  have hw : (∑ i ∈ S, ((A i).card : ℝ)) * h ≤
      16 * 2^h * (∑ i ∈ S, ∑ p ∈ A i, Real.log p / (p : ℝ) ^ (1 + (m : ℝ)⁻¹)) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum]
    have hw' := Finset.sum_le_sum (s := A i) (fun p hp =>
      weight hm hh (bounds i hi p hp).1 (bounds i hi p hp).2)
    simpa only [Finset.sum_const, nsmul_eq_mul] using hw'
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ 2^h)
  linarith only [cast, mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg t : (0:ℝ) ≤ t)]

lemma block_disjoint {n : ℕ} {A : ℕ → Finset ℕ}
    (bounds : ∀ j ∈ Finset.range n, ∀ p ∈ A j,
      2^(2*(n+j)) ≤ p ∧ p < 2^(2*(n+j)+2)) :
    Set.PairwiseDisjoint (↑(Finset.range n)) A := by
  have lt {j k : ℕ} (h : j < k) : 2^(2*(n+j)+2) ≤ (2:ℕ)^(2*(n+k)) :=
    pow_le_pow_right₀ (by decide) (by omega)
  intro j hj k hk hne
  refine Finset.disjoint_left.mpr fun p hp hp' => ?_
  have h1 := bounds j hj p hp
  have h2 := bounds k hk p hp'
  rcases Nat.lt_or_gt_of_ne hne with h|h
  · exact h1.2.not_ge ((lt h).trans h2.1)
  · exact h2.2.not_ge ((lt h).trans h1.1)

end AP

/-- Average over disjoint blocks [2^h, 2^(h+2)) with h = 2(n+j),
0 ≤ j < n. The same exponent 1 + 1/(4n) works throughout. -/
lemma sparseBlock {B : ℕ} (hB : 0 < B) (S : Finset (Σ _ : ℕ, ℕ))
    (f : (Σ _ : ℕ, ℕ) → ZMod B) (h0 : ℕ) :
    ∃ h : ℕ, h0 ≤ h ∧
      B.totient * h * (∑ i ∈ S, ((Finset.Ico (2^h) (2^(h+2))).filter
         (fun p : ℕ => p.Prime ∧ (p : ZMod B) = f i)).card) ≤
      1000 * S.card * 2^h := by
  by_cases hempty : S = ∅
  · subst S
    exact ⟨h0, le_rfl, by simp⟩
  have hc : (1:ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
  choose C hC using (fun i : (Σ _ : ℕ, ℕ) => AP.modulus_upper hB (f i))
  obtain ⟨k,hk⟩ := exists_nat_gt (∑ i ∈ S, C i)
  let n := h0 + B + k + 1
  have hn : 0 < n := by unfold n; omega
  have hsum : (∑ i ∈ S, C i) < n :=
    hk.trans_le (by exact_mod_cast (show k ≤ n by unfold n; omega))
  let H := fun j : ℕ => 2 * (n+j)
  let P := fun (j : ℕ) (i : (Σ _ : ℕ, ℕ)) =>
    (Finset.Ico (2^(H j)) (2^(H j+2))).filter
      (fun p : ℕ => p.Prime ∧ (p : ZMod B) = f i)
  let W := fun (j : ℕ) (i : (Σ _ : ℕ, ℕ)) =>
    ∑ p ∈ P j i, Real.log p / (p : ℝ) ^ (1 + ((4*n : ℕ) : ℝ)⁻¹)
  have bounds (j : ℕ) (i : (Σ _ : ℕ, ℕ)) (p : ℕ) (hp : p ∈ P j i) :
      2^(H j) ≤ p ∧ p < 2^(H j+2) :=
    Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
  have upper : (B.totient : ℝ) * (∑ j ∈ range n, ∑ i ∈ S, W j i) ≤
      (∑ i ∈ S, C i) + (S.card : ℝ) * (4*n) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ S, (C i + ((4*n : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have pair : Set.PairwiseDisjoint (↑(Finset.range n)) (fun j => P j i) :=
          AP.block_disjoint (fun j _ => bounds j i)
        have spec : ∀ p ∈ (Finset.range n).biUnion (fun j => P j i),
            B < p ∧ p.Prime ∧ (p : ZMod B) = f i := by
          intro p hp
          obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hp
          have hb : B ≤ H j := by unfold H n; omega
          exact ⟨(hb.trans_lt Nat.lt_two_pow_self).trans_le (bounds j i p hj).1,
            (Finset.mem_filter.mp hj).2⟩
        have h := @hC i (4*n) (by omega) _ spec
        rw [Finset.sum_biUnion pair] at h
        exact h
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_ofNat]
  by_contra! no
  have lower (j : ℕ) (hj : j ∈ range n) :
      1000 * (S.card : ℝ) < 16 * (B.totient * ∑ i ∈ S, W j i) := by
    have hj' := Finset.mem_range.mp hj
    have h0' : h0 ≤ H j := by unfold H n; omega
    exact AP.block_lower S (P j) (m := 4*n) (h := H j) (t := B.totient)
      (by omega) (by unfold H; omega) (fun i _ => bounds j i) (no (H j) h0')
  have ne : (range n).Nonempty := ⟨0, Finset.mem_range.mpr hn⟩
  have hl := Finset.sum_lt_sum_of_nonempty ne lower
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range,
    ← Finset.mul_sum, ← Finset.mul_sum] at hl
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  linarith only [hnp, hl, upper, hsum, mul_le_mul_of_nonneg_right hc hnp.le]

lemma window {B X : ℕ} (hB : 0 < B) (ho : Odd B) (hx : 16*B ≤ X) :
    ∃ K : Finset ℕ, X ≤ 16 * B * K.card ∧
      ∀ k ∈ K, Odd k ∧ B ∣ k ∧ 3*X ≤ k ∧ 2*k ≤ 7*X := by
  let a := 3 * X / (2*B)
  let f := fun r : ℕ => B*(2*(a+r+1)+1)
  have ha : a*(2*B) ≤ 3*X := Nat.div_mul_le_self _ _
  have hb : 3*X < (a+1)*(2*B) := by
    have := Nat.mod_add_div (3*X) (2*B)
    have := Nat.mod_lt (3*X) (by omega : 0 < 2*B)
    unfold a
    nlinarith
  have hf : Function.Injective f := by
    intro x y he
    have := Nat.eq_of_mul_eq_mul_left hB he
    omega
  refine ⟨(range (X/(8*B))).image f, ?_, ?_⟩
  · rw [card_image_of_injective _ hf,card_range]
    have hh := Nat.mod_add_div X (8*B)
    have hl := Nat.mod_lt X (by omega : 0 < 8*B)
    nlinarith
  · intro k hk
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hk
    have h := Nat.mul_le_mul_right (8*B) (mem_range.mp hr).le
    have hy := h.trans (Nat.div_mul_le_self _ _)
    refine ⟨ho.mul (odd_two_mul_add_one _),dvd_mul_right _ _,?_,?_⟩ <;> unfold f <;> nlinarith

lemma loss {B T h n : ℕ} (hB : 0 < B) (_hT : 0 < T) (ht : T ≤ h)
    (hn : n+2 ≤ h) (hb : 16 * B ≤ 2^h)
    (K : Finset ℕ) (hk : ∀ k ∈ K, Odd k ∧ B ∣ k ∧ 3 * 2^h ≤ k ∧ 2*k ≤ 7 * 2^h)
    (J : ℕ → Finset ℕ)
    (hj : ∀ m j k p : ℕ, B ∣ k → p.Prime → B < p → k + 2^m = p + 2^j →
          j % T ∈ J m ∧ (p : ZMod B) = 2^m - 2^(j % T))
    (bad : ∀ k ∈ K, ¬ Good n k) :
    K.card * T ≤ 3*h * (∑ i ∈ (Icc 1 n).sigma J,
        ((Ico (2^h) (2^(h+2))).filter
         (fun p : ℕ => p.Prime ∧ (p : ZMod B) = 2^i.1 - 2^i.2)).card) := by
  classical
  let R := (Icc 1 n).sigma J
  let P := fun i : (Σ _ : ℕ, ℕ) => (Ico (2^h) (2^(h+2))).filter
         (fun p : ℕ => p.Prime ∧ (p : ZMod B) = 2^i.1 - 2^i.2)
  let D := range ((h+1)/T+1)
  let U := fun i : (Σ _ : ℕ, ℕ) => (D ×ˢ P i).image
     (fun w => w.2 + 2^(i.2 + T*w.1) - 2^i.1)
  have sub : K ⊆ R.biUnion U := by
    intro k hv
    obtain ⟨ho,hd,lo,hi⟩ := hk k hv
    have hbad := bad k hv
    unfold Good IsDePolignac at hbad
    simp only [ho,true_and,not_forall,not_and,not_not] at hbad
    obtain ⟨m,hm,hmn,hm'⟩ := hbad
    have he : Even (2^m : ℕ) := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega)
    obtain ⟨p,j,hp,eq⟩ := hm' (ho.add_even he)
    have hm2 := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+2 ≤ h from by omega)
    rw [pow_add] at hm2
    have hj2 : j < h+2 := by
      by_contra! hle
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      rw [pow_add] at this
      have := hp.pos
      omega
    have hjs := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ h+1 from by omega)
    rw [pow_succ] at hjs
    obtain ⟨mem,cong⟩ := hj m j k p hd hp (by omega) eq
    refine mem_biUnion.mpr ⟨⟨m,j%T⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hm,hmn⟩,mem⟩,?_⟩
    refine mem_image.mpr ⟨(j/T,p),mem_product.mpr ⟨mem_range.mpr ?_,mem_filter.mpr
      ⟨mem_Ico.mpr ⟨by omega,by rw [pow_add]; nlinarith only [eq,hi,hm2,hb,hB,Nat.zero_le (2^j)]⟩,hp,cong⟩⟩,?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    · dsimp
      rw [Nat.mod_add_div]
      omega
  have hd : D.card * T ≤ 3*h := by
    simp only [D,card_range,add_mul,one_mul]
    have := Nat.div_mul_le_self (h+1) T
    omega
  apply le_trans (Nat.mul_le_mul_right T ((card_le_card sub).trans card_biUnion_le))
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro i _
  have hu : (U i).card ≤ D.card * (P i).card := card_image_le.trans_eq (card_product _ _)
  exact (Nat.mul_le_mul_right T hu).trans (by
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ hd)



lemma many (n : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∀ M : ℕ, ∃ X : ℕ, M < X ∧
      ∃ V : Finset ℕ, X ≤ 32*B*V.card ∧ ∀ k ∈ V, X < k ∧ k ≤ 4*X ∧ Good n k := by
  classical
  obtain ⟨B,T,hB,hO,hT,ratio,hclass⟩ := sievePeriod (96000*n)
  choose J hJc hJ using hclass
  let S := (Icc 1 n).sigma J
  have hc : S.card ≤ n * T.totient := by
    unfold S
    rw [card_sigma]
    calc
      _ ≤ ∑ _m ∈ Icc 1 n, T.totient := sum_le_sum (fun m _ => hJc m)
      _ = _ := by simp [Nat.card_Icc]
  refine ⟨B,hB,?_⟩
  intro M
  obtain ⟨h,hh,hs⟩ := sparseBlock hB S (fun i => 2^i.1 - 2^i.2) (M+16*B+n+2+T)
  have he : h < 2^h := Nat.lt_two_pow_self (n := h)
  obtain ⟨K,hsize,hK⟩ := window hB hO (X := 2^h) (by omega)
  let W := K.filter (fun k => ¬Good n k)
  have hW := loss hB hT (by omega : T ≤ h) (by omega : n+2 ≤ h) (by omega)
      W (fun k hk => hK k (mem_filter.mp hk).1) J hJ (fun _ hw => (mem_filter.mp hw).2)
  have bound : 32 * B * W.card < 2^h := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (T * B.totient))
    calc
      _ = 32 * B * B.totient * (W.card * T) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hW
      _ = 96 * B * (B.totient * h * (∑ i ∈ S, ((Ico (2^h) (2^(h+2))).filter
         (fun p : ℕ => p.Prime ∧ (p : ZMod B) = 2^i.1 - 2^i.2)).card)) := by unfold S; ring
      _ ≤ _ := Nat.mul_le_mul_left (96 * B) hs
      _ ≤ 96 * B * (1000 * (n * T.totient) * 2^h) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc))
      _ = (96000*n * B * T.totient) * 2^h := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ratio (by positivity : 0 < 2^h)
      _ = _ := mul_comm _ _
  refine ⟨2^h,by omega,K \ W,?_,?_⟩
  · have sub : W ⊆ K := filter_subset _ _
    have hd := card_sdiff_add_card_eq_card sub
    have := congrArg (fun z => 32 * B * z) hd
    simp only [mul_add] at this
    nlinarith
  · intro k hk
    obtain ⟨hk,hn⟩ := mem_sdiff.mp hk
    obtain ⟨_,_,hl,hu⟩ := hK k hk
    exact ⟨by omega,by omega,Classical.byContradiction fun ng => hn (mem_filter.mpr ⟨hk,ng⟩)⟩

lemma finitePrefix (n M : ℕ) : ∃ k : ℕ, M < k ∧ Good n k := by
  obtain ⟨B,_,hB⟩ := many n
  obtain ⟨X,hx,V,hv,hk⟩ := hB M
  have : 0 < V.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hv
    omega
  obtain ⟨k,hm⟩ := card_pos.mp this
  exact ⟨k,hx.trans (hk k hm).1,(hk k hm).2.2⟩


def H1 : Prop :=
  ∀ (P : Finset ℕ) (r : ℕ → ℕ), (∀ p ∈ P, p.Prime ∧ Odd p) →
    ∃ k : ℕ, Odd k ∧ (∀ p ∈ P, (k : ZMod p) = (r p : ZMod p)) ∧
       ∀ m j t : ℕ, k + 2^m = t + 2^j → ∀ p ∈ P, p < t
def H2 : Prop :=
  ∃ (L : ℕ) (P Q : Finset ℕ) (r : ℕ → ℕ) (U : Finset (ℕ × ℕ)),
    0 < L ∧ Disjoint P Q ∧
    (∀ p ∈ P ∪ Q, p.Prime ∧ Odd p ∧ (2 : ZMod p)^L = 1) ∧
    U.card ≤ Q.card ∧
    ∀ i < L, ∀ j < L, (i,j) ∈ U ∨ ∃ p ∈ P, (r p : ZMod p) + 2^i = 2^j

lemma complete_cover (h : H2) :
    ∃ (A : Finset ℕ) (r : ℕ → ℕ), (∀ p ∈ A, p.Prime ∧ Odd p) ∧
      ∀ m j : ℕ, ∃ p ∈ A, (r p : ZMod p) + 2^m = 2^j := by
  classical
  obtain ⟨L,P,Q,r,U,hL,dis,hp,hc,cover⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card U ≤ Fintype.card Q by simpa using hc)
  let f := fun u : U => (e u).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hq : ∀ u, f u ∈ Q := fun u => (e u).property
  have hz : ∀ u, NeZero (f u) := fun u =>
    ⟨(hp (f u) (mem_union_right _ (hq u))).1.ne_zero⟩
  let g := fun u : U => (2^u.val.2 - 2^u.val.1 : ZMod (f u)).val
  let s := Function.extend f g r
  have hit (i j : ℕ) (hi : i < L) (hj : j < L) :
      ∃ p ∈ P ∪ Q, (s p : ZMod p) + 2^i = 2^j := by
    rcases cover i hi j hj with h|⟨p,hp',he⟩
    · let u : U := ⟨(i,j),h⟩
      let := hz u
      refine ⟨f u,mem_union_right P (hq u),?_⟩
      change ((Function.extend f g r (f u) : ℕ) : ZMod (f u)) + 2^i = 2^j
      rw [hf.extend_apply]
      unfold g
      rw [ZMod.natCast_zmod_val]
      exact sub_add_cancel _ _
    · have hnot : ¬∃ u, f u = p := by
        rintro ⟨u,rfl⟩
        exact Finset.disjoint_left.mp dis hp' (hq u)
      refine ⟨p,mem_union_left Q hp',?_⟩
      unfold s
      rw [Function.extend_apply' _ _ _ hnot]
      exact he
  refine ⟨P ∪ Q,s,fun p ht => ⟨(hp p ht).1,(hp p ht).2.1⟩,?_⟩
  intro m j
  obtain ⟨p,hm,he⟩ := hit _ _ (Nat.mod_lt m hL) (Nat.mod_lt j hL)
  rw [Period.rem (hp p hm).2.2,Period.rem (hp p hm).2.2] at he
  exact ⟨p,hm,he⟩

lemma uniform (h : H1) (c : H2) : ∃ k : ℕ, ∀ n : ℕ, Good n k := by
  obtain ⟨A,r,hA,cov⟩ := complete_cover c
  obtain ⟨k,ho,hk,ht⟩ := h A r hA
  refine ⟨k,fun n => ⟨ho,?_⟩⟩
  intro m hm _
  refine ⟨ho.add_even (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega)),?_⟩
  rintro ⟨p,j,hp,he⟩
  obtain ⟨q,hq,hc⟩ := cov m j
  have hd : q ∣ p := by
    have hh := congrArg (fun z : ℕ => (z : ZMod q)) he
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,hk q hq,hc] at hh
    exact (ZMod.natCast_eq_zero_iff p q).mp (add_right_cancel
      (hh.symm.trans (zero_add _).symm))
  rcases (Nat.dvd_prime hp).mp hd with h1|h2
  · exact (hA q hq).1.ne_one h1
  · exact (ht m j p he q hq).ne h2

lemma stabilize {k : ℕ} (h : ∀ n : ℕ, Good n k) :
    ∃ K N : ℕ, ∀ n : ℕ, N ≤ n → a n = K := by
  let S := Set.range a
  have le (n : ℕ) : a n ≤ k := Nat.sInf_le (show k ∈ {z | Good n z} from h n)
  have bd : BddAbove S := ⟨k, by rintro x ⟨n,rfl⟩; exact le n⟩
  obtain ⟨N,hN⟩ := Nat.sSup_mem (s := S) (Set.range_nonempty a) bd
  refine ⟨a N,N,?_⟩
  intro n hn
  have least : Good n (a n) := Nat.sInf_mem (show {z | Good n z}.Nonempty from ⟨k,h n⟩)
  apply le_antisymm
  · rw [hN]
    exact le_csSup bd ⟨n,rfl⟩
  · exact Nat.sInf_le (show Good N (a n) from
      ⟨least.1,fun m hm hu => least.2 m hm (hu.trans hn)⟩)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355885.main := by
  intro spacing table
  refine ⟨fun n _ => ?_, ?_⟩
  · obtain ⟨k,_,hk⟩ := finitePrefix n 0
    exact ⟨k,hk⟩
  · obtain ⟨k,hk⟩ := uniform spacing table
    exact stabilize hk

end OMA.R_oeis_a355885_R2
