import OMAReductions.R_oeis_a241658_R1

-- Reduction oeis-a241658.R1.H2.R1 of step oeis-a241658.R1.H2
-- Credit: @MonMothma1ABY

/-!
# A divisor count and a one-sided Liouville estimate

The kernel verifies the entire interval from 1001 through 10000 below.
For larger n, take the least prime a not dividing n and put m = n - a*x.
S sifts x and m at different thresholds. Both can still be composite.
For odd n the choice gives a = 2. For even n it avoids forcing a factor of m.

Write C for the size of S, L for the sum of the Liouville function on m,
and B for the two divisor incidence counts in H1. If W counts x in S
with x prime and m semiprime, count_bound gives C + L ≤ 2*B + 2*W.

Indeed, a positive sign on m means an even number of factors counted with
multiplicity. Four or more factors force a composite divisor at most sqrt m.
The cutoff on m places that divisor in the short range in H1. The other
loss comes from composite x and is bounded by ordinary divisor counts.

H1 asks for B < C/3 using only divisibility counts on S. H2 asks for
L ≥ -C/3 over all of S, without restricting x to primes. Thus W is positive.
These two uniform estimates are the open parts of the argument.
-/

namespace OMA.R_oeis_a241658_R1_H2_R1

open ArithmeticFunction Finset

-- Product lemma inspired by semiprime_mul in the LTS proof library.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b01440ad327bb932201782f111f117a0d1d4803/proofs/oeis-a350419.lean#L5
private theorem product_omega_two {a b : ℕ} (ha : a.Prime) (hb : b.Prime) :
    ArithmeticFunction.cardFactors (a * b) = 2 := by
  rw [ArithmeticFunction.cardFactors_mul ha.ne_zero hb.ne_zero,
    ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr ha,
    ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr hb]

-- Split off two primes. The smaller of their product and the remaining factor works.
private theorem small_composite {m : ℕ} (hm : 1 < m)
    (h4 : 4 ≤ cardFactors m) :
    ∃ d : ℕ, 1 < d ∧ ¬ d.Prime ∧ d * d ≤ m ∧ d ∣ m := by
  obtain ⟨p, hp, u, rfl⟩ := Nat.exists_prime_and_dvd hm.ne'
  have hu : u ≠ 0 := by rintro rfl; simp at hm
  rw [cardFactors_mul hp.ne_zero hu, cardFactors_apply_prime hp] at h4
  have hu1 : u ≠ 1 := by rintro rfl; simp at h4
  obtain ⟨q, hq, v, rfl⟩ := Nat.exists_prime_and_dvd hu1
  have hv : v ≠ 0 := by rintro rfl; simp at hu
  rw [cardFactors_mul hq.ne_zero hv, cardFactors_apply_prime hq] at h4
  have hv1 : v ≠ 1 := by rintro rfl; simp at h4
  have hvp : ¬ v.Prime := by
    intro hpv
    rw [cardFactors_apply_prime hpv] at h4
    omega
  rw [← Nat.mul_assoc]
  rcases le_total (p * q) v with h | h
  · have hpq : ¬ (p * q).Prime := by
      intro hx
      have he := cardFactors_apply_prime hx
      rw [product_omega_two hp hq] at he
      omega
    exact ⟨p * q, one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le, hpq,
      Nat.mul_le_mul_left _ h, dvd_mul_right _ _⟩
  · exact ⟨v, by omega, hvp, Nat.mul_le_mul_right _ h, dvd_mul_left _ _⟩

private theorem sign_bound {m : ℕ} (hm : 1 < m) (h : cardFactors m ≠ 2)
    (hno : ∀ d : ℕ, 1 < d → ¬ d.Prime → d * d ≤ m → ¬ d ∣ m) :
    liouville m = -1 := by
  have hlt : cardFactors m < 4 := by
    by_contra! h4
    obtain ⟨d, hd, hnp, hs, hdv⟩ := small_composite hm h4
    exact hno d hd hnp hs hdv
  have hpos := cardFactors_pos_iff_one_lt.mpr hm
  rw [liouville_apply (by omega : m ≠ 0)]
  rcases (show cardFactors m = 1 ∨ cardFactors m = 3 by omega) with h1 | h3
  · rw [h1, pow_one]
  · rw [h3]
    norm_num

private theorem liouville_upper {m : ℕ} (hm : 1 < m) : liouville m ≤ 1 := by
  rw [liouville_apply (by omega : m ≠ 0)]
  rcases Nat.even_or_odd (cardFactors m) with h | h
  · rw [h.neg_one_pow]
  · rw [h.neg_one_pow]
    norm_num

private theorem coefficient (n : ℕ) (hn : 0 < n) :
    ∃ a : ℕ, a.Prime ∧ ¬ a ∣ n ∧ ∀ b : ℕ, b < a → b.Prime → b ∣ n := by
  have hex : ∃ a : ℕ, a.Prime ∧ ¬ a ∣ n := by
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n + 1 ≠ 1 by omega)
    exact ⟨p, hp, fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hd)⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun b hb hp => by_contra fun h => Nat.find_min hex hb ⟨hp, h⟩⟩

private theorem divisor_range {d m n : ℕ} (hm : m ≤ n)
    (hr : n < m.minFac ^ 5) (hd : 1 < d) (hc : ¬ d.Prime)
    (hs : d * d ≤ m) (hv : d ∣ m) :
    d ∈ (Icc 2 n.sqrt).filter (fun t => ¬ t.Prime ∧ n ^ 2 < t ^ 5) := by
  have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime hd.ne').two_le
    (dvd_trans (Nat.minFac_dvd d) hv)
  have hp : n < d.minFac ^ 5 := hr.trans_le (Nat.pow_le_pow_left hle 5)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, Nat.le_sqrt.mpr (hs.trans hm)⟩, hc, ?_⟩
  calc
    n ^ 2 < (d.minFac ^ 5) ^ 2 := Nat.pow_lt_pow_left hp (by decide)
    _ = (d.minFac ^ 2) ^ 5 := by ring
    _ ≤ d ^ 5 := Nat.pow_le_pow_left (Nat.minFac_sq_le_self (by omega) hc) 5

-- Each positive sign supplies a representation or at least one divisor incidence.
private theorem loss {n x m : ℕ} (hx : 1 < x) (hxn : x ≤ n)
    (hm : 1 < m) (D : Finset ℕ)
    (hD : ∀ d : ℕ, 1 < d → ¬ d.Prime → d * d ≤ m → d ∣ m → d ∈ D) :
    1 + liouville m ≤
      2 * (((Icc 2 n.sqrt).filter fun r => r * r ≤ x ∧ r ∣ x).card : ℤ) +
      2 * ((D.filter fun d => d ∣ m).card : ℤ) +
      2 * (if x.Prime ∧ cardFactors m = 2 then 1 else 0) := by
  have hle := liouville_upper hm
  by_cases hw : x.Prime ∧ cardFactors m = 2
  · rw [if_pos hw]
    omega
  rw [if_neg hw]
  by_cases hp : x.Prime
  · by_cases he : (D.filter fun d => d ∣ m).Nonempty
    · have := card_pos.mpr he
      omega
    · have hneg : liouville m = -1 := by
        refine sign_bound hm (fun h => hw ⟨hp, h⟩) ?_
        intro d h1 h2 h3 h4
        exact he ⟨d, mem_filter.mpr ⟨hD d h1 h2 h3 h4, h4⟩⟩
      omega
  · have hs : x.minFac * x.minFac ≤ x := by
      simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < x) hp
    have he : 0 < ((Icc 2 n.sqrt).filter fun r => r * r ≤ x ∧ r ∣ x).card := by
      apply card_pos.mpr
      exact ⟨x.minFac, mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.minFac_prime hx.ne').two_le,
        Nat.le_sqrt.mpr (hs.trans hxn)⟩, hs, Nat.minFac_dvd x⟩⟩
    omega

private theorem incidence (S D : Finset ℕ) (g : ℕ → ℕ → Prop)
    [DecidableRel g] :
    (∑ x ∈ S, ((D.filter fun d => g x d).card : ℤ)) =
      ((∑ d ∈ D, (S.filter fun x => g x d).card : ℕ) : ℤ) := by
  rw [Nat.cast_sum]
  simp only [← sum_boole]
  exact sum_comm

private theorem count_bound (n : ℕ) (S D : Finset ℕ) (f : ℕ → ℕ)
    (hS : ∀ x ∈ S, 1 < x ∧ x ≤ n ∧ 1 < f x)
    (hD : ∀ x ∈ S, ∀ d : ℕ, 1 < d → ¬ d.Prime → d * d ≤ f x → d ∣ f x → d ∈ D) :
    (S.card : ℤ) + (∑ x ∈ S, liouville (f x)) ≤
      2 * ((∑ r ∈ Icc 2 n.sqrt, (S.filter fun x => r * r ≤ x ∧ r ∣ x).card : ℕ) : ℤ) +
      2 * ((∑ d ∈ D, (S.filter fun x => d ∣ f x).card : ℕ) : ℤ) +
      2 * ((S.filter fun x => x.Prime ∧ cardFactors (f x) = 2).card : ℤ) := by
  have h := sum_le_sum (s := S) fun x hx =>
    loss (hS x hx).1 (hS x hx).2.1 (hS x hx).2.2 D (hD x hx)
  simp only [sum_add_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one] at h
  rw [incidence S (Icc 2 n.sqrt) (fun x r => r * r ≤ x ∧ r ∣ x),
    incidence S D (fun x d => d ∣ f x)] at h
  exact h

-- Shift a bit mask by every product of two primes and take the union.
-- Applying the operation twice to bit zero records sums of two semiprimes.
private theorem fold_hit (f : ℕ → ℕ) (l : List ℕ) {n : ℕ}
    (h : (l.foldr (fun a r => f a ||| r) 0).testBit n = true) :
    ∃ a ∈ l, (f a).testBit n = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, ht⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb, ht⟩

private theorem products_hit (little big : List ℕ)
    (little_ok : ∀ p ∈ little, Nat.Prime p) (big_ok : ∀ p ∈ big, Nat.Prime p)
    {s n : ℕ}
    (h : (little.foldr (fun p r =>
      (big.map (fun q => p * q)).foldr (fun a t => (s <<< a) ||| t) 0 ||| r) 0).testBit n = true) :
    ∃ v : ℕ, cardFactors v = 2 ∧ v ≤ n ∧ s.testBit (n - v) = true := by
  obtain ⟨p, hp, ht⟩ := fold_hit (fun p =>
    (big.map (fun q => p * q)).foldr (fun a t => (s <<< a) ||| t) 0) little h
  obtain ⟨v, hv, hvn⟩ :=
    fold_hit (fun v => s <<< v) (big.map (fun q => p * q)) ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hvn
  exact ⟨p * q, product_omega_two (little_ok p hp) (big_ok q hq), hvn⟩

private theorem run_hit {v k w i : ℕ} (h : (v >>> k) % 2 ^ w = 2 ^ w - 1)
    (lo : k ≤ i) (hi : i < k + w) : v.testBit i = true := by
  have hi' : i - k < w := by omega
  have he := congrArg (fun t : ℕ => t.testBit (i - k)) h
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi', Bool.true_and, Nat.add_sub_of_le lo] at he
  exact he

private theorem interval_of_mask (little big : List ℕ)
    (little_ok : ∀ p ∈ little, Nat.Prime p) (big_ok : ∀ p ∈ big, Nat.Prime p)
    (table_ok :
      let products := fun s : ℕ => little.foldr (fun p r =>
        (big.map (fun q => p * q)).foldr (fun a t => (s <<< a) ||| t) 0 ||| r) 0
      (products (products 1) >>> 1001) % 2 ^ 9000 = 2 ^ 9000 - 1)
    (n : ℕ) (hn : 1000 < n) (hb : n ≤ 10000) :
    ∃ a b : ℕ, cardFactors a = 2 ∧ cardFactors b = 2 ∧ n = a + b := by
  have he := run_hit (i := n) table_ok (by omega) (by omega)
  obtain ⟨a, ha, hle, ht⟩ := products_hit little big little_ok big_ok he
  obtain ⟨b, hb, hle', hu⟩ := products_hit little big little_ok big_ok ht
  rw [show (1 : ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq] at hu
  exact ⟨a, b, ha, hb, by omega⟩

set_option maxRecDepth 4096 in
private theorem bounded_sums (n : ℕ) (hn : 1000 < n) (hb : n ≤ 10000) :
    ∃ a b : ℕ, cardFactors a = 2 ∧ cardFactors b = 2 ∧ n = a + b := by
  refine interval_of_mask
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
     59, 61, 67, 71]
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
     59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
     137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
     227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
     313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383]
    ?_ ?_ ?_ n hn hb
  all_goals decide +kernel

/-- The two divisor incidence sums together cost less than one third of the sifted set. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → ∀ a : ℕ, a.Prime → ¬ a ∣ n →
    (∀ b : ℕ, b < a → b.Prime → b ∣ n) →
    let S := (Icc 2 n).filter (fun x =>
      1 < n - a * x ∧ x ^ 3 < x.minFac ^ 7 ∧ n < (n - a * x).minFac ^ 5)
    let D := (Icc 2 n.sqrt).filter (fun d => ¬ d.Prime ∧ n ^ 2 < d ^ 5)
    3 * ((∑ r ∈ Icc 2 n.sqrt, (S.filter fun x => r * r ≤ x ∧ r ∣ x).card) +
      ∑ d ∈ D, (S.filter fun x => d ∣ n - a * x).card) < S.card

/-- A lower bound for the mean of the Liouville function on one linear form. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → ∀ a : ℕ, a.Prime → ¬ a ∣ n →
    (∀ b : ℕ, b < a → b.Prime → b ∣ n) →
    let S := (Icc 2 n).filter (fun x =>
      1 < n - a * x ∧ x ^ 3 < x.minFac ^ 7 ∧ n < (n - a * x).minFac ^ 5)
    3 * (∑ x ∈ S, liouville (n - a * x)) ≥ -(S.card : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a241658_R1.H2 := by
  intro h₁ h₂ n hn
  by_cases hsmall : n ≤ 10000
  · exact bounded_sums n hn hsmall
  have hbig : 10000 < n := by omega
  obtain ⟨a, ha, hna, hmin⟩ := coefficient n (by omega)
  let f := fun x : ℕ => n - a * x
  let S := (Icc 2 n).filter (fun x =>
    1 < f x ∧ x ^ 3 < x.minFac ^ 7 ∧ n < (f x).minFac ^ 5)
  let D := (Icc 2 n.sqrt).filter (fun d => ¬ d.Prime ∧ n ^ 2 < d ^ 5)
  have hS : ∀ x ∈ S, 1 < x ∧ x ≤ n ∧ 1 < f x := by
    intro x hx
    obtain ⟨hx, hm, _⟩ := mem_filter.mp hx
    exact ⟨(mem_Icc.mp hx).1, (mem_Icc.mp hx).2, hm⟩
  have hD : ∀ x ∈ S, ∀ d : ℕ, 1 < d → ¬ d.Prime → d * d ≤ f x → d ∣ f x → d ∈ D := by
    intro x hx d
    exact divisor_range (Nat.sub_le n (a * x)) (mem_filter.mp hx).2.2.2
  have hcount := count_bound n S D f hS hD
  have hinc : 3 * ((∑ r ∈ Icc 2 n.sqrt, (S.filter fun x => r * r ≤ x ∧ r ∣ x).card) +
      ∑ d ∈ D, (S.filter fun x => d ∣ f x).card) < S.card := h₁ n hbig a ha hna hmin
  have hsign : -(S.card : ℤ) ≤ 3 * ∑ x ∈ S, liouville (f x) := h₂ n hbig a ha hna hmin
  have hw : 0 < (S.filter fun x => x.Prime ∧ cardFactors (f x) = 2).card := by omega
  obtain ⟨x, hx⟩ := card_pos.mp hw
  obtain ⟨hx, hp, hm⟩ := mem_filter.mp hx
  have hpos := (hS x hx).2.2
  refine ⟨a * x, f x, product_omega_two ha hp, hm, ?_⟩
  dsimp only [f] at hpos ⊢
  omega

end OMA.R_oeis_a241658_R1_H2_R1
