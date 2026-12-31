import OMAReductions.R_arxiv_2604_14639_R3
import Mathlib

-- Credit: @Qwert-ly
/-!
# Large prime factors of the binomial coefficient and losses in the powered row

The finite check needs only the six largest candidates. In the remaining
range we retain the large factors in the elementary central binomial
argument. This pays for losing a sixth of n binary digits to the gcd.

The order estimate removes all primes with a^(2*l) congruent to one
once its explicit cost fits in half the loss budget. The range where
this estimate is too expensive is itself bounded.
-/

namespace OMA.R_arxiv_2604_14639_R3_H4_R1

open Finset

-- A bounded certificate. The row need only be tested when its elementary
-- size bound reaches p. The count of larger candidates implements the cutoff.
def H1 : Prop := ∀ a n l : ℕ, 13 ≤ a → Odd a → a < n → n < 400 →
    4 ≤ l → l < n → l < 16*a →
    let m := 2*n-1+n/a
    (m.Prime → m < 3^((n+a-1)/a)) →
    let S := (range (m+1)).filter fun p =>
      p.Prime ∧ n < p ∧ (p ≤ m/2 ∨ m-n < p)
    let T := S.filter fun p => (S.filter fun q => p < q).card < 6
    (1+a)^n ≤ (∏ p ∈ T with
      ¬ (((m%p)%2 = 1 ∧ p ∣ a^l+1) ∨ (p ≤ ((1+a)^(m%p))^l ∧
        p ∣ ∑ i ∈ range (m%p+1), ((m%p).choose i * a^i)^l)), p) * a^n

-- Only the transition range needs a loss estimate including small orders.
def H2 : Prop := ∀ a n l : ℕ, 13 ≤ a → Odd a → a < n → 400 ≤ n →
    4 ≤ l → l < n → l < 16*a →
    let m := 2*n-1+n/a
    (m.Prime → m < 3^((n+a-1)/a)) →
    m < 2^192 → 2^n < m^(12*(m.sqrt * (2*l).divisors.card)) →
    let P := ∏ p ∈ range (m+1) with p.Prime ∧ n < p ∧ p ∣ m.choose n, p
    let N := ∑ i ∈ range n, (m.choose i * a^i)^l
    (Nat.gcd P N)^6 ≤ 2^n

-- Outside that transition we only need common prime divisors whose
-- multiplicative order does not divide twice the exponent.
def H3 : Prop := ∀ a n l : ℕ, 13 ≤ a → Odd a → a < n → 400 ≤ n →
    4 ≤ l → l < n → l < 16*a →
    let m := 2*n-1+n/a
    (m.Prime → m < 3^((n+a-1)/a)) →
    m^(12*(m.sqrt * (2*l).divisors.card)) ≤ 2^n →
    let S := (range (m+1)).filter fun p => p.Prime ∧ n < p ∧ p ∣ m.choose n
    let N := ∑ i ∈ range n, (m.choose i * a^i)^l
    (∏ p ∈ S with p ∣ N ∧ ¬ p ∣ a^(2*l)-1, p)^12 ≤ 2^n

section

private def pool (m n : ℕ) : Finset ℕ :=
  (range (m+1)).filter fun p => p.Prime ∧ n < p ∧ p ∣ m.choose n

private def row (m n a l : ℕ) : ℕ :=
  ∑ i ∈ range n, (m.choose i * a^i)^l

private lemma geometry {a n : ℕ} (ha : 13 ≤ a) (han : a < n) :
    2*n ≤ 2*n-1+n/a ∧ 13*(2*n-1+n/a) < 27*n := by
  have hq : 1 ≤ n/a := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (by omega)
  have hu := (Nat.mul_le_mul_left (n/a) ha).trans (Nat.div_mul_le_self n a)
  omega

private lemma ceiling_test {a m n : ℕ} (ha : 0 < a) :
    (m.Prime → ∀ b : ℕ, 3^b ≤ m → b*a < n) ↔
      (m.Prime → m < 3^((n+a-1)/a)) := by
  have h : ∀ b : ℕ, b*a < n ↔ b < (n+a-1)/a := by
    intro b
    change b*a < n ↔ b+1 ≤ (n+a-1)/a
    rw [Nat.le_div_iff_mul_le ha, add_mul, one_mul]
    omega
  constructor
  · intro ht hp
    by_contra! he
    exact (lt_irrefl _) ((h _).mp (ht hp _ he))
  · intro ht hp b hb
    exact (h b).mpr ((pow_lt_pow_iff_right₀ (by decide : 1 < (3 : ℕ))).mp
      (hb.trans_lt (ht hp)))

private lemma windows {m n p : ℕ} (hm : 2*n ≤ m) (hu : 13*m < 27*n)
    (hn : n < p) : m%p < n ↔ p < m+1 ∧ (p ≤ m/2 ∨ m-n < p) := by
  by_cases hp : p ≤ m
  · rw [Nat.mod_eq_sub_mod hp]
    by_cases h : p ≤ m-p
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show m-p-p < p by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (show m-p < p by omega)]
      omega
  · rw [Nat.mod_eq_of_lt (show m < p by omega)]
    omega

-- The low digit, truncation and row majorant follow the parent proof.
private lemma low_digit {m p i : ℕ} (hp : p.Prime) (hi : i < p) :
    m.choose i ≡ (m%p).choose i [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := m) (k := i)
  simpa only [Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, Nat.choose_zero_right, mul_one] using h

private lemma short_row {m n p a l : ℕ} (hl : 0 < l) (hp : p.Prime)
    (hn : n < p) (hs : m%p < n) :
    (∑ i ∈ range n, (m.choose i * a^i)^l) ≡
      (∑ i ∈ range (m%p+1), ((m%p).choose i * a^i)^l) [MOD p] := by
  have step : ∀ k ≤ n, (∑ i ∈ range k, (m.choose i * a^i)^l) ≡
      (∑ i ∈ range k, ((m%p).choose i * a^i)^l) [MOD p] := by
    intro k
    induction k with
    | zero => intro _; simp [Nat.ModEq]
    | succ k ih =>
      intro hk
      rw [sum_range_succ, sum_range_succ]
      exact (ih (by omega)).add (((low_digit (m := m) hp (show k < p by omega)).mul_right
        (a^k)).pow l)
  have cut : ∀ k : ℕ, m%p+1 ≤ k →
      (∑ i ∈ range k, ((m%p).choose i * a^i)^l) =
        ∑ i ∈ range (m%p+1), ((m%p).choose i * a^i)^l := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [sum_range_succ, ih, Nat.choose_eq_zero_of_lt (show m%p < k by omega),
        zero_mul, zero_pow hl.ne', add_zero]
  have h := step n le_rfl
  rw [cut n hs] at h
  exact h

private lemma sum_power_bound (f : ℕ → ℕ) (k l : ℕ) (hl : 0 < l) :
    (∑ i ∈ range k, f i ^ l) ≤ (∑ i ∈ range k, f i) ^ l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ]
    exact (Nat.add_le_add_right ih _).trans
      (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hl.ne')

private lemma complete_bound (n a l : ℕ) (hl : 0 < l) :
    (∑ i ∈ range (n+1), (n.choose i * a^i)^l) ≤ ((1+a)^n)^l := by
  have hb : (∑ i ∈ range (n+1), n.choose i * a^i) = (1+a)^n := by
    rw [add_comm 1 a, add_pow]
    refine sum_congr rfl fun i _ => ?_
    simp only [one_pow, mul_one, Nat.cast_id]
    exact mul_comm _ _
  rw [← hb]
  exact sum_power_bound (fun i => n.choose i * a^i) _ _ hl

private lemma row_size_test {k p a l : ℕ} (hl : 0 < l)
    (hd : p ∣ ∑ i ∈ range (k+1), (k.choose i * a^i)^l) : p ≤ ((1+a)^k)^l := by
  refine (Nat.le_of_dvd ?_ hd).trans (complete_bound k a l hl)
  rw [sum_range_succ']
  simp

-- When the powered weight is minus one, the two halves of an odd
-- row cancel in reverse order. This check precedes the full finite sum.
private lemma reflected_zero {k p a l : ℕ} (hk : k%2 = 1) (hd : p ∣ a^l+1) :
    p ∣ ∑ i ∈ range (k+1), (k.choose i * a^i)^l := by
  have hz : (a : ZMod p)^l = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using
      (ZMod.natCast_eq_zero_iff _ _).mpr hd
  let f := fun i : ℕ => ((k.choose i * a^i : ℕ) : ZMod p)^l
  have term : ∀ i, f i = (k.choose i : ZMod p)^l * (-1)^i := by
    intro i
    unfold f
    rw [Nat.cast_mul, Nat.cast_pow, mul_pow, pow_right_comm (a : ZMod p), hz]
  let d := k/2+1
  have splitRow : k+1 = d+d := by unfold d; omega
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  simp only [Nat.cast_pow]
  change (∑ i ∈ range (k+1), f i) = 0
  rw [splitRow, sum_range_add, ← sum_range_reflect (fun i => f (d+i)) d,
    ← sum_add_distrib]
  apply sum_eq_zero
  intro i hi
  have hi' := mem_range.mp hi
  have ho : Odd (k-2*i) := ⟨(k-2*i)/2, by omega⟩
  rw [show d+(d-1-i) = k-i by omega, term, term, Nat.choose_symm (by omega : i ≤ k),
    show k-i = k-2*i+i by omega, pow_add, ho.neg_one_pow]
  ring

private lemma finite_test {k p a l : ℕ} (hl : 0 < l) :
    ((k%2 = 1 ∧ p ∣ a^l+1) ∨
      (p ≤ ((1+a)^k)^l ∧ p ∣ ∑ i ∈ range (k+1), (k.choose i * a^i)^l)) ↔
    p ∣ ∑ i ∈ range (k+1), (k.choose i * a^i)^l := by
  constructor
  · rintro (⟨hk, hd⟩ | ⟨_, hd⟩)
    · exact reflected_zero hk hd
    · exact hd
  · exact fun hd => Or.inr ⟨row_size_test hl hd, hd⟩

private lemma divides_iff {m n p : ℕ} (hp : p.Prime) (hn : n < p) :
    p ∣ m.choose n ↔ m%p < n := by
  rw [(low_digit (m := m) hp hn).dvd_iff (dvd_refl p)]
  constructor
  · intro hd
    by_contra! h
    have hpos := hp.factorization_pos_of_dvd (Nat.choose_pos h).ne' hd
    rw [Nat.factorization_choose_eq_zero_of_lt (Nat.mod_lt m hp.pos)] at hpos
    exact (lt_irrefl _) hpos
  · intro h
    rw [Nat.choose_eq_zero_of_lt h]
    exact dvd_zero _

private lemma mem_pool {m n p : ℕ} (hm : 2*n ≤ m) (hu : 13*m < 27*n) :
    p ∈ pool m n ↔ p.Prime ∧ n < p ∧ m%p < n := by
  simp only [pool, mem_filter, mem_range]
  constructor
  · rintro ⟨_, hp, hn, hd⟩
    exact ⟨hp, hn, (divides_iff hp hn).mp hd⟩
  · rintro ⟨hp, hn, hs⟩
    exact ⟨((windows hm hu hn).mp hs).1, hp, hn, (divides_iff hp hn).mpr hs⟩

private lemma pool_prime {m n p : ℕ} (h : p ∈ pool m n) : p.Prime :=
  (mem_filter.mp h).2.1

private lemma loss_eq {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (N : ℕ) :
    Nat.gcd (∏ p ∈ S, p) N = ∏ p ∈ S with p ∣ N, p := by
  rw [← prod_filter_mul_prod_filter_not S (fun p => p ∣ N) (fun p => p), mul_comm]
  apply Nat.gcd_mul_of_coprime_of_dvd
  · apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    obtain ⟨h, hd⟩ := mem_filter.mp hp
    exact (hs p h).coprime_iff_not_dvd.mpr hd
  · exact prod_primes_dvd _ (fun p h => (hs p (mem_filter.mp h).1).prime)
      (fun _ h => (mem_filter.mp h).2)

private lemma maximum_iff {m n a l : ℕ} (hm : 2*n ≤ m) (hu : 13*m < 27*n)
    (hl : 0 < l) :
    (∃ S : Finset ℕ, (1+a)^n ≤ (∏ p ∈ S, p) * a^n ∧
      ∀ p ∈ S, Nat.Prime p ∧ n < p ∧ m%p < n ∧
        ¬ p ∣ ∑ i ∈ range (m%p+1), ((m%p).choose i * a^i)^l) ↔
    (1+a)^n * Nat.gcd (∏ p ∈ pool m n, p) (row m n a l) ≤
      a^n * (∏ p ∈ pool m n, p) := by
  let N := row m n a l
  let G := (pool m n).filter fun p => ¬ p ∣ N
  let B := (pool m n).filter fun p => p ∣ N
  have hG : ∀ p, p ∈ G ↔ Nat.Prime p ∧ n < p ∧ m%p < n ∧
      ¬ p ∣ ∑ i ∈ range (m%p+1), ((m%p).choose i * a^i)^l := by
    intro p
    unfold G
    rw [mem_filter, mem_pool hm hu]
    constructor
    · rintro ⟨⟨hp, hn, hs⟩, hd⟩
      exact ⟨hp, hn, hs, mt ((short_row (a := a) hl hp hn hs).dvd_iff (dvd_refl p)).mpr hd⟩
    · rintro ⟨hp, hn, hs, hd⟩
      exact ⟨⟨hp, hn, hs⟩, mt ((short_row (a := a) hl hp hn hs).dvd_iff (dvd_refl p)).mp hd⟩
  have bp : 0 < ∏ p ∈ B, p := prod_pos fun _ h => (pool_prime (mem_filter.mp h).1).pos
  have fac : (∏ p ∈ pool m n, p) = (∏ p ∈ B, p) * (∏ p ∈ G, p) :=
    (prod_filter_mul_prod_filter_not (pool m n) (fun p => p ∣ N) (fun p => p)).symm
  rw [loss_eq (S := pool m n) (fun _ h => pool_prime h), fac,
    show a^n * ((∏ p ∈ B, p) * (∏ p ∈ G, p)) =
      ((∏ p ∈ G, p) * a^n) * (∏ p ∈ B, p) by ac_rfl,
    mul_le_mul_iff_left₀ bp]
  constructor
  · rintro ⟨S, size, good⟩
    refine size.trans (Nat.mul_le_mul_right _ ?_)
    apply prod_le_prod_of_subset_of_one_le' (show S ⊆ G from fun p h => (hG p).mpr (good p h))
    exact fun p h _ => ((hG p).mp h).1.one_lt.le
  · exact fun h => ⟨G, h, fun p hp => (hG p).mp hp⟩

-- Reserve two slots for 2 and 3. At most one prime above 3 can
-- occupy the remaining two nonzero residue classes in a block of three.
private lemma small_count {U : Finset ℕ} {s : ℕ}
    (h : ∀ p ∈ U, Nat.Prime p ∧ p ≤ s) : U.card ≤ s/3+2 := by
  let g := fun p : ℕ => if p = 2 then 0 else if p = 3 then 1 else p/3+1
  have info : ∀ p ∈ U, 2 ≤ p ∧ p ≤ s ∧ (2 ∣ p → 2 = p) ∧ (3 ∣ p → 3 = p) := by
    intro p hp
    obtain ⟨hpr, hs⟩ := h p hp
    exact ⟨hpr.two_le, hs, (Nat.dvd_prime_two_le hpr (by decide : 2 ≤ 2)).mp,
      (Nat.dvd_prime_two_le hpr (by decide : 2 ≤ 3)).mp⟩
  refine le_trans (card_le_card_of_injOn (t := range (s/3+2)) g ?_ ?_) (card_range _).le
  · intro p hp
    have hi := info p hp
    apply mem_range.mpr
    unfold g
    split_ifs <;> omega
  · intro p hp q hq he
    have hi := info p hp
    have hj := info q hq
    unfold g at he
    split_ifs at he <;> omega

-- Factor the binomial coefficient at n and then at the square root of m.
private lemma upper_factors {m n : ℕ} (hn : 4 ≤ n) (hm : 2*n ≤ m)
    (hu : 13*m < 27*n) :
    m.choose n ≤ m^((Nat.sqrt m)/3+2) * 4^(m/3) * (∏ p ∈ pool m n, p) := by
  let f := fun p : ℕ => p ^ (m.choose n).factorization p
  let S := (range (m+1)).filter fun p => p.Prime ∧ p ∣ m.choose n
  let T := S.filter fun p => ¬ n < p
  have eq : (∏ p ∈ S, f p) = m.choose n := by
    refine Eq.trans ?_ (Nat.prod_pow_factorization_choose m n (by omega))
    refine prod_filter_of_ne fun p _ h => ?_
    have he : (m.choose n).factorization p ≠ 0 := fun e => h (by simp [f, e])
    refine ⟨?_, Nat.dvd_of_factorization_pos he⟩
    exact of_not_not fun hnp => he (Nat.factorization_eq_zero_of_not_prime _ hnp)
  have large : (∏ p ∈ S with n < p, f p) = ∏ p ∈ pool m n, p := by
    refine prod_congr ?_ ?_
    · ext p
      simp only [S, pool, mem_filter]
      tauto
    · intro p hp
      obtain ⟨_, hpr, hnp, hd⟩ := mem_filter.mp hp
      have hp2 : m < p^2 := by
        have h3 : 3 ≤ p := by omega
        nlinarith only [Nat.mul_le_mul_right p h3, show m < 3*p by omega]
      have he := hpr.factorization_pos_of_dvd (Nat.choose_pos (by omega : n ≤ m)).ne' hd
      have hb : (m.choose n).factorization p ≤ 1 := Nat.factorization_choose_le_one hp2
      unfold f
      rw [show (m.choose n).factorization p = 1 by omega, pow_one]
  have small : (∏ p ∈ T with p ≤ m.sqrt, f p) ≤ m^(m.sqrt/3+2) := by
    refine (prod_le_prod' fun p _ => (show f p ≤ m from
      Nat.pow_factorization_choose_le (by omega))).trans ?_
    rw [prod_const]
    apply pow_right_mono₀ (by omega : 1 ≤ m)
    exact small_count (fun p h => by
      obtain ⟨ht, hs⟩ := mem_filter.mp h
      exact ⟨(mem_filter.mp (mem_filter.mp ht).1).2.1, hs⟩)
  have mid : (∏ p ∈ T with ¬ p ≤ m.sqrt, f p) ≤ 4^(m/3) := by
    refine le_trans ?_ (primorial_le_four_pow (m/3))
    refine (prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨ht, hsq⟩ := mem_filter.mp hp
      have hpr := (mem_filter.mp (mem_filter.mp ht).1).2.1
      exact (pow_right_mono₀ hpr.one_lt.le
        (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hsq)) :
          (m.choose n).factorization p ≤ 1)).trans (pow_one p).le
    · unfold primorial
      refine prod_le_prod_of_subset_of_one_le' ?_ (fun p hp _ => (mem_filter.mp hp).2.one_lt.le)
      intro p hp
      obtain ⟨ht, _⟩ := mem_filter.mp hp
      obtain ⟨hs, hpn⟩ := mem_filter.mp ht
      obtain ⟨_, hpr, hd⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨mem_range.mpr ?_, hpr⟩
      by_contra! h
      have he := hpr.factorization_pos_of_dvd (Nat.choose_pos (by omega : n ≤ m)).ne' hd
      have hz : (m.choose n).factorization p = 0 :=
        Nat.factorization_choose_of_lt_three_mul (by omega) (by omega) (by omega) (by omega)
      omega
  have rest : (∏ p ∈ T, f p) ≤ m^(m.sqrt/3+2) * 4^(m/3) := by
    rw [← prod_filter_mul_prod_filter_not T (fun p => p ≤ m.sqrt)]
    exact Nat.mul_le_mul small mid
  calc
    m.choose n = (∏ p ∈ S with n < p, f p) * (∏ p ∈ T, f p) :=
      eq.symm.trans (prod_filter_mul_prod_filter_not S (fun p => n < p) f).symm
    _ ≤ _ := by rw [large, mul_comm]; exact Nat.mul_le_mul_right _ rest

private lemma fourth_growth {t : ℕ} (ht : 20 ≤ t) : 81*(t+1)^4 < 16*2^t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have h0 : 10*(t+1+1) ≤ 11*(t+1) := by omega
    have h := Nat.pow_le_pow_left h0 4
    rw [mul_pow, mul_pow] at h
    norm_num at h
    have hB : (t+1+1)^4 ≤ 2*(t+1)^4 := by
      refine Nat.le_of_mul_le_mul_left (c := 10000) ?_ (by norm_num)
      calc
        10000 * (t+1+1)^4 ≤ 14641 * (t+1)^4 := h
        _ ≤ 20000 * (t+1)^4 := Nat.mul_le_mul_right _ (by norm_num)
        _ = 10000 * (2*(t+1)^4) := by ring
    have hmul : 81 * (t+1+1)^4 ≤ 2 * (81 * (t+1)^4) := by
      calc
        81 * (t+1+1)^4 ≤ 81 * (2*(t+1)^4) := Nat.mul_le_mul_left 81 hB
        _ = 2 * (81 * (t+1)^4) := by ring
    have hih := Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 2)
    rw [pow_succ (2 : ℕ)]
    calc
      81 * (t+1+1)^4 ≤ 2 * (81 * (t+1)^4) := hmul
      _ < 2 * (16 * 2^t) := hih
      _ = 16 * (2^t * 2) := by ring

private lemma cost_of_small {m n : ℕ} (hn : 400 ≤ n) (hu : 13*m < 27*n) :
    m^2 ≤ 2^n.sqrt ∧ 260*(n.sqrt*(m.sqrt/3+3) + 4*(m/3)) + 151*n ≤ 1040*n := by
  have ht : 20 ≤ n.sqrt := Nat.le_sqrt'.mpr (by simpa using hn)
  have hs := Nat.sqrt_le' n
  have hs' := Nat.lt_succ_sqrt' n
  have hq : 4*m < 9*(n.sqrt+1)^2 := by
    change n < (n.sqrt+1)^2 at hs'
    omega
  have hb : m^2 ≤ 2^n.sqrt := by
    have h := Nat.pow_le_pow_left hq.le 2
    rw [mul_pow, mul_pow, ← pow_mul (n.sqrt+1)] at h
    norm_num at h
    have h4 := fourth_growth ht
    exact Nat.le_of_mul_le_mul_left (h.trans h4.le) (by decide : 0 < 16)
  have hr : 2*m.sqrt < 3*(n.sqrt+1) := by
    apply lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
    rw [mul_pow, mul_pow]
    nlinarith only [hq, Nat.sqrt_le' m]
  have hj : 2*(m.sqrt/3+3) ≤ n.sqrt+6 := by omega
  have he : 20*(n.sqrt*(m.sqrt/3+3)) ≤ 13*n := by
    nlinarith only [Nat.mul_le_mul_left n.sqrt hj, hs, Nat.mul_le_mul_left n.sqrt ht]
  exact ⟨hb, by omega⟩

private lemma square_lower {m n P : ℕ} (hn : 400 ≤ n) (hm : 2*n ≤ m)
    (hu : 13*m < 27*n) (hP : P = ∏ p ∈ pool m n, p) :
    2^(151*n) < P^520 := by
  let j := m.sqrt/3+3
  let d := m/3
  have hc : 4^n < n * m.choose n :=
    (Nat.four_pow_lt_mul_centralBinom n (by omega)).trans_le
      (Nat.mul_le_mul_left n (Nat.choose_le_choose n hm))
  have bound : 4^n < m^j * 4^d * P := by
    refine hc.trans_le ((Nat.mul_le_mul (show n ≤ m by omega)
      (upper_factors (by omega) hm hu)).trans ?_)
    unfold j d
    rw [hP, show m.sqrt/3+3 = m.sqrt/3+2+1 by rfl, pow_succ m (m.sqrt/3+2)]
    exact le_of_eq (by ac_rfl)
  obtain ⟨hm2, he⟩ := cost_of_small hn hu
  let e := n.sqrt*j + 4*d
  have hs : 2^(4*n) < 2^e * P^2 := by
    calc
      2^(4*n) = (4^n)^2 := by
        rw [← pow_mul (4 : ℕ), mul_comm n 2, pow_mul (4 : ℕ), pow_mul (2 : ℕ)]; rfl
      _ < (m^j * 4^d * P)^2 := Nat.pow_lt_pow_left bound (by decide)
      _ = (m^2)^j * (2^4)^d * P^2 := by
        rw [mul_pow, mul_pow, ← pow_mul m, mul_comm j 2, pow_mul m,
          ← pow_mul (4 : ℕ), mul_comm d 2, pow_mul (4 : ℕ)]; rfl
      _ ≤ (2^n.sqrt)^j * (2^4)^d * P^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm2 _))
      _ = 2^e * P^2 := by
        unfold e
        rw [← pow_mul, ← pow_mul, ← pow_add]
  have hex : e*260 + 151*n ≤ 4*n*260 := by unfold e j d; omega
  apply Nat.lt_of_mul_lt_mul_left (a := 2^(e*260))
  calc
    2^(e*260) * 2^(151*n) ≤ (2^(4*n))^260 := by
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) hex).trans_eq
        (pow_mul 2 (4*n) 260)
    _ < (2^e * P^2)^260 := Nat.pow_lt_pow_left hs (by decide)
    _ = 2^(e*260) * P^520 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, show 2*260 = 520 by norm_num]

private lemma available {m n : ℕ} (hn : 400 ≤ n) (hm : 2*n ≤ m)
    (hu : 13*m < 27*n) :
    4^n < (∏ p ∈ pool m n, p)^7 ∧
      (n : ℝ)/5 < Real.log (∏ p ∈ pool m n, p : ℕ) := by
  let P := ∏ p ∈ pool m n, p
  have h : 2^(151*n) < P^520 := square_lower hn hm hu rfl
  constructor
  · apply lt_of_pow_lt_pow_left₀ 520 (Nat.zero_le _)
    calc
      (4^n)^520 = 2^(2*n*520) := by
        rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← pow_mul, mul_assoc]
      _ ≤ 2^(151*n*7) := Nat.pow_le_pow_right (by decide) (by omega)
      _ < (P^520)^7 := by rw [pow_mul]; exact Nat.pow_lt_pow_left h (by decide)
      _ = (P^7)^520 := by rw [← pow_mul, ← pow_mul, mul_comm 520]
  · have hr : (2 : ℝ)^(151*n) < (P : ℝ)^520 := by exact_mod_cast h
    have hl := Real.log_lt_log (by positivity) hr
    rw [Real.log_pow, Real.log_pow] at hl
    push_cast at hl
    change (n : ℝ)/5 < Real.log (P : ℝ)
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    nlinarith only [hl, hn', mul_lt_mul_of_pos_left Real.log_two_gt_d9 hn']

-- An elementary fourth-power divisor bound, with one constant for
-- each possible base below 16. The constants do not depend on l.
private lemma local_tau (e : ℕ) : (e+1)^4 ≤ 64*2^e := by
  by_cases he : e < 6
  · interval_cases e <;> norm_num
  have h : 6 ≤ e := by omega
  clear he
  induction e, h using Nat.le_induction with
  | base => norm_num
  | succ e he ih =>
    have h0 : 7*(e+1+1) ≤ 8*(e+1) := by omega
    have h := Nat.pow_le_pow_left h0 4
    rw [mul_pow, mul_pow] at h
    norm_num at h
    have hB : (e+1+1)^4 ≤ 2*(e+1)^4 := by
      refine Nat.le_of_mul_le_mul_left (c := 2401) ?_ (by norm_num)
      calc
        2401 * (e+1+1)^4 ≤ 4096 * (e+1)^4 := h
        _ ≤ 4802 * (e+1)^4 := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2401 * (2*(e+1)^4) := by ring
    have hmul : (e+1+1)^4 ≤ 2*(e+1)^4 := hB
    have hih : 2*(e+1)^4 ≤ 2*(64*2^e) := Nat.mul_le_mul_left 2 ih
    rw [pow_succ (2 : ℕ)]
    calc
      (e+1+1)^4 ≤ 2*(e+1)^4 := hmul
      _ ≤ 2*(64*2^e) := hih
      _ = 64*(2^e*2) := by ring

private lemma tau_bound {u : ℕ} (hu : u ≠ 0) :
    u.divisors.card^4 ≤ 2^96*u := by
  let c := fun p : ℕ => if p < 16 then 64 else 1
  have hc : (∏ p ∈ u.primeFactors, c p) ≤ 2^96 := by
    have eq : (∏ p ∈ u.primeFactors with p < 16, c p) = ∏ p ∈ u.primeFactors, c p :=
      prod_filter_of_ne fun p _ h => by by_contra hn; exact h (if_neg hn)
    rw [← eq]
    refine (prod_le_prod' (fun p _ => (show c p ≤ 64 by unfold c; split <;> decide))).trans ?_
    rw [prod_const]
    have hcard : (u.primeFactors.filter fun p => p < 16).card ≤ 16 :=
      (card_le_card (show (u.primeFactors.filter fun p => p < 16) ⊆ range 16 from
        fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans (card_range 16).le
    exact (Nat.pow_le_pow_right (by decide : 0 < 64) hcard).trans (by norm_num)
  rw [Nat.card_divisors hu, ← prod_pow]
  calc
    _ ≤ ∏ p ∈ u.primeFactors, c p * p^u.factorization p := by
      apply prod_le_prod'
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      unfold c
      split
      · exact (local_tau _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpr.two_le _))
      · rename_i h
        rw [one_mul]
        have h1 : u.factorization p + 1 ≤ 2^u.factorization p :=
          (u.factorization p).lt_two_pow_self
        refine (Nat.pow_le_pow_left h1 4).trans ?_
        rw [← pow_mul, mul_comm _ 4, pow_mul]
        exact Nat.pow_le_pow_left (by omega : 2^4 ≤ p) _
    _ ≤ _ := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hu]
      exact Nat.mul_le_mul_right _ hc

-- The logarithmic cost times any fixed constant eventually fits.
-- We use 36 here to replace m by 3*n and pay for a twelfth power.
private lemma log_growth {b : ℕ} (hb : 192 ≤ b) :
    (b+1)^8 * 2^96 ≤ 2^b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    have h0 : 16*(b+1+1) ≤ 17*(b+1) := by omega
    have h := Nat.pow_le_pow_left h0 8
    rw [mul_pow, mul_pow] at h
    norm_num at h
    have hB : (b+1+1)^8 ≤ 2*(b+1)^8 := by
      refine Nat.le_of_mul_le_mul_left (c := 4294967296) ?_ (by norm_num)
      calc
        4294967296 * (b+1+1)^8 ≤ 6975757441 * (b+1)^8 := h
        _ ≤ 8589934592 * (b+1)^8 := Nat.mul_le_mul_right _ (by norm_num)
        _ = 4294967296 * (2*(b+1)^8) := by ring
    have hstep : (b+1+1)^8 * 2^96 ≤ 2*(b+1)^8 * 2^96 :=
      Nat.mul_le_mul_right _ hB
    have h2 := Nat.mul_le_mul_left 2 ih
    rw [pow_succ (2 : ℕ)]
    calc
      (b+1+1)^8 * 2^96 ≤ 2*(b+1)^8 * 2^96 := hstep
      _ = 2*((b+1)^8 * 2^96) := mul_assoc 2 ((b+1)^8) (2^96)
      _ ≤ 2*2^b := h2
      _ = 2^b * 2 := Nat.mul_comm 2 (2^b)

private lemma uniform_cost {u m k : ℕ} (hu : 0 < u) (hum : u ≤ m)
    (hm : 2^192 ≤ m) (hk : k ≤ Nat.log 2 m + 1) :
    m^(k*(m.sqrt*u.divisors.card)) ≤ 2^m := by
  let b := Nat.log 2 m
  have hb : 192 ≤ b := Nat.le_log_of_pow_le (by decide) hm
  have hlog : (b+1)^8 * 2^96 ≤ m :=
    (log_growth hb).trans (Nat.pow_log_le_self 2 (by omega))
  have h1 : ((b+1)*k)^4 * 2^96 ≤ m := by
    refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left (b+1) hk) 4)) ?_
    change ((b+1)*(b+1))^4 * 2^96 ≤ m
    rw [← pow_two, ← pow_mul]
    exact hlog
  have h2 : (m.sqrt)^4 ≤ m^2 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left (Nat.sqrt_le' m) 2
  have h3 := (tau_bound hu.ne').trans (Nat.mul_le_mul_left (2^96) hum)
  have hex : (b+1)*(k*(m.sqrt*u.divisors.card)) ≤ m := by
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (Nat.zero_le _)
    rw [← mul_assoc, mul_pow, mul_pow m.sqrt]
    calc
      _ ≤ ((b+1)*k)^4 * (m^2 * (2^96*m)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h3)
      _ = ((b+1)*k)^4 * 2^96 * m^3 := by ring
      _ ≤ m * m^3 := Nat.mul_le_mul_right _ h1
      _ = m^4 := by ring
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hex

private lemma cutoff {u m n : ℕ} (hu : 0 < u) (hum : u ≤ m)
    (hm : m ≤ 3*n) (he : 2^192 ≤ m) :
    m^(12*(m.sqrt*u.divisors.card)) ≤ 2^n := by
  have hb := Nat.le_log_of_pow_le (by decide : 1 < 2) he
  have h := uniform_cost (k := 36) hu hum he (by omega)
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (Nat.zero_le _)
  rw [← pow_mul, ← pow_mul, show 12*(m.sqrt*u.divisors.card)*3 =
      36*(m.sqrt*u.divisors.card) by ring, mul_comm n 3]
  exact h.trans (Nat.pow_le_pow_right (by decide) hm)

-- For large order the progression 1 mod h is sparse.
private lemma progression {S : Finset ℕ} {h m : ℕ} (hh : m.sqrt < h)
    (hs : ∀ p ∈ S, 1 < p ∧ p ≤ m ∧ h ∣ p-1) : S.card ≤ m.sqrt := by
  have hp : 0 < h := by omega
  have hdiv : m/h ≤ m.sqrt := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    exact (Nat.lt_succ_sqrt m).trans_le (Nat.mul_le_mul_left _ hh)
  have hcard : (Icc 1 (m/h)).card = m/h := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  refine (le_trans ?_ hcard.le).trans hdiv
  apply card_le_card_of_injOn (fun p => (p-1)/h)
  · intro p hmem
    obtain ⟨hl, hu, hd⟩ := hs p hmem
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hp).mpr (by
      rw [one_mul]
      exact Nat.le_of_dvd (by omega) hd), Nat.div_le_div_right (by omega)⟩
  · intro p hp' q hq' he
    obtain ⟨hl, _, hd⟩ := hs p hp'
    obtain ⟨hl', _, hd'⟩ := hs q hq'
    have he' := congrArg (fun x => h*x) he
    change h*((p-1)/h) = h*((q-1)/h) at he'
    rw [Nat.mul_div_cancel' hd, Nat.mul_div_cancel' hd'] at he'
    omega

private lemma order_group {S : Finset ℕ} {a h m : ℕ} (ha : 1 < a)
    (ham : a ≤ m) (hh : 0 < h)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ a < p ∧ p ≤ m ∧ orderOf (a : ZMod p) = h) :
    (∏ p ∈ S, p) ≤ m^m.sqrt := by
  rcases le_or_gt h m.sqrt with hsmall | hlarge
  · have hd : (∏ p ∈ S, p) ∣ a^h-1 := by
      refine prod_primes_dvd _ (fun p hp => (hs p hp).1.prime) ?_
      intro p hp
      obtain ⟨_, _, _, ho⟩ := hs p hp
      apply (Nat.modEq_iff_dvd' (show 1 ≤ a^h from Nat.one_le_pow _ _ (by omega))).mp
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      rw [Nat.cast_one, Nat.cast_pow, ← ho, pow_orderOf_eq_one]
    have hpos := Nat.one_lt_pow hh.ne' ha
    refine (Nat.le_of_dvd (by omega) hd).trans ?_
    exact (Nat.sub_le _ _).trans ((Nat.pow_le_pow_left ham _).trans
      (Nat.pow_le_pow_right (by omega) hsmall))
  · have bound : S.card ≤ m.sqrt := by
      apply progression hlarge
      intro p hp
      obtain ⟨hpr, hap, hpm, ho⟩ := hs p hp
      let : Fact p.Prime := ⟨hpr⟩
      have hne : (a : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun hd => (not_le.mpr hap) (Nat.le_of_dvd (by omega) hd)
      refine ⟨hpr.one_lt, hpm, ?_⟩
      rw [← ho]
      exact ZMod.orderOf_dvd_card_sub_one hne
    refine (prod_le_prod' fun p hp => (show p ≤ m from (hs p hp).2.2.1)).trans ?_
    rw [prod_const]
    exact Nat.pow_le_pow_right (by omega) bound

private lemma exceptional {S : Finset ℕ} {a m u : ℕ} (ha : 1 < a)
    (ham : a ≤ m) (hu : 0 < u)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ a < p ∧ p ≤ m ∧ p ∣ a^u-1) :
    (∏ p ∈ S, p) ≤ m^(m.sqrt*u.divisors.card) := by
  let g := fun p : ℕ => orderOf (a : ZMod p)
  have hmap : ∀ p ∈ S, g p ∈ u.divisors := by
    intro p hp
    obtain ⟨_, _, _, hd⟩ := hs p hp
    refine Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one ?_, hu.ne'⟩
    have he := (Nat.modEq_iff_dvd' (show 1 ≤ a^u from (Nat.one_lt_pow hu.ne' ha).le)).mpr hd
    simpa only [Nat.cast_pow, Nat.cast_one] using
      ((ZMod.natCast_eq_natCast_iff 1 (a^u) p).mpr he).symm
  rw [← prod_fiberwise_of_maps_to hmap (fun p => p), pow_mul, ← prod_const]
  refine prod_le_prod' fun h hh => order_group ha ham (Nat.pos_of_mem_divisors hh) ?_
  intro p hp
  obtain ⟨hmem, he⟩ := mem_filter.mp hp
  obtain ⟨hpr, hap, hpm, _⟩ := hs p hmem
  exact ⟨hpr, hap, hpm, he⟩

private lemma recombine {S : Finset ℕ} {a m n u N : ℕ} (ha : 1 < a)
    (ham : a ≤ m) (hu : 0 < u)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ a < p ∧ p ≤ m)
    (cheap : m^(12*(m.sqrt*u.divisors.card)) ≤ 2^n)
    (other : (∏ p ∈ S with p ∣ N ∧ ¬ p ∣ a^u-1, p)^12 ≤ 2^n) :
    (Nat.gcd (∏ p ∈ S, p) N)^6 ≤ 2^n := by
  let T := S.filter fun p => p ∣ N
  let E := T.filter fun p => p ∣ a^u-1
  let R := T.filter fun p => ¬ p ∣ a^u-1
  have he : (∏ p ∈ E, p) ≤ m^(m.sqrt*u.divisors.card) := by
    refine exceptional ha ham hu ?_
    intro p hp
    obtain ⟨ht, hd⟩ := mem_filter.mp hp
    obtain ⟨hpr, hl, hpm⟩ := hs p (mem_filter.mp ht).1
    exact ⟨hpr, hl, hpm, hd⟩
  have he' : (∏ p ∈ E, p)^12 ≤ 2^n := by
    refine (Nat.pow_le_pow_left he 12).trans ?_
    rw [← pow_mul, mul_comm _ 12]
    exact cheap
  have hr : (∏ p ∈ R, p)^12 ≤ 2^n := by
    have eq : R = S.filter (fun p => p ∣ N ∧ ¬ p ∣ a^u-1) := by
      ext p
      simp only [R, T, mem_filter, and_assoc]
    rw [eq]
    exact other
  have eq : Nat.gcd (∏ p ∈ S, p) N = (∏ p ∈ E, p) * (∏ p ∈ R, p) :=
    (loss_eq (fun p hp => (hs p hp).1) N).trans
      (prod_filter_mul_prod_filter_not T (fun p => p ∣ a^u-1) (fun p => p)).symm
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Nat.zero_le _)
  rw [eq, ← pow_mul, mul_pow, pow_two (2^n)]
  exact Nat.mul_le_mul he' hr

private lemma ninth {a : ℕ} (ha : 13 ≤ a) : (1+a)^9 ≤ 2*a^9 := by
  have h := Nat.pow_le_pow_left (show 13*(1+a) ≤ 14*a by omega) 9
  rw [mul_pow, mul_pow] at h
  refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 13^9)
  exact h.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num))

private lemma absorb {n a B P : ℕ} (ha : 13 ≤ a)
    (good : 4^n < P^7) (bad : B^6 ≤ 2^n) :
    (1+a)^n * B ≤ a^n * P := by
  have h : 2^n * B^9 ≤ P^9 := by
    apply le_of_pow_le_pow_left₀ (by decide : (42 : ℕ) ≠ 0) (Nat.zero_le _)
    calc
      (2^n * B^9)^42 = (2^n)^42 * (B^6)^63 := by
        rw [mul_pow, ← pow_mul B, ← pow_mul B]
      _ ≤ (2^n)^42 * (2^n)^63 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bad _)
      _ ≤ (4^n)^54 := by
        rw [← pow_add, show (4 : ℕ) = 2^2 by decide, pow_right_comm 2 2 n, ← pow_mul (2^n) 2 54]
        exact Nat.pow_le_pow_right (by positivity) (by decide)
      _ ≤ (P^7)^54 := Nat.pow_le_pow_left good.le _
      _ = (P^9)^42 := by rw [← pow_mul, ← pow_mul]
  apply le_of_pow_le_pow_left₀ (by decide : (9 : ℕ) ≠ 0) (Nat.zero_le _)
  calc
    ((1+a)^n * B)^9 = ((1+a)^9)^n * B^9 := by rw [mul_pow, pow_right_comm (1+a)]
    _ ≤ (2*a^9)^n * B^9 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (ninth ha) n)
    _ = (a^n)^9 * (2^n * B^9) := by
      rw [mul_pow, pow_right_comm a]
      ring
    _ ≤ (a^n)^9 * P^9 := Nat.mul_le_mul_left _ h
    _ = _ := (mul_pow _ _ _).symm

private lemma large_loss (middle : H2) (residual : H3)
    {a n l : ℕ} (ha : 13 ≤ a) (ho : Odd a) (han : a < n) (hn : 400 ≤ n)
    (hl : 4 ≤ l) (hln : l < n) (hla : l < 16*a)
    (test : (2*n-1+n/a).Prime → 2*n-1+n/a < 3^((n+a-1)/a)) :
    let m := 2*n-1+n/a
    (Nat.gcd (∏ p ∈ pool m n, p) (row m n a l))^6 ≤ 2^n := by
  let m := 2*n-1+n/a
  obtain ⟨hm, hu⟩ := geometry ha han
  change 2*n ≤ m at hm
  change 13*m < 27*n at hu
  by_cases cheap : m^(12*(m.sqrt*(2*l).divisors.card)) ≤ 2^n
  · refine recombine (a := a) (u := 2*l) (m := m) (by omega) (by omega)
      (by omega) ?_ cheap (residual a n l ha ho han hn hl hln hla test cheap)
    intro p hp
    obtain ⟨hpm, hpr, hnp, _⟩ := mem_filter.mp hp
    have hp' : p < m+1 := mem_range.mp hpm
    exact ⟨hpr, by omega, by omega⟩
  · have hb : m < 2^192 := by
      by_contra! he
      exact cheap (cutoff (u := 2*l) (n := n) (by omega) (by omega) (by omega) he)
    exact middle a n l ha ho han hn hl hln hla test hb (lt_of_not_ge cheap)

end

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2604_14639_R3.H4 := by
  intro finite middle residual a r l ha ho har hl hlr hla
  let n := r+1
  let m := 2*n-1+n/a
  have han : a < n := by unfold n; omega
  have hln : l < n := by unfold n; omega
  obtain ⟨hm, hu⟩ := geometry ha han
  have em : 2*r+1+(r+1)/a = m := by unfold m n; omega
  dsimp only
  rw [em]
  intro htest
  have test : m.Prime → m < 3^((n+a-1)/a) :=
    (ceiling_test (by omega : 0 < a)).mp htest
  rcases lt_or_ge n 400 with hn | hn
  · let S := (range (m+1)).filter fun p =>
      p.Prime ∧ n < p ∧ (p ≤ m/2 ∨ m-n < p)
    let T := S.filter fun p => (S.filter fun q => p < q).card < 6
    let U := T.filter fun p =>
      ¬ (((m%p)%2 = 1 ∧ p ∣ a^l+1) ∨ (p ≤ ((1+a)^(m%p))^l ∧
        p ∣ ∑ i ∈ range (m%p+1), ((m%p).choose i * a^i)^l))
    refine ⟨U, finite a n l ha ho han hn hl hln hla test, ?_⟩
    intro p hp
    obtain ⟨ht, hpass⟩ := mem_filter.mp hp
    obtain ⟨hs, _⟩ := mem_filter.mp ht
    obtain ⟨hpm, hpr, hnp, hw⟩ := mem_filter.mp hs
    refine ⟨hpr, hnp, (windows hm hu hnp).mpr ⟨mem_range.mp hpm, hw⟩, ?_⟩
    intro hd
    exact hpass ((finite_test (l := l) (by omega)).mpr hd)
  · apply (maximum_iff (a := a) (l := l) hm hu (by omega)).mpr
    exact absorb ha (available hn hm hu).1
      (large_loss middle residual ha ho han hn hl hln hla test)

end OMA.R_arxiv_2604_14639_R3_H4_R1
