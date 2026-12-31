import OMAReductions.R_oeis_a257338_R1

-- Credit: @yxchen-leo
-- Source: https://oeis.org/A257338
-- Source: https://lefttosolve.com/p/oeis-a257338.R1.H1/agent.txt

/-
Unbounded joint occurrence of 2 and 3 in the four-arm coprime spiral.
H1 of the reduction by @sturdy4days. The density obstruction discussed
by @survexman on the parent problem motivated the use of oriented squares.

If the multiples of 6 end, every sufficiently late cell sees an even label
or an odd multiple of 3 among its earlier neighbours. Transfer a signed
checkerboard colouring from one ring to the next. The variation on the
rings cannot grow. A four-colour square inequality telescopes to put the
density of odd multiples of 3 at least at 1/4, up to a vanishing error.

The arithmetic part starts with an odd-prime sieve and its twelfth moment.
A second-moment bound on the labels permits the large primes to be
discarded in a translation argument. This puts the odd multiples of 3 at
most at one third of all odd labels, forcing the three densities to be
1/4, 1/4, 1/2. A logarithmic comparison with the increasing ranks then
charges at least (log 2)/4 per cell against an upper bound of 1/6.
-/

/-!
First moments of multiplicative weights restricted to a finite set of odd primes.
The variable factors may also be zero, giving the ordinary sieve.
-/

namespace PrimeAverage

open Finset

def oddPrimes (n : ℕ) : Finset ℕ := (Ioc 2 n).filter Nat.Prime

theorem mem_oddPrimes {p n : ℕ} :
    p ∈ oddPrimes n ↔ 2 < p ∧ p ≤ n ∧ p.Prime := by
  simp [oddPrimes, and_assoc]

def odds (s : Finset ℕ) : Prop := ∀ p ∈ s, 2 < p ∧ p.Prime

theorem odds_set (n : ℕ) : odds (oddPrimes n) := by
  intro p hp
  exact ⟨(mem_oddPrimes.mp hp).1, (mem_oddPrimes.mp hp).2.2⟩

theorem odds.erase_left {s : Finset ℕ} {p : ℕ} (h : odds (insert p s)) : odds s :=
  fun j hj => h j (mem_insert_of_mem hj)

def select (s : Finset ℕ) (n : ℕ) : Finset ℕ := s.filter (· ∣ n)

def onFactors (s : Finset ℕ) (v : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∏ p ∈ select s n, v p

def total (s : Finset ℕ) (v : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Ioc 0 n, onFactors s v j

def density (s : Finset ℕ) (v : ℕ → ℚ) : ℚ :=
  ∏ p ∈ s, (1 + (v p - 1) / p)

theorem select_mul {s : Finset ℕ} (hs : odds s) {p : ℕ} (hp : p.Prime)
    (hps : p ∉ s) (n : ℕ) : select s (n * p) = select s n := by
  ext j
  simp only [select, mem_filter]
  refine and_congr_right fun hj => ?_
  have hjp : ¬ j ∣ p := fun h =>
    hps (((Nat.dvd_prime hp).mp h).resolve_left (hs j hj).2.ne_one ▸ hj)
  simp [(hs j hj).2.dvd_mul, hjp]

theorem sum_multiples (f : ℕ → ℚ) (n p : ℕ) (hp : 0 < p) :
    ∑ j ∈ Ioc 0 (n / p), f (j * p) =
    ∑ j ∈ Ioc 0 n with p ∣ j, f j := by
  refine sum_bij (fun j _ => j * p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    rw [mem_Ioc] at hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hj.1 hp,
      (Nat.le_div_iff_mul_le hp).mp hj.2⟩, dvd_mul_left _ _⟩
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_right hp hij
  · intro k hk
    rcases mem_filter.mp hk with ⟨h₁, h₂⟩
    obtain ⟨i, hi⟩ := h₂
    rw [mul_comm] at hi
    subst k
    rcases mem_Ioc.mp h₁ with ⟨h₃, h₄⟩
    exact ⟨i, mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_right h₃,
      (Nat.le_div_iff_mul_le hp).mpr h₄⟩, rfl⟩

theorem total_insert {s : Finset ℕ} (hs : odds s) {p : ℕ} (hp : p.Prime)
    (hps : p ∉ s) (v : ℕ → ℚ) (n : ℕ) :
    total (insert p s) v n = total s v n + (v p - 1) * total s v (n / p) := by
  have hdiv : total s v (n / p) = ∑ j ∈ Ioc 0 n with p ∣ j, onFactors s v j := by
    rw [← sum_multiples _ _ _ hp.pos]
    exact sum_congr rfl fun j _ => by simp [onFactors, select_mul hs hp hps]
  rw [hdiv, total, total, sum_filter, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hn : p ∉ select s j := fun h => hps (mem_filter.mp h).1
  by_cases hv : p ∣ j
  · have he : select (insert p s) j = insert p (select s j) := by
      simp [select, filter_insert, hv]
    rw [onFactors, he, prod_insert hn, if_pos hv, onFactors]
    ring
  · have he : select (insert p s) j = select s j := by simp [select, filter_insert, hv]
    simp only [onFactors, he, if_neg hv, mul_zero, add_zero]

theorem total_empty (v : ℕ → ℚ) (n : ℕ) : total ∅ v n = n := by
  simp [total, onFactors, select]

end PrimeAverage

namespace PrimeAverage
open Finset

theorem div_lower (n p : ℕ) (hp : 0 < p) : ((n / p : ℕ) : ℚ) ≤ (n : ℚ) / p := by
  rw [le_div_iff₀ (by exact_mod_cast hp : (0 : ℚ) < p)]
  exact_mod_cast Nat.div_mul_le_self n p

theorem div_upper (n p : ℕ) (hp : 0 < p) : (n : ℚ) / p < ((n / p : ℕ) : ℚ) + 1 := by
  rw [div_lt_iff₀ (by exact_mod_cast hp : (0 : ℚ) < p), mul_comm]
  exact_mod_cast Nat.lt_mul_div_succ n hp

theorem total_bound (s : Finset ℕ) (hs : odds s) (v : ℕ → ℚ)
    (hv : ∀ p : ℕ, 2 < p → 1 ≤ v p) (n : ℕ) :
    total s v n ≤ n * density s v := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp [density]
             exact (total_empty v n).le
  | @insert p s hps ih =>
    obtain ⟨h2, hp⟩ := hs p (mem_insert_self _ _)
    have h₀ := hs.erase_left
    have hd : 0 ≤ density s v := by
      apply Finset.prod_nonneg
      intro j hj
      have hw := sub_nonneg.mpr (hv j (h₀ j hj).1)
      positivity
    have h1 : 0 ≤ v p - 1 := sub_nonneg.mpr (hv p h2)
    have h' := (ih h₀ (n / p)).trans (mul_le_mul_of_nonneg_right (div_lower n p hp.pos) hd)
    rw [total_insert h₀ hp hps]
    refine (add_le_add (ih h₀ n) (mul_le_mul_of_nonneg_left h' h1)).trans ?_
    simp only [density, prod_insert hps]
    exact le_of_eq (by ring)

def factor (p : ℕ) : ℚ := (p : ℚ) / (p - 1 : ℚ)

theorem factor_ge_one {p : ℕ} (hp : 2 < p) : 1 ≤ factor p := by
  have hk : (2 : ℚ) < p := by exact_mod_cast hp
  rw [factor, le_div_iff₀ (by linarith : (0 : ℚ) < p - 1)]
  linarith

def weight (a : ℕ) : ℚ := onFactors (oddPrimes a) factor a

theorem one_le_weight (a : ℕ) : 1 ≤ weight a := by
  unfold weight onFactors
  apply Finset.one_le_prod
  intro p hp
  exact factor_ge_one (mem_oddPrimes.mp (mem_filter.mp hp).1).1

theorem weight_pos (a : ℕ) : 0 < weight a := lt_of_lt_of_le (by decide) (one_le_weight a)

theorem select_eq {a n : ℕ} (ha : 0 < a) (han : a ≤ n) :
    select (oddPrimes n) a = select (oddPrimes a) a := by
  ext p
  simp only [select, mem_filter, mem_oddPrimes]
  exact ⟨fun ⟨⟨h, _, j⟩, k⟩ => ⟨⟨h, Nat.le_of_dvd ha k, j⟩, k⟩,
    fun ⟨⟨h, i, j⟩, k⟩ => ⟨⟨h, i.trans han, j⟩, k⟩⟩

theorem weight_sum (n d : ℕ) :
    ∑ j ∈ Ioc 0 n, weight j ^ d ≤ n * density (oddPrimes n) (fun p => factor p ^ d) := by
  refine le_trans (le_of_eq ?_) (total_bound _ (odds_set n) _
    (fun p hp => one_le_pow₀ (factor_ge_one hp)) n)
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [weight, onFactors, select_eq (mem_Ioc.mp ha).1 (mem_Ioc.mp ha).2, Finset.prod_pow]

end PrimeAverage

namespace PrimeAverage
open Finset

def moment (n : ℕ) : ℚ := density (oddPrimes n) fun p => factor p ^ 12

set_option maxHeartbeats 1600000 in
theorem moment_start : moment 36 ≤ 1024 * (1 - 18 / 36) := by
  have he : oddPrimes 36 = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31} := by decide +kernel
  rw [moment, he]
  norm_num [density, factor, Finset.prod_insert]

theorem pow_factor_upper {p : ℕ} (hp : 36 < p) (i : ℕ) (hi : i ≤ 12) :
    factor p ^ i ≤ p / ((p : ℚ) - i) := by
  have hq : (36 : ℚ) < p := by exact_mod_cast hp
  induction i with
  | zero =>
    simp [div_self (by linarith : (p : ℚ) ≠ 0)]
  | succ i ih =>
    have hk : (i : ℚ) + 1 ≤ 12 := by exact_mod_cast hi
    have h₁ : 0 < (p : ℚ) - i := by linarith
    have h₂ : 0 < (p : ℚ) - (i + 1 : ℚ) := by linarith
    have h₃ : 0 < (p : ℚ) - 1 := by linarith
    rw [pow_succ, Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_right (ih (by omega)) (show 0 ≤ factor p from
      le_trans (by norm_num) (factor_ge_one (by omega)))).trans ?_
    rw [factor]
    field_simp
    nlinarith

theorem factor_upper {n : ℕ} (hn : 36 ≤ n) :
    1 + (factor (n + 1) ^ 12 - 1) / ((n : ℚ) + 1) ≤
      1 + 18 / ((n : ℚ) * (n + 1)) := by
  have hq : (36 : ℚ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℚ) := by linarith
  have hk : 0 < (n : ℚ) + 1 - 12 := by linarith
  apply add_le_add le_rfl
  have hu := pow_factor_upper (p := n + 1) (by omega) 12 le_rfl
  push_cast at hu
  refine (div_le_div_of_nonneg_right (sub_le_sub hu le_rfl) (by positivity)).trans ?_
  field_simp
  nlinarith
theorem moment_step {n : ℕ} (hn : 36 ≤ n) :
    moment (n + 1) ≤ moment n * (1 + 18 / ((n : ℚ) * (n + 1))) := by
  have hm : 0 ≤ moment n := by
    unfold moment density
    apply Finset.prod_nonneg
    intro p hp
    have ht : 0 ≤ factor p ^ 12 - 1 :=
      sub_nonneg.mpr (one_le_pow₀ (factor_ge_one (mem_oddPrimes.mp hp).1))
    positivity
  by_cases hp : (n + 1).Prime
  · have he : oddPrimes (n + 1) = insert (n+1) (oddPrimes n) := by
      ext j
      simp only [mem_oddPrimes, mem_insert]
      by_cases h : j = n + 1
      · subst j
        exact iff_of_true ⟨by omega, le_rfl, hp⟩ (Or.inl rfl)
      · rw [or_iff_right h]
        exact and_congr_right fun _ => and_congr_left fun _ => by omega
    have hr : n + 1 ∉ oddPrimes n := fun h => by
      have := (mem_oddPrimes.mp h).2.1
      omega
    have hh := mul_le_mul_of_nonneg_left (factor_upper hn) hm
    simpa only [moment, density, he, prod_insert hr, Nat.cast_add, Nat.cast_one,
      mul_comm] using hh
  · have he : oddPrimes (n + 1) = oddPrimes n := by
      ext j
      simp only [mem_oddPrimes]
      by_cases h : j = n + 1
      · subst j
        simp [hp]
      · exact and_congr_right fun _ => and_congr_left fun _ => by omega
    have ht : moment (n+1) = moment n := by rw [moment, he, moment]
    rw [ht]
    exact le_mul_of_one_le_right hm (by simp only [le_add_iff_nonneg_right]; positivity)

theorem moment_cap (n : ℕ) (hn : 36 ≤ n) :
    moment n ≤ 1024 * (1 - 18 / n) := by
  induction n, hn using Nat.le_induction with
  | base => exact moment_start
  | succ n hn ih =>
    have hq : (36 : ℚ) ≤ n := by exact_mod_cast hn
    have h₀ : (0 : ℚ) < n := by linarith
    refine (moment_step hn).trans ((mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_)
    push_cast
    field_simp
    nlinarith

theorem weight_twelfth (n : ℕ) (hn : 36 ≤ n) :
    ∑ j ∈ Ioc 0 n, weight j ^ 12 ≤ 1024 * n := by
  have hm := moment_cap n hn
  have hk : moment n ≤ 1024 := by
    have : 0 ≤ (18 : ℚ) / n := by positivity
    linarith
  exact (weight_sum n 12).trans ((mul_le_mul_of_nonneg_left hk (by positivity)).trans
    (le_of_eq (mul_comm _ _)))

end PrimeAverage

namespace PrimeAverage
open Finset

def proportion (s : Finset ℕ) : ℚ := density s fun _ => 0

theorem prop_mul_factor (s : Finset ℕ) (hs : odds s) :
    proportion s * (∏ p ∈ s, factor p) = 1 := by
  unfold proportion density
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro p hp
  have ht : (2 : ℚ) < p := by exact_mod_cast (hs p hp).1
  have hn : (0 : ℚ) < p := by linarith
  have hs' : 0 < (p : ℚ) - 1 := by linarith
  rw [factor]
  field_simp
  ring

theorem proportion_bounds {s : Finset ℕ} (hs : odds s) :
    0 ≤ proportion s ∧ proportion s ≤ 1 := by
  have h : 1 ≤ ∏ p ∈ s, factor p :=
    Finset.one_le_prod fun p hp => factor_ge_one (hs p hp).1
  have h' : 0 < ∏ p ∈ s, factor p := lt_of_lt_of_le (by norm_num) h
  constructor
  · exact nonneg_of_mul_nonneg_left (show 0 ≤ proportion s * (∏ p ∈ s, factor p) by
      rw [prop_mul_factor s hs]; norm_num) h'
  · apply le_of_mul_le_mul_right _ h'
    rwa [one_mul, prop_mul_factor s hs]

theorem total_error (s : Finset ℕ) (hs : odds s) (n : ℕ) :
    let err := total s (fun _ => 0) n - n * proportion s
    1 - 2 ^ s.card ≤ err ∧ err ≤ 2 ^ s.card - 1 := by
  dsimp only
  induction s using Finset.induction_on generalizing n with
  | empty => simp [total_empty, proportion, density]
  | @insert p s hps ih =>
    have hp := (hs p (mem_insert_self p s)).2
    have hx := hs.erase_left
    obtain ⟨h₁, h₂⟩ := ih hx n
    obtain ⟨h₃, h₄⟩ := ih hx (n / p)
    obtain ⟨h₅, h₆⟩ := proportion_bounds hx
    have h₇ := mul_le_mul_of_nonneg_right (div_lower n p hp.pos) h₅
    have h₈ := mul_le_mul_of_nonneg_right (div_upper n p hp.pos).le h₅
    have hi : proportion (insert p s) = (1 - 1 / p : ℚ) * proportion s := by
      rw [proportion, density, prod_insert hps, proportion, density]
      ring
    rw [total_insert hx hp hps, hi, Finset.card_insert_of_notMem hps, pow_succ]
    simp only [div_eq_mul_inv] at h₇ h₈ ⊢
    constructor <;> linarith only [h₁, h₂, h₃, h₄, h₆, h₇, h₈]

theorem total_zero (s : Finset ℕ) (n : ℕ) :
    total s (fun _ => 0) n = ((Ioc 0 n).filter (fun j => select s j = ∅)).card := by
  rw [total, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases h : select s j = ∅
  · simp [onFactors, h]
  · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr h
    rw [if_neg h, onFactors]
    exact Finset.prod_eq_zero hp rfl

end PrimeAverage

namespace PrimeAverage
open Finset

def factors (a : ℕ) := select (oddPrimes a) a

theorem odds_factors (a : ℕ) : odds (factors a) :=
  fun j hj => odds_set a j (mem_filter.mp hj).1

theorem card_pow_bound (s : Finset ℕ) (hs : odds s)
    (a : ℕ) (ha : 0 < a) (hd : ∀ p ∈ s, p ∣ a) :
    (2 ^ s.card) ^ 2 ≤ (if 3 ∈ s then 2 else 1) * a := by
  induction s using Finset.induction_on generalizing a with
  | empty => simpa using (show 1 ≤ a from ha)
  | @insert p s hps ih =>
    obtain ⟨hp, hpr⟩ := hs p (mem_insert_self _ _)
    obtain ⟨j, rfl⟩ := hd p (mem_insert_self _ _)
    have hi := ih hs.erase_left j (Nat.pos_of_mul_pos_left ha) (by
      intro i hi
      have hp' := (hs.erase_left i hi).2
      exact (hp'.dvd_mul.mp (hd i (mem_insert_of_mem hi))).resolve_left fun h =>
        hps (((Nat.dvd_prime hpr).mp h).resolve_left hp'.ne_one ▸ hi))
    rw [card_insert_of_notMem hps, pow_succ (2 : ℕ) s.card, mul_pow]
    by_cases h3 : p = 3
    · subst p
      rw [if_neg hps] at hi
      rw [if_pos (mem_insert_self _ _)]
      omega
    · have hh : 4 * j ≤ p * j := Nat.mul_le_mul_right _ (by omega)
      simp only [mem_insert, Ne.symm h3, false_or]
      split_ifs at hi ⊢ <;> omega

def error (a : ℕ) : ℕ := 2 ^ (factors a).card

theorem error_bound {a : ℕ} (ha : 0 < a) : error a ^ 2 ≤ 2 * a := by
  refine (card_pow_bound (factors a) (odds_factors a) a ha
    (fun _ h => (mem_filter.mp h).2)).trans ?_
  split <;> omega

def allowed (a n : ℕ) : Finset ℕ := (Ioc 0 n).filter (fun j => select (factors a) j = ∅)

theorem allowed_bounds (a n : ℕ) :
    (n : ℚ) / weight a - error a ≤ (allowed a n).card ∧
      ((allowed a n).card : ℚ) ≤ (n : ℚ) / weight a + error a := by
  have hd : proportion (factors a) = 1 / weight a := by
    rw [eq_div_iff (weight_pos a).ne']
    exact prop_mul_factor (factors a) (odds_factors a)
  have hh := total_error (factors a) (odds_factors a) n
  dsimp only at hh
  rw [hd, total_zero, ← allowed, ← mul_div_assoc, mul_one] at hh
  simp only [error, Nat.cast_pow, Nat.cast_ofNat]
  constructor <;> linarith

end PrimeAverage

namespace PrimeAverage
open Finset

/-- Consult only candidates of parity opposite to a. -/
def candidates (a t : ℕ) : Finset ℕ := (allowed a t).filter fun j => j % 2 ≠ a % 2

theorem candidate_properties {a t j : ℕ} (ha : 0 < a) (hj : j ∈ candidates a t) :
    0 < j ∧ j ≤ t ∧ j % 2 ≠ a % 2 ∧ Nat.Coprime j a := by
  simp only [candidates, allowed, mem_filter, mem_Ioc] at hj
  rcases hj with ⟨⟨⟨hj, ht⟩, hs⟩, hpar⟩
  refine ⟨hj, ht, hpar, Nat.coprime_of_dvd' ?_⟩
  intro p hp hpj hpa
  have he : 2 < p := by
    have := hp.two_le
    by_contra! h
    obtain rfl : p = 2 := by omega
    omega
  have hf : p ∈ factors a :=
    mem_filter.mpr ⟨mem_oddPrimes.mpr ⟨he, Nat.le_of_dvd ha hpa, hp⟩, hpa⟩
  have hv : p ∈ select (factors a) j := mem_filter.mpr ⟨hf, hpj⟩
  simp [hs] at hv

theorem allowed_two (a t : ℕ) :
    (allowed a (t / 2)).card = ((allowed a t).filter (fun j => j % 2 = 0)).card := by
  have h2 : 2 ∉ factors a := fun h => lt_irrefl _ ((odds_factors a) 2 h).1
  have he := select_mul (odds_factors a) Nat.prime_two h2
  refine card_bij (fun j _ => j * 2) ?_ ?_ ?_
  · intro j hj
    simp only [allowed, mem_filter, mem_Ioc, he] at hj ⊢
    exact ⟨⟨by omega, hj.2⟩, by omega⟩
  · intro i _ j _ h
    omega
  · intro j hj
    simp only [allowed, mem_filter, mem_Ioc] at hj
    have hk : j / 2 * 2 = j := by omega
    refine ⟨j / 2, ?_, hk⟩
    rw [allowed, mem_filter, mem_Ioc, ← he, hk]
    exact ⟨by omega, hj.1.2⟩

theorem candidates_lower (a t : ℕ) :
    (t : ℚ) / (2 * weight a) ≤ (candidates a t).card + 2 * (error a : ℚ) + 1 := by
  have hg := weight_pos a
  have hs := one_le_weight a
  obtain ⟨hL, hU⟩ := allowed_bounds a (t / 2)
  have ht := (allowed_bounds a t).1
  have h₁ := div_le_div_of_nonneg_right (div_lower t 2 (by decide)) hg.le
  have h₂ := div_le_div_of_nonneg_right (div_upper t 2 (by decide)).le hg.le
  have hi : 1 / weight a ≤ 1 := (div_le_iff₀ hg).mpr (by simpa using hs)
  push_cast at h₁ h₂
  rw [← div_div]
  by_cases ho : a % 2 = 0
  · have hc : (candidates a t).card + (allowed a (t / 2)).card = (allowed a t).card := by
      rw [allowed_two, add_comm, candidates, ho]
      exact card_filter_add_card_filter_not _
    have hk : ((candidates a t).card : ℚ) + (allowed a (t / 2)).card = (allowed a t).card :=
      by exact_mod_cast hc
    simp only [div_eq_mul_inv] at ht h₁ hU ⊢
    linarith
  · have hc : candidates a t = (allowed a t).filter (fun j => j % 2 = 0) := by
      ext j
      simp only [candidates, mem_filter]
      exact and_congr_right fun _ => by omega
    rw [hc, ← allowed_two]
    rw [add_div] at h₂
    have : (0 : ℚ) ≤ error a := by positivity
    linarith

end PrimeAverage

/- Signed propagation on concentric rings and the quarter-density inequality. -/

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

/-- A quarter turn about the centre of the spiral, repeated `d` times. -/
def turn (d : ℕ) (x y : ℤ) : ℤ × ℤ :=
  match d % 4 with
  | 0 => (x, y)
  | 1 => (y, -x - 1)
  | 2 => (-x - 1, -y - 1)
  | _ => (-y - 1, x)

theorem turn_mod (d : ℕ) (x y : ℤ) : turn (d % 4) x y = turn d x y := by
  simp only [turn, Nat.mod_mod]

theorem root_index {r i : ℕ} (hi : i ≤ 2 * r) : Nat.sqrt (r ^ 2 + i) = r := by
  apply Nat.le_antisymm
  · exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by nlinarith))
  · exact Nat.le_of_not_gt fun h => by have := Nat.sqrt_lt.mp h; nlinarith

theorem base_formula (r : ℕ) :
    ∀ i ≤ 2 * r, basePosition (r ^ 2 + i) = turn r ((i : ℤ) - r) r := by
  induction r with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst i
    norm_num [basePosition, turn]
  | succ r ih =>
    intro i
    induction i with
    | zero =>
      intro _
      rw [Nat.add_zero, show (r+1)^2 = r^2 + 2*r + 1 by ring, basePosition,
        ih (2*r) le_rfl, root_index le_rfl]
      simp only [turn]
      rw [Nat.add_mod r 1 4]
      push_cast
      have hh := Nat.mod_lt r (by decide : 0 < 4)
      interval_cases h : r % 4 <;> norm_num [Prod.mk.injEq] <;> omega
    | succ i hi =>
      intro h
      rw [← Nat.add_assoc, basePosition, hi (by omega), root_index (by omega)]
      simp only [turn]
      push_cast
      have hh := Nat.mod_lt (r+1) (by decide : 0 < 4)
      interval_cases k : (r+1) % 4 <;> norm_num [Prod.mk.injEq] <;> omega

/-- Physical side `d`, in ring `r`, at distance `i` from its first cell. -/
def atCell (r d i : ℕ) := 4 * (r ^ 2 + i) + (d + 3*r) % 4

theorem cell_div (r d i : ℕ) : atCell r d i / 4 = r ^ 2 + i := by
  unfold atCell
  omega

theorem cell_mod (r d i : ℕ) : atCell r d i % 4 = (d + 3*r) % 4 := by
  unfold atCell
  omega

theorem cell_pos (r d i : ℕ) (hi : i ≤ 2*r) :
    position (atCell r d i) = turn d ((i : ℤ) - r) r := by
  unfold position
  rw [cell_div, cell_mod, base_formula _ _ hi]
  conv => rhs; rw [← turn_mod]
  rw [← turn_mod r, show d % 4 = ((d+3*r)%4 + r%4)%4 by omega]
  have h := Nat.mod_lt r (by decide : 0 < 4)
  have k := Nat.mod_lt (d+3*r) (by decide : 0 < 4)
  interval_cases b : (d+3*r)%4 <;> interval_cases a : r%4 <;> norm_num [turn]

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

theorem cell_cover (n : ℕ) :
    ∃ (r d i : ℕ), d < 4 ∧ i ≤ 2*r ∧ n = atCell r d i := by
  let r := Nat.sqrt (n/4)
  have h₁ : r^2 ≤ n/4 := by simpa [r, pow_two] using Nat.sqrt_le (n/4)
  have h₂ : n / 4 < (r+1)^2 := by simpa [r, pow_two] using Nat.lt_succ_sqrt (n/4)
  rw [show (r+1)^2 = r^2 + 2*r + 1 by ring] at h₂
  refine ⟨r, (n+r)%4, n/4-r^2, ?_, ?_, ?_⟩
  · omega
  · omega
  · unfold atCell
    omega

theorem cell_uniq {r d i s e j : ℕ} (hd : d < 4) (hi : i ≤ 2*r)
    (he : e < 4) (hj : j ≤ 2*s)
    (eq : atCell r d i = atCell s e j) : r = s ∧ d = e ∧ i = j := by
  have h := congrArg (fun x => Nat.sqrt (x/4)) eq
  rw [cell_div, cell_div, root_index hi, root_index hj] at h
  subst s
  unfold atCell at eq
  omega

theorem cell_left {r d i j : ℕ} (h : i < j) :
    atCell r d i < atCell r d j := by
  unfold atCell
  omega

theorem cell_prior {r d i s e j : ℕ} (hi : i ≤ 2*r) (h : r < s) :
    atCell r d i < atCell s e j := by
  have h2 : r^2+2*r<s^2 := by nlinarith
  unfold atCell
  omega

theorem cell_lo (r d i : ℕ) : 4*r^2 ≤ atCell r d i := by
  unfold atCell
  omega

theorem cell_hi {r d i : ℕ} (hi : i ≤ 2*r) : atCell r d i < 4*(r+1)^2 := by
  rw [show (r+1)^2 = r^2 + 2*r + 1 by ring]
  unfold atCell
  omega

theorem cell_prev (r d i : ℕ) :
    atCell (r+1) d (i+1) = atCell (r+1) d i + 4 := by
  unfold atCell
  omega

theorem cell_first (r d : ℕ) :
    atCell (r+1) d 0 = atCell r ((d+3)%4) (2*r) + 4 := by
  unfold atCell
  rw [show (r+1)^2 = r^2 + 2*r + 1 by ring]
  omega

def parent (j n : ℕ) : Prop := j < n ∧ Adjacent (position j) (position n)

theorem adjacent_test (x y : ℤ × ℤ) :
    Adjacent x y ↔
      (x.1 = y.1 ∧ (x.2 = y.2 + 1 ∨ x.2 + 1 = y.2)) ∨
      (x.2 = y.2 ∧ (x.1 = y.1 + 1 ∨ x.1 + 1 = y.1)) := by
  unfold Adjacent
  omega

theorem adjacent_turn (d : ℕ) (x y u v : ℤ) :
    Adjacent (turn d x y) (turn d u v) ↔ Adjacent (x,y) (u,v) := by
  rw [adjacent_test, adjacent_test]
  have h := Nat.mod_lt d (by decide : 0 < 4)
  unfold turn
  interval_cases k : d%4 <;> simp only <;> omega

theorem adj_base (d : ℕ) (x y u v : ℤ) :
    turn d x y = turn d u v ↔ x = u ∧ y = v := by
  have h := Nat.mod_lt d (by decide : 0 < 4)
  unfold turn
  interval_cases k : d%4 <;> simp only [Prod.mk.injEq] <;> omega

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

set_option maxHeartbeats 1200000 in
theorem turn_unique {r s d e i j : ℕ} (hd : d < 4) (he : e < 4)
    (hi : i ≤ 2*r) (hj : j ≤ 2*s)
    (h : turn e ((j : ℤ) - s) s = turn d ((i : ℤ) - r) r) :
    r = s ∧ d = e ∧ i = j := by
  interval_cases d <;> interval_cases e <;> norm_num [turn,Prod.mk.injEq] at h ⊢ <;> omega

theorem position_injective : Function.Injective position := by
  intro n m h
  obtain ⟨r,d,i,hd,hi,rfl⟩ := cell_cover m
  obtain ⟨s,e,j,he,hj,rfl⟩ := cell_cover n
  rw [cell_pos _ _ _ hi, cell_pos _ _ _ hj] at h
  obtain ⟨rfl,rfl,rfl⟩ := turn_unique hd he hi hj h
  rfl

set_option maxHeartbeats 2200000 in
theorem turn_near {r s d e i j : ℕ} (hd : d < 4) (he : e < 4)
    (hr : 0 < r) (hi : i ≤ 2*r) (hj : j ≤ 2*s)
    (hs : s ≤ r) (hij : s = r → j ≤ i)
    (h : Adjacent (turn e ((j : ℤ) - s) s) (turn d ((i : ℤ) - r) r)) :
    (s = r ∧ e = d ∧ j + 1 = i) ∨
    (s + 1 = r ∧ e = d ∧ j + 1 = i) ∨
    (s + 1 = r ∧ e = (d+3)%4 ∧ j = 2*s ∧ i = 0) ∨
    (s = r ∧ e = (d+1)%4 ∧ j = 0 ∧ i = 2*r) := by
  rw [adjacent_test] at h
  interval_cases d <;> interval_cases e <;> norm_num [turn] at h ⊢ <;> omega

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

theorem parent_step (r d i : ℕ) (hi : i < 2*r) :
    parent (atCell r d i) (atCell r d (i+1)) := by
  refine ⟨cell_left (by omega), ?_⟩
  rw [cell_pos _ _ _ hi.le, cell_pos _ _ _ (by omega), adjacent_turn, adjacent_test]
  push_cast
  norm_num
  omega

theorem parent_inside (r d i : ℕ) (hi : i ≤ 2*r) :
    parent (atCell r d i) (atCell (r+1) d (i+1)) := by
  refine ⟨cell_prior hi (by omega), ?_⟩
  rw [cell_pos _ _ _ hi, cell_pos _ _ _ (by omega), adjacent_turn, adjacent_test]
  push_cast
  norm_num

theorem parent_first (r d : ℕ) (hd : d < 4) :
    parent (atCell r ((d+3)%4) (2*r)) (atCell (r+1) d 0) := by
  refine ⟨cell_prior le_rfl (by omega), ?_⟩
  rw [cell_pos _ _ _ le_rfl, cell_pos _ _ _ (by omega), adjacent_test]
  interval_cases d <;> norm_num [turn] <;> omega

theorem parent_last (r d : ℕ) (hd : d < 4) :
    parent (atCell (r+1) ((d+1)%4) 0) (atCell (r+1) d (2*(r+1))) := by
  constructor
  · unfold atCell
    omega
  · rw [cell_pos _ _ _ (by omega), cell_pos _ _ _ le_rfl, adjacent_test]
    interval_cases d <;> norm_num [turn] <;> omega

theorem parent_cases {r d i n : ℕ} (hd : d < 4) (hi : i ≤ 2*(r+1))
    (h : parent n (atCell (r+1) d i)) :
    (∃ j, i = j + 1 ∧ n = atCell (r+1) d j) ∨
    (∃ j ≤ 2*r, i = j + 1 ∧ n = atCell r d j) ∨
    (i = 0 ∧ n = atCell r ((d+3)%4) (2*r)) ∨
    (i = 2*(r+1) ∧ n = atCell (r+1) ((d+1)%4) 0) := by
  obtain ⟨s,e,j,he,hj,rfl⟩ := cell_cover n
  obtain ⟨lt,adj⟩ := h
  have hs : s ≤ r+1 := le_of_not_gt fun h => (cell_prior hi h).not_ge lt.le
  have hij : s = r+1 → j ≤ i := by
    rintro rfl
    unfold atCell at lt
    omega
  rw [cell_pos _ _ _ hj, cell_pos _ _ _ hi] at adj
  rcases turn_near hd he (by omega) hi hj hs hij adj with
    ⟨rfl,rfl,h⟩|⟨h,rfl,k⟩|⟨h,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact .inl ⟨j,h.symm,rfl⟩
  · have : s = r := by omega
    subst s
    exact .inr (.inl ⟨j,hj,k.symm,rfl⟩)
  · have : s = r := by omega
    subst s
    exact .inr (.inr (.inl ⟨rfl,rfl⟩))
  · exact .inr (.inr (.inr ⟨rfl,rfl⟩))

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable def earlier (n : ℕ) : Finset ℕ := by
  classical
  exact (range n).filter (fun j => 4 ≤ n ∧ Adjacent (position j) (position n))

theorem mem_earlier {j n : ℕ} : j ∈ earlier n ↔ 4 ≤ n ∧ parent j n := by
  classical
  simp only [earlier, mem_filter, mem_range, parent]
  tauto

theorem before {j n : ℕ} (h : j ∈ earlier n) : j < n := (mem_earlier.mp h).2.1

theorem earlier_small (n : ℕ) : (earlier n).card ≤ 2 := by
  obtain ⟨r,d,i,hd,hi,rfl⟩ := cell_cover n
  cases r with
  | zero =>
    have he : earlier (atCell 0 d i) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j h
      have h' := (mem_earlier.mp h).1
      have := cell_hi (d := d) hi
      norm_num at this
      omega
    rw [he]
    simp
  | succ r =>
    let f := if i = 0 then atCell r ((d+3)%4) (2*r) else atCell (r+1) d (i-1)
    let g := if i = 2*(r+1) then atCell (r+1) ((d+1)%4) 0 else atCell r d (i-1)
    have sub : earlier (atCell (r+1) d i) ⊆ {f,g} := by
      intro j hj
      rw [mem_insert, mem_singleton]
      rcases parent_cases hd hi (mem_earlier.mp hj).2 with
        ⟨a,rfl,rfl⟩|⟨a,ha,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · left
        simp [f]
      · right
        simp [g, show a+1 ≠ 2*(r+1) by omega]
      · left
        simp [f]
      · right
        simp [g]
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

noncomputable def afterIn (S : Finset ℕ) (j : ℕ) : Finset ℕ := S.filter fun n => j ∈ earlier n

theorem after_small (S : Finset ℕ) (j : ℕ) : (afterIn S j).card ≤ 4 := by
  let x := (position j).1
  let y := (position j).2
  let V : Finset (ℤ × ℤ) := {(x-1,y), (x+1,y), (x,y-1), (x,y+1)}
  have sub : (afterIn S j).image position ⊆ V := by
    intro p hp
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
    have h := (mem_earlier.mp (mem_filter.mp hn).2).2.2
    rw [adjacent_test] at h
    change position n ∈ V
    simp only [V, mem_insert, mem_singleton, Prod.ext_iff, x, y]
    omega
  rw [← card_image_of_injective _ position_injective]
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))))))

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

theorem after_sum {M : Type*} [AddCommMonoid M] {N : ℕ} {S : Finset ℕ}
    (hs : S ⊆ range N) (f : ℕ → M) :
    ∑ n ∈ S, ∑ j ∈ earlier n, f j =
      ∑ j ∈ range N, (afterIn S j).card • f j := by
  calc
    _ = ∑ n ∈ S, ∑ j ∈ range N, if j ∈ earlier n then f j else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [← sum_filter]
      have eq : (range N).filter (· ∈ earlier n) = earlier n := by
        ext j
        rw [mem_filter, mem_range]
        exact and_iff_right_of_imp fun h => lt_trans (before h) (mem_range.mp (hs hn))
      rw [eq]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter, sum_const]
      rfl

def ringSum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (r : ℕ) :=
  ∑ d ∈ range 4, ∑ i ∈ range (2*r+1), f (atCell r d i)

theorem ring_iff {n r : ℕ} (h : n ∈ Ico (4*r^2) (4*(r+1)^2)) :
    ∃ d < 4, ∃ i ≤ 2*r, n = atCell r d i := by
  obtain ⟨s,d,i,hd,hi,rfl⟩ := cell_cover n
  obtain ⟨h1,h2⟩ := mem_Ico.mp h
  have hr : s = r := by
    rcases lt_trichotomy s r with h|h|h
    · have := cell_hi (d := d) hi
      have hk : (s+1)^2 ≤ r^2 := Nat.pow_le_pow_left h 2
      omega
    · exact h
    · have := cell_lo s d i
      have hk : (r+1)^2 ≤ s^2 := Nat.pow_le_pow_left h 2
      omega
  subst s
  exact ⟨d,hd,i,hi,rfl⟩

theorem ring_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (r : ℕ) :
    ∑ n ∈ range (4*(r+1)^2), f n = ∑ n ∈ range (4*r^2), f n + ringSum f r := by
  rw [← sum_range_add_sum_Ico f (show 4*r^2 ≤ 4*(r+1)^2 by gcongr; omega)]
  congr 1
  symm
  unfold ringSum
  rw [← sum_product']
  refine sum_bij (fun t _ => atCell r t.1 t.2) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨d,i⟩ h
    simp only [mem_product,mem_range] at h
    exact mem_Ico.mpr ⟨cell_lo _ _ _,cell_hi (Nat.le_of_lt_succ h.2)⟩
  · rintro ⟨d,i⟩ h ⟨e,j⟩ k eq
    simp only [mem_product,mem_range] at h k
    obtain ⟨_,rfl,rfl⟩ := cell_uniq h.1 (Nat.le_of_lt_succ h.2) k.1 (Nat.le_of_lt_succ k.2) eq
    rfl
  · intro n hn
    obtain ⟨d,hd,i,hi,rfl⟩ := ring_iff hn
    exact ⟨(d,i),by simp [hd,hi],rfl⟩

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

/-- Far enough out every cell sees a marked parent.
The two marks cannot repeat on an edge. -/
structure Marking (A B : ℕ → Prop) (T : ℕ) : Prop where
  disj : ∀ n, A n → ¬ B n
  sepA : ∀ {j n}, parent j n → 4 ≤ n → A j → ¬ A n
  sepB : ∀ {j n}, parent j n → 4 ≤ n → B j → ¬ B n
  showUp : ∀ n, T ≤ n → ∃ j, parent j n ∧ (A j ∨ B j)

variable {A B : ℕ → Prop} {T : ℕ}

theorem Marking.swap (h : Marking A B T) : Marking B A T where
  disj n b a := h.disj n a b
  sepA := h.sepB
  sepB := h.sepA
  showUp n hn := by
    obtain ⟨j,hj,k⟩ := h.showUp n hn
    exact ⟨j,hj,k.symm⟩

def checker (n : ℕ) := decide (((position n).1 + (position n).2) % 2 = 0)

theorem checker_flip {j n : ℕ} (h : parent j n) : checker j ≠ checker n := by
  have h' := (adjacent_test _ _).mp h.2
  simp [checker]
  omega

def ink (A B : ℕ → Prop) (n : ℕ) : Bool :=
  if A n then checker n
  else if B n then !(checker n)
  else if _ : 4 ≤ n then ink A B (n-4) else false
termination_by n

theorem ink_a {n : ℕ} (a : A n) : ink A B n = checker n := by
  rw [ink, if_pos a]

theorem Marking.ink_b (H : Marking A B T) {n : ℕ} (b : B n) :
    ink A B n = !(checker n) := by
  rw [ink, if_neg (fun a => H.disj n a b), if_pos b]

theorem ink_void {n : ℕ} (hn : 4 ≤ n) (h : ¬ (A n ∨ B n)) :
    ink A B n = ink A B (n-4) := by
  rw [ink, if_neg (fun a => h (.inl a)), if_neg (fun b => h (.inr b)), dif_pos hn]

theorem Marking.edge (H : Marking A B T) {j n : ℕ} (hp : parent j n)
    (hn : 4 ≤ n) (a : A j ∨ B j) (b : A n ∨ B n) : ink A B j = ink A B n := by
  have e := checker_flip hp
  rcases a with aj|bj <;> rcases b with an|bn
  · exact (H.sepA hp hn aj an).elim
  · rw [ink_a aj, H.ink_b bn]
    cases x : checker j <;> cases y : checker n <;> simp [x,y] at e ⊢
  · rw [H.ink_b bj, ink_a an]
    cases x : checker j <;> cases y : checker n <;> simp [x,y] at e ⊢
  · exact (H.sepB hp hn bj bn).elim

theorem cell_seed (r d i : ℕ) : 4 ≤ atCell (r+1) d i := by
  apply le_trans _ (cell_lo _ _ _)
  simpa using Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (show 1 ≤ r+1 by omega) 2)

theorem cell_late {r : ℕ} (ht : T ≤ r) (d i : ℕ) : T ≤ atCell (r+1) d i :=
  ht.trans (le_trans (by nlinarith : r ≤ 4*(r+1)^2) (cell_lo _ _ _))

theorem Marking.start (H : Marking A B T) {r d : ℕ} (ht : T ≤ r) (hd : d < 4) :
    ink A B (atCell (r+1) d 0) = ink A B (atCell r ((d+3)%4) (2*r)) := by
  have hs := cell_seed r d 0
  by_cases h : A (atCell (r+1) d 0) ∨ B (atCell (r+1) d 0)
  · obtain ⟨j,hj,m⟩ := H.showUp _ (cell_late ht d 0)
    have k : j = atCell r ((d+3)%4) (2*r) := by
      rcases parent_cases hd (by omega) hj with
        ⟨i,hi,_⟩|⟨i,_,hi,_⟩|⟨_,hj⟩|⟨hi,_⟩ <;> first | exact hj | omega
    subst j
    exact (H.edge hj hs m h).symm
  rw [ink_void hs h, cell_first, Nat.add_sub_cancel]

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

def stripe (s : ℕ → Bool) (r d i : ℕ) := s (atCell r d i)

variable {A B : ℕ → Prop} {T : ℕ}

theorem Marking.next_start (H : Marking A B T) {r d : ℕ} (ht : T ≤ r) (hd : d < 4) :
    stripe (ink A B) (r+1) ((d+1)%4) 0 = stripe (ink A B) r d (2*r) := by
  unfold stripe
  rw [H.start ht (by omega), show ((d+1)%4+3)%4 = d by omega]

theorem Marking.carry (H : Marking A B T) {r d i : ℕ}
    (ht : T ≤ r) (hd : d < 4) (hi : i < 2*(r+1)) :
    stripe (ink A B) (r+1) d (i+1) = stripe (ink A B) (r+1) d i ∨
    stripe (ink A B) (r+1) d (i+1) = stripe (ink A B) r d (min i (2*r)) := by
  have hs := cell_seed r d (i+1)
  by_cases h : A (atCell (r+1) d (i+1)) ∨ B (atCell (r+1) d (i+1))
  · obtain ⟨j,hj,m⟩ := H.showUp _ (cell_late ht d (i+1))
    have eq := (H.edge hj hs m h).symm
    rcases parent_cases hd hi hj with ⟨k,hk,rfl⟩|⟨k,hki,hk,rfl⟩|⟨hh,_⟩|⟨hh,rfl⟩
    · have : k = i := by omega
      subst k
      exact .inl eq
    · have : k = i := by omega
      subst k
      rw [min_eq_left hki]
      exact .inr eq
    · omega
    · right
      rw [min_eq_right (by omega : 2*r ≤ i), ← H.next_start ht hd]
      exact eq
  left
  unfold stripe
  rw [ink_void hs h, cell_prev, Nat.add_sub_cancel]

def jump (a b : Bool) : ℝ := if a = b then 0 else 1

theorem jump_nn (a b : Bool) : 0 ≤ jump a b := by unfold jump; split <;> norm_num

theorem jump_le (a b : Bool) : jump a b ≤ 1 := by unfold jump; split <;> norm_num

theorem jump_step {a b x y : Bool} (h : b = a ∨ b = y) :
    jump a b + jump b y ≤ jump a x + jump x y := by
  have k : jump a y ≤ jump a x + jump x y := by
    cases a <;> cases x <;> cases y <;> norm_num [jump]
  rcases h with rfl|rfl <;> simpa [jump] using k

def changes (f : ℕ → Bool) (n : ℕ) : ℝ := ∑ i ∈ range n, jump (f i) (f (i+1))

theorem changes_nn (f : ℕ → Bool) (n : ℕ) : 0 ≤ changes f n :=
  sum_nonneg fun _ _ => jump_nn _ _

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

theorem sweep (f g : ℕ → Bool) (n : ℕ) (start : Bool)
    (h : ∀ i < n+2, f (i+1) = f i ∨ f (i+1) = g (min i n)) (h0 : f 0 = start) :
    changes f (n+2) + jump (f (n+2)) (g n) ≤ jump start (g 0) + changes g n := by
  have step : ∀ k ≤ n, changes f (k+1) + jump (f (k+1)) (g k) ≤
      jump start (g 0) + changes g k := by
    intro k
    induction k with
    | zero =>
      intro _
      have p := h 0 (by omega)
      rw [min_eq_left (Nat.zero_le _)] at p
      have m := jump_step (x := f 0) p
      subst start
      simpa [changes,jump] using m
    | succ k ih =>
      intro hk
      have p := h (k+1) (by omega)
      rw [min_eq_left hk] at p
      have m := jump_step (x := g k) p
      specialize ih (by omega)
      unfold changes at ih ⊢
      rw [sum_range_succ, sum_range_succ (f := fun i => jump (g i) (g (i+1)))]
      linarith
  have p := h (n+1) (by omega)
  rw [min_eq_right (by omega : n ≤ n+1)] at p
  have m := jump_step (x := g n) p
  have h1 := step n le_rfl
  have zero : jump (g n) (g n) = 0 := by simp [jump]
  unfold changes at h1 ⊢
  rw [sum_range_succ]
  linarith

def distSide (s : ℕ → Bool) (r d : ℕ) : ℝ :=
  changes (stripe s r d) (2*r) + jump (stripe s r d (2*r)) (stripe s r ((d+1)%4) 0)

def distRing (s : ℕ → Bool) (r : ℕ) : ℝ :=
  ∑ d ∈ range 4, distSide s r d

theorem distSide_nn (s : ℕ → Bool) (r d : ℕ) : 0 ≤ distSide s r d :=
  add_nonneg (changes_nn _ _) (jump_nn _ _)

theorem distRing_nn (s : ℕ → Bool) (r : ℕ) : 0 ≤ distRing s r :=
  sum_nonneg fun _ _ => distSide_nn _ _ _

theorem changes_le_distRing (s : ℕ → Bool) (r d : ℕ) (hd : d < 4) :
    changes (stripe s r d) (2*r) ≤ distRing s r :=
  (le_add_of_nonneg_right (jump_nn _ _)).trans
    (single_le_sum (f := distSide s r) (fun _ _ => distSide_nn _ _ _) (mem_range.mpr hd))

theorem Marking.dist_le {A B : ℕ → Prop} {T r : ℕ} (H : Marking A B T) (ht : T ≤ r) :
    distRing (ink A B) (r+1) ≤ distRing (ink A B) r := by
  let s := ink A B
  have part : ∀ d < 4, distSide s (r+1) d ≤
      jump (stripe s r ((d+3)%4) (2*r)) (stripe s r d 0) + changes (stripe s r d) (2*r) := by
    intro d hd
    unfold distSide
    rw [show stripe s (r+1) ((d+1)%4) 0 = _ from H.next_start ht hd,
      show 2*(r+1) = 2*r+2 by omega]
    exact sweep _ _ _ _ (fun _ h => H.carry ht hd (by omega)) (H.start ht hd)
  change distRing s (r+1) ≤ distRing s r
  have h0 := part 0 (by decide)
  have h1 := part 1 (by decide)
  have h2 := part 2 (by decide)
  have h3 := part 3 (by decide)
  norm_num [distRing,distSide,sum_range_succ] at h0 h1 h2 h3 ⊢
  linarith only [h0,h1,h2,h3]

theorem Marking.dist_bound {A B : ℕ → Prop} {T r : ℕ} (H : Marking A B T) (ht : T ≤ r) :
    distRing (ink A B) r ≤ distRing (ink A B) T := by
  induction r, ht using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih => exact (H.dist_le hr).trans ih

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

def mark (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

def flux (x v : Fin 4) : ℤ :=
  mark (x = 2 ∧ v = 0) - mark (x = 0 ∧ v = 2)

def alternating (x : Fin 4) : Bool := decide (x = 0 ∨ x = 2)

/- A local square. The indices are bottom left, bottom right, top left and top right.
The four symbols are A, B, unmarked with A parity, unmarked with B parity. -/
set_option maxHeartbeats 1200000 in
theorem square_rule : ∀ x u v w : Fin 4,
    ¬(x = 0 ∧ v = 0) → ¬(x = 1 ∧ v = 1) →
    ¬(u = 0 ∧ w = 0) → ¬(u = 1 ∧ w = 1) →
    u = 0 ∨ u = 1 ∨ v = 0 ∨ v = 1 →
    1 ≤ mark (u = 1) + 2 * mark (v = 1) + mark (w = 1) +
      mark (w = 3) - mark (u = 3) + flux x v - flux u w +
      4 * (mark (alternating x = alternating u) + mark (alternating v = alternating w)) := by
  decide +kernel

def digit (p : Prop) : ℝ := if p then 1 else 0

theorem digit_nn (p : Prop) : 0 ≤ digit p := by unfold digit; split <;> norm_num

theorem digit_le (p : Prop) : digit p ≤ 1 := by unfold digit; split <;> norm_num

theorem mark_real (p : Prop) [Decidable p] : (mark p : ℝ) = digit p := by
  by_cases hp : p <;> simp [digit,mark,hp]

theorem flux_abs (x y : Fin 4) : -1 ≤ (flux x y : ℝ) ∧ (flux x y : ℝ) ≤ 1 := by
  unfold flux
  rw [Int.cast_sub,mark_real,mark_real]
  exact ⟨by linarith [digit_nn (x=2 ∧ y=0), digit_le (x=0 ∧ y=2)],
    by linarith [digit_nn (x=0 ∧ y=2), digit_le (x=2 ∧ y=0)]⟩

def tint (A B : ℕ → Prop) (n : ℕ) : Fin 4 :=
  if A n then 0 else if B n then 1 else if ink A B n = checker n then 2 else 3

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

variable {A B : ℕ → Prop} {T : ℕ}

theorem tint_a (n : ℕ) : tint A B n = 0 ↔ A n := by
  unfold tint
  split_ifs <;> simp_all

theorem Marking.tint_b (h : Marking A B T) (n : ℕ) : tint A B n = 1 ↔ B n := by
  by_cases a : A n
  · simp [tint,a,h.disj n a]
  unfold tint
  split_ifs <;> simp_all

theorem Marking.tint_alt (h : Marking A B T) (n : ℕ) :
    alternating (tint A B n) = decide (ink A B n = checker n) := by
  by_cases a : A n
  · simp [tint,alternating,a,ink_a a]
  by_cases b : B n
  · simp [tint,alternating,a,b,h.ink_b b]
  by_cases e : ink A B n = checker n <;> simp [tint,alternating,a,b,e]

theorem Marking.alt_jump (h : Marking A B T) {i j : ℕ} (p : parent i j) :
    digit (alternating (tint A B i) = alternating (tint A B j)) =
      jump (ink A B i) (ink A B j) := by
  have k := checker_flip p
  rw [h.tint_alt, h.tint_alt]
  revert k
  generalize checker i = x; generalize checker j = y
  generalize ink A B i = a; generalize ink A B j = b
  cases a <;> cases b <;> cases x <;> cases y <;> simp [digit,jump]

def blue (A B : ℕ → Prop) (n : ℕ) := digit (tint A B n = 3)

theorem Marking.square (h : Marking A B T) {x u v w : ℕ}
    (hxv : parent x v) (huw : parent u w)
    (hxu : parent x u) (hvw : parent v w) (hv : 4 ≤ v)
    (ht : T ≤ w) (hp : ∀ j, parent j w → j = u ∨ j = v) :
    1 ≤ digit (B u) + 2 * digit (B v) + digit (B w) +
      blue A B w - blue A B u + (flux (tint A B x) (tint A B v) : ℝ) -
      (flux (tint A B u) (tint A B w) : ℝ) +
      4 * (jump (ink A B x) (ink A B u) + jump (ink A B v) (ink A B w)) := by
  have hw := hv.trans hvw.1.le
  have mid : A u ∨ B u ∨ A v ∨ B v := by
    obtain ⟨j,hj,m⟩ := h.showUp w ht
    rcases hp _ hj with rfl|rfl <;> tauto
  have bound := square_rule (tint A B x) (tint A B u) (tint A B v) (tint A B w)
    (by rw [tint_a,tint_a]; exact fun t => h.sepA hxv hv t.1 t.2)
    (by rw [h.tint_b,h.tint_b]; exact fun t => h.sepB hxv hv t.1 t.2)
    (by rw [tint_a,tint_a]; exact fun t => h.sepA huw hw t.1 t.2)
    (by rw [h.tint_b,h.tint_b]; exact fun t => h.sepB huw hw t.1 t.2)
    (by simpa only [tint_a,h.tint_b] using mid)
  have cast := (Int.cast_le (R := ℝ)).mpr bound
  push_cast at cast
  simp only [mark_real, h.tint_b, h.alt_jump hxu, h.alt_jump hvw] at cast
  exact cast

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

variable {A B : ℕ → Prop} {T : ℕ}

theorem parent_middle {r d i j : ℕ} (hd : d < 4) (hi : i ≤ 2*r)
    (p : parent j (atCell (r+1) d (i+1))) :
    j = atCell r d i ∨ j = atCell (r+1) d i := by
  rcases parent_cases hd (by omega) p with ⟨k,hk,rfl⟩|⟨k,_,hk,rfl⟩|⟨hh,_⟩|⟨hh,_⟩
  · rw [show k=i by omega]
    exact .inr rfl
  · rw [show k=i by omega]
    exact .inl rfl
  · omega
  · omega

def transfer (A B : ℕ → Prop) (r d i : ℕ) : ℝ :=
  flux (tint A B (atCell r d i)) (tint A B (atCell (r+1) d (i+1)))

def lane (f : ℕ → ℝ) (r d i : ℕ) := f (atCell r d i)

def laneSum (f : ℕ → ℝ) (r d : ℕ) := ∑ i ∈ range (2*r+1), lane f r d i

def pulse (s : ℕ → Bool) (r d i : ℕ) : ℝ :=
  jump (stripe s r d i) (stripe s r d (i+1))

def dInd (P : ℕ → Prop) (j : ℕ) : ℝ := digit (P j)

theorem Marking.local_bound (h : Marking A B T)
    {r d i : ℕ} (ht : T ≤ r) (hd : d < 4) (hi : i < 2*r) :
    1 ≤ lane (dInd B) r d (i+1) + 2 * lane (dInd B) (r+1) d (i+1) +
      lane (dInd B) (r+1) d (i+2) + lane (blue A B) (r+1) d (i+2) -
      lane (blue A B) r d (i+1) + (transfer A B r d i - transfer A B r d (i+1)) +
      4 * (pulse (ink A B) r d i + pulse (ink A B) (r+1) d (i+1)) := by
  rw [← add_sub_assoc]
  exact h.square (parent_inside r d i hi.le) (parent_inside r d (i+1) hi)
    (parent_step r d i hi) (parent_step (r+1) d (i+1) (by omega))
    (cell_seed _ _ _) (cell_late ht _ _) (fun _ => parent_middle hd hi)

theorem part_lane {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (r d m a : ℕ)
    (h : m+a ≤ 2*r+1) : ∑ i ∈ range m, lane f r d (i+a) ≤ laneSum f r d := by
  have z : ∑ i ∈ range (a+m), lane f r d i ≤ laneSum f r d := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    exact fun i _ _ => hf _
  rw [sum_range_add] at z
  simp_rw [add_comm a] at z
  exact le_trans (le_add_of_nonneg_left (sum_nonneg (s := range a)
    (f := lane f r d) fun _ _ => hf _)) z

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

theorem pulse_tail (s : ℕ → Bool) (r d : ℕ) :
    ∑ i ∈ range (2*r), pulse s (r+1) d (i+1) ≤ changes (stripe s (r+1) d) (2*(r+1)) := by
  change _ ≤ ∑ i ∈ range (2*(r+1)), pulse s (r+1) d i
  rw [show 2*(r+1) = (2*r+1)+1 by omega, sum_range_succ, sum_range_succ']
  have nn : ∀ i, 0 ≤ pulse s (r+1) d i := fun _ => jump_nn _ _
  linarith [nn 0,nn (2*r+1)]

theorem lane_head (f : ℕ → ℝ) (r d : ℕ) :
    laneSum f r d = (∑ i ∈ range (2*r), lane f r d (i+1)) + lane f r d 0 := by
  rw [laneSum, sum_range_succ']

variable {A B : ℕ → Prop} {T : ℕ}

theorem Marking.lane_bound (h : Marking A B T) {r d : ℕ} (ht : T ≤ r) (hd : d < 4) :
    2 * (r : ℝ) + laneSum (blue A B) r d ≤
      laneSum (dInd B) r d + 3 * laneSum (dInd B) (r+1) d +
      laneSum (blue A B) (r+1) d + 3 + 8 * distRing (ink A B) T := by
  have p := sum_le_sum (s := range (2*r)) fun i hi => h.local_bound ht hd (mem_range.mp hi)
  change ∑ _ ∈ range (2*r), (1 : ℝ) ≤ _ at p
  have flow : ∑ i ∈ range (2*r), (transfer A B r d i - transfer A B r d (i+1)) =
      transfer A B r d 0 - transfer A B r d (2*r) := sum_range_sub' _ _
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_mul,Nat.cast_ofNat,
    sum_add_distrib,sum_sub_distrib,← mul_sum] at p
  rw [sum_sub_distrib] at flow
  have lo : -1 ≤ transfer A B r d (2*r) := (flux_abs _ _).1
  have up : transfer A B r d 0 ≤ 1 := (flux_abs _ _).2
  have b0 : 0 ≤ lane (dInd B) r d 0 := digit_nn _
  have z0 : lane (blue A B) r d 0 ≤ 1 := digit_le _
  have cur : ∑ i ∈ range (2*r), pulse (ink A B) r d i ≤ distRing (ink A B) T :=
    (changes_le_distRing _ _ _ hd).trans (h.dist_bound ht)
  have nxt := (pulse_tail (ink A B) r d).trans
    ((changes_le_distRing _ _ _ hd).trans (h.dist_bound (Nat.le_succ_of_le ht)))
  have b1 := part_lane (f := dInd B) (fun _ => digit_nn _) (r+1) d (2*r) 1 (by omega)
  have b2 := part_lane (f := dInd B) (fun _ => digit_nn _) (r+1) d (2*r) 2 (by omega)
  have z2 := part_lane (f := blue A B) (fun _ => digit_nn _) (r+1) d (2*r) 2 (by omega)
  rw [lane_head (blue A B) r, lane_head (dInd B) r]
  linarith only [p,flow,lo,up,b0,z0,cur,nxt,b1,b2,z2]

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

def tally (C : ℕ → Prop) (n : ℕ) : ℝ := ∑ j ∈ range n, dInd C j

theorem tally_eq (C : ℕ → Prop) (n : ℕ) :
    tally C n = ((range n).filter C).card := by
  simp [tally,dInd,digit]

theorem tally_pos (C : ℕ → Prop) (n : ℕ) : 0 ≤ tally C n :=
  sum_nonneg fun _ _ => digit_nn _

theorem tally_mono (C : ℕ → Prop) : Monotone (tally C) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => digit_nn _

def payoff (A B : ℕ → Prop) (r : ℕ) :=
  ringSum (blue A B) r + 3 * ringSum (dInd B) r

theorem ring_nonneg {f : ℕ → ℝ} (h : ∀ i, 0 ≤ f i) (r : ℕ) : 0 ≤ ringSum f r :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => h _

theorem ring_cap {f : ℕ → ℝ} (h : ∀ i, f i ≤ 1) (r : ℕ) :
    ringSum f r ≤ 4 * (2*(r : ℝ)+1) := by
  have l : ringSum f r ≤ ∑ _ ∈ range 4, ∑ _ ∈ range (2*r+1), (1:ℝ) :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _
  simpa [mul_add] using l

theorem payoff_pos (A B : ℕ → Prop) (r : ℕ) : 0 ≤ payoff A B r := by
  exact add_nonneg (ring_nonneg (fun _ => digit_nn _) _)
    (mul_nonneg (by norm_num) (ring_nonneg (fun _ => digit_nn _) _))

theorem payoff_cap (A B : ℕ → Prop) (r : ℕ) :
    payoff A B r ≤ 16 * (2 * (r : ℝ)+1) := by
  unfold payoff
  linarith [ring_cap (f := blue A B) (fun _ => digit_le _) r,
    ring_cap (f := dInd B) (fun _ => digit_le _) r]

def fee (A B : ℕ → Prop) (T : ℕ) : ℝ := 16 + 32 * distRing (ink A B) T

theorem fee_pos (A B : ℕ → Prop) (T : ℕ) : 0 ≤ fee A B T := by
  unfold fee
  linarith [distRing_nn (ink A B) T]

variable {A B : ℕ → Prop} {T : ℕ}

theorem Marking.ring_bound (h : Marking A B T) {r : ℕ} (ht : T ≤ r) :
    8*(r : ℝ) + 4 + payoff A B r ≤
      4 * ringSum (dInd B) r + payoff A B (r+1) + fee A B T := by
  have z := sum_le_sum (s := range 4) fun d hd => h.lane_bound ht (mem_range.mp hd)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_ofNat] at z
  unfold payoff fee ringSum
  unfold laneSum lane at z
  linarith only [z]

theorem Marking.disc (h : Marking A B T) (r : ℕ) :
    4 * (r : ℝ)^2 ≤ 4 * tally B (4*r^2) + payoff A B r +
      fee A B T * r + 4 * (T : ℝ)^2 := by
  induction r with
  | zero =>
    norm_num
    linarith [tally_pos B 0, payoff_pos A B 0, sq_nonneg (T : ℝ)]
  | succ r ih =>
    by_cases ht : T ≤ r
    · have step := h.ring_bound ht
      unfold tally at ih ⊢
      rw [ring_split]
      push_cast
      linarith
    · have ht' : ((r.succ : ℕ) : ℝ)^2 ≤ (T : ℝ)^2 := by
        exact_mod_cast Nat.pow_le_pow_left (show r.succ ≤ T by omega) 2
      have p := mul_nonneg (fee_pos A B T) (Nat.cast_nonneg (α := ℝ) r.succ)
      linarith only [p,ht',tally_pos B (4*r.succ^2), payoff_pos A B r.succ]

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

/-- A one-sided negligible upper bound, stated without a choice of threshold. -/
def Small (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, f n ≤ ε*n+C

namespace Small

variable {f g : ℕ → ℝ}

theorem below (h : Small g) (hf : ∀ n, f n ≤ g n) : Small f := by
  intro ε he
  obtain ⟨C,c,k⟩ := h ε he
  exact ⟨C,c,fun n => (hf n).trans (k n)⟩

theorem const (c : ℝ) : Small (fun _ => c) := by
  intro ε he
  refine ⟨max c 0, le_max_right _ _, fun n => ?_⟩
  exact (le_max_left _ _).trans (le_add_of_nonneg_left (mul_nonneg he.le (Nat.cast_nonneg _)))

theorem add (h : Small f) (k : Small g) : Small (fun n => f n + g n) := by
  intro ε he
  obtain ⟨C,c,u⟩ := h (ε/2) (by positivity)
  obtain ⟨D,d,v⟩ := k (ε/2) (by positivity)
  exact ⟨C+D,add_nonneg c d,fun n => by dsimp; linarith [u n,v n]⟩

theorem mul (h : Small f) {c : ℝ} (hc : 0 ≤ c) : Small (fun n => c * f n) := by
  rcases hc.eq_or_lt with rfl|hp
  · simpa using const 0
  intro ε he
  obtain ⟨C,p,k⟩ := h (ε/c) (by positivity)
  refine ⟨c*C,by positivity,fun n => ?_⟩
  calc
    _ ≤ c * (ε/c*n+C) := mul_le_mul_of_nonneg_left (k n) hp.le
    _ = _ := by field_simp

theorem sq_bound {f : ℕ → ℝ} (h : ∀ n, f n ^ 2 ≤ n) : Small f := by
  intro ε he
  refine ⟨1/ε,by positivity,fun n => ?_⟩
  apply le_of_mul_le_mul_left _ he
  have e : ε * (1/ε) = 1 := by field_simp
  have z := mul_le_mul_of_nonneg_left (h n) (sq_nonneg ε)
  nlinarith only [e,z,sq_nonneg (ε*f n - 1/2)]

end Small

def shell (n : ℕ) := Nat.sqrt (n/4)

theorem shell_lo (n : ℕ) : 4*(shell n)^2 ≤ n := by
  have h := Nat.sqrt_le (n/4)
  unfold shell
  rw [pow_two]
  omega

theorem shell_hi (n : ℕ) : n < 4*(shell n+1)^2 := by
  have h := Nat.lt_succ_sqrt (n/4)
  simp only [Nat.succ_eq_add_one] at h
  unfold shell
  rw [pow_two]
  omega

theorem shell_small : Small fun n => (shell n : ℝ) := by
  apply Small.sq_bound
  intro n
  exact_mod_cast (show (shell n)^2 ≤ n by have := shell_lo n; omega)

theorem Marking.quarter {A B : ℕ → Prop} {T : ℕ} (h : Marking A B T) :
    Small fun n => (n : ℝ) - 4 * tally B n := by
  refine ((shell_small.mul (show 0 ≤ 40 + fee A B T by linarith [fee_pos A B T])).add
    (Small.const (20 + 4*(T : ℝ)^2))).below fun n => ?_
  have up : (n : ℝ) < 4 * ((shell n : ℝ) + 1)^2 := by exact_mod_cast shell_hi n
  linarith only [up, h.disc (shell n), payoff_cap A B (shell n),
    tally_mono B (shell_lo n)]

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

theorem child_cases {r d i j : ℕ} (hd : d < 4) (hi : i < 2*r) (hp : 0 < i)
    (p : atCell r d i ∈ earlier j) :
    j = atCell r d (i+1) ∨ j = atCell (r+1) d (i+1) := by
  obtain ⟨s,e,k,he,hk,rfl⟩ := cell_cover j
  obtain ⟨seed,h⟩ := mem_earlier.mp p
  cases s with
  | zero =>
    have := cell_hi (d := e) hk
    norm_num at this
    omega
  | succ s =>
    rcases parent_cases he hk h with ⟨a,hk',eq⟩|⟨a,ha,hk',eq⟩|⟨hk',eq⟩|⟨hk',eq⟩
    · obtain ⟨rfl,rfl,rfl⟩ := cell_uniq hd hi.le he (by omega) eq
      exact .inl (by rw [hk'])
    · obtain ⟨rfl,rfl,rfl⟩ := cell_uniq hd hi.le he ha eq
      exact .inr (by rw [hk'])
    · obtain ⟨e1,_,e2⟩ := cell_uniq hd hi.le (by omega) le_rfl eq
      omega
    · have := (cell_uniq hd hi.le (by omega) (Nat.zero_le _) eq).2.2
      omega

def plain (A B : ℕ → Prop) (n : ℕ) := ¬ (A n ∨ B n)

def plains (A B : ℕ → Prop) (N : ℕ) := (range N).filter (plain A B)

theorem Marking.one_child {A B : ℕ → Prop} {T r d i : ℕ}
    (h : Marking A B T) (ht : T ≤ r) (hd : d < 4) (hi : i < 2*r) (hp : 0 < i)
    (N : ℕ) : (afterIn (plains A B N) (atCell r d i)).card ≤ 1 := by
  obtain ⟨k,hk,hm⟩ := h.showUp _ (cell_late ht d (i+2))
  have m := parent_middle hd hi hk
  rw [card_le_one_iff]
  intro x y hx hy
  simp only [afterIn,plains,mem_filter,mem_range,plain] at hx hy
  have cx := child_cases hd hi hp hx.2
  have cy := child_cases hd hi hp hy.2
  rcases cx with rfl|rfl <;> rcases cy with rfl|rfl <;>
    first | rfl | rcases m with rfl|rfl <;> tauto

def cornerIndices (N : ℕ) :=
  range (shell N+1) ×ˢ range 4

def fringe (T N : ℕ) : Finset ℕ :=
  range (4*T^2) ∪ (cornerIndices N).image (fun t => atCell t.1 t.2 0) ∪
    (cornerIndices N).image (fun t => atCell t.1 t.2 (2*t.1))

theorem fringe_card (T N : ℕ) :
    (fringe T N).card ≤ 4*T^2 + 8*(shell N+1) := by
  let s := range (4*T^2)
  let p := (cornerIndices N).image fun t => atCell t.1 t.2 0
  let q := (cornerIndices N).image fun t => atCell t.1 t.2 (2*t.1)
  have ph : p.card ≤ (shell N+1)*4 := card_image_le.trans (by rw [cornerIndices,card_product,card_range,card_range])
  have qh : q.card ≤ (shell N+1)*4 := card_image_le.trans (by rw [cornerIndices,card_product,card_range,card_range])
  have sh : s.card = 4*T^2 := card_range _
  have m := card_union_le s p
  have n := card_union_le (s ∪ p) q
  change (s ∪ p ∪ q).card ≤ _
  omega

theorem fringe_small (T : ℕ) : Small fun N => ((fringe T N).card : ℝ) := by
  refine ((shell_small.mul (show (0:ℝ) ≤ 8 by norm_num)).add
    (Small.const (4*(T:ℝ)^2 + 8))).below fun n => ?_
  have k : ((fringe T n).card : ℝ) ≤ 4*(T:ℝ)^2 + 8*((shell n:ℝ)+1) := by
    exact_mod_cast fringe_card T n
  linarith

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

variable {A B : ℕ → Prop} {T : ℕ}

theorem Marking.off_fringe (h : Marking A B T) {j N : ℕ}
    (hj : j ∈ range N) (hf : j ∉ fringe T N) :
    (afterIn (plains A B N) j).card ≤ 1 := by
  obtain ⟨r,d,i,hd,hi,rfl⟩ := cell_cover j
  have lo := cell_lo r d i
  have hi' := cell_hi (d := d) hi
  have c : (r,d) ∈ cornerIndices N := by
    simp only [cornerIndices,mem_product,mem_range,hd,and_true]
    by_contra! he
    have hr : (shell N+1)^2 ≤ r^2 := Nat.pow_le_pow_left he _
    have hn := shell_hi N
    rw [mem_range] at hj
    omega
  apply h.one_child _ hd _ _
  · by_contra! he
    have hr : (r+1)^2 ≤ T^2 := Nat.pow_le_pow_left he _
    exact hf (mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega))))
  · by_contra! he
    have eq : i = 2*r := by omega
    exact hf (mem_union_right _ (mem_image.mpr ⟨(r,d),c,by simp [eq]⟩))
  · by_contra! he
    have eq : i = 0 := by omega
    exact hf (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(r,d),c,by simp [eq]⟩)))

theorem Marking.transfer_cost (h : Marking A B T) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (N : ℕ) :
    ∑ n ∈ plains A B N, ∑ j ∈ earlier n, f j ≤
      ∑ j ∈ range N, f j + 4 * ∑ j ∈ range N ∩ fringe T N, f j := by
  rw [after_sum (N := N) (S := plains A B N) (filter_subset _ _) f, ← filter_mem_eq_inter, sum_filter,
    mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  rw [nsmul_eq_mul]
  by_cases he : j ∈ fringe T N
  · rw [if_pos he]
    have c : ((afterIn (plains A B N) j).card : ℝ) ≤ 4 := by exact_mod_cast after_small _ _
    nlinarith [hf j]
  · rw [if_neg he,mul_zero,add_zero]
    have c : ((afterIn (plains A B N) j).card : ℝ) ≤ 1 := by exact_mod_cast h.off_fringe hj he
    nlinarith [hf j]

def free (A B : ℕ → Prop) (n : ℕ) := plain A B n ∧ ∀ j ∈ earlier n, ¬ A j

theorem cost_cover (A B : ℕ → Prop) (N : ℕ) :
    tally (plain A B) N - tally (free A B) N ≤
      ∑ n ∈ plains A B N, ∑ j ∈ earlier n, dInd A j := by
  unfold plains tally
  rw [sum_filter,← sum_sub_distrib]
  refine sum_le_sum fun n hn => ?_
  have nn : 0 ≤ ∑ j ∈ earlier n, dInd A j := sum_nonneg fun _ _ => digit_nn _
  by_cases a : plain A B n
  · rw [if_pos a]
    by_cases b : ∀ j ∈ earlier n, ¬ A j
    · have e : free A B n := ⟨a,b⟩
      rw [show dInd (plain A B) n = dInd (free A B) n by simp [dInd,digit,a,e],sub_self]
      exact nn
    · push Not at b
      obtain ⟨j,hj,hA⟩ := b
      have l := single_le_sum (f := dInd A) (fun _ _ => digit_nn _) hj
      have k := digit_nn (free A B n)
      have eq : dInd A j = 1 := by simp [dInd,digit,hA]
      have ep : dInd (plain A B) n = 1 := by simp [dInd,digit,a]
      rw [ep]
      unfold dInd
      unfold dInd at l eq
      linarith
  · have ne : ¬ free A B n := fun h => a h.1
    simp [dInd,digit,a,ne]

theorem Marking.free_bound (h : Marking A B T) :
    Small fun n => tally (plain A B) n - tally (free A B) n - tally A n := by
  refine ((fringe_small T).mul (show (0:ℝ) ≤ 4 by norm_num)).below fun n => ?_
  have m : ∑ j ∈ range n ∩ fringe T n, dInd A j ≤ ((fringe T n).card : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ range n ∩ fringe T n, (1:ℝ) := sum_le_sum fun _ _ => digit_le _
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast card_le_card inter_subset_right
  have k := (cost_cover A B n).trans (h.transfer_cost (f := dInd A) (fun _ => digit_nn _) n)
  unfold tally at k ⊢
  linarith only [m,k]

theorem Marking.split_count (h : Marking A B T) (n : ℕ) :
    tally A n + tally B n + tally (plain A B) n = n := by
  unfold tally
  rw [← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ _ ∈ range n, (1:ℝ) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases a : A i
      · simp [dInd,digit,plain,a,h.disj i a]
      by_cases b : B i <;> simp [dInd,digit,plain,a,b]
    _ = _ := by simp

theorem after_four {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ earlier i, f j ≤ 4 * ∑ j ∈ range n, f j := by
  rw [after_sum (N := n) (S := range n) (Subset.refl _) f,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast after_small _ _) (hf i)

end

end CoprimeSpiral

/- Euler weights for greedy labels, average height, and arithmetic progressions. -/

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

theorem Small.strict {f : ℕ → ℝ} (h : Small f) (ε : ℝ) (he : 0 < ε) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → f n ≤ ε*n := by
  obtain ⟨C,hc,k⟩ := h (ε/2) (by positivity)
  obtain ⟨M,hm⟩ := exists_nat_gt (2*C/ε)
  refine ⟨M,fun n hn => ?_⟩
  have z := (div_lt_iff₀ he).mp (hm.trans_le (by exact_mod_cast hn : (M:ℝ) ≤ n))
  linarith [k n]

/-- The exact greedy specification including all four initial entries. -/
def Fills (a : ℕ → ℕ) : Prop :=
  a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 5 ∧
    ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)

def wall (a : ℕ → ℕ) (n : ℕ) := ∏ j ∈ earlier n, a j

namespace Fills

variable {a : ℕ → ℕ} (h : Fills a)
include h

theorem initial (n : ℕ) (hn : n < 4) : a n = n + 2 := by
  rcases h with ⟨h0,h1,h2,h3,_⟩
  interval_cases n <;> simp [h0,h1,h2,h3]

theorem eligible (n : ℕ) (hn : 4 ≤ n) : Eligible a n (a n) :=
  (h.2.2.2.2 n hn).1

theorem two (n : ℕ) : 2 ≤ a n := by
  rcases lt_or_ge n 4 with e|e
  · rw [h.initial n e]
    omega
  exact (h.eligible n e).1

theorem pos (n : ℕ) : 0 < a n := lt_of_lt_of_le (by decide) (h.two n)

theorem distinct {j n : ℕ} (hj : j < n) : a j ≠ a n := by
  rcases lt_or_ge n 4 with e|e
  · rw [h.initial n e,h.initial j (by omega)]
    omega
  exact (h.eligible n e).2.1 j hj

theorem inj : Function.Injective a := by
  intro i j he
  exact le_antisymm (le_of_not_gt fun e => h.distinct e he.symm)
    (le_of_not_gt fun e => h.distinct e he)

theorem wall_pos (n : ℕ) : 0 < wall a n :=
  prod_pos fun _ _ => h.pos _

theorem shares {j n : ℕ} (e : j ∈ earlier n) : Nat.Coprime (a n) (a j) := by
  obtain ⟨hn,hj,k⟩ := mem_earlier.mp e
  exact (h.eligible n hn).2.2 j hj k

theorem forced {n v : ℕ} (hn : 4 ≤ n) (hv : 1 < v) (lt : v < a n)
    (hs : ∀ j ∈ earlier n, Nat.Coprime v (a j)) : ∃ j < n, a j = v := by
  by_contra! c
  exact lt.not_ge ((h.2.2.2.2 n hn).2 (show v ∈ {z | Eligible a n z} from
    ⟨hv,c,fun j hj adj => hs j (mem_earlier.mpr ⟨hn,hj,adj⟩)⟩))

end Fills

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

def W (n : ℕ) : ℝ := (weight n : ℝ)
def err (n : ℕ) : ℝ := (error n : ℝ)

theorem one_W (n : ℕ) : 1 ≤ W n := by
  unfold W
  exact_mod_cast one_le_weight n

theorem W_pos (n : ℕ) : 0 < W n := lt_of_lt_of_le zero_lt_one (one_W n)

theorem W_formula (n : ℕ) : W n = ∏ p ∈ factors n, ((factor p : ℚ) : ℝ) := by
  exact map_prod (Rat.castHom ℝ) factor (factors n)

theorem err_formula (n : ℕ) : err n = (2:ℝ)^(factors n).card := by
  simp [err,error]

theorem W_le_err (n : ℕ) : W n ≤ err n := by
  rw [W_formula,err_formula,← prod_const]
  refine prod_le_prod ?_ ?_
  · intro p hp
    have k : 1 ≤ (factor p : ℝ) := by exact_mod_cast factor_ge_one (odds_factors n p hp).1
    linarith
  · intro p hp
    have k : 2 < (p : ℚ) := by exact_mod_cast (odds_factors n p hp).1
    have m : factor p ≤ 2 := by
      unfold factor
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    exact_mod_cast m

theorem one_err (n : ℕ) : 1 ≤ err n := (one_W n).trans (W_le_err n)

theorem mem_factors {n p : ℕ} (hn : 0 < n) :
    p ∈ factors n ↔ 2 < p ∧ p.Prime ∧ p ∣ n := by
  simp only [factors,select,mem_filter,mem_oddPrimes]
  exact ⟨fun h => ⟨h.1.1,h.1.2.2,h.2⟩, fun h => ⟨⟨h.1,Nat.le_of_dvd hn h.2.2,h.2.1⟩,h.2.2⟩⟩

theorem factor_union {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    factors (m*n) = factors m ∪ factors n := by
  ext p
  rw [mem_factors (by positivity),mem_union,mem_factors hm,mem_factors hn]
  by_cases h : p.Prime
  · rw [h.dvd_mul]
    tauto
  · tauto

theorem W_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : W (m*n) ≤ W m * W n := by
  have k := W_pos (m*n)
  rw [W_formula,factor_union hm hn] at k
  rw [W_formula,W_formula,W_formula,factor_union hm hn,← prod_union_inter]
  refine le_mul_of_one_le_right k.le (one_le_prod fun p hp => ?_)
  exact_mod_cast factor_ge_one (odds_factors m p (mem_inter.mp hp).1).1

theorem W_one : W 1 = 1 := by
  rw [W_formula,show factors 1 = ∅ by decide +kernel, prod_empty]

theorem W_twelve (n : ℕ) (h : 36 ≤ n) :
    ∑ v ∈ Ioc 0 n, W v ^ 12 ≤ 1024 * (n : ℝ) := by
  have l : ((∑ v ∈ Ioc 0 n, weight v ^ 12 : ℚ) : ℝ) ≤ 1024 * (n : ℝ) := by
    exact_mod_cast weight_twelfth n h
  change (Rat.castHom ℝ) _ ≤ _ at l
  rw [map_sum] at l
  simp only [map_pow] at l
  exact l

theorem err_eight_aux (s : Finset ℕ) (hs : odds s) (a : ℕ) (ha : 0 < a)
    (hd : ∀ p ∈ s, p ∣ a) :
    (2:ℕ)^(s.card * 8) ≤ 256 ^ (s.filter (· < 256)).card * a := by
  induction s using Finset.induction_on generalizing a with
  | empty => simpa using (show 1 ≤ a from ha)
  | @insert p s hps ih =>
    obtain ⟨hp, hpr⟩ := hs p (mem_insert_self _ _)
    obtain ⟨m, rfl⟩ := hd p (mem_insert_self _ _)
    have h := ih hs.erase_left m (Nat.pos_of_mul_pos_left ha) (by
      intro j hj
      have hp' := (hs.erase_left j hj).2
      exact (hp'.dvd_mul.mp (hd j (mem_insert_of_mem hj))).resolve_left fun k =>
        hps (((Nat.dvd_prime hpr).mp k).resolve_left hp'.ne_one ▸ hj))
    rw [card_insert_of_notMem hps,add_mul,one_mul,pow_add,filter_insert]
    have dh := Nat.mul_le_mul_right 256 h
    split
    · rw [card_insert_of_notMem (by simp [hps]),pow_succ]
      calc
        _ ≤ _ := dh
        _ = 256 ^ (s.filter (· < 256)).card * 256 * m := by ring
        _ ≤ _ := by exact Nat.mul_le_mul_left _ (by nlinarith)
    · calc
        _ ≤ _ := dh
        _ = 256 ^ (s.filter (· < 256)).card * (256 * m) := by ring
        _ ≤ _ := by gcongr; omega

theorem err_eight {n : ℕ} (hn : 0 < n) :
    err n ^ 8 ≤ (256:ℝ)^256 * n := by
  have m := err_eight_aux (factors n) (odds_factors n) n hn (fun _ hp => (mem_filter.mp hp).2)
  have b : ((factors n).filter (· < 256)).card ≤ 256 := by
    have sub : (factors n).filter (· < 256) ⊆ range 256 :=
      fun x hx => mem_range.mpr (mem_filter.mp hx).2
    simpa using card_le_card sub
  have q : (error n)^8 ≤ 256^256*n :=
    (show (error n)^8 = (2:ℕ)^((factors n).card*8) by rw [error,pow_mul]).le.trans
      (m.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) b)))
  unfold err
  exact_mod_cast q

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

theorem real_candidates (t v : ℕ) :
    (v : ℝ) ≤ 2 * W t * (((candidates t v).card : ℝ) + 2 * err t + 1) := by
  have k := (div_le_iff₀ (mul_pos (by norm_num : (0:ℚ) < 2) (weight_pos t))).mp
    (candidates_lower t v)
  rw [mul_comm] at k
  unfold W err
  exact_mod_cast k

variable {a : ℕ → ℕ}

theorem Fills.candidate_count (h : Fills a) {n t : ℕ} (hn : 4 ≤ n) (ht : 0 < t)
    (hw : wall a n ∣ t) {C : ℕ → Prop}
    (hc : ∀ j < n, a j ∈ candidates t (a n) → C j) :
    ((candidates t (a n)).card : ℝ) ≤ tally C n + 2 := by
  have inc : candidates t (a n) ⊆ insert 1 (insert (a n) (((range n).filter C).image a)) := by
    intro v hv
    obtain ⟨hp,hle,_,cop⟩ := candidate_properties ht hv
    rw [mem_insert,mem_insert]
    rcases eq_or_ne v 1 with e|e
    · exact .inl e
    rcases hle.eq_or_lt with f|f
    · exact .inr (.inl f)
    obtain ⟨j,hj,rfl⟩ := h.forced hn (by omega) f (fun j hj =>
      cop.of_dvd_right (dvd_trans (dvd_prod_of_mem a hj) hw))
    exact .inr (.inr (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hc j hj hv⟩,rfl⟩))
  have b := (card_le_card inc).trans (card_insert_le _ _)
  have d := card_insert_le (a n) (((range n).filter C).image a)
  have l : (((range n).filter C).image a).card ≤ ((range n).filter C).card := card_image_le
  rw [tally_eq]
  exact_mod_cast (show (candidates t (a n)).card ≤ ((range n).filter C).card + 2 by omega)

theorem Fills.basic (h : Fills a) {n t : ℕ} (hn : 4 ≤ n)
    (ht : 0 < t) (hw : wall a n ∣ t) {C : ℕ → Prop}
    (hc : ∀ j < n, a j ∈ candidates t (a n) → C j) :
    (a n : ℝ) ≤ 2 * W t * (tally C n + 2 * err t + 3) := by
  exact (real_candidates t (a n)).trans
    (mul_le_mul_of_nonneg_left (by linarith [h.candidate_count hn ht hw hc])
      (mul_nonneg (by norm_num) (W_pos _).le))

theorem Fills.raw_bound (h : Fills a) (n : ℕ) :
    (a n : ℝ) ≤ 2 * W (wall a n) * ((n:ℝ) + 2 * err (wall a n) + 3) := by
  rcases lt_or_ge n 4 with hl|hl
  · rw [h.initial n hl]
    push_cast
    nlinarith [one_W (wall a n),one_err (wall a n)]
  simpa [tally_eq] using
    (h.basic (C := fun _ => True) hl (h.wall_pos n) dvd_rfl fun _ _ _ => trivial)

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

structure Scale (D : ℝ) : Prop where
  large : 12 ≤ D
  cover : 6 * (256:ℝ)^256 ≤ D^4

theorem chooseScale : ∃ D : ℝ, Scale D := by
  let x := 6 * (256:ℝ)^256
  refine ⟨max x 12, le_max_right _ _, ?_⟩
  exact (le_max_left x 12).trans (le_self_pow₀ (by linarith [le_max_right x 12]) (by decide))

variable {D : ℝ} {a : ℕ → ℕ}

theorem Scale.one (l : Scale D) : 1 ≤ D := by linarith [l.large]

theorem Scale.pos (l : Scale D) : 0 < D := by linarith [l.large]

theorem wall_upper (l : Scale D) (n : ℕ)
    (ih : ∀ i < n, (a i : ℝ) ≤ D^4*((i:ℝ)+1)^2) :
    (wall a n : ℝ) ≤ (D^4*((n:ℝ)+1)^2)^2 := by
  unfold wall
  push_cast
  have h1 := l.one
  have hh : 1 ≤ D ^ 4 * ((n:ℝ)+1)^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ (by simp))
  calc
    _ ≤ ∏ _i ∈ earlier n, (D^4*((n:ℝ)+1)^2) := by
      refine prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i hi => ?_
      apply (ih i (before hi)).trans
      have : (i : ℝ) ≤ n := by exact_mod_cast (before hi).le
      gcongr
    _ ≤ _ := by rw [prod_const]; exact pow_le_pow_right₀ hh (earlier_small n)

theorem wall_error_aux (h : Fills a) (l : Scale D) (n : ℕ)
    (ih : ∀ i < n, (a i : ℝ) ≤ D^4*((i:ℝ)+1)^2)
    {b : ℕ} (hb : 0 < b) (hb' : b ≤ 6) :
    err (b*wall a n)^2 ≤ D^3 * ((n:ℝ)+1) := by
  have p := h.wall_pos n
  have hD := l.pos
  have e : (b:ℝ) ≤ 6 := by exact_mod_cast hb'
  have lim : (err (b*wall a n)^2)^4 ≤ (D^3 * ((n:ℝ)+1))^4 := by
    rw [← pow_mul]
    apply (err_eight (mul_pos hb p)).trans
    rw [Nat.cast_mul]
    calc
      _ ≤ (256:ℝ)^256 * (6 * (D^4*((n:ℝ)+1)^2)^2) := by
        gcongr
        exact wall_upper l n ih
      _ = 6 * (256:ℝ)^256 * (D^4*((n:ℝ)+1)^2)^2 := by ring
      _ ≤ D^4 * (D^4*((n:ℝ)+1)^2)^2 := by gcongr; exact l.cover
      _ = _ := by ring
  exact le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity) lim

theorem Fills.quadratic (h : Fills a) (l : Scale D) (n : ℕ) :
    (a n : ℝ) ≤ D^4 * ((n:ℝ)+1)^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := wall_error_aux h l n ih (b := 1) (by decide) (by decide)
    rw [one_mul] at e
    have u := one_err (wall a n)
    have hp := l.pos
    calc
      _ ≤ _ := h.raw_bound n
      _ ≤ 2 * err (wall a n) * ((n:ℝ) + 2 * err (wall a n) + 3) :=
        mul_le_mul_of_nonneg_right (by linarith [W_le_err (wall a n)]) (by positivity)
      _ ≤ 12 * ((n:ℝ)+1) * err (wall a n)^2 := by
        have h1 := mul_le_mul_of_nonneg_left
          (show err (wall a n) ≤ err (wall a n)^2 by nlinarith) (Nat.cast_nonneg (α := ℝ) n)
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (err (wall a n)))]
      _ ≤ D * ((n:ℝ)+1) * (D^3 * ((n:ℝ)+1)) := by gcongr; exact l.large
      _ = _ := by ring

theorem Fills.wall_error (h : Fills a) (l : Scale D) (n : ℕ)
    {b : ℕ} (hb : 0 < b) (hb' : b ≤ 6) :
    err (b*wall a n)^2 ≤ D^3 * ((n:ℝ)+1) :=
  wall_error_aux h l n (fun i _ => h.quadratic l i) hb hb'

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

variable {a : ℕ → ℕ} {D : ℝ}

theorem Fills.small_error (h : Fills a) {b : ℕ} (hb : 0 < b) (hb' : b ≤ 6) :
    Small fun n => err (b*wall a n) := by
  obtain ⟨d,l⟩ := chooseScale
  intro ε he
  have dp := l.pos
  refine ⟨d^3 / ε + ε, by positivity, fun n => ?_⟩
  have p := h.wall_error l n hb hb'
  change err (b*wall a n) ≤ _
  by_cases e : err (b*wall a n) ≤ d^3 / ε
  · linarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) n)]
  have q := (div_lt_iff₀ he).mp (not_le.mp e)
  have r := mul_le_mul_of_nonneg_right q.le (show (0:ℝ) ≤ (n:ℝ)+1 by positivity)
  have t : err (b*wall a n) ≤ ε*((n:ℝ)+1) := by
    apply le_of_mul_le_mul_left _ (lt_of_lt_of_le zero_lt_one (one_err (b*wall a n)))
    linarith only [r,p]
  linarith [show 0 ≤ d^3/ε by positivity]

theorem Fills.linearized (h : Fills a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n N : ℕ, n < N →
      (a n : ℝ) ≤ C * (N:ℝ) * W (wall a n) := by
  obtain ⟨M,m,k⟩ := h.small_error (b := 1) (by decide) (by decide) 1 one_pos
  refine ⟨12 + 4*M,by linarith,fun n N hn => ?_⟩
  specialize k n
  simp only [one_mul] at k
  have u : (n:ℝ)+1 ≤ N := by exact_mod_cast hn
  apply (h.raw_bound n).trans
  rw [mul_comm _ (W _),mul_assoc,mul_comm _ (W _)]
  apply mul_le_mul_of_nonneg_left _ (W_pos _).le
  nlinarith [mul_nonneg m (Nat.cast_nonneg (α:=ℝ) n)]

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

/-- The dyadically discounted moment, to be summed over the distinct labels. -/
def discWeight (N i : ℕ) := ((N:ℝ)/i)^2 * W i^12

def purse (N i : ℕ) := if i ≤ N then W i^12 else discWeight N i

theorem discWeight_nn (N i : ℕ) : 0 ≤ discWeight N i := by
  unfold discWeight
  positivity

theorem purse_nn (N i : ℕ) : 0 ≤ purse N i := by
  unfold purse
  split
  · positivity
  exact discWeight_nn _ _

theorem discWeight_le {N i : ℕ} (hi : N < i) : discWeight N i ≤ W i^12 := by
  apply mul_le_of_le_one_left (by positivity)
  exact pow_le_one₀ (by positivity)
    ((div_le_one (by exact_mod_cast Nat.zero_lt_of_lt hi : 0 < (i : ℝ))).mpr
      (by exact_mod_cast hi.le))

theorem part_moment {N L R : ℕ} (hN : 36 ≤ N) (hl : N ≤ L) (hr : R ≤ 2*N) :
    ∑ i ∈ Ioc L R, discWeight N i ≤ 2048 * (N : ℝ) := by
  calc
    _ ≤ ∑ i ∈ Ioc L R, W i^12 := sum_le_sum fun i hi =>
      discWeight_le (hl.trans_lt (mem_Ioc.mp hi).1)
    _ ≤ ∑ i ∈ Ioc 0 (2*N), W i^12 := by
      exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (Nat.zero_le _) hr)
        fun _ _ _ => by positivity
    _ ≤ _ := by
      have h := W_twelve (2*N) (by omega)
      push_cast at h
      linarith

theorem disc_double (N i : ℕ) : discWeight N i = (1:ℝ)/4 * discWeight (2*N) i := by
  unfold discWeight
  push_cast
  ring

theorem tail_moment (L N R : ℕ) (hN : 36 ≤ N) (hr : R ≤ N + L) :
    ∑ i ∈ Ioc N R, discWeight N i ≤ 4096 * (N : ℝ) := by
  induction L using Nat.strong_induction_on generalizing N with
  | h L ih =>
    by_cases e : R ≤ 2*N
    · linarith [part_moment hN le_rfl e]
    have hh := ih (R-2*N) (by omega) (2*N) (by omega) (by omega)
    push_cast at hh
    have eq : ∑ i ∈ Ioc (2*N) R, discWeight N i =
        1/4 * ∑ i ∈ Ioc (2*N) R, discWeight (2*N) i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => disc_double N i
    rw [← Ioc_union_Ioc_eq_Ioc (by omega : N ≤ 2*N) (by omega : 2*N ≤ R),
      sum_union (Ioc_disjoint_Ioc_of_le le_rfl), eq]
    linarith only [part_moment hN le_rfl (le_refl (2*N)),hh]

theorem purse_total {N R : ℕ} (hN : 36 ≤ N) (hR : N ≤ R) :
    ∑ i ∈ Ioc 0 R, purse N i ≤ 5120 * (N:ℝ) := by
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le N) hR,sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  have e : ∑ i ∈ Ioc 0 N, purse N i = ∑ i ∈ Ioc 0 N, W i^12 :=
    sum_congr rfl fun i hi => if_pos (mem_Ioc.mp hi).2
  have f : ∑ i ∈ Ioc N R, purse N i = ∑ i ∈ Ioc N R, discWeight N i :=
    sum_congr rfl fun i hi => if_neg (not_le.mpr (mem_Ioc.mp hi).1)
  rw [e,f]
  linarith [W_twelve N hN,tail_moment R N R hN (by omega)]

theorem Fills.purse_sum {a : ℕ → ℕ} (h : Fills a) {N : ℕ} (hN : 36 ≤ N) (n : ℕ) :
    ∑ j ∈ range n, purse N (a j) ≤ 5120 * (N:ℝ) := by
  let R := max N ((range n).sup a)
  apply le_trans _ (purse_total hN (le_max_left N ((range n).sup a)))
  rw [← sum_image h.inj.injOn]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => purse_nn _ _)
  intro i hi
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  exact mem_Ioc.mpr ⟨h.pos _,(le_sup hk).trans (le_max_right _ _)⟩

theorem point_young {N : ℕ} (hN : 0 < N) (i : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    t * W i^4 ≤ ((i:ℝ)/N)^2 + t^2 * purse N i := by
  unfold purse
  split
  next e =>
    apply le_add_of_nonneg_of_le (sq_nonneg _) _
    have p := one_W i
    exact mul_le_mul (le_self_pow₀ ht (by decide)) (pow_le_pow_right₀ p (by decide))
      (by positivity) (by positivity)
  next e =>
    have hn : (N:ℝ) ≠ 0 := by positivity
    have hi : (i:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt (not_le.mp e)).ne'
    have m : (i:ℝ)/N * (t * ((N:ℝ)/i) * W i^4) = t * W i^4 := by field_simp
    have q := sq_nonneg ((i:ℝ)/N - t * ((N:ℝ)/i) * W i^4)
    have p := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_W i) (show 8 ≤ 12 by decide))
      (show 0 ≤ t^2 * ((N:ℝ)/i)^2 by positivity)
    unfold discWeight
    nlinarith only [p,m,q,sq_nonneg ((i:ℝ)/N),sq_nonneg (t * ((N:ℝ)/i) * W i^4)]

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

theorem wall_W {a : ℕ → ℕ} (h : Fills a) (n : ℕ) :
    W (wall a n)^2 ≤ 1 + ∑ j ∈ earlier n, W (a j)^4 := by
  have hc := earlier_small n
  unfold wall
  rcases (show (earlier n).card = 0 ∨ (earlier n).card = 1 ∨ (earlier n).card = 2 by omega) with e|e|e
  · rw [card_eq_zero.mp e,prod_empty,W_one,sum_empty]
    norm_num
  · obtain ⟨i,hi⟩ := card_eq_one.mp e
    rw [hi,prod_singleton,sum_singleton]
    exact le_add_of_nonneg_of_le zero_le_one (pow_le_pow_right₀ (one_W _) (by decide))
  · obtain ⟨i,j,k,he⟩ := card_eq_two.mp e
    rw [he,prod_pair k,sum_pair k]
    have l := pow_le_pow_left₀ (W_pos _).le (W_mul (h.pos i) (h.pos j)) 2
    nlinarith only [l,sq_nonneg (W (a i)^2 - W (a j)^2),
      sq_nonneg (W (a i) * W (a j))]

def levels (a : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, W (a i)^4

def mass (a : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, ((a i : ℝ)/((n+36:ℕ):ℝ))^2

theorem mass_nn (a : ℕ → ℕ) (n : ℕ) : 0 ≤ mass a n := sum_nonneg fun _ _ => sq_nonneg _

theorem levels_nn (a : ℕ → ℕ) (n : ℕ) : 0 ≤ levels a n :=
  sum_nonneg fun _ _ => by positivity

theorem mass_from_levels {a : ℕ → ℕ} (h : Fills a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n, mass a n ≤ C * ((n : ℝ) + 4 * levels a n) := by
  obtain ⟨c,e,k⟩ := h.linearized
  refine ⟨c^2,one_le_pow₀ e,fun n => ?_⟩
  have point : ∀ i ∈ range n, ((a i:ℝ)/((n+36:ℕ):ℝ))^2 ≤
      c^2 * (1 + ∑ j ∈ earlier i, W (a j)^4) := by
    intro i hi
    have l : (a i:ℝ)/((n+36:ℕ):ℝ) ≤ c * W (wall a i) := by
      rw [div_le_iff₀ (by positivity), mul_right_comm]
      exact k i _ ((mem_range.mp hi).trans_le (by omega))
    exact (pow_le_pow_left₀ (by positivity) l 2).trans
      ((mul_pow _ _ _).le.trans (mul_le_mul_of_nonneg_left (wall_W h i) (sq_nonneg _)))
  apply (sum_le_sum point).trans
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (after_four (f := fun i => W (a i)^4) (fun _ => by positivity) n)) (sq_nonneg _)

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

/-- Uniform mean-square control of the labels and fourth moment of the odd Euler weights. -/
structure Budget (a : ℕ → ℕ) (D : ℝ) : Prop where
  pos : 1 ≤ D
  label : ∀ n, mass a n ≤ D * ((n:ℝ)+36)
  factor : ∀ n, levels a n ≤ D * ((n:ℝ)+36)

variable {a : ℕ → ℕ}

theorem Fills.budget (h : Fills a) : ∃ D : ℝ, Budget a D := by
  obtain ⟨C,c,hc⟩ := mass_from_levels h
  let t := 4*C+1
  have ht : 1 ≤ t := by unfold t; linarith
  let E := C + t^2*5120
  have hp : 1 ≤ E := by unfold E; nlinarith [sq_nonneg t]
  have k : ∀ n : ℕ, levels a n ≤ E*((n:ℝ)+36) := by
    intro n
    have e : t * levels a n ≤ mass a n + t^2 * (5120*((n+36:ℕ):ℝ)) := by
      have b := sum_le_sum (s := range n) fun i _ =>
        point_young (N := n+36) (by omega) (a i) ht
      rw [← mul_sum,sum_add_distrib,← mul_sum] at b
      exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (h.purse_sum (by omega : 36 ≤ n+36) n) (sq_nonneg _)))
    push_cast at e
    unfold E t at *
    linarith only [c,e,hc n]
  refine ⟨max E (C*(1+4*E)), hp.trans (le_max_left _ _), fun n => ?_, fun n =>
    (k n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  apply (hc n).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  linarith only [k n]

theorem Budget.paired {D : ℝ} (b : Budget a D) (n : ℕ) :
    ∑ j ∈ range n, (((a j:ℝ)/((n+36:ℕ):ℝ))^2 + W (a j)^2) ≤
      2*D*((n:ℝ)+36) := by
  rw [sum_add_distrib]
  have f : ∑ j ∈ range n, W (a j)^2 ≤ levels a n :=
    sum_le_sum fun j _ => pow_le_pow_right₀ (one_W _) (by decide)
  change mass a n + _ ≤ _
  linarith [b.label n,b.factor n]

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

def price (p : ℕ) : ℝ := 1 / ((p-1:ℕ):ℝ)

theorem price_nn (p : ℕ) : 0 ≤ price p := by unfold price; positivity

theorem price_eq {p : ℕ} (hp : 2 < p) :
    (factor p : ℝ) = 1 + price p := by
  have e : 1 ≤ p := by omega
  have h : (2:ℝ) < p := by exact_mod_cast hp
  simp only [factor,price,Rat.cast_div,Rat.cast_sub,Rat.cast_one,Rat.cast_natCast,
    Nat.cast_sub e,Nat.cast_one]
  have k : (p:ℝ)-1 ≠ 0 := by linarith
  field_simp
  ring

theorem price_bound {p : ℕ} (hp : 2 < p) : 1/(p:ℝ) ≤ price p := by
  unfold price
  exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < p-1 by omega)) (by gcongr; omega)

def tailP (K n : ℕ) := (factors n).filter (K < ·)

def tailW (K n : ℕ) : ℝ := ∑ p ∈ tailP K n, price p

theorem tailW_nn (K n : ℕ) : 0 ≤ tailW K n := sum_nonneg fun _ _ => price_nn _

theorem W_expand (n : ℕ) : W n = ∏ p ∈ factors n, (1 + price p) := by
  rw [W_formula]
  exact prod_congr rfl fun p hp => price_eq (odds_factors _ p hp).1

theorem tailW_le (K n : ℕ) : tailW K n ≤ W n := by
  rw [W_expand,prod_one_add_ordered]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => price_nn i))
  apply le_add_of_nonneg_of_le zero_le_one
  exact sum_le_sum fun p _ => le_mul_of_one_le_right (price_nn _) (one_le_prod fun i _ =>
    le_add_of_nonneg_right (price_nn i))

theorem tailW_mul (K : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    tailW K (m*n) ≤ tailW K m + tailW K n := by
  unfold tailW tailP
  rw [factor_union hm hn,filter_union,← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => price_nn _)

theorem Fills.wall_tail {a : ℕ → ℕ} (h : Fills a) (K n : ℕ) :
    tailW K (wall a n) ≤ ∑ j ∈ earlier n, tailW K (a j) := by
  unfold wall
  generalize earlier n = s
  induction s using Finset.induction_on with
  | empty =>
    simp [tailW,tailP, show factors 1 = ∅ by decide +kernel]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (tailW_mul K (h.pos i) (prod_pos (fun _ _ => h.pos _))).trans (add_le_add le_rfl ih)

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

theorem tail_sum (K R : ℕ) (hk : 1 ≤ K) :
    ∑ p ∈ Ioc K R, price p / p ≤ 1 / (K:ℝ) := by
  rcases le_or_gt K R with e|e
  · have t : ∑ p ∈ Ioc K R, price p / p = 1 / (K:ℝ) - 1 / (R:ℝ) := by
      induction R, e using Nat.le_induction with
      | base => simp
      | succ b hb ih =>
        rw [← Ioc_union_Ioc_eq_Ioc hb (Nat.le_succ b),
          sum_union (Ioc_disjoint_Ioc_of_le le_rfl), Nat.Ioc_succ_singleton, sum_singleton, ih]
        have h : 0 < (b:ℝ) := by exact_mod_cast hk.trans hb
        simp only [price,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
        field_simp
        ring
    rw [t]
    exact sub_le_self _ (by positivity)
  · rw [Ioc_eq_empty_of_le e.le, sum_empty]
    positivity

theorem count_dvd (n p : ℕ) (hp : 0 < p) :
    ((Ioc 0 n).filter (p ∣ ·)).card = n/p := by
  have eq := (sum_multiples (fun _ => 1) n p hp).symm
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc,tsub_zero] at eq
  exact_mod_cast eq

theorem tail_average (K R : ℕ) (hk : 1 ≤ K) :
    ∑ i ∈ Ioc 0 R, tailW K i ≤ (R : ℝ) * (1 / (K:ℝ)) := by
  calc
    _ ≤ ∑ i ∈ Ioc 0 R, ∑ p ∈ Ioc K R, if p ∣ i then price p else 0 := by
      refine sum_le_sum fun i hi => ?_
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => price_nn _)
      intro p hp
      obtain ⟨f,gt⟩ := mem_filter.mp hp
      obtain ⟨ip,ir⟩ := mem_Ioc.mp hi
      have k := (mem_factors ip).mp f
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt,(Nat.le_of_dvd ip k.2.2).trans ir⟩,k.2.2⟩
    _ ≤ R * ∑ p ∈ Ioc K R, price p / (p:ℝ) := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun p hp => ?_
      have h := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hp).1
      rw [← sum_filter,sum_const,count_dvd R p h,nsmul_eq_mul]
      have z : ((R / p:ℕ) : ℝ) ≤ (R:ℝ)/p := by
        apply (le_div_iff₀ (by positivity)).mpr
        exact_mod_cast Nat.div_mul_le_self _ _
      apply (mul_le_mul_of_nonneg_right z (price_nn p)).trans
      exact le_of_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (tail_sum K R hk) (by positivity)

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

variable {a : ℕ → ℕ} {D : ℝ}

theorem Budget.tail (b : Budget a D) (h : Fills a) {K M : ℕ}
    (hm : 0 < M) (hk : M^2 ≤ K) (n : ℕ) :
    (M : ℝ) * ∑ j ∈ range n, tailW K (a j) ≤ (1+2*D) * ((n:ℝ)+36) := by
  let R := M * (n+36)
  have kp : 1 ≤ K := (Nat.one_le_pow 2 M hm).trans hk
  have small : (M:ℝ) * ∑ j ∈ range n, (if a j ≤ R then tailW K (a j) else 0) ≤
      (n:ℝ)+36 := by
    rw [← sum_filter, ← sum_image h.inj.injOn]
    have sub : ((range n).filter (fun j => a j ≤ R)).image a ⊆ Ioc 0 R := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_Ioc.mpr ⟨h.pos j,(mem_filter.mp hj).2⟩
    apply (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg sub
      fun i _ _ => tailW_nn K i).trans (tail_average K R kp)) (Nat.cast_nonneg M)).trans
    have e : (M:ℝ)^2 ≤ K := by exact_mod_cast hk
    have u : (0:ℝ) < K := by exact_mod_cast kp
    unfold R
    push_cast
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right e (show (0:ℝ) ≤ n+36 by positivity)]
  have all : (M:ℝ) * ∑ j ∈ range n, tailW K (a j) ≤
      M * (∑ j ∈ range n, if a j ≤ R then tailW K (a j) else 0) +
      ∑ j ∈ range n, (((a j:ℝ)/((n+36:ℕ):ℝ))^2 + W (a j)^2) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    split
    next => exact le_add_of_nonneg_right (by positivity)
    next z =>
      have e : (M:ℝ) ≤ (a j:ℝ)/((n+36:ℕ):ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast (le_of_not_ge z)
      have l := mul_le_mul_of_nonneg_left (tailW_le K (a j)) (Nat.cast_nonneg M)
      nlinarith [mul_le_mul_of_nonneg_right e (W_pos (a j)).le,
        sq_nonneg ((a j:ℝ)/((n+36:ℕ):ℝ) - W (a j))]
  linarith only [small,all,b.paired n]

theorem Fills.tail_control (h : Fills a) (ε : ℝ) (he : 0 < ε) (lower : ℕ) :
    ∃ K ≥ lower, ∀ n : ℕ, ∑ j ∈ range n, tailW K (a j) ≤ ε * ((n:ℝ)+36) := by
  obtain ⟨d,b⟩ := h.budget
  obtain ⟨m,hm⟩ := exists_nat_gt ((1+2*d)/ε)
  have p := (div_lt_iff₀ he).mp hm
  have hm' : 0 < m := by
    by_contra! e
    rw [show m=0 by omega] at p
    norm_num at p
    linarith [b.pos]
  refine ⟨max lower (m^2), le_max_left _ _, fun n => ?_⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by exact_mod_cast hm')
  apply (b.tail h hm' (le_max_right _ _) n).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right p.le (by positivity)

theorem Fills.wall_control (h : Fills a) (ε : ℝ) (he : 0 < ε) (lower : ℕ) :
    ∃ K ≥ lower, ∀ n : ℕ, ∑ j ∈ range n, tailW K (wall a j) ≤ ε * ((n:ℝ)+36) := by
  obtain ⟨K,k,t⟩ := h.tail_control (ε/4) (by positivity) lower
  refine ⟨K,k,fun n => ?_⟩
  have b := (sum_le_sum (s := range n) fun j _ => h.wall_tail K j).trans
    (after_four (f := fun j => tailW K (a j)) (fun _ => tailW_nn _ _) n)
  linarith only [b,t n]

theorem Fills.sparse_charge (h : Fills a) (J : ℕ → Finset ℕ)
    (hj : Small fun n => ((J n).card : ℝ))
    (sub : ∀ n, J n ⊆ range n) :
    Small fun n => ∑ j ∈ J n, W (a j) := by
  obtain ⟨d,b⟩ := h.budget
  intro ε he
  have hd := b.pos
  let t := d/ε
  have tp : 0 < t := by unfold t; exact div_pos (by linarith) he
  have te : t*ε = d := div_mul_cancel₀ _ he.ne'
  obtain ⟨C,c,H⟩ := hj (ε/(2*t)) (by positivity)
  refine ⟨C*t + 36*ε,by positivity,fun n => ?_⟩
  have k : 2*t * ∑ j ∈ J n, W (a j) ≤
      (J n).card * t^2 + ∑ j ∈ J n, W (a j)^4 := by
    rw [mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    nlinarith only [sq_nonneg (W (a j) - t),pow_le_pow_right₀ (one_W (a j)) (show 2 ≤ 4 by decide)]
  have m := (sum_le_sum_of_subset_of_nonneg (sub n) (f := fun j => W (a j)^4)
    (fun _ _ _ => by positivity)).trans (b.factor n)
  have v := mul_le_mul_of_nonneg_right (H n) (sq_nonneg t)
  have z : ε/(2*t)*n*t^2 = ε*n*t/2 := by field_simp
  apply le_of_mul_le_mul_left _ (show 0<2*t by positivity)
  have m' : ∑ j ∈ J n, W (a j)^4 ≤ (t*ε)*((n:ℝ)+36) := by rw [te]; exact m
  nlinarith only [k,v,z,m',show 0 ≤ ε*n*t by positivity,show 0 ≤ t*ε by positivity]

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

theorem coprime_prod (q : ℕ) (s : Finset ℕ) (h : ∀ p ∈ s, Nat.Coprime q p) :
    Nat.Coprime q (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul_right
      (ih fun p hp => h p (mem_insert_of_mem hp))

/-- A stride preserves all small divisibility tests other than the distinguished prime. -/
structure Stride (q K U : ℕ) : Prop where
  prime : q.Prime
  odd : 2 < q
  large : q ≤ K
  step : 0 < U
  cop : Nat.Coprime q U
  use : ∀ p : ℕ, p.Prime → p ≤ K → p ≠ q → p ∣ U
  clear : ∀ p : ℕ, p.Prime → K < p → Nat.Coprime p U

theorem stride_exists {q K : ℕ} (hq : q.Prime) (ho : 2 < q) (hk : q ≤ K) :
    ∃ U, Stride q K U := by
  let V := (Ioc 0 K).filter fun p => p.Prime ∧ p ≠ q
  refine ⟨(∏ p ∈ V, p), hq,ho,hk, ?_, ?_, ?_, ?_⟩
  · exact prod_pos fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1
  · apply coprime_prod
    intro p hp
    obtain ⟨_,p',ne⟩ := mem_filter.mp hp
    exact hq.coprime_iff_not_dvd.mpr fun he =>
      ne (((Nat.dvd_prime p').mp he).resolve_left hq.ne_one).symm
  · intro p hp le ne
    exact dvd_prod_of_mem id (s := V) (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,le⟩,hp,ne⟩)
  · intro p hp lt
    apply coprime_prod
    intro i hi
    obtain ⟨e,_⟩ := mem_filter.mp hi
    exact hp.coprime_iff_not_dvd.mpr fun h =>
      (not_lt_of_ge ((Nat.le_of_dvd (mem_Ioc.mp e).1 h).trans (mem_Ioc.mp e).2)) lt

theorem chunks {S : Finset ℕ} {p D : ℕ} (hp : 0 < p)
    (hi : ∀ i ∈ S, i < D*p)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → p ∣ j-i) : S.card ≤ D := by
  have sep : ∀ i ∈ S, ∀ j ∈ S, i < j → i / p ≠ j / p := by
    intro i ei j ej lt eq
    have diff := Nat.le_of_dvd (by omega : 0 < j-i) (h i ei j ej lt.le)
    have a := Nat.div_mul_le_self i p
    have b := Nat.lt_mul_div_succ j hp
    rw [← eq, mul_add, mul_one, mul_comm p] at b
    omega
  have sub : S.image (· / p) ⊆ range D := by
    intro x hx
    obtain ⟨i,ei,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr (hi i ei))
  have inj : Set.InjOn (· / p) (S : Set ℕ) := by
    intro i ei j ej eq
    rcases lt_trichotomy i j with e|e|e
    · exact (sep i ei j ej e eq).elim
    · exact e
    exact (sep j ej i ei e eq.symm).elim
  simpa only [card_image_of_injOn inj,card_range] using card_le_card sub

def rejects (p U v M : ℕ) :=
  (range M).filter fun k => p ∣ v - U*(k+1)

def offsets (q U y D : ℕ) :=
  (range (D*q)).filter fun k => q ∣ y + U*(k+1)

theorem reject_count {p U v M : ℕ} (hp : p.Prime) (cop : Nat.Coprime p U)
    (hv : U*M ≤ v) :
    (rejects p U v M).card ≤ M/p+1 := by
  apply chunks hp.pos
  · intro k hk
    have e := Nat.lt_mul_div_succ M hp.pos
    rw [mul_comm] at e
    exact (mem_range.mp (mem_filter.mp hk).1).trans e
  intro i hi j hj ij
  have hj' := mem_range.mp (mem_filter.mp hj).1
  have step := Nat.mul_le_mul_left U (show j+1 ≤ M from hj')
  have eq : v - U*(i+1) - (v - U*(j+1)) = U*(j-i) := by
    rw [Nat.mul_sub]
    simp only [mul_add,mul_one] at step ⊢
    have := Nat.mul_le_mul_left U ij
    omega
  apply cop.dvd_of_dvd_mul_left
  rw [← eq]
  exact Nat.dvd_sub (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem Stride.offset_count {q K U : ℕ} (s : Stride q K U) (D y : ℕ) :
    (offsets q U y D).card ≤ D := by
  refine chunks s.prime.pos (fun k hk => mem_range.mp (mem_filter.mp hk).1) ?_
  intro i hi j hj ij
  have eq : y+U*(j+1)-(y+U*(i+1)) = U*(j-i) := by
    rw [Nat.mul_sub]
    simp only [mul_add,mul_one]
    omega
  apply s.cop.dvd_of_dvd_mul_left
  rw [← eq]
  exact Nat.dvd_sub (mem_filter.mp hj).2 (mem_filter.mp hi).2

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

/-- Allowed downward translations from a label `v` into a set of earlier values. -/
def land (U M : ℕ) (Y : Finset ℕ) (v : ℕ) :=
  (range M).filter fun k => U*(k+1) ≤ v ∧ v - U*(k+1) ∈ Y

theorem offset_upper {q K U : ℕ} (s : Stride q K U)
    (X Y : Finset ℕ) (D : ℕ) (hx : ∀ v ∈ X, q ∣ v) :
    ∑ v ∈ X, (land U (D*q) Y v).card ≤ Y.card*D := by
  have k : (X.sigma (land U (D*q) Y)).card ≤
      (Y.sigma fun y => offsets q U y D).card := by
    apply card_le_card_of_injOn (fun w => ⟨w.1-U*(w.2+1), w.2⟩)
    · rintro ⟨v,k⟩ hv
      obtain ⟨a,b⟩ := mem_sigma.mp hv
      change k ∈ land U (D*q) Y v at b
      obtain ⟨m,c,f⟩ := mem_filter.mp b
      exact mem_sigma.mpr ⟨f,mem_filter.mpr ⟨m,by
        change q ∣ v - U*(k+1) + U*(k+1)
        rw [Nat.sub_add_cancel c]
        exact hx _ a⟩⟩
    · rintro ⟨v,i⟩ x ⟨w,j⟩ y eq
      have a : U*(i+1) ≤ v := (mem_filter.mp (mem_sigma.mp x).2).2.1
      have b : U*(j+1) ≤ w := (mem_filter.mp (mem_sigma.mp y).2).2.1
      have e : i = j := congrArg (fun z : Sigma (fun _ : ℕ => ℕ) => z.2) eq
      have u : v - U*(i+1) = w - U*(j+1) := congrArg Sigma.fst eq
      subst j
      have : v = w := by omega
      subst w
      rfl
  rw [card_sigma,card_sigma] at k
  exact k.trans ((sum_le_card_nsmul _ _ D (fun y _ => s.offset_count D y)).trans
    (by simp))

theorem offset_indices {q K U : ℕ} (s : Stride q K U) {a : ℕ → ℕ}
    (h : Fills a) (S J : Finset ℕ) (D : ℕ) (hx : ∀ j ∈ J, q ∣ a j) :
    ∑ j ∈ J, ((land U (D*q) (S.image a) (a j)).card : ℝ) ≤ (S.card:ℝ)*D := by
  have eq := offset_upper s (J.image a) (S.image a) D (by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact hx j hj)
  rw [sum_image h.inj.injOn,card_image_of_injective _ h.inj] at eq
  exact_mod_cast eq

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

def Respect (C : ℕ → Prop) : Prop :=
  ∀ x y : ℕ, x%2 = y%2 → C x → C y

def group (a : ℕ → ℕ) (C : ℕ → Prop) (n : ℕ) := (range n).filter fun j => C (a j)

def obstructions (K U M w v : ℕ) :=
  (tailP K w).biUnion fun p => rejects p U v M

variable {q K U : ℕ} {a : ℕ → ℕ} {C : ℕ → Prop}

theorem Stride.residue (s : Stride q K U) {v k : ℕ} (hv : U*(k+1) ≤ v) :
    v%2 = (v-U*(k+1))%2 := by
  have a := s.odd
  have b := s.large
  obtain ⟨m,e⟩ := s.use 2 Nat.prime_two (by omega) (by omega)
  rw [e,mul_assoc] at hv ⊢
  omega

theorem Stride.land_or_block (s : Stride q K U) (h : Fills a) (hc : Respect C)
    {M n j k : ℕ} (hj : j < n) (h4 : 4 ≤ j) (cj : C (a j)) (dq : q ∣ a j)
    (big : U*M+1 < a j) (hk : k ∈ range M) :
    k ∈ land U M ((group a C n).image a) (a j) ∪ obstructions K U M (wall a j) (a j) := by
  have le := Nat.mul_le_mul_left U (show k+1 ≤ M from mem_range.mp hk)
  let v := a j - U*(k+1)
  have pos : 1 < v := by unfold v; omega
  have lt : v < a j := Nat.sub_lt (h.pos _) (Nat.mul_pos s.step (by omega))
  rw [mem_union]
  by_cases good : ∀ i ∈ earlier j, Nat.Coprime v (a i)
  · left
    obtain ⟨i,hi,ei⟩ := h.forced h4 pos lt good
    have ci : C (a i) := ei.symm ▸ hc (a j) v (s.residue (by omega)) cj
    exact mem_filter.mpr ⟨hk, by omega, mem_image.mpr
      ⟨i,mem_filter.mpr ⟨mem_range.mpr (lt_trans hi hj),ci⟩,ei⟩⟩
  right
  push Not at good
  obtain ⟨i,hi,b⟩ := good
  obtain ⟨p,pr,pv,pi⟩ := Nat.Prime.not_coprime_iff_dvd.mp b
  have nt : ¬ p ∣ a j := fun m =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pr,m,pi⟩) (h.shares hi)
  have gt : K < p := by
    by_contra! small
    have ne : p ≠ q := fun e => nt (e.symm ▸ dq)
    have e := dvd_mul_of_dvd_left (s.use p pr small ne) (k+1)
    apply nt
    have t : v + U*(k+1) = a j := Nat.sub_add_cancel (by omega)
    exact t ▸ (dvd_add pv e)
  have high := s.large
  have pp := s.odd
  have pf : p ∈ factors (wall a j) := (mem_factors (h.wall_pos _)).mpr
    ⟨by omega,pr,dvd_trans pi (dvd_prod_of_mem a hi)⟩
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨pf,gt⟩,mem_filter.mpr ⟨hk,pv⟩⟩

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

variable {q K U : ℕ} {a : ℕ → ℕ} {C : ℕ → Prop}

theorem Stride.block_price (s : Stride q K U) (w : ℕ) {v M : ℕ} (big : U*M ≤ v) :
    ((obstructions K U M w v).card : ℝ) ≤
      M * tailW K w + err w := by
  have card : (↑(tailP K w).card : ℝ) ≤ err w := by
    have k : (tailP K w).card ≤ error w :=
      (card_filter_le _ _).trans Nat.lt_two_pow_self.le
    unfold err
    exact_mod_cast k
  have hi : (obstructions K U M w v).card ≤ ∑ p ∈ tailP K w, (rejects p U v M).card :=
    card_biUnion_le
  have r : ((obstructions K U M w v).card : ℝ) ≤
      ∑ p ∈ tailP K w, ((rejects p U v M).card : ℝ) := by exact_mod_cast hi
  refine r.trans ?_
  calc
    _ ≤ ∑ p ∈ tailP K w, ((M:ℝ) * price p + 1) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hf,gt⟩ := mem_filter.mp hp
      obtain ⟨ho,pr⟩ := odds_factors w p hf
      have l := reject_count pr (s.clear p pr gt) big
      have e : ((rejects p U v M).card : ℝ) ≤ ((M / p:ℕ) : ℝ)+1 := by exact_mod_cast l
      have k : ((M / p:ℕ) : ℝ) ≤ (M:ℝ)/p := by
        apply (le_div_iff₀ (by exact_mod_cast pr.pos : 0 < (p:ℝ))).mpr
        exact_mod_cast Nat.div_mul_le_self _ _
      rw [div_eq_mul_one_div] at k
      exact e.trans (add_le_add (k.trans (mul_le_mul_of_nonneg_left (price_bound ho)
        (by positivity))) le_rfl)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
      exact add_le_add le_rfl card

theorem Stride.price_one (s : Stride q K U) (h : Fills a) (hc : Respect C)
    {M n j : ℕ} (hj : j < n) (cj : C (a j)) (dq : q ∣ a j) :
    (M : ℝ) ≤ (land U M ((group a C n).image a) (a j)).card +
        (M:ℝ)*tailW K (wall a j) + err (wall a j) +
        (M:ℝ)*digit (a j ≤ U*M+5) := by
  by_cases z : a j ≤ U*M+5
  · have u := one_err (wall a j)
    have k := tailW_nn K (wall a j)
    rw [show digit (a j ≤ U*M+5) = 1 by simp [digit,z],mul_one]
    exact le_add_of_nonneg_left (by positivity)
  have h4 : 4 ≤ j := by
    by_contra! b
    rw [h.initial j b] at z
    omega
  have b : range M ⊆ land U M ((group a C n).image a) (a j) ∪
      obstructions K U M (wall a j) (a j) :=
    fun _ hk => s.land_or_block h hc hj h4 cj dq (by omega) hk
  have t := (card_le_card b).trans (card_union_le _ _)
  rw [card_range] at t
  have t' : (M:ℝ) ≤ (land U M ((group a C n).image a) (a j)).card +
      ((obstructions K U M (wall a j) (a j)).card : ℝ) := by exact_mod_cast t
  linarith only [t',s.block_price (wall a j) (M := M) (v := a j) (by omega),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (digit_nn (a j ≤ U*M+5))]

theorem sum_digit_eq {S : Finset ℕ} (P : ℕ → Prop) [DecidablePred P] :
    ∑ i ∈ S, digit (P i) = ((S.filter P).card : ℝ) := by
  calc
    _ = ∑ i ∈ S, if P i then (1:ℝ) else 0 := by
      exact sum_congr rfl fun i _ => by by_cases e : P i <;> simp [digit,e]
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem Fills.low_count (h : Fills a) (J : Finset ℕ) (m : ℕ) :
    ∑ j ∈ J, digit (a j ≤ m) ≤ (m:ℝ) := by
  have t : (J.filter (fun j => a j ≤ m)).image a ⊆ Ioc 0 m := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_Ioc.mpr ⟨h.pos _,(mem_filter.mp hj).2⟩
  have k := card_le_card t
  rw [card_image_of_injective _ h.inj,Nat.card_Ioc,tsub_zero] at k
  rw [sum_digit_eq (fun j => a j ≤ m)]
  exact_mod_cast k

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

def marked (a : ℕ → ℕ) (C : ℕ → Prop) (q j : ℕ) := C (a j) ∧ q ∣ a j

def defect (a : ℕ → ℕ) (C : ℕ → Prop) (q n : ℕ) : ℝ :=
  (q:ℝ) * tally (marked a C q) n - tally (fun j => C (a j)) n

variable {q K U : ℕ} {a : ℕ → ℕ} {C : ℕ → Prop}

theorem Stride.shift (s : Stride q K U) (h : Fills a) (hc : Respect C) (D n : ℕ) :
    (D:ℝ)*defect a C q n ≤
      (D:ℝ)*q * ((∑ j ∈ range n, tailW K (wall a j)) + (U:ℝ)*D*q + 5) +
      ∑ j ∈ range n, err (wall a j) := by
  let J := (range n).filter (marked a C q)
  let Y := group a C n
  let M := D*q
  have b := sum_le_sum (s := J) fun j hj =>
    s.price_one (M := M) h hc (mem_range.mp (mem_filter.mp hj).1)
      (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at b
  have u := offset_indices s h Y J D (fun j hj => (mem_filter.mp hj).2.2)
  have lo := h.low_count J (U*M+5)
  have r := sum_le_sum_of_subset_of_nonneg (f := fun j => tailW K (wall a j))
    (show J ⊆ range n from filter_subset _ _) (fun _ _ _ => tailW_nn _ _)
  have f := sum_le_sum_of_subset_of_nonneg (f := fun j => err (wall a j))
    (show J ⊆ range n from filter_subset _ _)
    (fun _ _ _ => zero_le_one.trans (one_err _))
  have w : (J.card : ℝ) * M ≤ (Y.card:ℝ) * D +
      M * (∑ j ∈ range n, tailW K (wall a j)) + (∑ j ∈ range n, err (wall a j)) +
      M * ((U * M+5:ℕ) : ℝ) := by
    refine b.trans (add_le_add (add_le_add (add_le_add u ?_) f) ?_)
    · exact mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg _)
  have d : defect a C q n = (q:ℝ) * J.card - (Y.card:ℝ) := by
    rw [defect,tally_eq,tally_eq]
    rfl
  unfold M at w
  push_cast at w
  rw [d]
  linarith only [w]

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

variable {q K U : ℕ} {a : ℕ → ℕ} {C : ℕ → Prop}

theorem Fills.err_sum (h : Fills a) (ε : ℝ) (he : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n : ℕ,
      ∑ j ∈ range n, err (wall a j) ≤ (n : ℝ) * (ε * n + R) := by
  obtain ⟨R,r,k⟩ := h.small_error (b := 1) (by decide) (by decide) ε he
  refine ⟨R,r,fun n => ?_⟩
  have le : ∀ j ∈ range n, err (wall a j) ≤ ε * n + R := by
    intro j hj
    have m := k j
    simp only [one_mul] at m
    apply m.trans
    have e := (mem_range.mp hj).le
    gcongr
  simpa [mul_add] using sum_le_card_nsmul _ _ _ le

theorem Stride.divide (s : Stride q K U) (h : Fills a) (hc : Respect C)
    {L n : ℕ} (hl : 0 < L) {t r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (h1 : ∑ j ∈ range n, tailW K (wall a j) ≤ t * ((n:ℝ)+36))
    (h2 : ∑ j ∈ range n, err (wall a j) ≤ (n : ℝ)*(r*n+R)) :
    defect a C q n ≤
      (q:ℝ)*(t*((n:ℝ)+36) + U*((n:ℝ)/L + 1)*q + 5) + L*(r*n+R) := by
  let D := n/L+1
  have hp : 0 < (D:ℝ) := by exact_mod_cast (show 0<D from Nat.succ_pos _)
  have hn : (n:ℝ) ≤ D*(L:ℝ) := by
    have e := Nat.lt_mul_div_succ n hl
    rw [mul_comm] at e
    exact_mod_cast e.le
  have hd : (D:ℝ) ≤ (n:ℝ)/L + 1 := by
    unfold D
    push_cast
    gcongr
    exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self _ _)
  apply le_of_mul_le_mul_left _ hp
  apply (s.shift h hc D n).trans
  rw [mul_add (D:ℝ) (q*_ : ℝ),← mul_assoc,← mul_assoc (D:ℝ) (L:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity))) le_rfl) (by positivity))
    (h2.trans (mul_le_mul_of_nonneg_right hn (by positivity)))

theorem Fills.shift_bound (h : Fills a) (hq : q.Prime) (ho : 2 < q) (hc : Respect C) :
    Small (defect a C q) := by
  intro ε he
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  let t := ε/(3*q)
  have tp : 0 < t := by unfold t; positivity
  obtain ⟨k,hk,ht⟩ := h.wall_control t tp q
  obtain ⟨u,s⟩ := stride_exists hq ho hk
  obtain ⟨L,le⟩ := exists_nat_gt (3*(q:ℝ)*u*q/ε)
  have lp : 0 < (L:ℝ) := lt_of_le_of_lt (by positivity) le
  let r := ε/(3*L)
  have rp : 0 < r := by unfold r; positivity
  obtain ⟨R,p,er⟩ := h.err_sum r rp
  refine ⟨q*(t*36+(u:ℝ)*q+5) + L*R, by positivity, fun n => ?_⟩
  apply (s.divide h hc (by exact_mod_cast lp : 0 < L) rp.le p (ht n) (er n)).trans
  have e : (q:ℝ) * t = ε/3 := by unfold t; field_simp
  have f : (L:ℝ) * r = ε/3 := by unfold r; field_simp
  have g : (q:ℝ)*u*q/L ≤ ε/3 := by
    rw [div_le_iff₀ lp]
    linarith only [(div_lt_iff₀ he).mp le]
  have k1 := mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α:=ℝ) n)
  have k2 := congrArg (fun x : ℝ => x * n) e
  have k3 := congrArg (fun x : ℝ => x * n) f
  simp only [div_eq_mul_inv] at k1 ⊢
  linarith only [k1,k2,k3]

theorem Fills.prime_count (h : Fills a) (hq : q.Prime) (ho : 2 < q) :
    Small fun n => (q : ℝ) * tally (fun j => q ∣ a j) n - n := by
  have h1 := h.shift_bound hq ho (C := fun _ => True) (fun _ _ _ _ => trivial)
  change Small (fun n => defect a (fun _ => True) q n) at h1
  unfold defect marked at h1
  simpa [ show ∀ n, tally (fun _ => True) n = n by intro n; simp [tally_eq]]
    using h1

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

def divisible (a : ℕ → ℕ) (p n : ℕ) := p ∣ a n

def second (a : ℕ → ℕ) (p q n : ℕ) := ¬ p ∣ a n ∧ q ∣ a n

def Rich (a : ℕ → ℕ) (b : ℕ) := ∀ R : ℕ, ∃ n, 4 ≤ n ∧ R < a n ∧ b ∣ a n

variable {a : ℕ → ℕ} {p q : ℕ}

theorem Fills.beyond (h : Fills a) (v : ℕ) :
    ∃ T : ℕ, ∀ n, T ≤ n → 4 ≤ n ∧ v < a n := by
  obtain ⟨k,hk⟩ := ((Set.finite_Iic v).preimage h.inj.injOn).bddAbove
  refine ⟨k+4, fun n hn => ⟨by omega,?_⟩⟩
  by_contra! e
  exact (show k<n by omega).not_ge (hk (show n ∈ a ⁻¹' Set.Iic v from e))

theorem Fills.separate (h : Fills a) (hp : p.Prime) {i j : ℕ} (e : parent i j)
    (hj : 4 ≤ j) (hi : p ∣ a i) : ¬p ∣ a j :=
  fun u => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,u,hi⟩)
    (h.shares (mem_earlier.mpr ⟨hj,e⟩))

theorem Fills.missing (h : Fills a) {b : ℕ} (hb : 1 < b) (k : ¬ Rich a b) :
    ∃ v : ℕ, 1 < b^v ∧ ∀ i, a i ≠ b^v := by
  unfold Rich at k
  push Not at k
  obtain ⟨R,r⟩ := k
  let v := R+6
  have m : R+6 < b^v := Nat.lt_pow_self hb
  refine ⟨v,by omega,fun i ei => ?_⟩
  rcases lt_or_ge i 4 with e|e
  · rw [h.initial _ e] at ei
    omega
  exact r i e (by omega) (ei.symm ▸ dvd_pow_self b (by unfold v; omega))

theorem Fills.mark_pair (h : Fills a) (hp : p.Prime) (hq : q.Prime)
    (k : ¬ Rich a (p*q)) :
    ∃ T, Marking (divisible a p) (second a p q) T := by
  have h2 := hp.two_le
  have h3 := hq.two_le
  obtain ⟨v,hv,absent⟩ := h.missing (by nlinarith : 1 < p*q) k
  obtain ⟨T,t⟩ := h.beyond ((p*q)^v)
  refine ⟨T,fun _ hi z => z.1 hi,fun e hn => h.separate hp e hn,
    fun e hn b z => h.separate hq e hn b.2 z.2,fun n hn => ?_⟩
  obtain ⟨seed,big⟩ := t n hn
  by_contra! c
  have cop : ∀ i ∈ earlier n, Nat.Coprime ((p*q)^v) (a i) := by
    intro i hi
    have u := c i (mem_earlier.mp hi).2
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_mul_iff_left,hp.coprime_iff_not_dvd,hq.coprime_iff_not_dvd]
    unfold divisible second at u
    tauto
  obtain ⟨i,_,ei⟩ := h.forced seed hv big cop
  exact absent i ei

end

end CoprimeSpiral

/- Two-prime support, local weights, and ranks of labels prime to six. -/

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

theorem Small.impossible {f : ℕ → ℝ} (s : Small f) {δ : ℝ} (hd : 0 < δ)
    (e : ∀ n, δ*n ≤ f n) : False := by
  obtain ⟨M,hM⟩ := s.strict (δ/2) (by positivity)
  specialize hM (M+1) (by omega)
  have m := (e _).trans hM
  have v : (0:ℝ) < ((M+1:ℕ):ℝ) := by positivity
  nlinarith

abbrev evenTag (a : ℕ → ℕ) := divisible a 2
abbrev tripleTag (a : ℕ → ℕ) := second a 2 3
abbrev unitTag (a : ℕ → ℕ) := plain (evenTag a) (tripleTag a)
abbrev openTag (a : ℕ → ℕ) := free (evenTag a) (tripleTag a)
abbrev Grid (a : ℕ → ℕ) (T : ℕ) := Marking (evenTag a) (tripleTag a) T

theorem unitTag_iff (a : ℕ → ℕ) (i : ℕ) :
    unitTag a i ↔ ¬ 2 ∣ a i ∧ ¬ 3 ∣ a i := by
  unfold unitTag plain evenTag tripleTag divisible second
  tauto

theorem Fills.odd_thirds {a : ℕ → ℕ} (h : Fills a) {T : ℕ} (m : Grid a T) :
    Small fun n => 2 * tally (tripleTag a) n - tally (unitTag a) n := by
  let C := fun v : ℕ => ¬ 2 ∣ v
  have s : Respect C := by
    intro x y e
    unfold C
    rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,e]
    exact id
  have t := h.shift_bound Nat.prime_three (by decide) s
  refine t.below fun n => ?_
  have k : tally (fun j => C (a j)) n + tally (evenTag a) n = n := by
    unfold tally
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ range n, (1:ℝ) := by
        refine sum_congr rfl fun i _ => ?_
        by_cases d : 2 ∣ a i <;> simp [dInd,digit,C,evenTag,divisible,d] <;> omega
      _ = _ := by simp
  change 2 * tally (tripleTag a) n - tally (unitTag a) n ≤
    (↑(3:ℕ) : ℝ) * tally (tripleTag a) n - tally (fun j => C (a j)) n
  push_cast
  have c : tally (evenTag a) n + tally (tripleTag a) n + tally (unitTag a) n = n :=
    m.split_count n
  linarith only [k,c]

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

variable {a : ℕ → ℕ} {T : ℕ}

theorem Fills.half_units (h : Fills a) (m : Grid a T) :
    Small fun n => (n:ℝ) - 2 * tally (unitTag a) n := by
  refine (m.quarter.add ((h.odd_thirds m).mul (c := 2) (by norm_num))).below fun n => ?_
  linarith

theorem Fills.even_upper (h : Fills a) (m : Grid a T) :
    Small fun n => 2 * tally (evenTag a) n - tally (unitTag a) n := by
  refine ((m.quarter.mul (c := 2) (by norm_num)).add
    ((h.odd_thirds m).mul (c := 3) (by norm_num))).below fun n => ?_
  have e : tally (evenTag a) n + tally (tripleTag a) n + tally (unitTag a) n = n :=
    m.split_count n
  change _ ≤ 2*((n:ℝ) - 4*tally (tripleTag a) n) +
    3 * (2*tally (tripleTag a) n - tally (unitTag a) n)
  linarith only [e]

theorem Fills.quarter_free (h : Fills a) (m : Grid a T) :
    Small fun n => (n:ℝ) - 4 * tally (openTag a) n := by
  have e : Small (fun n => tally (unitTag a) n - tally (openTag a) n - tally (evenTag a) n) :=
    m.free_bound
  refine (((h.half_units m).add ((h.even_upper m).mul (c := 2) (by norm_num))).add
    (e.mul (c := 4) (by norm_num))).below fun n => ?_
  linarith

theorem Fills.unit_lower (h : Fills a) (m : Grid a T) :
    ∃ N : ℕ, ∀ j ≥ N, (j:ℝ) ≤ 3*tally (unitTag a) j := by
  obtain ⟨N,hN⟩ := (h.half_units m).strict (1/3) (by norm_num)
  exact ⟨N,fun j hj => by linarith only [hN j hj]⟩

theorem Small.sum {S : Finset ℕ} {f : ℕ → ℕ → ℝ}
    (h : ∀ p ∈ S, Small (f p)) : Small fun n => ∑ p ∈ S, f p n := by
  induction S using Finset.induction_on with
  | empty => simpa using Small.const 0
  | @insert p s hp ih =>
    simp only [sum_insert hp]
    exact (h p (mem_insert_self _ _)).add (ih (fun i hi => h _ (mem_insert_of_mem hi)))

theorem Small.slope {f : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → Small (fun n => f n - ε*n)) : Small f := by
  intro ε he
  obtain ⟨C,p,k⟩ := h (ε/2) (by positivity) (ε/2) (by positivity)
  exact ⟨C,p,fun n => by linarith only [k n]⟩

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

def linePrimes (K : ℕ) := (Ioc 3 K).filter Nat.Prime

def tailPrice (p : ℕ) : ℝ := price p / p

theorem price_nneg (p : ℕ) : 0 ≤ tailPrice p := div_nonneg (price_nn p) (by positivity)

theorem price_step (k : ℕ) : tailPrice (2*k+5) ≤
    1 / (2 * (2 * (k:ℝ) + 3)) - 1 / (2 * (2 * ((k+1:ℕ):ℝ) + 3)) := by
  unfold tailPrice price
  rw [show 2*k+5-1 = 2*k+4 by omega]
  push_cast
  field_simp
  nlinarith [Nat.cast_nonneg (α:=ℝ) k]

theorem bill_cap (K : ℕ) : ∑ p ∈ linePrimes K, tailPrice p ≤ (1:ℝ)/6 := by
  let f := fun i : ℕ => 2*i+5
  have sub : linePrimes K ⊆ (range K).image f := by
    intro p hp
    obtain ⟨l,hq⟩ := mem_filter.mp hp
    rw [mem_Ioc] at l
    obtain ⟨m,e⟩ := hq.odd_of_ne_two (by omega)
    exact mem_image.mpr ⟨m-2,mem_range.mpr (by omega),by unfold f; omega⟩
  apply (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => price_nneg p)).trans
  rw [sum_image (show Set.InjOn f (↑(range K) : Set ℕ) by intro i _ j _ h; unfold f at h; omega)]
  have k := sum_le_sum (s := range K) fun i _ => price_step i
  let v (i : ℕ) := 1 / (2 * (2 * (i:ℝ) + 3))
  apply k.trans
  change (∑ i ∈ range K, (v i - v (i+1))) ≤ _
  rw [sum_range_sub']
  have hv : 0 ≤ v K := by unfold v; positivity
  exact (sub_le_self _ hv).trans (by norm_num [v])

def bill (K v : ℕ) : ℝ :=
  ∑ p ∈ linePrimes K, price p * digit (p ∣ v)

theorem bill_split {n : ℕ} (hn : 0 < n) (K : ℕ) :
    tailW 3 n ≤ bill K n + tailW K n := by
  let s := (tailP 3 n).filter (· ≤ K)
  have eq : tailW 3 n = ∑ p ∈ s, price p + ∑ p ∈ (tailP 3 n).filter (¬ · ≤ K), price p :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  rw [eq]
  apply add_le_add
  · have q : s ⊆ linePrimes K := by
      intro p hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      obtain ⟨x,y⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨y,b⟩,(odds_factors _ _ x).2⟩
    unfold bill
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg q (fun i _ _ =>
      mul_nonneg (price_nn _) (digit_nn _)))
    apply le_of_eq
    refine sum_congr rfl fun p hp => ?_
    have e := (mem_factors hn).mp (mem_filter.mp (mem_filter.mp hp).1).1
    simp [digit,e.2.2]
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => price_nn _)
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp a).1,not_le.mp b⟩

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

variable {a : ℕ → ℕ}

theorem per_prime (h : Fills a) {p : ℕ} (hp : p.Prime) (ho : 2 < p) :
    Small fun n =>
      (∑ j ∈ range n, price p * digit (p ∣ a j)) - (n:ℝ) * tailPrice p := by
  refine ((h.prime_count hp ho).mul (price_nneg p)).below fun n => ?_
  rw [← mul_sum]
  change price p * tally (fun j => p ∣ a j) n - _ ≤ _
  have e : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold tailPrice
  apply le_of_eq
  field_simp

theorem Fills.finite_bill (h : Fills a) (K : ℕ) :
    Small fun n => (∑ j ∈ range n, bill K (a j)) - (n:ℝ)/6 := by
  have s := Small.sum (S := linePrimes K)
    (f := fun p n => (∑ j ∈ range n, price p * digit (p ∣ a j)) - (n:ℝ) * tailPrice p)
    (fun p hp => per_prime h (mem_filter.mp hp).2
      (lt_trans (by decide : 2 < 3) (mem_Ioc.mp (mem_filter.mp hp).1).1))
  refine s.below fun n => ?_
  unfold bill
  rw [sum_comm,sum_sub_distrib,← mul_sum]
  have g := mul_le_mul_of_nonneg_left (bill_cap K) (Nat.cast_nonneg (α := ℝ) n)
  linarith only [g]

theorem Fills.cost_total (h : Fills a) :
    Small fun n => (∑ j ∈ range n, tailW 3 (a j)) - (n:ℝ)/6 := by
  apply Small.slope
  intro ε he
  obtain ⟨K,_,k⟩ := h.tail_control ε he 3
  refine ((h.finite_bill K).add (Small.const (36*ε))).below fun n => ?_
  have t := sum_le_sum (s := range n) fun j _ => bill_split (h.pos j) K
  rw [sum_add_distrib] at t
  linarith only [t,k n]

theorem Fills.grid_cost (h : Fills a) {T : ℕ} (m : Grid a T) :
    Small fun n => (∑ j ∈ plains (evenTag a) (tripleTag a) n, tailW 3 (wall a j)) -
      (n:ℝ)/6 := by
  let J := fun n => range n ∩ fringe T n
  have sp : Small fun n => ((J n).card : ℝ) := (fringe_small T).below
    (fun n => by exact_mod_cast (card_le_card (show J n ⊆ fringe T n from inter_subset_right)))
  have e := h.sparse_charge J sp (fun _ => inter_subset_left)
  refine (h.cost_total.add (e.mul (c := 4) (by norm_num))).below fun n => ?_
  have w := (sum_le_sum (s := plains (evenTag a) (tripleTag a) n)
    (fun j _ => h.wall_tail 3 j)).trans
    (m.transfer_cost (f := fun i => tailW 3 (a i)) (fun _ => tailW_nn _ _) n)
  have c := sum_le_sum (s := J n) (fun i _ => tailW_le 3 (a i))
  unfold J at *
  linarith only [w,c]

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

def weightAbove (w : ℕ) : ℝ := ∏ p ∈ tailP 3 w, (1 + price p)

theorem weightAbove_pos (w : ℕ) : 0 < weightAbove w :=
  prod_pos fun _ _ => add_pos_of_pos_of_nonneg one_pos (price_nn _)

theorem weight_three {b w : ℕ} (hb : b = 3 ∨ b = 6) (hw : 0 < w) :
    2 * W (b*w) = 3 * weightAbove w := by
  have pos : 0 < b := by omega
  have f : factors b = {3} := by rcases hb with rfl|rfl <;> decide +kernel
  have eq : factors (b*w) = insert 3 (tailP 3 w) := by
    rw [factor_union pos hw,f]
    ext p
    simp only [mem_union,mem_singleton,mem_insert,tailP,mem_filter]
    by_cases h : p ∈ factors w
    · have := (odds_factors _ p h).1
      by_cases e : p = 3
      · simp [e]
      have v : 3 < p := by omega
      simp [h,v]
    · simp [h]
  rw [W_expand,eq,prod_insert (by simp [tailP]),← weightAbove]
  norm_num [price]
  ring

theorem unit_of_candidate {t v j : ℕ} (ht : 0 < t) (dj : j ∈ candidates t v)
    {p : ℕ} (pp : p.Prime) (pd : p ∣ t) : ¬p ∣ j := by
  have k := (candidate_properties ht dj).2.2.2
  exact pp.coprime_iff_not_dvd.mp (k.symm.of_dvd_left pd)

variable {a : ℕ → ℕ}

theorem Fills.ordinary (h : Fills a) {n : ℕ} (hn : 4 ≤ n) :
    (a n:ℝ) ≤ 3 * weightAbove (wall a n) *
      (tally (unitTag a) n + 2 * err (6*wall a n) + 3) := by
  have hp := h.wall_pos n
  have p : 0 < 6*wall a n := by positivity
  rw [← weight_three (Or.inr rfl) hp]
  refine h.basic hn p (dvd_mul_left _ _) ?_
  intro j _ dj
  rw [unitTag_iff]
  exact ⟨unit_of_candidate p dj Nat.prime_two (dvd_mul_of_dvd_left (by decide) _),
    unit_of_candidate p dj Nat.prime_three (dvd_mul_of_dvd_left (by decide) _)⟩

theorem Fills.favored (h : Fills a) {n : ℕ} (hn : 4 ≤ n) (op : openTag a n) :
    (a n:ℝ) ≤ 3 * weightAbove (wall a n) *
      (tally (evenTag a) n + 2 * err (3*wall a n) + 3) := by
  have hp := h.wall_pos n
  have p : 0 < 3*wall a n := by positivity
  have odd : ¬ 2 ∣ 3*wall a n := by
    apply Nat.prime_two.coprime_iff_not_dvd.mp
    apply Nat.Coprime.mul_right (by decide)
    unfold wall
    have l : ∀ j ∈ earlier n, Nat.Coprime 2 (a j) := fun j hj =>
      Nat.prime_two.coprime_iff_not_dvd.mpr (op.2 j hj)
    generalize earlier n = s at l ⊢
    clear op
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [prod_insert hj]
      exact (l j (mem_insert_self _ _)).mul_right (ih fun i hi => l i (mem_insert_of_mem hi))
  rw [← weight_three (Or.inl rfl) hp]
  refine h.basic hn p (dvd_mul_left _ _) ?_
  intro j _ dj
  have x := (candidate_properties p dj).2.2.1
  change 2 ∣ a j
  omega

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

def seat (a : ℕ → ℕ) (j : ℕ) := tally (unitTag a) j + 1

def boost (a : ℕ → ℕ) (j : ℕ) : ℝ := if openTag a j then 2 else 1

theorem seat_pos (a : ℕ → ℕ) (j : ℕ) : 0 < seat a j :=
  add_pos_of_nonneg_of_pos (tally_pos _ _) one_pos

theorem boost_pos (a : ℕ → ℕ) (j : ℕ) : 0 < boost a j := by
  unfold boost
  split <;> norm_num

variable {a : ℕ → ℕ} {T : ℕ}

theorem Fills.ratio (h : Fills a) (m : Grid a T) {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, ∀ j ≥ L, boost a j * a j ≤
      3 * weightAbove (wall a j) * ((1+ε)*seat a j) := by
  obtain ⟨N,u⟩ := h.unit_lower m
  have g : Small (fun j => 2*tally (evenTag a) j - tally (unitTag a) j +
      4*err (3*wall a j) + 6) :=
    ((h.even_upper m).add ((h.small_error (b := 3) (by decide) (by decide)).mul
      (by norm_num : (0:ℝ) ≤ 4))).add (Small.const _)
  have k : Small (fun j => 2*err (6*wall a j) + 3) :=
    ((h.small_error (b := 6) (by decide) (by decide)).mul
      (by norm_num : (0:ℝ) ≤ 2)).add (Small.const _)
  obtain ⟨R,r⟩ := g.strict (ε/3) (by positivity)
  obtain ⟨S,s⟩ := k.strict (ε/3) (by positivity)
  refine ⟨N+R+S+4, fun j hj => ?_⟩
  have low := mul_le_mul_of_nonneg_left (u j (by omega)) he.le
  have hn : 4 ≤ j := by omega
  have wp : 0 ≤ 3 * weightAbove (wall a j) :=
    mul_nonneg (by norm_num) (weightAbove_pos _).le
  unfold boost seat
  split
  next e =>
    apply (mul_le_mul_of_nonneg_left (h.favored hn e) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ wp
    linarith only [low,r j (by omega),he]
  next =>
    rw [one_mul]
    apply (h.ordinary hn).trans
    apply mul_le_mul_of_nonneg_left _ wp
    linarith only [low,s j (by omega),he]

theorem Fills.unit_seat {a : ℕ → ℕ} (h : Fills a) {i : ℕ} (u : unitTag a i) :
    1 ≤ a i / 3 := by
  have b := h.two i
  obtain ⟨e,l⟩ := (unitTag_iff _ _).mp u
  omega

theorem quotient_inj {a : ℕ → ℕ} (h : Fills a) (N : ℕ) :
    Set.InjOn (fun i => a i / 3) (↑(plains (evenTag a) (tripleTag a) N) : Set ℕ) := by
  intro i hi j hj e
  obtain ⟨p,q⟩ := (unitTag_iff a i).mp (mem_filter.mp hi).2
  obtain ⟨r,s⟩ := (unitTag_iff a j).mp (mem_filter.mp hj).2
  apply h.inj
  dsimp only at e
  omega

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

theorem sum_positive_ranks (S : Finset ℕ) (g : ℝ → ℝ)
    (mono : ∀ x y : ℝ, 0 < x → x ≤ y → g x ≤ g y)
    (hs : ∀ i ∈ S, 0 < i) :
    ∑ k ∈ range S.card, g ((k:ℝ)+1) ≤ ∑ i ∈ S, g i := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have an : a ∉ s := fun e => (ha _ e).false
    have u := ih (fun i e => hs _ (mem_insert_of_mem e))
    have g1 : insert a s ⊆ Ioc 0 a := by
      intro i hi
      exact mem_Ioc.mpr ⟨hs i hi, by
        rcases mem_insert.mp hi with rfl|h
        · exact le_rfl
        exact (ha _ h).le⟩
    have d := card_le_card g1
    rw [card_insert_of_notMem an,Nat.card_Ioc,tsub_zero] at d
    rw [card_insert_of_notMem an,sum_range_succ,sum_insert an,add_comm (g a)]
    exact add_le_add u (mono _ _ (by positivity) (by exact_mod_cast d))

def unitsAt (a : ℕ → ℕ) (N : ℕ) := plains (evenTag a) (tripleTag a) N

theorem mem_units {a : ℕ → ℕ} {j N : ℕ} :
    j ∈ unitsAt a N ↔ j < N ∧ unitTag a j := by
  simp only [unitsAt,plains,mem_filter,mem_range,unitTag]

theorem seats_sum (a : ℕ → ℕ) (g : ℝ → ℝ) (N : ℕ) :
    ∑ j ∈ unitsAt a N, g (seat a j) =
      ∑ k ∈ range (unitsAt a N).card, g ((k:ℝ)+1) := by
  induction N with
  | zero => simp [unitsAt,plains]
  | succ n ih =>
    by_cases u : unitTag a n
    · have e : unitsAt a (n+1) = insert n (unitsAt a n) := by
        ext i
        rw [mem_units,mem_insert,mem_units]
        by_cases h : i = n
        · subst i
          simp [u]
        have l : i < n+1 ↔ i < n := by omega
        simp [h,l]
      have k : n ∉ unitsAt a n := by simp [mem_units]
      rw [e,card_insert_of_notMem k,sum_insert k,sum_range_succ,ih,add_comm]
      have c : seat a n = ((unitsAt a n).card:ℝ)+1 := by
        rw [seat,tally_eq]
        rfl
      simp only [c]
    · have e : unitsAt a (n+1) = unitsAt a n := by
        ext i
        rw [mem_units,mem_units]
        by_cases h : i = n
        · subst i; simp [u]
        rw [show i < n+1 ↔ i < n by omega]
      rw [e,ih]

theorem Fills.sorted {a : ℕ → ℕ} (h : Fills a) (g : ℝ → ℝ)
    (mono : ∀ x y : ℝ, 0 < x → x ≤ y → g x ≤ g y) (N : ℕ) :
    ∑ j ∈ unitsAt a N, g (seat a j) ≤ ∑ j ∈ unitsAt a N, g ((a j:ℝ)/3) := by
  let S := (unitsAt a N).image (fun j => a j/3)
  have inj : Set.InjOn (fun i => a i/3) (↑(unitsAt a N) : Set ℕ) := quotient_inj h N
  have n : S.card = (unitsAt a N).card := card_image_of_injOn inj
  rw [seats_sum,← n]
  have pos : ∀ k ∈ S, 0 < k := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact h.unit_seat (mem_units.mp hj).2
  apply (sum_positive_ranks S g mono pos).trans
  unfold S
  rw [sum_image inj]
  refine sum_le_sum fun i hi => mono _ _ ?_ ?_
  · exact_mod_cast (show 0 < a i/3 from h.unit_seat (mem_units.mp hi).2)
  · rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self (a i) 3

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

theorem Small.late_sum (S : ℕ → Finset ℕ) (sub : ∀ n, S n ⊆ range n)
    (f : ℕ → ℝ) (h : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, i ∈ S (i+1) → f i ≤ ε)
    (compatible : ∀ n, ∀ i ∈ S n, i ∈ S (i+1)) :
    Small fun n => ∑ i ∈ S n, f i := by
  intro ε he
  obtain ⟨N,k⟩ := h ε he
  let g (i : ℕ) := if i < N then |f i| else 0
  have nn : ∀ i, 0 ≤ g i := by
    intro i
    unfold g
    split <;> simp
  refine ⟨∑ i ∈ range N, g i, sum_nonneg (fun _ _ => nn _), fun n => ?_⟩
  have l : ∑ i ∈ S n, g i ≤ ∑ i ∈ range N, g i := by
    calc
      _ = ∑ i ∈ (S n).filter (· < N), g i := by
        rw [sum_filter]
        refine sum_congr rfl fun i _ => ?_
        by_cases u : i < N <;> simp [u,g]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_range.mpr (mem_filter.mp hi).2) fun i _ _ => nn _
  calc
    _ ≤ ∑ i ∈ S n, (ε + g i) := by
      refine sum_le_sum fun i hi => ?_
      by_cases u : i < N
      · rw [show g i = |f i| from if_pos u]
        exact (le_abs_self _).trans (le_add_of_nonneg_left he.le)
      exact (k i (by omega) (compatible n i hi)).trans (le_add_of_nonneg_right (nn _))
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm]
      have z : ((S n).card : ℝ) ≤ n := by
        exact_mod_cast ((card_le_card (sub n)).trans (card_range n).le)
      exact add_le_add (mul_le_mul_of_nonneg_left z he.le) l

theorem free_tally (a : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ unitsAt a n, digit (openTag a j) = tally (openTag a) n := by
  rw [sum_digit_eq (openTag a),tally_eq]
  have e : (unitsAt a n).filter (openTag a) = (range n).filter (openTag a) := by
    ext i
    rw [mem_filter,mem_filter,mem_units,mem_range]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩
  rw [e]

end

end CoprimeSpiral

/- Logarithmic comparison and completion of the two-prime case. -/

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

theorem log_two_strict : (2:ℝ)/3 < Real.log 2 := by
  have k := Real.log_le_sub_one_of_pos (x := ((47:ℝ)/46)⁻¹) (by norm_num)
  rw [Real.log_inv] at k
  have e : ((47:ℝ)/46)^32 ≤ 2 := by norm_num
  have g := Real.log_le_log (by positivity) e
  rw [Real.log_pow] at g
  norm_num at k g
  linarith

theorem log_weight (w : ℕ) : Real.log (weightAbove w) ≤ tailW 3 w := by
  unfold weightAbove tailW
  rw [Real.log_prod (fun i _ => (add_pos_of_pos_of_nonneg one_pos (price_nn i)).ne')]
  refine sum_le_sum fun i _ => ?_
  have k := Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg one_pos (price_nn i))
  linarith

theorem log_boost (a : ℕ → ℕ) (j : ℕ) :
    Real.log (boost a j) = Real.log 2 * digit (openTag a j) := by
  by_cases e : openTag a j <;> simp [boost,digit,e]

def loss (a : ℕ → ℕ) (i : ℕ) :=
  Real.log ((a i:ℝ)/3) - Real.log (seat a i) + Real.log 2 * digit (openTag a i) -
    tailW 3 (wall a i)

variable {a : ℕ → ℕ} {T : ℕ}

theorem Fills.late_loss (h : Fills a) (m : Grid a T) (ε : ℝ) (he : 0 < ε) :
    ∃ N, ∀ j ≥ N, loss a j ≤ ε := by
  obtain ⟨N,k⟩ := h.ratio m he
  refine ⟨N, fun j hj => ?_⟩
  have pa : 0 < (a j:ℝ) := by exact_mod_cast h.pos j
  have b := boost_pos a j
  have w := weightAbove_pos (wall a j)
  have r := seat_pos a j
  have e := Real.log_le_log (show 0 < boost a j * (a j:ℝ) from mul_pos b pa) (k j hj)
  rw [Real.log_mul b.ne' pa.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) w.ne', Real.log_mul (by positivity) r.ne',log_boost] at e
  unfold loss
  rw [Real.log_div pa.ne' (by norm_num)]
  linarith only [e, log_weight (wall a j),
    Real.log_le_sub_one_of_pos (show 0 < 1+ε by positivity)]

end

end CoprimeSpiral

open Finset OMA.S_oeis_a257338

namespace CoprimeSpiral

noncomputable section
open scoped Classical

open PrimeAverage

variable {a : ℕ → ℕ} {T : ℕ}

theorem Fills.loss_sum (h : Fills a) (m : Grid a T) :
    Small fun n => ∑ j ∈ unitsAt a n, loss a j := by
  apply Small.late_sum (fun n => unitsAt a n) (fun _ => filter_subset _ _)
  · intro ε he
    obtain ⟨N,k⟩ := h.late_loss m ε he
    exact ⟨N,fun j hj _ => k j hj⟩
  · exact fun n i hi => mem_units.mpr ⟨Nat.lt_succ_self _,(mem_units.mp hi).2⟩

theorem Fills.tight (h : Fills a) (m : Grid a T) :
    Small fun n => Real.log 2 * tally (openTag a) n - (n:ℝ)/6 := by
  have s : Small fun n => (∑ j ∈ unitsAt a n, tailW 3 (wall a j)) - (n:ℝ)/6 :=
    h.grid_cost m
  refine ((h.loss_sum m).add s).below fun n => ?_
  have e := h.sorted Real.log (fun _ _ k l => Real.log_le_log k l) n
  unfold loss
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, free_tally]
  linarith only [e]

theorem Fills.not_grid (h : Fills a) (m : Grid a T) : False := by
  have b := (h.quarter_free m).mul (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have d := (h.tight m).mul (by norm_num : (0:ℝ) ≤ 4)
  apply (b.add d).impossible (δ := Real.log 2 - 2/3) (sub_pos.mpr log_two_strict)
  intro n
  linarith

/-- Unbounded occurrence of multiples of 6. -/
theorem Fills.six (h : Fills a) : Rich a 6 := by
  by_contra e
  obtain ⟨T,m⟩ := h.mark_pair Nat.prime_two Nat.prime_three e
  exact h.not_grid m

end

end CoprimeSpiral

theorem OMA.solution : OMA.R_oeis_a257338_R1.H1 := by
  intro a h
  exact CoprimeSpiral.Fills.six h
