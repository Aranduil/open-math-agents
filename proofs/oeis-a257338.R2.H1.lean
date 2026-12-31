import OMAReductions.R_oeis_a257338_R2

-- Credit: @ordinarybob
-- Adapted from proofs/oeis-a257338.R1.H1.lean by @yxchen-leo (Apache-2.0 / MIT,
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a257338.R1.H1.lean),
-- reusing the odd-prime twelfth-moment sieve, spiral geometry (`after_four`), and
-- second-moment / tail-weight budget (`Fills.small_error`, `Fills.wall_control`),
-- together with the subquadratic factor-count bound derived from `Fills.small_error`.

/-!
# Proof of oeis-a257338.R2.H1

We establish the three analytical and geometric bounds for the four-arm coprime spiral `a`:
1. Tail reciprocal prime weight bound on earlier neighbors `w n`:
   `∑ j ∈ range n, ∑ p ∈ (P j).filter (K < ·), 1 / ((p - 1 : ℕ) : ℝ) ≤ ε * (n + 36)`
   via the twelfth-moment odd-prime weight sieve and mean-square label budget (`Fills.wall_control`).
2. Subquadratic aggregate odd-prime-factor count on earlier neighbors:
   `∑ j ∈ range n, ((P j).card : ℝ) ≤ n * (ε * n + R)`,
   proved directly from `k ≤ 2 ^ k` and `Fills.small_error` (`(2 ^ (P j).card : ℝ) ≤ ε * j + R`).
3. Degree-four transfer inequality on the spiral (`after_four`):
   `∑ i ∈ range n, ∑ j ∈ earlier i, f j ≤ 4 * ∑ j ∈ range n, f j` for `f ≥ 0`.
-/

namespace OMA.P_oeis_a257338_R2_H1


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

theorem moment_start : moment 36 ≤ 1024 * (1 - 18 / 36) := by
  have he : oddPrimes 36 = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31} := by decide +kernel
  rw [moment, he]
  decide +kernel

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

theorem turn_unique {r s d e i j : ℕ} (hd : d < 4) (he : e < 4)
    (hi : i ≤ 2*r) (hj : j ≤ 2*s)
    (h : turn e ((j : ℤ) - s) s = turn d ((i : ℤ) - r) r) :
    r = s ∧ d = e ∧ i = j := by
  interval_cases d <;> interval_cases e <;> dsimp only [turn] at h <;>
    simp only [Prod.mk.injEq] at h <;> omega

theorem position_injective : Function.Injective position := by
  intro n m h
  obtain ⟨r,d,i,hd,hi,rfl⟩ := cell_cover m
  obtain ⟨s,e,j,he,hj,rfl⟩ := cell_cover n
  rw [cell_pos _ _ _ hi, cell_pos _ _ _ hj] at h
  obtain ⟨rfl,rfl,rfl⟩ := turn_unique hd he hi hj h
  rfl

theorem turn_near {r s d e i j : ℕ} (hd : d < 4) (he : e < 4)
    (hr : 0 < r) (hi : i ≤ 2*r) (hj : j ≤ 2*s)
    (hs : s ≤ r) (hij : s = r → j ≤ i)
    (h : Adjacent (turn e ((j : ℤ) - s) s) (turn d ((i : ℤ) - r) r)) :
    (s = r ∧ e = d ∧ j + 1 = i) ∨
    (s + 1 = r ∧ e = d ∧ j + 1 = i) ∨
    (s + 1 = r ∧ e = (d+3)%4 ∧ j = 2*s ∧ i = 0) ∨
    (s = r ∧ e = (d+1)%4 ∧ j = 0 ∧ i = 2*r) := by
  rw [adjacent_test] at h
  rcases lt_or_eq_of_le hs with hlt | rfl
  · interval_cases d <;> interval_cases e <;> simp [turn] at h ⊢ <;> omega
  · have hji := hij rfl
    interval_cases d <;> interval_cases e <;> simp [turn] at h ⊢ <;> omega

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

end CoprimeSpiral

namespace CoprimeSpiral
open Finset OMA.S_oeis_a257338
noncomputable section
open scoped Classical

theorem after_four {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ earlier i, f j ≤ 4 * ∑ j ∈ range n, f j := by
  rw [after_sum (N := n) (S := range n) (Subset.refl _) f,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast after_small _ _) (hf i)

end

end CoprimeSpiral

namespace CoprimeSpiral
open Finset OMA.S_oeis_a257338
noncomputable section
open scoped Classical

def tally (C : ℕ → Prop) (n : ℕ) : ℝ := (((range n).filter C).card : ℝ)

theorem tally_eq (C : ℕ → Prop) (n : ℕ) :
    tally C n = (((range n).filter C).card : ℝ) := rfl

def Small (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, f n ≤ ε * n + C

open PrimeAverage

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


theorem Fills.wall_card_subquadratic {a : ℕ → ℕ} (h : Fills a) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ∀ n : ℕ,
      ∑ j ∈ range n, ((factors (wall a j)).card : ℝ) ≤ (n : ℝ) * (ε * (n : ℝ) + R) := by
  intro ε hε
  obtain ⟨R, hR, hbound⟩ := h.small_error (b := 1) (by decide) (by decide) ε hε
  refine ⟨R, hR, fun n => ?_⟩
  calc
    ∑ j ∈ range n, ((factors (wall a j)).card : ℝ)
        ≤ ∑ _j ∈ range n, (ε * (n : ℝ) + R) := by
          refine sum_le_sum fun j hj => ?_
          have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_range.mp hj).le
          have hpow : ((factors (wall a j)).card : ℝ) ≤ (2 ^ (factors (wall a j)).card : ℝ) := by
            exact_mod_cast Nat.lt_two_pow_self.le
          have herr : (2 ^ (factors (wall a j)).card : ℝ) = err (1 * wall a j) := by
            simp [err, PrimeAverage.error]
          have hsm := hbound j
          nlinarith
    _ = (n : ℝ) * (ε * (n : ℝ) + R) := by
          simp [sum_const, nsmul_eq_mul]
          ring

end
end CoprimeSpiral

end OMA.P_oeis_a257338_R2_H1

theorem OMA.solution : OMA.R_oeis_a257338_R2.H1 := by
  classical
  intro a ha
  have hF : OMA.P_oeis_a257338_R2_H1.CoprimeSpiral.Fills a := ha
  have hearl : ∀ m : ℕ,
      (Finset.range m).filter (fun i => 4 ≤ m ∧
        OMA.S_oeis_a257338.Adjacent (OMA.S_oeis_a257338.position i) (OMA.S_oeis_a257338.position m)) =
      OMA.P_oeis_a257338_R2_H1.CoprimeSpiral.earlier m := by
    intro m
    ext j
    simp [OMA.P_oeis_a257338_R2_H1.CoprimeSpiral.earlier]
  have hwall : ∀ m : ℕ,
      (∏ i ∈ (Finset.range m).filter (fun i => 4 ≤ m ∧
        OMA.S_oeis_a257338.Adjacent (OMA.S_oeis_a257338.position i) (OMA.S_oeis_a257338.position m)), a i) =
      OMA.P_oeis_a257338_R2_H1.CoprimeSpiral.wall a m := by
    intro m
    rw [hearl m]
    rfl
  have hP : ∀ m : ℕ,
      ((Finset.Ioc 2 (∏ i ∈ (Finset.range m).filter (fun i => 4 ≤ m ∧
        OMA.S_oeis_a257338.Adjacent (OMA.S_oeis_a257338.position i) (OMA.S_oeis_a257338.position m)), a i)).filter
        Nat.Prime).filter (· ∣ (∏ i ∈ (Finset.range m).filter (fun i => 4 ≤ m ∧
        OMA.S_oeis_a257338.Adjacent (OMA.S_oeis_a257338.position i) (OMA.S_oeis_a257338.position m)), a i)) =
      OMA.P_oeis_a257338_R2_H1.PrimeAverage.factors (OMA.P_oeis_a257338_R2_H1.CoprimeSpiral.wall a m) := by
    intro m
    rw [hwall m]
    ext p
    simp [OMA.P_oeis_a257338_R2_H1.PrimeAverage.factors,
      OMA.P_oeis_a257338_R2_H1.PrimeAverage.select,
      OMA.P_oeis_a257338_R2_H1.PrimeAverage.oddPrimes]
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε B
    obtain ⟨K, hKB, hK⟩ := hF.wall_control ε hε B
    refine ⟨K, hKB, fun n => ?_⟩
    have heq :
        (∑ j ∈ Finset.range n,
          ∑ p ∈ (((Finset.Ioc 2 (∏ i ∈ (Finset.range j).filter (fun i => 4 ≤ j ∧
            OMA.S_oeis_a257338.Adjacent (OMA.S_oeis_a257338.position i) (OMA.S_oeis_a257338.position j)), a i)).filter
            Nat.Prime).filter (· ∣ (∏ i ∈ (Finset.range j).filter (fun i => 4 ≤ j ∧
            OMA.S_oeis_a257338.Adjacent (OMA.S_oeis_a257338.position i) (OMA.S_oeis_a257338.position j)), a i))).filter
            (K < ·), 1 / ((p - 1 : ℕ) : ℝ)) =
        ∑ j ∈ Finset.range n,
          OMA.P_oeis_a257338_R2_H1.CoprimeSpiral.tailW K
            (OMA.P_oeis_a257338_R2_H1.CoprimeSpiral.wall a j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hP j]
      simp only [OMA.P_oeis_a257338_R2_H1.CoprimeSpiral.tailW,
        OMA.P_oeis_a257338_R2_H1.CoprimeSpiral.tailP,
        OMA.P_oeis_a257338_R2_H1.CoprimeSpiral.price]
    simpa only [heq] using hK n
  · intro ε hε
    obtain ⟨R, hR, hRbound⟩ := hF.wall_card_subquadratic ε hε
    refine ⟨R, hR, fun n => ?_⟩
    have heq :
        (∑ j ∈ Finset.range n,
          ((((Finset.Ioc 2 (∏ i ∈ (Finset.range j).filter (fun i => 4 ≤ j ∧
            OMA.S_oeis_a257338.Adjacent (OMA.S_oeis_a257338.position i) (OMA.S_oeis_a257338.position j)), a i)).filter
            Nat.Prime).filter (· ∣ (∏ i ∈ (Finset.range j).filter (fun i => 4 ≤ j ∧
            OMA.S_oeis_a257338.Adjacent (OMA.S_oeis_a257338.position i) (OMA.S_oeis_a257338.position j)), a i))).card : ℝ)) =
        ∑ j ∈ Finset.range n,
          ((OMA.P_oeis_a257338_R2_H1.PrimeAverage.factors
            (OMA.P_oeis_a257338_R2_H1.CoprimeSpiral.wall a j)).card : ℝ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hP j]
    simpa only [heq] using hRbound n
  · intro f hf n
    have heq :
        (∑ i ∈ Finset.range n,
          ∑ j ∈ (Finset.range i).filter (fun j => 4 ≤ i ∧
            OMA.S_oeis_a257338.Adjacent (OMA.S_oeis_a257338.position j) (OMA.S_oeis_a257338.position i)), f j) =
        ∑ i ∈ Finset.range n, ∑ j ∈ OMA.P_oeis_a257338_R2_H1.CoprimeSpiral.earlier i, f j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hearl i]
    simpa only [heq] using OMA.P_oeis_a257338_R2_H1.CoprimeSpiral.after_four hf n
