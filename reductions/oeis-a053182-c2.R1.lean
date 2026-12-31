import OMAStatements.S_oeis_a053182_c2

-- Reduction oeis-a053182-c2.R1
-- Credit: @Rahpaka
-- Source: https://oeis.org/A053182

/-!
A Buchstab decomposition for primes p with p² + p + 1 prime.

For p ≡ 2 (mod 3), every prime divisor r of p² + p + 1 is 1 modulo 3.
First exclude divisors with r^8 < X. For each later prime r, count the
remaining p ≥ r hit by r and missed by every earlier prime. This stops
exactly at the square root cutoff because p² < p² + p + 1 < (p+1)².

The common comparison level is (2X / (3k)) times the finite product of
(q-3)/(q-1) over the initial sieve primes, with denominators cleared.
The two bounds are hypotheses. The counting identity uses neither bound.
-/

namespace OMA.R_oeis_a053182_c2_R1

open Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3c6f63d4c02f75ee90340a1181dd76345bdf61d4/reductions/oeis-a372457.R1.lean#L31-L77 (via LTS Wiki)
lemma prime_dvd_sq_add_add_one_mod_three {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hdvd : p ∣ k ^ 2 + k + 1) : p % 3 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := by
    rintro rfl
    have := Nat.dvd_iff_mod_eq_zero.mp hdvd
    have hmod : ((k % 2) ^ 2 + k % 2 + 1) % 2 = 0 := by
      simpa [Nat.add_mod, Nat.pow_mod] using this
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · simp [h0] at hmod
    · simp [h1] at hmod
  have hz : ((k : ZMod p) ^ 2 + (k : ZMod p) + 1) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (k ^ 2 + k + 1) p).mpr hdvd
    simpa using this
  have hcube : (k : ZMod p) ^ 3 = 1 := by
    have hmul : ((k : ZMod p) - 1) * ((k : ZMod p) ^ 2 + (k : ZMod p) + 1) = (k : ZMod p) ^ 3 - 1 := by
      ring
    rw [hz, mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  have hne1 : (k : ZMod p) ≠ 1 := by
    intro hk1
    rw [hk1] at hz
    have h3 : ((3 : ℕ) : ZMod p) = 0 := by
      norm_num at hz ⊢
      exact hz
    have hp_dvd_3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    exact hp3 ((Nat.dvd_prime Nat.prime_three).mp hp_dvd_3 |>.resolve_left hp.ne_one)
  have hk_ne0 : (k : ZMod p) ≠ 0 := by
    intro hk0
    rw [hk0] at hz
    norm_num at hz
  let u : (ZMod p)ˣ := Units.mk0 (k : ZMod p) hk_ne0
  have hu3 : u ^ 3 = 1 := by
    ext; simpa [u] using hcube
  have hu1 : u ≠ 1 := by
    intro h
    apply hne1
    simpa [u] using congrArg Units.val h
  have hord : orderOf u = 3 :=
    orderOf_eq_prime hu3 hu1
  have hdvd_card : 3 ∣ p - 1 := by
    rw [← hord, ← ZMod.card_units p]
    exact orderOf_dvd_card
  have hp_ge : 3 < p := by
    have := hp.two_le
    omega
  omega

/-- Initial sieve lower bound on arbitrarily large dyadic intervals. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K,
    let X : ℕ := 2 ^ k
    let Q := (range X).filter fun q => q.Prime ∧ q % 3 = 1 ∧ q ^ 8 < X
    let I := (Ico X (2 * X)).filter fun p => p.Prime ∧ p % 3 = 2
    2 * X * (∏ q ∈ Q, (q - 3)) <
      3 * k * (∏ q ∈ Q, (q - 1)) *
      #(I.filter fun p => ∀ q : ℕ, q.Prime → q % 3 = 1 → q ^ 8 < X → ¬ q ∣ p ^ 2 + p + 1)

/-- Eventually the sum of the counts removed at later primes is at most the same level. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let X : ℕ := 2 ^ k
    let Q := (range X).filter fun q => q.Prime ∧ q % 3 = 1 ∧ q ^ 8 < X
    let I := (Ico X (2 * X)).filter fun p => p.Prime ∧ p % 3 = 2
    let T := (range (2 * X)).filter fun r => r.Prime ∧ r % 3 = 1 ∧ X ≤ r ^ 8
    3 * k * (∏ q ∈ Q, (q - 1)) *
      (∑ r ∈ T, #(I.filter fun p =>
        r ≤ p ∧ r ∣ p ^ 2 + p + 1 ∧
        ∀ q : ℕ, q.Prime → q % 3 = 1 → q < r → ¬ q ∣ p ^ 2 + p + 1)) ≤
      2 * X * (∏ q ∈ Q, (q - 3))

lemma divisor_class {p r : ℕ} (hp : p % 3 = 2) (hr : r.Prime)
    (hd : r ∣ p ^ 2 + p + 1) : r % 3 = 1 := by
  refine prime_dvd_sq_add_add_one_mod_three hr ?_ hd
  rintro rfl
  have h := Nat.dvd_iff_mod_eq_zero.mp hd
  rw [Nat.add_mod, Nat.add_mod (p ^ 2), Nat.pow_mod, hp] at h
  norm_num at h

lemma composite_iff (p : ℕ) (hp : p.Prime) :
    ¬(p ^ 2 + p + 1).Prime ↔ (p ^ 2 + p + 1).minFac ≤ p := by
  constructor
  · intro hc
    have hs := Nat.minFac_sq_le_self (by have := hp.two_le; omega) hc
    by_contra! h
    have hl := Nat.pow_le_pow_left (show p + 1 ≤ (p ^ 2 + p + 1).minFac from h) 2
    nlinarith [hp.two_le]
  · intro h hprime
    rw [hprime.minFac_eq] at h
    omega

lemma initial_iff {p X : ℕ} (hp : p % 3 = 2) :
    (∀ q : ℕ, q.Prime → q % 3 = 1 → q ^ 8 < X → ¬ q ∣ p ^ 2 + p + 1) ↔
    X ≤ (p ^ 2 + p + 1).minFac ^ 8 := by
  have hr := Nat.minFac_prime (show p ^ 2 + p + 1 ≠ 1 by omega)
  have hd := Nat.minFac_dvd (p ^ 2 + p + 1)
  constructor
  · intro h
    exact le_of_not_gt fun hlt => h _ hr (divisor_class hp hr hd) hlt hd
  · intro h q hq _ hlt hdiv
    exact hlt.not_ge (h.trans (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hq.two_le hdiv) 8))

lemma first_hit_iff {p r : ℕ} (hp : p % 3 = 2) (hr : r.Prime) :
    (r ∣ p ^ 2 + p + 1 ∧
      ∀ q : ℕ, q.Prime → q % 3 = 1 → q < r → ¬ q ∣ p ^ 2 + p + 1) ↔
    (p ^ 2 + p + 1).minFac = r := by
  have hm := Nat.minFac_prime (show p ^ 2 + p + 1 ≠ 1 by omega)
  have hd := Nat.minFac_dvd (p ^ 2 + p + 1)
  constructor
  · rintro ⟨hdiv, h⟩
    exact le_antisymm (Nat.minFac_le_of_dvd hr.two_le hdiv)
      (le_of_not_gt fun hlt => h _ hm (divisor_class hp hm hd) hlt hd)
  · rintro rfl
    exact ⟨hd, fun q hq _ hlt hdiv => hlt.not_ge (Nat.minFac_le_of_dvd hq.two_le hdiv)⟩

/-- Each composite surviving the initial sieve occurs in exactly one later summand. -/
lemma count_split (X : ℕ) :
    let I := (Ico X (2 * X)).filter fun p => p.Prime ∧ p % 3 = 2
    let T := (range (2 * X)).filter fun r => r.Prime ∧ r % 3 = 1 ∧ X ≤ r ^ 8;
    #(I.filter fun p => (p ^ 2 + p + 1).Prime) +
      (∑ r ∈ T, #(I.filter fun p =>
        r ≤ p ∧ r ∣ p ^ 2 + p + 1 ∧
        ∀ q : ℕ, q.Prime → q % 3 = 1 → q < r → ¬ q ∣ p ^ 2 + p + 1)) =
    #(I.filter fun p => ∀ q : ℕ, q.Prime → q % 3 = 1 → q ^ 8 < X → ¬ q ∣ p ^ 2 + p + 1) := by
  intro I T
  let P (p : ℕ) := (p ^ 2 + p + 1).Prime
  let f (p : ℕ) := (p ^ 2 + p + 1).minFac
  let S := I.filter fun p => ∀ q : ℕ, q.Prime → q % 3 = 1 → q ^ 8 < X → ¬ q ∣ p ^ 2 + p + 1
  let C := S.filter fun p => ¬ P p
  have hprime : S.filter P = I.filter P := by
    unfold S
    rw [filter_filter]
    refine filter_congr fun p hp => and_iff_right_of_imp fun h => ?_
    obtain ⟨hI, _, hmod⟩ := mem_filter.mp hp
    rw [initial_iff hmod, Nat.Prime.minFac_eq h]
    have hx := (mem_Ico.mp hI).1
    exact (show X ≤ p ^ 2 + p + 1 by omega).trans (Nat.le_self_pow (by decide) _)
  have hc (p : ℕ) : p ∈ C ↔ p ∈ I ∧ X ≤ f p ^ 8 ∧ f p ≤ p := by
    unfold C S
    rw [mem_filter, mem_filter, and_assoc]
    refine and_congr_right fun hp => ?_
    obtain ⟨_, hpp, hmod⟩ := mem_filter.mp hp
    exact and_congr (initial_iff hmod) (composite_iff p hpp)
  have hmap : (C : Set ℕ).MapsTo f T := by
    intro p hp
    obtain ⟨hi, hx, hle⟩ := (hc p).mp hp
    obtain ⟨hI, hpp, hmod⟩ := mem_filter.mp hi
    have hr : (f p).Prime := Nat.minFac_prime (by have := hpp.two_le; omega)
    exact mem_filter.mpr ⟨mem_range.mpr (hle.trans_lt (mem_Ico.mp hI).2), hr,
      divisor_class hmod hr (Nat.minFac_dvd _), hx⟩
  have h := card_filter_add_card_filter_not (s := S) P
  change #(S.filter P) + #C = #S at h
  rw [hprime, card_eq_sum_card_fiberwise hmap] at h
  refine Eq.trans ?_ h
  apply congrArg (fun a => #(I.filter P) + a)
  apply sum_congr rfl
  intro r hr
  obtain ⟨_, hrp, _, hx⟩ := mem_filter.mp hr
  apply congrArg Finset.card
  ext p
  rw [mem_filter (s := C), mem_filter (s := I), hc]
  by_cases hpi : p ∈ I
  · have hmod := (mem_filter.mp hpi).2.2
    rw [first_hit_iff hmod hrp]
    change (p ∈ I ∧ r ≤ p ∧ f p = r) ↔ (p ∈ I ∧ X ≤ f p ^ 8 ∧ f p ≤ p) ∧ f p = r
    constructor
    · rintro ⟨hi, hle, he⟩
      rw [he]
      exact ⟨⟨hi, hx, hle⟩, rfl⟩
    · rintro ⟨⟨hi, _, hle⟩, he⟩
      exact ⟨hi, he ▸ hle, he⟩
  · simp [hpi]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a053182_c2.main := by
  rintro lower ⟨K, upper⟩
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨k, hk, hmany⟩ := lower (max K N)
  have hfew := upper k (by omega)
  have he := count_split (2 ^ k)
  dsimp only at hmany hfew he
  rw [← he, Nat.mul_add] at hmany
  let I := (Ico (2 ^ k) (2 * 2 ^ k)).filter fun p : ℕ => p.Prime ∧ p % 3 = 2
  have hpos : 0 < #(I.filter fun p => (p ^ 2 + p + 1).Prime) := by
    by_contra! hz
    unfold I at hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero, zero_add] at hmany
    exact hfew.not_gt hmany
  obtain ⟨p, hp⟩ := card_pos.mp hpos
  obtain ⟨hi, hprime⟩ := mem_filter.mp hp
  obtain ⟨hI, hpp, _⟩ := mem_filter.mp hi
  have hgt : N < p := lt_of_le_of_lt (show N ≤ k by omega)
    ((show k < 2 ^ k from Nat.lt_pow_self (by decide)).trans_le (mem_Ico.mp hI).1)
  exact ⟨p, ⟨hpp, hprime⟩, hgt⟩

end OMA.R_oeis_a053182_c2_R1
