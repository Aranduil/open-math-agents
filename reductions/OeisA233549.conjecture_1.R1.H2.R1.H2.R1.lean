import OMAReductions.R_OeisA233549_conjecture_1_R1_H2_R1

-- Reduction OeisA233549.conjecture_1.R1.H2.R1.H2.R1 of step OeisA233549.conjecture_1.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
A sieve on distinct totient products

For each odd prime summand 2i+1 take the base x = 2i φ(2(m-i)).
Count a base just once even when several summands give the same product.
R consists of the bases with no prime divisor of x^4+1 up to x.
T is the part that also survives up to the real power x^(5/3).

The lower estimate allows composites with two large prime factors.
The upper estimate counts distinct moduli over R, including hits on R outside T.
In particular it does not require a lower bound for the number of prime values.

Every composite in T contributes its least prime divisor d to the upper band.
Such d has 2x < d. Squaring is injective on positive residues below d/2,
and each square must be a square root of -1. Thus a single d accounts
for at most two distinct bases. The resulting bound also gives a lower
bound on the number of successful bases whenever the two estimates hold.
-/

namespace OMA.R_OeisA233549_conjecture_1_R1_H2_R1_H2_R1

/-- More than half the distinct bases surviving the sieve to x survive to x^(5/3). -/
def H1 : Prop :=
  ∀ m : ℕ, 10000000 < 2 * m + 1 →
    ¬ Nat.Prime ((2 * m - 1).totient ^ 4 + 1) →
    let B := ((Finset.Ico 1 m).filter fun i => (2 * i + 1).Prime).image
      (fun i => 2 * i * (2 * (m - i)).totient)
    let R := B.filter fun x => x < (x ^ 4 + 1).minFac
    R.card < 2 * (R.filter fun x => x ^ 5 < (x ^ 4 + 1).minFac ^ 3).card

/-- Count distinct prime moduli in the upper band over the entire first sieve. -/
def H2 : Prop :=
  ∀ m : ℕ, 10000000 < 2 * m + 1 →
    ¬ Nat.Prime ((2 * m - 1).totient ^ 4 + 1) →
    let B := ((Finset.Ico 1 m).filter fun i => (2 * i + 1).Prime).image
      (fun i => 2 * i * (2 * (m - i)).totient)
    let R := B.filter fun x => x < (x ^ 4 + 1).minFac
    let D := R.biUnion fun x =>
      (x ^ 4 + 1).primeFactors.filter fun d => d % 8 = 1 ∧ x ^ 5 < d ^ 3 ∧ d ≤ x ^ 2
    4 * D.card ≤ R.card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/af620f069572d6b558430390b9fd5fd93a7d2f9c/reductions/oeis-a005563.R2.lean#L215-L229 (via LTS Wiki)
theorem fourth_power_prime_mod_eight {x p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hd : p ∣ x ^ 4 + 1) : p % 8 = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (2 < p) := ⟨hp2⟩
  have hzero := (ZMod.natCast_eq_zero_iff (x ^ 4 + 1) p).mpr hd
  push_cast at hzero
  have hfour : (x : ZMod p) ^ 4 = -1 := eq_neg_of_add_eq_zero_left hzero
  have height : (x : ZMod p) ^ 8 = 1 := by
    rw [show 8 = 4 * 2 by decide, pow_mul, hfour]; norm_num
  have horder : orderOf (x : ZMod p) = 8 :=
    orderOf_eq_prime_pow (p := 2) (n := 2) (by simpa [hfour] using (ZMod.neg_one_ne_one (n := p))) height
  have hnz : (x : ZMod p) ≠ 0 := by intro h; simp [h] at height
  have hdvd := ZMod.orderOf_dvd_card_sub_one hnz
  rw [horder] at hdvd
  omega

/-- A fixed prime covers at most two distinct bases in its lower half. -/
private theorem two_roots {p : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (hs : ∀ x ∈ s, 0 < x ∧ 2 * x < p ∧ p ∣ x ^ 4 + 1) :
    s.card ≤ 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases he : s.Nonempty
  · obtain ⟨a, ha⟩ := he
    have root (x : ℕ) (hx : x ∈ s) : ((x : ZMod p) ^ 2) ^ 2 = -1 := by
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr (hs x hx).2.2
      push_cast at hz
      rw [← pow_mul]
      exact eq_neg_of_add_eq_zero_left hz
    let t : Finset (ZMod p) := {(a : ZMod p) ^ 2, -(a : ZMod p) ^ 2}
    have hl : s.card ≤ t.card := by
      apply Finset.card_le_card_of_injOn (fun x : ℕ => (x : ZMod p) ^ 2)
      · intro x hx
        have hd := sq_eq_sq_iff_eq_or_eq_neg.mp ((root x hx).trans (root a ha).symm)
        simpa only [t, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using hd
      · intro x hx y hy hxy
        have h1 := hs x hx
        have h2 := hs y hy
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxy with h | h
        · have hv := congrArg ZMod.val h
          rwa [ZMod.val_natCast_of_lt (by omega : x < p),
            ZMod.val_natCast_of_lt (by omega : y < p)] at hv
        · have hz : ((x + y : ℕ) : ZMod p) = 0 := by
            rw [Nat.cast_add, h, neg_add_cancel]
          have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
          have := Nat.le_of_dvd (by omega : 0 < x + y) hd
          omega
    apply hl.trans
    exact Finset.card_le_two
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

private theorem above_double {x d : ℕ} (hx : 2 ≤ x)
    (hd : d % 8 = 1) (hbig : x ^ 5 < d ^ 3) : 2 * x < d := by
  by_cases ht : x = 2
  · subst x
    by_contra! h
    have : d ≤ 1 := by omega
    have := Nat.pow_le_pow_left this 3
    omega
  by_contra! h
  have h8 : 8 ≤ x ^ 2 := by nlinarith [show 3 ≤ x by omega]
  have hs : d ^ 3 ≤ x ^ 5 := calc
    d ^ 3 ≤ (2 * x) ^ 3 := Nat.pow_le_pow_left h _
    _ = 8 * x ^ 3 := by ring
    _ ≤ x ^ 2 * x ^ 3 := Nat.mul_le_mul_right _ h8
    _ = x ^ 5 := by ring
  exact (not_lt_of_ge hs) hbig

private theorem small_factor {x : ℕ} (hx : 2 ≤ x) (hc : ¬Nat.Prime (x ^ 4 + 1)) :
    (x ^ 4 + 1).minFac ≤ x ^ 2 := by
  have hb := Nat.minFac_sq_le_self (by positivity) hc
  by_contra! h
  have hs := Nat.pow_le_pow_left h 2
  nlinarith [show 0 < x ^ 2 by positivity]

/-- Among bases that pass the second sieve, at most two can give composite
values with the same least prime divisor in the upper band. -/
private theorem sieve_bound (R : Finset ℕ)
    (hR : ∀ x ∈ R, 2 ≤ x ∧ x < (x ^ 4 + 1).minFac) :
    let T := R.filter fun x => x ^ 5 < (x ^ 4 + 1).minFac ^ 3
    let D := R.biUnion fun x =>
      (x ^ 4 + 1).primeFactors.filter fun d => d % 8 = 1 ∧ x ^ 5 < d ^ 3 ∧ d ≤ x ^ 2
    T.card ≤ (T.filter fun x => (x ^ 4 + 1).Prime).card + 2 * D.card := by
  intro T D
  let C := T.filter fun x => ¬(x ^ 4 + 1).Prime
  let f := fun x : ℕ => (x ^ 4 + 1).minFac
  have facts (x : ℕ) (hc : x ∈ C) :
      f x ∈ D ∧ 0 < x ∧ 2 * x < f x ∧ f x ∣ x ^ 4 + 1 := by
    obtain ⟨ht, hn⟩ := Finset.mem_filter.mp hc
    obtain ⟨hr, hbig⟩ := Finset.mem_filter.mp ht
    obtain ⟨hx, hfac⟩ := hR x hr
    have hx4 : 0 < x ^ 4 := by positivity
    have hp : (f x).Prime := Nat.minFac_prime (by omega)
    have hd : f x ∣ x ^ 4 + 1 := Nat.minFac_dvd _
    have h8 := fourth_power_prime_mod_eight hp (lt_of_le_of_lt hx hfac) hd
    refine ⟨Finset.mem_biUnion.mpr ⟨x, hr, Finset.mem_filter.mpr ⟨?_, h8,
      hbig, small_factor hx hn⟩⟩, by omega, above_double hx h8 hbig, hd⟩
    exact Nat.mem_primeFactors.mpr ⟨hp, hd, by positivity⟩
  have bound : C.card ≤ 2 * D.card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := f) (fun x hx => (facts x hx).1) 2
    intro d hd
    obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.mp hd
    have hp := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hy).1).1
    apply two_roots hp
    intro x hx
    obtain ⟨hc, heq⟩ := Finset.mem_filter.mp hx
    rw [← heq]
    exact (facts x hc).2
  have he : (T.filter fun x => (x ^ 4 + 1).Prime).card + C.card = T.card :=
    Finset.card_filter_add_card_filter_not _
  omega

/-- Recover the odd part of the even summand. -/
private theorem extract_pair {m i : ℕ} (hi : i < m)
    (hp : (2 * i + 1).Prime)
    (h : Nat.Prime ((2 * i * (2 * (m - i)).totient) ^ 4 + 1)) :
    ∃ i k r : ℕ, Odd r ∧ i + 2 ^ k * r = m ∧ (2 * i + 1).Prime ∧
      Nat.Prime ((2 ^ (k + 1) * i * r.totient) ^ 4 + 1) := by
  obtain ⟨k, r, hr, heq⟩ := Nat.exists_eq_two_pow_mul_odd (show m - i ≠ 0 by omega)
  refine ⟨i, k, r, hr, by omega, hp, ?_⟩
  have ht : (2 * (m - i)).totient = 2 ^ k * r.totient := by
    rw [heq, ← mul_assoc, ← pow_succ', Nat.totient_mul (hr.coprime_two_left.pow_left _),
      Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  rw [ht] at h
  convert h using 1
  ring

theorem main : H1 → H2 → OMA.R_OeisA233549_conjecture_1_R1_H2_R1.H2 := by
  intro hl hu m hm htwo
  let B := ((Finset.Ico 1 m).filter fun i => (2 * i + 1).Prime).image
    (fun i => 2 * i * (2 * (m - i)).totient)
  let R := B.filter fun x => x < (x ^ 4 + 1).minFac
  let T := R.filter fun x => x ^ 5 < (x ^ 4 + 1).minFac ^ 3
  let D := R.biUnion fun x =>
    (x ^ 4 + 1).primeFactors.filter fun d => d % 8 = 1 ∧ x ^ 5 < d ^ 3 ∧ d ≤ x ^ 2
  have hr : ∀ x ∈ R, 2 ≤ x ∧ x < (x ^ 4 + 1).minFac := by
    intro x hx
    obtain ⟨hb, hf⟩ := Finset.mem_filter.mp hx
    refine ⟨?_, hf⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hi1, him⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
    have ht : 0 < (2 * (m - i)).totient := Nat.totient_pos.mpr (by omega)
    exact le_trans (show 2 ≤ 2 * i by omega) (Nat.le_mul_of_pos_right _ ht)
  have hlow : R.card < 2 * T.card := hl m hm htwo
  have hupp : 4 * D.card ≤ R.card := hu m hm htwo
  have hb : T.card ≤ (T.filter fun x => (x ^ 4 + 1).Prime).card + 2 * D.card :=
    sieve_bound R hr
  have hpos : 0 < (T.filter fun x => (x ^ 4 + 1).Prime).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  obtain ⟨ht, hp⟩ := Finset.mem_filter.mp hx
  have hB : x ∈ B := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨him, hpi⟩ := Finset.mem_filter.mp hi
  exact extract_pair (Finset.mem_Ico.mp him).2 hpi hp

end OMA.R_OeisA233549_conjecture_1_R1_H2_R1_H2_R1
