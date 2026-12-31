import OMAReductions.R_oeis_a006521_R1
import Mathlib

-- Reduction oeis-a006521.R1.H2.R2 of step oeis-a006521.R1.H2
-- Credit: @kumagi

namespace OMA.R_oeis_a006521_R1_H2_R2


/-!
For p < q prime, the mod q test for pq only requires factoring k^p+k-1.
The mod p test then selects reduced residue classes of q modulo p-1.
For example, k=3, p=11 and q=25307 work with class 7 modulo 10.
We isolate the size of the pool of eligible factors from its distribution
across classes. Both estimates below are conjectural. The logarithmic
scale is motivated by a heuristic of order log p distinct large prime
factors of an integer of exponential size, each with weight 1/φ(p-1).
-/

open Finset
open scoped Classical

lemma divides_iff {k m d : ℕ} (hk : 3 ≤ k) :
    d ∣ k^m + k - 1 ↔ (k : ZMod d)^m = 1 - k := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega : 1 ≤ k^m+k),
      Nat.cast_add, Nat.cast_pow, Nat.cast_one, sub_eq_zero, eq_sub_iff_add_eq]

/-- Mutual divisibility is the exact semiprime criterion. -/
lemma pair_iff {k p q : ℕ} (hk : 3 ≤ k) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) :
    ((p*q : ℕ) : ℤ) ∣ (k : ℤ)^(p*q) - (1-k) ↔
      (k : ZMod p)^q = 1-k ∧ q ∣ k^p+k-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have hcast : (k : ℤ)^(p*q) - (1-k) = ((k^(p*q) + k - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k^(p*q) + k), Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    ring
  have hprod (a : ℕ) : p*q ∣ a ↔ p ∣ a ∧ q ∣ a :=
    ⟨fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩,
     fun h => ((Nat.coprime_primes hp hq).2 hne).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  rw [hcast, Int.natCast_dvd_natCast, hprod,
      divides_iff hk, divides_iff hk, divides_iff hk, pow_mul, pow_mul, ZMod.pow_card,
      ZMod.pow_card]

lemma semiprime {k p q r : ℕ} (hk : 3 ≤ k) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hr : (k : ZMod p)^r = 1-k) (hnz : (k : ZMod p) ≠ 0)
    (hc : q ≡ r [MOD p-1]) (hd : q ∣ k^p+k-1) :
    ((p*q : ℕ) : ℤ) ∣ (k : ℤ)^(p*q) - (1-k) := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact (pair_iff hk hp hq hne).2
    ⟨(pow_eq_pow_of_modEq hc (ZMod.pow_card_sub_one_eq_one hnz)).trans hr, hd⟩

/-- A base-three witness beyond the initial solutions 1, 5, 77.
Only the powers with exponents 7 and 11 need direct evaluation. -/
lemma witness_three : (278377 : ℤ) ∣ (3 : ℤ)^278377 - (1-3) := by
  exact semiprime (k := 3) (p := 11) (q := 25307) (r := 7)
    (by decide) (by decide) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- The weight contributed by the principal character plus the residual
sum is exactly the indicator of one progression. -/
lemma detect {d r q : ℕ} [NeZero d] (hr : r.Coprime d) (hq : q.Coprime d) :
    1 / (d.totient : ℝ) +
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1,
        (χ (r : ZMod d)⁻¹ * χ q).re) / (d.totient : ℝ) =
    if q ≡ r [MOD d] then (1 : ℝ) else 0 := by
  have hu := (ZMod.isUnit_iff_coprime _ _).2 hr
  have hv := (ZMod.isUnit_iff_coprime _ _).2 hq
  have hi : IsUnit (r : ZMod d)⁻¹ := ⟨hu.unit⁻¹, (ZMod.inv_coe_unit hu.unit).symm⟩
  have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (q : ZMod d)
  rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ d)),
      MulChar.one_apply hi, MulChar.one_apply hv, one_mul] at h
  have ht : (d.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  have he := congrArg Complex.re h
  rw [Complex.add_re, Complex.one_re, Complex.re_sum] at he
  rw [← add_div, he]
  split_ifs with h₁ h₂ h₃
  · simp [ht]
  · exact (h₂ ((ZMod.natCast_eq_natCast_iff _ _ _).mp h₁).symm).elim
  · exact (h₁ ((ZMod.natCast_eq_natCast_iff _ _ _).mpr h₃.symm)).elim
  · simp


/-- A positive joint weight produces a solution beyond the given bound.
Here n = p - 2 keeps the character modulus n + 1 nonzero throughout. -/
lemma extract_pair {k B X : ℕ} (hk : 3 ≤ k)
    (h : 0 < (∑ n ∈ (Icc B X).filter (fun n => (n+2).Prime ∧ (k : ZMod (n+2)) ≠ 0),
      ∑ _r ∈ (range (n+1)).filter (fun r =>
          r.Coprime (n+1) ∧ (k : ZMod (n+2))^r = 1-k),
        ∑ _q ∈ (k^(n+2) + k - 1).primeFactors.filter (fun q => n+2 < q),
          1 / ((n+1).totient : ℝ)) +
      (∑ n ∈ (Icc B X).filter (fun n => (n+2).Prime ∧ (k : ZMod (n+2)) ≠ 0),
      ∑ r ∈ (range (n+1)).filter (fun r =>
          r.Coprime (n+1) ∧ (k : ZMod (n+2))^r = 1-k),
        ∑ q ∈ (k^(n+2) + k - 1).primeFactors.filter (fun q => n+2 < q),
          (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (n+1))).erase 1,
            (χ (r : ZMod (n+1))⁻¹ * χ q).re) / ((n+1).totient : ℝ))) :
    ∃ p q : ℕ, B < p ∧ p.Prime ∧ p < q ∧ q.Prime ∧
      ((p*q : ℕ) : ℤ) ∣ (k : ℤ)^(p*q) - (1-k) := by
  by_contra hn
  apply h.not_ge
  rw [← sum_add_distrib]
  refine sum_nonpos fun n hn' => ?_
  obtain ⟨hb, hp, hnz⟩ := mem_filter.mp hn'
  rw [← sum_add_distrib]
  refine sum_nonpos fun r hr => ?_
  obtain ⟨_, hu, he⟩ := mem_filter.mp hr
  rw [← sum_add_distrib]
  refine sum_nonpos fun q hq => ?_
  obtain ⟨hd, hgt⟩ := mem_filter.mp hq
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hd
  have hunit : q.Coprime (n+1) :=
    hprime.coprime_iff_not_dvd.mpr (fun a => by
      have := Nat.le_of_dvd (by omega : 0 < n+1) a
      omega)
  rw [detect hu hunit]
  split
  · rename_i hc
    have hb' := (mem_Icc.mp hb).1
    exact (hn ⟨n+2, q, by omega, hp, hgt, hprime,
      semiprime hk hp hprime hgt.ne he hnz hc hdvd⟩).elim
  · exact le_rfl

/-- Principal term. Count all large prime factors without any restriction
on their residue classes. Weight by the proportion of admissible classes. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ B Y : ℕ, ∃ X : ℕ, Y ≤ X ∧
    c * Real.log (X + 2 : ℝ) ≤
    ∑ n ∈ (Icc B X).filter (fun n => (n+2).Prime ∧ (k : ZMod (n+2)) ≠ 0),
      ∑ _r ∈ (range (n+1)).filter (fun r =>
          r.Coprime (n+1) ∧ (k : ZMod (n+2))^r = 1-k),
        ∑ _q ∈ (k^(n+2) + k - 1).primeFactors.filter (fun q => n+2 < q),
          1 / ((n+1).totient : ℝ)

/-- A one-sided cancellation estimate for the nonprincipal characters,
averaged over the small prime, discrete logs and large prime factors. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ B : ℕ, ∀ ε : ℝ, 0 < ε → ∃ Y : ℕ, ∀ X : ℕ, Y ≤ X →
    -(ε * Real.log (X + 2 : ℝ)) ≤
    ∑ n ∈ (Icc B X).filter (fun n => (n+2).Prime ∧ (k : ZMod (n+2)) ≠ 0),
      ∑ r ∈ (range (n+1)).filter (fun r =>
          r.Coprime (n+1) ∧ (k : ZMod (n+2))^r = 1-k),
        ∑ q ∈ (k^(n+2) + k - 1).primeFactors.filter (fun q => n+2 < q),
          (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (n+1))).erase 1,
            (χ (r : ZMod (n+1))⁻¹ * χ q).re) / ((n+1).totient : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a006521_R1.H2 := by
  intro mass err k hk
  obtain ⟨c, hc, hm⟩ := mass k hk
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  obtain ⟨Y, hy⟩ := err k hk B (c/2) (half_pos hc)
  obtain ⟨X, hx, hm'⟩ := hm B Y
  have hlog : 0 < Real.log (X + 2 : ℝ) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) X])
  obtain ⟨p, q, hb, hp, _, hq, hdiv⟩ := extract_pair (B := B) (X := X) hk
    (lt_of_lt_of_le (by linarith [mul_pos hc hlog]) (add_le_add hm' (hy X hx)))
  exact ⟨p*q, ⟨Nat.mul_pos hp.pos hq.pos, hdiv⟩, hb.trans_le (Nat.le_mul_of_pos_right p hq.pos)⟩

end OMA.R_oeis_a006521_R1_H2_R2

