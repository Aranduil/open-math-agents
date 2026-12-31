import OMAReductions.R_DescartesNumber_descartes_number_unique_R1_H2_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Associated

-- Reduction of DescartesNumber.descartes_number_unique.R1.H2.R1.H2.
-- Parent step by @galkatz373, building on @ordinarybob's note #536820.

/-!
# Descartes factorizations with and without a fourth power in the genuine part

For odd square `m`, every prime exponent in `m` is positive and even. The two
residual cases are a prime exponent at least four, and all prime exponents two.
A prime divisor of `w` divides one geometric sum in the factorization of `sigma 1 m`.
A Fermat prime divisor forces a base congruent to one and an exponent congruent
to minus one modulo that prime. If all exponents of `m` are two, every prime
of `w` has residue one modulo 3. Below 133 only 49 then fits the composite
and congruence conditions. In that case `(w + 1) / 2 = 25` divides `m`, a
contradiction. The deficiency is also exactly `gcd(m, sigma 1 m)`.
-/

namespace OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H2_R1
open DescartesNumber ArithmeticFunction Finset

private theorem left_ne_zero {m w : ℕ} (h : IsDescartesFactorization m w) : m ≠ 0 := by
  intro hm
  simpa [hm] using h.2.1

private theorem prime_dvd_geometric {m w q : ℕ} (hf : IsDescartesFactorization m w)
    (hσ : (2 * m - sigma 1 m) * w = sigma 1 m) (hq : q.Prime) (hqw : q ∣ w) :
    ∃ p ∈ m.primeFactors, q ∣ ∑ i ∈ range (m.factorization p + 1), p ^ i := by
  have hwσ : w ∣ sigma 1 m := ⟨2 * m - sigma 1 m, hσ.symm.trans (mul_comm _ _)⟩
  have hqσ := hqw.trans hwσ
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (left_ne_zero hf)] at hqσ
  simp only [mul_one] at hqσ
  exact hq.prime.exists_mem_finset_dvd hqσ

private theorem nat_geom_zero {q p e : ℕ} (hd : q ∣ ∑ i ∈ range (e + 1), p ^ i) :
    ∑ i ∈ range (e + 1), (p : ZMod q) ^ i = 0 := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simpa [Nat.cast_sum, Nat.cast_pow] using h

private theorem nat_geom_pow {q p e : ℕ} (hd : q ∣ ∑ i ∈ range (e + 1), p ^ i) :
    (p : ZMod q) ^ (e + 1) = 1 := by
  have hg := geom_sum_mul (p : ZMod q) (e + 1)
  rw [nat_geom_zero hd, zero_mul] at hg
  exact sub_eq_zero.mp hg.symm

private theorem exponent_dvd_of_cast_one {q p e : ℕ} (hd : q ∣ ∑ i ∈ range (e + 1), p ^ i)
    (hone : (p : ZMod q) = 1) : q ∣ e + 1 := by
  have hg := nat_geom_zero hd
  rw [hone] at hg
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hg
  exact (ZMod.natCast_eq_zero_iff _ _).mp hg

private theorem odd_square_factors {m : ℕ} (hs : IsSquare m) (p : ℕ) :
    Even (m.factorization p) := by
  obtain ⟨t, rfl⟩ := hs
  rw [← sq, Nat.factorization_pow]
  exact ⟨t.factorization p, two_mul _⟩

-- If the multiplicative group modulo q has power-of-two order, its only element
-- with odd order is one. In particular this applies to every Fermat prime.
private theorem fermat_prime_factor {m w q a : ℕ} (hf : IsDescartesFactorization m w)
    (hs : IsSquare m) (hσ : (2 * m - sigma 1 m) * w = sigma 1 m)
    (hq : q.Prime) (hpow : q - 1 = 2 ^ a) (hqw : q ∣ w) :
    ∃ p ∈ m.primeFactors, (p : ZMod q) = 1 ∧ q ∣ m.factorization p + 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨p, hp, hd⟩ := prime_dvd_geometric hf hσ hq hqw
  have hpow1 := nat_geom_pow hd
  have hz : (p : ZMod q) ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow (Nat.succ_ne_zero _)] at hpow1
    exact zero_ne_one hpow1
  have ho1 : orderOf (p : ZMod q) ∣ m.factorization p + 1 :=
    orderOf_dvd_iff_pow_eq_one.mpr hpow1
  have ho2 := ZMod.orderOf_dvd_card_sub_one hz
  have ho_odd : Nat.Coprime (m.factorization p + 1) 2 := by
    rcases odd_square_factors hs p with ⟨k, hk⟩
    exact Nat.coprime_two_right.mpr ⟨k, by omega⟩
  have heq : orderOf (p : ZMod q) = 1 :=
    Nat.eq_one_of_dvd_coprimes (ho_odd.pow_right a) ho1 (hpow ▸ ho2)
  have hone := orderOf_eq_one_iff.mp heq
  exact ⟨p, hp, hone, exponent_dvd_of_cast_one hd hone⟩

-- If every exponent of the genuine part is two, order three is forced for primes
-- dividing the spoof part. The exceptional modulus 3 is excluded by coprimality.
private theorem spoof_prime_mod_three {m w : ℕ} (hf : IsDescartesFactorization m w)
    (h3 : 3 ∣ m) (hσ : (2 * m - sigma 1 m) * w = sigma 1 m)
    (he : ∀ p ∈ m.primeFactors, m.factorization p = 2) {q : ℕ}
    (hq : q.Prime) (hqw : q ∣ w) : q % 3 = 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨p, hp, hd⟩ := prime_dvd_geometric hf hσ hq hqw
  rw [he p hp] at hd
  have hpow1 := nat_geom_pow hd
  have hz : (p : ZMod q) ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow (by decide : (2 + 1 : ℕ) ≠ 0)] at hpow1
    exact zero_ne_one hpow1
  have ho3 : orderOf (p : ZMod q) ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hpow1
  have hone : (p : ZMod q) ≠ 1 := by
    intro hone
    have hq3 : q ∣ 3 := exponent_dvd_of_cast_one hd hone
    have heq := (Nat.dvd_prime Nat.prime_three).mp hq3
    rcases heq with heq | rfl
    · exact hq.ne_one heq
    · exact (Nat.not_coprime_of_dvd_of_dvd (by decide) h3 hqw) hf.2.2.1
  have heq : orderOf (p : ZMod q) = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp ho3).resolve_left (orderOf_eq_one_iff.not.mpr hone)
  have hdiv := ZMod.orderOf_dvd_card_sub_one hz
  rw [heq] at hdiv
  have hm := Nat.mod_eq_zero_of_dvd hdiv
  have hq2 := hq.two_le
  omega

private theorem normalized_deficiency {m w : ℕ} (hmod : w % 4 = 1) (hlt : sigma 1 m < 2 * m)
    (hσ : (2 * m - sigma 1 m) * w = sigma 1 m) :
    m = (2 * m - sigma 1 m) * ((w + 1) / 2) ∧ Nat.gcd m (sigma 1 m) = 2 * m - sigma 1 m := by
  let d := 2 * m - sigma 1 m
  let t := (w + 1) / 2
  have hw : w + 1 = 2 * t := by dsimp [t]; omega
  have hσ' : d * w = sigma 1 m := hσ
  have hd : d * (w + 1) = 2 * m := by
    rw [Nat.mul_succ, hσ']
    exact Nat.add_sub_of_le hlt.le
  have hm : m = d * t := by
    rw [hw, mul_left_comm d 2 t] at hd
    omega
  have hcop1 : Nat.Coprime (w + 1) w := by simp
  have ht_dvd : t ∣ w + 1 := ⟨2, by rw [hw, mul_comm]⟩
  have hcop : Nat.Coprime t w := hcop1.of_dvd_left ht_dvd
  refine ⟨hm, ?_⟩
  change Nat.gcd m (sigma 1 m) = d
  rw [← hσ', hm, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]

private theorem small_spoof_factor : ∀ w : Fin 133,
    25 ≤ (w : ℕ) ∧ (w : ℕ) % 4 = 1 ∧ (w : ℕ).Composite ∧
      (∀ q ∈ (w : ℕ).primeFactors, q % 3 = 1) → (w : ℕ) = 49 := by
  decide +kernel

private theorem spoof_lower_bound {m w : ℕ} (hf : IsDescartesFactorization m w)
    (h3 : 3 ∣ m) (h5 : ¬ 5 ∣ m) (hmod : w % 4 = 1) (hwmin : 25 ≤ w)
    (hlt : sigma 1 m < 2 * m) (hσ : (2 * m - sigma 1 m) * w = sigma 1 m)
    (he : ∀ p ∈ m.primeFactors, m.factorization p = 2) : 133 ≤ w := by
  by_contra! hsmall
  have hprime : ∀ q ∈ w.primeFactors, q % 3 = 1 := by
    intro q hq
    have ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hq
    exact spoof_prime_mod_three hf h3 hσ he hprime hdvd
  have h49 : w = 49 := small_spoof_factor ⟨w, hsmall⟩ ⟨hwmin, hmod, hf.1, hprime⟩
  have hm := (normalized_deficiency hmod hlt hσ).1
  rw [h49] at hm
  exact h5 (hm ▸ dvd_mul_of_dvd_right (by decide : 5 ∣ (49 + 1) / 2) _)

/-- The case where at least one exponent of the genuine part is four or larger. -/
def H1 : Prop := ∀ m w : ℕ, IsDescartesFactorization m w → IsSquare m → w % 4 = 1 →
    3 ∣ m → ¬ 5 ∣ m → 25 ≤ w → 4 ≤ m.primeFactors.card →
    sigma 1 m < 2 * m → (2 * m - sigma 1 m) * w = sigma 1 m →
    Nat.gcd m (sigma 1 m) = 2 * m - sigma 1 m →
    (∃ p ∈ m.primeFactors, 4 ≤ m.factorization p) →
    (∀ q a : ℕ, q.Prime → q - 1 = 2 ^ a → q ∣ w →
      ∃ p ∈ m.primeFactors, p % q = 1 ∧ q ∣ m.factorization p + 1) →
    m * w = descartesExample

/-- The case where the genuine part is the square of a squarefree number. -/
def H2 : Prop := ∀ m w : ℕ, IsDescartesFactorization m w → IsSquare m → w % 4 = 1 →
    3 ∣ m → ¬ 5 ∣ m → 133 ≤ w → 4 ≤ m.primeFactors.card →
    sigma 1 m < 2 * m → (2 * m - sigma 1 m) * w = sigma 1 m →
    Nat.gcd m (sigma 1 m) = 2 * m - sigma 1 m →
    (∀ p ∈ m.primeFactors, m.factorization p = 2) →
    (∀ q ∈ w.primeFactors, q % 3 = 1) →
    m * w = descartesExample

theorem main : H1 → H2 → OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1.H2 := by
  intro hHigh hTwo m w hf hs hw4 hm3 hm5 hw25 hcard hlt hσ
  have hgcd := (normalized_deficiency hw4 hlt hσ).2
  by_cases he : ∃ p ∈ m.primeFactors, 4 ≤ m.factorization p
  · apply hHigh m w hf hs hw4 hm3 hm5 hw25 hcard hlt hσ hgcd he
    intro q a hq hpow hqw
    obtain ⟨p, hp, hcast, hdiv⟩ := fermat_prime_factor hf hs hσ hq hpow hqw
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_one'' hq.ne_one] at hval
    exact ⟨p, hp, hval, hdiv⟩
  · have hTwoExp : ∀ p ∈ m.primeFactors, m.factorization p = 2 := by
      intro p hp
      have ⟨hpp, hpm, hm0⟩ := Nat.mem_primeFactors.mp hp
      have hpos := hpp.factorization_pos_of_dvd hm0 hpm
      have hlt4 : m.factorization p < 4 := Nat.lt_of_not_ge (fun h => he ⟨p, hp, h⟩)
      obtain ⟨k, hk⟩ := odd_square_factors hs p
      omega
    have hw133 := spoof_lower_bound hf hm3 hm5 hw4 hw25 hlt hσ hTwoExp
    apply hTwo m w hf hs hw4 hm3 hm5 hw133 hcard hlt hσ hgcd hTwoExp
    intro q hq
    have ⟨hprime, hqw, _⟩ := Nat.mem_primeFactors.mp hq
    exact spoof_prime_mod_three hf hm3 hσ hTwoExp hprime hqw

end OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H2_R1
