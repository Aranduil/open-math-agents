import OMAReductions.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1_H2_R1

/-! # Hyperperfect power-shift prime family

Credit: @para1lel. -/

namespace HyperShift

def f (p k : ℕ) : ℕ := p ^ k + 1 - p

end HyperShift

namespace HyperShift

open Int in
private theorem gcd_congr_left {a b m : ℤ} (h : a ≡ b [ZMOD m]) :
    Int.gcd a m = Int.gcd b m := by
  apply Nat.dvd_antisymm
  · have hd := Int.gcd_dvd_right a m
    exact Int.dvd_gcd ((h.of_dvd hd).dvd_iff.mp (Int.gcd_dvd_left a m)) hd
  · have hd := Int.gcd_dvd_right b m
    exact Int.dvd_gcd ((h.of_dvd hd).dvd_iff.mpr (Int.gcd_dvd_left b m)) hd

private abbrev sixModulus (p : ℤ) : ℤ := p ^ 2 + 1 - p

private theorem cast_f_six {p k : ℕ} (hp : 3 ≤ p) (hk : 1 ≤ k) :
    (f p k : ℤ) = (p : ℤ) ^ k + 1 - p := by
  have hpk : p ≤ p ^ k := le_self_pow₀ (by omega) (by omega)
  rw [f, Nat.cast_sub (show p ≤ p ^ k + 1 by omega)]
  push_cast
  rfl

private theorem power_two_mod (p : ℤ) : p ^ 2 ≡ p - 1 [ZMOD sixModulus p] := by
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-1, by dsimp [sixModulus]; ring⟩

private theorem power_three_mod (p : ℤ) : p ^ 3 ≡ -1 [ZMOD sixModulus p] := by
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-p - 1, by dsimp [sixModulus]; ring⟩

private theorem power_three_add_mod (p : ℤ) (r : ℕ) :
    p ^ (3 + r) ≡ -(p ^ r) [ZMOD sixModulus p] := by
  simpa only [pow_add, neg_one_mul] using (power_three_mod p).mul_right (p ^ r)

private theorem power_mod_six (p : ℤ) (k : ℕ) :
    p ^ k ≡ p ^ (k % 6) [ZMOD sixModulus p] := by
  have h6 : p ^ 6 ≡ 1 [ZMOD sixModulus p] := by
    simpa only [← pow_mul, show 3 * 2 = 6 by decide, show (-1 : ℤ) ^ 2 = 1 by decide]
      using (power_three_mod p).pow 2
  calc
    p ^ k = p ^ (k % 6 + 6 * (k / 6)) := congrArg (p ^ ·) (Nat.mod_add_div k 6).symm
    _ = p ^ (k % 6) * (p ^ 6) ^ (k / 6) := by rw [pow_add, pow_mul]
    _ ≡ p ^ (k % 6) [ZMOD sixModulus p] := by
      simpa only [one_pow, mul_one] using (h6.pow (k / 6)).mul_left (p ^ (k % 6))

private theorem gcd_six_residue {p k : ℕ} (hp : 3 ≤ p) (hk : 1 ≤ k) :
    Nat.gcd (f p k) (f p 2) = Int.gcd ((p : ℤ) ^ (k % 6) + 1 - p) (sixModulus p) := by
  rw [← Int.gcd_natCast_natCast, cast_f_six hp hk, cast_f_six hp (by decide : 1 ≤ 2)]
  exact gcd_congr_left (((power_mod_six (p : ℤ) k).add_right 1).sub_right (p : ℤ))

theorem gcd_f_two_mod_six_two {p k : ℕ} (hp : 3 ≤ p) (hk : 1 ≤ k) (hr : k % 6 = 2) :
    Nat.gcd (f p k) (f p 2) = f p 2 := by
  rw [gcd_six_residue hp hk, hr]
  change Int.gcd (sixModulus (p : ℤ)) (sixModulus (p : ℤ)) = f p 2
  unfold sixModulus
  rw [← cast_f_six hp (by decide : 1 ≤ 2)]
  simp

theorem not_prime_f_mod_six_two {p k : ℕ} (hp : 3 ≤ p) (hk : 2 < k) (hr : k % 6 = 2) :
    ¬ Nat.Prime (f p k) := by
  have hd := Nat.gcd_eq_right_iff_dvd.mp (gcd_f_two_mod_six_two hp (by omega) hr)
  have hp2 : p < p ^ 2 := by
    simpa only [pow_one] using Nat.pow_lt_pow_right (by omega : 1 < p) (by decide : 1 < 2)
  have hpk : p ^ 2 < p ^ k := Nat.pow_lt_pow_right (by omega) hk
  have htwo : 1 < f p 2 := by unfold f; omega
  have hlt : f p 2 < f p k := by unfold f; omega
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd (f p 2) hd with h | h <;> omega

end HyperShift

namespace HyperShift
open Polynomial

/-- For each trial prime, its divisibility depends on a single exponent residue. -/
theorem numerical_sieve {p k : ℕ} (hp : 3 ≤ p) (hk : 2 ≤ k) :
    (f p k).Prime ↔ (k=2 ∨ k%6 ≠ 2) ∧
      ∀ q : ℕ, q.Prime → q^2 ≤ f p k →
        (p : ZMod q)^(k % orderOf (p : ZMod q)) ≠ (p : ZMod q)-1 := by
  have hpk : p ≤ p^k := Nat.le_pow (by omega)
  have hp2 := Nat.pow_le_pow_right (by omega : 0 < p) hk
  have hp' : p < p^2 := by nlinarith [sq_nonneg (p-2 : ℤ), Nat.mul_le_mul_left p hp]
  have hbig : 1 < f p k := by unfold f; omega
  have hd (q : ℕ) : q ∣ f p k ↔ (p : ZMod q)^(k % orderOf (p : ZMod q)) = (p : ZMod q)-1 := by
    rw [pow_mod_orderOf, ← ZMod.natCast_eq_zero_iff]
    simp only [f, Nat.cast_sub (by omega : p ≤ p^k+1), Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    constructor <;> intro h <;> linear_combination h
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra! hn
      exact not_prime_f_mod_six_two hp (by omega) hn.2 h
    · intro q hq hsq he
      rcases h.eq_one_or_self_of_dvd q ((hd q).2 he) with h1 | h2
      · have := hq.two_le; omega
      · have := hq.one_lt; nlinarith
  · rintro ⟨_,hf⟩
    by_contra hn
    let q := (f p k).minFac
    exact hf q (Nat.minFac_prime (by omega)) (Nat.minFac_sq_le_self (by omega) hn) ((hd q).1 (Nat.minFac_dvd _))

end HyperShift

theorem OMA.solution : OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1_H2_R1.H2 := fun _ _ hp hk => HyperShift.numerical_sieve hp hk
