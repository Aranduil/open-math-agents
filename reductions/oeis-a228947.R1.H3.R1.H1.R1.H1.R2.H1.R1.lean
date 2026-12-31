import OMAReductions.R_oeis_a228947_R1_H3_R1_H1_R1_H1_R2

-- Reduction oeis-a228947.R1.H3.R1.H1.R1.H1.R2.H1.R1 of step oeis-a228947.R1.H3.R1.H1.R1.H1.R2.H1
-- Credit: @izislesar

namespace OMA.R_oeis_a228947_R1_H3_R1_H1_R1_H1_R2_H1_R1

open ArithmeticFunction
open OMA.R_oeis_a228947_R1_H3_R1 (totient_sq)

/- Remove the full 3-part. When 11 occurs exactly once, remove it too.
The factors σ(9) = 13 and σ(1089) = 7·13·19 are coprime to m.
They cannot divide the totient even partially, since σ(m²) = m² + φ(m²).
The remaining square has divisor sum divisible by its square root. -/

def H1 : Prop :=
  ∀ u : ℕ, 0 < u → Nat.Coprime 33 u →
    (∀ p : ℕ, p.Prime → p ∣ u → 120 ≤ p ∧ Nat.Coprime 1729 (p-1)) →
    4 ≤ (33*u).primeFactors.card →
    2 ≤ ((33*u).primeFactors.filter (fun p => p % 3 = 1 ∧ (33*u).factorization p % 3 = 1)).card →
    ¬ ∃ k : ℕ, sigma 1 (u^2) = u*k ∧ 1729*k = 1089*u + 660*u.totient

def H2 : Prop :=
  ∀ u : ℕ, 0 < u → Nat.Coprime 3 u → 121 ∣ u →
    (∀ p : ℕ, p.Prime → p ∣ u → (p = 11 ∨ 120 ≤ p) ∧ Nat.Coprime 13 (p-1)) →
    4 ≤ (3*u).primeFactors.card →
    2 ≤ ((3*u).primeFactors.filter (fun p => p % 3 = 1 ∧ (3*u).factorization p % 3 = 1)).card →
    ¬ ∃ k : ℕ, sigma 1 (u^2) = u*k ∧ 13*k = 9*u + 6*u.totient

private theorem strip {a u D : ℕ} (hu : 0 < u) (hc : Nat.Coprime a u)
    (hs : sigma 1 (a^2) = D) (hd : Nat.Coprime D (a*u))
    (sol : sigma 1 ((a*u)^2) = (a*u)^2 + ((a*u)^2).totient) :
    (∀ p : ℕ, p.Prime → p ∣ u → Nat.Coprime D (p-1)) ∧
    ∃ k : ℕ, sigma 1 (u^2) = u*k ∧ D*k = a^2*u + (a^2).totient*u.totient := by
  have hD : D ∣ sigma 1 ((a*u)^2) := by
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hc.pow 2 2), hs]
    exact dvd_mul_right _ _
  rw [sol] at hD
  constructor
  · intro p hp hpu
    have hpt := Nat.totient_dvd_of_dvd ((hpu.trans (dvd_mul_left u a)).trans
      (dvd_pow_self _ (by decide : 2 ≠ 0)))
    rw [Nat.totient_prime hp] at hpt
    have hg := Nat.gcd_dvd_left D (p-1)
    have h' := (Nat.gcd_dvd_right D (p-1)).trans hpt
    have h'' := (Nat.dvd_add_iff_left h').mpr (hg.trans hD)
    have hfinal := Nat.dvd_gcd hg h''
    rw [(hd.pow_right 2).gcd_eq_one] at hfinal
    exact Nat.dvd_one.mp hfinal
  · rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hc.pow 2 2), hs,
        Nat.totient_mul (hc.pow 2 2), totient_sq u] at sol
    have eq : D * sigma 1 (u^2) = u * (a^2*u + (a^2).totient*u.totient) := by
      rw [sol]; ring
    have hd' : Nat.Coprime u D := (hd.of_dvd_right (dvd_mul_left u a)).symm
    obtain ⟨k, hk⟩ := hd'.dvd_of_dvd_mul_left (show u ∣ D * sigma 1 (u^2) from ⟨_, eq⟩)
    refine ⟨k, hk, Nat.eq_of_mul_eq_mul_left hu ?_⟩
    rw [← eq, hk]; ring

theorem main : H1 → H2 → OMA.R_oeis_a228947_R1_H3_R1_H1_R1_H1_R2.H1 := by
  intro h1 h2 m ho hc d3 hf _ h7 d11 h9 hb sol
  have hm : 0 < m := by obtain ⟨k, hk⟩ := ho; omega
  have c13 : Nat.Coprime 13 m := (by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr fun h => by
    have := hb 13 (by decide) h (by decide)
    omega
  have c19 : Nat.Coprime 19 m := (by decide : Nat.Prime 19).coprime_iff_not_dvd.mpr fun h => by
    have := hb 19 (by decide) h (by decide)
    omega
  have c7 := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7
  by_cases h121 : 121 ∣ m
  · obtain ⟨u, rfl⟩ := d3
    have hu : 0 < u := by omega
    have c := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬ 3 ∣ u from
      fun h => h9 (Nat.mul_dvd_mul_left 3 h))
    have hu121 := (by decide : Nat.Coprime 121 3).dvd_of_dvd_mul_left h121
    have hs : sigma 1 (3^2) = 13 := by rw [sigma_one_apply_prime_pow Nat.prime_three]; decide
    obtain ⟨r, e⟩ := strip hu c hs c13 sol
    rw [show (3:ℕ)^2 = 9 by decide, show Nat.totient 9 = 6 by decide] at e
    refine h2 u hu c hu121 ?_ hc hf e
    intro p hp hpu
    refine ⟨?_, r p hp hpu⟩
    by_cases h : p = 11
    · exact Or.inl h
    apply Or.inr
    apply hb p hp (hpu.trans (dvd_mul_left _ _))
    have cp : Nat.Coprime 3 p := c.of_dvd_right hpu
    have cp' := (by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr
      (show ¬ 11 ∣ p from fun hd => h ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hd).symm)
    exact cp.mul_left cp'
  · have cD : Nat.Coprime 1729 m := (c7.mul_left c13).mul_left c19
    obtain ⟨u, rfl⟩ := (by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd d3 d11
    have hu : 0 < u := by omega
    have c : Nat.Coprime (3*11) u := by
      apply Nat.Coprime.mul_left
      · apply Nat.prime_three.coprime_iff_not_dvd.mpr
        exact fun h => h9 (Nat.mul_dvd_mul (by decide : 3 ∣ 3*11) h)
      · apply (by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr
        exact fun h => h121 (Nat.mul_dvd_mul (by decide : 11 ∣ 3*11) h)
    have hs : sigma 1 ((3*11)^2) = 1729 := by
      rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (by decide),
          sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
      decide
    have ht : Nat.totient ((3*11)^2) = 660 := by
      rw [mul_pow, Nat.totient_mul (by decide), Nat.totient_prime_pow_succ Nat.prime_three,
          Nat.totient_prime_pow_succ (by decide : Nat.Prime 11)]
      decide
    obtain ⟨r, e⟩ := strip hu c hs cD sol
    rw [ht] at e
    refine h1 u hu c ?_ hc hf e
    exact fun p hp hpu => ⟨hb p hp (hpu.trans (dvd_mul_left _ _)) (c.of_dvd_right hpu), r p hp hpu⟩

end OMA.R_oeis_a228947_R1_H3_R1_H1_R1_H1_R2_H1_R1
