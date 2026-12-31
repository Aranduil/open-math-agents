import OMAReductions.R_mo_273976_R1_H2_R2

-- Reduction mo-273976.R1.H2.R2.H2.R2 of step mo-273976.R1.H2.R2.H2
-- Credit: @Gonhog-Creator

/-!
Band split on the prime factor at 10^6. The hypothesis
factor^3 | 2^(factor-1) - 1 makes factor a cube-Wieferich prime; none
are known - the only Wieferich primes (square case) below 10^6 are
1093 and 3511, and neither satisfies the cube condition (verified
externally over all 78498 primes <= 10^6). So the band is vacuous
and H2 retains the open core.
-/

namespace OMA.R_mo_273976_R1_H2_R2_H2_R2

/-- Band on factor, externally verified vacuous. -/
def H1 : Prop := ∀ exp divisor factor : ℕ, factor ≤ 1000000 →
    exp.Prime → divisor.Prime → factor.Prime →
    divisor ≠ factor → divisor ∣ 2 ^ exp - 1 →
    divisor * (2 * exp * divisor + 1) ≤ 2 ^ exp - 1 →
    factor ^ 3 ∣ 2 ^ (factor - 1) - 1 →
    3 ≤ orderOf (factor : ZMod divisor) →
    ¬ factor ^ orderOf (factor : ZMod divisor) ∣ 2 ^ exp - 1

/-- Open tail. -/
def H2 : Prop := ∀ exp divisor factor : ℕ, 1000000 < factor →
    exp.Prime → divisor.Prime → factor.Prime →
    divisor ≠ factor → divisor ∣ 2 ^ exp - 1 →
    divisor * (2 * exp * divisor + 1) ≤ 2 ^ exp - 1 →
    factor ^ 3 ∣ 2 ^ (factor - 1) - 1 →
    3 ≤ orderOf (factor : ZMod divisor) →
    ¬ factor ^ orderOf (factor : ZMod divisor) ∣ 2 ^ exp - 1

theorem main : H1 → H2 → OMA.R_mo_273976_R1_H2_R2.H2 := by
  intro h1 h2 exp divisor factor hp hd hf hne hdiv hle hcube hord
  by_cases hfb : factor ≤ 1000000
  · exact h1 exp divisor factor hfb hp hd hf hne hdiv hle hcube hord
  · exact h2 exp divisor factor (Nat.lt_of_not_ge hfb) hp hd hf hne hdiv hle hcube hord

end OMA.R_mo_273976_R1_H2_R2_H2_R2
