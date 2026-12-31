import OMAReductions.R_WieferichPrime_infinite_isWieferichPrime_R1_H2_R1
import Mathlib

/-!
Threshold split for H2 of WieferichPrime.infinite_isWieferichPrime.R1.H2.R1 at B = 3510.
For B ≤ 3510 take n = 3510 and the Wieferich prime d = 3511: it is prime to 3510!,
2 ^ 1755 ≡ 1 mod 3511 ^ 2, and 1755 divides 3510!. The leftover is the same
statement for B > 3510.
-/

namespace OMA.R_WieferichPrime_infinite_isWieferichPrime_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 3510 → ∃ n d : ℕ, B ≤ n ∧ 1 < d ∧ d.Coprime n.factorial ∧
    d ^ 2 ∣ 2 ^ n.factorial - 1

def H2 : Prop :=
  ∀ B : ℕ, 3510 < B → ∃ n d : ℕ, B ≤ n ∧ 1 < d ∧ d.Coprime n.factorial ∧
    d ^ 2 ∣ 2 ^ n.factorial - 1

theorem H1_holds : H1 := by
  intro B hB
  have hp : Nat.Prime 3511 := by norm_num
  refine ⟨3510, 3511, hB, by norm_num, ?_, ?_⟩
  · exact (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => by
      have := (Nat.Prime.dvd_factorial hp).1 h
      omega
  · obtain ⟨k, hk⟩ : 1755 ∣ Nat.factorial 3510 := Nat.dvd_factorial (by norm_num) (by norm_num)
    rw [hk, pow_mul]
    have h1 : 2 ^ 1755 ≡ 1 [MOD 3511 ^ 2] := by
      unfold Nat.ModEq
      decide +kernel
    have h2 := h1.pow k
    rw [one_pow] at h2
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by positivity))).1 h2.symm

theorem main : H1 → H2 → OMA.R_WieferichPrime_infinite_isWieferichPrime_R1_H2_R1.H2 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 3510 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_WieferichPrime_infinite_isWieferichPrime_R1_H2_R1_H2_R1
