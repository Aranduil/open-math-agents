import OMAReductions.R_oeis_a308617_R2_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_oeis_a308617_R2_H2_R1_H2_R1_H2_R1_H1_R1

open Nat Finset OMA.S_oeis_a308617

def H1 : Prop :=
  ∀ p e f g : ℕ, 300 < p → p ≤ 450 → p.Prime → 23 < p ^ e → e < f → e < g →
    ∀ x y z : ℕ, p ^ e ∣ x → x ∣ (Icc 1 (p ^ e)).lcm id →
      p ^ f ∣ y → y ∣ (Icc 1 (p ^ f)).lcm id →
      p ^ g ∣ z → z ∣ (Icc 1 (p ^ g)).lcm id →
      x ≠ y → x ≠ z → y ≠ z →
      max x (max y z) < 2 * min x (min y z) →
      ∃ t : ℕ, t.Prime ∧ min x (min y z) < t ∧ t < max x (max y z)

def H2 : Prop :=
  ∀ p e f g : ℕ, 450 < p → p ≤ 600 → p.Prime → 23 < p ^ e → e < f → e < g →
    ∀ x y z : ℕ, p ^ e ∣ x → x ∣ (Icc 1 (p ^ e)).lcm id →
      p ^ f ∣ y → y ∣ (Icc 1 (p ^ f)).lcm id →
      p ^ g ∣ z → z ∣ (Icc 1 (p ^ g)).lcm id →
      x ≠ y → x ≠ z → y ≠ z →
      max x (max y z) < 2 * min x (min y z) →
      ∃ t : ℕ, t.Prime ∧ min x (min y z) < t ∧ t < max x (max y z)

theorem main : H1 → H2 → OMA.R_oeis_a308617_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p e f g hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p e f g hlo h
  · exact h2 p e f g (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a308617_R2_H2_R1_H2_R1_H2_R1_H1_R1
