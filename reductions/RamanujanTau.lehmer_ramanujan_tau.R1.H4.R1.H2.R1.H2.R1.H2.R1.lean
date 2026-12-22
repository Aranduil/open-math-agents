import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1

namespace OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1

open PowerSeries PowerSeries.WithPiTopology RamanujanTau

def H1 : Prop :=
  let w := fun m : ℕ =>
      let t := (Nat.sqrt (24 * m + 1) + 1) / 6
      if pentagonal (t : ℤ) = m ∨ pentagonal (-(t : ℤ)) = m then (-1 : ZMod 23) ^ t else 0
  ∀ p : ℕ, p.Prime → 250000 < p → p ≤ 281926 → p % 691 = 690 →
    (∑ j ∈ Finset.range ((p - 1) / 23 + 1), w j * w (p - 1 - 23 * j)) = 0 → τ p ≠ 0

def H2 : Prop :=
  let w := fun m : ℕ =>
      let t := (Nat.sqrt (24 * m + 1) + 1) / 6
      if pentagonal (t : ℤ) = m ∨ pentagonal (-(t : ℤ)) = m then (-1 : ZMod 23) ^ t else 0
  ∀ p : ℕ, p.Prime → 281926 < p → p % 691 = 690 →
    (∑ j ∈ Finset.range ((p - 1) / 23 + 1), w j * w (p - 1 - 23 * j)) = 0 → τ p ≠ 0

theorem main :
    H1 → H2 →
      OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hp hgt hmod hsum
  by_cases hle : p ≤ 281926
  · exact h1 p hp hgt hle hmod hsum
  · exact h2 p hp (by omega) hmod hsum

end OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1
