import OMAReductions.R_wp_decidable_R1

/-!
# Characteristic `p = 2` vs odd prime (`3 ≤ p`) split for decidability of `𝔽_p((t))`

Refines `OMA.R_wp_decidable_R1.H1` (`∀ p [Fact p.Prime], hasDecidableTheory (LaurentSeries (ZMod p))`)
by proving unconditionally that every prime `p` satisfies either `p = 2` or `Odd p ∧ 3 ≤ p`,
separating:
* `H1`: Characteristic-`2` Laurent series field `𝔽_2((t))` (`p = 2`).
* `H2`: Odd prime characteristic Laurent series fields `𝔽_p((t))` (`Odd p`, `3 ≤ p`).
-/

namespace OMA.R_wp_decidable_R1_H1_R1

open OMA.S_wp_decidable

/-- Decidability of the first-order theory of `𝔽_2((t))`. -/
def H1 : Prop :=
  hasDecidableTheory (LaurentSeries (ZMod 2))

/-- Decidability of the first-order theory of `𝔽_p((t))` for every odd prime `p ≥ 3`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p → 3 ≤ p → hasDecidableTheory (LaurentSeries (ZMod p))

theorem main : H1 → H2 → OMA.R_wp_decidable_R1.H1 := by
  intro h2 hodd p hp
  have hprime : p.Prime := hp.out
  rcases hprime.eq_two_or_odd with rfl | hmod
  · exact h2
  · have hodd_p : Odd p := Nat.odd_iff.mpr hmod
    have hge3 : 3 ≤ p := by
      have h2le := hprime.two_le
      omega
    exact hodd p hodd_p hge3

end OMA.R_wp_decidable_R1_H1_R1
