import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-!
Coverage reduction for the non-seven square-family child.

This file proves only the implication from four explicitly stated hypotheses
to the unchanged parent. It does not prove any of those hypotheses.
The even family, the small odd families and the large-width odd tail organize
the existing paper results; their geometric Lean proofs are not supplied here.
The fourth hypothesis retains the remaining unbounded odd-width region.
No claim of new mathematics or of a complete Friedland proof is made.

The sufficient tail bound is equation (5) of
Friedland/Research/2026-12-08/ci-stability-and-universal-detectors/
EXACT_BOTH_PARITY_TAIL.md at research snapshot
1025738f3b29c3ba53e7357279ec0fe02ca19f83:
ceil(9*a^2/10 + 1271*a/50 + 982)
= ceil((45*a^2 + 1271*a + 49100)/50).
All counts and integer-grid quantifiers below retain the original three arms.
-/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R1

/-- Even first dimensions in the parent's range, at every ordered width. -/
def H1 : Prop :=
  ∀ a m : ℕ, 4 ≤ a → a % 2 = 0 → a ≠ 6 → a ≤ m →
    let r := a*m*m ⌈/⌉ (a+m+m-2)
    let D := 2*(a*m*m)+1
    ∃ x : Fin r → Fin a → Fin D,
    ∃ y : Fin r → Fin m → Fin D,
    ∃ z : Fin r → Fin m → Fin D,
      ∀ T : Fin a → Fin m → Fin m → ℂ,
        ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin m → ℂ,
        ∃ w : Fin r → Fin m → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

/-- The small odd first dimensions, retaining the original defective exclusion. -/
def H2 : Prop :=
  ∀ a m : ℕ, (a = 3 ∨ a = 9 ∨ a = 11 ∨ a = 13) → a ≤ m →
    (∀ p : ℕ, (a,m,m) ≠ (3,2*p+1,2*p+1)) →
    let r := a*m*m ⌈/⌉ (a+m+m-2)
    let D := 2*(a*m*m)+1
    ∃ x : Fin r → Fin a → Fin D,
    ∃ y : Fin r → Fin m → Fin D,
    ∃ z : Fin r → Fin m → Fin D,
      ∀ T : Fin a → Fin m → Fin m → ℂ,
        ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin m → ℂ,
        ∃ w : Fin r → Fin m → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

/-- The explicit large-width bound for both width parities and odd a at least 257. -/
def H3 : Prop :=
  ∀ a m : ℕ, 257 ≤ a → a % 2 = 1 →
    (45*a*a + 1271*a + 49100) ⌈/⌉ 50 ≤ m →
    let r := a*m*m ⌈/⌉ (a+m+m-2)
    let D := 2*(a*m*m)+1
    ∃ x : Fin r → Fin a → Fin D,
    ∃ y : Fin r → Fin m → Fin D,
    ∃ z : Fin r → Fin m → Fin D,
      ∀ T : Fin a → Fin m → Fin m → ℂ,
        ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin m → ℂ,
        ∃ w : Fin r → Fin m → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

/-- Every odd first dimension and width not covered by the preceding regions. -/
def H4 : Prop :=
  ∀ a m : ℕ, 15 ≤ a → a % 2 = 1 → a ≤ m →
    (a < 257 ∨ m < (45*a*a + 1271*a + 49100) ⌈/⌉ 50) →
    let r := a*m*m ⌈/⌉ (a+m+m-2)
    let D := 2*(a*m*m)+1
    ∃ x : Fin r → Fin a → Fin D,
    ∃ y : Fin r → Fin m → Fin D,
    ∃ z : Fin r → Fin m → Fin D,
      ∀ T : Fin a → Fin m → Fin m → ℂ,
        ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin m → ℂ,
        ∃ w : Fin r → Fin m → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro heven hsmall htail hremaining a m ha ham hc hexc h5 h6 h7
  by_cases he : a % 2 = 0
  · exact heven a m (by omega) he h6 ham
  · have ho : a % 2 = 1 := by omega
    by_cases hs : a = 3 ∨ a = 9 ∨ a = 11 ∨ a = 13
    · exact hsmall a m hs ham hexc
    · have ha15 : 15 ≤ a := by omega
      by_cases ha257 : 257 ≤ a
      · by_cases hm : (45*a*a + 1271*a + 49100) ⌈/⌉ 50 ≤ m
        · exact htail a m ha257 ho hm
        · exact hremaining a m ha15 ho ham (Or.inr (by omega))
      · exact hremaining a m ha15 ho ham (Or.inl (by omega))

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R1

