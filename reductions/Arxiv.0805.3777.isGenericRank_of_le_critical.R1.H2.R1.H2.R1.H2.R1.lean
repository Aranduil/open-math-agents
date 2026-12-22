import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a m : ℕ, 3 ≤ a → a ≤ m → m ≤ 3 → m < (a - 1) * (m - 1) →
    (∀ p : ℕ, (a, m, m) ≠ (3, 2 * p + 1, 2 * p + 1)) →
    a ≠ 5 → a ≠ 6 → (a, m) ≠ (7, 8) →
    let r := a * m * m ⌈/⌉ (a + m + m - 2)
    let D := 2 * (a * m * m) + 1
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

def H2 : Prop :=
  ∀ a m : ℕ, 3 ≤ a → a ≤ m → 4 ≤ m → m < (a - 1) * (m - 1) →
    (∀ p : ℕ, (a, m, m) ≠ (3, 2 * p + 1, 2 * p + 1)) →
    a ≠ 5 → a ≠ 6 → (a, m) ≠ (7, 8) →
    let r := a * m * m ⌈/⌉ (a + m + m - 2)
    let D := 2 * (a * m * m) + 1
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

theorem main :
    H1 → H2 →
      OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 a m ha ham hcrit hodd h5 h6 h78
  by_cases hm3 : m ≤ 3
  · exact h1 a m ha ham hm3 hcrit hodd h5 h6 h78
  · exact h2 a m ha ham (by omega) hcrit hodd h5 h6 h78

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1
