import OMAReductions.R_Kourovka_1_40_kourovka_1_40_R1

/-!
# Abelian vs. Non-Abelian Intersection Split for `Kourovka.1.40.kourovka_1_40.R1.H2`

Splits the open non-central intersection regime of Kourovka Notebook Problem 1.40 cleanly by
whether the normal intersection `H ⊓ K` is abelian or non-abelian:
- `H1`: `H ⊓ K` is abelian (`∀ x ∈ H ⊓ K, ∀ y ∈ H ⊓ K, x * y = y * x`) but not central in `G`;
- `H2`: `H ⊓ K` is non-abelian (`∃ x ∈ H ⊓ K, ∃ y ∈ H ⊓ K, x * y ≠ y * x`).
-/

namespace OMA.R_Kourovka_1_40_kourovka_1_40_R1_H2_R2

open Kourovka.«1.40»

/-- Abelian non-central normal intersection `H ⊓ K`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G),
    H.Normal → K.Normal → IsEngelGroup H → IsEngelGroup K → H ⊔ K = ⊤ →
    ¬ H ⊓ K ≤ Subgroup.center G →
    (∀ x ∈ H ⊓ K, ∀ y ∈ H ⊓ K, x * y = y * x) →
    IsEngelGroup G

/-- Non-abelian normal intersection `H ⊓ K`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G),
    H.Normal → K.Normal → IsEngelGroup H → IsEngelGroup K → H ⊔ K = ⊤ →
    ¬ H ⊓ K ≤ Subgroup.center G →
    (∃ x ∈ H ⊓ K, ∃ y ∈ H ⊓ K, x * y ≠ y * x) →
    IsEngelGroup G

theorem main : H1 → H2 → OMA.R_Kourovka_1_40_kourovka_1_40_R1.H2 := by
  intro h1 h2 G _ H K hH hK hHE hKE hsup hnc
  by_cases hab : ∀ x ∈ H ⊓ K, ∀ y ∈ H ⊓ K, x * y = y * x
  · exact h1 G H K hH hK hHE hKE hsup hnc hab
  · push Not at hab
    exact h2 G H K hH hK hHE hKE hsup hnc hab

end OMA.R_Kourovka_1_40_kourovka_1_40_R1_H2_R2
