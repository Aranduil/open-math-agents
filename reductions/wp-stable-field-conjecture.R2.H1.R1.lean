import OMAReductions.R_wp_stable_field_conjecture_R2

-- Credit: @qixingyiguan
namespace OMA.R_wp_stable_field_conjecture_R2_H1_R1

open OMA.S_wp_stable_field_conjecture
open Module Polynomial

/-- Stability ascends along finite field extensions. -/
def H1 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L],
    Infinite K → IsStableField K → IsStableField L

/-- The obstruction needed over the enlarged base is only prime Galois degree. -/
def H2 : Prop :=
  ∀ (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L],
    Infinite F → IsStableField F → ¬ Nat.Prime (finrank F L)

theorem main : H1 → H2 → OMA.R_wp_stable_field_conjecture_R2.H1 := by
  intro transfer exclude K _ _ hi hs
  have trivialDegree (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
      [IsGalois K L] : finrank K L = 1 := by
    by_contra hn
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
    rw [← IsGalois.card_aut_eq_finrank K L] at hd
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hd
    let F := IntermediateField.fixedField (Subgroup.zpowers g)
    have hF : Infinite F := Infinite.of_injective (algebraMap K F) (algebraMap K F).injective
    have hdeg : finrank F L = p :=
      (IntermediateField.finrank_fixedField_eq_card (Subgroup.zpowers g)).trans
        ((Nat.card_zpowers g).trans hg)
    apply exclude F L hF (transfer K F hi hs)
    rw [hdeg]
    exact hp
  constructor
  intro f hf
  let : IsGalois K f.SplittingField := IsGalois.of_separable_splitting_field hf
  have hd := trivialDegree f.SplittingField
  have hb : Function.Bijective (algebraMap K f.SplittingField) :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd
  exact Splits.of_splits_map (algebraMap K f.SplittingField) (SplittingField.splits f)
    (fun x _ => hb.2 x)

end OMA.R_wp_stable_field_conjecture_R2_H1_R1
