import OMAReductions.R_g_condorcet_dimension_4_or_5_R2
import Mathlib

/- A blocker is ranked above the entire test set by at least half the voters.
Inside a smallest closed family every candidate has a private test set.
In particular the family is an antichain for unanimous preference. -/
namespace OMA.R_g_condorcet_dimension_4_or_5_R2_H2_R1
open Finset OMA.S_g_condorcet_dimension_4_or_5

def H1 : Prop :=
  ∀ (n m : ℕ) (P : Fin n → (Fin m ≃ Fin m)), 0 < n →
    ¬ (∃ C : Finset (Fin m), C.Nonempty ∧ C.card ≤ 36 ∧
      (∀ x ∈ C, ∀ y ∉ C, 2 * (univ.filter fun v => P v y < P v x).card < n) ∧
      (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C,
        2 * (univ.filter fun v => P v x < P v y).card = n →
        2 * (univ.filter fun v => P v x < P v z).card = n → y = z)) →
    let B := fun (S : Finset (Fin m)) (x : Fin m) =>
      n ≤ 2 * (univ.filter fun v => ∀ s ∈ S, P v x < P v s).card
    ∀ C : Finset (Fin m), 5 ≤ C.card → C.card ≤ 36 →
      (∀ S ⊆ C, S.card ≤ 4 → ∃ x ∈ C, B S x) →
      (∀ x ∈ C, ∃ S ⊆ C.erase x, S.card ≤ 4 ∧ B S x ∧ ∀ y ∈ C, B S y → y = x) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ v, P v x < P v y) → False

def H2 : Prop :=
  ∀ (n m : ℕ) (P : Fin n → (Fin m ≃ Fin m)), 0 < n →
    ¬ (∃ C : Finset (Fin m), C.Nonempty ∧ C.card ≤ 36 ∧
      (∀ x ∈ C, ∀ y ∉ C, 2 * (univ.filter fun v => P v y < P v x).card < n) ∧
      (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C,
        2 * (univ.filter fun v => P v x < P v y).card = n →
        2 * (univ.filter fun v => P v x < P v z).card = n → y = z)) →
    let B := fun (S : Finset (Fin m)) (x : Fin m) =>
      n ≤ 2 * (univ.filter fun v => ∀ s ∈ S, P v x < P v s).card
    ∀ C : Finset (Fin m), 5 ≤ C.card → 36 < C.card →
      (∀ S ⊆ C, S.card ≤ 4 → ∃ x ∈ C, B S x) →
      (∀ x ∈ C, ∃ S ⊆ C.erase x, S.card ≤ 4 ∧ B S x ∧ ∀ y ∈ C, B S y → y = x) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ v, P v x < P v y) → False

theorem main : H1 → H2 → OMA.R_g_condorcet_dimension_4_or_5_R2.H2 := by
  classical
  intro h₁ h₂ n m P hn hcore
  by_contra h
  let votes := fun (S : Finset (Fin m)) (x : Fin m) =>
    univ.filter fun v => ∀ s ∈ S, P v x < P v s
  let B := fun S x => n ≤ 2 * (votes S x).card
  have outside (S : Finset (Fin m)) (x : Fin m) (hx : B S x) : x ∉ S := by
    have pos : 0 < (votes S x).card := by unfold B at hx; omega
    obtain ⟨v,hv⟩ := card_pos.mp pos
    exact fun hm => lt_irrefl _ ((mem_filter.mp hv).2 x hm)
  let F : Set (Finset (Fin m)) := {C | ∀ S ⊆ C, S.card ≤ 4 → ∃ x ∈ C, B S x}
  have full : univ ∈ F := by
    intro S _ hs
    by_contra he
    apply h
    refine ⟨S,hs,?_⟩
    intro x _
    exact lt_of_not_ge fun hx => he ⟨x,mem_univ _,hx⟩
  obtain ⟨C,hC,hmin⟩ := Set.exists_min_image F Finset.card (Set.toFinite _) ⟨univ,full⟩
  change ∀ S ⊆ C, S.card ≤ 4 → ∃ x ∈ C, B S x at hC
  have large : 5 ≤ C.card := by
    by_contra! small
    obtain ⟨x,hx,hb⟩ := hC C (Subset.refl _) (by omega)
    exact outside C x hb hx
  have priv : ∀ x ∈ C, ∃ S ⊆ C.erase x, S.card ≤ 4 ∧ B S x ∧ ∀ y ∈ C, B S y → y = x := by
    intro x hx
    have bad : ¬ ∀ S ⊆ C.erase x, S.card ≤ 4 → ∃ y ∈ C.erase x, B S y :=
      fun he => (card_erase_lt_of_mem hx).not_ge (hmin _ he)
    push Not at bad
    obtain ⟨S,hs,h4,fail⟩ := bad
    have uniq : ∀ y ∈ C, B S y → y = x := by
      intro y hy hb
      exact Classical.byContradiction fun hne => fail y (mem_erase.mpr ⟨hne,hy⟩) hb
    obtain ⟨y,hy,hb⟩ := hC S (hs.trans (erase_subset x C)) h4
    exact ⟨S,hs,h4,uniq y hy hb ▸ hb,uniq⟩
  have anti : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ v, P v x < P v y := by
    intro x hx y hy hxy
    obtain ⟨S,_,_,hb,hu⟩ := priv x hx
    by_contra! hall
    have sub : votes S x ⊆ votes S y := by
      intro v hv
      exact mem_filter.mpr ⟨mem_univ _,fun s hs =>
        lt_of_le_of_lt (hall v) ((mem_filter.mp hv).2 s hs)⟩
    exact hxy (hu y hy (le_trans hb (Nat.mul_le_mul_left 2 (card_le_card sub)))).symm
  rcases le_or_gt C.card 36 with le | gt
  · exact h₁ n m P hn hcore C large le hC priv anti
  · exact h₂ n m P hn hcore C large gt hC priv anti

end OMA.R_g_condorcet_dimension_4_or_5_R2_H2_R1
