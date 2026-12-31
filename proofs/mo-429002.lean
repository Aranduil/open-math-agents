import OMAStatements.S_mo_429002
import Mathlib

open OMA.S_mo_429002

private theorem choose_gap {a k : ℕ} (hk : 4 ≤ k) (ha : a < k) :
    a.choose 2 + k < k.choose 2 + a := by
  induction k, hk using Nat.le_induction with
  | base =>
    interval_cases a <;> decide
  | succ k hk ih =>
    have hpascal : (k + 1).choose 2 = k + k.choose 2 := by
      rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with hlt | rfl
    · have h := ih hlt
      omega
    · omega

theorem OMA.solution : type_of% @OMA.S_mo_429002.main := by
  intro n k E hE hk hEnough
  constructor
  · constructor
    · rintro ⟨X, hX, hClique⟩
      -- Select every edge outside the clique.
      refine ⟨X, Finset.subset_univ X, E \ X.powersetCard 2, Finset.sdiff_subset, ?_, ?_, ?_⟩
      · intro x _ e he hxe
        by_cases h : e ∈ X.powersetCard 2
        · exact Or.inl ((Finset.mem_powersetCard.mp h).1 hxe)
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨he, h⟩)
      · simp [hX]
      · rw [Finset.card_sdiff_of_subset hClique, Finset.card_powersetCard, hX]
        omega
    · rintro ⟨X, _, Y, hY, hCover, hCost, hSize⟩
      have hXle : X.card ≤ k := by simpa using hCost
      -- Every unselected edge has both endpoints in the selected vertex set.
      have hInside : E \ Y ⊆ X.powersetCard 2 := by
        intro e he
        obtain ⟨heE, heY⟩ := Finset.mem_sdiff.mp he
        refine Finset.mem_powersetCard.mpr ⟨?_, hE e heE⟩
        intro x hx
        exact (hCover x (Finset.mem_univ x) e heE hx).resolve_right heY
      have hInsideCard := Finset.card_le_card hInside
      rw [Finset.card_powersetCard] at hInsideCard
      have hSplit := Finset.card_sdiff_add_card_eq_card hY
      have hX : X.card = k := by
        by_contra hne
        have hgap := choose_gap hk (lt_of_le_of_ne hXle hne)
        omega
      have hAll : E \ Y = X.powersetCard 2 := by
        apply Finset.eq_of_subset_of_card_le hInside
        rw [Finset.card_powersetCard, hX]
        omega
      exact ⟨X, hX, hAll ▸ Finset.sdiff_subset⟩
  · calc
      (∑ e ∈ E, e.card) = ∑ _e ∈ E, (2 : ℕ) := Finset.sum_congr rfl hE
      _ = 2 * E.card := by simp [Nat.mul_comm]
