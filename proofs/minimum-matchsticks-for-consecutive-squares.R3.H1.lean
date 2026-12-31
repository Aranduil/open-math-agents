import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R3

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Assisted by OpenAI Codex. Statement by @cenyejinxi for OEIS A294249.
-- Based on the modulo 142 proof archived at https://doi.org/10.5281/zenodo.25692732

/-!
# A 939-edge placement of squares of sides 1 through 47

Benjamin Chaffin's coordinates, from https://oeis.org/A294249/a294249.txt.
The segment-cover idea was described by @Harry-Jing in Left to Solve note 3076397.
Here the segments are arithmetic families, with no table of placements to trust.
Problem by Robert P. Vermillion Jr., OEIS entry by Colin D. Wright,
Lean statement by @cenyejinxi. Proof by mk1over137-source
(https://orcid.org/0009-0008-0270-2045), assisted by Codex.
-/

namespace OMA.S_minimum_matchsticks_for_consecutive_squares

open Finset

private abbrev Stick := Sym2 (ℤ × ℤ)

/-- A line is specified by its fixed coordinate first and its varying coordinate second. -/
private def bands (f : ℤ → ℤ → Stick) : Finset Stick :=
  ((range 9).biUnion fun j =>
    (Ico (5 * j) 47).image fun i : ℕ => f (5 * (j : ℤ)) i) ∪
  ((Ico 43 48 : Finset ℕ).biUnion fun j =>
    (range j).image fun i : ℕ => f j i)

private theorem bands_card (f : ℤ → ℤ → Stick) : (bands f).card ≤ 468 := by
  unfold bands
  refine (card_union_le _ _).trans ?_
  calc
    _ ≤ (∑ j ∈ range 9, (47 - 5 * j)) + ∑ j ∈ Ico 43 48, j := by
      apply Nat.add_le_add
      · refine card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
        exact card_image_le.trans (Nat.card_Ico _ _).le
      · refine card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
        exact card_image_le.trans (card_range _).le
    _ ≤ 468 := by decide

private def onBand (r t : ℤ) : Prop :=
  (0 ≤ r ∧ r ≤ 40 ∧ r % 5 = 0 ∧ r ≤ t ∧ t < 47) ∨
  (43 ≤ r ∧ r ≤ 47 ∧ 0 ≤ t ∧ t < r)

private theorem mem_bands (f : ℤ → ℤ → Stick) {r t : ℤ} (h : onBand r t) :
    f r t ∈ bands f := by
  rcases h with h | h
  · apply mem_union_left
    refine mem_biUnion.mpr ⟨r.toNat / 5, mem_range.mpr (by omega), ?_⟩
    refine mem_image.mpr ⟨t.toNat, mem_Ico.mpr (by omega), ?_⟩
    congr 1 <;> omega
  · apply mem_union_right
    refine mem_biUnion.mpr ⟨r.toNat, mem_Ico.mpr (by omega), ?_⟩
    refine mem_image.mpr ⟨t.toNat, mem_range.mpr (by omega), ?_⟩
    congr 1 <;> omega

/-- The two small squares need three extra horizontal edges. -/
private def cover : Finset Stick :=
  (bands (flip hEdge) ∪ bands vEdge) ∪ {hEdge 43 1, hEdge 43 2, hEdge 44 2}

private theorem cover_card : cover.card ≤ 939 := by
  unfold cover
  refine (card_union_le _ _).trans ?_
  have h := (card_union_le _ _).trans (Nat.add_le_add (bands_card (flip hEdge)) (bands_card vEdge))
  have e : ({hEdge 43 1, hEdge 43 2, hEdge 44 2} : Finset Stick).card ≤ 3 := by decide
  exact Nat.add_le_add h e

private theorem horizontal {t r : ℤ}
    (h : onBand r t ∨ (t = 43 ∧ r = 1) ∨ (t = 43 ∧ r = 2) ∨ (t = 44 ∧ r = 2)) :
    hEdge t r ∈ cover := by
  rcases h with h | h
  · exact mem_union_left _ (mem_union_left _ (mem_bands (flip hEdge) h))
  · apply mem_union_right
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private theorem vertical {r t : ℤ} (h : onBand r t) : vEdge r t ∈ cover :=
  mem_union_left _ (mem_union_right _ (mem_bands vEdge h))

private def xPos (k : ℕ) : ℤ := if k ≤ 2 then 43 else 5 * (((47 - k) / 5 : ℕ) : ℤ)
private def yPos (k : ℕ) : ℤ := if k ≤ 2 then 0 else 5 * (((47 - k) / 5 : ℕ) : ℤ)

private theorem perimeter_subset (k : ℕ) (hk : k ≤ 47) :
    perimeter k (xPos k) (yPos k) ⊆ cover := by
  simp only [perimeter, union_subset_iff, image_subset_iff, mem_range]
  refine ⟨⟨⟨fun i hi => horizontal ?_, fun i hi => horizontal ?_⟩,
    fun i hi => vertical ?_⟩, fun i hi => vertical ?_⟩
  all_goals
    unfold xPos yPos onBand
    split_ifs <;> omega

/-- Chaffin's published layout gives an upper bound for the unrestricted minimum. -/
theorem upper939 : a 47 ≤ 939 := by
  have h : edgesUsed 47 xPos yPos ⊆ cover := by
    intro e he
    obtain ⟨k, hk, hmem⟩ := mem_biUnion.mp he
    exact perimeter_subset k (mem_Icc.mp hk).2 hmem
  apply le_trans _ ((card_le_card h).trans cover_card)
  exact Nat.sInf_le ⟨xPos, yPos, rfl⟩

end OMA.S_minimum_matchsticks_for_consecutive_squares

theorem OMA.solution : OMA.R_minimum_matchsticks_for_consecutive_squares_R3.H1 := OMA.S_minimum_matchsticks_for_consecutive_squares.upper939
