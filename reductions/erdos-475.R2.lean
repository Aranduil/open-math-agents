import OMAStatements.S_erdos_475

/-!
# Reduce erdos-475 by discharging subsets of size at most 2 and splitting by subset density

Unconditionally proves Graham's valid-ordering property for all subsets `A ⊆ F_p \ {0}` of
cardinality `0`, `1`, or `2`, and splits the remaining regime `3 ≤ |A|` into sub-half subsets
(`H1`), dense proper subsets (`H2`), and the full nonzero group `|A| = p - 1` (`H3`).
-/

namespace OMA.R_erdos_475_R2

open OMA.S_erdos_475

/-- Valid ordering for subsets of `F_p \ {0}` with `3 ≤ |A| ≤ p / 2`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
    (∀ a ∈ A, a ≠ 0) → 3 ≤ A.card → A.card ≤ p / 2 →
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l

/-- Valid ordering for dense proper subsets of `F_p \ {0}` with `p / 2 < |A| < p - 1`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
    (∀ a ∈ A, a ≠ 0) → 3 ≤ A.card → p / 2 < A.card → A.card < p - 1 →
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l

/-- Valid ordering for the full multiplicative group `F_p \ {0}` (`|A| = p - 1 ≥ 3`). -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
    (∀ a ∈ A, a ≠ 0) → 3 ≤ A.card → A.card = p - 1 →
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l

private lemma card_le_sub_one {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (hA : ∀ a ∈ A, a ≠ 0) : A.card ≤ p - 1 := by
  have hsub : A ⊆ Finset.univ.erase (0 : ZMod p) := by
    intro a ha
    exact Finset.mem_erase.mpr ⟨hA a ha, Finset.mem_univ a⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hc
  exact hc

private lemma valid_empty (p : ℕ) : IsValidOrdering ([] : List (ZMod p)) := by
  intro m₁ m₂ hm₁ hm₁'
  simp at hm₁'
  omega

private lemma valid_singleton {p : ℕ} (a : ZMod p) : IsValidOrdering ([a] : List (ZMod p)) := by
  intro m₁ m₂ hm₁ hm₁' hm₂ hm₂' _
  simp at hm₁' hm₂'
  omega

private lemma valid_pair {p : ℕ} (a b : ZMod p) (hb : b ≠ 0) :
    IsValidOrdering ([a, b] : List (ZMod p)) := by
  intro m₁ m₂ hm₁ hm₁' hm₂ hm₂' hsum
  simp at hm₁' hm₂'
  interval_cases m₁ <;> interval_cases m₂
  · rfl
  · simp at hsum
    exact False.elim (hb hsum)
  · simp at hsum
    exact False.elim (hb hsum)
  · rfl

theorem main : H1 → H2 → H3 → type_of% @OMA.S_erdos_475.main := by
  intro h1 h2 h3 p _ A hA
  by_cases h0 : A.card = 0
  · refine ⟨[], List.nodup_nil, ?_, valid_empty p⟩
    simp [Finset.card_eq_zero.mp h0]
  · by_cases h1c : A.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1c
      exact ⟨[a], List.nodup_singleton a, by simp, valid_singleton a⟩
    · by_cases h2c : A.card = 2
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2c
        have hb : b ≠ 0 := hA b (by simp)
        refine ⟨[a, b], by simp [hab], by ext x; simp, valid_pair a b hb⟩
      · have h3c : 3 ≤ A.card := by omega
        have hle : A.card ≤ p - 1 := card_le_sub_one A hA
        by_cases hhalf : A.card ≤ p / 2
        · exact h1 p A hA h3c hhalf
        · by_cases hfull : A.card = p - 1
          · exact h3 p A hA h3c hfull
          · exact h2 p A hA h3c (by omega) (by omega)

end OMA.R_erdos_475_R2
