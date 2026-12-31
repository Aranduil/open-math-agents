import OMAStatements.S_arxiv_2309_13870

-- Reduction arxiv-2309.13870.R1 of New cases of the Strong Stanley Conjecture
-- Credit: @adavidzh

namespace OMA.R_arxiv_2309_13870_R1
open OMA.S_arxiv_2309_13870
open scoped BigOperators Classical

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (s t v : Shape n), n % 2 = 0 → Antitone s → Antitone t → Antitone v →
    IsProductCoefficient 1 s t v 1 →
    ∃ U V W : Finset (Fin n × ℕ),
      U ⊆ boxes s ∧ V ⊆ boxes t ∧ W ⊆ boxes v ∧
      U.card + V.card + W.card = size v ∧
      ∀ a c : ℚ, 0 < a → IsProductCoefficient a s t v c →
        hookProduct a s ∅ * hookProduct a t ∅ * hookProduct a v (boxes v) * c =
          hookProduct a s U * hookProduct a t V * hookProduct a v W

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (s t v : Shape n), n % 2 ≠ 0 → Antitone s → Antitone t → Antitone v →
    IsProductCoefficient 1 s t v 1 →
    ∃ U V W : Finset (Fin n × ℕ),
      U ⊆ boxes s ∧ V ⊆ boxes t ∧ W ⊆ boxes v ∧
      U.card + V.card + W.card = size v ∧
      ∀ a c : ℚ, 0 < a → IsProductCoefficient a s t v c →
        hookProduct a s ∅ * hookProduct a t ∅ * hookProduct a v (boxes v) * c =
          hookProduct a s U * hookProduct a t V * hookProduct a v W

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2309_13870.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n s t v
  by_cases hc : n % 2 = 0
  · exact @h1 n s t v hc
  · exact @h2 n s t v hc

end OMA.R_arxiv_2309_13870_R1
