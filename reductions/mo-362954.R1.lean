import OMAStatements.S_mo_362954

-- Reduction mo-362954.R1 of When is a $k$-distance-transitive graph already distance-transitive?
-- Credit: @adavidzh

namespace OMA.R_mo_362954_R1
open OMA.S_mo_362954

/-- First half. -/
def H1 : Prop :=
  ∃ (K : ℕ), K % 2 = 0 ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    KDistTrans G K → DistTrans G

/-- Second half. -/
def H2 : Prop :=
  ∃ (K : ℕ), K % 2 ≠ 0 ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    KDistTrans G K → DistTrans G

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_362954.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨K, _hc, hrest⟩
  exact ⟨K, hrest⟩

end OMA.R_mo_362954_R1
