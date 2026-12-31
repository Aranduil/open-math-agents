import OMAReductions.R_Erdos564_erdos_564_R1_H1_R3_H2_R1

-- Reduction Erdos564.erdos_564.R1.H1.R3.H2.R1.H2.R1 of step Erdos564.erdos_564.R1.H1.R3.H2.R1.H2
-- Credit: @adavidzh

open Filter Finset

namespace OMA.R_Erdos564_erdos_564_R1_H1_R3_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∃ (d : ℕ), d % 2 = 0 ∧ 0 < d ∧ ∀ᶠ k : ℕ in atTop,
  let n := 2 ^ (2 ^ (k / d))
  ∃ (c : Finset (Fin n × Fin n) → Fin 3)
    (bad : (S : Finset (Fin n)) → Finset (↥S → Fin n)),
    (∑ S ∈ powersetCard k (univ : Finset (Fin n)), (bad S).card) < n ^ k ∧
    ∀ (S : Finset (Fin n)), S.card = k → ∀ (x : Fin n → Fin n) (b : Fin 3),
      (∀ e : Finset (Fin n), e ⊆ S → e.card = 3 → c (e.image fun i => (i, x i)) = b) →
      (fun i : ↥S => x i.val) ∈ bad S

/-- Second half. -/
def H2 : Prop :=
  ∃ (d : ℕ), d % 2 ≠ 0 ∧ 0 < d ∧ ∀ᶠ k : ℕ in atTop,
  let n := 2 ^ (2 ^ (k / d))
  ∃ (c : Finset (Fin n × Fin n) → Fin 3)
    (bad : (S : Finset (Fin n)) → Finset (↥S → Fin n)),
    (∑ S ∈ powersetCard k (univ : Finset (Fin n)), (bad S).card) < n ^ k ∧
    ∀ (S : Finset (Fin n)), S.card = k → ∀ (x : Fin n → Fin n) (b : Fin 3),
      (∀ e : Finset (Fin n), e ⊆ S → e.card = 3 → c (e.image fun i => (i, x i)) = b) →
      (fun i : ↥S => x i.val) ∈ bad S

theorem main : H1 → H2 →
    OMA.R_Erdos564_erdos_564_R1_H1_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨d, _hc, hrest⟩
  exact ⟨d, hrest⟩

end OMA.R_Erdos564_erdos_564_R1_H1_R3_H2_R1_H2_R1
