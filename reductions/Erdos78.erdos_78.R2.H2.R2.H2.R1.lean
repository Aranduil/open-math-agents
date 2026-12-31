import OMAReductions.R_Erdos78_erdos_78_R2_H2_R2

-- Reduction Erdos78.erdos_78.R2.H2.R2.H2.R1 of step Erdos78.erdos_78.R2.H2.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos78_erdos_78_R2_H2_R2_H2_R1

open Filter Real ComplexityTheory Erdos78

/-- First half. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ f : List Bool × ℕ × ℕ → Bool, IsPolyTime f ∧
    ∀ᶠ n : ℕ in atTop,
      let m := ⌈c * log n⌉₊ / 2 / 2
      let r := m / 2
      let bit := fun x y : Fin n => f (List.replicate n true, x.val, y.val)
      (∀ x y : Fin n, x < y → bit y x = false) ∧
      ∀ b : Bool, ∃ E : Finset (Finset (Fin n) × Finset (Fin n)),
        E.card < m.choose r * m.choose r ∧
        ∀ U V : Finset (Fin n), U.card = r → V.card = r →
          (∀ x ∈ U, ∀ y ∈ V, x < y) →
          (¬ ∃ x ∈ U, ∃ y ∈ V, bit x y = b) → (U, V) ∈ E

/-- Second half. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ¬ c ≤ 1 ∧ ∃ f : List Bool × ℕ × ℕ → Bool, IsPolyTime f ∧
    ∀ᶠ n : ℕ in atTop,
      let m := ⌈c * log n⌉₊ / 2 / 2
      let r := m / 2
      let bit := fun x y : Fin n => f (List.replicate n true, x.val, y.val)
      (∀ x y : Fin n, x < y → bit y x = false) ∧
      ∀ b : Bool, ∃ E : Finset (Finset (Fin n) × Finset (Fin n)),
        E.card < m.choose r * m.choose r ∧
        ∀ U V : Finset (Fin n), U.card = r → V.card = r →
          (∀ x ∈ U, ∀ y ∈ V, x < y) →
          (¬ ∃ x ∈ U, ∃ y ∈ V, bit x y = b) → (U, V) ∈ E

theorem main : H1 → H2 →
    OMA.R_Erdos78_erdos_78_R2_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hpos, _hle, hrest⟩
  exact ⟨c, _hpos, hrest⟩

end OMA.R_Erdos78_erdos_78_R2_H2_R2_H2_R1
