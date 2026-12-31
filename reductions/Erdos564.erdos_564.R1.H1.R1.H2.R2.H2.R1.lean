import OMAReductions.R_Erdos564_erdos_564_R1_H1_R1_H2_R2

-- Reduction Erdos564.erdos_564.R1.H1.R1.H2.R2.H2.R1 of step Erdos564.erdos_564.R1.H1.R1.H2.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R2_H2_R1

open Finset Filter
open scoped Classical
open OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∃ (d : ℝ), d ≤ 1 ∧ 0 < d ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, ∀ g : Finset (Fin m) → Fin 4,
    (∀ S : Finset (Fin m), S.card = ⌈d * k⌉₊ → ∀ b : Fin 4,
      ∃ e ∈ S.powersetCard 3, g e ≠ b) →
    ∃ (U : Finset (Finset (Fin m))) (f : Finset (Fin m) → Fin 3)
      (rank : Finset (Fin m) × Fin 3 → ℕ)
      (par : Finset (Fin m) × Fin 3 → Option (Finset (Fin m) × Fin 3)),
    let I := (((univ : Finset (Fin m)).powersetCard k) ×ˢ (univ : Finset (Fin 3))).filter
      (fun a => ∀ e ∈ a.1.powersetCard 3, e ∉ U → f e = a.2)
    let A (a : Finset (Fin m) × Fin 3) := a.1.powersetCard 3 ∩ U
    let w (s : Finset (Finset (Fin m))) := 3^(U.card-s.card)
    let saving (a : Finset (Fin m) × Fin 3) := (par a).elim 0 (fun b => w (A a ∪ A b))
    (∀ a ∈ I, ∀ b, par a = some b → b ∈ I ∧ rank b < rank a ∧ b.2 = a.2) ∧
    (∑ a ∈ I, w (A a)) < 3^U.card + ∑ a ∈ I, saving a

/-- Second half. -/
def H2 : Prop :=
  ∃ (d : ℝ), ¬ d ≤ 1 ∧ 0 < d ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, ∀ g : Finset (Fin m) → Fin 4,
    (∀ S : Finset (Fin m), S.card = ⌈d * k⌉₊ → ∀ b : Fin 4,
      ∃ e ∈ S.powersetCard 3, g e ≠ b) →
    ∃ (U : Finset (Finset (Fin m))) (f : Finset (Fin m) → Fin 3)
      (rank : Finset (Fin m) × Fin 3 → ℕ)
      (par : Finset (Fin m) × Fin 3 → Option (Finset (Fin m) × Fin 3)),
    let I := (((univ : Finset (Fin m)).powersetCard k) ×ˢ (univ : Finset (Fin 3))).filter
      (fun a => ∀ e ∈ a.1.powersetCard 3, e ∉ U → f e = a.2)
    let A (a : Finset (Fin m) × Fin 3) := a.1.powersetCard 3 ∩ U
    let w (s : Finset (Finset (Fin m))) := 3^(U.card-s.card)
    let saving (a : Finset (Fin m) × Fin 3) := (par a).elim 0 (fun b => w (A a ∪ A b))
    (∀ a ∈ I, ∀ b, par a = some b → b ∈ I ∧ rank b < rank a ∧ b.2 = a.2) ∧
    (∑ a ∈ I, w (A a)) < 3^U.card + ∑ a ∈ I, saving a

theorem main : H1 → H2 →
    OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨d, _hc, hrest⟩
  exact ⟨d, hrest⟩

end OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R2_H2_R1
