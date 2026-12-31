import OMAReductions.R_Erdos564_erdos_564_R1_H2_R1_H2_R1

-- Reduction Erdos564.erdos_564.R1.H2.R1.H2.R1.H2.R1 of step Erdos564.erdos_564.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos564_erdos_564_R1_H2_R1_H2_R1_H2_R1

open Finset Filter Combinatorics
open OMA.R_Erdos564_erdos_564_R1_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (d : ℝ), d ≤ 1 ∧ 0 < d ∧ ∀ᶠ n : ℕ in atTop,
  ∃ k : ℕ, d * n ≤ k ∧ k ≤ n ∧
    ∀ f : Finset (Fin (hypergraphRamsey 3 n)) → Fin 3,
      (∀ σ : Equiv.Perm (Fin 3),
        let f := σ ∘ f
        let paint := fun (g : Finset (Fin (hypergraphRamsey 3 n)) → Bool) (e : Finset (Fin (hypergraphRamsey 3 n))) =>
          if f e = 2 then g e else decide (f e = 1)
        let wins := fun (g : Finset (Fin (hypergraphRamsey 3 n)) → Bool) (p : Finset (Fin (hypergraphRamsey 3 n)) × Bool) =>
          ∀ e : Finset (Fin (hypergraphRamsey 3 n)), e ⊆ p.1 → e.card = 3 → paint g e = p.2
        ∃ A : Finset (Finset (Fin (hypergraphRamsey 3 n)) × Bool), A.Nonempty ∧ ∀ p ∈ A, p.1.card = n ∧
          (∃ F : Finset (Finset (Fin (hypergraphRamsey 3 n))), F.card = n / 6 ∧
            (∀ e ∈ F, e ⊆ p.1 ∧ e.card = 3 ∧ f e = 2) ∧
            ∀ e ∈ F, ∀ z ∈ F, e ≠ z → Disjoint e z) ∧
          ∃ g : Finset (Fin (hypergraphRamsey 3 n)) → Bool, wins g p ∧
            (∀ q ∈ A, wins g q → q = p) ∧
            ∀ e ⊆ p.1, e.card = 3 → f e = 2 →
              ∃ q ∈ A, q.2 ≠ p.2 ∧ e ⊆ q.1 ∧
                (∀ z ⊆ p.1, z ⊆ q.1 → z.card = 3 → z = e) ∧
                wins (Function.update g e (!g e)) q) →
      ∃ T : Finset (Fin (hypergraphRamsey 3 n)), T.card = k ∧
        ∃ b : Fin 3, ∀ e : Finset (Fin (hypergraphRamsey 3 n)),
          e ⊆ T → e.card = 3 → f e = b

/-- Second half. -/
def H2 : Prop :=
  ∃ (d : ℝ), ¬ d ≤ 1 ∧ 0 < d ∧ ∀ᶠ n : ℕ in atTop,
  ∃ k : ℕ, d * n ≤ k ∧ k ≤ n ∧
    ∀ f : Finset (Fin (hypergraphRamsey 3 n)) → Fin 3,
      (∀ σ : Equiv.Perm (Fin 3),
        let f := σ ∘ f
        let paint := fun (g : Finset (Fin (hypergraphRamsey 3 n)) → Bool) (e : Finset (Fin (hypergraphRamsey 3 n))) =>
          if f e = 2 then g e else decide (f e = 1)
        let wins := fun (g : Finset (Fin (hypergraphRamsey 3 n)) → Bool) (p : Finset (Fin (hypergraphRamsey 3 n)) × Bool) =>
          ∀ e : Finset (Fin (hypergraphRamsey 3 n)), e ⊆ p.1 → e.card = 3 → paint g e = p.2
        ∃ A : Finset (Finset (Fin (hypergraphRamsey 3 n)) × Bool), A.Nonempty ∧ ∀ p ∈ A, p.1.card = n ∧
          (∃ F : Finset (Finset (Fin (hypergraphRamsey 3 n))), F.card = n / 6 ∧
            (∀ e ∈ F, e ⊆ p.1 ∧ e.card = 3 ∧ f e = 2) ∧
            ∀ e ∈ F, ∀ z ∈ F, e ≠ z → Disjoint e z) ∧
          ∃ g : Finset (Fin (hypergraphRamsey 3 n)) → Bool, wins g p ∧
            (∀ q ∈ A, wins g q → q = p) ∧
            ∀ e ⊆ p.1, e.card = 3 → f e = 2 →
              ∃ q ∈ A, q.2 ≠ p.2 ∧ e ⊆ q.1 ∧
                (∀ z ⊆ p.1, z ⊆ q.1 → z.card = 3 → z = e) ∧
                wins (Function.update g e (!g e)) q) →
      ∃ T : Finset (Fin (hypergraphRamsey 3 n)), T.card = k ∧
        ∃ b : Fin 3, ∀ e : Finset (Fin (hypergraphRamsey 3 n)),
          e ⊆ T → e.card = 3 → f e = b

theorem main : H1 → H2 →
    OMA.R_Erdos564_erdos_564_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨d, _hc, hrest⟩
  exact ⟨d, hrest⟩

end OMA.R_Erdos564_erdos_564_R1_H2_R1_H2_R1_H2_R1
