import OMAStatements.S_mo_162558

namespace OMA.R_mo_162558_R1

open OMA.S_mo_162558

def H1 : Prop :=
  ∀ N : ℕ, ∀ b₁ b₂ : ℝ, b₁ ≤ b₂ →
    Set.Finite {triple : ℕ × ℕ × ℕ |
      let (p, q₁, q₂) := triple
      p.Prime ∧ q₁.Prime ∧ (q₂.Prime ∨ q₂ = 1) ∧
        N = p + q₁ * q₂ ∧ (q₂ : ℝ) ≤ b₂} →
    representationCount N b₁ ≤ representationCount N b₂

def H2 : Prop :=
  ∀ N : ℕ, ∀ b : ℝ,
    Set.Finite {triple : ℕ × ℕ × ℕ |
      let (p, q₁, q₂) := triple
      p.Prime ∧ q₁.Prime ∧ (q₂.Prime ∨ q₂ = 1) ∧
        N = p + q₁ * q₂ ∧ (q₂ : ℝ) ≤ b}

def H3 : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 8 ∧
    ∀ m : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      m ≤ representationCount N ((N : ℝ) ^ θ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_162558.main := by
  intro h1 h2 h3
  obtain ⟨θ, hθ0, hθ1, hbound⟩ := h3
  refine ⟨θ, hθ0, hθ1, 1, by norm_num, ?_⟩
  intro m
  obtain ⟨N₀, hN₀⟩ := hbound m
  refine ⟨N₀, ?_⟩
  intro N hN hev
  have hle : (N : ℝ) ^ θ ≤ 1 * (N : ℝ) ^ θ := by linarith
  exact (hN₀ N hN hev).trans (h1 N _ _ hle (h2 N _))

end OMA.R_mo_162558_R1
