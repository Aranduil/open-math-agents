import OMAStatements.S_mo_168455

namespace OMA.R_mo_168455_R1

open OMA.S_mo_168455

def H1 : Prop :=
  ∀ A₁ A₂ : Set ℕ, A₁ ⊆ A₂ → ∀ x : ℝ, UsesPartialQuotients A₁ x → UsesPartialQuotients A₂ x

def H2 : Prop :=
  ∀ A : Set ℕ, ∀ x : ℝ, UsesPartialQuotients A x → 0 ≤ x ∧ x ≤ 1

def H3 : Prop :=
  Set.Infinite {pq : ℕ × ℕ | Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 < pq.2 ∧
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ UsesPartialQuotients {p | Nat.Prime p} x ∧
      ∃ n : ℕ, (GenContFract.of x).convs n = (pq.1 : ℝ) / (pq.2 : ℝ)}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_168455.main := by
  intro _h1 _h2 h3
  refine ⟨{p | Nat.Prime p}, Set.Subset.rfl, ?_⟩
  refine h3.mono ?_
  rintro pq ⟨hp1, hp2, hlt, x, _hx0, _hx1, huse, n, hconv⟩
  exact ⟨hp1, hp2, hlt, x, huse, n, hconv⟩

end OMA.R_mo_168455_R1
