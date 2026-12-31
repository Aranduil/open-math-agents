import OMAReductions.R_mo_478719_R1_H3_R2_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_mo_478719_R1_H3_R2_H2_R1_H1_R1

open OMA.S_mo_478719 Classical

def H1 : Prop :=
  ∀ k n : ℕ, k ≤ 150 → k < n → ∀ X : Type, Cardinal.mk X = Cardinal.aleph k →
    ∀ (F : Finset X → Finset X) (ε : ℝ), 0 < ε →
      ∃ s : Finset X, s.Nonempty ∧
        win s (fun _ => (s.card : ℝ)⁻¹) (fun l => F l.toFinset) n [] <
          ((↑(n-k : ℕ) : ℝ) / (n+1)) + ε

def H2 : Prop :=
  ∀ k n : ℕ, 150 < k → k ≤ 300 → k < n → ∀ X : Type, Cardinal.mk X = Cardinal.aleph k →
    ∀ (F : Finset X → Finset X) (ε : ℝ), 0 < ε →
      ∃ s : Finset X, s.Nonempty ∧
        win s (fun _ => (s.card : ℝ)⁻¹) (fun l => F l.toFinset) n [] <
          ((↑(n-k : ℕ) : ℝ) / (n+1)) + ε

theorem main : H1 → H2 → OMA.R_mo_478719_R1_H3_R2_H2_R1.H1 := by
  intro h1 h2 k n hhi
  by_cases h : k ≤ 150
  · exact h1 k n h
  · exact h2 k n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_478719_R1_H3_R2_H2_R1_H1_R1
