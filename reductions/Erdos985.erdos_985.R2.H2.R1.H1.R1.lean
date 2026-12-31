import OMAReductions.R_Erdos985_erdos_985_R2_H2_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_Erdos985_erdos_985_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 150 → ∀ [NeZero m] (χ : DirichletCharacter ℂ m), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → ∀ [NeZero m] (χ : DirichletCharacter ℂ m), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

theorem main : H1 → H2 → OMA.R_Erdos985_erdos_985_R2_H2_R1.H1 := by
  intro h1 h2 m hhi
  by_cases h : m ≤ 150
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos985_erdos_985_R2_H2_R1_H1_R1
