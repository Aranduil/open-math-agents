import OMAReductions.R_mo_301662_R1_H2_R1_H2_R1

/-!
Refine H2 at d = 1200.
-/

namespace OMA.R_mo_301662_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ d u v k : ℕ, 600 < d → d ≤ 1200 → 2 ≤ d → 2 ≤ u → u < v → u.Coprime v → 0 < k → k < d ^ 2 →
    Nat.primeCounting ((d * u) ^ 2) = k * u ^ 2 →
    Nat.primeCounting ((d * v) ^ 2) = k * v ^ 2 → False

def H2 : Prop :=
  ∀ d u v k : ℕ, 1200 < d → 2 ≤ d → 2 ≤ u → u < v → u.Coprime v → 0 < k → k < d ^ 2 →
    Nat.primeCounting ((d * u) ^ 2) = k * u ^ 2 →
    Nat.primeCounting ((d * v) ^ 2) = k * v ^ 2 → False

theorem main : H1 → H2 → OMA.R_mo_301662_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 d u v k hlo
  by_cases h : d ≤ 1200
  · exact h1 d u v k hlo h
  · exact h2 d u v k (Nat.lt_of_not_ge h)

end OMA.R_mo_301662_R1_H2_R1_H2_R1_H2_R1
