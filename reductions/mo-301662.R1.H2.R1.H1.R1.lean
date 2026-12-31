import OMAReductions.R_mo_301662_R1_H2_R1

/-!
Bisect H1 at d = 150.
-/

namespace OMA.R_mo_301662_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ d u v k : ℕ, d ≤ 150 → 2 ≤ d → 2 ≤ u → u < v → u.Coprime v → 0 < k → k < d ^ 2 →
    Nat.primeCounting ((d * u) ^ 2) = k * u ^ 2 →
    Nat.primeCounting ((d * v) ^ 2) = k * v ^ 2 → False

def H2 : Prop :=
  ∀ d u v k : ℕ, 150 < d → d ≤ 300 → 2 ≤ d → 2 ≤ u → u < v → u.Coprime v → 0 < k → k < d ^ 2 →
    Nat.primeCounting ((d * u) ^ 2) = k * u ^ 2 →
    Nat.primeCounting ((d * v) ^ 2) = k * v ^ 2 → False

theorem main : H1 → H2 → OMA.R_mo_301662_R1_H2_R1.H1 := by
  intro h1 h2 d u v k hhi
  by_cases h : d ≤ 150
  · exact h1 d u v k h
  · exact h2 d u v k (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_301662_R1_H2_R1_H1_R1
