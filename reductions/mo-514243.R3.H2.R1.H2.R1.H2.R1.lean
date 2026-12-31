import OMAReductions.R_mo_514243_R3_H2_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_mo_514243_R3_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → ∀ a b c : ℝ, b ≠ 0 →
    (∀ q ∈ OMA.S_mo_514243.cells n, a * q.1 + b * q.2 ≠ c) →
    ∑ q ∈ OMA.S_mo_514243.cells n, (if a * q.1 + b * q.2 < c then q.1.choose q.2 else 0) ≠
      ∑ q ∈ OMA.S_mo_514243.cells n, (if c < a * q.1 + b * q.2 then q.1.choose q.2 else 0)

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → ∀ a b c : ℝ, b ≠ 0 →
    (∀ q ∈ OMA.S_mo_514243.cells n, a * q.1 + b * q.2 ≠ c) →
    ∑ q ∈ OMA.S_mo_514243.cells n, (if a * q.1 + b * q.2 < c then q.1.choose q.2 else 0) ≠
      ∑ q ∈ OMA.S_mo_514243.cells n, (if c < a * q.1 + b * q.2 then q.1.choose q.2 else 0)

theorem main : H1 → H2 → OMA.R_mo_514243_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_514243_R3_H2_R1_H2_R1_H2_R1
