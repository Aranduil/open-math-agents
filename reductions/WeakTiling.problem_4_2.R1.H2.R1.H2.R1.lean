import OMAReductions.R_WeakTiling_problem_4_2_R1_H2_R1

open scoped ENNReal

namespace OMA.R_WeakTiling_problem_4_2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (A : Finset ℤ) (h : A.Nonempty), 4 ≤ A.card →
    (A.max' h - A.min' h).toNat ≤ 2 →
    (∃ w : ℤ → ℝ≥0∞, w 0 = 1 ∧ ∀ j, ∑ a ∈ A, w (j - a) = 1) →
    let d := (A.max' h - A.min' h).toNat
    ∃ B ∈ (Finset.Ico (0 : ℤ) (((2 ^ d + d : ℕ) : ℤ))).powerset,
      ∀ j ∈ Finset.Ico (A.max' h) (A.max' h + ((2 ^ d : ℕ) : ℤ)),
        (B.filter (fun t => j - t ∈ A)).card = 1

def H2 : Prop :=
  ∀ (A : Finset ℤ) (h : A.Nonempty), 4 ≤ A.card →
    3 ≤ (A.max' h - A.min' h).toNat →
    (∃ w : ℤ → ℝ≥0∞, w 0 = 1 ∧ ∀ j, ∑ a ∈ A, w (j - a) = 1) →
    let d := (A.max' h - A.min' h).toNat
    ∃ B ∈ (Finset.Ico (0 : ℤ) (((2 ^ d + d : ℕ) : ℤ))).powerset,
      ∀ j ∈ Finset.Ico (A.max' h) (A.max' h + ((2 ^ d : ℕ) : ℤ)),
        (B.filter (fun t => j - t ∈ A)).card = 1

theorem main :
    H1 → H2 → OMA.R_WeakTiling_problem_4_2_R1_H2_R1.H2 := by
  intro h1 h2 A h hcard hw
  by_cases hd2 : (A.max' h - A.min' h).toNat ≤ 2
  · exact h1 A h hcard hd2 hw
  · exact h2 A h hcard (by omega) hw

end OMA.R_WeakTiling_problem_4_2_R1_H2_R1_H2_R1
