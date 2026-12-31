import OMAReductions.R_mo_294612_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_mo_294612_R1_H2_R1_H1_R1

open MeasureTheory Set
open scoped ENNReal
open OMA.S_mo_294612 (Euclidean Semianalytic Subanalytic)

def H1 : Prop :=
  ∀ n m : ℕ, n ≤ 150 → ∀ (A : Set (Euclidean n × Euclidean m))
      (F : Euclidean n × Euclidean m → ℝ),
    IsCompact A → Subanalytic A → AnalyticOnNhd ℝ F A →
    (¬ ∃ (hm : m = 1) (K : Set (Euclidean n)) (H : Euclidean n → ℝ)
        (G : Euclidean m → ℝ),
        IsCompact K ∧ AnalyticOnNhd ℝ H univ ∧ AnalyticOnNhd ℝ G univ ∧
          A = K ×ˢ {y | y (⟨0, by omega⟩ : Fin m) ∈ Icc (-1 : ℝ) 1} ∧
          F = (fun z => H z.1 * G z.2)) →
    ∃ B : Set (Euclidean m), Subanalytic B ∧ (B = ∅ ∨ dimH B < (m : ℝ≥0∞)) ∧
      AnalyticOnNhd ℝ (fun y => ∫ x in {x | (x, y) ∈ A}, F (x, y)) Bᶜ

def H2 : Prop :=
  ∀ n m : ℕ, 150 < n → n ≤ 300 → ∀ (A : Set (Euclidean n × Euclidean m))
      (F : Euclidean n × Euclidean m → ℝ),
    IsCompact A → Subanalytic A → AnalyticOnNhd ℝ F A →
    (¬ ∃ (hm : m = 1) (K : Set (Euclidean n)) (H : Euclidean n → ℝ)
        (G : Euclidean m → ℝ),
        IsCompact K ∧ AnalyticOnNhd ℝ H univ ∧ AnalyticOnNhd ℝ G univ ∧
          A = K ×ˢ {y | y (⟨0, by omega⟩ : Fin m) ∈ Icc (-1 : ℝ) 1} ∧
          F = (fun z => H z.1 * G z.2)) →
    ∃ B : Set (Euclidean m), Subanalytic B ∧ (B = ∅ ∨ dimH B < (m : ℝ≥0∞)) ∧
      AnalyticOnNhd ℝ (fun y => ∫ x in {x | (x, y) ∈ A}, F (x, y)) Bᶜ

theorem main : H1 → H2 → OMA.R_mo_294612_R1_H2_R1.H1 := by
  intro h1 h2 n m hhi
  by_cases h : n ≤ 150
  · exact h1 n m h
  · exact h2 n m (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_294612_R1_H2_R1_H1_R1
