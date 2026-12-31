import OMAReductions.R_g_dmn_metric_regularity_R1

open OMA.S_g_dmn_metric_regularity

namespace OMA.R_g_dmn_metric_regularity_R1_H2_R1

/-- The step in dimensions 0, 1 and 2. -/
def H1 : Prop :=
  ∀ (n : ℕ) (_ : n ≤ 2) (f : Space n → WithTop ℝ) (x : Space n) (a : ℝ),
    LowerSemicontinuous f → f x = ↑a → IsLocalMin f x → Subgrad f x 0 →
    ProxRegular f x a → SubdiffContinuous f x a → MetricRegular (Subgrad f) x →
    ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ ∀ (p q v : Space n) (b c : ℝ),
      dist p x < ρ → dist q x < ρ → ‖v‖ < δ →
      f p = ↑b → f q = ↑c → Subgrad f p v → Subgrad f q v →
      b - inner ℝ v p = c - inner ℝ v q

/-- The step in dimension at least 3. -/
def H2 : Prop :=
  ∀ (n : ℕ) (_ : 3 ≤ n) (f : Space n → WithTop ℝ) (x : Space n) (a : ℝ),
    LowerSemicontinuous f → f x = ↑a → IsLocalMin f x → Subgrad f x 0 →
    ProxRegular f x a → SubdiffContinuous f x a → MetricRegular (Subgrad f) x →
    ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ ∀ (p q v : Space n) (b c : ℝ),
      dist p x < ρ → dist q x < ρ → ‖v‖ < δ →
      f p = ↑b → f q = ↑c → Subgrad f p v → Subgrad f q v →
      b - inner ℝ v p = c - inner ℝ v q

/-- A split of the step by dimension. It proves nothing by itself: it only says that the case
of dimension at most 2 and the case of dimension at least 3 together give the step. -/
theorem main : H1 → H2 → OMA.R_g_dmn_metric_regularity_R1.H2 := by
  intro low high n
  rcases le_or_gt n 2 with h | h
  · exact low n h
  · exact high n h

end OMA.R_g_dmn_metric_regularity_R1_H2_R1
