import OMAStatements.S_arxiv_2006_10183

/-!
# Ordinary Young vs. Strict Schur Limit Reduction for `arxiv-2006.10183`

Separates the two independent asymptotic limit statements for normalized maximal diagram
dimensions:
- `H1`: existence of the normalized limit for ordinary Young diagrams (`ordinaryMax n`),
- `H2`: existence of the normalized limit for strict Schur diagrams (`strictMax n`).
-/

open Filter OMA.S_arxiv_2006_10183
open scoped Topology

namespace OMA.R_arxiv_2006_10183_R1

/-- Normalized maximal ordinary Young diagram dimension converges to a finite constant. -/
def H1 : Prop :=
  ∃ c : ℝ, Tendsto (fun n : ℕ =>
    (Real.log (n.factorial : ℝ) / 2 - Real.log (ordinaryMax n)) / Real.sqrt n)
    atTop (𝓝 c)

/-- Normalized maximal strict Schur diagram dimension converges to a finite constant. -/
def H2 : Prop :=
  ∃ c : ℝ, Tendsto (fun n : ℕ =>
    (Real.log (n.factorial : ℝ) / 2 - (n : ℝ) * Real.log 2 / 2 -
      Real.log (strictMax n)) / Real.sqrt n) atTop (𝓝 c)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2006_10183.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2006_10183_R1
