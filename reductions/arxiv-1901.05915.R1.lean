import OMAStatements.S_arxiv_1901_05915

/-!
# Boundary-Curve vs. Interior Line-Arrangement Reduction for `arxiv-1901.05915`

Separates Dimca–Sticlaru's maximal Tjurina existence conjecture (`3 ≤ d`, `d ≤ 2r`, `r ≤ d - 1`)
into its two distinct geometric regimes:
- `H1`: the boundary exponent `r = d - 1` (`3 ≤ d`), where only existence of a maximal Tjurina
  curve `f` of degree `d` is required,
- `H2`: the interior range `4 ≤ d`, `d ≤ 2r`, `r ≤ d - 2`, where `f` must be a maximal Tjurina
  line arrangement of `d` distinct projective lines.
-/

open OMA.S_arxiv_1901_05915

namespace OMA.R_arxiv_1901_05915_R1

/-- Boundary regime `r = d - 1` (`d ≥ 3`): existence of a maximal Tjurina curve of degree `d`. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ f : PlanePolynomial, IsMaximalTjurina f d (d - 1)

/-- Interior regime `4 ≤ d`, `d ≤ 2r`, `r ≤ d - 2`: existence of a maximal Tjurina line
arrangement of degree `d` with minimal syzygy degree `r`. -/
def H2 : Prop :=
  ∀ d r : ℕ, 4 ≤ d → d ≤ 2 * r → r ≤ d - 2 →
    ∃ f : PlanePolynomial, IsMaximalTjurina f d r ∧ IsLineArrangement f d

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1901_05915.main := by
  intro h1 h2 d r hd h2r hr
  by_cases htop : r = d - 1
  · subst htop
    obtain ⟨f, hf⟩ := h1 d hd
    exact ⟨f, hf, fun hle => absurd hle (by omega)⟩
  · have hr2 : r ≤ d - 2 := by omega
    have hd4 : 4 ≤ d := by omega
    obtain ⟨f, hf, hline⟩ := h2 d r hd4 h2r hr2
    exact ⟨f, hf, fun _ => hline⟩

end OMA.R_arxiv_1901_05915_R1
