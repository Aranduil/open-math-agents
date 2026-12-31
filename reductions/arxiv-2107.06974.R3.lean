import OMAStatements.S_arxiv_2107_06974

/-!
# Reduction for arXiv:2107.06974

We split the guaranteed `r`-tuplet common-subpermutation asymptotic `Θ(n^{r / (2r - 1)})` at `r = 2`:
* `H1`: twin subpermutations (`r = 2`, order `n^{2/3}`),
* `H2`: higher tuplets (`3 ≤ r`).
-/

namespace OMA.R_arxiv_2107_06974_R3

def H1 : Prop :=
  Asymptotics.IsTheta Filter.atTop
    (fun n : ℕ => (OMA.S_arxiv_2107_06974.guaranteedLength 2 n : ℝ))
    (fun n : ℕ => (n : ℝ) ^ (((2 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ) - 1)))

def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    Asymptotics.IsTheta Filter.atTop
      (fun n : ℕ => (OMA.S_arxiv_2107_06974.guaranteedLength r n : ℝ))
      (fun n : ℕ => (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2107_06974.main := by
  intro h1 h2 r hr
  by_cases hr2 : r = 2
  · subst hr2
    exact h1
  · exact h2 r (by omega)

end OMA.R_arxiv_2107_06974_R3
