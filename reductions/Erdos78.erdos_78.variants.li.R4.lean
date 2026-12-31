import FormalConjectures.ErdosProblems.«78»

/-!
# Erdős Problem 78 (`erdos_78.variants.li`): reduction to `li_strongly_explicit`

Any strongly explicit polynomial-time adjacency oracle `adj : ℕ × ℕ × ℕ → Bool`
yields a weakly explicit oracle `fun (xs, u, v) => adj (xs.length, u, v)` on
`List Bool × ℕ × ℕ`. On unary input `List.replicate n true`, both graphs are
definitionally identical (`(List.replicate n true).length = n`), so proving
`erdos_78.variants.li_strongly_explicit` (`H1`) together with the `List.length`
precomposition closure (`H2`) immediately closes `erdos_78.variants.li`.
-/

namespace OMA.R_Erdos78_erdos_78_variants_li_R4

open Filter Real ComplexityTheory

/-- Strongly explicit polylogarithmic Ramsey graph (`erdos_78.variants.li_strongly_explicit`). -/
def H1 : Prop :=
  ∃ C > (0 : ℝ), ∃ adj : ℕ × ℕ × ℕ → Bool, IsPolyTime adj ∧
    ∀ᶠ n in atTop,
      Erdos78.NoHomogeneousSet (Erdos78.stronglyExplicitGraph adj n) ⌈(log n) ^ C⌉₊

/-- Replacing unary `List Bool` by its length preserves `IsPolyTime`. -/
def H2 : Prop :=
  ∀ adj : ℕ × ℕ × ℕ → Bool, IsPolyTime adj →
    IsPolyTime (fun p : List Bool × ℕ × ℕ => adj (p.1.length, p.2))

theorem main : H1 → H2 → type_of% @Erdos78.erdos_78.variants.li := by
  rintro ⟨C, hC, adj, hadj, hev⟩ hwrap
  refine ⟨C, hC, fun p => adj (p.1.length, p.2), hwrap adj hadj, ?_⟩
  filter_upwards [hev] with n hn
  simpa [Erdos78.explicitGraph, Erdos78.stronglyExplicitGraph, List.length_replicate] using hn

end OMA.R_Erdos78_erdos_78_variants_li_R4
