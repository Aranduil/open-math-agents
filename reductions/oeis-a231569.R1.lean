import OMAStatements.S_oeis_a231569

/-!
# A231569: existence of the relative density, and keeping it away from 0 and 1

Write `ρ(N)` for the proportion of Carmichael numbers among the composite
`n ≤ N` with `λ(n) ∣ 2(n-1)`.  The target asks that `ρ(N)` converge to some
`d ∈ (0, 1)`.  The file separates the two genuinely different difficulties:

* `H1`: `ρ(N)` converges.  This is an asymptotic regularity statement.
* `H2`: `ρ(N)` is eventually trapped in `[ε, 1 - ε]` for some `ε > 0`.  These
  are two-sided counting bounds: a positive proportion of `S₂` are Carmichael
  numbers, and a positive proportion are not.

The glue identifies the limit's location.  The limit of a sequence eventually in
the closed interval `[ε, 1 - ε]` lies in it, by `ge_of_tendsto` and
`le_of_tendsto`, hence in the open interval `(0, 1)`.

Neither part is known.  Even the order of growth of the Carmichael counting
function is open: Alford–Granville–Pomerance give `C(x) > x^{2/7}`, Harman
improved this to `x^{0.33}`, and Erdős's heuristic upper bound is
`x^{1 - o(1)}`.  So `H2`'s lower half already requires matching the
Carmichael count with the count of `S₂` up to a constant factor.
-/

namespace OMA.R_oeis_a231569_R1

open OMA.S_oeis_a231569

/-- The relative density exists. -/
def H1 : Prop := ∃ d : ℝ,
  Filter.Tendsto (fun N : ℕ => (countThrough (terms ∩ carmichaelNumbers) N : ℝ) /
    (countThrough terms N : ℝ)) Filter.atTop (nhds d)

/-- The ratio is eventually bounded away from `0` and `1`. -/
def H2 : Prop := ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in Filter.atTop,
  ε ≤ (countThrough (terms ∩ carmichaelNumbers) N : ℝ) / (countThrough terms N : ℝ) ∧
  (countThrough (terms ∩ carmichaelNumbers) N : ℝ) / (countThrough terms N : ℝ) ≤ 1 - ε

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a231569.main := by
  rintro ⟨d, hd⟩ ⟨ε, hε, hev⟩
  have hlo : ε ≤ d := ge_of_tendsto hd (hev.mono fun _ h => h.1)
  have hhi : d ≤ 1 - ε := le_of_tendsto hd (hev.mono fun _ h => h.2)
  exact ⟨d, by linarith, by linarith, hd⟩

end OMA.R_oeis_a231569_R1
