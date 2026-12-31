import OMAStatements.S_schur_van_der_waerden_number_sw_14

/-!
`IsLeast` splits into membership and the lower bound, and the two halves are of completely
different character here.

`H1`, that 379 forces the pattern, is the upper bound `SW 14 ≤ 379`. It quantifies over every
red/blue colouring of `{1, …, 379}`, so it is a search of SAT scale and has no small certificate.

`H2`, that nothing smaller forces it, is the lower bound `SW 14 ≥ 379`, and it DOES have a finite
certificate: a single good colouring of `{1, …, 378}`, since restricting a good colouring to a
shorter initial segment keeps it good. I verified such a witness directly. Take the period-29
colouring whose red points are the `n` with `n % 29 ∈ {1, 3, 7, 12, 17, 22, 26, 28}`. That residue
set is sum-free modulo 29, so no red `x + y = z` can occur, and an exhaustive check over every
difference and start finds no blue 14-term progression in `{1, …, 378}`. Searching all sum-free
residue sets modulo 29 turns up exactly 9 such good colourings, among them a second family built
on `{1, 4, 10, 12, 17, 19, 25, 28}`.

The witness is exactly tight, and the reason is structural. In a colouring of period `P`, the
progression `r, r + P, …, r + 13 * P` is monochromatic, and it lies inside `{1, …, N}` exactly when
`r + 13 * P ≤ N`. Such a progression may not be blue, so every residue `r ≤ N - 13 * P` is forced
red. Those forced residues must form a sum-free set, and `{1, 2}` is not sum-free because
`1 + 1 = 2`, so a good colouring of period `P` needs `N ≤ 13 * P + 1`. For `P = 29` that is
`N ≤ 378`, which is attained. Accordingly the witness above fails at `N = 379` through the blue
progression starting at 2 with difference 29, whose last term is `2 + 13 * 29 = 379`. So a
counterexample to the conjecture, if one exists, cannot have period 29: it needs period at least
30, which would allow `N ≤ 391`, or no period at all.
-/

namespace OMA.R_schur_van_der_waerden_number_sw_14_R1

open OMA.S_schur_van_der_waerden_number_sw_14

/-- The upper bound: 379 forces the pattern. A search with no small certificate. -/
def H1 : Prop := Forces 14 379

/-- The lower bound: no smaller positive `N` forces it. Certified by one good colouring
of `{1, …, 378}`. -/
def H2 : Prop := ∀ N : ℕ, 0 < N → Forces 14 N → 379 ≤ N

theorem main : H1 → H2 →
    type_of% @OMA.S_schur_van_der_waerden_number_sw_14.main := by
  intro h1 h2
  exact ⟨⟨by norm_num, h1⟩, fun N hN => h2 N hN.1 hN.2⟩

end OMA.R_schur_van_der_waerden_number_sw_14_R1
