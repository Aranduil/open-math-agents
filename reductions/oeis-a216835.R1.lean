import OMAStatements.S_oeis_a216835

/-!
# A216835: definedness and the growth ratio

The target bundles two different problems:

* `H1`: the sequence is defined.  Starting from `5, 7`, every sum
  `a(n) + a(n+1)` met along the orbit has a Goldbach partition.  This is
  Goldbach's conjecture restricted to this one orbit.
* `H2`: every sequence obeying the recursion has `a(n+1)/a(n) → φ`.  The
  recursion pins the sequence down, since `IsGreatest` determines its element,
  so this is a statement about the one orbit, assuming it exists.

The glue takes the sequence from `H1` and applies `H2` to it.

**Why `H2` is the interesting half.**  Write `s = a(n) + a(n+1)` and
`a(n+2) = s - q`, where `q` is the smallest prime with `s - q` prime.  Then
`a(n+2)/s = 1 - q/s`, and `H2` follows if `q/s → 0` along the orbit.  The
ratios `r_n = a(n+1)/a(n)` obey `r_{n+1} = (1 + 1/r_n)(1 - q_n/s_n)`, whose
unperturbed map `r ↦ 1 + 1/r` contracts towards `φ`.  So `H2` is essentially
the statement that the minimal Goldbach summand of `s` is `o(s)` along the
orbit.  It is expected to be `O(log² s)`, but even `o(s)` is unknown.

**Numerics.**  300 further terms were computed exactly; the sequence begins
`5, 7, 7, 11, 13, 19, 29, 43, 67, 107, 167, 271`.  By then the terms have 64
digits, the largest minimal summand met was `q = 2131`, and `a(n+1)/a(n)`
agrees with `φ` to double precision.
-/

namespace OMA.R_oeis_a216835_R1

open OMA.S_oeis_a216835

/-- The sequence is defined: Goldbach holds along the orbit. -/
def H1 : Prop := ∃ a : ℕ → ℕ, a 0 = 5 ∧ a 1 = 7 ∧
  ∀ n : ℕ, IsLargestGoldbachSummand (a n + a (n + 1)) (a (n + 2))

/-- Any sequence obeying the recursion has growth ratio tending to the golden ratio. -/
def H2 : Prop := ∀ a : ℕ → ℕ, a 0 = 5 → a 1 = 7 →
  (∀ n : ℕ, IsLargestGoldbachSummand (a n + a (n + 1)) (a (n + 2))) →
  Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ))
    Filter.atTop (nhds ((1 + Real.sqrt 5) / 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a216835.main := by
  rintro ⟨a, h0, h1, hrec⟩ h2
  exact ⟨a, h0, h1, hrec, h2 a h0 h1 hrec⟩

end OMA.R_oeis_a216835_R1
