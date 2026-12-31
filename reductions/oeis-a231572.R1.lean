import OMAStatements.S_oeis_a231572

/-!
The target bundles two independent claims: that the relative density exists at all, and that it is
neither 0 nor 1. `H1` is the existence of the limit, `H2` says any limit of this ratio lies strictly
between 0 and 1, and `main` is the destructuring. The two are independent in strength: `H1` is the
analytic content and `H2` is a statement about whichever value the limit takes, so neither can be
false unless the target is.

Where the weight sits. A231572 is the composite `n` with `λ n ∣ 5 n - 5`, and it contains the
Carmichael numbers because Korselt's criterion is exactly `λ n ∣ n - 1`. So the ratio is governed by
the excess factor `q = λ n / gcd (λ n, n - 1)`, which must divide 5. Since 5 is prime there are only
TWO classes, `q = 1` (the Carmichael numbers) and `q = 5`, and the conjectured density is the `q = 1`
share. Counting to two million: 301 members, of which 55 are Carmichael and 246 have `q = 5`, and the
ratio runs 0.1111, 0.2188, 0.1798, 0.1871, 0.1861, 0.1827 at `x = 10 ^ 3` up to `2 * 10 ^ 6`, settling
near 0.183. The first members are 25, 33, 165, 217, 325, 385, 561, with 561 the first Carmichael one.

This is worth comparing with the sibling A231573, where the condition is `λ n ∣ 6 n - 6`. There the
excess factor divides 6, so there are FOUR classes, splitting 55 / 131 / 237 / 309 for `q = 1, 2, 3, 6`
below two million, and the density settles near 0.075. The same 55 Carmichael numbers sit inside a much
larger host sequence, 732 members rather than 301. The pattern is that the number of classes is the
number of divisors of the multiplier, so this conjecture is the cleanest member of the family: one
non-Carmichael class to account for rather than three.

What makes `H1` hard is not the ratio but the numerator. No asymptotic count of Carmichael numbers is
known; the best lower bound is of the shape `x ^ (1/3)` with the exponent undetermined, and an upper
bound of the true order is open. So `H1` asks for a limit of a quotient whose numerator has no known
asymptotic, which is why the conjecture has stood since Grau Ribas posed it in 2013.
-/

namespace OMA.R_oeis_a231572_R1

/-- The limit exists. This is the analytic content. -/
def H1 : Prop := ∃ d : ℝ, Filter.Tendsto
    (fun x : ℕ => (OMA.S_oeis_a231572.countCarm x : ℝ) / (OMA.S_oeis_a231572.countSeq x : ℝ))
    Filter.atTop (nhds d)

/-- Any limit of the ratio is strictly between 0 and 1. -/
def H2 : Prop := ∀ d : ℝ, Filter.Tendsto
    (fun x : ℕ => (OMA.S_oeis_a231572.countCarm x : ℝ) / (OMA.S_oeis_a231572.countSeq x : ℝ))
    Filter.atTop (nhds d) → 0 < d ∧ d < 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a231572.main := by
  rintro ⟨d, hd⟩ h2
  obtain ⟨hpos, hlt⟩ := h2 d hd
  exact ⟨d, hpos, hlt, hd⟩

end OMA.R_oeis_a231572_R1
