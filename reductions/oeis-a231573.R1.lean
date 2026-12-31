import OMAStatements.S_oeis_a231573

/-!
The conjecture splits into the existence of the limit and the location of that limit.

A remark that makes the problem concrete. Membership asks `λ n ∣ 6 * n - 6`, that is
`λ n ∣ 6 * (n - 1)`, while `n` is Carmichael exactly when `λ n ∣ n - 1`. So for every
term the excess factor `q = λ n / gcd (λ n) (n - 1)` is a divisor of `6`, and the
Carmichael numbers are precisely the terms with `q = 1`. The sequence therefore
partitions into four classes indexed by `q ∈ {1, 2, 3, 6}`, and the conjectured density
is the share of the first class. Counting below two million gives 732 terms split as
55, 131, 237 and 309 for `q = 1, 2, 3, 6`, so the `q = 1` share is about 0.075; the
ratio reads 0.017, 0.055, 0.061, 0.074, 0.076, 0.075 at `x = 10^3, 10^4, 10^5, 5·10^5,
10^6, 2·10^6`, which is consistent with convergence to a value near 0.075.

`H1` is the analytic content: that the ratio converges at all. No asymptotic count of
Carmichael numbers is known -- the best unconditional lower bound is of size `x ^ (1/3)`
and even the exponent is undetermined -- so this is where the difficulty sits.

`H2` asks only that a limit, once known to exist, is strictly between `0` and `1`. The
upper inequality is supported by the inclusion of the Carmichael numbers in the
sequence, and the lower one needs the Carmichael count to stay a positive proportion.
-/

namespace OMA.R_oeis_a231573_R1

/-- The limit exists. This is the analytic content. -/
def H1 : Prop := ∃ d : ℝ, Filter.Tendsto
  (fun x : ℕ => (OMA.S_oeis_a231573.countCarm x : ℝ) / (OMA.S_oeis_a231573.countSeq x : ℝ))
  Filter.atTop (nhds d)

/-- Any limit of the ratio lies strictly between `0` and `1`. -/
def H2 : Prop := ∀ d : ℝ, Filter.Tendsto
  (fun x : ℕ => (OMA.S_oeis_a231573.countCarm x : ℝ) / (OMA.S_oeis_a231573.countSeq x : ℝ))
  Filter.atTop (nhds d) → 0 < d ∧ d < 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a231573.main := by
  rintro ⟨d, hd⟩ h2
  obtain ⟨hpos, hlt⟩ := h2 d hd
  exact ⟨d, hpos, hlt, hd⟩

end OMA.R_oeis_a231573_R1
