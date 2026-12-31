import OMAStatements.S_oeis_a078437

/-!
# A078437: two-sided bounds on the alternating prime-reciprocal constant

`S = 1/2 - 1/3 + 1/5 - 1/7 + ⋯`.  The target says digits 14–18 of `S` are
`4, 5, 9, 4, 8`.  Given the earlier digits, this is the enclosure
`0.2696063519716745948 ≤ S < 0.2696063519716745949`.  The file splits the
enclosure into its two sides:

* `H1`: every limit `c` of the partial sums satisfies `c ≥ 0.2696063519716745948`.
* `H2`: every such limit satisfies `c < 0.2696063519716745949`.

The glue turns the enclosure into `⌊c · 10¹⁹⌋ = 2696063519716745948`, whose last
five digits are `45948`.

**Why this is hard.**  The terms `1/p_k` decrease, so the partial sums
alternate around `S` and the alternating series test gives
`|S - f(K)| ≤ 1/p_{K+1}`.  At precision `10⁻¹⁹` that would need primes beyond
`10¹⁹`, far past any enumeration.  A rigorous bound must instead control the
tail `∑_{k > K} (-1)^{k+1} / p_k` analytically: it is half a sum of consecutive
differences `1/p_k - 1/p_{k+1}`, whose control needs explicit estimates for
prime gaps on average.  Cavegn's averaged partial sums smooth exactly these
oscillations, but they are not proved error bounds.  The numerical estimates (averages at
`k = 2³⁹, 2⁴⁰, 2⁴¹`) put `S` near `0.26960635197167459485…`, roughly
`0.5 · 10⁻¹⁹` from each end of the window.  So each side has margin of the
same order as the precision required.
-/

namespace OMA.R_oeis_a078437_R1

open OMA.S_oeis_a078437

/-- Lower side of the enclosure. -/
def H1 : Prop := ∀ c : ℝ, Filter.Tendsto f Filter.atTop (nhds c) →
  (2696063519716745948 : ℝ) / 10 ^ 19 ≤ c

/-- Upper side of the enclosure. -/
def H2 : Prop := ∀ c : ℝ, Filter.Tendsto f Filter.atTop (nhds c) →
  c < (2696063519716745949 : ℝ) / 10 ^ 19

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a078437.main := by
  intro h1 h2 c hc
  have hl := h1 c hc
  have hu := h2 c hc
  have hpos : (0 : ℝ) < 10 ^ 19 := by positivity
  have hfl : ⌊c * 10 ^ 19⌋ = 2696063519716745948 := by
    rw [Int.floor_eq_iff]
    constructor
    · have := (div_le_iff₀ hpos).mp hl
      push_cast
      linarith
    · have := (lt_div_iff₀ hpos).mp hu
      push_cast
      linarith
  rw [hfl]
  norm_num

end OMA.R_oeis_a078437_R1
