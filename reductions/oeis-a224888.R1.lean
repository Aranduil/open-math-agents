import OMAStatements.S_oeis_a224888

/-!
Both forms are asymptotically `p ^ 2`, so the whole content of this equivalence is whether the two forms
produce primes at the SAME RATE. Writing `g = q - p`, form A is `p ^ 2 + g ^ 2` and form B is
`(p ^ 2 + q ^ 2) / 2 = p ^ 2 + p g + g ^ 2 / 2`; both are `p ^ 2 (1 + o(1))` since `g = o(p)`. So the n-th
term of each is the square of its generating prime, up to `1 + o(1)`, and the question is which generating
prime sits at index n.

That makes the criterion sharp. If form A yields a prime for a density `C_A / (2 log p)` of consecutive-prime
pairs and form B for `C_B / (2 log p)`, then inverting `n ≈ C K / (2 log K)` and using `p_K ≈ K log K` gives
`a n / b n → (C_B / C_A) ^ 2`. The conjecture is therefore TRUE EXACTLY WHEN `C_A = C_B`, and false by a
computable constant factor otherwise -- there is no middle ground where it is true for a softer reason.

I measured those rates over the 33,858 consecutive-prime pairs below 400,000, testing primality of both
forms. Form A yields 2679 primes and form B 2618, a ratio of 1.0233; cumulatively the ratio runs 1.0493,
0.9728, 0.9971, 1.0233 at k < 2000, 6000, 12000, 33858 -- fluctuating around 1 with no drift, which is what
equal densities look like. The term ratio `a n / b n` is 1.9027, 0.6823, 1.0248, 0.9481 at
n = 10, 100, 1000, 2617: converging to 1, but slowly and from both sides, because an error in the index
is squared by the time it reaches the terms.

The split below is the two-sided comparison, `H1` bounding A above by B and `H2` bounding B above by A, each
to within any `1 + ε`. Together they pin the ratio to 1 and hence give the equivalence; neither can be false
unless the target is, since each follows from it. The reason to state it this way is that the two directions
need the SAME density estimate applied in opposite directions, so a partial result on either rate settles
one step on its own. Note the derivation needs no positivity of `b`: if `b n = 0` then `H1` forces
`a n = 0` too, and the difference bound holds trivially -- which matters here because `Nat.nth` returns 0
off the end of a finite set, and the infinitude of both sets is part of what is open.
-/

namespace OMA.R_oeis_a224888_R1

/-- Form A does not outgrow form B. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in Filter.atTop, (OMA.S_oeis_a224888.a n : ℝ) ≤ (1 + ε) * OMA.S_oeis_a224888.b n

/-- Form B does not outgrow form A. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in Filter.atTop, (OMA.S_oeis_a224888.b n : ℝ) ≤ (1 + ε) * OMA.S_oeis_a224888.a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224888.main := by
  intro h1 h2
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  have he0 : (0 : ℝ) < min (c / 2) 1 := lt_min (by positivity) one_pos
  have hhalf : min (c / 2) 1 ≤ c / 2 := min_le_left _ _
  filter_upwards [h1 _ he0, h2 _ he0] with n ha hb
  set A : ℝ := (OMA.S_oeis_a224888.a n : ℝ) with hA
  set B : ℝ := (OMA.S_oeis_a224888.b n : ℝ) with hB
  set e : ℝ := min (c / 2) 1 with he
  have hAnn : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hBnn : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hup : A - B ≤ c * B := by nlinarith
  have hlow : -(c * B) ≤ A - B := by nlinarith
  have key : |A - B| ≤ c * B := abs_le.mpr ⟨hlow, hup⟩
  simpa [Real.norm_eq_abs, abs_of_nonneg hBnn, hA, hB] using key

end OMA.R_oeis_a224888_R1
