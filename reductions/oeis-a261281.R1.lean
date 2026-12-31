import OMAStatements.S_oeis_a261281

/-
A261281: a two-scale correlation criterion. Credit: @TheBeems.
H1 is a lower bound for simultaneous prime-power support. H2 asks only
for a one-index error estimate, without correlations between dilations.
Both are hypotheses.

Route to H2: a square minus two cannot be square. Up to height Y, proper
prime powers that are not squares number O(Y^(1/3) log Y). Each coordinate
is strictly increasing on positive indices. For fixed a, the nth prime
bound gives Y = O_a(T^8 (log T)^4) for both coordinates up to a*T^4.
Thus the exceptional count is o(T^3). This does not supply H1.
-/

namespace OMA.R_oeis_a261281_R1

open OMA.S_oeis_a261281 Finset
open scoped Classical BigOperators

/-- On arbitrarily large scales the capped correlation beats a power threshold. -/
def H1 : Prop :=
  let W := fun j : ℕ => min (1 : ℝ)
    |ArithmeticFunction.vonMangoldt (prime j ^ 2 - 2) *
      ArithmeticFunction.vonMangoldt (prime (prime j) ^ 2 - 2)|
  ∀ a b : ℕ, 0 < a → 0 < b → ∀ B : ℕ, ∃ T : ℕ, B ≤ T ∧
    2 * (T : ℝ)^3 < ∑ t ∈ Icc 1 (T^4), W (a*t) * W (b*t)

/-- The weight lost outside S for a single dilation is eventually small. -/
def H2 : Prop :=
  let W := fun j : ℕ => min (1 : ℝ)
    |ArithmeticFunction.vonMangoldt (prime j ^ 2 - 2) *
      ArithmeticFunction.vonMangoldt (prime (prime j) ^ 2 - 2)|
  ∀ a : ℕ, 0 < a → ∃ B : ℕ, ∀ T : ℕ, B ≤ T →
    (∑ t ∈ Icc 1 (T^4), if a*t ∈ S then 0 else W (a*t)) ≤ (T : ℝ)^3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261281.main := by
  intro hcorr herr
  let W := fun j : ℕ => min (1 : ℝ)
    |ArithmeticFunction.vonMangoldt (prime j ^ 2 - 2) *
      ArithmeticFunction.vonMangoldt (prime (prime j) ^ 2 - 2)|
  have hpos (j : ℕ) : 0 ≤ W j := le_min zero_le_one (abs_nonneg _)
  have hcap (j : ℕ) : W j ≤ 1 := min_le_left _ _
  have common (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      ∃ t : ℕ, 0 < t ∧ a*t ∈ S ∧ b*t ∈ S := by
    obtain ⟨A, hA⟩ := herr a ha
    obtain ⟨B, hB⟩ := herr b hb
    obtain ⟨T, hT, hlarge⟩ := hcorr a b ha hb (max A B)
    by_contra hnone
    let loss := fun j : ℕ => if j ∈ S then (0 : ℝ) else W j
    have lpos (j : ℕ) : 0 ≤ loss j := by
      unfold loss
      split
      · exact le_rfl
      · exact hpos j
    apply (not_le_of_gt hlarge)
    calc
      _ ≤ ∑ t ∈ Icc 1 (T^4), (loss (a*t) + loss (b*t)) := by
        refine sum_le_sum ?_
        intro t ht
        have ht' : 0 < t := (mem_Icc.mp ht).1
        by_cases h : a*t ∈ S
        · have h' : b*t ∉ S := fun hh => hnone ⟨t, ht', h, hh⟩
          have he : loss (b*t) = W (b*t) := if_neg h'
          rw [he]
          exact (mul_le_of_le_one_left (hpos _) (hcap _)).trans
            (le_add_of_nonneg_left (lpos _))
        · have he : loss (a*t) = W (a*t) := if_neg h
          rw [he]
          exact (mul_le_of_le_one_right (hpos _) (hcap _)).trans
            (le_add_of_nonneg_right (lpos _))
      _ ≤ (T : ℝ)^3 + (T : ℝ)^3 := by
        rw [sum_add_distrib]
        exact add_le_add (hA T ((le_max_left A B).trans hT))
          (hB T ((le_max_right A B).trans hT))
      _ = _ := (two_mul _).symm
  intro r hr
  have hnum : 0 < r.num := Rat.num_pos.mpr hr
  obtain ⟨t, ht, hm, hn⟩ := common r.num.natAbs r.den
    (Int.natAbs_pos.mpr (ne_of_gt hnum)) r.den_pos
  have htQ : (t : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  have hcast : (r.num.natAbs : ℚ) = (r.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le]
  refine ⟨r.num.natAbs * t, hm, r.den * t, hn, ?_⟩
  calc
    r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    _ = (r.num.natAbs : ℚ) / (r.den : ℚ) := by rw [hcast]
    _ = ((r.num.natAbs * t : ℕ) : ℚ) / ((r.den * t : ℕ) : ℚ) := by
      simp only [Nat.cast_mul]
      exact (mul_div_mul_right _ _ htQ).symm

end OMA.R_oeis_a261281_R1