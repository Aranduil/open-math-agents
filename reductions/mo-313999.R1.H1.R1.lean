import OMAReductions.R_mo_313999_R1

/-!
The change in an alternating prime-gap sum is bounded by the unsigned
prime advance. It suffices to study cancellation at the sparse square-index
subsequence and the relative prime advance between consecutive squares.

Credit: @para1lel. The signed gap convention is from @mwiederrecht's parent
reduction (PR #133990).
-/

open Filter Finset OMA.R_mo_313999_R1
open scoped Topology

namespace OMA.R_mo_313999_R1_H1_R1

/-- Cancellation of the signed prime gaps at square indices. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ =>
    (∑ k ∈ Finset.range (n ^ 2),
      (-1 : ℝ) ^ (k + 1) * ((Nat.nth Nat.Prime (k + 1) : ℝ) - (Nat.nth Nat.Prime k : ℝ))) /
      (Nat.nth Nat.Prime (n ^ 2) : ℝ)) atTop (𝓝 0)

/-- Consecutive square indices enclose a relatively small prime advance. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ =>
    ((Nat.nth Nat.Prime ((n + 1) ^ 2) : ℝ) - (Nat.nth Nat.Prime (n ^ 2) : ℝ)) /
      (Nat.nth Nat.Prime (n ^ 2) : ℝ)) atTop (𝓝 0)

section

private noncomputable def primeAt (n : ℕ) : ℝ := Nat.nth Nat.Prime n

private noncomputable def signedGaps (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) * (primeAt (k + 1) - primeAt k)

private theorem prime_pos (n : ℕ) : 0 < primeAt n := by
  unfold primeAt
  exact_mod_cast (nth_prime_prime n).pos

private theorem prime_mono : Monotone primeAt := by
  intro a b hab
  unfold primeAt
  exact_mod_cast nth_prime_strictMono.monotone hab

private theorem drift {a b : ℕ} (hab : a ≤ b) :
    |signedGaps b - signedGaps a| ≤ primeAt b - primeAt a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hstep : signedGaps (b + 1) = signedGaps b +
        (-1 : ℝ) ^ (b + 1) * (primeAt (b + 1) - primeAt b) := by
      simp only [signedGaps, Finset.sum_range_succ]
    rw [hstep]
    have habs := abs_add_le (signedGaps b - signedGaps a)
      ((-1 : ℝ) ^ (b + 1) * (primeAt (b + 1) - primeAt b))
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (sub_nonneg.mpr (prime_mono (Nat.le_succ b)))] at habs
    rw [add_sub_right_comm]
    linarith

private theorem interpolated {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    |signedGaps b / primeAt b| ≤
      |signedGaps a / primeAt a| + (primeAt c - primeAt a) / primeAt a := by
  have hdist := (abs_sub_le (signedGaps b) (signedGaps a) 0)
  rw [sub_zero, sub_zero] at hdist
  have hnum : |signedGaps b| ≤ |signedGaps a| + (primeAt c - primeAt a) := by
    linarith [drift hab, prime_mono hbc]
  have hnonneg : 0 ≤ |signedGaps a| + (primeAt c - primeAt a) :=
    add_nonneg (abs_nonneg _) (sub_nonneg.mpr (prime_mono (hab.trans hbc)))
  rw [abs_div, abs_of_pos (prime_pos b), abs_div, abs_of_pos (prime_pos a), ← add_div]
  exact (div_le_div_of_nonneg_right hnum (prime_pos b).le).trans
    (div_le_div_of_nonneg_left hnonneg (prime_pos a) (prime_mono hab))

theorem main : H1 → H2 → OMA.R_mo_313999_R1.H1 := by
  intro square advance
  change Tendsto (fun n : ℕ => signedGaps (n ^ 2) / primeAt (n ^ 2)) atTop (𝓝 0) at square
  change Tendsto (fun n : ℕ => (primeAt ((n + 1) ^ 2) - primeAt (n ^ 2)) /
    primeAt (n ^ 2)) atTop (𝓝 0) at advance
  change Tendsto (fun n : ℕ => signedGaps n / primeAt n) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp square (ε / 2) (half_pos hε)).and
    (Metric.tendsto_nhds.mp advance (ε / 2) (half_pos hε)))
  filter_upwards [eventually_ge_atTop (N ^ 2)] with k hk
  have hn : N ≤ k.sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using hk)
  obtain ⟨hc, hg⟩ := hN k.sqrt hn
  rw [Real.dist_eq, sub_zero] at hc hg ⊢
  have hi := interpolated (Nat.sqrt_le' k) (Nat.lt_succ_sqrt' k).le
  have hnonneg : 0 ≤ (primeAt ((k.sqrt + 1) ^ 2) - primeAt (k.sqrt ^ 2)) / primeAt (k.sqrt ^ 2) :=
    div_nonneg (sub_nonneg.mpr (prime_mono ((Nat.sqrt_le' k).trans (Nat.lt_succ_sqrt' k).le)))
      (prime_pos _).le
  rw [abs_of_nonneg hnonneg] at hg
  linarith

end

end OMA.R_mo_313999_R1_H1_R1
