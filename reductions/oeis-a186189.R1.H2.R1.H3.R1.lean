import OMAReductions.R_oeis_a186189_R1_H2_R1

-- Reduction oeis-a186189.R1.H2.R1.H3.R1 of step oeis-a186189.R1.H2.R1.H3
-- Credit: @Zihanbubu
-- Source: https://oeis.org/A186189 (Benoit Cloitre) and A074286.
-- The endpoint formulation is from @manolosake, A186189.R1.H2.R1.

namespace OMA.R_oeis_a186189_R1_H2_R1_H3_R1

open OMA.S_oeis_a186189

/-- Propagation from the checked scale 6, for arbitrary barriers. -/
def H1 : Prop := ∀ W : ℕ → ℕ, W 6 ≤ 80 →
    (∀ k : ℕ, 6 ≤ k → countTwos (W (k+1)) ≤ W k) →
    ∀ k : ℕ, 6 ≤ k → ∀ n ≤ W k, countTwos^[k] n ≤ 1

/-- Open single-prefix discrepancy estimate. The correction to 2^k is
2 times 2^r at k = 2r and 3 times 2^r at k = 2r+1. No iterates occur. -/
def H2 : Prop :=
  let W := fun k : ℕ => 2^k + 2^(k/2) + 2^((k+1)/2)
  ∀ k : ℕ, 6 ≤ k → countTwos (W (k+1)) ≤ W k

theorem increasing : Monotone countTwos := by
  refine monotone_nat_of_le_succ fun n => ?_
  unfold countTwos
  have p := List.take_prefix_take_left (l := kolakoskiPrefix (n+1)) (Nat.le_succ n)
  refine List.IsPrefix.count_le 2 (List.IsPrefix.trans ?_ p)
  rw [kolakoskiPrefix]
  simp only [List.take_append]
  exact List.prefix_append _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem anchor : countTwos^[6] 80 ≤ 1 := by
  have a : countTwos 80 = 40 := by decide +kernel
  have b : countTwos 40 = 20 := by decide +kernel
  have c : countTwos 20 = 10 := by decide +kernel
  have d : countTwos 10 = 5 := by decide +kernel
  have e : countTwos 5 = 2 := by decide +kernel
  have f : countTwos 2 = 1 := by decide +kernel
  simp [Function.iterate_succ_apply, a, b, c, d, e, f]

theorem propagate : H1 := by
  intro W start step k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro n hn
    exact ((increasing.iterate 6) (hn.trans start)).trans anchor
  | succ k hk ih =>
    intro n hn
    rw [Function.iterate_succ_apply]
    exact ih _ ((increasing hn).trans (step k hk))

theorem main : H1 → H2 → OMA.R_oeis_a186189_R1_H2_R1.H3 := by
  intro bridge gap j hj
  let W := fun k : ℕ => 2^k + 2^(k/2) + 2^((k+1)/2)
  apply bridge W (by decide) gap (j+1) (by omega)
  exact le_trans (Nat.sub_le _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

end OMA.R_oeis_a186189_R1_H2_R1_H3_R1
