import OMAReductions.R_arxiv_2604_28116_R1

/-! Detect oscillation by separated intervals computed from two finite permutation groups. -/

namespace OMA.R_arxiv_2604_28116_R1_H2_R1

open Filter OMA.S_arxiv_2604_28116
open scoped Topology

/-- Uniform finite-size error for the probability of fixing a k-set. -/
def H1 : Prop :=
  ∀ (k n : ℕ) (a : ℝ), 1 ≤ k → k ≤ n →
    Tendsto (fun m => fixedSetProbability m k) atTop (𝓝 a) →
    |fixedSetProbability n k - a| ≤ (k : ℝ) / n

/-- Finite counts at arbitrarily large indices separate even after allowing
the full error on both sides. The group sizes can be chosen independently. -/
def H2 : Prop :=
  let w := fun k : ℕ => (k : ℝ) ^ δ * Real.log (k : ℝ) ^ (3 / 2 : ℝ)
  ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ i j n m : ℕ, N ≤ i ∧ N ≤ j ∧ i ≤ n ∧ j ≤ m ∧
    (fixedSetProbability n i + (i : ℝ)/n) * w i + ε <
      (fixedSetProbability m j - (j : ℝ)/m) * w j

theorem main : H1 → H2 → OMA.R_arxiv_2604_28116_R1.H2 := by
  intro err sep p f limits _ _ pos asymp
  by_contra! constant
  let w := fun k : ℕ => (k : ℝ) ^ δ * Real.log (k : ℝ) ^ (3 / 2 : ℝ)
  have nonneg (k : ℕ) (hk : 1 ≤ k) : 0 ≤ w k := by
    have hl := Real.log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast hk)
    unfold w
    positivity
  have conv : Tendsto (fun k => p k * w k) atTop (𝓝 (f 0)) := by
    have h := asymp.mul (tendsto_const_nhds (x := f 0))
    rw [one_mul] at h
    apply h.congr'
    filter_upwards with k
    dsimp [w]
    rw [constant _ 0, div_mul_cancel₀ _ (pos 0).ne', mul_assoc]
  obtain ⟨ε,hε,gap⟩ := sep
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 conv (ε/2) (by positivity))
  obtain ⟨i,j,n,m,hi,hj,hin,hjm,space⟩ := gap (max N 1)
  obtain ⟨iN,i1⟩ := max_le_iff.mp hi
  obtain ⟨jN,j1⟩ := max_le_iff.mp hj
  have a := (abs_le.mp (err i n _ i1 hin (limits i))).1
  have b := (abs_le.mp (err j m _ j1 hjm (limits j))).2
  have upper := mul_le_mul_of_nonneg_right
    (show p i ≤ fixedSetProbability n i + (i : ℝ)/n by linarith) (nonneg i i1)
  have lower := mul_le_mul_of_nonneg_right
    (show fixedSetProbability m j - (j : ℝ)/m ≤ p j by linarith) (nonneg j j1)
  have ci := hN i iN
  have cj := hN j jN
  rw [Real.dist_eq, abs_lt] at ci cj
  exact (not_lt_of_ge (show p j * w j ≤ p i * w i + ε by linarith))
    ((add_le_add_left upper ε).trans_lt (space.trans_le lower))

end OMA.R_arxiv_2604_28116_R1_H2_R1
