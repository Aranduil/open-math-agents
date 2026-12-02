import OMAStatements.S_mo_401855

namespace PhiloprimeObstruction
open OMA.S_mo_401855 Filter
open scoped Topology

private noncomputable def term (p q : ℕ) : ℝ :=
  if q.Prime ∧ q ≠ p then 1 / ((p : ℝ) - (q : ℝ)) ^ 2 else 0

private lemma term_nonneg (p q : ℕ) : 0 ≤ term p q := by
  unfold term
  split_ifs <;> positivity

private lemma term_summable (p : ℕ) : Summable (term p) := by
  apply (summable_nat_add_iff p).mp
  apply Summable.of_nonneg_of_le (fun n => term_nonneg p (n + p))
      (f := fun n : ℕ => 1 / (n : ℝ) ^ 2)
  · intro n
    unfold term
    split_ifs
    · push_cast
      ring_nf
      exact le_rfl
    · positivity
  · exact Real.summable_one_div_nat_pow.mpr (by decide)

private lemma alpha_nonneg (p : ℕ) : 0 ≤ alpha p := by
  change 0 ≤ _ ^ 2 * ∑' q, term p q
  exact mul_nonneg (sq_nonneg _) (tsum_nonneg (term_nonneg _))

private lemma twin_neighbor (p : ℕ) (h : (p+2).Prime) :
    Real.log (p : ℝ) ^ 2 / 4 ≤ alpha p := by
  have hn : p+2 ≠ p := by omega
  have ht := (term_summable p).le_tsum (p+2) (fun q _ => term_nonneg p q)
  have he : term p (p+2) = 1/4 := by
    simp [term, h]
    ring_nf
  rw [he] at ht
  change _ ≤ _ ^ 2 * ∑' q, term p q
  nlinarith [mul_nonneg (sq_nonneg (Real.log (p : ℝ))) (sub_nonneg.mpr ht)]

def primes (N : ℕ) := (Finset.Icc 2 N).filter Nat.Prime
def twins (M N : ℕ) := (primes N).filter (fun p => M ≤ p ∧ (p+2).Prime)

theorem finite_lower_bound (M N : ℕ) (hM : 1 ≤ M) :
    ((twins M N).card : ℝ) * Real.log (M : ℝ) ^ 2 / 4 ≤
      ∑ p ∈ primes N, alpha p := by
  calc
    _ = ∑ _p ∈ twins M N, Real.log (M : ℝ) ^ 2 / 4 := by simp; ring
    _ ≤ ∑ p ∈ twins M N, alpha p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hm, ht⟩ := (Finset.mem_filter.mp hp).2
      have hm0 : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      have hm1 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
      have hle : Real.log (M : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_le_log hm0 (by exact_mod_cast hm)
      exact le_trans (by gcongr) (twin_neighbor p ht)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p _ _ => alpha_nonneg p)

theorem divergent_of_twin_lower
    (h : Tendsto (fun N : ℕ => ((twins (N/2+1) N).card : ℝ) *
      Real.log ((N/2+1 : ℕ) : ℝ) ^ 2 / 4 / (Nat.primeCounting N : ℝ)) atTop atTop) :
    Tendsto (fun N : ℕ => (∑ p ∈ primes N, alpha p) / (Nat.primeCounting N : ℝ))
      atTop atTop := by
  refine tendsto_atTop_mono (fun N => ?_) h
  exact div_le_div_of_nonneg_right (finite_lower_bound _ N (by omega)) (by positivity)

#print axioms finite_lower_bound
#print axioms divergent_of_twin_lower
end PhiloprimeObstruction
