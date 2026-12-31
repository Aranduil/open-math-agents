import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R2.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R2.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- Source: https://lefttosolve.com/r/193291#proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.lean

private theorem small_factor_impossible (S : Finset ℕ) (r : ℕ)
    (hr : r ∈ S) (hrmax : r ≤ 1200)
    (hs : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hp : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    False := by
  let f (z : ℕ) := ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))
  have hc : 0 ≤ (S.card : ℚ) := by positivity
  have pos (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by
    have h : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hs z hz).2
    linarith only [h]
  have lower (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    apply (le_div_iff₀ (pos z hz)).2
    linarith only [hc]
  -- ほかの因子はすべて1以上なので、rの因子だけを残して積の下限を得る。
  have sub : ({r} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hr
  have hle : f r ≤ ∏ z ∈ S, f z := by
    have h : ∏ z ∈ ({r} : Finset ℕ), f z ≤ ∏ z ∈ S, f z :=
      Finset.prod_le_prod_of_subset_of_one_le sub
        (fun z hz => zero_le_one.trans (lower z (sub hz)))
        (fun z hz _ => lower z hz)
    simpa only [Finset.prod_singleton] using h
  have hmul := (div_le_iff₀ (pos r hr)).mp (hle.trans hp)
  have hbound : (r : ℚ) ≤ 1200 := by exact_mod_cast hrmax
  linarith only [hmul, hbound, hc]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro r _ hrmax _
  refine ⟨0, ?_⟩
  intro n _ _ S _ hs hp
  intros
  exact (small_factor_impossible S r (by assumption) hrmax hs hp).elim
