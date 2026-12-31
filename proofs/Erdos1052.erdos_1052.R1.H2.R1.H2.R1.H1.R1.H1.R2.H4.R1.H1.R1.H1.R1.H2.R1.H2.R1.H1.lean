import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ r : ℕ, 600 < r → r ≤ 1200 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →     (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →     ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →     4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →     (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →       ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →       (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧       ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →     16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →     31 ∣ n →     (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →     223 ∣ n →     r ∈ S → (∀ z ∈ S, r ≤ z) →     (∃ p, (p ∈ n.primeFactors ∧ 223 ∣ p ^ n.factorization p + 1 ∧       Odd (n.factorization p) ∧ ¬ 223 ∣ n.factorization p) ∧ 2100 ≤ p ∧ p % 3 = 1 ∧ ¬ 223 ∣ p + 1 ∧       3 ∣ n.factorization p ∧ p ^ 3 + 1 ∣ p ^ n.factorization p + 1 ∧       (37 ∣ n.factorization p ∨ (p = 19441 ∧ (9721 ∈ S ∨ 4861 ∈ S)) ∨ 139861 ≤ p)) → padicValNat 2 n ≤ A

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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro r _ hrmax
  refine ⟨0, ?_⟩
  intro n _ _ S _ hs hp
  intros
  exact (small_factor_impossible S r (by assumption) hrmax hs hp).elim
