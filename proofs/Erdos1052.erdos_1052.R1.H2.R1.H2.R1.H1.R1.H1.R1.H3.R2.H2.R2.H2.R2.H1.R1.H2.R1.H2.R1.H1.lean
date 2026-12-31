import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R2_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R2.H2.R2.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R2.H2.R2.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- Source: proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R2.H2.R2.H1.R1.H2.R1.H1.lean (case r ≤ 300)
-- Credit: @damred
-- Source: reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.lean#adm_ge_2100
-- Credit: @adammcarter
-- H1 := ∀ r : ℕ, 300 < r → r ≤ 600 → r < 250100 → r.Prime → r % 4 = 3 → ∃ t : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →     (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →     ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →     4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →     (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →       ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →       (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧       ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →     16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →     31 ∣ n →     (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →       q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →     223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →     2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →     S.card ≤ 20 → r ∈ S →     (¬ r ∣ 2 ^ padicValNat 2 n + 1) →     ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ^ 2 ∣ p ^ n.factorization p + 1) ∨       (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ r ∧ q ≠ 2 ∧ q ≠ r ∧         r ∣ p ^ n.factorization p + 1 ∧ r ∣ q ^ n.factorization q + 1)) →     ∀ p ∈ S, p ≠ r → r ∣ p ^ (n.factorization p % (r - 1)) + 1 →     (r % 4 = 3 → p % 3 = 1 ∧ Odd (n.factorization p) ∧ 3 ≤ S.card) →     p ≡ (p%r)^(r^t) [MOD r^(t+1)] →     p % r^(t+1) ∈ ((Finset.range (r^(t+1))).filter       (fun x => ¬ r ∣ x ∧ r^(t+1) ∣ x^(r-1)-1 ∧ ∃ e < r-1, r ∣ x^e+1)) →     ((Finset.range (r^(t+1))).filter       (fun x => ¬ r ∣ x ∧ r^(t+1) ∣ x^(r-1)-1 ∧ ∃ e < r-1, r ∣ x^e+1)).card ≤ (r-1)/2 →     ((p%r : ℕ) : ZMod r)^((r-1)/2) = -1 →     ∀ a : ℕ, t + 1 ≤ a → ¬ r ^ (2 ^ a) + 1 ∣ 2 * n

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro r _ hr600 _ _ _
  refine ⟨0, ?_⟩
  intro n _ _ S hmem hsize hprod
  intros
  have hr : r ∈ S := by assumption
  have hadm : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hmem z).mp hz).1, hsize z hz⟩
  have hmin : 2100 ≤ r :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100 hadm hprod r hr
  exact False.elim ((by decide : ¬ 2100 ≤ 600) (hmin.trans hr600))

