import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H4.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H4.R1.H1.R1.H1.R1.H2.R1
-- Credit: @huurou

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro r _ hrhi
  refine ⟨0, ?_⟩
  intro n _ _ S _ hSbound hSprod _ _ _ _ _ _ _ _ _ _ _ (hrS : r ∈ S) _ _
  exfalso
  let f : ℕ → ℚ := fun z => ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))
  have hcard_nonneg : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
  have hf_ge_one : ∀ z ∈ S, (1 : ℚ) ≤ f z := by
    intro z hz
    have hzb : S.card + 3 ≤ z := (hSbound z hz).2
    have hz_rat : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hzb
    have hden : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
    have hmul : f z * ((z : ℚ) - 2 - (S.card : ℚ)) = (z : ℚ) + 1 :=
      div_mul_cancel₀ _ (ne_of_gt hden)
    nlinarith
  have hprod_ge_one : ∀ T : Finset ℕ, (∀ z ∈ T, (1 : ℚ) ≤ f z) → (1 : ℚ) ≤ ∏ z ∈ T, f z := by
    intro T
    induction T using Finset.cons_induction with
    | empty =>
      intro _
      simp
    | cons a s ha ih =>
      intro hT
      rw [Finset.prod_cons]
      have ha1 : (1 : ℚ) ≤ f a := hT a (by simp)
      have hs1 : (1 : ℚ) ≤ ∏ z ∈ s, f z := ih (fun z hz => hT z (by simp [hz]))
      nlinarith
  have hsplit : f r * ∏ z ∈ S.erase r, f z = ∏ z ∈ S, f z := Finset.mul_prod_erase S f hrS
  have herase_ge_one : (1 : ℚ) ≤ ∏ z ∈ S.erase r, f z :=
    hprod_ge_one (S.erase r) (fun z hz => hf_ge_one z (Finset.mem_erase.mp hz).2)
  have hfr_ge_one : (1 : ℚ) ≤ f r := hf_ge_one r hrS
  have hprod_le : f r * ∏ z ∈ S.erase r, f z ≤ 2101 / 2097 := by
    rw [hsplit]
    exact hSprod
  have hfr_le : f r ≤ 2101 / 2097 := by nlinarith
  have hcard_pos : 0 < S.card := Finset.card_pos.mpr ⟨r, hrS⟩
  have hcard_rat : (1 : ℚ) ≤ (S.card : ℚ) := by
    have : 1 ≤ S.card := hcard_pos
    exact_mod_cast this
  have hrb : S.card + 3 ≤ r := (hSbound r hrS).2
  have hrb_rat : (S.card : ℚ) + 3 ≤ (r : ℚ) := by exact_mod_cast hrb
  have hrhi_rat : (r : ℚ) ≤ 600 := by exact_mod_cast hrhi
  have hden_r : (0 : ℚ) < (r : ℚ) - 2 - (S.card : ℚ) := by linarith
  have hmul_r : f r * ((r : ℚ) - 2 - (S.card : ℚ)) = (r : ℚ) + 1 :=
    div_mul_cancel₀ _ (ne_of_gt hden_r)
  nlinarith
