import OMAReductions.R_finance_convex_body_complete_mixability_R2_H2_R1_H1_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.Proof_finance_convex_body_complete_mixability_R2_H2_R1_H1_R1_H1

open Finset

private lemma exists_pos_le_all {α : Type*} (s : Finset α) (g : α → ℝ)
    (hg : ∀ a ∈ s, 0 < g a) : ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ s, ε ≤ g a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a s ha ih =>
    obtain ⟨ε, hε, hle⟩ := ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))
    refine ⟨min ε (g a), lt_min hε (hg a (Finset.mem_insert_self a s)), fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle b hb)

private lemma abs_add_add_abs_sub {c d : ℝ} (h : |d| ≤ |c|) :
    |c + d| + |c - d| = 2 * |c| := by
  rcases le_or_gt 0 c with hc | hc
  · rw [abs_of_nonneg hc] at h ⊢
    have h1 : 0 ≤ c + d := by linarith [(abs_le.mp h).1]
    have h2 : 0 ≤ c - d := by linarith [(abs_le.mp h).2]
    rw [abs_of_nonneg h1, abs_of_nonneg h2]
    ring
  · rw [abs_of_neg hc] at h ⊢
    have h1 : c + d ≤ 0 := by linarith [(abs_le.mp h).2]
    have h2 : c - d ≤ 0 := by linarith [(abs_le.mp h).1]
    rw [abs_of_nonpos h1, abs_of_nonpos h2]
    ring

lemma h1_core (S : Finset ((EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) × ℝ))
    (I : Type) [Fintype I] (q : I → ((EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) × ℝ))
    (x : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hxP : ∀ i, ∀ a ∈ S, a.1 (x i) ≤ a.2)
    (hmin : ∀ y : Fin 3 → EuclideanSpace ℝ (Fin 2),
      (∀ i, ∀ a ∈ S, a.1 (y i) ≤ a.2) →
      (∑ i, y i) = ∑ i, x i →
      (∑ i, ((∑ j, |(q j).1 (x i) - (q j).2|) - ‖x i‖ ^ 2)) ≤
        ∑ i, ((∑ j, |(q j).1 (y i) - (q j).2|) - ‖y i‖ ^ 2))
    (v : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hvsum : (∑ i, v i) = 0)
    (hvA : ∀ i, ∀ l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      ((∃ t, (l, t) ∈ S ∧ l (x i) = t) ∨ ∃ j, (q j).1 = l ∧ l (x i) = (q j).2) →
      l (v i) = 0) :
    v = 0 := by
  classical
  let sS := ((univ : Finset (Fin 3)) ×ˢ S).filter (fun p => p.2.1 (x p.1) < p.2.2)
  obtain ⟨ε₁, hε₁, hle₁⟩ := exists_pos_le_all sS
    (fun p => (p.2.2 - p.2.1 (x p.1)) / (|p.2.1 (v p.1)| + 1)) (fun p hp => by
      have hlt : p.2.1 (x p.1) < p.2.2 := (Finset.mem_filter.mp hp).2
      exact div_pos (sub_pos.mpr hlt) (by positivity))
  let sI := ((univ : Finset (Fin 3)) ×ˢ (univ : Finset I)).filter
    (fun p => (q p.2).1 (x p.1) ≠ (q p.2).2)
  obtain ⟨ε₂, hε₂, hle₂⟩ := exists_pos_le_all sI
    (fun p => |(q p.2).1 (x p.1) - (q p.2).2| / (|(q p.2).1 (v p.1)| + 1)) (fun p hp => by
      have hne : (q p.2).1 (x p.1) ≠ (q p.2).2 := (Finset.mem_filter.mp hp).2
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by positivity))
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hε_le1 : ε ≤ ε₁ := min_le_left _ _
  have hε_le2 : ε ≤ ε₂ := min_le_right _ _
  let yP : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i => x i + ε • v i
  let yM : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i => x i - ε • v i
  have hfeas : ∀ (sgn : ℝ), |sgn| = 1 →
      ∀ i, ∀ a ∈ S, a.1 (x i + (sgn * ε) • v i) ≤ a.2 := by
    intro sgn hsgn i a ha
    have hle : a.1 (x i) ≤ a.2 := hxP i a ha
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hzero : a.1 (v i) = 0 := hvA i a.1 (Or.inl ⟨a.2, ha, heq⟩)
      rw [map_add, map_smul, smul_eq_mul, hzero, mul_zero, add_zero]
      exact hle
    · have hmem : (i, a) ∈ sS :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, ha⟩, hlt⟩
      have hbound : ε ≤ (a.2 - a.1 (x i)) / (|a.1 (v i)| + 1) := hε_le1.trans (hle₁ _ hmem)
      have hdenom : 0 < |a.1 (v i)| + 1 := by positivity
      have hmul : ε * (|a.1 (v i)| + 1) ≤ a.2 - a.1 (x i) := (le_div_iff₀ hdenom).mp hbound
      have habs : |(sgn * ε) * a.1 (v i)| ≤ a.2 - a.1 (x i) := by
        rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hε]
        nlinarith
      rw [map_add, map_smul, smul_eq_mul]
      linarith [(abs_le.mp habs).2]
  have hyP_mem : ∀ i, ∀ a ∈ S, a.1 (yP i) ≤ a.2 := by
    intro i a ha
    simpa [yP] using hfeas 1 (by norm_num) i a ha
  have hyM_mem : ∀ i, ∀ a ∈ S, a.1 (yM i) ≤ a.2 := by
    intro i a ha
    have h := hfeas (-1) (by norm_num) i a ha
    simpa [yM, sub_eq_add_neg, neg_smul] using h
  have hyP_sum : (∑ i, yP i) = ∑ i, x i := by
    simp only [yP, Finset.sum_add_distrib, ← Finset.smul_sum, hvsum, smul_zero, add_zero]
  have hyM_sum : (∑ i, yM i) = ∑ i, x i := by
    simp only [yM, Finset.sum_sub_distrib, ← Finset.smul_sum, hvsum, smul_zero, sub_zero]
  have hminP := hmin yP hyP_mem hyP_sum
  have hminM := hmin yM hyM_mem hyM_sum
  have habs_eq : ∀ (i : Fin 3) (j : I),
      |(q j).1 (yP i) - (q j).2| + |(q j).1 (yM i) - (q j).2| =
        2 * |(q j).1 (x i) - (q j).2| := by
    intro i j
    have h1 : (q j).1 (yP i) - (q j).2 = ((q j).1 (x i) - (q j).2) + ε * (q j).1 (v i) := by
      simp [yP, map_add, map_smul, smul_eq_mul]; ring
    have h2 : (q j).1 (yM i) - (q j).2 = ((q j).1 (x i) - (q j).2) - ε * (q j).1 (v i) := by
      simp [yM, map_sub, map_smul, smul_eq_mul]; ring
    rw [h1, h2]
    by_cases heq : (q j).1 (x i) = (q j).2
    · have hzero : (q j).1 (v i) = 0 := hvA i (q j).1 (Or.inr ⟨j, rfl, heq⟩)
      simp [heq, hzero]
    · have hmem : (i, j) ∈ sI :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, heq⟩
      have hbound : ε ≤ |(q j).1 (x i) - (q j).2| / (|(q j).1 (v i)| + 1) :=
        hε_le2.trans (hle₂ _ hmem)
      have hdenom : 0 < |(q j).1 (v i)| + 1 := by positivity
      have hmul : ε * (|(q j).1 (v i)| + 1) ≤ |(q j).1 (x i) - (q j).2| :=
        (le_div_iff₀ hdenom).mp hbound
      have hd : |ε * (q j).1 (v i)| ≤ |(q j).1 (x i) - (q j).2| := by
        rw [abs_mul, abs_of_pos hε]
        nlinarith
      exact abs_add_add_abs_sub hd
  have hnorm_eq : ∀ i : Fin 3,
      ‖yP i‖ ^ 2 + ‖yM i‖ ^ 2 = 2 * ‖x i‖ ^ 2 + 2 * ‖ε • v i‖ ^ 2 := by
    intro i
    dsimp [yP, yM]
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  have hsum_ident :
      (∑ i, ((∑ j, |(q j).1 (yP i) - (q j).2|) - ‖yP i‖ ^ 2)) +
      (∑ i, ((∑ j, |(q j).1 (yM i) - (q j).2|) - ‖yM i‖ ^ 2)) =
      2 * (∑ i, ((∑ j, |(q j).1 (x i) - (q j).2|) - ‖x i‖ ^ 2)) -
        2 * (∑ i, ‖ε • v i‖ ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hqsum : (∑ j, |(q j).1 (yP i) - (q j).2|) + (∑ j, |(q j).1 (yM i) - (q j).2|) =
        2 * ∑ j, |(q j).1 (x i) - (q j).2| := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => habs_eq i j
    linarith [hnorm_eq i]
  have hsq_le : ∑ i : Fin 3, ‖ε • v i‖ ^ 2 ≤ 0 := by linarith
  have hsq_eq : ∀ i : Fin 3, ‖ε • v i‖ ^ 2 = 0 := by
    intro i
    have hnn : ∀ k ∈ (univ : Finset (Fin 3)), 0 ≤ ‖ε • v k‖ ^ 2 := fun k _ => sq_nonneg _
    have hle_i : ‖ε • v i‖ ^ 2 ≤ ∑ k : Fin 3, ‖ε • v k‖ ^ 2 :=
      Finset.single_le_sum hnn (Finset.mem_univ i)
    linarith [sq_nonneg ‖ε • v i‖]
  funext i
  have hnorm0 : ‖ε • v i‖ = 0 := by
    have h := hsq_eq i
    nlinarith [norm_nonneg (ε • v i)]
  have hsmul0 : ε • v i = 0 := norm_eq_zero.mp hnorm0
  exact (smul_eq_zero.mp hsmul0).resolve_left hε.ne'

end OMA.Proof_finance_convex_body_complete_mixability_R2_H2_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_finance_convex_body_complete_mixability_R2_H2_R1_H1_R1.H1 :=
  OMA.Proof_finance_convex_body_complete_mixability_R2_H2_R1_H1_R1_H1.h1_core
