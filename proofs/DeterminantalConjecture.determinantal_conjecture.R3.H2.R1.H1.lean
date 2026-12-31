import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R3_H2_R1

-- Credit: @GusEllerm

namespace OMA.P_DeterminantalConjecture_determinantal_conjecture_R3_H2_R1_H1

open Finset

private lemma finrank_prod_pi_complex (I : Type) [Fintype I] :
    Module.finrank ℝ (ℝ × (I → ℂ)) = 2 * Fintype.card I + 1 := by
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Complex.finrank_real_complex]
  ring

end OMA.P_DeterminantalConjecture_determinantal_conjecture_R3_H2_R1_H1

theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R3_H2_R1.H1 := by
  intro A B I _ _ _ s v L z hz
  classical
  have hLz : L z ∈ convexHull ℝ (L '' (v '' s)) := by
    rw [← LinearMap.image_convexHull]
    exact ⟨z, hz, rfl⟩
  rw [convexHull_eq_union] at hLz
  simp only [Set.mem_iUnion] at hLz
  obtain ⟨t, ht_sub, ht_ind, ht_mem⟩ := hLz
  rw [Finset.convexHull_eq] at ht_mem
  obtain ⟨w₀, hw₀_nonneg, hw₀_sum, hw₀_cm⟩ := ht_mem
  let t' : Finset (ℝ × (I → ℂ)) := t.filter (fun x => 0 < w₀ x)
  have ht'_sub : t' ⊆ t := Finset.filter_subset _ _
  have hw₀_zero : ∀ x ∈ t, x ∉ t' → w₀ x = 0 := by
    intro x hx hnot
    have hle : w₀ x ≤ 0 := not_lt.mp fun hlt => hnot (Finset.mem_filter.mpr ⟨hx, hlt⟩)
    exact le_antisymm hle (hw₀_nonneg x hx)
  have hsum' : ∑ x ∈ t', w₀ x = 1 := by
    rw [← hw₀_sum]
    exact Finset.sum_subset ht'_sub hw₀_zero
  have hcm' : ∑ x ∈ t', w₀ x • x = L z := by
    rw [Finset.centerMass_eq_of_sum_1 t id hw₀_sum] at hw₀_cm
    rw [← hw₀_cm]
    exact Finset.sum_subset ht'_sub fun x hx hnot => by rw [hw₀_zero x hx hnot, zero_smul]
  have hcard_t : t.card ≤ 2 * Fintype.card I + 2 := by
    by_cases hne : t.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hli := (affineIndependent_iff_linearIndependent_vsub ℝ (Subtype.val : ↥t → ℝ × (I → ℂ))
        ⟨x₀, hx₀⟩).mp ht_ind
      have h1 := hli.fintype_card_le_finrank
      rw [OMA.P_DeterminantalConjecture_determinantal_conjecture_R3_H2_R1_H1.finrank_prod_pi_complex] at h1
      have h2 : Fintype.card {x : ↥t // x ≠ ⟨x₀, hx₀⟩} + 1 = t.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_unique]
        have hpos : 0 < t.card := Finset.Nonempty.card_pos ⟨x₀, hx₀⟩
        omega
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hcard_t' : t'.card ≤ 2 * Fintype.card I + 2 :=
    (Finset.card_le_card ht'_sub).trans hcard_t
  have hmem_img : ∀ j : {x // x ∈ t'}, ∃ a ∈ s, L (v a) = j.1 := by
    intro j
    have h1 : j.1 ∈ L '' (v '' s) := ht_sub (ht'_sub j.2)
    obtain ⟨b, ⟨a, ha, rfl⟩, hb⟩ := h1
    exact ⟨a, ha, hb⟩
  choose p hp_mem hp_eq using hmem_img
  refine ⟨{x // x ∈ t'}, inferInstance, p, fun j => w₀ j.1, ?_, hp_mem, ?_, ?_, ?_⟩
  · simpa [Fintype.card_coe] using hcard_t'
  · intro j
    exact (Finset.mem_filter.mp j.2).2
  · rw [← hsum', ← Finset.sum_attach t' w₀]
    rfl
  · rw [← hcm', ← Finset.sum_attach t' (fun x => w₀ x • x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hp_eq j]
