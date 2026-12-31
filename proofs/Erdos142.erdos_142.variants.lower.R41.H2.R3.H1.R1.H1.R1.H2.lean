import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R1_H1_R1

import Mathlib

/-! A strict second moment bound selects a dense progression of occupied indices. -/

open Finset

private lemma isAPOfLengthFree_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S := by
  constructor
  · intro h a d hd hall
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (by simpa using hij)
    have : (k : ℕ∞) ≤ 1 := h (((range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ)
      (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hx)
        exact hall i (mem_range.1 hi))
      ⟨a, d, by
        show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, card_image_of_injective _ hinj, card_range],
        by ext; simp [smul_eq_mul]⟩
    have : k ≤ 1 := mod_cast this
    omega
  · rintro h t ht ⟨a, d, hcard, heq⟩
    exfalso
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have : t = {a} := by
        rw [heq]
        ext x
        exact ⟨by rintro ⟨n, -, rfl⟩; simp,
          fun hx => ⟨0, by exact_mod_cast (by omega : 0 < k), by simp [Set.mem_singleton_iff.1 hx]⟩⟩
      rw [this] at hcard
      simp at hcard
      have : k = 1 := by exact_mod_cast hcard.symm
      omega
    · exact h a d hd fun i hi => ht (by rw [heq]; exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R1_H1_R1.H2 := by
  classical
  intro k M A F t hM hA hF
  let B := fun p : ℕ × ℕ => (Icc 1 M).filter fun i => p.1 + p.2 * i ∈ A
  let c := fun p => ((B p).card : ℝ)
  change (t * M) * (∑ p ∈ F, c p) < ∑ p ∈ F, c p ^ 2 → _
  intro hmom
  obtain ⟨p, hp, hlarge⟩ : ∃ p ∈ F, t * M < c p := by
    by_contra! h
    apply hmom.not_ge
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h p hp) (Nat.cast_nonneg _)
  refine ⟨B p, filter_subset _ _, ?_, (le_div_iff₀ (by exact_mod_cast hM)).2 hlarge.le⟩
  by_cases hk : 2 ≤ k
  · apply (isAPOfLengthFree_iff hk _).2
    intro a d hd hall
    apply (isAPOfLengthFree_iff hk _).1 hA (p.1 + p.2 * a) (p.2 * d)
      (Nat.mul_pos (hF p hp) hd)
    intro i hi
    have hx := (mem_filter.mp (hall i hi)).2
    change p.1 + p.2 * a + i * (p.2 * d) ∈ A
    simpa only [Nat.mul_add, ← Nat.add_assoc, Nat.mul_left_comm] using hx
  · intro S hS hprog
    exact_mod_cast (show k ≤ 1 by omega)
