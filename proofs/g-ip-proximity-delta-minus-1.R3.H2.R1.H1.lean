import OMAReductions.R_g_ip_proximity_delta_minus_1_R3_H2_R1
import Mathlib

-- Credit: @GusEllerm

namespace GIPProximityH1

open Finset

private lemma gap_abs_diff (S T : ℤ) (i j : ℕ) :
    ∃ c : ℤ, ((j : ℤ) - (i : ℤ)) * T - c * S = ((j : ℤ) * T) % S - ((i : ℤ) * T) % S := by
  refine ⟨((j : ℤ) * T) / S - ((i : ℤ) * T) / S, ?_⟩
  have hj := Int.emod_add_mul_ediv ((j : ℤ) * T) S
  have hi := Int.emod_add_mul_ediv ((i : ℤ) * T) S
  linarith

theorem h1_proof :
    ∀ D g S T : ℤ, 0 < g → g < D → 0 < S →
      ∃ t c : ℤ, 0 < t ∧
        ((t * g < D ∧ D * |t * T - c * S| < g * S) ∨ (t * g = D ∧ t * T = c * S)) := by
  intro D g S T hg hgD hS
  have hdiv_nn : 0 ≤ (D - 1) / g := Int.ediv_nonneg (by omega) (by omega)
  let Q : ℕ := ((D - 1) / g + 1).toNat
  have hQ_cast : (Q : ℤ) = (D - 1) / g + 1 := by
    dsimp [Q]; omega
  have hQ_ge2 : 2 ≤ Q := by
    have : 1 ≤ (D - 1) / g := by
      rw [Int.le_ediv_iff_mul_le hg]; omega
    omega
  have hQ_lo : ((Q : ℤ) - 1) * g < D := by
    have hrem := Int.emod_add_mul_ediv (D - 1) g
    have hnn := Int.emod_nonneg (D - 1) (ne_of_gt hg)
    nlinarith
  have hQ_hi : D ≤ (Q : ℤ) * g := by
    have hlt : D - 1 < g * ((D - 1) / g + 1) := by
      have := Int.emod_add_mul_ediv (D - 1) g
      have := Int.emod_lt_of_pos (D - 1) hg
      linarith
    nlinarith
  let r : Fin Q → ℤ := fun k => ((k.val : ℤ) * T) % S
  have hr_nn : ∀ k : Fin Q, 0 ≤ r k := fun k => Int.emod_nonneg _ (ne_of_gt hS)
  have hr_lt : ∀ k : Fin Q, r k < S := fun k => Int.emod_lt_of_pos _ hS
  have hr0 : r ⟨0, by omega⟩ = 0 := by simp [r]
  let σ : Equiv.Perm (Fin Q) := Tuple.sort r
  let x : Fin Q → ℤ := r ∘ σ
  have hx_mono : Monotone x := Tuple.monotone_sort r
  have hx0 : x ⟨0, by omega⟩ = 0 := by
    have h1 : x ⟨0, by omega⟩ ≤ x (σ.symm ⟨0, by omega⟩) :=
      hx_mono (show (⟨0, by omega⟩ : Fin Q) ≤ σ.symm ⟨0, by omega⟩ from Nat.zero_le _)
    have h2 : x (σ.symm ⟨0, by omega⟩) = 0 := by
      dsimp [x]; rw [Equiv.apply_symm_apply]; exact hr0
    have h3 : 0 ≤ x ⟨0, by omega⟩ := hr_nn _
    omega
  let y : ℕ → ℤ := fun a => if h : a < Q then x ⟨a, h⟩ else S
  have hy0 : y 0 = 0 := by
    dsimp [y]; rw [dif_pos (by omega : 0 < Q)]; exact hx0
  have hyQ : y Q = S := by
    dsimp [y]; rw [dif_neg (by omega : ¬ Q < Q)]
  have hy_mono : ∀ a ∈ Finset.range Q, y a ≤ y (a + 1) := by
    intro a ha
    rw [Finset.mem_range] at ha
    dsimp [y]
    rw [dif_pos ha]
    split_ifs with h1
    · exact hx_mono (show (⟨a, ha⟩ : Fin Q) ≤ ⟨a + 1, h1⟩ from Nat.le_succ a)
    · exact (hr_lt _).le
  have hsum_y : ∑ a ∈ Finset.range Q, (y (a + 1) - y a) = S := by
    rw [Finset.sum_range_sub y Q, hyQ, hy0, sub_zero]
  by_cases hgap : ∃ a ∈ Finset.range Q, D * (y (a + 1) - y a) < g * S
  · obtain ⟨a, ha_mem, ha_lt⟩ := hgap
    have ha : a < Q := Finset.mem_range.mp ha_mem
    have hdiff_nn : 0 ≤ y (a + 1) - y a := sub_nonneg.mpr (hy_mono a ha_mem)
    by_cases ha1 : a + 1 < Q
    · let i : Fin Q := σ ⟨a, ha⟩
      let j : Fin Q := σ ⟨a + 1, ha1⟩
      have hij : i ≠ j := fun heq => by
        have := σ.injective heq
        have : a = a + 1 := congrArg Fin.val this
        omega
      have hy_diff : y (a + 1) - y a = r j - r i := by
        dsimp [y, x, i, j]; rw [dif_pos ha1, dif_pos ha]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · obtain ⟨c, hc⟩ := gap_abs_diff S T i.val j.val
        refine ⟨(j.val : ℤ) - (i.val : ℤ), c, by omega, Or.inl ⟨?_, ?_⟩⟩
        · have hle : (j.val : ℤ) - (i.val : ℤ) ≤ (Q : ℤ) - 1 := by omega
          nlinarith
        · have habs : |((j.val : ℤ) - (i.val : ℤ)) * T - c * S| = y (a + 1) - y a := by
            rw [hc, ← hy_diff, abs_of_nonneg hdiff_nn]
          rw [habs]; exact ha_lt
      · obtain ⟨c, hc⟩ := gap_abs_diff S T j.val i.val
        refine ⟨(i.val : ℤ) - (j.val : ℤ), c, by omega, Or.inl ⟨?_, ?_⟩⟩
        · have hle : (i.val : ℤ) - (j.val : ℤ) ≤ (Q : ℤ) - 1 := by omega
          nlinarith
        · have habs : |((i.val : ℤ) - (j.val : ℤ)) * T - c * S| = y (a + 1) - y a := by
            rw [hc, show r i - r j = -(y (a + 1) - y a) by omega, abs_neg, abs_of_nonneg hdiff_nn]
          rw [habs]; exact ha_lt
    · have ha_eq : a + 1 = Q := by omega
      let k : Fin Q := σ ⟨a, ha⟩
      have hy_diff : y (a + 1) - y a = S - r k := by
        dsimp [y, x, k]; rw [dif_neg ha1, dif_pos ha]
      have hk_pos : 0 < k.val := by
        by_contra h0
        have hk0 : k = ⟨0, by omega⟩ := Fin.ext (show k.val = 0 by omega)
        rw [hk0, hr0, sub_zero] at hy_diff
        rw [hy_diff] at ha_lt
        nlinarith
      refine ⟨(k.val : ℤ), ((k.val : ℤ) * T) / S + 1, by omega, Or.inl ⟨?_, ?_⟩⟩
      · have hle : (k.val : ℤ) ≤ (Q : ℤ) - 1 := by omega
        nlinarith
      · have hrem := Int.emod_add_mul_ediv ((k.val : ℤ) * T) S
        have heq : (k.val : ℤ) * T - (((k.val : ℤ) * T) / S + 1) * S = -(S - r k) := by
          dsimp [r]; linarith
        rw [heq, abs_neg, ← hy_diff, abs_of_nonneg hdiff_nn]
        exact ha_lt
  · push Not at hgap
    have hsum_le : (Q : ℤ) * (g * S) ≤ D * S := by
      calc (Q : ℤ) * (g * S)
          = ∑ _a ∈ Finset.range Q, (g * S) := by simp
        _ ≤ ∑ a ∈ Finset.range Q, D * (y (a + 1) - y a) := Finset.sum_le_sum hgap
        _ = D * ∑ a ∈ Finset.range Q, (y (a + 1) - y a) := (Finset.mul_sum _ _ _).symm
        _ = D * S := by rw [hsum_y]
    have hDS : D * S = (Q : ℤ) * g * S := by nlinarith
    have hD_eq : D = (Q : ℤ) * g := by nlinarith
    have hgap_eq : ∀ a ∈ Finset.range Q, (Q : ℤ) * (y (a + 1) - y a) = S := by
      intro a ha
      have hsum_eq : ∑ b ∈ Finset.range Q, (D * (y (b + 1) - y b) - g * S) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_y]
        simp [hDS, mul_assoc]
      have hnn : ∀ b ∈ Finset.range Q, 0 ≤ D * (y (b + 1) - y b) - g * S :=
        fun b hb => sub_nonneg.mpr (hgap b hb)
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_eq a ha
      rw [hD_eq] at hz
      nlinarith
    have hy_lin : ∀ a : ℕ, a ≤ Q → (Q : ℤ) * y a = (a : ℤ) * S := by
      intro a
      induction a with
      | zero => intro _; simp [hy0]
      | succ a ih =>
        intro ha
        have hstep := hgap_eq a (Finset.mem_range.mpr (by omega))
        have hprev := ih (by omega)
        push_cast
        linarith
    let idx : Fin Q := σ.symm ⟨1, by omega⟩
    have h1_val : y idx.val = T % S := by
      dsimp [y]
      rw [if_pos idx.isLt]
      dsimp [x, idx]
      rw [Equiv.apply_symm_apply]
      simp [r]
    have hQmod : (Q : ℤ) * (T % S) = (idx.val : ℤ) * S := by
      rw [← h1_val]
      exact hy_lin idx.val (le_of_lt idx.isLt)
    have hTdiv := Int.emod_add_mul_ediv T S
    refine ⟨(Q : ℤ), (Q : ℤ) * (T / S) + (idx.val : ℤ), by omega, Or.inr ⟨hD_eq.symm, ?_⟩⟩
    linear_combination (Q : ℤ) * hTdiv.symm + hQmod

end GIPProximityH1

theorem OMA.solution : OMA.R_g_ip_proximity_delta_minus_1_R3_H2_R1.H1 := GIPProximityH1.h1_proof
