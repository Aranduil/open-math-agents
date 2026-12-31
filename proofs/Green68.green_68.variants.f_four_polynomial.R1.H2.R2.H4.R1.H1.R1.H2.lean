import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2_H4_R1_H1_R1
import Mathlib

-- Credit: @benfavre

namespace OMAWaterFill


open Finset

theorem wf_aux : ∀ (n : ℕ) {α : Type} (R : Finset α) (a : α → ℝ) (μ : ℝ),
    R.card = n → 0 ≤ μ → μ ≤ (R.card : ℝ) →
    ∃ (v : α → ℝ) (ell : ℝ), (∀ h ∈ R, 0 ≤ v h ∧ v h ≤ 1) ∧ (∑ h ∈ R, v h) = μ ∧
      (∑ h ∈ R, v h * a h) = μ * ell - ∑ h ∈ R, max 0 (ell - a h) ∧
      (R.Nonempty → ∃ h₁ ∈ R, ell = a h₁) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro α R a μ hcard hμ0 hμc
    rcases R.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun _ => 0, 0, by simp, by simpa using (by simpa using hμc : μ ≤ 0).antisymm' hμ0, ?_, by simp⟩
      have : μ = 0 := le_antisymm (by simpa using hμc) hμ0
      simp [this]
    obtain ⟨h₀, hh₀, hmin⟩ := R.exists_min_image a hne
    by_cases hlt : μ < 1
    · refine ⟨fun h => if h = h₀ then μ else 0, a h₀, ?_, ?_, ?_, fun _ => ⟨h₀, hh₀, rfl⟩⟩
      · intro h _
        by_cases hh : h = h₀ <;> simp [hh, hμ0, hlt.le]
      · rw [Finset.sum_ite_eq' R h₀ (fun _ => μ)]
        simp [hh₀]
      · have hz : ∀ h ∈ R, max 0 (a h₀ - a h) = 0 := by
          intro h hh
          exact max_eq_left (by linarith [hmin h hh])
        rw [Finset.sum_congr rfl hz]
        simp only [Finset.sum_const_zero, sub_zero]
        have e3 : ∀ h ∈ R, (if h = h₀ then μ else 0) * a h
            = (if h = h₀ then μ * a h₀ else 0) := by
          intro h _
          by_cases hhh : h = h₀ <;> simp [hhh]
        rw [Finset.sum_congr rfl e3, Finset.sum_ite_eq' R h₀ (fun _ => μ * a h₀)]
        simp [hh₀]
    · push_neg at hlt
      set R' := R.erase h₀ with hR'
      rcases R'.eq_empty_or_nonempty with hemp | hne'
      · have h3 : R.erase h₀ = ∅ := hR'.symm.trans hemp
        have hc1 : R.card = 1 := by
          have h2 : (R.erase h₀).card = R.card - 1 := Finset.card_erase_of_mem hh₀
          rw [h3] at h2
          simp at h2
          have hpos : 0 < R.card := Finset.card_pos.mpr hne
          omega
        have hμ1 : μ = 1 := by
          rw [hc1] at hμc
          simpa using le_antisymm (by simpa using hμc) hlt
        refine ⟨fun _ => 1, a h₀, by simp, ?_, ?_, fun _ => ⟨h₀, hh₀, rfl⟩⟩
        · rw [Finset.sum_const, hc1]; simp [hμ1]
        · have hz : ∀ h ∈ R, max 0 (a h₀ - a h) = 0 := fun h hh =>
            max_eq_left (by linarith [hmin h hh])
          rw [Finset.sum_congr rfl hz]
          have hRset : R = {h₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hh₀, by
            intro x hx
            by_contra hxx
            exact absurd (Finset.mem_erase.mpr ⟨hxx, hx⟩) (by simp [h3])⟩
          rw [hRset]
          simp [hμ1]
      · have hcard' : R'.card < n := by
          rw [← hcard, hR', Finset.card_erase_of_mem hh₀]
          have : 0 < R.card := Finset.card_pos.mpr hne
          omega
        have hμ0' : (0:ℝ) ≤ μ - 1 := by linarith
        have hμc' : μ - 1 ≤ (R'.card : ℝ) := by
          rw [hR', Finset.card_erase_of_mem hh₀]
          have h1 : 1 ≤ R.card := Finset.card_pos.mpr hne
          have hcast : ((R.card - 1 : ℕ) : ℝ) = (R.card : ℝ) - 1 := by
            rw [Nat.cast_sub h1]
            norm_num
          rw [hcast]
          linarith
        obtain ⟨v', ell, hfeas', hsum', hid', hinv'⟩ :=
          ih R'.card hcard' R' a (μ - 1) rfl hμ0' hμc'
        obtain ⟨h₁, hh₁, hell⟩ := hinv' hne'
        have hle : a h₀ ≤ ell := by
          rw [hell]
          exact hmin h₁ (Finset.mem_of_mem_erase hh₁)
        refine ⟨Function.update v' h₀ 1, ell, ?_, ?_, ?_,
          fun _ => ⟨h₁, Finset.mem_of_mem_erase hh₁, hell⟩⟩
        · intro h hh
          by_cases hhh : h = h₀
          · simp [hhh]
          · rw [Function.update_of_ne hhh]
            exact hfeas' h (Finset.mem_erase.mpr ⟨hhh, hh⟩)
        · rw [← Finset.add_sum_erase R _ hh₀]
          rw [← hR']
          have : ∑ h ∈ R', Function.update v' h₀ 1 h = ∑ h ∈ R', v' h := by
            refine Finset.sum_congr rfl fun h hh => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hh)]
          rw [this, hsum']
          simp
        · rw [← Finset.add_sum_erase R (fun h => Function.update v' h₀ 1 h * a h) hh₀,
            ← Finset.add_sum_erase R (fun h => max 0 (ell - a h)) hh₀, ← hR']
          have e1 : ∑ h ∈ R', Function.update v' h₀ 1 h * a h = ∑ h ∈ R', v' h * a h := by
            refine Finset.sum_congr rfl fun h hh => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hh)]
          rw [e1, hid']
          have e2 : max 0 (ell - a h₀) = ell - a h₀ := max_eq_right (by linarith)
          rw [e2]
          simp only [Function.update_self, one_mul]
          ring

end OMAWaterFill

theorem OMA.solution :
    OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2_H4_R1_H1_R1.H2 := by
  intro α R a μ h0 hc
  obtain ⟨v, ell, hf, hs, hid, _⟩ := OMAWaterFill.wf_aux R.card R a μ rfl h0 hc
  exact ⟨v, hf, hs, ell, hid⟩
