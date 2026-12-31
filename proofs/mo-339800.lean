import OMAStatements.S_mo_339800
import Mathlib

open OMA.S_mo_339800 in
theorem OMA.solution : type_of% @OMA.S_mo_339800.main := by
  intro d hd a ha
  have key : ∀ c l m : ℂ, c ≠ 0 → (l ≠ 0 ∨ m ≠ 0) → ¬ ∀ x y, form a x y = c*(l*x+m*y)^d := by
    intro c l m hc hlm h
    have e : ∀ i, l + m * a i = 0 := by
      intro i
      have h1 := h 1 (a i)
      rw [form, Finset.prod_eq_zero (Finset.mem_univ i) (by ring)] at h1
      have h2 := (mul_eq_zero.mp h1.symm).resolve_left hc
      have h3 := (pow_eq_zero_iff (n := d) (by omega)).mp h2
      linear_combination h3
    have h0 := e ⟨0, by omega⟩
    have h1 := e ⟨1, by omega⟩
    have hne : a ⟨0, by omega⟩ ≠ a ⟨1, by omega⟩ := fun h => by
      have := ha h
      simp [Fin.ext_iff] at this
    have hm : m = 0 := by
      have : m * (a ⟨0, by omega⟩ - a ⟨1, by omega⟩) = 0 := by linear_combination h0 - h1
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)
    subst hm
    simp at h0
    tauto
  refine ⟨?_, ?_, ?_⟩
  · rintro A B C D ⟨s0, t0, hne⟩
    constructor
    · rintro ⟨c, l, m, hc, hlm, h⟩
      by_contra hΔ
      apply key c ((l*D - m*C)/(A*D-B*C)) ((m*A - l*B)/(A*D-B*C)) hc
      · by_contra hcon
        push_neg at hcon
        obtain ⟨g1, g2⟩ := hcon
        rw [div_eq_zero_iff] at g1 g2
        have g1' := g1.resolve_right hΔ
        have g2' := g2.resolve_right hΔ
        have hl : l * (A*D-B*C) = 0 := by linear_combination A * g1' + C * g2'
        have hm : m * (A*D-B*C) = 0 := by linear_combination B * g1' + D * g2'
        rcases hlm with hl0 | hm0
        · exact hl0 ((mul_eq_zero.mp hl).resolve_right hΔ)
        · exact hm0 ((mul_eq_zero.mp hm).resolve_right hΔ)
      · intro x y
        have := h ((D*x - B*y)/(A*D-B*C)) ((A*y - C*x)/(A*D-B*C))
        dsimp only at this
        have e1 : A*((D*x - B*y)/(A*D-B*C)) + B*((A*y - C*x)/(A*D-B*C)) = x := by
          rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hΔ]; ring
        have e2 : C*((D*x - B*y)/(A*D-B*C)) + D*((A*y - C*x)/(A*D-B*C)) = y := by
          rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hΔ]; ring
        rw [e1, e2] at this
        rw [this]
        congr 2
        rw [mul_div_assoc', mul_div_assoc', ← add_div, div_mul_eq_mul_div,
          div_mul_eq_mul_div, ← add_div]
        congr 1
        ring
    · intro hΔ
      by_cases hAB : A = 0 ∧ B = 0
      · obtain ⟨rfl, rfl⟩ := hAB
        refine ⟨1, C, D, one_ne_zero, ?_, ?_⟩
        · by_contra hcon
          push_neg at hcon
          obtain ⟨rfl, rfl⟩ := hcon
          apply hne
          simp [form, Finset.prod_const]
          omega
        · intro s t
          simp [form, Finset.prod_const]
      · obtain ⟨k, hC, hD⟩ : ∃ k, C = k*A ∧ D = k*B := by
          by_cases hA : A = 0
          · have hB : B ≠ 0 := by tauto
            refine ⟨D/B, ?_, by field_simp⟩
            have : B*C = 0 := by rw [hA] at hΔ; linear_combination -hΔ
            rw [hA, (mul_eq_zero.mp this).resolve_left hB]
            simp
          · refine ⟨C/A, by field_simp, ?_⟩
            field_simp
            linear_combination hΔ
        have hf : ∀ s t, form a (A*s+B*t) (C*s+D*t) = (∏ i, (k - a i)) * (A*s+B*t)^d := by
          intro s t
          simp only [form]
          rw [show (A*s+B*t)^d = ∏ _i : Fin d, (A*s+B*t) by simp, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro i _
          rw [hC, hD]
          ring
        refine ⟨_, A, B, ?_, by tauto, hf⟩
        intro h0
        apply hne
        rw [hf, h0, zero_mul]
  · intro s t
    simp [form]
  · rintro ⟨c, l, m, hc, hlm, h⟩
    exact key c l m hc hlm h
