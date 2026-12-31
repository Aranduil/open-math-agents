import OMAStatements.S_mo_134188
import Mathlib

open OMA.S_mo_134188 in
theorem OMA.solution : type_of% @OMA.S_mo_134188.main := by
  intro n φ X Φ Ω
  have sumeq : ∀ (y : Vec n), (∀ i, rowForm φ X y i ≠ 0) → ∀ j,
      (∑ i, φ i j * X i * ∏ h ∈ Finset.univ.erase i, rowForm φ X y h) =
        (∑ i, φ i j * X i / rowForm φ X y i) * ∏ i, rowForm φ X y i := by
    intro y hR j
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun h => rowForm φ X y h) (Finset.mem_univ i)]
    have := hR i
    field_simp
  have hΦrow : ∀ (y : Vec n) (c : ℝ) (Ω : Vec n), (∀ j, c * y j = (Ω j)⁻¹) → ∀ i,
      ∑ j, φ i j * X j / Ω j = c * rowForm φ X y i := by
    intro y c Ω hcy i
    rw [rowForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_eq_mul_inv, ← hcy j]; ring
  constructor
  · rintro ⟨hne, hΦ, hΩ⟩
    have hΩ0 := (hne 0).2
    obtain ⟨y, c, hc, hy0, hcy⟩ : ∃ (y : Vec n) (c : ℝ), c ≠ 0 ∧ y 0 = 1 ∧ ∀ j, c * y j = (Ω j)⁻¹ :=
      ⟨fun j => Ω 0 / Ω j, (Ω 0)⁻¹, inv_ne_zero hΩ0, by simp [hΩ0], fun j => by
        have := (hne j).2; field_simp⟩
    have hΦ' : ∀ i, Φ i = c * rowForm φ X y i := fun i => (hΦ i).trans (hΦrow y c Ω hcy i)
    have hR : ∀ i, rowForm φ X y i ≠ 0 := by
      intro i h
      have := (hne i).1
      rw [hΦ' i, h] at this; simp at this
    have hΩ' : ∀ j, Ω j = (c * y j)⁻¹ := fun j => by rw [hcy j, inv_inv]
    refine ⟨y, c, hc, hy0, ⟨fun j h => ?_, hR, fun j => ?_⟩, hΦ', hΩ'⟩
    · have := hcy j; rw [h, mul_zero] at this
      exact inv_ne_zero (hne j).2 this.symm
    · rw [sumeq y hR j]
      have h1 : Ω j = (∑ i, φ i j * X i / rowForm φ X y i) / c := by
        rw [hΩ j, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hΦ' i]
        have := hR i
        field_simp
      have h2 : (∑ i, φ i j * X i / rowForm φ X y i) = c * Ω j := by
        rw [h1]; field_simp
      rw [h2]
      have h3 : y j * (c * Ω j) = 1 := by
        have := hcy j
        have hh := (hne j).2
        calc y j * (c * Ω j) = (c * y j) * Ω j := by ring
          _ = 1 := by rw [this]; field_simp
      rw [← mul_assoc, h3, one_mul]
  · rintro ⟨y, c, hc, hy0, ⟨hy, hR, hP⟩, hΦ, hΩ⟩
    have hcy : ∀ j, c * y j = (Ω j)⁻¹ := fun j => by rw [hΩ j, inv_inv]
    refine ⟨fun i => ⟨?_, ?_⟩, fun i => ?_, fun j => ?_⟩
    · rw [hΦ i]; exact mul_ne_zero hc (hR i)
    · rw [hΩ i]; exact inv_ne_zero (mul_ne_zero hc (hy i))
    · rw [hΦ i, hΦrow y c Ω hcy i]
    · have hprod : ∏ i, rowForm φ X y i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hR i
      have hS : y j * (∑ i, φ i j * X i / rowForm φ X y i) = 1 := by
        have := hP j
        rw [sumeq y hR j, ← mul_assoc] at this
        exact mul_right_cancel₀ hprod (by rw [this, one_mul])
      have e : ∑ i, φ i j * X i / Φ i = (∑ i, φ i j * X i / rowForm φ X y i) / c := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hΦ i]
        have := hR i
        field_simp
      rw [e, hΩ j]
      have hyj := hy j
      have hSv : (∑ i, φ i j * X i / rowForm φ X y i) = (y j)⁻¹ := by
        field_simp; linarith
      rw [hSv]
      field_simp
