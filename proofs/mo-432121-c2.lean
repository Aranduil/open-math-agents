import OMAStatements.S_mo_432121_c2
import Mathlib

namespace OMA.P432121c2

open OMA.S_mo_432121_c2 Complex

/-- A rational number that is integral over the integers, seen in the complex numbers, is an
integer. -/
theorem toZ (q : ℚ) (hq : IsIntegral ℤ ((q : ℂ))) : ∃ z : ℤ, (z : ℚ) = q := by
  have hq' : IsIntegral ℤ q := by
    have h1 : IsIntegral ℤ (algebraMap ℚ ℂ q) := by simpa using hq
    exact (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp h1
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq'
  exact ⟨z, by simpa using hz⟩

/-- The integral elements of `Q(i)` are the Gaussian integers. -/
theorem gauss_int (s r : ℚ) (h : IsIntegral ℤ ((r : ℂ) * I + (s : ℂ))) :
    ∃ a b : ℤ, r = a ∧ s = b := by
  have hc : IsIntegral ℤ ((r : ℂ) * (-I) + (s : ℂ)) := by
    have := h.map (starRingEnd ℂ).toIntAlgHom
    simpa using this
  have htr : IsIntegral ℤ (((2 * s : ℚ) : ℂ)) := by
    have := h.add hc
    have e : (r : ℂ) * I + s + ((r : ℂ) * (-I) + s) = ((2 * s : ℚ) : ℂ) := by
      push_cast
      ring
    rwa [e] at this
  have hnm : IsIntegral ℤ (((s ^ 2 + r ^ 2 : ℚ) : ℂ)) := by
    have := h.mul hc
    have e : ((r : ℂ) * I + s) * ((r : ℂ) * (-I) + s) = ((s ^ 2 + r ^ 2 : ℚ) : ℂ) := by
      push_cast
      linear_combination (-(r : ℂ) ^ 2) * I_sq
    rwa [e] at this
  obtain ⟨t, ht⟩ := toZ _ htr
  obtain ⟨n, hn⟩ := toZ _ hnm
  have h2r : ∃ u : ℤ, (u : ℚ) = 2 * r := by
    have hi : IsIntegral ℤ (2 * r : ℚ) := by
      refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
      have e : (2 * r : ℚ) ^ 2 = algebraMap ℤ ℚ (4 * n - t ^ 2) := by
        simp only [algebraMap_int_eq, eq_intCast]
        push_cast
        rw [ht, hn]
        ring
      rw [e]
      exact isIntegral_algebraMap
    obtain ⟨u, hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
    exact ⟨u, by simpa using hu⟩
  obtain ⟨u, hu⟩ := h2r
  have hz : t ^ 2 + u ^ 2 = 4 * n := by
    have : ((t ^ 2 + u ^ 2 : ℤ) : ℚ) = ((4 * n : ℤ) : ℚ) := by
      push_cast
      rw [ht, hu, hn]
      ring
    exact_mod_cast this
  obtain ⟨a, ha | ha⟩ := Int.even_or_odd' t <;> obtain ⟨b, hb | hb⟩ := Int.even_or_odd' u
  · refine ⟨b, a, ?_, ?_⟩
    · have : (2 * r : ℚ) = 2 * (b : ℚ) := by rw [← hu, hb]; push_cast; ring
      linarith
    · have : (2 * s : ℚ) = 2 * (a : ℚ) := by rw [← ht, ha]; push_cast; ring
      linarith
  · exfalso
    subst ha hb
    have : (4 : ℤ) ∣ 1 := ⟨n - a ^ 2 - b ^ 2 - b, by linarith⟩
    norm_num at this
  · exfalso
    subst ha hb
    have : (4 : ℤ) ∣ 1 := ⟨n - a ^ 2 - a - b ^ 2, by linarith⟩
    norm_num at this
  · exfalso
    subst ha hb
    have : (4 : ℤ) ∣ 2 := ⟨n - a ^ 2 - a - b ^ 2 - b, by linarith⟩
    norm_num at this

theorem maxOrder_I {α : ℂ} (h : α ∈ maxOrder I) : ∃ a b : ℤ, α = a + b * I := by
  obtain ⟨hint, r, s, rfl⟩ := h
  obtain ⟨b, a, hb, ha⟩ := gauss_int s r hint
  refine ⟨a, b, ?_⟩
  rw [hb, ha]
  push_cast
  ring

theorem maxOrder_2I {α : ℂ} (h : α ∈ maxOrder (2 * I)) : ∃ a b : ℤ, α = a + b * I := by
  obtain ⟨hint, r, s, rfl⟩ := h
  have e : (r : ℂ) * (2 * I) + s = ((2 * r : ℚ) : ℂ) * I + s := by
    push_cast
    ring
  rw [e] at hint
  obtain ⟨b, a, hb, ha⟩ := gauss_int s (2 * r) hint
  refine ⟨a, b, ?_⟩
  rw [e, hb, ha]
  push_cast
  ring

theorem order_I (a b : ℤ) : ((a : ℂ) + b * I) ∈ order I := by
  rintro z ⟨c, d, rfl⟩
  refine ⟨a * c + b * d, a * d - b * c, ?_⟩
  push_cast
  linear_combination ((b : ℂ) * c) * I_sq

theorem order_2I (x y : ℤ) : ((x : ℂ) + y * (2 * I)) ∈ order (2 * I) := by
  rintro z ⟨c, d, rfl⟩
  refine ⟨x * c + y * d, x * d - 4 * y * c, ?_⟩
  push_cast
  linear_combination (4 * (y : ℂ) * c) * I_sq

theorem cond_I : IsConductor I 1 := by
  refine ⟨one_pos, ?_, fun n _ _ => one_dvd n⟩
  intro α hα
  obtain ⟨a, b, rfl⟩ := maxOrder_I hα
  simpa using order_I a b

theorem cond_2I : IsConductor (2 * I) 2 := by
  refine ⟨two_pos, ?_, ?_⟩
  · intro α hα
    obtain ⟨a, b, rfl⟩ := maxOrder_2I hα
    have := order_2I (2 * a) b
    have e : ((2 : ℕ) : ℂ) * ((a : ℂ) + b * I) = ((2 * a : ℤ) : ℂ) + b * (2 * I) := by
      push_cast
      ring
    rw [e]
    exact this
  · intro n _ hn
    have hI : I ∈ maxOrder (2 * I) := by
      refine ⟨?_, 1 / 2, 0, ?_⟩
      · refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
        rw [I_sq]
        exact isIntegral_one.neg
      · push_cast
        ring
    have h1 := hn I hI 1 ⟨0, 1, by push_cast; ring⟩
    obtain ⟨a, b, hab⟩ := h1
    have him := congrArg Complex.im hab
    simp at him
    have him' : ((n : ℤ) : ℝ) = ((2 * a : ℤ) : ℝ) := by
      push_cast
      linarith
    have : (n : ℤ) = 2 * a := by exact_mod_cast him'
    exact ⟨a.toNat, by omega⟩

end OMA.P432121c2

open OMA.S_mo_432121_c2 Complex in
theorem OMA.solution : type_of% @OMA.S_mo_432121_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B D π₁ π₂ hAD _ _ _ h
    have hD : D ≠ 0 := by rintro rfl; simp at hAD
    have hA : A ≠ 0 := by rintro rfl; simp at hAD
    have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD
    have hAc : (A : ℂ) ≠ 0 := by exact_mod_cast hA
    have h' : (D : ℂ) * π₁ = A * π₂ + B := by
      rw [h]
      field_simp
    refine ⟨⟨D, hDc, ?_⟩, ⟨A, hAc, ?_⟩⟩
    · rintro z ⟨a, b, rfl⟩
      refine ⟨a * A, a * B + b * D, ?_⟩
      push_cast
      linear_combination (a : ℂ) * h'
    · rintro z ⟨a, b, rfl⟩
      refine ⟨a * D, A * b - a * B, ?_⟩
      push_cast
      linear_combination (-(a : ℂ)) * h'
  · refine ⟨2, 0, 1, 2 * I, I, 2, 1, by norm_num, le_rfl, by norm_num, by simp, by push_cast; ring,
      OMA.P432121c2.cond_2I, OMA.P432121c2.cond_I, by norm_num, by norm_num⟩
  · refine ⟨1, 0, 2, I, 2 * I, 1, 2, by norm_num, le_rfl, by norm_num, by simp, ?_,
      OMA.P432121c2.cond_I, OMA.P432121c2.cond_2I, by norm_num⟩
    push_cast
    ring
