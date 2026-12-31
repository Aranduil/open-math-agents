import OMAStatements.S_mo_118616_c2

-- Credit: @yhay81 (original Lean disproof, commit 2b50d9c72ac9)
-- Source: https://mathoverflow.net/a/118642 (Misha)

/-!
Use complementary values on the two copies of ℤ, including at zero.
This convention also appears in @dr-jun's PR #397611. Left reflection
then changes the value by exactly one in norm at every point.
-/

open DihedralGroup OMA.S_mo_118616_c2

private noncomputable def step (i : ℤ) : ℂ := if 0 ≤ i then 1 else 0

private noncomputable def side : DihedralGroup 0 → ℂ
  | .r i => step i
  | .sr i => 1 - step i

private lemma right_mem (g : DihedralGroup 0) : Memℓp (rightReg g side - side) 2 := by
  refine (memℓp_zero ?_).of_exponent_ge zero_le
  obtain ⟨j, hj⟩ : ∃ j : ℤ, g = r j ∨ g = sr j := by
    cases g with
    | r j => exact ⟨j, Or.inl rfl⟩
    | sr j => exact ⟨j, Or.inr rfl⟩
  have fixed (i : ℤ) (hi : i ∉ Set.Icc (-|j|) |j|) :
      side (r i * g) = side (r i) ∧ side (sr i * g) = side (sr i) := by
    simp only [Set.mem_Icc] at hi
    have h₁ := neg_abs_le j
    have h₂ := le_abs_self j
    rcases hj with rfl | rfl
    · have e : step (i + j) = step i := by
        unfold step
        split_ifs <;> first | rfl | omega
      exact ⟨e, congrArg (fun z : ℂ => 1 - z) e⟩
    · have e : step (j - i) = 1 - step i := by
        unfold step
        split_ifs <;> simp <;> omega
      exact ⟨(congrArg (fun z : ℂ => 1 - z) e).trans (sub_sub_cancel 1 _), e⟩
  have fin := Set.finite_Icc (-|j|) |j|
  refine ((fin.image (r (n := 0))).union (fin.image (sr (n := 0)))).subset ?_
  rintro (i | i) hx
  · refine Or.inl ⟨i, ?_, rfl⟩
    by_contra hi
    exact hx (sub_eq_zero.mpr (fixed i hi).1)
  · refine Or.inr ⟨i, ?_, rfl⟩
    by_contra hi
    exact hx (sub_eq_zero.mpr (fixed i hi).2)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118616_c2.main) := by
  intro h
  have hs := (h _ side right_mem (sr 0)).summable (by norm_num)
  have bad : Summable (fun _ : DihedralGroup 0 => (1 : ℝ)) := by
    refine hs.congr ?_
    rintro (i | i) <;>
      simp only [Pi.sub_apply, leftReg, inv_sr, sr_mul_r, sr_mul_sr, zero_add, sub_zero, side, step] <;>
      split <;> simp
  exact one_ne_zero ((summable_const_iff _).mp bad)
