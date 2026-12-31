import OMAStatements.S_mo_446727
-- Source: https://mathoverflow.net/questions/446727
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ad72a20399cc3e65200c985101b235cb1db5e98/proofs/mo-446727.lean
-- The endpoint cap is an alternative to the question's derivative-threshold rule.

/-! `E` describes the capped step `h` by one equivalence: for `l > 0`, `l ≤ h` iff `l ≤ H` and the residual with step `l` has the right sign at both endpoints.
It gives `h ≤ H`, the signs needed for the intermediate value theorem and, when `f` is antitone, the maximality of `h`. If `h < H`, the maximum in the
denominator is attained at an endpoint term, so the residual vanishes there. `M` (the residual is strictly increasing when `f` is antitone) gives
uniqueness in both the second and the third part. -/

open OMA.S_mo_446727 Set
theorem OMA.solution : type_of% @OMA.S_mo_446727.main := by
  unfold eulerRes
  have M {f : ℝ → ℝ} {x l s} (g : AntitoneOn f s) (q : 0 < l) : StrictMonoOn (fun y ↦ y - x - l * f y) s := fun u i v j w ↦ by nlinarith [g i j w.le]
  refine ⟨fun H i ↦ ⟨fun y ↦ y / H + 1, by fun_prop, 0, fun ⟨y, h⟩ ↦ ?_⟩, fun f x a b H i j k c ↦ ?_, fun f x H c g k ↦ ?_⟩
  · field_simp at h
    linarith
  · intro h
    have E l (q : 0 < l) : l ≤ h ↔ l ≤ H ∧ a - x ≤ l * f a ∧ l * f b ≤ b - x := by
      simp [h, adaptiveStep, le_div_iff₀ (lt_max_of_lt_left one_pos), mul_max_of_nonneg _ _ q.le,
        ← mul_div_assoc, div_le_iff_of_neg (sub_neg.2 i), div_le_iff₀ (sub_pos.2 j),
        mul_left_comm l, k]
    have p : 0 < h := by unfold h adaptiveStep; positivity
    have ⟨q, r, s⟩ := (E _ p).1 le_rfl
    have ab := (i.trans j).le
    have ⟨y, m, n⟩ := intermediate_value_Icc (f := fun y ↦ y - x - h * f y) ab
      (by fun_prop) ⟨sub_nonpos.2 r, sub_nonneg.2 s⟩
    refine ⟨p, q, ?_, fun g ↦
      ⟨⟨y, ⟨m, n⟩, fun z ⟨u, v⟩ ↦ (M g p).injOn u m (v.trans n.symm)⟩,
       fun k z i j ⟨u, v⟩ n ↦ (E k i).2
         ⟨j, by nlinarith [g ⟨le_rfl, ab⟩ ⟨u, v⟩ u], by nlinarith [g ⟨u, v⟩ ⟨ab, le_rfl⟩ v]⟩⟩⟩
    · have e : h * max 1 (max (H * f a / (a - x)) (H * f b / (b - x))) = H := div_mul_cancel₀ _ (by positivity)
      obtain t | t | t : h = H ∨ a - x = h * f a ∨ h * f b = b - x := by
        simp only [max_def] at e
        split_ifs at e <;> field_simp (disch := linarith) at e <;> grind
      · exact ⟨y, m, n, by simp [t]⟩
      · exact ⟨a, ⟨le_rfl, ab⟩, by simp [t], by simp⟩
      · exact ⟨b, ⟨ab, le_rfl⟩, by simp [t], by simp⟩
  · set w := x + H * f x with e
    have ⟨y, m⟩ := mem_range_of_exists_le_of_exists_ge (c := 0)
      (f := fun y ↦ y - x - H * f y) (by fun_prop)
      ⟨min x w, by nlinarith [g (min_le_left x w), min_le_right x w]⟩
      ⟨max x w, by nlinarith [g (le_max_left x w), le_max_right x w]⟩
    exact ⟨y, m, fun z n ↦ (M (g.antitoneOn univ) k).injOn trivial trivial (n.trans m.symm)⟩
