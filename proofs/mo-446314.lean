import OMAStatements.S_mo_446314

open Set MeasureTheory OMA.S_mo_446314

private lemma push_sub {lo hi : Rates} {h : Pair} {m : Mark} (o : h.1.Sublist h.2) :
    (push lo hi h m).1.Sublist (push lo hi h m).2 := by
  classical unfold push; split; exacts [o.cons_cons _, o.cons _]

private lemma fold_sub {lo hi : Rates} {h : Pair} {ms : List Mark} (o : h.1.Sublist h.2) :
    (ms.foldl (push lo hi) h).1.Sublist (ms.foldl (push lo hi) h).2 := by
  induction ms generalizing h with
  | nil => exact o
  | cons _ _ ih => exact ih (push_sub o)

private lemma fold_snd (lo hi : Rates) (h : Pair) (ms : List Mark) :
    (ms.foldl (push lo hi) h).2 = (ms.map Prod.fst).reverse ++ h.2 := by
  induction ms generalizing h with
  | nil => simp
  | cons _ _ ih => simp [ih, push]

private lemma prob {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : 0 ≤ a / b ∧ a / b ≤ 1 := by
  have hb := ha.trans hab
  refine ⟨div_nonneg ha hb, ?_⟩
  rcases hb.eq_or_lt with rfl | hb
  · simp
  · exact (div_le_one hb).2 hab

theorem OMA.solution : type_of% @OMA.S_mo_446314.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro lo hi s ms o j
    have h₁ := fold_sub (lo := lo) (hi := hi) (ms := ms.take j) o
    have h₂ := fold_snd lo hi s (ms.take j)
    exact ⟨h₁, h₂, fun _ ht => h₂ ▸ h₁.subset ht, fun _ => h₁.countP_le⟩
  · intro lo hi hr s o ms hc
    induction ms generalizing s with
    | nil => simp
    | cons m ms ih =>
      rintro (_ | j) x hx
      · simp at hx; subst hx
        have ⟨h₁, h₂⟩ := hr m.1 s.1 s.2 o hc.1
        exact ⟨o, hc.1, prob h₁ h₂⟩
      · exact ih (push lo hi s m) (push_sub o) hc.2 j x hx
  · intro lo hi hr s o t c hp
    have ⟨ha, hab⟩ := hr t s.1 s.2 o hp
    have ⟨h₀, h₁⟩ := prob ha hab
    set a := lo t s.1; set b := hi t s.2
    have hzero : b = 0 → a = 0 := fun hb => le_antisymm (hb ▸ hab) ha
    refine ⟨?_, ?_⟩
    · have : {x : ℝ | retained lo hi s (t, x)} = Ico 0 (a / b) := rfl
      rw [this, setIntegral_indicator measurableSet_Ico,
        inter_eq_right.mpr (Ico_subset_Ico_right h₁), setIntegral_const, Measure.real_def,
        Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal h₀, smul_eq_mul]
      by_cases hb : b = 0
      · simp [hb, hzero hb]
      · rw [← mul_assoc, div_mul_cancel₀ _ hb]
    · have hcongr : ∫ x in Ico (0 : ℝ) 1,
          {x : ℝ | ¬ retained lo hi s (t, x)}.indicator (fun _ => b * c) x =
          ∫ x in Ico (0 : ℝ) 1, (Ico (a / b) 1).indicator (fun _ => b * c) x := by
        apply setIntegral_congr_fun measurableSet_Ico
        intro x hx; simp [Set.indicator, retained, hx.1, hx.2]; rfl
      rw [hcongr, setIntegral_indicator measurableSet_Ico,
        inter_eq_right.mpr (Ico_subset_Ico_left h₀), setIntegral_const, Measure.real_def,
        Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr h₁), smul_eq_mul]
      by_cases hb : b = 0
      · simp [hb, hzero hb]
      · rw [← mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hb]
