import OMAStatements.S_arxiv_2309_00799

open OMA.S_arxiv_2309_00799 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_00799.main := by
  intro w hw
  have hw1 : w - 1 ≠ 0 := by
    intro h; apply hw; have : w = 1 := by linear_combination h
    subst this; norm_num
  have hw2 : w + 1 ≠ 0 := by
    intro h; apply hw; have : w = -1 := by linear_combination h
    subst this; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨z, u⟩
    simp only [line12, line23, line34, line41, Prod.mk.injEq]
    refine ⟨⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩, ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩,
      ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩, ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩⟩
    · have hz : z = -1 := mul_left_cancel₀ hw1 (by linear_combination h1 - h2)
      subst hz; exact ⟨rfl, by linear_combination h2⟩
    · subst h1 h2; constructor <;> ring
    · have hz : z = 1 := mul_left_cancel₀ hw2 (by linear_combination h1 - h2)
      subst hz; exact ⟨rfl, by linear_combination h1⟩
    · subst h1 h2; constructor <;> ring
    · have hz : z = -1 := mul_left_cancel₀ hw1 (by linear_combination h2 - h1)
      subst hz; exact ⟨rfl, by linear_combination h2⟩
    · subst h1 h2; constructor <;> ring
    · have hz : z = 1 := mul_left_cancel₀ hw2 (by linear_combination h2 - h1)
      subst hz; exact ⟨rfl, by linear_combination h1⟩
    · subst h1 h2; constructor <;> ring
  · simp only [Indeterminate, forwardDen, forwardNumZ, forwardNumU]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> ring
  · rintro ⟨z, u⟩ ⟨a, b⟩ ⟨h1, h2⟩ hD hp hq
    simp only [forwardDen] at hD h1 h2
    simp only [lineRatio, lineDen, line12, line23, line34, line41] at hp hq ⊢
    set D := 1 - u + w * z - 2 * z ^ 2 with hDdef
    have hA : a * D = z * (1 + u - w * z) := by
      rw [hDdef]; linear_combination h1 + z * h2
    have hB : b * D = (1 - u) * (u - w * z) - z * (w - 2 * z) := by
      rw [hDdef]; linear_combination (1 - u) * h2 - (w - 2 * z) * h1
    rw [div_eq_div_iff hq hp]
    have key : D ^ 2 * ((b + a - w) * (b - a + w) * ((u - w * z + 1) * (u + w * z - 1)) -
        (u + z - w) * (u - z + w) * ((b - w * a + 1) * (b + w * a - 1))) =
        (b * D + a * D - w * D) * (b * D - a * D + w * D) * ((u - w * z + 1) * (u + w * z - 1)) -
        (u + z - w) * (u - z + w) * ((b * D - w * (a * D) + D) * (b * D + w * (a * D) - D)) := by
      ring
    rw [hA, hB, hDdef] at key
    have h0 : D ^ 2 * ((b + a - w) * (b - a + w) * ((u - w * z + 1) * (u + w * z - 1)) -
        (u + z - w) * (u - z + w) * ((b - w * a + 1) * (b + w * a - 1))) = 0 := by
      rw [key]; ring
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h) hD
    · linear_combination h
  · refine ⟨(0, 0), (0, 2), ?_, ?_, ?_⟩ <;> simp only [lineRatio, lineDen, line12, line23, line34, line41]
    · norm_num
    · norm_num
    · intro h
      rw [div_eq_div_iff (by norm_num) (by norm_num)] at h
      apply hw; linear_combination (-1/4 : ℂ) * h
