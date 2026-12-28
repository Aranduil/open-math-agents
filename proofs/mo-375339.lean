import OMAStatements.S_mo_375339

open OMA.S_mo_375339 in
theorem OMA.solution : type_of% @OMA.S_mo_375339.main := by
  refine ⟨fun a b c d e f hdet => ⟨fun h => ?_, fun ⟨s, t, hs, ht⟩ => ?_⟩, fun s t s' t' => by ext <;> simp [tau] <;> ring⟩
  · have hP (x : ℝ) : c * x + d * x ^ 2 + f = (a * x + b * x ^ 2 + e) ^ 2 := by
      have : aff a b c d e f (x, x ^ 2) ∈ P := h ▸ ⟨(x, x ^ 2), rfl, rfl⟩
      simpa [aff, P] using this
    have := hP 0; have := hP 1; have := hP (-1); have := hP 2; have := hP (-2)
    obtain rfl : b = 0 := by nlinarith
    obtain rfl : f = e ^ 2 := by linarith
    obtain rfl : d = a ^ 2 := by linarith
    obtain rfl : c = 2 * a * e := by linarith
    exact ⟨a, e, fun ha => hdet (by simp [ha]), by ext <;> simp [aff, tau]⟩
  rw [ht]
  ext ⟨u, v⟩
  constructor
  · rintro ⟨⟨x, y⟩, hxy : y = x ^ 2, he⟩
    simp only [tau, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp [P, hxy] <;> ring
  · rintro (huv : v = u ^ 2)
    refine ⟨((u - t) / s, ((u - t) / s) ^ 2), rfl, ?_⟩
    ext <;> simp [tau, huv] <;> field_simp <;> ring
