import OMAStatements.S_oeis_a197171

open OMA.S_oeis_a197171

theorem OMA.solution : type_of% @OMA.S_oeis_a197171.main := by
  have f6 : fundamental 6 10 2 := by
    let v := 5 + 2 * Real.sqrt 6
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
    have hn := Real.sqrt_nonneg 6
    have hv : 9 < v := by dsimp [v]; nlinarith
    have hp : v ^ 2 - 10 * v + 1 = 0 := by dsimp [v]; nlinarith
    have hval : value 6 10 2 = v := by norm_num [value, v]
    refine ⟨Or.inl (by norm_num), by rw [hval]; linarith, fun t b hnorm hu => ?_⟩
    rw [hval]; let u := value 6 t b; change 1 < u at hu; change v ≤ u
    by_contra! hlt
    have hcalc : 4 * (u ^ 2 - (t : ℝ) * u) = 24 * (b : ℝ) ^ 2 - (t : ℝ) ^ 2 := by
      dsimp [u, value]; linear_combination 4 * (b : ℝ) ^ 2 * hs
    have he : u ^ 2 - (t : ℝ) * u = -1 ∨ u ^ 2 - (t : ℝ) * u = 1 :=
      hnorm.elim (fun h => Or.inl (by have h' : (t : ℝ) ^ 2 - 4 * 6 * (b : ℝ) ^ 2 = 4 := by exact_mod_cast h
                                      linarith))
        (fun h => Or.inr (by have h' : (t : ℝ) ^ 2 - 4 * 6 * (b : ℝ) ^ 2 = -4 := by exact_mod_cast h
                             linarith))
    have htpos : 0 < t := by
      by_contra! h
      have := mul_nonpos_of_nonpos_of_nonneg (show (t : ℝ) ≤ 0 by exact_mod_cast h) (show 0 ≤ u by linarith)
      rcases he with h | h <;> nlinarith [sq_pos_of_pos (show 0 < u - 1 by linarith)]
    have htlt : t < 10 := by
      by_contra! h
      have := mul_nonneg (sub_nonneg.mpr (show (10 : ℝ) ≤ t by exact_mod_cast h)) (show 0 ≤ u by linarith)
      have := mul_pos (sub_pos.mpr hlt) (show 0 < u - (10 - v) by linarith)
      rcases he with h | h <;> nlinarith
    have hst : t = 2 ∧ b = 0 := by
      rcases hnorm with h | h
      · have hs : IsSquare (((t : ℚ) ^ 2 - 4) / 24) := ⟨b, by norm_num at h; nlinarith⟩
        suffices t = 2 ∧ b ^ 2 = 0 by simpa using this
        interval_cases t <;> norm_num at hs; exact ⟨rfl, by norm_num at h; nlinarith⟩
      · have hs : IsSquare (((t : ℚ) ^ 2 + 4) / 24) := ⟨b, by norm_num at h; nlinarith⟩
        interval_cases t <;> norm_num at hs
    obtain ⟨rfl, rfl⟩ := hst; norm_num [u, value] at hu
  refine Set.infinite_of_forall_exists_gt fun n => ?_
  let s := 2 * n + 1
  have hpos : 0 < s := by omega
  have hq : (s : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hc : (2 / (s : ℚ)) * s = 2 := div_mul_cancel₀ _ hq
  have ns : ∀ t b, unitNorm (6 * s ^ 2) t b ↔ unitNorm 6 t (b * s) := fun t b => by unfold unitNorm; push_cast; ring_nf
  have vs : ∀ t b, value (6 * s ^ 2) t b = value 6 t (b * s) := fun t b => by
    unfold value; push_cast; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ s)]; ring
  refine ⟨6 * s ^ 2, ⟨by positivity, fun ⟨r, hr⟩ => ?_, 10, 2 / (s : ℚ), ?_, ?_⟩, by dsimp [s]; nlinarith⟩
  · have hrq : 6 * (s : ℚ) ^ 2 = (r : ℚ) * r := by exact_mod_cast hr
    have : IsSquare (6 : ℚ) := ⟨(r : ℚ) / s, by field_simp; nlinarith⟩
    norm_num at this
  · obtain ⟨h1, h2, h3⟩ := f6
    exact ⟨(ns _ _).2 (by rwa [hc]), by rwa [vs, hc], fun t b hb hu => by
      rw [vs, hc, vs]; exact h3 _ _ ((ns _ _).1 hb) (by rwa [← vs])⟩
  · have hcop : Nat.Coprime 2 s := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    rw [show (2 / (s : ℚ)).num = 2 by simpa using Rat.num_div_eq_of_coprime (a := (2 : ℤ)) (b := (s : ℤ)) (by exact_mod_cast hpos) (by simpa using hcop)]
    exact Nat.gcd_eq_right (dvd_mul_of_dvd_left (by decide) _)
