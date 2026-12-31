import OMAReductions.R_finance_convex_body_complete_mixability_R2_H2_R1_H1_R1

-- Credit: @ordinarybob
-- Source: https://lefttosolve.com/p/finance-convex-body-complete-mixability.R2.H2.R1.H1

namespace OMA.P_finance_convex_body_complete_mixability_R2_H2_R1_H1_R1_H2

private lemma euclid2_eq_lincomb (v : EuclideanSpace ℝ (Fin 2)) :
    v = v 0 • WithLp.toLp 2 ![1, 0] + v 1 • WithLp.toLp 2 ![0, 1] := by
  ext k
  fin_cases k <;> simp

private lemma pair_of_trivial_kernel
    (T : Set (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (hT : ∀ v : EuclideanSpace ℝ (Fin 2), (∀ l ∈ T, l v = 0) → v = 0) :
    ∃ a ∈ T, ∃ b ∈ T, ∀ v, a v = 0 → b v = 0 → v = 0 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he0 : e0 ≠ 0 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    norm_num [e0] at this
  have hex_a : ∃ a ∈ T, a e0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact he0 (hT e0 hall)
  obtain ⟨a, haT, ha0⟩ := hex_a
  let u : EuclideanSpace ℝ (Fin 2) := a e0 • e1 - a e1 • e0
  have hu_ne : u ≠ 0 := by
    intro h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
    simp [u, e0, e1] at h1
    exact ha0 h1
  have hex_b : ∃ b ∈ T, b u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu_ne (hT u hall)
  obtain ⟨b, hbT, hbu⟩ := hex_b
  refine ⟨a, haT, b, hbT, fun v hav hbv => ?_⟩
  have hdet : a e0 * b e1 - a e1 * b e0 ≠ 0 := by
    simpa [u, map_sub, map_smul, smul_eq_mul] using hbu
  have hv_eq : v = v 0 • e0 + v 1 • e1 := euclid2_eq_lincomb v
  have ha_lin : v 0 * a e0 + v 1 * a e1 = 0 := by
    have := congrArg a hv_eq
    simpa [hav, map_add, map_smul, smul_eq_mul] using this.symm
  have hb_lin : v 0 * b e0 + v 1 * b e1 = 0 := by
    have := congrArg b hv_eq
    simpa [hbv, map_add, map_smul, smul_eq_mul] using this.symm
  have hv0 : v 0 = 0 := by
    have hmul : (a e0 * b e1 - a e1 * b e0) * v 0 = 0 := by
      calc (a e0 * b e1 - a e1 * b e0) * v 0
          = b e1 * (v 0 * a e0 + v 1 * a e1) - a e1 * (v 0 * b e0 + v 1 * b e1) := by ring
        _ = 0 := by rw [ha_lin, hb_lin]; ring
    exact (mul_eq_zero.mp hmul).resolve_left hdet
  have hv1 : v 1 = 0 := by
    have hmul : (a e0 * b e1 - a e1 * b e0) * v 1 = 0 := by
      calc (a e0 * b e1 - a e1 * b e0) * v 1
          = a e0 * (v 0 * b e0 + v 1 * b e1) - b e0 * (v 0 * a e0 + v 1 * a e1) := by ring
        _ = 0 := by rw [ha_lin, hb_lin]; ring
    exact (mul_eq_zero.mp hmul).resolve_left hdet
  ext k
  fin_cases k
  · simpa using hv0
  · simpa using hv1

private lemma exists_lin_dep_three (u : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hu : ∀ i, u i ≠ 0) :
    ∃ c : Fin 3 → ℝ, (∃ i, c i ≠ 0) ∧ ∑ i : Fin 3, c i • u i = 0 := by
  let d0 : ℝ := u 1 0 * u 2 1 - u 1 1 * u 2 0
  let d1 : ℝ := u 2 0 * u 0 1 - u 2 1 * u 0 0
  let d2 : ℝ := u 0 0 * u 1 1 - u 0 1 * u 1 0
  by_cases hd : d0 ≠ 0 ∨ d1 ≠ 0 ∨ d2 ≠ 0
  · refine ⟨![d0, d1, d2], ?_, ?_⟩
    · rcases hd with h0 | h1 | h2
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
    · ext k
      rw [Fin.sum_univ_three]
      fin_cases k <;> simp [d0, d1, d2] <;> ring
  · push Not at hd
    obtain ⟨hd0, hd1, hd2⟩ := hd
    by_cases h00 : u 0 0 ≠ 0
    · refine ⟨![u 1 0, -u 0 0, 0], ⟨1, neg_ne_zero.mpr h00⟩, ?_⟩
      ext k
      rw [Fin.sum_univ_three]
      fin_cases k
      · simp; ring
      · simp; linarith [show u 0 0 * u 1 1 - u 0 1 * u 1 0 = 0 from hd2]
    · push Not at h00
      have h01 : u 0 1 ≠ 0 := by
        intro h01
        apply hu 0
        ext k
        fin_cases k
        · simpa using h00
        · simpa using h01
      refine ⟨![u 1 1, -u 0 1, 0], ⟨1, neg_ne_zero.mpr h01⟩, ?_⟩
      ext k
      rw [Fin.sum_univ_three]
      fin_cases k
      · simp; linarith [show u 0 0 * u 1 1 - u 0 1 * u 1 0 = 0 from hd2]
      · simp; ring

private lemma other_two_trivial_kernel
    (A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    (h : ∀ v : Fin 3 → EuclideanSpace ℝ (Fin 2), (∑ i, v i) = 0 →
      (∀ i, ∀ l ∈ A i, l (v i) = 0) → v = 0)
    (i : Fin 3) :
    ∀ w : EuclideanSpace ℝ (Fin 2),
      (∀ l ∈ {l | ∃ k, k ≠ i ∧ l ∈ A k}, l w = 0) → w = 0 := by
  intro w hw
  let j : Fin 3 := i.succAbove 0
  let k : Fin 3 := i.succAbove 1
  have hji : j ≠ i := Fin.succAbove_ne i 0
  have hki : k ≠ i := Fin.succAbove_ne i 1
  have hjk : j ≠ k := by
    intro h_eq
    have := (Fin.succAbove_right_injective (p := i)) h_eq
    exact absurd this (by decide)
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun r => if r = j then w else if r = k then -w else 0
  have hsum : ∑ r : Fin 3, v r = 0 := by
    rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_two]
    have hvi : v i = 0 := by simp [v, hji.symm, hki.symm]
    have hvj : v j = w := by simp [v]
    have hvk : v k = -w := by simp [v, hjk.symm]
    change v i + (v j + v k) = 0
    rw [hvi, hvj, hvk]
    simp
  have hker : ∀ r, ∀ l ∈ A r, l (v r) = 0 := by
    intro r l hl
    by_cases hrj : r = j
    · subst hrj
      simpa [v] using hw l ⟨j, hji, hl⟩
    · by_cases hrk : r = k
      · subst hrk
        have hlw : l w = 0 := hw l ⟨k, hki, hl⟩
        simp [v, hrj, hlw]
      · simp [v, hrj, hrk]
  have hv0 := h v hsum hker
  have := congrFun hv0 j
  simpa [v] using this

end OMA.P_finance_convex_body_complete_mixability_R2_H2_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_finance_convex_body_complete_mixability_R2_H2_R1_H1_R1.H2 := by
  intro A B h
  have hex_i : ∃ i : Fin 3, ∀ v : EuclideanSpace ℝ (Fin 2), (∀ l ∈ A i, l v = 0) → v = 0 := by
    by_contra hall
    push Not at hall
    choose u hu_ker hu_ne using hall
    obtain ⟨c, ⟨m, hcm⟩, hcsum⟩ :=
      OMA.P_finance_convex_body_complete_mixability_R2_H2_R1_H1_R1_H2.exists_lin_dep_three u hu_ne
    let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun r => c r • u r
    have hv_ker : ∀ r, ∀ l ∈ A r, l (v r) = 0 := by
      intro r l hl
      simp [v, hu_ker r l hl]
    have hv0 := h v hcsum hv_ker
    have hvm : c m • u m = 0 := congrFun hv0 m
    rcases smul_eq_zero.mp hvm with hc0 | hu0
    · exact hcm hc0
    · exact hu_ne m hu0
  obtain ⟨i, hi⟩ := hex_i
  exact ⟨i,
    OMA.P_finance_convex_body_complete_mixability_R2_H2_R1_H1_R1_H2.pair_of_trivial_kernel (A i) hi,
    OMA.P_finance_convex_body_complete_mixability_R2_H2_R1_H1_R1_H2.pair_of_trivial_kernel _
      (OMA.P_finance_convex_body_complete_mixability_R2_H2_R1_H1_R1_H2.other_two_trivial_kernel A h i)⟩
