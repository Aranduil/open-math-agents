import OMAReductions.R_e_topp64_polycube_unfold_R1

-- Step e-topp64-polycube-unfold.R1.H2: hypothesis H2 of reduction e-topp64-polycube-unfold.R1
-- Credit: @huurou

private lemma dist_sq_fin2_perm (u v : EuclideanSpace ℝ (Fin 2)) {k₀ k₁ : Fin 2} (hk : k₀ ≠ k₁) :
    dist u v ^ 2 = (u k₀ - v k₀) ^ 2 + (u k₁ - v k₁) ^ 2 := by
  have hsq : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
  rw [hsq]
  fin_cases k₀ <;> fin_cases k₁ <;> simp_all [add_comm]

private lemma dist_sq_fin3_perm (u v : EuclideanSpace ℝ (Fin 3))
    {i₀ i₁ i₂ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    dist u v ^ 2 = (u i₀ - v i₀) ^ 2 + (u i₁ - v i₁) ^ 2 + (u i₂ - v i₂) ^ 2 := by
  have hsq : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_three]
    simp only [Real.dist_eq, sq_abs]
  rw [hsq]
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> simp_all <;> ring

private lemma coord_from_sq_diff {u v t r s ε : ℝ}
    (hs : s ^ 2 = 1) (hε : ε ^ 2 = 1)
    (h0 : u ^ 2 + v ^ 2 = t ^ 2 + r ^ 2)
    (h1 : (u - s) ^ 2 + v ^ 2 = (t - ε) ^ 2 + r ^ 2) :
    u = s * ε * t := by
  have hlin : 2 * s * u = 2 * ε * t := by
    linear_combination h0 - h1 + hs - hε
  linear_combination (1 / 2) * s * hlin - u * hs

private lemma seg_sub_cell_props {a p : Fin 3 → ℤ} {ie ic : Fin 3} {b : Bool}
    (h : OMA.S_e_topp64_polycube_unfold.seg a ie ⊆ OMA.S_e_topp64_polycube_unfold.cell p ic b) :
    ie ≠ ic ∧ a ie = p ie ∧ ∀ j, a j = p j ∨ a j = p j + 1 := by
  let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun j => (a j : ℝ))
  let p₁ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (fun j => (a j : ℝ) + if j = ie then 1 else 0)
  have hp0_eq (j : Fin 3) : p₀ j = (a j : ℝ) := rfl
  have hp1_eq (j : Fin 3) : p₁ j = (a j : ℝ) + if j = ie then 1 else 0 := rfl
  have hp0_seg : p₀ ∈ OMA.S_e_topp64_polycube_unfold.seg a ie :=
    ⟨by simp [hp0_eq], by simp [hp0_eq], fun j _ => hp0_eq j⟩
  have hp1_seg : p₁ ∈ OMA.S_e_topp64_polycube_unfold.seg a ie :=
    ⟨by simp [hp1_eq], by simp [hp1_eq], fun j hj => by simp [hp1_eq, hj]⟩
  have hp0 := h hp0_seg
  have hp1 := h hp1_seg
  have hne : ie ≠ ic := by
    intro heq
    subst heq
    have h0 := hp0.2
    have h1 := hp1.2
    rw [hp0_eq] at h0
    rw [hp1_eq, if_pos rfl] at h1
    linarith only [h0, h1]
  have ha_ie : a ie = p ie := by
    have h0 := (hp0.1 ie).1
    have h1 := (hp1.1 ie).2
    rw [hp0_eq] at h0
    rw [hp1_eq, if_pos rfl] at h1
    have h0' : p ie ≤ a ie := by exact_mod_cast h0
    have h1' : a ie ≤ p ie := by
      have : (a ie : ℝ) ≤ (p ie : ℝ) := by linarith only [h1]
      exact_mod_cast this
    omega
  have ha_all : ∀ j, a j = p j ∨ a j = p j + 1 := by
    intro j
    have h0 := (hp0.1 j).1
    have h1 := (hp0.1 j).2
    rw [hp0_eq] at h0 h1
    have h0' : p j ≤ a j := by exact_mod_cast h0
    have h1' : a j ≤ p j + 1 := by
      have h1c : (a j : ℝ) ≤ ((p j + 1 : ℤ) : ℝ) := by push_cast; exact h1
      exact_mod_cast h1c
    omega
  exact ⟨hne, ha_ie, ha_all⟩

private lemma exists_axis_index (a : Fin 2 → Fin 3) (ic ie : Fin 3)
    (ha : Function.Injective a) (hne : ∀ k, a k ≠ ic) (hie : ie ≠ ic) :
    ∃ k₀ k₁ : Fin 2, k₀ ≠ k₁ ∧ a k₀ = ie := by
  by_cases h0 : a 0 = ie
  · exact ⟨0, 1, by decide, h0⟩
  · refine ⟨1, 0, by decide, ?_⟩
    have h0v : (a 0).val ≠ ic.val := fun h => hne 0 (Fin.ext h)
    have h1v : (a 1).val ≠ ic.val := fun h => hne 1 (Fin.ext h)
    have h01v : (a 0).val ≠ (a 1).val := fun h => absurd (ha (Fin.ext h)) (by decide)
    have hiev : ie.val ≠ ic.val := fun h => hie (Fin.ext h)
    have h0nev : (a 0).val ≠ ie.val := fun h => h0 (Fin.ext h)
    exact Fin.ext (by omega)

theorem OMA.solution : OMA.R_e_topp64_polycube_unfold_R1.H2 := by
  intro c d e hec hed f g hiso heq ⟨z_c, a_c, s_c, ⟨ha_inj, ha_valid⟩, hf⟩
  obtain ⟨h_iec, he_c, _⟩ := seg_sub_cell_props hec
  obtain ⟨h_ied, he_d, ha_d_all⟩ := seg_sub_cell_props hed
  obtain ⟨k₀, k₁, hk_ne, ha_k0⟩ :=
    exists_axis_index a_c c.2.1 e.2 ha_inj (fun k => (ha_valid k).1) h_iec
  have ha_k1 : a_c k₁ ≠ e.2 := by
    intro h
    exact hk_ne.symm (ha_inj (h.trans ha_k0.symm))
  have hied_v : e.2.val ≠ d.2.1.val := fun h => h_ied (Fin.ext h)
  let j_perp : Fin 3 := ⟨3 - d.2.1.val - e.2.val, by omega⟩
  have hj_ne_d : j_perp ≠ d.2.1 := fun h => by
    have hv := congrArg Fin.val h
    dsimp [j_perp] at hv
    omega
  have hj_ne_e : j_perp ≠ e.2 := fun h => by
    have hv := congrArg Fin.val h
    dsimp [j_perp] at hv
    omega
  have he_jp : e.1 j_perp = d.1 j_perp ∨ e.1 j_perp = d.1 j_perp + 1 := ha_d_all j_perp
  let ε_d : ℤ := if e.1 j_perp = d.1 j_perp then 1 else -1
  have hε_pm : ε_d = 1 ∨ ε_d = -1 := by
    dsimp [ε_d]
    split_ifs <;> simp
  have hε_sq : (ε_d : ℝ) ^ 2 = 1 := by
    rcases hε_pm with h | h <;> simp [h]
  have hs0_sq : (s_c k₀ : ℝ) ^ 2 = 1 := by
    rcases (ha_valid k₀).2 with h | h <;> simp [h]
  have hε_rel : 2 * ((e.1 j_perp : ℝ) - (d.1 j_perp : ℝ)) = 1 - (ε_d : ℝ) := by
    rcases he_jp with h | h
    · have hε : ε_d = 1 := if_pos h
      rw [h, hε]
      push_cast
      ring
    · have hε : ε_d = -1 := if_neg (by omega)
      rw [h, hε]
      push_cast
      ring
  let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun j => (e.1 j : ℝ))
  let p₁ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (fun j => (e.1 j : ℝ) + if j = e.2 then 1 else 0)
  let p₂ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (fun j => (e.1 j : ℝ) + if j = j_perp then (ε_d : ℝ) else 0)
  have hp0_eq (j : Fin 3) : p₀ j = (e.1 j : ℝ) := rfl
  have hp1_eq (j : Fin 3) : p₁ j = (e.1 j : ℝ) + if j = e.2 then 1 else 0 := rfl
  have hp2_eq (j : Fin 3) : p₂ j = (e.1 j : ℝ) + if j = j_perp then (ε_d : ℝ) else 0 := rfl
  have hp0_seg : p₀ ∈ OMA.S_e_topp64_polycube_unfold.seg e.1 e.2 :=
    ⟨by simp [hp0_eq], by simp [hp0_eq], fun j _ => hp0_eq j⟩
  have hp1_seg : p₁ ∈ OMA.S_e_topp64_polycube_unfold.seg e.1 e.2 :=
    ⟨by simp [hp1_eq], by simp [hp1_eq], fun j hj => by simp [hp1_eq, hj]⟩
  have hp0_c := hec hp0_seg
  have hp1_c := hec hp1_seg
  have hp0_d := hed hp0_seg
  have hp1_d := hed hp1_seg
  have hp2_d : p₂ ∈ OMA.S_e_topp64_polycube_unfold.cell d.1 d.2.1 d.2.2 := by
    refine ⟨?_, ?_⟩
    · intro j
      by_cases hj : j = j_perp
      · subst hj
        rw [hp2_eq, if_pos rfl]
        rcases he_jp with h | h
        · have hε : ε_d = 1 := if_pos h
          rw [h, hε]
          push_cast
          constructor <;> linarith
        · have hε : ε_d = -1 := if_neg (by omega)
          rw [h, hε]
          push_cast
          constructor <;> linarith
      · have h20 : p₂ j = p₀ j := by rw [hp2_eq, if_neg hj, add_zero, hp0_eq]
        rw [h20]
        exact hp0_d.1 j
    · rw [hp2_eq, if_neg hj_ne_d.symm, add_zero, ← hp0_eq]
      exact hp0_d.2
  have hg0 : g p₀ = f p₀ := (heq p₀ hp0_seg).symm
  have hg1 : g p₁ = f p₁ := (heq p₁ hp1_seg).symm
  have he_c_real : (e.1 e.2 : ℝ) = (c.1 e.2 : ℝ) := by exact_mod_cast he_c
  have he_d_real : (e.1 e.2 : ℝ) = (d.1 e.2 : ℝ) := by exact_mod_cast he_d
  have hg0_k0 : 2 * g p₀ k₀ = 2 * (z_c k₀ : ℝ) - (s_c k₀ : ℝ) := by
    have h := hf p₀ hp0_c k₀
    rw [← hg0, ha_k0, hp0_eq, he_c_real] at h
    linarith only [h]
  have hg1_k0 : 2 * g p₁ k₀ = 2 * (z_c k₀ : ℝ) + (s_c k₀ : ℝ) := by
    have h := hf p₁ hp1_c k₀
    rw [← hg1, ha_k0, hp1_eq, if_pos rfl, he_c_real] at h
    linarith only [h]
  have hg0_k1 : 2 * g p₀ k₁ = 2 * (z_c k₁ : ℝ) +
      (s_c k₁ : ℝ) * (2 * ((e.1 (a_c k₁) : ℝ) - (c.1 (a_c k₁) : ℝ)) - 1) := by
    have h := hf p₀ hp0_c k₁
    rw [← hg0, hp0_eq] at h
    exact h
  have hdu0 : g p₁ k₀ - g p₀ k₀ = (s_c k₀ : ℝ) := by linarith only [hg0_k0, hg1_k0]
  have hdu1 : g p₁ k₁ - g p₀ k₁ = 0 := by
    have h := hf p₁ hp1_c k₁
    rw [← hg1, hp1_eq, if_neg ha_k1, add_zero] at h
    linarith only [hg0_k1, h]
  have h20 : (g p₂ k₀ - g p₀ k₀) ^ 2 + (g p₂ k₁ - g p₀ k₁) ^ 2 = 1 := by
    rw [← dist_sq_fin2_perm (g p₂) (g p₀) hk_ne, hiso p₂ hp2_d p₀ hp0_d,
      dist_sq_fin3_perm p₂ p₀ h_ied.symm hj_ne_d.symm hj_ne_e.symm]
    simp only [hp2_eq, hp0_eq, if_neg hj_ne_d.symm, if_neg hj_ne_e.symm, ite_true, add_zero,
      sub_self]
    linear_combination hε_sq
  have h21 : (g p₂ k₀ - g p₁ k₀) ^ 2 + (g p₂ k₁ - g p₁ k₁) ^ 2 = 2 := by
    rw [← dist_sq_fin2_perm (g p₂) (g p₁) hk_ne, hiso p₂ hp2_d p₁ hp1_d,
      dist_sq_fin3_perm p₂ p₁ h_ied.symm hj_ne_d.symm hj_ne_e.symm]
    simp only [hp2_eq, hp1_eq, if_neg h_ied.symm, if_neg hj_ne_d.symm,
      if_neg hj_ne_e.symm, if_neg hj_ne_e, ite_true, add_zero, sub_self]
    linear_combination hε_sq
  have hdv0 : g p₂ k₀ - g p₀ k₀ = 0 := by
    have h20' : (g p₂ k₀ - g p₀ k₀) ^ 2 + (g p₂ k₁ - g p₀ k₁) ^ 2 = (0 : ℝ) ^ 2 + 1 ^ 2 := by
      rw [h20]; norm_num
    have h21' : ((g p₂ k₀ - g p₀ k₀) - (s_c k₀ : ℝ)) ^ 2 + (g p₂ k₁ - g p₀ k₁) ^ 2 =
        (0 - 1 : ℝ) ^ 2 + 1 ^ 2 := by
      have e0 : g p₂ k₀ - g p₀ k₀ - (s_c k₀ : ℝ) = g p₂ k₀ - g p₁ k₀ := by linarith only [hdu0]
      have e1 : g p₂ k₁ - g p₀ k₁ = g p₂ k₁ - g p₁ k₁ := by linarith only [hdu1]
      rw [e0, e1, h21]; norm_num
    have h := coord_from_sq_diff hs0_sq (by norm_num : (1 : ℝ) ^ 2 = 1) h20' h21'
    simpa using h
  have hdv1_sq : (g p₂ k₁ - g p₀ k₁) ^ 2 = 1 := by
    rw [hdv0] at h20
    simpa using h20
  have hσ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ g p₂ k₁ - g p₀ k₁ = (σ : ℝ) := by
    rcases sq_eq_one_iff.mp hdv1_sq with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  obtain ⟨σ, hσ_pm, hdv1⟩ := hσ
  have hσ_sq : (σ : ℝ) ^ 2 = 1 := by
    rcases hσ_pm with h | h <;> simp [h]
  let M : ℤ := 2 * z_c k₁ + s_c k₁ * (2 * (e.1 (a_c k₁) - c.1 (a_c k₁)) - 1) + σ
  have hM_even : 2 * (M / 2) = M := by
    have hs1 := (ha_valid k₁).2
    rcases hs1 with h1 | h1 <;> rcases hσ_pm with h2 | h2 <;> simp only [M, h1, h2] <;> omega
  have hM_real : 2 * ((M / 2 : ℤ) : ℝ) = (M : ℝ) := by exact_mod_cast hM_even
  have hM_eq : (M : ℝ) = 2 * g p₀ k₁ + (σ : ℝ) := by
    dsimp [M]
    push_cast
    linarith only [hg0_k1]
  let z_d : Fin 2 → ℤ := fun k => if k = k₀ then z_c k₀ else M / 2
  let a_d : Fin 2 → Fin 3 := fun k => if k = k₀ then e.2 else j_perp
  let s_d : Fin 2 → ℤ := fun k => if k = k₀ then s_c k₀ else σ * ε_d
  refine ⟨z_d, a_d, s_d, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    by_cases hi : i = k₀ <;> by_cases hj : j = k₀
    · rw [hi, hj]
    · simp only [a_d, hi, hj, ↓reduceIte] at hij
      exact absurd hij.symm hj_ne_e
    · simp only [a_d, hi, hj, ↓reduceIte] at hij
      exact absurd hij hj_ne_e
    · have hiv : i.val ≠ k₀.val := fun h => hi (Fin.ext h)
      have hjv : j.val ≠ k₀.val := fun h => hj (Fin.ext h)
      exact Fin.ext (by omega)
  · intro k
    by_cases hk : k = k₀
    · simp only [a_d, s_d, hk, ↓reduceIte]
      exact ⟨h_ied, (ha_valid k₀).2⟩
    · simp only [a_d, s_d, hk, ↓reduceIte]
      refine ⟨hj_ne_d, ?_⟩
      rcases hσ_pm with h1 | h1 <;> rcases hε_pm with h2 | h2 <;> simp [h1, h2]
  · intro x hx
    have hx_n : x d.2.1 = (e.1 d.2.1 : ℝ) := by
      have h0 := hp0_d.2
      rw [hp0_eq] at h0
      linarith only [hx.2, h0]
    have hd0 : (g x k₀ - g p₀ k₀) ^ 2 + (g x k₁ - g p₀ k₁) ^ 2 =
        (x e.2 - (e.1 e.2 : ℝ)) ^ 2 + (x j_perp - (e.1 j_perp : ℝ)) ^ 2 := by
      rw [← dist_sq_fin2_perm (g x) (g p₀) hk_ne, hiso x hx p₀ hp0_d,
        dist_sq_fin3_perm x p₀ h_ied.symm hj_ne_d.symm hj_ne_e.symm]
      simp only [hp0_eq, hx_n, sub_self, zero_pow two_ne_zero, zero_add]
    have hd1 : (g x k₀ - g p₁ k₀) ^ 2 + (g x k₁ - g p₁ k₁) ^ 2 =
        (x e.2 - ((e.1 e.2 : ℝ) + 1)) ^ 2 + (x j_perp - (e.1 j_perp : ℝ)) ^ 2 := by
      rw [← dist_sq_fin2_perm (g x) (g p₁) hk_ne, hiso x hx p₁ hp1_d,
        dist_sq_fin3_perm x p₁ h_ied.symm hj_ne_d.symm hj_ne_e.symm]
      simp only [hp1_eq, hx_n, if_neg h_ied.symm, if_neg hj_ne_e, ite_true, add_zero, sub_self,
        zero_pow two_ne_zero, zero_add]
    have hd2 : (g x k₀ - g p₂ k₀) ^ 2 + (g x k₁ - g p₂ k₁) ^ 2 =
        (x e.2 - (e.1 e.2 : ℝ)) ^ 2 + (x j_perp - ((e.1 j_perp : ℝ) + (ε_d : ℝ))) ^ 2 := by
      rw [← dist_sq_fin2_perm (g x) (g p₂) hk_ne, hiso x hx p₂ hp2_d,
        dist_sq_fin3_perm x p₂ h_ied.symm hj_ne_d.symm hj_ne_e.symm]
      simp only [hp2_eq, hx_n, if_neg hj_ne_d.symm, if_neg hj_ne_e.symm, ite_true, add_zero,
        sub_self, zero_pow two_ne_zero, zero_add]
    have hu0 : g x k₀ - g p₀ k₀ = (s_c k₀ : ℝ) * (x e.2 - (e.1 e.2 : ℝ)) := by
      have hd1' : ((g x k₀ - g p₀ k₀) - (s_c k₀ : ℝ)) ^ 2 + (g x k₁ - g p₀ k₁) ^ 2 =
          ((x e.2 - (e.1 e.2 : ℝ)) - 1) ^ 2 + (x j_perp - (e.1 j_perp : ℝ)) ^ 2 := by
        have e0 : g x k₀ - g p₀ k₀ - (s_c k₀ : ℝ) = g x k₀ - g p₁ k₀ := by linarith only [hdu0]
        have e1 : g x k₁ - g p₀ k₁ = g x k₁ - g p₁ k₁ := by linarith only [hdu1]
        have e2 : x e.2 - (e.1 e.2 : ℝ) - 1 = x e.2 - ((e.1 e.2 : ℝ) + 1) := by ring
        rw [e0, e1, e2]
        exact hd1
      have h := coord_from_sq_diff hs0_sq (by norm_num : (1 : ℝ) ^ 2 = 1) hd0 hd1'
      simpa using h
    have hu1 : g x k₁ - g p₀ k₁ = (σ : ℝ) * (ε_d : ℝ) * (x j_perp - (e.1 j_perp : ℝ)) := by
      have hd0' : (g x k₁ - g p₀ k₁) ^ 2 + (g x k₀ - g p₀ k₀) ^ 2 =
          (x j_perp - (e.1 j_perp : ℝ)) ^ 2 + (x e.2 - (e.1 e.2 : ℝ)) ^ 2 := by
        rw [add_comm, hd0, add_comm]
      have hd2' : ((g x k₁ - g p₀ k₁) - (σ : ℝ)) ^ 2 + (g x k₀ - g p₀ k₀) ^ 2 =
          ((x j_perp - (e.1 j_perp : ℝ)) - (ε_d : ℝ)) ^ 2 + (x e.2 - (e.1 e.2 : ℝ)) ^ 2 := by
        have e0 : g x k₁ - g p₀ k₁ - (σ : ℝ) = g x k₁ - g p₂ k₁ := by linarith only [hdv1]
        have e1 : g x k₀ - g p₀ k₀ = g x k₀ - g p₂ k₀ := by linarith only [hdv0]
        have e2 : x j_perp - (e.1 j_perp : ℝ) - (ε_d : ℝ) =
            x j_perp - ((e.1 j_perp : ℝ) + (ε_d : ℝ)) := by ring
        rw [e0, e1, e2, add_comm, hd2, add_comm]
      exact coord_from_sq_diff hσ_sq hε_sq hd0' hd2'
    intro k
    by_cases hk : k = k₀
    · subst hk
      simp only [z_d, a_d, s_d, ↓reduceIte]
      rw [he_d_real] at hu0
      linear_combination 2 * hu0 + hg0_k0
    · have hk1 : k = k₁ := by
        have hkv : k.val ≠ k₀.val := fun h => hk (Fin.ext h)
        have hk1v : k₁.val ≠ k₀.val := fun h => hk_ne.symm (Fin.ext h)
        exact Fin.ext (by omega)
      subst hk1
      simp only [z_d, a_d, s_d, hk, ↓reduceIte]
      push_cast
      linear_combination 2 * hu1 - hM_real - hM_eq - (σ : ℝ) * (ε_d : ℝ) * hε_rel + (σ : ℝ) * hε_sq
