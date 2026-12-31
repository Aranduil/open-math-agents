import OMAStatements.S_mo_448472_c2

open OMA.S_mo_448472_c2 Matrix Submodule
open scoped RealInnerProductSpace

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Nor {n : ℕ} (S : Set (E n)) (u : E n) : Prop := u ∈ span ℝ S ∧ ∀ x ∈ S, ⟪u, x⟫ = 1
private abbrev V (n : ℕ) : Set (E n) := {x | ∀ j, x j = 1 ∨ x j = -1}
private abbrev vals (n : ℕ) : Set ℝ := {r | ∃ m : Matrix (Fin n) (Fin n) ℝ, IsSignMatrix m ∧ m.det ≠ 0 ∧
    r = 1 / ‖(WithLp.toLp 2 (m⁻¹ *ᵥ fun _ => (1 : ℝ)) : E n)‖}

private lemma exists_nor {n : ℕ} {S : Set (E n)} (hS : S.Nonempty) (h0 : (0 : E n) ∉ affineSpan ℝ S) :
    ∃ u, Nor S u ∧ u ≠ 0 ∧ Metric.infDist 0 (affineSpan ℝ S : Set (E n)) = 1 / ‖u‖ := by
  obtain ⟨p, hp, hd⟩ := (AffineSubspace.closed_of_finiteDimensional (affineSpan ℝ S)).exists_infDist_eq_dist
    ((affineSpan_nonempty ℝ).2 hS) 0
  rw [dist_zero_left] at hd
  have hp0 : p ≠ 0 := fun h => h0 (h ▸ hp)
  have horth : ∀ x ∈ affineSpan ℝ S, ⟪p, x - p⟫ = 0 := fun x hx => by
    have key : ∀ t : ℝ, 0 ≤ ‖x - p‖ ^ 2 * (t * t) + 2 * ⟪p, x - p⟫ * t + 0 := fun t => by
      have h1 : t • (x - p) + p ∈ affineSpan ℝ S := by
        simpa [AffineMap.lineMap_apply] using AffineMap.lineMap_mem t hp hx
      have h2 : ‖p‖ ≤ ‖t • (x - p) + p‖ := by
        rw [← hd, ← dist_zero_left]; exact Metric.infDist_le_dist_of_mem h1
      have h3 : ‖p‖ ^ 2 ≤ ‖t • (x - p) + p‖ ^ 2 := by gcongr
      rw [norm_add_sq_real, norm_smul, inner_smul_left, real_inner_comm, mul_pow] at h3
      simp only [Real.norm_eq_abs, sq_abs, conj_trivial] at h3; nlinarith
    have := discrim_le_zero key; unfold discrim at this; nlinarith [sq_nonneg ⟪p, x - p⟫]
  have hps : p ∈ span ℝ S := by simpa using affineSpan_le_toAffineSubspace_span (k := ℝ) (s := S) hp
  refine ⟨(‖p‖ ^ 2)⁻¹ • p, ⟨smul_mem _ _ hps, fun x hx => ?_⟩, smul_ne_zero (by positivity) hp0, ?_⟩
  · have h1 := horth x (subset_affineSpan ℝ S hx)
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at h1
    rw [inner_smul_left, show ⟪p, x⟫ = ‖p‖ ^ 2 by linarith]; simp only [conj_trivial]; field_simp
  · rw [hd, norm_smul, norm_inv, norm_pow, norm_norm]; field_simp

private lemma step {n : ℕ} {S : Set (E n)} {u : E n} (hu : Nor S u) (hV : S ⊆ V n) (ht : span ℝ S ≠ ⊤) :
    ∃ S' u', S'.Nonempty ∧ S' ⊆ V n ∧ Nor S' u' ∧ ‖u‖ < ‖u'‖ ∧ span ℝ S < span ℝ S' := by
  have hsp : span ℝ (V n) = ⊤ := by
    rw [eq_top_iff, ← (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq, span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : (WithLp.toLp 2 (fun _ => (1 : ℝ)) : E n) ∈ V n := fun _ => .inl rfl
    have h2 : (WithLp.toLp 2 (fun j => if j = i then (1 : ℝ) else -1) : E n) ∈ V n := fun j => by
      by_cases h : j = i <;> simp [h]
    have h4 : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i = (1 / 2 : ℝ) •
        ((WithLp.toLp 2 (fun _ => (1 : ℝ)) : E n) + WithLp.toLp 2 (fun j => if j = i then (1 : ℝ) else -1)) := by
      ext j; by_cases h : j = i
      · simp [h]; norm_num
      · simp [h]
    rw [h4]; exact smul_mem _ _ (add_mem (subset_span h1) (subset_span h2))
  have h1 : ∃ v ∈ V n, v ∉ span ℝ S := by by_contra! h; exact ht (top_le_iff.1 (hsp ▸ span_le.2 h))
  obtain ⟨v, hv, hvs, huv⟩ : ∃ v ∈ V n, v ∉ span ℝ S ∧ ⟪u, v⟫ ≠ 1 := by
    obtain ⟨v, hv, hvs⟩ := h1
    by_cases h : ⟪u, v⟫ = 1
    · refine ⟨-v, fun j => by rcases hv j with hj | hj <;> simp [hj],
        fun h' => hvs (by simpa using neg_mem h'), by rw [inner_neg_right, h]; norm_num⟩
    · exact ⟨v, hv, hvs, h⟩
  obtain ⟨a, ha, w, hw, hvw⟩ := (span ℝ S).exists_add_mem_mem_orthogonal v
  have hw' : ∀ x ∈ span ℝ S, ⟪w, x⟫ = 0 := fun x hx => by
    rw [real_inner_comm]; exact (mem_orthogonal _ _).1 hw x hx
  have hw0 : w ≠ 0 := fun h => hvs (by rw [hvw, h, add_zero]; exact ha)
  have hwv : ⟪w, v⟫ = ‖w‖ ^ 2 := by
    rw [hvw, inner_add_right, hw' a ha, real_inner_self_eq_norm_sq, zero_add]
  have hle : span ℝ S ≤ span ℝ (insert v S) := span_mono (Set.subset_insert _ _)
  have hvm : v ∈ span ℝ (insert v S) := subset_span (Set.mem_insert _ _)
  have hwm : w ∈ span ℝ (insert v S) := by
    rw [show w = v - a by rw [hvw]; abel]; exact sub_mem hvm (hle ha)
  set t : ℝ := (1 - ⟪u, v⟫) / ‖w‖ ^ 2 with htdef
  have ht0 : t ≠ 0 := div_ne_zero (sub_ne_zero.2 (Ne.symm huv)) (by positivity)
  refine ⟨insert v S, u + t • w, Set.insert_nonempty _ _, Set.insert_subset hv hV,
    ⟨add_mem (hle hu.1) (smul_mem _ _ hwm), fun x hx => ?_⟩, ?_,
    lt_of_le_of_ne hle fun h => hvs (h ▸ hvm)⟩
  · rw [inner_add_left, inner_smul_left]; simp only [conj_trivial]
    rcases hx with rfl | hx
    · rw [hwv, htdef]; field_simp; ring
    · rw [hu.2 x hx, hw' x (subset_span hx)]; simp
  · have h3 : ‖u + t • w‖ ^ 2 = ‖u‖ ^ 2 + t ^ 2 * ‖w‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, real_inner_comm, hw' u hu.1, norm_smul, mul_pow]; simp
    have : 0 < t ^ 2 * ‖w‖ ^ 2 := by positivity
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

private lemma extend {n : ℕ} : ∀ (c : ℕ) (S : Set (E n)) (u : E n), S.Nonempty → S ⊆ V n → Nor S u →
    n ≤ Module.finrank ℝ (span ℝ S) + c →
    ∃ S' u', S'.Nonempty ∧ S' ⊆ V n ∧ Nor S' u' ∧ span ℝ S' = ⊤ ∧ ‖u‖ ≤ ‖u'‖
  | 0, S, u, hS, hV, hu, hc => ⟨S, u, hS, hV, hu, eq_top_of_finrank_eq (by
      have := finrank_le (span ℝ S); simp only [finrank_euclideanSpace, Fintype.card_fin] at this ⊢; omega), le_rfl⟩
  | c + 1, S, u, hS, hV, hu, hc => by
    by_cases ht : span ℝ S = ⊤
    · exact ⟨S, u, hS, hV, hu, ht, le_rfl⟩
    · obtain ⟨S1, u1, h1, h2, h3, h4, h5⟩ := step hu hV ht
      have := finrank_lt_finrank_of_lt h5
      obtain ⟨S2, u2, a1, a2, a3, a4, a5⟩ := extend c S1 u1 h1 h2 h3 (by omega)
      exact ⟨S2, u2, a1, a2, a3, a4, h4.le.trans a5⟩

theorem OMA.solution : type_of% @OMA.S_mo_448472_c2.main := by
  intro n hn
  have irow : ∀ {k} (m : Matrix (Fin k) (Fin n) ℝ) (u : E n) (i : Fin k),
      ⟪u, rowPoint m i⟫ = (m *ᵥ u.ofLp) i := fun _ _ _ => by simp [rowPoint, PiLp.inner_apply, mulVec, dotProduct]
  have mvals : ∀ {S : Set (E n)} {u : E n}, S ⊆ V n → Nor S u → span ℝ S = ⊤ → 1 / ‖u‖ ∈ vals n := by
    intro S u hV hu ht
    obtain ⟨b, hbS, hbs, hbl⟩ := exists_linearIndependent ℝ S
    let e : Fin n ≃ b := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis).indexEquiv
      (Module.Basis.mk hbl (by rw [Subtype.range_coe, hbs, ht]))
    let m : Matrix (Fin n) (Fin n) ℝ := fun i j => (e i : E n) j
    have hli' : LinearIndependent ℝ m.row :=
      (hbl.comp e e.injective).map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap (LinearEquiv.ker _)
    have hdet : IsUnit m.det := (isUnit_iff_isUnit_det m).1 (linearIndependent_rows_iff_isUnit.1 hli')
    have hmu : m *ᵥ u.ofLp = fun _ => (1 : ℝ) := by ext i; rw [← irow]; exact hu.2 _ (hbS (e i).2)
    exact ⟨m, fun i j => hV (hbS (e i).2) j, hdet.ne_zero, by
      rw [← hmu, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]⟩
  have vfin : (vals n).Finite := by
    have h : {m : Matrix (Fin n) (Fin n) ℝ | IsSignMatrix m}.Finite :=
      (Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.toFinite ({1, -1} : Set ℝ)).subset
        fun m hm i _ j _ => by simpa using hm i j
    exact (h.image fun m => 1 / ‖(WithLp.toLp 2 (m⁻¹ *ᵥ fun _ => (1 : ℝ)) : E n)‖).subset
      fun _ ⟨m, hm, _, hr⟩ => ⟨m, hm, hr.symm⟩
  have d_le : ∀ {S : Set (E n)} {u : E n}, S.Nonempty → S ⊆ V n → Nor S u → u ≠ 0 → d n ≤ 1 / ‖u‖ := by
    intro S u hS hV hu hu0
    obtain ⟨_, _, -, h2, h3, h4, h5⟩ := extend n S u hS hV hu (by omega)
    have : 0 < ‖u‖ := norm_pos_iff.2 hu0
    exact (csInf_le vfin.bddBelow (mvals h2 h3 h4)).trans (by gcongr)
  refine ⟨?_, fun k hk hkn m hm h0 => ?_⟩
  · have hne : (vals n).Nonempty := by
      let x : E n := WithLp.toLp 2 (fun _ => (1 : ℝ))
      have hx : ({x} : Set (E n)) ⊆ V n := fun _ h j => h ▸ .inl rfl
      have hx0 : (0 : E n) ∉ affineSpan ℝ ({x} : Set (E n)) := fun h => by
        rw [AffineSubspace.mem_affineSpan_singleton] at h
        have := congrArg (fun y : E n => y ⟨0, hn⟩) h; simp [x] at this
      obtain ⟨u, hu, -, -⟩ := exists_nor (Set.singleton_nonempty x) hx0
      obtain ⟨_, _, -, h2, h3, h4, -⟩ := extend n _ u (Set.singleton_nonempty x) hx hu (by omega)
      exact ⟨_, mvals h2 h3 h4⟩
    obtain ⟨m, hm, hdet, hr⟩ := hne.csInf_mem vfin
    have hun : IsUnit m.det := isUnit_iff_ne_zero.2 hdet
    set u : E n := WithLp.toLp 2 (m⁻¹ *ᵥ fun _ => (1 : ℝ)) with hudef
    have hli : LinearIndependent ℝ (rowPoint m) :=
      (linearIndependent_rows_iff_isUnit.2 ((isUnit_iff_isUnit_det m).2 hun)).map'
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
    have ht : span ℝ (Set.range (rowPoint m)) = ⊤ := hli.span_eq_top_of_card_eq_finrank' (by simp)
    have hu : Nor (Set.range (rowPoint m)) u := ⟨by rw [ht]; trivial, by
      rintro _ ⟨i, rfl⟩; rw [irow, hudef]; simp [mulVec_mulVec, mul_nonsing_inv _ hun]⟩
    have h0 : (0 : E n) ∉ affineSpan ℝ (Set.range (rowPoint m)) := fun h => by
      have := affineSpan_induction (p := fun y => ⟪u, y⟫ = 1) h hu.2 fun c a b e ha hb he => by
        simp only [vsub_eq_sub, vadd_eq_add, inner_add_right, inner_smul_right, inner_sub_right, ha, hb, he]; ring
      simp at this
    have hS : (Set.range (rowPoint m)).Nonempty := ⟨_, ⟨⟨0, hn⟩, rfl⟩⟩
    obtain ⟨v, hv, -, hd⟩ := exists_nor hS h0
    have huv : v = u := sub_eq_zero.1 <| inner_self_eq_zero.1 <| by
      have h1 : ∀ x ∈ span ℝ (Set.range (rowPoint m)), ⟪v - u, x⟫ = 0 := fun x hx => by
        induction hx using span_induction with
        | mem x hx => rw [inner_sub_left, hv.2 x hx, hu.2 x hx, sub_self]
        | zero => simp
        | add _ _ _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
        | smul _ _ _ hx => rw [inner_smul_right, hx, mul_zero]
      exact h1 (v - u) (sub_mem hv.1 hu.1)
    exact ⟨m, hm, h0, hd.trans (huv ▸ hr.symm)⟩
  · have hS : (Set.range (rowPoint m)).Nonempty := ⟨_, ⟨⟨0, hk⟩, rfl⟩⟩
    have rV : Set.range (rowPoint m) ⊆ V n := by rintro _ ⟨i, rfl⟩ j; exact hm i j
    obtain ⟨u, hu, hu0, hd⟩ := exists_nor hS h0
    rw [show rowDist m = 1 / ‖u‖ from hd]
    refine ⟨d_le hS rV hu hu0, fun heq => ?_⟩
    have ht : span ℝ (Set.range (rowPoint m)) = ⊤ := by
      by_contra ht
      obtain ⟨S', u', h1, h2, h3, h4, -⟩ := step hu rV ht
      have hp : 0 < ‖u‖ := norm_pos_iff.2 hu0
      have h5 := d_le h1 h2 h3 (norm_pos_iff.1 (hp.trans h4))
      have h6 : 1 / ‖u'‖ < 1 / ‖u‖ := one_div_lt_one_div_of_lt hp h4; linarith
    have hc : n ≤ k := by
      have := finrank_range_le_card (R := ℝ) (rowPoint m); rw [Set.finrank, ht, finrank_top] at this; simpa using this
    have hkn' : k = n := le_antisymm hkn hc
    exact ⟨hkn', linearIndependent_of_top_le_span_of_card_eq_finrank ht.ge (by simp [hkn'])⟩
