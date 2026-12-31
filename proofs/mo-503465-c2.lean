import OMAStatements.S_mo_503465_c2

namespace OMA.P_mo_503465_c2

open Matrix

/-- The arithmetic core. -/
lemma nat_core (a n m : ℤ) (ha : 1 ≤ a) (hn : a < n) (hm : n * a + 1 ≤ m)
    (h : IsSquare ((n * m + 2 * n - 4 * a) ^ 2 + 16 * a * (n - a))) : False := by
  obtain ⟨N, h⟩ := h
  rw [← abs_mul_abs_self, ← sq] at h
  have hX : n * (n * a + 1) + 2 * n - 4 * a ≤ n * m + 2 * n - 4 * a := by
    nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ n by omega)]
  generalize n * m + 2 * n - 4 * a = X at h hX
  have hab : 0 < a * (n - a) := mul_pos (by omega) (by omega)
  have key : 4 * a * (n - a) < X + 1 := by
    nlinarith [mul_nonneg (show 0 ≤ a by omega) (sq_nonneg (n - 2)), sq_nonneg (a - 1)]
  have h1 := (abs_lt_of_sq_lt_sq' (show X ^ 2 < |N| ^ 2 by linarith) (abs_nonneg N)).2
  have h2 := (abs_lt_of_sq_lt_sq' (show |N| ^ 2 < (X + 2) ^ 2 by nlinarith) (by linarith)).2
  have : 2 * X + 1 = 2 * (8 * a * (n - a)) := by
    rw [show |N| = X + 1 by omega] at h
    linear_combination -h
  omega

section
variable {G : Type} [Group G] [Fintype G] {n : ℕ} (R : G →* Matrix (Fin n) (Fin n) ℂ)

lemma sum_fix {K M : Type*} [Group K] [Fintype K] [Semiring M] (φ : K →* M) (x : K) :
    φ x * ∑ g, φ g = ∑ g, φ g ∧ (∑ g, φ g) * φ x = ∑ g, φ g := by
  rw [Finset.mul_sum, Finset.sum_mul]
  exact ⟨Fintype.sum_equiv (Equiv.mulLeft x) _ _ (by simp),
    Fintype.sum_equiv (Equiv.mulRight x) _ _ (by simp)⟩

lemma schur_avg (hS : ∀ M : Matrix (Fin n) (Fin n) ℂ, (∀ g, R g * M = M * R g) → ∃ c : ℂ, M = c • 1)
    (hn : 0 < n) (B : Matrix (Fin n) (Fin n) ℂ) :
    ∑ g, R g * B * R g⁻¹ = ((Fintype.card G : ℂ) / n * B.trace) • 1 := by
  obtain ⟨c, hc⟩ := hS (∑ g, R g * B * R g⁻¹) fun x => by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun g => ?_
    simp [Matrix.mul_assoc, ← map_mul R x⁻¹]
  have ht := congrArg Matrix.trace hc
  have h1 : ∀ g, (R g * B * R g⁻¹).trace = B.trace := fun g => by
    rw [Matrix.trace_mul_cycle, ← map_mul]; simp
  simp [Matrix.trace_sum, h1] at ht
  rw [hc]; congr 1
  field_simp [hn.ne']
  linear_combination -ht

lemma core (hS : ∀ M : Matrix (Fin n) (Fin n) ℂ, (∀ g, R g * M = M * R g) → ∃ c : ℂ, M = c • 1)
    (hn : 0 < n) (H : Subgroup G) (S : Finset G) (hSm : ∀ g, g ∈ S ↔ g ∉ H)
    (hA : ∀ c : ℂ, ∑ g ∈ S, R g ≠ c • 1) :
    ∃ μ : ℝ, Irrational μ ∧ ∃ X : Matrix (Fin n) (Fin n) ℂ, X ≠ 0 ∧
      (∑ g ∈ S, R g) * X + X * (∑ g ∈ S, R g) + ∑ g ∈ S, R g * X * R g⁻¹ = (μ : ℂ) • X := by
  classical
  have h0 : ∑ g, R g = 0 := by
    obtain ⟨c, hc⟩ := hS _ fun x => (sum_fix R x).1.trans (sum_fix R x).2.symm
    by_cases hc0 : c = 0
    · simp [hc, hc0]
    have h1 : ∀ x, R x = 1 := fun x => smul_right_injective _ hc0 (by simpa [hc] using (sum_fix R x).1)
    exact (hA S.card (by simp [h1, Nat.cast_smul_eq_nsmul])).elim
  have split (f : G → Matrix (Fin n) (Fin n) ℂ) : ∑ g ∈ S, f g = ∑ g, f g - ∑ g : H, f g := by
    rw [Finset.sum_subtype S hSm, eq_sub_iff_add_eq', Fintype.sum_subtype_add_sum_subtype (· ∈ H)]
  obtain ⟨h, hh⟩ : ∃ h, h = Fintype.card H := ⟨_, rfl⟩
  have hh0 : h ≠ 0 := hh ▸ Fintype.card_ne_zero
  obtain ⟨P, hP⟩ : ∃ P, P = (h : ℂ)⁻¹ • ∑ g : H, R g := ⟨_, rfl⟩
  have hAP : ∑ g ∈ S, R g = -(h : ℂ) • P := by
    rw [split, h0, hP]; simp [hh0]
  have hlP : ∀ x ∈ H, R x * P = P ∧ P * R x = P := fun x hx => by
    have e := sum_fix (R.comp H.subtype) ⟨x, hx⟩
    rw [hP, mul_smul_comm, smul_mul_assoc]
    exact ⟨congrArg _ e.1, congrArg _ e.2⟩
  have hPP : P * P = P := by
    nth_rw 1 [hP]
    simp [Finset.sum_mul, hlP, ← hh, ← Nat.cast_smul_eq_nsmul ℂ, hh0]
  obtain ⟨a, ha⟩ : ∃ a, a = Module.finrank ℂ (LinearMap.range (Matrix.toLin' P)) := ⟨_, rfl⟩
  have htr : P.trace = a := by
    rw [ha, ← (LinearMap.IsIdempotentElem.isProj_range (Matrix.toLin' P)
      (IsIdempotentElem.map hPP Matrix.toLinAlgEquiv')).trace, Matrix.trace_toLin'_eq]
  have hPne : ∀ c : ℂ, P ≠ c • 1 := fun c hc => hA (-h * c) (by rw [hAP, hc, smul_smul])
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h1 => hPne 0 <| by
    rw [ha, Submodule.finrank_eq_zero, LinearMap.range_eq_bot, LinearEquiv.map_eq_zero_iff] at h1
    rw [h1, zero_smul]
  have han : a < n := lt_of_le_of_ne
    (by simpa [ha] using Submodule.finrank_le (LinearMap.range (Matrix.toLin' P))) fun h1 => hPne 1 <| by
    rw [one_smul]
    exact (IsIdempotentElem.iff_eq_one_of_isUnit (Matrix.mulVec_surjective_iff_isUnit.1 <|
      LinearMap.range_eq_top.1 <| Submodule.eq_top_of_finrank_eq <| by
        rw [← ha, h1, Module.finrank_fin_fun])).1 hPP
  have hbd : n * a + 1 ≤ H.index := by
    let X : (Fin n → LinearMap.range (Matrix.toLin' P)) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
      { toFun := fun w => Matrix.of fun i j => (w j : Fin n → ℂ) i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let F := LinearMap.pi fun q : G ⧸ H =>
      (Matrix.traceLinearMap (Fin n) ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (R q.out) ∘ₗ X).coprod .id
    have hinj : Function.Injective F := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro p hp
      have h1 : ∀ g, (R g * X p.1).trace + p.2 = 0 := fun g => by
        obtain ⟨x, hx⟩ := QuotientGroup.mk_out_eq_mul H g
        have e : R x * X p.1 = X p.1 := by
          ext i j
          obtain ⟨v, hv⟩ := (p.1 j).2
          have : R x *ᵥ (p.1 j : Fin n → ℂ) = p.1 j := by
            rw [← hv, Matrix.toLin'_apply, Matrix.mulVec_mulVec, (hlP x x.2).1]
          exact congrFun this i
        simpa [F, hx, Matrix.mul_assoc, e] using congrFun hp g
      have h2 : p.2 = 0 := by
        simpa [Finset.sum_add_distrib, ← Matrix.trace_sum, ← Finset.sum_mul, h0] using Fintype.sum_eq_zero _ h1
      refine Prod.ext ?_ h2
      have h3 : X p.1 = 0 := by
        ext i j
        have e : ∀ (M N : Matrix (Fin n) (Fin n) ℂ) (k : Fin n), (M * Matrix.single k i (1 : ℂ) * N) k j = M k k * N i j := by
          intros; simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
        have h4 := Fintype.sum_congr _ _ fun k => congrFun₂ (schur_avg R hS hn (X p.1 * Matrix.single k i 1)) k j
        simp only [Matrix.sum_apply, ← Matrix.mul_assoc _ (X p.1), e] at h4
        rw [Finset.sum_comm] at h4
        have h5 : ∀ g, ∑ k, (R g * X p.1) k k = 0 := fun g =>
          show (R g * X p.1).trace = 0 by simpa [h2] using h1 g
        simpa [← Finset.sum_mul, h5, Matrix.trace_mul_single, Matrix.one_apply, hn.ne'] using h4
      ext j k
      exact congrFun₂ h3 k j
    simpa [Module.finrank_prod, Module.finrank_pi_fintype, Subgroup.index, Nat.card_eq_fintype_card, ← ha]
      using LinearMap.finrank_le_finrank_of_injective hinj
  have hdisc : (0 : ℝ) ≤ discrim (1 : ℝ) (4 - H.index) (3 - 3 * H.index + 2 * H.index * (a / n)) := by
    unfold discrim
    nlinarith [sq_nonneg ((H.index : ℝ) - 2), mul_nonneg (H.index.cast_nonneg (α := ℝ))
      (sub_nonneg.2 (div_le_one_of_le₀ (show (a : ℝ) ≤ n by exact_mod_cast han.le) n.cast_nonneg))]
  obtain ⟨μ, hμ⟩ := exists_quadratic_eq_zero one_ne_zero ⟨_, (Real.mul_self_sqrt hdisc).symm⟩
  let X : Matrix (Fin n) (Fin n) ℂ := ((μ : ℂ) + 3) • 1 - (2 : ℂ) • P
  have hXH (x : H) : R x * X * R (x : G)⁻¹ = X := by
    simp [X, mul_sub, sub_mul, ← map_mul, hlP]
  refine ⟨h * μ, Irrational.natCast_mul ?_ hh0, X, ?_, ?_⟩
  · rintro ⟨q, rfl⟩
    refine nat_core a n H.index (by exact_mod_cast ha1) (by exact_mod_cast han) (by exact_mod_cast hbd)
      (Rat.isSquare_intCast_iff.1 ⟨n * (2 * q + 4 - H.index), Rat.cast_injective (α := ℝ) ?_⟩)
    push_cast
    linear_combination (norm := (field_simp [hn.ne']; ring)) -4 * (n : ℝ) ^ 2 * hμ
  · intro hz
    exact hPne _ (((eq_inv_smul_iff₀ two_ne_zero).2 (sub_eq_zero.1 hz).symm).trans (smul_smul _ _ _))
  · have hG : Fintype.card G = h * H.index := by
      simp [hh, ← Nat.card_eq_fintype_card, Subgroup.card_mul_index]
    rw [hAP]
    simp [split, schur_avg R hS hn, hXH, ← hh, hG, -nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ]
    simp [X, htr, mul_sub, sub_mul, hPP]
    match_scalars
    · ring
    · have e := congrArg Complex.ofReal hμ
      push_cast at e
      linear_combination (norm := (field_simp [hn.ne']; ring)) -(h : ℂ) * e

end

end OMA.P_mo_503465_c2

open Matrix OMA.S_mo_503465_c2 OMA.P_mo_503465_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_503465_c2.main := by
  classical
  intro G _ _ H n ρ _ hn hirr hA
  have hinv : sumOutside H (dual ρ) = (sumOutside H (fun g => (ρ g : Matrix (Fin n) (Fin n) ℂ)))ᵀ := by
    rw [sumOutside, sumOutside, Matrix.transpose_sum]
    exact Finset.sum_equiv (Equiv.inv G) (by simp) (by simp [dual])
  refine (fun first => ⟨first, fun hs => by rwa [hinv, hs.eq] at first⟩) ?_
  obtain ⟨μ, hμ, X, hX, h⟩ := core ((Matrix.unitaryGroup (Fin n) ℂ).subtype.comp ρ) (fun M hM => by
    obtain ⟨c, hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := toRep ρ)).2 ⟨Matrix.toLin' M, fun g => (Matrix.toLin'_mul ..).symm.trans <|
        (congrArg _ (hM g).symm).trans <| Matrix.toLin'_mul ..⟩
    refine ⟨c, Matrix.toLin'.injective ?_⟩
    rw [map_smul, Matrix.toLin'_one]
    exact (congrArg (fun f => f.toLinearMap) hc).symm) (by omega) H _ (fun _ => by simp) hA
  refine ⟨μ, hμ, Module.End.hasEigenvalue_of_hasEigenvector (x := vec Xᵀ)
    ⟨Module.End.mem_eigenspace_iff.2 ?_, by simpa using hX⟩⟩
  rw [Matrix.toLin'_apply, ← vec_smul, ← transpose_smul, ← h, hinv]
  simp [total, sumOutside, dual, Matrix.add_mulVec, Matrix.sum_mulVec, kronecker_mulVec_vec, transpose_sum,
    vec_sum, Matrix.mul_assoc]
