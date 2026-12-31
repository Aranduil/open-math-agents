import OMAStatements.S_mo_356257_c2
import Mathlib

open MeasureTheory

namespace S1W
open MeasureTheory

theorem nullFin (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ), p ≠ 0 →
      Measure.pi (fun _ : Fin n => μ) {x | MvPolynomial.eval x p = 0} = 0 := by
  intro n
  induction n with
  | zero =>
    intro p hp
    have : {x : Fin 0 → ℝ | MvPolynomial.eval x p = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      apply hp
      rw [MvPolynomial.eq_C_of_isEmpty p] at h ⊢
      simp only [MvPolynomial.eval_C] at h
      rw [h, map_zero]
    rw [this, measure_empty]
  | succ n ih =>
    intro p hp
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    set q := MvPolynomial.finSuccEquiv ℝ n p with hq
    have hq0 : q ≠ 0 := by
      intro h; apply hp
      exact (MvPolynomial.finSuccEquiv ℝ n).injective (by rw [← hq, h, map_zero])
    set S : Set (ℝ × (Fin n → ℝ)) :=
      {z | Polynomial.eval z.1 (Polynomial.map (MvPolynomial.eval z.2) q) = 0} with hS
    have hpre : {x : Fin (n + 1) → ℝ | MvPolynomial.eval x p = 0} =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) ⁻¹' S := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hS]
      have hx : x = Fin.cons (x 0) (fun j => x j.succ) := by
        ext j; refine Fin.cases ?_ ?_ j <;> simp
      conv_lhs => rw [hx]
      rw [MvPolynomial.eval_eq_eval_mv_eval']
      rfl
    rw [hpre, hmp.measure_preimage_equiv]
    have hSm : MeasurableSet S := by
      have hc : Continuous fun z : ℝ × (Fin n → ℝ) =>
          Polynomial.eval z.1 (Polynomial.map (MvPolynomial.eval z.2) q) := by
        have : (fun z : ℝ × (Fin n → ℝ) =>
            Polynomial.eval z.1 (Polynomial.map (MvPolynomial.eval z.2) q)) =
            fun z => ∑ i ∈ Finset.range (q.natDegree + 1),
              MvPolynomial.eval z.2 (q.coeff i) * z.1 ^ i := by
          ext z
          rw [Polynomial.eval_eq_sum_range' (n := q.natDegree + 1)]
          · simp [Polynomial.coeff_map]
          · exact lt_of_le_of_lt (Polynomial.natDegree_map_le) (Nat.lt_succ_self _)
        rw [this]
        refine continuous_finsetSum _ (fun i _ => ?_)
        exact ((MvPolynomial.continuous_eval _).comp continuous_snd).mul
          (continuous_fst.pow _)
      exact (isClosed_eq hc continuous_const).measurableSet
    rw [Measure.prod_apply_symm hSm]
    have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
    have hae : ∀ᵐ s ∂(Measure.pi fun _ : Fin n => μ), MvPolynomial.eval s q.leadingCoeff ≠ 0 := by
      rw [ae_iff]
      simpa using ih _ hlc
    rw [lintegral_eq_zero_iff']
    · filter_upwards [hae] with s hs
      have hne : Polynomial.map (MvPolynomial.eval s) q ≠ 0 := by
        intro h
        apply hs
        have := congrArg (fun r => Polynomial.coeff r q.natDegree) h
        simpa [Polynomial.coeff_map] using this
      have hfin : ((fun x => (x, s)) ⁻¹' S).Finite := by
        apply (Polynomial.finite_setOfPred_isRoot hne).subset
        intro x hx
        simpa [hS] using hx
      simpa using hfin.measure_zero μ
    · exact (measurable_measure_prodMk_right hSm).aemeasurable


theorem nullFintype (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {ι : Type} [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι ℝ) (hp : p ≠ 0) :
    Measure.pi (fun _ : ι => μ) {x | MvPolynomial.eval x p = 0} = 0 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft (fun _ : ι => μ) e
  rw [← hmp.measure_preimage_equiv]
  have : (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e) ⁻¹' {x | MvPolynomial.eval x p = 0} =
      {y | MvPolynomial.eval y (MvPolynomial.rename e.symm p) = 0} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, MvPolynomial.eval_rename]
    have hy : (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e) y = y ∘ e.symm := by
      funext i
      obtain ⟨j, rfl⟩ := e.surjective i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    rw [hy]
  rw [this]
  apply nullFin μ
  intro h
  apply hp
  exact MvPolynomial.rename_injective _ e.symm.injective (by rw [h, map_zero])


def maskedW {n m : ℕ} (Z : Finset (Fin n × Fin m)) (a : Fin n × Fin m → ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  fun i j => if (i, j) ∈ Z then 0 else a (i, j)

theorem bad_rank {n m : ℕ} (Z : Finset (Fin n × Fin m))
    (hZ : ¬ ∃ f : Fin n → Fin m, Function.Injective f ∧ ∀ i, (i, f i) ∉ Z)
    (a : Fin n × Fin m → ℝ) : (maskedW Z a).rank ≠ n := by
  classical
  intro hr
  let t : Fin n → Finset (Fin m) := fun i => Finset.univ.filter (fun j => (i, j) ∉ Z)
  have hH : ¬ ∀ s : Finset (Fin n), s.card ≤ (s.biUnion t).card := by
    rw [Finset.all_card_le_biUnion_card_iff_exists_injective]
    rintro ⟨f, hf, hft⟩
    exact hZ ⟨f, hf, fun i => by simpa [t] using hft i⟩
  push Not at hH
  obtain ⟨s, hs⟩ := hH
  set A := maskedW Z a
  have hli : LinearIndependent ℝ A.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← Matrix.rank_eq_finrank_span_row, hr]
    simp
  set T := s.biUnion t
  let π : (Fin m → ℝ) →ₗ[ℝ] (T → ℝ) := LinearMap.funLeft ℝ ℝ (Subtype.val)
  let g : (T → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun v j => if h : j ∈ T then v ⟨j, h⟩ else 0
      map_add' := by intro x y; funext j; by_cases h : j ∈ T <;> simp [h]
      map_smul' := by intro c x; funext j; by_cases h : j ∈ T <;> simp [h] }
  have hrow : ∀ i : s, g (π (A.row i)) = A.row i := by
    intro i
    funext j
    by_cases h : j ∈ T
    · simp [g, π, h, LinearMap.funLeft]
    · simp only [g, LinearMap.coe_mk, AddHom.coe_mk, h, dite_false]
      simp only [Matrix.row, A, maskedW]
      rw [if_pos]
      by_contra hc
      apply h
      exact Finset.mem_biUnion.mpr ⟨i.1, i.2, by simp [t, hc]⟩
  have hli2 : LinearIndependent ℝ (fun i : s => π (A.row i)) := by
    apply LinearIndependent.of_comp g
    have : (g ∘ fun i : s => π (A.row i)) = fun i : s => A.row i := funext hrow
    rw [this]
    exact hli.comp _ Subtype.val_injective
  have := hli2.fintype_card_le_finrank
  simp at this
  omega


theorem good_rank {n m : ℕ} (Z : Finset (Fin n × Fin m)) (f : Fin n → Fin m)
    (a : Fin n × Fin m → ℝ) (h : ((maskedW Z a).submatrix id f).det ≠ 0) :
    (maskedW Z a).rank = n := by
  classical
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height (maskedW Z a)
  · let B : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun j j' => if j = f j' then 1 else 0
    have hAB : maskedW Z a * B = (maskedW Z a).submatrix id f := by
      ext i j'
      rw [Matrix.mul_apply]
      simp [B]
    have hu : IsUnit (maskedW Z a * B) := by
      rw [hAB, Matrix.isUnit_iff_isUnit_det]; exact h.isUnit
    have := Matrix.rank_of_isUnit _ hu
    simp only [Fintype.card_fin] at this
    have h2 := Matrix.rank_mul_le_left (maskedW Z a) B
    rw [this] at h2
    exact h2

theorem good_measure (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {n m : ℕ} (Z : Finset (Fin n × Fin m)) (f : Fin n → Fin m) (hf : Function.Injective f)
    (hfZ : ∀ i, (i, f i) ∉ Z) :
    Measure.pi (fun _ : Fin n × Fin m => μ) {a | (maskedW Z a).rank = n} = 1 := by
  classical
  let Pm : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin m) ℝ) :=
    Matrix.of fun i j => if (i, f j) ∈ Z then 0 else MvPolynomial.X (i, f j)
  have hev : ∀ a, MvPolynomial.eval a Pm.det = ((maskedW Z a).submatrix id f).det := by
    intro a
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Pm, Matrix.of_apply,
      Matrix.submatrix_apply, id, maskedW]
    split_ifs <;> simp
  have hP : Pm.det ≠ 0 := by
    intro h0
    let a0 : Fin n × Fin m → ℝ := fun p => if p.2 = f p.1 then 1 else 0
    have h1 := hev a0
    rw [h0, map_zero] at h1
    have : (maskedW Z a0).submatrix id f = 1 := by
      ext i j
      simp only [Matrix.submatrix_apply, id, maskedW, a0, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [hfZ i]
      · have : f j ≠ f i := fun e => hij (hf e).symm
        simp [hij, this]
    rw [this, Matrix.det_one] at h1
    exact one_ne_zero h1.symm
  have hnull := nullFintype μ Pm.det hP
  have hcl : MeasurableSet {x : Fin n × Fin m → ℝ | MvPolynomial.eval x Pm.det = 0} :=
    (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const).measurableSet
  have hc2 : Measure.pi (fun _ : Fin n × Fin m => μ)
      {x : Fin n × Fin m → ℝ | MvPolynomial.eval x Pm.det = 0}ᶜ = 1 := by
    rw [prob_compl_eq_one_iff hcl]; exact hnull
  apply le_antisymm prob_le_one
  rw [← hc2]
  apply measure_mono
  intro a ha
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hev] at ha
  exact good_rank Z f a ha


end S1W

theorem OMA.solution : type_of% @OMA.S_mo_356257_c2.main := by
  intro μ _ hac n m k _ _
  haveI : NullSingletonClass μ := ⟨fun x => hac (measure_singleton x)⟩
  unfold OMA.S_mo_356257_c2.probFullRank
  have hmask : ∀ Z a, OMA.S_mo_356257_c2.masked (n := n) (m := m) Z a = S1W.maskedW Z a :=
    fun _ _ => rfl
  simp only [hmask]
  rw [ENNReal.div_eq_inv_mul, ← Finset.sum_boole, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun Z _ => ?_)
  congr 1
  split_ifs with h
  · obtain ⟨f, hf, hfZ⟩ := h
    exact S1W.good_measure μ Z f hf hfZ
  · have : {a : Fin n × Fin m → ℝ | (S1W.maskedW Z a).rank = n} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact S1W.bad_rank Z h a
    rw [this, measure_empty]
