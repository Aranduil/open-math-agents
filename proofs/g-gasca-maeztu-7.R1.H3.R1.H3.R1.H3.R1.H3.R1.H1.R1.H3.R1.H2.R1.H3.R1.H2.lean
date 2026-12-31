import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1

-- Credit: @Misty-Finity

open Finset MvPolynomial OMA.S_g_gasca_maeztu_7
open scoped Classical

namespace OMA.ProofGM7H2

private noncomputable def linPoly (u : ℝ × ℝ × ℝ) : MvPolynomial (Fin 2) ℝ :=
  C u.1 * X 0 + C u.2.1 * X 1 + C u.2.2

private noncomputable def evalPt (p : ℝ × ℝ) : MvPolynomial (Fin 2) ℝ →+* ℝ :=
  eval ![p.1, p.2]

private lemma evalPt_linPoly (p : ℝ × ℝ) (u : ℝ × ℝ × ℝ) :
    evalPt p (linPoly u) = u.1 * p.1 + u.2.1 * p.2 + u.2.2 := by
  simp [evalPt, linPoly]

private lemma C_mul_totalDegree_le (a : ℝ) (f : MvPolynomial (Fin 2) ℝ) :
    (C a * f).totalDegree ≤ f.totalDegree :=
  (totalDegree_mul _ _).trans (by simp [totalDegree_C])

private lemma linPoly_totalDegree_le (u : ℝ × ℝ × ℝ) : (linPoly u).totalDegree ≤ 1 := by
  have h1 : (C u.1 * X (0 : Fin 2)).totalDegree ≤ 1 :=
    (C_mul_totalDegree_le _ _).trans (by simp [totalDegree_X])
  have h2 : (C u.2.1 * X (1 : Fin 2)).totalDegree ≤ 1 :=
    (C_mul_totalDegree_le _ _).trans (by simp [totalDegree_X])
  exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le h1 h2)) (by simp [totalDegree_C]))

private lemma prod_totalDegree_le {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℝ) (hf : ∀ i ∈ s, (f i).totalDegree ≤ 1) :
    (∏ i ∈ s, f i).totalDegree ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha]
    have := Nat.add_le_add (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi))
    exact (totalDegree_mul _ _).trans (by omega)

private lemma sum_totalDegree_le {ι : Type*} (s : Finset ι) (n : ℕ)
    (f : ι → MvPolynomial (Fin 2) ℝ) (hf : ∀ i ∈ s, (f i).totalDegree ≤ n) :
    (∑ i ∈ s, f i).totalDegree ≤ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (totalDegree_add _ _).trans (max_le (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi)))

private def monIdx (n : ℕ) : Finset (ℕ × ℕ) :=
  (range (n + 1) ×ˢ range (n + 1)).filter fun ij => ij.1 + ij.2 ≤ n

private lemma monIdx_card_two : (monIdx 2).card = 6 := by decide
private lemma monIdx_card_seven : (monIdx 7).card = 36 := by decide

private noncomputable def monExp (ij : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2

private lemma monExp_inj : Function.Injective monExp := fun a b h =>
  Prod.ext (by simpa [monExp] using congrArg (· 0) h) (by simpa [monExp] using congrArg (· 1) h)

private lemma monExp_surj (d : Fin 2 →₀ ℕ) : monExp (d 0, d 1) = d := by
  ext i; fin_cases i <;> simp [monExp]

private noncomputable def fromCoeffs (n : ℕ) :
    (monIdx n → ℝ) →ₗ[ℝ] MvPolynomial (Fin 2) ℝ where
  toFun c := ∑ ij : monIdx n, monomial (monExp ij.1) (c ij)
  map_add' _ _ := by simp only [Pi.add_apply, map_add, sum_add_distrib]
  map_smul' _ _ := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_sum]
    exact sum_congr rfl fun _ _ => by rw [MvPolynomial.smul_monomial]

private lemma fromCoeffs_toCoeffs (n : ℕ) (f : MvPolynomial (Fin 2) ℝ)
    (hf : f.totalDegree ≤ n) :
    fromCoeffs n (fun ij => f.coeff (monExp ij.1)) = f := by
  ext d
  simp only [fromCoeffs, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_monomial]
  by_cases hd : d 0 + d 1 ≤ n
  · have hm : (d 0, d 1) ∈ monIdx n := by simp [monIdx]; omega
    rw [sum_eq_single (⟨(d 0, d 1), hm⟩ : monIdx n)]
    · rw [if_pos (monExp_surj d), monExp_surj]
    · intro b _ hne; rw [if_neg]; intro heq
      exact hne (Subtype.ext (monExp_inj (heq.trans (monExp_surj d).symm)))
    · exact fun h => (h (mem_univ _)).elim
  · symm
    have h0 : f.coeff d = 0 := by
      by_contra hne
      have hle : d.sum (fun _ e => e) ≤ f.totalDegree :=
        le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) (mem_support_iff.mpr hne)
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
      omega
    rw [h0]; symm
    refine sum_eq_zero fun b _ => if_neg fun heq => ?_
    have hb : b.1.1 + b.1.2 ≤ n := (mem_filter.mp b.2).2
    have h0 := congrArg (· 0) heq
    have h1 := congrArg (· 1) heq
    simp [monExp] at h0 h1; omega

private noncomputable def evalMap (X : Finset (ℝ × ℝ)) (n : ℕ) :
    (monIdx n → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun c x := evalPt x.1 (fromCoeffs n c)
  map_add' _ _ := by ext x; simp [map_add]
  map_smul' _ _ := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [LinearMap.map_smul, Algebra.smul_def, map_mul, algebraMap_eq]
    simp [evalPt]

private lemma exists_lagrange_of_isGC {n : ℕ} {X : Finset (ℝ × ℝ)}
    (hGC : IsGC n X) (x : ℝ × ℝ) (hx : x ∈ X) :
    ∃ f : MvPolynomial (Fin 2) ℝ, f.totalDegree ≤ n ∧
      evalPt x f = 1 ∧ ∀ y ∈ X, y ≠ x → evalPt y f = 0 := by
  obtain ⟨L, _, hL⟩ := hGC.2 x hx
  let P : MvPolynomial (Fin 2) ℝ := ∏ i : Fin n, linPoly (L i)
  have hPdeg : P.totalDegree ≤ n := by
    simpa using prod_totalDegree_le univ (fun i => linPoly (L i)) fun i _ => linPoly_totalDegree_le (L i)
  have hPx : evalPt x P ≠ 0 := by
    intro h0
    obtain ⟨i, _, hi⟩ := prod_eq_zero_iff.mp (by simpa [P, map_prod] using h0)
    rw [evalPt_linPoly] at hi
    exact ((hL x hx).mp ⟨i, hi⟩) rfl
  refine ⟨C (evalPt x P)⁻¹ * P, (C_mul_totalDegree_le _ _).trans hPdeg, ?_, ?_⟩
  · rw [map_mul, show evalPt x (C (evalPt x P)⁻¹) = (evalPt x P)⁻¹ by simp [evalPt]]
    exact inv_mul_cancel₀ hPx
  · intro y hy hyx
    obtain ⟨i, hi⟩ := (hL y hy).mpr hyx
    have hPy : evalPt y P = 0 := by
      simpa [P, map_prod] using prod_eq_zero (mem_univ i) (by rw [evalPt_linPoly]; exact hi)
    simp [map_mul, hPy]

private lemma eq_of_eval_eq_of_isGC {n : ℕ} {X : Finset (ℝ × ℝ)}
    (hGC : IsGC n X) (hcard : (monIdx n).card = X.card)
    {f g : MvPolynomial (Fin 2) ℝ} (hf : f.totalDegree ≤ n) (hg : g.totalDegree ≤ n)
    (heq : ∀ x ∈ X, evalPt x f = evalPt x g) : f = g := by
  have hsurj : Function.Surjective (evalMap X n) := fun φ => by
    have hlag : ∀ x : X, ∃ Lx : MvPolynomial (Fin 2) ℝ, Lx.totalDegree ≤ n ∧
        evalPt x.1 Lx = 1 ∧ ∀ y ∈ X, y ≠ x.1 → evalPt y Lx = 0 :=
      fun x => exists_lagrange_of_isGC hGC x.1 x.2
    let L : X → MvPolynomial (Fin 2) ℝ := fun x => Classical.choose (hlag x)
    let F : MvPolynomial (Fin 2) ℝ := ∑ x : X, C (φ x) * L x
    have hFdeg : F.totalDegree ≤ n :=
      sum_totalDegree_le univ n _ fun x _ => (C_mul_totalDegree_le _ _).trans (Classical.choose_spec (hlag x)).1
    refine ⟨fun ij => F.coeff (monExp ij.1), funext fun y => ?_⟩
    change evalPt y.1 (fromCoeffs n (fun ij => F.coeff (monExp ij.1))) = φ y
    rw [fromCoeffs_toCoeffs n F hFdeg]
    simp only [F, map_sum, map_mul, evalPt, eval_C]
    rw [sum_eq_single y]
    · rw [show eval ![y.1.1, y.1.2] (L y) = 1 from (Classical.choose_spec (hlag y)).2.1, mul_one]
    · intro x _ hxy
      rw [show eval ![y.1.1, y.1.2] (L x) = 0 from
        (Classical.choose_spec (hlag x)).2.2 y.1 y.2 (fun h => hxy (Subtype.ext h.symm)), mul_zero]
    · exact fun h => (h (mem_univ y)).elim
  have hrank : Module.finrank ℝ (monIdx n → ℝ) = Module.finrank ℝ (X → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe, hcard]
  have hc := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mpr hsurj <|
    funext fun x => by
      change evalPt x.1 (fromCoeffs n (fun ij => f.coeff (monExp ij.1))) =
        evalPt x.1 (fromCoeffs n (fun ij => g.coeff (monExp ij.1)))
      rw [fromCoeffs_toCoeffs n f hf, fromCoeffs_toCoeffs n g hg]
      exact heq x.1 x.2
  rw [← fromCoeffs_toCoeffs n f hf, ← fromCoeffs_toCoeffs n g hg, hc]

private lemma dvd_prod_linPoly_fst {ι : Type*} (u : ℝ × ℝ × ℝ) (ha : u.1 ≠ 0)
    (s : Finset ι) (v : ι → ℝ × ℝ × ℝ) (hv : ∀ i ∈ s, (v i).1 ≠ 0 ∨ (v i).2.1 ≠ 0)
    (hdvd : linPoly u ∣ ∏ i ∈ s, linPoly (v i)) :
    ∃ i ∈ s, ∀ p : ℝ × ℝ,
      (v i).1 * p.1 + (v i).2.1 * p.2 + (v i).2.2 = 0 ↔
      u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0 := by
  let ψ : MvPolynomial (Fin 2) ℝ →+* Polynomial ℝ :=
    eval₂Hom Polynomial.C
      ![-(Polynomial.C (u.2.1 / u.1) * Polynomial.X + Polynomial.C (u.2.2 / u.1)), Polynomial.X]
  have hψu : ψ (linPoly u) = 0 := Polynomial.funext fun t => by
    simp only [ψ, linPoly, map_add, map_mul, eval₂Hom_C, eval₂Hom_X', Matrix.cons_val_zero,
      Matrix.cons_val_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]
    field_simp [ha]; ring
  obtain ⟨q, hq⟩ := hdvd
  obtain ⟨i, hi, hψi⟩ := prod_eq_zero_iff.mp (by rw [← map_prod, hq, map_mul, hψu, zero_mul] :
    ∏ i ∈ s, ψ (linPoly (v i)) = 0)
  have h0 := congrArg (Polynomial.eval 0) hψi
  have h1 := congrArg (Polynomial.eval 1) hψi
  simp only [ψ, linPoly, map_add, map_mul, eval₂Hom_C, eval₂Hom_X', Matrix.cons_val_zero,
    Matrix.cons_val_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, mul_zero, zero_add, mul_one] at h0 h1
  have hv22 : (v i).2.2 = ((v i).1 / u.1) * u.2.2 := by
    have : (v i).2.2 = (v i).1 * (u.2.2 / u.1) := by linarith
    rw [this]; ring
  have hv21 : (v i).2.1 = ((v i).1 / u.1) * u.2.1 := by
    have : (v i).2.1 = (v i).1 * (u.2.1 / u.1) := by linarith
    rw [this]; ring
  have hvi1 : (v i).1 ≠ 0 := fun hz => by
    rw [hz, zero_div, zero_mul] at hv21
    exact (hv i hi).elim (· hz) (· hv21)
  refine ⟨i, hi, fun p => ?_⟩
  have hsc : (v i).1 * p.1 + (v i).2.1 * p.2 + (v i).2.2 =
      ((v i).1 / u.1) * (u.1 * p.1 + u.2.1 * p.2 + u.2.2) := by rw [hv21, hv22]; field_simp [ha]
  rw [hsc, mul_eq_zero, or_iff_right (div_ne_zero hvi1 ha)]

private lemma dvd_prod_linPoly {ι : Type*} (u : ℝ × ℝ × ℝ) (hu : u.1 ≠ 0 ∨ u.2.1 ≠ 0)
    (s : Finset ι) (v : ι → ℝ × ℝ × ℝ) (hv : ∀ i ∈ s, (v i).1 ≠ 0 ∨ (v i).2.1 ≠ 0)
    (hdvd : linPoly u ∣ ∏ i ∈ s, linPoly (v i)) :
    ∃ i ∈ s, ∀ p : ℝ × ℝ,
      (v i).1 * p.1 + (v i).2.1 * p.2 + (v i).2.2 = 0 ↔
      u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0 := by
  rcases hu with ha | hb
  · exact dvd_prod_linPoly_fst u ha s v hv hdvd
  · let sw : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun w => (w.2.1, w.1, w.2.2)
    let φ : MvPolynomial (Fin 2) ℝ →+* MvPolynomial (Fin 2) ℝ := eval₂Hom C ![X 1, X 0]
    have hφ : ∀ w, φ (linPoly w) = linPoly (sw w) := fun w => by
      simp [φ, linPoly, sw]; ring
    have hd : linPoly (sw u) ∣ ∏ i ∈ s, linPoly (sw (v i)) := by
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨φ q, ?_⟩
      simpa only [map_prod, map_mul, hφ] using congrArg φ hq
    obtain ⟨i, hi, hiff⟩ := dvd_prod_linPoly_fst (sw u) hb s (fun i => sw (v i))
      (fun i hi => (hv i hi).symm) hd
    exact ⟨i, hi, fun p => by simpa [sw, add_comm, add_left_comm, mul_comm] using hiff (p.2, p.1)⟩

end OMA.ProofGM7H2

open OMA.ProofGM7H2

theorem OMA.solution :
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  unfold OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2
  dsimp only
  intro X hGC7 R hRL hR5 hGC2 C hCR D hDR hDC hBadCard y0 hy0B T0 hT0
  by_contra hC_not_T0
  let L : Finset (ℝ × ℝ) → Prop := fun l =>
    ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧
      l = X.filter fun p => u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
  let U : Finset (Finset (ℝ × ℝ)) → Finset (ℝ × ℝ) := fun F => F.biUnion id
  let c : (ℝ × ℝ) → Finset (Finset (ℝ × ℝ)) → Prop := fun y T =>
    T.card = 7 ∧ (∀ l ∈ T, L l) ∧ U T = X.erase y
  let B : Finset (ℝ × ℝ) := D \ U (R.erase D)
  let M : Finset (ℝ × ℝ) := X \ U R
  have hXcard : (monIdx 7).card = X.card := by rw [monIdx_card_seven, hGC7.1]
  have hMcard : (monIdx 2).card = M.card := by rw [monIdx_card_two, hGC2.1]
  let lineOf : Finset (ℝ × ℝ) → ℝ × ℝ × ℝ := fun l =>
    if h : L l then Classical.choose h else (1, 0, 0)
  have hline_nz : ∀ l, L l → (lineOf l).1 ≠ 0 ∨ (lineOf l).2.1 ≠ 0 := fun l hl => by
    simp only [lineOf, dif_pos hl]; exact (Classical.choose_spec hl).1
  have hline_eq : ∀ l, L l → l = X.filter (fun p => evalPt p (linPoly (lineOf l)) = 0) := fun l hl => by
    simp only [lineOf, dif_pos hl, evalPt_linPoly]; exact (Classical.choose_spec hl).2
  have hline_sub : ∀ l, L l → l ⊆ X := fun l hl => by rw [hline_eq l hl]; exact filter_subset _ _
  have hmem_line_iff : ∀ l, L l → ∀ p ∈ X, p ∈ l ↔ evalPt p (linPoly (lineOf l)) = 0 := fun l hl p hp => by
    conv_lhs => rw [hline_eq l hl]
    simp [hp]
  let P_of : Finset (Finset (ℝ × ℝ)) → MvPolynomial (Fin 2) ℝ := fun T => ∏ m ∈ T, linPoly (lineOf m)
  have hP_deg : ∀ y T, c y T → (P_of T).totalDegree ≤ 7 := fun _ T hT => by
    rw [show 7 = T.card from hT.1.symm]
    exact prod_totalDegree_le T _ fun _ _ => linPoly_totalDegree_le _
  have hP_eval_zero_iff : ∀ y ∈ X, ∀ T, c y T → ∀ z ∈ X, evalPt z (P_of T) = 0 ↔ z ≠ y := by
    intro y hy T hT z hz
    simp only [P_of, map_prod, prod_eq_zero_iff]
    constructor
    · rintro ⟨m, hmT, hm0⟩
      have hzu : z ∈ U T := mem_biUnion.mpr ⟨m, hmT, (hmem_line_iff m (hT.2.1 m hmT) z hz).mpr hm0⟩
      rw [hT.2.2] at hzu; exact (mem_erase.mp hzu).1
    · intro hzy
      obtain ⟨m, hmT, hzm⟩ := mem_biUnion.mp (show z ∈ T.biUnion id by
        change z ∈ U T; rw [hT.2.2]; exact mem_erase.mpr ⟨hzy, hz⟩)
      exact ⟨m, hmT, (hmem_line_iff m (hT.2.1 m hmT) z hz).mp hzm⟩
  have hP_self_ne : ∀ y ∈ X, ∀ T, c y T → evalPt y (P_of T) ≠ 0 :=
    fun y hy T hT h0 => (hP_eval_zero_iff y hy T hT y hy).mp h0 rfl
  let L_poly : (ℝ × ℝ) → Finset (Finset (ℝ × ℝ)) → MvPolynomial (Fin 2) ℝ :=
    fun y T => MvPolynomial.C (evalPt y (P_of T))⁻¹ * P_of T
  have hLpoly_deg : ∀ y T, c y T → (L_poly y T).totalDegree ≤ 7 :=
    fun y T hT => (C_mul_totalDegree_le _ _).trans (hP_deg y T hT)
  have hLpoly_eval : ∀ y ∈ X, ∀ T, c y T → ∀ z ∈ X, evalPt z (L_poly y T) = if z = y then 1 else 0 := by
    intro y hy T hT z hz
    by_cases hzy : z = y
    · subst hzy; simp only [L_poly, map_mul, evalPt, eval_C, if_true]
      exact inv_mul_cancel₀ (hP_self_ne z hz T hT)
    · simp only [L_poly, map_mul, if_neg hzy]
      rw [(hP_eval_zero_iff y hy T hT z hz).mpr hzy, mul_zero]
  have hC_dvd_P_imp : ∀ T, (∀ m ∈ T, L m) → linPoly (lineOf C) ∣ P_of T → C ∈ T := by
    intro T hTL hdvd
    obtain ⟨m, hmT, hiff⟩ := dvd_prod_linPoly (lineOf C) (hline_nz C (hRL C hCR))
      T lineOf (fun m hm => hline_nz m (hTL m hm)) hdvd
    have hmC : m = C := by
      rw [hline_eq m (hTL m hmT), hline_eq C (hRL C hCR)]
      ext p; simp only [mem_filter, evalPt_linPoly]; exact and_congr_right fun _ => hiff p
    rwa [← hmC]
  have hB_sub_D : B ⊆ D := sdiff_subset
  have hD_sub_X : D ⊆ X := hline_sub D (hRL D hDR)
  have hy0D : y0 ∈ D := hB_sub_D hy0B
  have hy0X : y0 ∈ X := hD_sub_X hy0D
  have hy0_not_M : y0 ∉ M := fun hm => (mem_sdiff.mp hm).2 (mem_biUnion.mpr ⟨D, hDR, hy0D⟩)
  have hy0_bad : y0 ∈ B.filter (fun y => ∀ T, c y T → C ∉ T) := by
    refine mem_filter.mpr ⟨hy0B, fun T' hT' hCT' => hC_not_T0 ?_⟩
    have hLeq : L_poly y0 T' = L_poly y0 T0 :=
      eq_of_eval_eq_of_isGC hGC7 hXcard (hLpoly_deg y0 T' hT') (hLpoly_deg y0 T0 hT0) fun z hz => by
        rw [hLpoly_eval y0 hy0X T' hT' z hz, hLpoly_eval y0 hy0X T0 hT0 z hz]
    have hdvdL : linPoly (lineOf C) ∣ L_poly y0 T0 := hLeq ▸ dvd_mul_of_dvd_right (dvd_prod_of_mem _ hCT') _
    have hP0_eq : P_of T0 = MvPolynomial.C (evalPt y0 (P_of T0)) * L_poly y0 T0 := by
      simp only [L_poly, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hP_self_ne y0 hy0X T0 hT0), map_one, one_mul]
    exact hC_dvd_P_imp T0 hT0.2.1 (hP0_eq ▸ dvd_mul_of_dvd_right hdvdL _)
  have hgood_exists : ∀ y ∈ B.erase y0, ∃ T, c y T ∧ C ∈ T := by
    intro y hy
    obtain ⟨hne, hyB⟩ := mem_erase.mp hy
    have hnotbad : y ∉ B.filter (fun z => ∀ T, c z T → C ∉ T) := fun hmem => by
      have hpair : ({y, y0} : Finset (ℝ × ℝ)) ⊆ B.filter (fun z => ∀ T, c z T → C ∉ T) := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz
        · exact hmem
        · exact (mem_singleton.mp hz) ▸ hy0_bad
      have h2 := (card_pair hne).symm.trans_le (card_le_card hpair)
      have : (B.filter (fun z => ∀ T, c z T → C ∉ T)).card ≤ 1 := hBadCard
      omega
    simp only [mem_filter, not_and, not_forall, Classical.not_not] at hnotbad
    obtain ⟨T, hT, hCT⟩ := hnotbad hyB
    exact ⟨T, hT, hCT⟩
  have hlagM : ∀ m : M, ∃ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ 2 ∧
      evalPt m.1 q = 1 ∧ ∀ z ∈ M, z ≠ m.1 → evalPt z q = 0 :=
    fun m => exists_lagrange_of_isGC hGC2 m.1 m.2
  let qM : M → MvPolynomial (Fin 2) ℝ := fun m => Classical.choose (hlagM m)
  have hsum_qM : (∑ m : M, qM m) = 1 :=
    eq_of_eval_eq_of_isGC hGC2 hMcard (sum_totalDegree_le univ 2 qM fun m _ => (Classical.choose_spec (hlagM m)).1)
      (by simp) fun z hz => by
        simp only [map_sum, map_one]
        rw [sum_eq_single (⟨z, hz⟩ : M)]
        · exact (Classical.choose_spec (hlagM ⟨z, hz⟩)).2.1
        · exact fun m _ hmz => (Classical.choose_spec (hlagM m)).2.2 z hz fun h => hmz (Subtype.ext h.symm)
        · exact fun h => (h (mem_univ _)).elim
  have hex_m0 : ∃ m0 : M, evalPt y0 (qM m0) ≠ 0 := by
    by_contra hall; push Not at hall
    have h1 : evalPt y0 (1 : MvPolynomial (Fin 2) ℝ) = 1 := map_one _
    rw [← hsum_qM, map_sum] at h1
    linarith [sum_eq_zero (s := univ) fun m _ => hall m]
  obtain ⟨m0, hm0_ne⟩ := hex_m0
  let l3 : MvPolynomial (Fin 2) ℝ :=
    linPoly (y0.1 - m0.1.1, y0.2 - m0.1.2, -(m0.1.1 * (y0.1 - m0.1.1) + m0.1.2 * (y0.2 - m0.1.2)))
  have hl3_y0 : evalPt y0 l3 ≠ 0 := by
    simp only [l3, evalPt_linPoly]; intro h0
    have hsq : (y0.1 - m0.1.1) ^ 2 + (y0.2 - m0.1.2) ^ 2 = 0 := by linarith
    exact hy0_not_M ((Prod.ext (by nlinarith) (by nlinarith) : m0.1 = y0) ▸ m0.2)
  let H : MvPolynomial (Fin 2) ℝ := l3 * qM m0
  have hH_deg : H.totalDegree ≤ 3 :=
    (totalDegree_mul _ _).trans (Nat.add_le_add (linPoly_totalDegree_le _) (Classical.choose_spec (hlagM m0)).1)
  have hH_M : ∀ z ∈ M, evalPt z H = 0 := fun z hz => by
    by_cases hzm : z = m0.1
    · rw [hzm, map_mul, show evalPt m0.1 l3 = 0 by simp only [l3, evalPt_linPoly]; ring, zero_mul]
    · rw [map_mul, (Classical.choose_spec (hlagM m0)).2.2 z hz hzm, mul_zero]
  let Q : MvPolynomial (Fin 2) ℝ := ∏ l ∈ R.erase D, linPoly (lineOf l)
  have hQ_deg : Q.totalDegree ≤ 4 := by
    rw [show 4 = (R.erase D).card by rw [card_erase_of_mem hDR, hR5]]
    exact prod_totalDegree_le _ _ fun _ _ => linPoly_totalDegree_le _
  have hQ_y0 : evalPt y0 Q ≠ 0 := by
    simp only [Q, map_prod, prod_ne_zero_iff]
    exact fun l hl h0 => (mem_sdiff.mp hy0B).2 <|
      mem_biUnion.mpr ⟨l, hl, (hmem_line_iff l (hRL l (mem_of_mem_erase hl)) y0 hy0X).mpr h0⟩
  have hQ_URD : ∀ z ∈ U (R.erase D), evalPt z Q = 0 := fun z hz => by
    obtain ⟨l, hl, hzl⟩ := mem_biUnion.mp hz
    have hlR : l ∈ R := mem_of_mem_erase hl
    simp only [Q, map_prod]
    exact prod_eq_zero hl ((hmem_line_iff l (hRL l hlR) z (hline_sub l (hRL l hlR) hzl)).mp hzl)
  let QH : MvPolynomial (Fin 2) ℝ := Q * H
  have hQH_deg : QH.totalDegree ≤ 7 := (totalDegree_mul _ _).trans (Nat.add_le_add hQ_deg hH_deg)
  have hQH_y0 : evalPt y0 QH ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ_y0 (by rw [map_mul]; exact mul_ne_zero hl3_y0 hm0_ne)
  let Ly : (ℝ × ℝ) → MvPolynomial (Fin 2) ℝ := fun y =>
    if h : y ∈ B.erase y0 then L_poly y (Classical.choose (hgood_exists y h)) else 0
  have hLy_eval : ∀ y ∈ B.erase y0, ∀ z ∈ X, evalPt z (Ly y) = if z = y then 1 else 0 := fun y hy z hz => by
    simp only [Ly, dif_pos hy]
    exact hLpoly_eval y (hD_sub_X (hB_sub_D (mem_of_mem_erase hy))) _ (Classical.choose_spec (hgood_exists y hy)).1 z hz
  let sumRest : MvPolynomial (Fin 2) ℝ := ∑ y ∈ B.erase y0, MvPolynomial.C (evalPt y QH) * Ly y
  let RHS : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (evalPt y0 QH) * L_poly y0 T0 + sumRest
  have hRHS_deg : RHS.totalDegree ≤ 7 :=
    (totalDegree_add _ _).trans (max_le ((C_mul_totalDegree_le _ _).trans (hLpoly_deg y0 T0 hT0))
      (sum_totalDegree_le _ 7 _ fun y hy => (C_mul_totalDegree_le _ _).trans <| by
        simp only [Ly, dif_pos hy]; exact hLpoly_deg y _ (Classical.choose_spec (hgood_exists y hy)).1))
  have hQH_eq_RHS : QH = RHS :=
    eq_of_eval_eq_of_isGC hGC7 hXcard hQH_deg hRHS_deg fun z hz => by
      simp only [RHS, sumRest, map_add, map_sum, map_mul, evalPt, eval_C]
      change evalPt z QH = evalPt y0 QH * evalPt z (L_poly y0 T0) + ∑ y ∈ B.erase y0, evalPt y QH * evalPt z (Ly y)
      rw [hLpoly_eval y0 hy0X T0 hT0 z hz]
      by_cases hzy0 : z = y0
      · subst hzy0
        rw [if_pos rfl, mul_one, sum_eq_zero fun y hy => by
          rw [hLy_eval y hy z hz, if_neg (mem_erase.mp hy).1.symm, mul_zero], add_zero]
      · rw [if_neg hzy0, mul_zero, zero_add]
        by_cases hzB : z ∈ B
        · have hzBe : z ∈ B.erase y0 := mem_erase.mpr ⟨hzy0, hzB⟩
          rw [sum_eq_single z (fun y hy hyz => by rw [hLy_eval y hy z hz, if_neg hyz.symm, mul_zero])
            (fun h => (h hzBe).elim), hLy_eval z hzBe z hz, if_pos rfl, mul_one]
        · rw [sum_eq_zero fun y hy => by
            rw [hLy_eval y hy z hz, if_neg (fun heq : z = y => hzB (heq ▸ mem_of_mem_erase hy)), mul_zero]]
          by_cases hzUR : z ∈ U R
          · obtain ⟨l, hlR, hzl⟩ := mem_biUnion.mp hzUR
            rw [map_mul, hQ_URD z (by
              by_cases hlD : l = D
              · subst hlD; by_contra hn; exact hzB (mem_sdiff.mpr ⟨hzl, hn⟩)
              · exact mem_biUnion.mpr ⟨l, mem_erase.mpr ⟨hlD, hlR⟩, hzl⟩), zero_mul]
          · rw [map_mul, hH_M z (mem_sdiff.mpr ⟨hz, hzUR⟩), mul_zero]
  have hdvd_term : linPoly (lineOf C) ∣ MvPolynomial.C (evalPt y0 QH) * L_poly y0 T0 :=
    (eq_sub_of_add_eq hQH_eq_RHS.symm) ▸ dvd_sub
      (dvd_mul_of_dvd_left (dvd_prod_of_mem _ (mem_erase.mpr ⟨hDC.symm, hCR⟩)) H)
      (dvd_sum fun y hy => dvd_mul_of_dvd_right (by
        simp only [Ly, dif_pos hy, L_poly]
        exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ (Classical.choose_spec (hgood_exists y hy)).2) _) _)
  have hscale : P_of T0 = MvPolynomial.C (evalPt y0 (P_of T0) * (evalPt y0 QH)⁻¹) * (MvPolynomial.C (evalPt y0 QH) * L_poly y0 T0) := by
    simp only [L_poly, ← mul_assoc, ← map_mul]
    rw [show evalPt y0 (P_of T0) * (evalPt y0 QH)⁻¹ * evalPt y0 QH * (evalPt y0 (P_of T0))⁻¹ = 1 by
      field_simp [hQH_y0, hP_self_ne y0 hy0X T0 hT0], map_one, one_mul]
  exact hC_not_T0 (hC_dvd_P_imp T0 hT0.2.1 (hscale ▸ dvd_mul_of_dvd_right hdvd_term _))
