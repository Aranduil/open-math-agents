import OMAStatements.S_mo_314038_c2

namespace OMA.P_mo_314038_c2

open OMA.S_mo_314038_c2

/-- `SU(2)`. -/
abbrev S := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- The matrix with first column `(x₀ + i x₁, x₂ + i x₃)`. -/
noncomputable def mat (x : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(⟨x 0, x 1⟩ : ℂ), ⟨-x 2, x 3⟩; ⟨x 2, x 3⟩, ⟨x 0, -x 1⟩]

lemma sphere_iff (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]

lemma mat_mem (x : EuclideanSpace ℝ (Fin 4)) (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1) :
    mat x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, Matrix.star_apply] <;>
      constructor <;> nlinarith
  · simp [Matrix.det_fin_two, mat, Complex.ext_iff]
    constructor <;> nlinarith

/-- The parametrization of `SU(2)` by the 3-sphere. -/
noncomputable def par (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : S :=
  ⟨mat x.1, mat_mem x.1 ((sphere_iff _).1 x.2)⟩

lemma continuous_par : Continuous par := by
  refine (continuous_matrix fun i j => ?_).subtype_mk _
  fin_cases i <;> fin_cases j <;> simp [mat, Complex.mk_eq_add_mul_I] <;> fun_prop

lemma ext_S {A B : S} (h : ∀ i j, A.1 i j = B.1 i j) : A = B :=
  Subtype.ext (Matrix.ext h)

lemma det_S (X : S) : X.1 0 0 * X.1 1 1 - X.1 0 1 * X.1 1 0 = 1 :=
  (Matrix.det_fin_two _).symm.trans (Matrix.mem_specialUnitaryGroup_iff.1 X.2).2

lemma par_surj : Function.Surjective par := by
  intro A
  have h := Matrix.mem_specialUnitaryGroup_iff.1 A.2
  have h0 : star A.1 = A.1.adjugate := by
    simp [← Matrix.inv_eq_right_inv (Matrix.mem_unitaryGroup_iff.1 h.1), Matrix.inv_def, h.2]
  rw [Matrix.adjugate_fin_two] at h0
  have h1 : A.1 1 1 = star (A.1 0 0) := (Matrix.ext_iff.2 h0 0 0).symm
  have h2 : A.1 0 1 = -star (A.1 1 0) := neg_eq_iff_eq_neg.1 (Matrix.ext_iff.2 h0 0 1).symm
  have hd := det_S A
  rw [h1, h2] at hd
  have hd' := congrArg Complex.re hd
  simp at hd'
  refine ⟨⟨!₂[(A.1 0 0).re, (A.1 0 0).im, (A.1 1 0).re, (A.1 1 0).im], ?_⟩, ext_S fun i j => ?_⟩
  · rw [sphere_iff]; simp; nlinarith
  · fin_cases i <;> fin_cases j <;> simp [par, mat, h1, h2, Complex.ext_iff]

instance : CompactSpace S := par_surj.compactSpace continuous_par

instance : ConnectedSpace S := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.connectedSpace (isConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) _ zero_le_one)
  exact par_surj.connectedSpace continuous_par

instance : IsTopologicalGroup S where
  continuous_inv := continuous_subtype_val.star.subtype_mk fun A => (star A).2

open scoped Kronecker

abbrev P := S × S × S

/-- Reindexing `2 × 2 × 2 = 8`. -/
def e8 : Fin 2 × Fin 2 × Fin 2 ≃ Fin 8 :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- The tensor product representation, as matrices. -/
noncomputable def rho0 : P →* Matrix (Fin 8) (Fin 8) ℂ where
  toFun p := Matrix.reindexAlgEquiv ℂ ℂ e8 (p.1.1 ⊗ₖ (p.2.1.1 ⊗ₖ p.2.2.1))
  map_one' := by simp
  map_mul' p q := by
    rw [← map_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; rfl

lemma continuous_rho0 : Continuous rho0 := by
  refine continuous_matrix fun i j => ?_
  simp [rho0, Matrix.kroneckerMap_apply]
  refine .mul ?_ (.mul ?_ ?_) <;> exact .matrix_elem (by fun_prop) _ _

noncomputable def rho : P →* GL (Fin 8) ℂ := rho0.toHomUnits

lemma continuous_rho : Continuous rho :=
  Units.continuous_iff.2 ⟨continuous_rho0, continuous_rho0.comp continuous_inv⟩

/-- The kernel: only what is needed. -/
lemma ker_rho (p : P) (h : rho p = 1) :
    p.1 = p.2.1 * p.2.2 ∧ (∀ X, p.2.1 * X = X * p.2.1) ∧ (∀ X, p.2.2 * X = X * p.2.2) := by
  obtain ⟨A, B, C⟩ := p
  have hE : ∀ i i' j j' k k' : Fin 2, A.1 i i' * (B.1 j j' * C.1 k k') =
      if i = i' ∧ j = j' ∧ k = k' then 1 else 0 := by
    intro i i' j j' k k'
    have := Matrix.ext_iff.2 (congrArg Units.val h) (e8 (i, j, k)) (e8 (i', j', k'))
    simpa [rho, rho0, Matrix.kroneckerMap_apply, Matrix.one_apply] using this
  have e0 : A.1 0 0 * (B.1 0 0 * C.1 0 0) = 1 := hE 0 0 0 0 0 0
  have ha := left_ne_zero_of_mul_eq_one e0
  have hbc := right_ne_zero_of_mul_eq_one e0
  have hb := left_ne_zero_of_mul hbc
  have hc := right_ne_zero_of_mul hbc
  have a1 : A.1 0 1 = 0 := by simpa [hb, hc] using hE 0 1 0 0 0 0
  have a2 : A.1 1 0 = 0 := by simpa [hb, hc] using hE 1 0 0 0 0 0
  have a3 : A.1 1 1 = A.1 0 0 := mul_right_cancel₀ hbc ((hE 1 1 0 0 0 0).trans e0.symm)
  have b1 : B.1 0 1 = 0 := by simpa [ha, hc] using hE 0 0 0 1 0 0
  have b2 : B.1 1 0 = 0 := by simpa [ha, hc] using hE 0 0 1 0 0 0
  have b3 : B.1 1 1 = B.1 0 0 :=
    mul_right_cancel₀ hc (mul_left_cancel₀ ha ((hE 0 0 1 1 0 0).trans e0.symm))
  have c1 : C.1 0 1 = 0 := by simpa [ha, hb] using hE 0 0 0 0 0 1
  have c2 : C.1 1 0 = 0 := by simpa [ha, hb] using hE 0 0 0 0 1 0
  have c3 : C.1 1 1 = C.1 0 0 :=
    mul_left_cancel₀ hb (mul_left_cancel₀ ha ((hE 0 0 0 0 1 1).trans e0.symm))
  have cen : ∀ B : S, B.1 0 1 = 0 → B.1 1 0 = 0 → B.1 1 1 = B.1 0 0 → ∀ X, B * X = X * B := by
    intro B h1 h2 h3 X
    have h : B.1 = B.1 0 0 • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]
    refine Subtype.ext (show B.1 * X.1 = X.1 * B.1 from ?_)
    rw [h]; simp
  have da := det_S A
  rw [a1, a3] at da
  refine ⟨ext_S fun i j => ?_, cen B b1 b2 b3, cen C c1 c2 c3⟩
  have key : A.1 0 0 = B.1 0 0 * C.1 0 0 := mul_left_cancel₀ ha (by rw [e0]; linear_combination da)
  change A.1 i j = (B.1 * C.1) i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, a1, a2, a3, b1, b2, b3, c1, c2, c3, key]

/-- `-1` in `SU(2)`. -/
noncomputable def m1 : S := ⟨-1, by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  simp [Matrix.det_fin_two]⟩

noncomputable def qi : S := par ⟨!₂[0, 1, 0, 0], (sphere_iff _).2 (by simp)⟩

noncomputable def qj : S := par ⟨!₂[0, 0, -1, 0], (sphere_iff _).2 (by simp)⟩

lemma qs : qi * qi = m1 ∧ qj * qj = m1 ∧ qi * qj = m1 * (qj * qi) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine ext_S fun i j => ?_ <;> fin_cases i <;> fin_cases j <;>
    simp [qi, qj, m1, par, mat, Complex.ext_iff]

/-- No three elements of `SU(2)` behave like this. -/
lemma no_triple (I J T : S) (hI : I * I = m1) (hJ : J * J = m1) (hT : T * T = m1)
    (hIJ : I * J = m1 * (J * I)) (hTI : T * I = I * T) (hTJ : T * J = J * T) : False := by
  have tr : ∀ X : S, X * X = m1 → X.1 1 1 = - X.1 0 0 := by
    intro X hX
    have h00 := congr(($hX).1 0 0)
    have h11 := congr(($hX).1 1 1)
    simp [m1, Matrix.mul_apply, Fin.sum_univ_two] at h00 h11
    have k : (X.1 0 0 + X.1 1 1) ^ 2 = 0 := by linear_combination h00 + h11 + 2 * det_S X
    linear_combination sq_eq_zero_iff.1 k
  have dT := det_S T
  have dI := det_S I
  have dJ := det_S J
  have u := congr(($hIJ).1 0 0)
  have p0 := congr(($hTI).1 0 0)
  have p1 := congr(($hTI).1 0 1)
  have p2 := congr(($hTI).1 1 0)
  have q0 := congr(($hTJ).1 0 0)
  have q1 := congr(($hTJ).1 0 1)
  have q2 := congr(($hTJ).1 1 0)
  simp [m1, Matrix.mul_apply, Fin.sum_univ_two, tr I hI, tr J hJ, tr T hT] at dT dI dJ u p0 p1 p2 q0 q1 q2
  grind

noncomputable abbrev GG : Subgroup (GL (Fin 8) ℂ) := rho.range

noncomputable def pr : P →* GG := rho.rangeRestrict

lemma pr_surj : Function.Surjective pr := rho.rangeRestrict_surjective

lemma continuous_pr : Continuous pr := continuous_rho.subtype_mk _

lemma rho_sc (a b c : ℂ) (A B C : S) (ha : A.1 = a • 1) (hb : B.1 = b • 1) (hc : C.1 = c • 1)
    (h : c * b * a = 1) : pr (A, B, C) = 1 := by
  refine Subtype.ext (Units.ext (show Matrix.reindexAlgEquiv ℂ ℂ e8 (A.1 ⊗ₖ (B.1 ⊗ₖ C.1)) = 1 from ?_))
  simp [ha, hb, hc, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, h]

/-- The first factor. -/
noncomputable def io : S →* GG := pr.comp (MonoidHom.inl S (S × S))

lemma io_apply (A : S) : io A = pr (A, 1, 1) := rfl

lemma continuous_io : Continuous io := continuous_pr.comp (Continuous.prodMk_left 1)

lemma io_inj : Function.Injective io :=
  (injective_iff_map_eq_one _).2 fun A h => by
    simpa using (ker_rho (A, 1, 1) (congrArg Subtype.val h)).1

noncomputable abbrev HH : Subgroup GG := io.range

lemma isCompact_HH : IsCompact (HH : Set GG) := isCompact_range continuous_io

instance : CompactSpace GG := isCompact_iff_compactSpace.1 (isCompact_range continuous_rho)

/-- The equivariant retraction `G → H ≅ SU(2)`. -/
noncomputable def re (g : GG) : S :=
  let p := Function.surjInv pr_surj g
  (p.2.1 * p.2.2)⁻¹ * p.1

lemma re_pr (p : P) : re (pr p) = (p.2.1 * p.2.2)⁻¹ * p.1 := by
  have hq : pr (Function.surjInv pr_surj (pr p)) = pr p := Function.surjInv_eq pr_surj _
  unfold re
  generalize Function.surjInv pr_surj (pr p) = q at hq
  obtain ⟨a, rfl⟩ : ∃ a, q = p * a := ⟨p⁻¹ * q, by group⟩
  obtain ⟨h2, h3, h4⟩ :=
    ker_rho a (congrArg Subtype.val (show pr a = 1 by rwa [map_mul, mul_eq_left] at hq))
  change (p.2.1 * a.2.1 * (p.2.2 * a.2.2))⁻¹ * (p.1 * a.1) = _
  rw [Commute.mul_mul_mul_comm (h3 _), h2, mul_inv_rev, mul_assoc, inv_mul_eq_iff_eq_mul,
    (Commute.mul_left (h3 _) (h4 _)).eq, mul_assoc]

lemma continuous_re : Continuous re := by
  rw [(Topology.IsQuotientMap.of_surjective_continuous pr_surj continuous_pr).continuous_iff,
    show re ∘ pr = _ from funext re_pr]
  fun_prop

lemma re_mul (g : GG) (A : S) : re (g * io A) = re g * A := by
  obtain ⟨p, rfl⟩ := pr_surj g
  rw [io_apply, ← map_mul, re_pr, re_pr]
  simp [mul_assoc]

/-- The trivialization. -/
noncomputable def triv (g : GG) : (GG ⧸ HH) × HH := (QuotientGroup.mk g, ⟨io (re g), re g, rfl⟩)

lemma continuous_triv : Continuous triv :=
  continuous_quotient_mk'.prodMk ((continuous_io.comp continuous_re).subtype_mk _)

lemma triv_mul (g : GG) (h : HH) : (triv (g * h)).2 = (triv g).2 * h := by
  obtain ⟨_, A, rfl⟩ := h
  apply Subtype.ext
  change io (re (g * io A)) = io (re g) * io A
  rw [re_mul, map_mul]

lemma triv_bij : Function.Bijective triv := by
  refine ⟨fun g g' h => ?_, ?_⟩
  · obtain ⟨A, hA⟩ := QuotientGroup.eq.1 (congrArg Prod.fst h)
    obtain rfl : g' = g * io A := by rw [hA, mul_inv_cancel_left]
    have h4 := io_inj (congrArg (fun x => (x.2 : GG)) h)
    rw [re_mul, left_eq_mul] at h4
    simp [h4]
  · rintro ⟨q, ⟨_, A, rfl⟩⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g * io ((re g)⁻¹ * A), Prod.ext (QuotientGroup.mk_mul_of_mem _ ⟨_, rfl⟩)
      (Subtype.ext (congrArg io (by rw [re_mul, mul_inv_cancel_left])))⟩

lemma trivial_bundle : IsTrivialBundle HH := by
  have : IsClosed (HH : Set GG) := isCompact_HH.isClosed
  have hc : Continuous (Equiv.ofBijective triv triv_bij) := continuous_triv
  exact ⟨hc.homeoOfEquivCompactToT2, fun g => ⟨rfl, fun h => triv_mul g h⟩⟩

lemma no_complement (K : Subgroup GG) (hK : K.IsComplement' HH) : False := by
  have hd : ∀ A : S, io A ∈ K → A = 1 := fun A hA =>
    io_inj ((Subgroup.disjoint_def.1 hK.disjoint hA ⟨A, rfl⟩).trans (map_one io).symm)
  have ex : ∀ B C : S, ∃ A : S, pr (A, B, C) ∈ K := by
    intro B C
    obtain ⟨⟨k, ⟨_, A, rfl⟩⟩, h⟩ := hK.2 (pr (1, B, C))
    refine ⟨A⁻¹, ?_⟩
    have : pr (A⁻¹, B, C) = k := by
      rw [← mul_left_inj (io A), show (k : GG) * io A = pr (1, B, C) from h, io_apply, ← map_mul]; simp
    exact this ▸ k.2
  have un : ∀ A A' B C : S, pr (A, B, C) ∈ K → pr (A', B, C) ∈ K → A = A' := fun A A' B C h h' =>
    mul_inv_eq_one.1 (hd _ (by simpa [io_apply, ← map_inv, ← map_mul] using K.mul_mem h (K.inv_mem h')))
  have mu : ∀ {A B C A' B' C' : S}, pr (A, B, C) ∈ K → pr (A', B', C') ∈ K →
      pr (A * A', B * B', C * C') ∈ K := (K.comap pr).mul_mem
  have s1 : pr (m1, m1, 1) ∈ K := rho_sc (-1) (-1) 1 m1 m1 1 (neg_one_smul ℂ _).symm
    (neg_one_smul ℂ _).symm (one_smul ℂ _).symm (by norm_num) ▸ K.one_mem
  have s2 : pr (m1, 1, m1) ∈ K := rho_sc (-1) 1 (-1) m1 1 m1 (neg_one_smul ℂ _).symm
    (one_smul ℂ _).symm (neg_one_smul ℂ _).symm (by norm_num) ▸ K.one_mem
  obtain ⟨I, hI⟩ := ex qi 1
  obtain ⟨J, hJ⟩ := ex qj 1
  obtain ⟨T, hT⟩ := ex 1 qi
  obtain ⟨h1, h2, h3⟩ := qs
  refine no_triple I J T ?_ ?_ ?_ ?_ ?_ ?_
  · exact un _ _ m1 1 (by simpa [h1] using mu hI hI) s1
  · exact un _ _ m1 1 (by simpa [h2] using mu hJ hJ) s1
  · exact un _ _ 1 m1 (by simpa [h1] using mu hT hT) s2
  · exact un _ _ (qi * qj) 1 (by simpa using mu hI hJ) (by simpa [h3] using mu s1 (mu hJ hI))
  · exact un _ _ qi qi (by simpa using mu hT hI) (by simpa using mu hI hT)
  · exact un _ _ qj qi (by simpa using mu hT hJ) (by simpa using mu hJ hT)

end OMA.P_mo_314038_c2

open OMA.P_mo_314038_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_314038_c2.main := by
  exact ⟨8, GG, HH, isCompact_range continuous_rho, isConnected_range continuous_rho,
    isCompact_HH.isClosed, isConnected_range continuous_io, trivial_bundle,
    fun ⟨K, hK⟩ => no_complement K hK⟩
