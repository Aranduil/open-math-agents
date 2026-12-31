import OMAStatements.S_mo_118478_c2

namespace OMA.S_mo_118478_c2

open Matrix Polynomial

variable {n : ℕ} {U M : Matrix (Fin n) (Fin n) ℂ}

private lemma unit_norm_nonzero {a : ℂ} (ha : ‖a‖ = 1) : a ≠ 0 := by
  intro h
  rw [h, norm_zero] at ha
  exact zero_ne_one ha

private lemma rotated_pow {w : ℂ} (hw : IsPrimitiveRoot w n) (a : ℂ) (k : ℕ) :
    (w ^ k * a) ^ n = a ^ n := by
  rw [mul_pow, pow_right_comm w k n, hw.pow_eq_one, one_pow, one_mul]

-- Replace exponent zero by n when returning to the interval in the question.
private lemma rotated_iff (hn : 0 < n) {a w : ℂ} (ha : a ≠ 0)
    (hw : IsPrimitiveRoot w n) (μ : ℂ) :
    (∃ k ∈ Finset.Icc 1 n, μ = w ^ k * a) ↔ μ ^ n = a ^ n := by
  constructor
  · rintro ⟨k, _, rfl⟩
    exact rotated_pow hw a k
  · intro h
    letI : NeZero n := ⟨hn.ne'⟩
    have hq : (μ / a) ^ n = 1 := by
      rw [div_pow, h, div_self (pow_ne_zero n ha)]
    obtain ⟨k, hk, he⟩ := hw.eq_pow_of_pow_eq_one hq
    have hm : μ = w ^ k * a := by rw [he, div_mul_cancel₀ _ ha]
    by_cases h0 : k = 0
    · refine ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
      rw [h0, pow_zero] at hm
      rw [hw.pow_eq_one]
      exact hm
    · exact ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm⟩

-- Both monic polynomials have degree n and agree at n distinct points.
private lemma charpoly_of_rotated (hn : 0 < n) {a w : ℂ} (ha : a ≠ 0)
    (hw : IsPrimitiveRoot w n)
    (hs : spectrum ℂ M = {μ | ∃ k ∈ Finset.Icc 1 n, μ = w ^ k * a}) :
    M.charpoly = X ^ n - C (a ^ n) := by
  refine Polynomial.eq_of_degree_le_of_eval_index_eq (v := fun k : ℕ => w ^ k * a)
    (Finset.range n) (hw.injOn_pow_mul ha) ?_ ?_ ?_ ?_
  · simp only [Matrix.charpoly_degree_eq_dim, Fintype.card_fin, Finset.card_range, le_refl]
  · rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin, degree_X_pow_sub_C hn]
  · rw [M.charpoly_monic.leadingCoeff, leadingCoeff_X_pow_sub_C hn]
  · intro k _
    have hm : w ^ k * a ∈ spectrum ℂ M := by
      rw [hs]
      exact (rotated_iff hn ha hw _).mpr (rotated_pow hw a k)
    rw [eval_sub, eval_pow, eval_X, eval_C, rotated_pow hw a k, sub_self]
    exact (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hm).eq_zero

private lemma spectrum_of_binomial (hn : 0 < n) {a w : ℂ} (ha : a ≠ 0)
    (hw : IsPrimitiveRoot w n) (hp : M.charpoly = X ^ n - C (a ^ n)) :
    spectrum ℂ M = {μ | ∃ k ∈ Finset.Icc 1 n, μ = w ^ k * a} := by
  apply Set.ext
  intro μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, IsRoot.def, hp, eval_sub,
    eval_pow, eval_X, eval_C, sub_eq_zero]
  exact (rotated_iff hn ha hw μ).symm

-- Evaluating at one and zero eliminates the unknown rotation.
private def DetLaw (U : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) : Prop :=
  (1 - diagonal d * U).det = 1 + (0 - diagonal d * U).det

private lemma det_of_binomial (hn : 0 < n) {b : ℂ}
    (hp : M.charpoly = X ^ n - C b) : (1 - M).det = 1 + (0 - M).det := by
  have he (z : ℂ) : (Matrix.scalar (Fin n) z - M).det = z ^ n - b := by
    rw [← Matrix.eval_charpoly, hp, eval_sub, eval_pow, eval_X, eval_C]
  have h1 := he 1
  have h0 := he 0
  rw [map_one, one_pow] at h1
  rw [map_zero, zero_pow hn.ne'] at h0
  rw [h1, h0, zero_sub, sub_eq_add_neg]

private lemma detLaw_unit (hn : 0 < n) (h : S U = cyclicFamily n)
    (d : Fin n → ℂ) (hd : ∀ i, ‖d i‖ = 1) : DetLaw U d := by
  have hs : spectrum ℂ (diagonal d * U) ∈ S U := ⟨d, hd, rfl⟩
  rw [h] at hs
  obtain ⟨a, w, ha, hw, he⟩ := hs
  exact det_of_binomial hn (charpoly_of_rotated hn (unit_norm_nonzero ha) hw he)

-- Varying one diagonal entry changes only one row.
private lemma row_update_sub (A U : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℂ) (i : Fin n) (z : ℂ) :
    A - diagonal (Function.update d i z) * U =
      (A - diagonal d * U).updateRow i (A i + z • (-(U i))) := by
  apply Matrix.ext
  intro j k
  by_cases hj : j = i
  · subst j
    rw [Matrix.updateRow_self, Matrix.sub_apply, Matrix.diagonal_mul,
      Function.update_self, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul, mul_neg, sub_eq_add_neg]
  · simp only [Matrix.updateRow_ne hj, Matrix.sub_apply, Matrix.diagonal_mul,
      Function.update_of_ne hj]

private lemma det_affine (A U : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℂ) (i : Fin n) :
    ∃ a b : ℂ, ∀ z : ℂ, (A - diagonal (Function.update d i z) * U).det = a + z * b := by
  let B := A - diagonal d * U
  refine ⟨(B.updateRow i (A i)).det, (B.updateRow i (-(U i))).det, ?_⟩
  intro z
  rw [row_update_sub, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]

private lemma affine_two_values (a b c e : ℂ)
    (hp : a + 1 * b = 1 + (c + 1 * e))
    (hm : a + -1 * b = 1 + (c + -1 * e)) (z : ℂ) :
    a + z * b = 1 + (c + z * e) := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  linear_combination (1 + z) * hp + (1 - z) * hm

private lemma detLaw_step (d : Fin n → ℂ) (i : Fin n)
    (hp : DetLaw U (Function.update d i 1))
    (hm : DetLaw U (Function.update d i (-1))) : DetLaw U d := by
  obtain ⟨a, b, h1⟩ := det_affine 1 U d i
  obtain ⟨c, e, h0⟩ := det_affine 0 U d i
  have he (z : ℂ) : DetLaw U (Function.update d i z) ↔
      a + z * b = 1 + (c + z * e) := by
    unfold DetLaw
    rw [h1 z, h0 z]
  have h := (he (d i)).mpr (affine_two_values a b c e ((he 1).mp hp) ((he (-1)).mp hm) (d i))
  rwa [Function.update_eq_self] at h

private lemma detLaw_partial (hn : 0 < n) (h : S U = cyclicFamily n)
    (s : Finset (Fin n)) :
    ∀ d : Fin n → ℂ, (∀ j ∉ s, ‖d j‖ = 1) → DetLaw U d := by
  induction s using Finset.induction_on with
  | empty =>
    intro d hd
    exact detLaw_unit hn h d (fun j => hd j (Finset.notMem_empty j))
  | insert i s _ ih =>
    intro d hd
    have hu (z : ℂ) (hz : ‖z‖ = 1) : DetLaw U (Function.update d i z) := by
      apply ih
      intro j hj
      by_cases he : j = i
      · subst j
        rw [Function.update_self]
        exact hz
      · rw [Function.update_of_ne he]
        exact hd j (fun hj' => (Finset.mem_insert.mp hj').elim he hj)
    exact detLaw_step d i (hu 1 norm_one) (hu (-1) (by rw [norm_neg, norm_one]))

private lemma detLaw_all (hn : 0 < n) (h : S U = cyclicFamily n)
    (d : Fin n → ℂ) : DetLaw U d :=
  detLaw_partial hn h Finset.univ d (fun j hj => (hj (Finset.mem_univ j)).elim)

-- If each restricted row is nonzero, avoid the kernels of all these rows at once.
private lemma supported_vector (s : Set (Fin n))
    (hs : ∀ i ∈ s, ∃ j ∈ s, U i j ≠ 0) :
    ∃ x : Fin n → ℂ, (∀ i ∉ s, x i = 0) ∧ ∀ i ∈ s, (U *ᵥ x) i ≠ 0 := by
  let p : Submodule ℂ (Fin n → ℂ) :=
    Submodule.pi (R := ℂ) (φ := fun _ : Fin n => ℂ) sᶜ (fun _ => ⊥)
  let f : s → Module.Dual ℂ (Fin n → ℂ) := fun i =>
    LinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i.val ∘ₗ U.mulVecLin
  have hev (i : s) (x : Fin n → ℂ) : f i x = (U *ᵥ x) i.val := rfl
  have hex (i : s) : ∃ x ∈ p, f i x ≠ 0 := by
    obtain ⟨j, hj, hij⟩ := hs i.val i.property
    refine ⟨Pi.single j 1, ?_, ?_⟩
    · change ∀ k ∉ s, (Pi.single j 1 : Fin n → ℂ) k = 0
      intro k hk
      exact Pi.single_eq_of_ne (fun e : k = j => hk (e.symm ▸ hj)) _
    · rw [hev, Matrix.mulVec_single_one, Matrix.col_apply]
      exact hij
  obtain ⟨x, hx, hfx⟩ :=
    Module.Dual.exists_forall_mem_ne_zero_of_forall_exists p f hex
  change ∀ i ∉ s, x i = 0 at hx
  refine ⟨x, hx, ?_⟩
  intro i hi
  exact hfx ⟨i, hi⟩

private lemma fixed_vector_zero {d : Fin n → ℂ} (h : DetLaw U d)
    (j : Fin n) (hj : d j = 0) {x : Fin n → ℂ}
    (hx : (diagonal d * U) *ᵥ x = x) : x = 0 := by
  have hz : (0 - diagonal d * U).det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero j
    intro k
    rw [Matrix.sub_apply, Matrix.zero_apply, Matrix.diagonal_mul, hj, zero_mul, sub_self]
  have hd : (1 - diagonal d * U).det ≠ 0 := by
    unfold DetLaw at h
    rw [h, hz, add_zero]
    exact one_ne_zero
  apply Matrix.eq_zero_of_mulVec_eq_zero hd
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hx, sub_self]

-- Any nonempty principal submatrix with no zero row must use every index.
private def ForcesFull (U : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ s : Set (Fin n), (∀ i ∈ s, ∃ j ∈ s, U i j ≠ 0) → ∀ i ∈ s, ∀ j, j ∈ s

private lemma forcesFull_of_family (hn : 0 < n) (h : S U = cyclicFamily n) :
    ForcesFull U := by
  intro s hs i hi j
  by_contra hj
  obtain ⟨x, hx, hUx⟩ := supported_vector s hs
  let d : Fin n → ℂ := fun k => x k / (U *ᵥ x) k
  have hd (k : Fin n) (hk : k ∉ s) : d k = 0 := by
    dsimp only [d]
    rw [hx k hk, zero_div]
  have hfix : (diagonal d * U) *ᵥ x = x := by
    rw [← Matrix.mulVec_mulVec]
    funext k
    rw [Matrix.mulVec_diagonal]
    by_cases hk : k ∈ s
    · exact div_mul_cancel₀ _ (hUx k hk)
    · rw [hd k hk, zero_mul, hx k hk]
  have hx0 := fixed_vector_zero (detLaw_all hn h d) j (hd j hj) hfix
  apply hUx i hi
  rw [hx0, Matrix.mulVec_zero, Pi.zero_apply]

private lemma unitary_det_norm (hU : U ∈ unitaryGroup (Fin n) ℂ) : ‖U.det‖ = 1 :=
  CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hU)

private lemma rows_nonzero (hU : U ∈ unitaryGroup (Fin n) ℂ) (i : Fin n) :
    ∃ j, U i j ≠ 0 := by
  by_contra! hz
  exact unit_norm_nonzero (unitary_det_norm hU) (Matrix.det_eq_zero_of_row_eq_zero i hz)

-- The range of any choice of one nonzero entry per row has no zero row.
private lemma selection_surjective (h : ForcesFull U) {f : Fin n → Fin n}
    (hf : ∀ i, U i (f i) ≠ 0) : Function.Surjective f := by
  have hc : ∀ i ∈ Set.range f, ∃ j ∈ Set.range f, U i j ≠ 0 :=
    fun i _ => ⟨f i, ⟨i, rfl⟩, hf i⟩
  intro j
  exact h (Set.range f) hc (f j) ⟨j, rfl⟩ j

-- Replacing one choice must still give a surjection.
private lemma selection_unique (h : ForcesFull U) {f : Fin n → Fin n}
    (hf : ∀ i, U i (f i) ≠ 0) (hinj : Function.Injective f) (i j : Fin n) :
    U i j ≠ 0 ↔ f i = j := by
  constructor
  · intro hij
    have hg (k : Fin n) : U k (Function.update f i j k) ≠ 0 := by
      by_cases hk : k = i
      · subst k
        rw [Function.update_self]
        exact hij
      · rw [Function.update_of_ne hk]
        exact hf k
    obtain ⟨k, hk⟩ := selection_surjective h (f := Function.update f i j) hg (f i)
    by_cases he : k = i
    · subst k
      rw [Function.update_self] at hk
      exact hk.symm
    · rw [Function.update_of_ne he] at hk
      exact (he (hinj hk)).elim
  · intro he
    rw [← he]
    exact hf i

private lemma selection_cycle (h : ForcesFull U) (p : Equiv.Perm (Fin n))
    (hp : ∀ i, U i (p i) ≠ 0) : p.IsCycleOn Set.univ := by
  refine ⟨Set.bijOn_univ.mpr p.bijective, ?_⟩
  intro x _ y _
  let s : Set (Fin n) := {i | p.SameCycle x i}
  have hc : ∀ i ∈ s, ∃ j ∈ s, U i j ≠ 0 := by
    intro i hi
    change p.SameCycle x i at hi
    exact ⟨p i, hi.apply_right, hp i⟩
  exact h s hc x (Equiv.Perm.SameCycle.refl p x) y

private lemma support_of_family (hn : 0 < n) (hU : U ∈ unitaryGroup (Fin n) ℂ)
    (he : S U = cyclicFamily n) :
    ∃ σ : Equiv.Perm (Fin n), σ.IsCycleOn Set.univ ∧ ∀ i j, U i j ≠ 0 ↔ i = σ j := by
  have h := forcesFull_of_family hn he
  choose f hf using rows_nonzero hU
  have hb : Function.Bijective f :=
    Finite.surjective_iff_bijective.mp (selection_surjective h hf)
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective f hb
  refine ⟨p⁻¹, (selection_cycle h p hf).inv, ?_⟩
  intro i j
  rw [Equiv.Perm.eq_inv_iff_eq]
  exact selection_unique h hf hb.1 i j

-- In the opposite direction the inverse cycle carries such a set into itself.
private lemma forcesFull_twist (σ : Equiv.Perm (Fin n)) (hc : σ.IsCycleOn Set.univ)
    (hu : ∀ i j, U i j ≠ 0 ↔ i = σ j) (d : Fin n → ℂ) :
    ForcesFull (diagonal d * U) := by
  intro s hs i hi j
  have hm : Set.MapsTo (⇑(σ⁻¹)) s s := by
    intro k hk
    obtain ⟨l, hl, hkl⟩ := hs k hk
    have hne : U k l ≠ 0 := by
      intro hz
      apply hkl
      rw [Matrix.diagonal_mul, hz, mul_zero]
    have he : σ⁻¹ k = l := Equiv.Perm.inv_eq_iff_eq.mpr ((hu k l).mp hne)
    rw [he]
    exact hl
  obtain ⟨m, he⟩ := Equiv.Perm.IsCycleOn.exists_pow_eq' Set.finite_univ hc.inv
    (Set.mem_univ i) (Set.mem_univ j)
  rw [← he]
  exact hm.perm_pow m hi

private lemma minor_vanishes (h : ForcesFull M) (s : Finset (Fin n))
    (hs : 0 < s.card) (hlt : s.card < n) :
    (M.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det = 0 := by
  by_contra hne
  have hr : ∀ i ∈ s, ∃ j ∈ s, M i j ≠ 0 := by
    intro i hi
    by_contra! hz
    apply hne
    apply Matrix.det_eq_zero_of_row_eq_zero (⟨i, hi⟩ : s)
    intro j
    exact hz j.val j.property
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hs
  have he : s = Finset.univ := Finset.eq_univ_of_forall (h (s : Set (Fin n)) hr i hi)
  rw [he, Finset.card_fin] at hlt
  omega

private lemma middle_coeff_zero (h : ForcesFull M) {k : ℕ} (hk : 0 < k) (hlt : k < n) :
    M.charpoly.coeff k = 0 := by
  have he := Matrix.charpoly_coeff_eq_sum_minors M (n - k)
    (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin, show n - (n - k) = k by omega] at he
  rw [he]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro s hs
  have hcard := (Finset.mem_powersetCard.mp hs).2
  exact minor_vanishes h s (by omega) (by omega)

-- The negative of the constant coefficient is the common nth power.
private noncomputable def cycleValue (M : Matrix (Fin n) (Fin n) ℂ) : ℂ := -(-M).det

private lemma charpoly_of_forcesFull (hn : 0 < n) (h : ForcesFull M) :
    M.charpoly = X ^ n - C (cycleValue M) := by
  apply Polynomial.ext
  intro k
  rw [coeff_sub, coeff_X_pow, coeff_C]
  by_cases h0 : k = 0
  · subst k
    rw [if_neg (show 0 ≠ n by omega), if_pos rfl, cycleValue, zero_sub, neg_neg,
      coeff_zero_eq_eval_zero, Matrix.eval_charpoly, map_zero, zero_sub]
  rw [if_neg h0, sub_zero]
  by_cases he : k = n
  · rw [if_pos he, he]
    have hm := M.charpoly_monic.coeff_natDegree
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hm
    exact hm
  rw [if_neg he]
  by_cases hlt : k < n
  · exact middle_coeff_zero h (by omega) hlt
  apply coeff_eq_zero_of_natDegree_lt
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  omega

private lemma cycleValue_twist (U : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) :
    cycleValue (diagonal d * U) = (∏ i, d i) * cycleValue U := by
  unfold cycleValue
  rw [← Matrix.mul_neg (diagonal d) U, Matrix.det_mul, Matrix.det_diagonal, mul_neg]

private lemma cycleValue_norm (hU : U ∈ unitaryGroup (Fin n) ℂ) : ‖cycleValue U‖ = 1 := by
  rw [cycleValue, norm_neg, Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, unitary_det_norm hU]

private lemma twisted_norm (hU : U ∈ unitaryGroup (Fin n) ℂ)
    (d : Fin n → ℂ) (hd : ∀ i, ‖d i‖ = 1) :
    ‖cycleValue (diagonal d * U)‖ = 1 := by
  rw [cycleValue_twist, norm_mul, norm_prod, cycleValue_norm hU, mul_one]
  exact Finset.prod_eq_one (fun i _ => hd i)

private lemma spectrum_in_family (hn : 0 < n) (h : ForcesFull M)
    (hb : ‖cycleValue M‖ = 1) : spectrum ℂ M ∈ cyclicFamily n := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (cycleValue M) hn
  have han : ‖a‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg a) hn.ne').mp
    rw [← norm_pow, ha, hb]
  have hw := Complex.isPrimitiveRoot_exp n hn.ne'
  refine ⟨a, _, han, hw, ?_⟩
  apply spectrum_of_binomial hn (unit_norm_nonzero han) hw
  rw [ha]
  exact charpoly_of_forcesFull hn h

-- One free diagonal entry suffices to prescribe the product of all entries.
private lemma prescribe_value (hn : 0 < n) (hU : U ∈ unitaryGroup (Fin n) ℂ)
    (b : ℂ) (hb : ‖b‖ = 1) :
    ∃ d : Fin n → ℂ, (∀ i, ‖d i‖ = 1) ∧ cycleValue (diagonal d * U) = b := by
  let i : Fin n := ⟨0, hn⟩
  let d : Fin n → ℂ := fun j => if j = i then b / cycleValue U else 1
  refine ⟨d, ?_, ?_⟩
  · intro j
    dsimp only [d]
    by_cases hj : j = i
    · rw [if_pos hj, norm_div, hb, cycleValue_norm hU, div_one]
    · rw [if_neg hj, norm_one]
  · have he : (∏ j, d j) = b / cycleValue U :=
      Fintype.prod_ite_eq' i (fun _ => b / cycleValue U)
    rw [cycleValue_twist, he, div_mul_cancel₀ _ (unit_norm_nonzero (cycleValue_norm hU))]

private lemma family_of_support (hn : 0 < n) (hU : U ∈ unitaryGroup (Fin n) ℂ)
    (σ : Equiv.Perm (Fin n)) (hc : σ.IsCycleOn Set.univ)
    (hu : ∀ i j, U i j ≠ 0 ↔ i = σ j) : S U = cyclicFamily n := by
  apply Set.ext
  intro s
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact spectrum_in_family hn (forcesFull_twist σ hc hu d) (twisted_norm hU d hd)
  · rintro ⟨a, w, ha, hw, rfl⟩
    obtain ⟨d, hd, he⟩ := prescribe_value hn hU (a ^ n) (by rw [norm_pow, ha, one_pow])
    refine ⟨d, hd, ?_⟩
    symm
    apply spectrum_of_binomial hn (unit_norm_nonzero ha) hw
    rw [charpoly_of_forcesFull hn (forcesFull_twist σ hc hu d), he]

theorem main_proof :
    ∀ n : ℕ, 0 < n → ∀ U ∈ unitaryGroup (Fin n) ℂ,
      (S U = cyclicFamily n ↔
        ∃ σ : Equiv.Perm (Fin n), σ.IsCycleOn Set.univ ∧ ∀ i j, U i j ≠ 0 ↔ i = σ j) := by
  intro n hn U hU
  constructor
  · exact support_of_family hn hU
  · rintro ⟨σ, hc, hu⟩
    exact family_of_support hn hU σ hc hu

end OMA.S_mo_118478_c2

theorem OMA.solution : type_of% @OMA.S_mo_118478_c2.main := OMA.S_mo_118478_c2.main_proof
