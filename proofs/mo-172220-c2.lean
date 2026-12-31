import OMAStatements.S_mo_172220_c2
namespace OMA.P_mo_172220_c2
abbrev K := ZMod 2
abbrev A := FreeAlgebra K (Fin 2)

/-- upper triangular representation carrying the right Fox derivative -/
noncomputable def rep (s : Fin 2) : A →ₐ[K] Matrix (Fin 2) (Fin 2) A :=
  FreeAlgebra.lift K fun t => !![FreeAlgebra.ι K t, if t = s then 1 else 0; 0, 0]

noncomputable def ep : A →ₐ[K] K := FreeAlgebra.lift K fun _ => 0

lemma rep_shape (s : Fin 2) (a : A) :
    rep s a 0 0 = a ∧ rep s a 1 0 = 0 ∧ rep s a 1 1 = algebraMap K A (ep a) := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp [Matrix.algebraMap_matrix_apply]
  | grade1 x => simp [rep, ep]
  | _ => simp [Matrix.mul_apply, *]

noncomputable def D (s : Fin 2) : A →ₗ[K] A :=
  Matrix.entryLinearMap K A 0 1 ∘ₗ (rep s).toLinearMap

lemma D_mul (s : Fin 2) (a b : A) : D s (a * b) = a * D s b + ep b • D s a := by
  simp [D, Matrix.mul_apply, rep_shape, Algebra.smul_def, Algebra.commutes]

lemma D_iota (s t : Fin 2) : D s (FreeAlgebra.ι K t) = if t = s then 1 else 0 := by
  simp [D, rep]

lemma ep_iota (t : Fin 2) : ep (FreeAlgebra.ι K t) = 0 := by simp [ep]

/-- the filtration by powers of the augmentation ideal -/
noncomputable abbrev M (N : ℕ) : Ideal A := RingHom.ker ep ^ N

lemma D_mem (t : Fin 2) {N : ℕ} {a : A} (ha : a ∈ M (N + 1)) : D t a ∈ M N :=
  Submodule.mul_induction_on ha
    (fun x hx y hy => by
      rw [D_mul, show ep y = 0 from hy, zero_smul, add_zero]
      exact Ideal.mul_mem_right _ _ hx)
    fun x y hx hy => by rw [map_add]; exact add_mem hx hy

/-- the fundamental formula of Fox calculus -/
lemma fox (a : A) : a = ep a • 1 + D 0 a * FreeAlgebra.ι K 0 + D 1 a * FreeAlgebra.ι K 1 := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp [D, Algebra.algebraMap_eq_smul_one]
  | grade1 x => fin_cases x <;> simp [D_iota, ep_iota]
  | mul a b ha hb =>
    have h : a * b = ep b • a + a * D 0 b * FreeAlgebra.ι K 0 + a * D 1 b * FreeAlgebra.ι K 1 := by
      conv_lhs => rw [hb]
      simp [mul_add, mul_assoc]
    refine h.trans ?_
    nth_rw 1 [ha]
    simp [D_mul, add_mul, smul_add, smul_smul, mul_comm]
    abel
  | add a b ha hb =>
    conv_lhs => rw [ha, hb]
    simp [add_smul, add_mul]
    abel

noncomputable abbrev J {n : ℕ} (f : Fin n → A) (N : ℕ) : Ideal A := (Ideal.span (Set.range f) ⊔ M N) * ⊤

lemma le_J {n : ℕ} (f : Fin n → A) (N : ℕ) : M N ≤ J f N := fun x hx =>
  mul_one x ▸ Ideal.mul_mem_mul (Submodule.mem_sup_right hx) trivial

lemma mem_J {n : ℕ} (f : Fin n → A) (N : ℕ) (i : Fin n) : f i ∈ J f N :=
  mul_one (f i) ▸ Ideal.mul_mem_mul (Submodule.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)) trivial

noncomputable def T (Q : Ideal A) : A →ₗ[K] K × (A ⧸ Q) × (A ⧸ Q) :=
  ep.toLinearMap.prod ((Q.mkQ.restrictScalars K ∘ₗ D 0).prod (Q.mkQ.restrictScalars K ∘ₗ D 1))

lemma Tz {Q : Ideal A} {a : A} (h : ep a = 0) (h' : ∀ t, D t a ∈ Q) : T Q a = 0 := by
  simp [T, h, h', Submodule.Quotient.mk_eq_zero]

lemma fin (N : ℕ) (Q : Ideal A) (h : M N ≤ Q) : Module.Finite K (A ⧸ Q) := by
  induction N generalizing Q with
  | zero =>
    have : Subsingleton (A ⧸ Q) :=
      Submodule.Quotient.subsingleton_iff.2 (top_le_iff.1 (Ideal.one_eq_top.ge.trans h))
    infer_instance
  | succ N ih =>
    have := ih (M N) le_rfl
    have : Module.Finite K (A ⧸ LinearMap.ker (T (M N))) :=
      Module.Finite.equiv (T (M N)).quotKerEquivRange.symm
    refine Module.Finite.of_surjective ((LinearMap.ker (T (M N))).liftQ (Q.mkQ.restrictScalars K)
      fun a ha => (Submodule.Quotient.mk_eq_zero Q).2 (h ?_)) fun y => ?_
    · simp [T, Ideal.Quotient.eq_zero_iff_mem] at ha
      rw [fox a, ha.1, zero_smul, zero_add]
      exact add_mem (Ideal.mul_mem_mul ha.2.1 (ep_iota 0)) (Ideal.mul_mem_mul ha.2.2 (ep_iota 1))
    · obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ y
      exact ⟨Submodule.Quotient.mk a, rfl⟩

noncomputable def c {n : ℕ} (f : Fin n → A) (N : ℕ) : ℕ := Module.finrank K (A ⧸ J f N)

/-- the Golod-Shafarevich recursion -/
lemma rec_c {n : ℕ} (f : Fin n → A) (s : ℕ) (hf : ∀ i, f i ∈ M (s + 1)) (N : ℕ) :
    1 + 2 * c f N ≤ c f (N + 1) + n * c f (N - s) := by
  have := fin _ _ (le_J f N)
  have := fin _ _ (le_J f (N + 1))
  have := fin _ _ (le_J f (N - s))
  have hf0 : ∀ i, ep (f i) = 0 := fun i => Ideal.pow_le_self s.succ_ne_zero (hf i)
  have hJM : J f (N - s) * M s ≤ J f N := by
    simp only [J, Ideal.mul_assoc, Ideal.top_mul, Ideal.sup_mul, ← Ideal.IsTwoSided.pow_add, Ideal.mul_top]
    exact sup_le_sup (Ideal.mul_mono_right le_top) (Ideal.pow_le_pow_right (by omega))
  have hk : ∀ i, (J f (N - s)).restrictScalars K ≤
      LinearMap.ker (T (J f N) ∘ₗ LinearMap.mulRight K (f i)) := fun i a ha =>
    LinearMap.mem_ker.2 (Tz (a := a * f i) (by simp [hf0]) fun t => by
      rw [D_mul, hf0, zero_smul, add_zero]
      exact hJM (Ideal.mul_mem_mul (show a ∈ J f (N - s) from ha) (D_mem t (hf i))))
  let P : (Fin n → A ⧸ J f (N - s)) →ₗ[K] K × (A ⧸ J f N) × (A ⧸ J f N) :=
    LinearMap.lsum K (fun _ => A ⧸ J f (N - s)) K fun i => ((J f (N - s)).restrictScalars K).liftQ _ (hk i)
  have hTs : Function.Surjective (T (J f N)) := by
    rintro ⟨z, p, q⟩
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ p
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ q
    refine ⟨z • 1 + p * FreeAlgebra.ι K 0 + q * FreeAlgebra.ι K 1, ?_⟩
    have h1 : ∀ s, D s 1 = 0 := by simp [D]
    simp [T, h1, D_mul, D_iota, ep_iota]
  have hJ : (J f (N + 1)).restrictScalars K ≤ LinearMap.ker ((LinearMap.range P).mkQ ∘ₗ T (J f N)) := by
    intro x (hx : x ∈ J f (N + 1))
    refine Submodule.mul_induction_on hx (fun u hu v _ => ?_) fun x y hx hy => add_mem hx hy
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 hy
    have hz' := Ideal.mul_mem_right v _ hz
    rw [add_mul]
    refine add_mem ?_ (LinearMap.mem_ker.2 (by
      rw [LinearMap.comp_apply, Tz (Ideal.pow_le_self N.succ_ne_zero hz') fun t => le_J f N (D_mem t hz'),
        map_zero]))
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    rw [Finset.sum_mul, map_sum]
    refine sum_mem fun i _ => ?_
    change T (J f N) (a i * f i * v) ∈ _
    have hv : T (J f N) (a i * f i * v) = ep v • T (J f N) (a i * f i) := by
      rw [← map_smul, ← sub_eq_zero, ← map_sub]
      exact Tz (by simp [hf0]) fun t => by
        rw [map_sub, D_mul, map_smul, add_sub_cancel_right]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ (a i) (mem_J f N i))
    rw [hv]
    exact Submodule.smul_mem _ _ ⟨Pi.single i (Submodule.Quotient.mk (a i)), LinearMap.lsum_piSingle ..⟩
  have h1 : Module.finrank K (_ ⧸ LinearMap.range P) ≤ c f (N + 1) :=
    LinearMap.finrank_le_finrank_of_surjective (f := ((J f (N + 1)).restrictScalars K).liftQ _ hJ) fun y =>
      let ⟨a, h⟩ := (Submodule.mkQ_surjective _).comp hTs y
      ⟨Submodule.Quotient.mk a, h⟩
  have h2 : Module.finrank K (LinearMap.range P) ≤ n * c f (N - s) :=
    (LinearMap.finrank_range_le P).trans_eq (by simp [c, Module.finrank_pi_fintype])
  have h3 : Module.finrank K (K × (A ⧸ J f N) × (A ⧸ J f N)) = 1 + 2 * c f N := by simp [c, two_mul]
  have h4 := Submodule.finrank_quotient_add_finrank (LinearMap.range P)
  omega

lemma le_c {n : ℕ} (f : Fin n → A) (hf : ∀ i, f i ∈ M (4 * n + 1)) (N : ℕ) : N ≤ c f N := by
  have c0 : c f 0 = 0 := by
    have : Subsingleton (A ⧸ J f 0) :=
      Submodule.Quotient.subsingleton_iff.2 (top_le_iff.1 (Ideal.one_eq_top.ge.trans (le_J f 0)))
    exact Module.finrank_zero_of_subsingleton
  have h2 : 2 * n * 2 ^ (4 * n) ≤ 3 ^ (4 * n) := by
    rw [pow_mul, pow_mul]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_pow (by decide) n)).trans
      (by rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) n)
  have grow : ∀ N, 3 * c f N + 1 ≤ 2 * c f (N + 1) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      have key : ∀ t, 3 ^ t * c f (N - t) ≤ 2 ^ t * c f N := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          have : 3 * c f (N - (t + 1)) ≤ 2 * c f (N - t) := by
            rcases Nat.lt_or_ge t N with h | h
            · have := ih (N - (t + 1)) (by omega)
              rw [show N - (t + 1) + 1 = N - t by omega] at this
              omega
            · simp [show N - (t + 1) = 0 by omega, c0]
          rw [pow_succ, pow_succ]
          nlinarith [Nat.mul_le_mul_left (3 ^ t) this]
      have := rec_c f (4 * n) hf N
      have : 2 * n * c f (N - 4 * n) ≤ c f N :=
        Nat.le_of_mul_le_mul_left (c := 3 ^ (4 * n)) (by
          nlinarith [Nat.mul_le_mul_left (2 * n) (key (4 * n)), Nat.mul_le_mul_right (c f N) h2])
          (by positivity)
      linarith
  induction N with
  | zero => simp
  | succ N ih => have := grow N; omega

noncomputable def phi (Q : Ideal A) [Q.IsTwoSided] {N : ℕ} (h : M N ≤ Q) : FreeGroup (Fin 2) →* (A ⧸ Q)ˣ :=
  FreeGroup.lift fun t => (IsNilpotent.isUnit_one_add (r := Ideal.Quotient.mk Q (FreeAlgebra.ι K t))
    ⟨N, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (h (Ideal.pow_mem_pow (ep_iota t) N))⟩).unit

lemma phi_of (Q : Ideal A) [Q.IsTwoSided] {N : ℕ} (h : M N ≤ Q) (t : Fin 2) :
    (phi Q h (FreeGroup.of t) : A ⧸ Q) = 1 + Ideal.Quotient.mk Q (FreeAlgebra.ι K t) := by
  simp [phi]

lemma phi_factor {Q Q' : Ideal A} [Q.IsTwoSided] [Q'.IsTwoSided] (hQ : Q ≤ Q') {N N' : ℕ} (h : M N ≤ Q)
    (h' : M N' ≤ Q') (g : FreeGroup (Fin 2)) :
    Ideal.Quotient.factor hQ (phi Q h g : A ⧸ Q) = (phi Q' h' g : A ⧸ Q') :=
  congrArg Units.val (DFunLike.congr_fun (show (Units.map (Ideal.Quotient.factor hQ : A ⧸ Q →* A ⧸ Q')).comp
    (phi Q h) = phi Q' h' by ext t; simp [phi_of]) g)

/-- normal subgroups generated by `n` elements deep in the filtration have infinite index -/
lemma infinite_index {n : ℕ} (g : Fin n → FreeGroup (Fin 2))
    (hg : ∀ i, phi (M (4 * n + 1)) le_rfl (g i) = 1) :
    ¬ (Subgroup.normalClosure (Set.range g)).FiniteIndex := by
  intro hfin
  set R := Subgroup.normalClosure (Set.range g)
  let N := 4 * n + 1 + R.index
  have hle : M N ≤ M (4 * n + 1) := Ideal.pow_le_pow_right (by omega)
  choose f hf using fun i => Ideal.Quotient.mk_surjective ((phi (M N) le_rfl (g i) : A ⧸ M N) - 1)
  have hfM : ∀ i, f i ∈ M (4 * n + 1) := fun i => Ideal.Quotient.eq_zero_iff_mem.1 (by
    simpa [phi_factor hle le_rfl le_rfl, hg] using congrArg (Ideal.Quotient.factor hle) (hf i))
  have hJ : M N ≤ J f N := le_J f N
  have hR : R ≤ (phi (J f N) hJ).ker := Subgroup.normalClosure_le_normal (Set.range_subset_iff.2 fun i =>
    MonoidHom.mem_ker.2 (Units.ext (by
      have := congrArg (Ideal.Quotient.factor hJ) (hf i)
      rw [Ideal.Quotient.factor_mk, map_sub, phi_factor hJ le_rfl hJ, Ideal.Quotient.eq_zero_iff_mem.2 (mem_J f N i),
        map_one] at this
      exact sub_eq_zero.1 this.symm)))
  let F := MonoidAlgebra.lift K (A ⧸ J f N) _ ((Units.coeHom _).comp (QuotientGroup.lift R _ hR))
  have hF : F.comp (FreeAlgebra.lift K fun t => MonoidAlgebra.of K _ (FreeGroup.of t : _ ⧸ R) - 1) =
      Ideal.Quotient.mkₐ K (J f N) := by
    ext t
    simp [F, phi_of]
  have := Fintype.ofFinite (FreeGroup (Fin 2) ⧸ R)
  have h1 := LinearMap.finrank_le_finrank_of_surjective (f := F.toLinearMap) fun y => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ y
    exact ⟨_, DFunLike.congr_fun hF a⟩
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis _ _), ← Nat.card_eq_fintype_card] at h1
  have h2 : c f N ≤ R.index := h1
  have := le_c f hfM N
  omega

lemma neg (n : ℕ) (H : ∀ d : ℕ, 0 < d → ∃ u : Fin n → Fin d → FreeGroup (Fin 2), ∀ j k : Fin d, j < k →
    (Subgroup.normalClosure (Set.range fun i : Fin n => (u i j)⁻¹ * u i k)).FiniteIndex) : False := by
  have := fin _ _ (le_refl (M (4 * n + 1)))
  have : Finite (A ⧸ M (4 * n + 1)) := Module.finite_of_finite K
  let X := Fin n → (A ⧸ M (4 * n + 1))ˣ
  have := Fintype.ofFinite X
  obtain ⟨u, hu⟩ := H (Fintype.card X + 1) (by omega)
  obtain ⟨j, k, hjk, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (β := X)
    (fun j i => phi (M (4 * n + 1)) le_rfl (u i j)) (by simp)
  wlog h : j < k generalizing j k
  · exact this k j hjk.symm he.symm (by omega)
  exact infinite_index _ (fun i => by
    rw [map_mul, map_inv, show phi _ le_rfl (u i j) = phi _ le_rfl (u i k) from congrFun he i,
      inv_mul_cancel]) (hu j k h)

end OMA.P_mo_172220_c2

theorem OMA.solution : type_of% @OMA.S_mo_172220_c2.main := by
  refine ⟨fun H => OMA.P_mo_172220_c2.neg 3 fun d hd => ?_, fun ⟨n, _, H⟩ => OMA.P_mo_172220_c2.neg n H⟩
  obtain ⟨u, v, w, h⟩ := H d hd
  refine ⟨![u, v, w], fun j k hjk => ?_⟩
  convert h j k hjk using 2
  ext x
  simp [Fin.exists_fin_succ, eq_comm]
