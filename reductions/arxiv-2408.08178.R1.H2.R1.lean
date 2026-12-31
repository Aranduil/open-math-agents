import OMAReductions.R_arxiv_2408_08178_R1
import Mathlib

/-!
# A traceless spectral criterion for the matrix coefficient problem

Source: Dasgupta and Kakde, arXiv:2408.08178, Conjecture 1.2
Credit: @kumagi

We use a maximal rank specialization, proving a simultaneous kernel
restriction in the spirit of Theorem 2.2. We then normalize and remove
the trace. The spectral criterion is reversible for any rational subspace.
-/

namespace OMA.R_arxiv_2408_08178_R1_H2_R1
open OMA.S_arxiv_2408_08178
open LinearMap Matrix Module
open scoped Classical Matrix

/-- A maximal pencil member controls every pair of left and right
null vectors at once. We prove this for rectangular maps. -/
def H1 : Prop :=
  ∀ (F X Y : Type) [Field F] [Infinite F] [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] (A B : X →ₗ[F] Y),
    (∀ t : F, finrank F (LinearMap.range (B - t • A)) ≤ finrank F (LinearMap.range A)) →
    ∀ w : Y →ₗ[F] F, (∀ z, w (A z) = 0) → ∀ v, A v = 0 → w (B v) = 0

theorem pencil : H1 := by
  intro F X Y _ _ _ _ _ _ _ A B maximal w left v right
  by_contra bad
  obtain ⟨s,hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨Q,hQ⟩ := LinearMap.exists_extend s
  let P := Q - w.smulRight ((w (B v))⁻¹ • Q (B v))
  have kill : P (B v) = 0 := by simp [P,smul_smul,bad]
  have lift (y : LinearMap.range A) : A (P y) = y := by
    have yw : w y = 0 := by
      obtain ⟨u,hu⟩ := y.property
      rw [← hu,left]
    have eq : Q y = s y := LinearMap.congr_fun hQ y
    have e : A (s y) = y := congrArg Subtype.val (LinearMap.congr_fun hs y)
    simp [P,yw,eq,e]
  let E : Module.End F Y := B.comp P
  obtain ⟨t,ht⟩ := E.finite_hasEigenvalue.exists_notMem
  let C : Module.End F Y := E - t • 1
  have inj : Function.Injective C := by
    apply LinearMap.ker_eq_bot.mp
    by_contra ne
    apply ht
    apply Module.End.hasEigenvalue_iff.mpr
    rwa [Module.End.eigenspace_def]
  let D := B - t • A
  let J := C.comp (LinearMap.range A).subtype
  have ji : Function.Injective J := fun _ _ e => Subtype.ext (inj e)
  have sub : LinearMap.range J ≤ LinearMap.range D := by
    rintro _ ⟨y,rfl⟩
    exact ⟨P y,by simp [D,J,C,E,lift]⟩
  have eq : LinearMap.range J = LinearMap.range D := by
    apply Submodule.eq_of_le_of_finrank_le sub
    rw [LinearMap.finrank_range_of_inj ji]
    exact maximal t
  have bv : B v ∈ LinearMap.range D := ⟨v,by simp [D,right]⟩
  have cb : C (B v) ∈ LinearMap.range D := by
    have e : C (B v) = -(t • B v) := by simp [C,E,kill]
    rw [e]
    exact (LinearMap.range D).neg_mem ((LinearMap.range D).smul_mem t bv)
  rw [← eq] at cb
  obtain ⟨y,hy⟩ := cb
  have e : (y : Y) = B v := inj hy
  obtain ⟨u,hu⟩ := y.property
  exact bad ((hu.trans e) ▸ left u)

variable {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}

private lemma expand (M : Matrix (Fin n) (Fin n) K) (w v : Fin n → ℚ) :
    (algebraMap ℚ K ∘ w) ⬝ᵥ M *ᵥ (algebraMap ℚ K ∘ v) =
    ∑ i, ∑ j, algebraMap ℚ K (w i) * M i j * algebraMap ℚ K (v j) := by
  simp only [dotProduct,mulVec,Function.comp_apply,Finset.mul_sum,mul_assoc]

private lemma apply_coeff (M : Matrix (Fin n) (Fin n) K) (f : K →ₗ[ℚ] ℚ)
    (w v : Fin n → ℚ) :
    f ((algebraMap ℚ K ∘ w) ⬝ᵥ M *ᵥ (algebraMap ℚ K ∘ v)) = w ⬝ᵥ (M.map f) *ᵥ v := by
  have e (a : ℚ) (x : K) : f (algebraMap ℚ K a * x) = a * f x := by
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  have er (x : K) (a : ℚ) : f (x * algebraMap ℚ K a) = f x * a := by rw [mul_comm,e,mul_comm]
  simp only [dotProduct,mulVec,Function.comp_apply,map_sum,e,er,Matrix.map_apply]

/-- Every left and right null pair of the same maximal specialization
annihilates the original matrix over K. -/
theorem kernel_rectangle (h : H1) (M : Matrix (Fin n) (Fin n) K) (f : K →ₗ[ℚ] ℚ)
    (maximal : ∀ g : K →ₗ[ℚ] ℚ,
      finrank ℚ (LinearMap.range (M.map g).mulVecLin) ≤
      finrank ℚ (LinearMap.range (M.map f).mulVecLin))
    (w v : Fin n → ℚ) (hw : ∀ z, w ⬝ᵥ (M.map f) *ᵥ z = 0) (hv : (M.map f) *ᵥ v = 0) :
    (algebraMap ℚ K ∘ w) ⬝ᵥ M *ᵥ (algebraMap ℚ K ∘ v) = 0 := by
  by_contra bad
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero ℚ bad
  rw [apply_coeff] at hg
  apply hg
  refine h ℚ _ _ (M.map f).mulVecLin (M.map g).mulVecLin ?_
    (dotProductEquiv ℚ (Fin n) w) hw v hv
  intro t
  have e : (M.map g).mulVecLin - t • (M.map f).mulVecLin =
      (M.map (g - t • f : K →ₗ[ℚ] ℚ)).mulVecLin := by
    have mat : M.map (g - t • f : K →ₗ[ℚ] ℚ) = M.map g - t • M.map f := by
      ext i j
      rfl
    rw [mat]
    apply LinearMap.ext
    intro z
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,mulVecLin_apply,sub_mulVec,smul_mulVec]
  rw [e]
  exact maximal _

/-- The absence of a rational zero coefficient forces an invertible
rational specialization. No transcendence hypothesis enters. -/
theorem specialization (h : H1) (M : Matrix (Fin n) (Fin n) K)
    (full : ∀ w v : Fin n → ℚ, w ≠ 0 → v ≠ 0 →
      (algebraMap ℚ K ∘ w) ⬝ᵥ M *ᵥ (algebraMap ℚ K ∘ v) ≠ 0) :
    ∃ f : K →ₗ[ℚ] ℚ, IsUnit (M.map f) := by
  let r (g : K →ₗ[ℚ] ℚ) := finrank ℚ (LinearMap.range (M.map g).mulVecLin)
  have finite : (Set.range r).Finite :=
    (Set.finite_Iic (finrank ℚ (Fin n → ℚ))).subset (by
      rintro _ ⟨g,rfl⟩
      exact LinearMap.finrank_range_le _)
  obtain ⟨_,⟨f,rfl⟩,mf⟩ := Set.exists_max_image (Set.range r) id finite (Set.range_nonempty r)
  refine ⟨f,?_⟩
  by_contra bad
  have no : ¬ Function.Injective (M.map f).mulVecLin :=
    fun ij => bad (Matrix.mulVec_injective_iff_isUnit.mp ij)
  have small : LinearMap.range (M.map f).mulVecLin < ⊤ :=
    lt_top_iff_ne_top.mpr fun eq => no
      (LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp eq))
  obtain ⟨φ,nz,le⟩ := Submodule.exists_le_ker_of_lt_top _ small
  obtain ⟨w,rfl⟩ := (dotProductEquiv ℚ (Fin n)).surjective φ
  have ds : (M.map f).det = 0 := by
    simpa [Matrix.isUnit_iff_isUnit_det] using bad
  obtain ⟨v,nv,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ds
  have nw : w ≠ 0 := fun e => nz (by rw [e,map_zero])
  exact full w v nw nv (kernel_rectangle h M f
    (fun g => mf _ ⟨g,rfl⟩) w v (fun z => le ⟨z,rfl⟩) hv)

/-- A second expression for the absence of a zero coefficient. For
every fixed nonzero rational direction the specialized images fill
the entire target space. -/
theorem transitive (M : Matrix (Fin n) (Fin n) K)
    (full : ∀ w v : Fin n → ℚ, w ≠ 0 → v ≠ 0 →
      (algebraMap ℚ K ∘ w) ⬝ᵥ M *ᵥ (algebraMap ℚ K ∘ v) ≠ 0)
    (v : Fin n → ℚ) (nv : v ≠ 0) (y : Fin n → ℚ) :
    ∃ f : K →ₗ[ℚ] ℚ, (M.map f) *ᵥ v = y := by
  let G : (K →ₗ[ℚ] ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun f => (M.map f) *ᵥ v
      map_add' := by
        intro f g
        change (M.map f + M.map g) *ᵥ v = _
        rw [add_mulVec]
      map_smul' := by
        intro c f
        change (c • M.map f) *ᵥ v = _
        rw [smul_mulVec]
        rfl }
  suffices LinearMap.range G = ⊤ from (LinearMap.range_eq_top.mp this) y
  by_contra bad
  obtain ⟨φ,nz,le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr bad)
  obtain ⟨w,rfl⟩ := (dotProductEquiv ℚ (Fin n)).surjective φ
  obtain ⟨f,u⟩ := Module.Projective.exists_dual_ne_zero ℚ
    (full w v (fun e => nz (by rw [e,map_zero])) nv)
  rw [apply_coeff] at u
  exact u (le ⟨f,rfl⟩)

private lemma normalize (M : Matrix (Fin n) (Fin n) K) (L : Submodule ℚ K)
    (mem : ∀ i j, M i j ∈ L) (sing : M.det = 0)
    (full : ∀ w v : Fin n → ℚ, w ≠ 0 → v ≠ 0 →
      (algebraMap ℚ K ∘ w) ⬝ᵥ M *ᵥ (algebraMap ℚ K ∘ v) ≠ 0)
    (f : K →ₗ[ℚ] ℚ) (unit : IsUnit (M.map f)) :
    ∃ N : Matrix (Fin n) (Fin n) K, (∀ i j, N i j ∈ L) ∧ N.det = 0 ∧ N.map f = 1 ∧
      ∀ w v : Fin n → ℚ, w ≠ 0 → v ≠ 0 →
        (algebraMap ℚ K ∘ w) ⬝ᵥ N *ᵥ (algebraMap ℚ K ∘ v) ≠ 0 := by
  let A := (M.map f)⁻¹
  let ι := algebraMap ℚ K
  let N := A.map ι * M
  refine ⟨N,?_,?_,?_,?_⟩
  · intro i j
    unfold N
    rw [Matrix.mul_apply]
    exact L.sum_mem fun k _ => by
      rw [Matrix.map_apply,← Algebra.smul_def]
      exact L.smul_mem _ (mem k j)
  · simp [N,det_mul,sing]
  · have e : N.map f = A * M.map f := by
      ext i j
      have eq (c : ℚ) (x : K) : f (ι c * x) = c * f x := by
        rw [← Algebra.smul_def,map_smul,smul_eq_mul]
      simp only [N,Matrix.map_apply,Matrix.mul_apply,map_sum,eq]
    rw [e]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp unit)
  · intro w v nw nv
    have nz : w ᵥ* A ≠ 0 := by
      intro e
      apply nw
      apply Matrix.vecMul_injective_of_isUnit (show IsUnit A from
        Matrix.isUnit_nonsing_inv_iff.mpr unit)
      simpa using e
    have eq : ι ∘ (w ᵥ* A) = (ι ∘ w) ᵥ* A.map ι := funext (ι.map_vecMul A w)
    have e := full _ _ nz nv
    change (ι ∘ (w ᵥ* A)) ⬝ᵥ M *ᵥ (ι ∘ v) ≠ 0 at e
    rw [eq,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec] at e
    exact e

private lemma apply_shift (T : Matrix (Fin n) (Fin n) K) (t : K) (g : K →ₗ[ℚ] ℚ) :
    (t • (1 : Matrix (Fin n) (Fin n) K) - T).map g = g t • 1 - T.map g := by
  ext i j
  by_cases h : i = j <;> simp [h]

private lemma shift_mem (L : Submodule ℚ K) (T : Matrix (Fin n) (Fin n) K)
    (mem : ∀ i j, T i j ∈ L) (t : K) (ht : t ∈ L) (i j : Fin n) :
    (t • (1 : Matrix (Fin n) (Fin n) K) - T) i j ∈ L := by
  apply L.sub_mem _ (mem i j)
  by_cases h : i = j <;> simp [h,ht]

/-- For any rational subspace L, a counterexample produces a traceless
matrix T with an eigenvalue t in L outside the span of the entries.
Its rational images of every direction span modulo that direction. -/
theorem center (N : Matrix (Fin n) (Fin n) K) (L : Submodule ℚ K)
    (mem : ∀ i j, N i j ∈ L) (sing : N.det = 0)
    (f : K →ₗ[ℚ] ℚ) (normal : N.map f = 1)
    (full : ∀ w v : Fin n → ℚ, w ≠ 0 → v ≠ 0 →
      (algebraMap ℚ K ∘ w) ⬝ᵥ N *ᵥ (algebraMap ℚ K ∘ v) ≠ 0) :
    ∃ t ∈ L, ∃ T : Matrix (Fin n) (Fin n) K,
      (∀ i j, T i j ∈ L) ∧ T.trace = 0 ∧
      (∀ v : Fin n → ℚ, v ≠ 0 → ∀ y : Fin n → ℚ,
        ∃ g : K →ₗ[ℚ] ℚ, ∃ c : ℚ, (T.map g) *ᵥ v + c • v = y) ∧
      (t • (1 : Matrix (Fin n) (Fin n) K) - T).det = 0 ∧
      t ∉ Submodule.span ℚ (Set.range fun ij : Fin n × Fin n => T ij.1 ij.2) := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at sing
  have nz : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  let t := (n : ℚ)⁻¹ • N.trace
  have trace_mem : N.trace ∈ L := L.sum_mem (fun i _ => mem i i)
  have ht : t ∈ L := L.smul_mem _ trace_mem
  have tr : f N.trace = (n : ℚ) := by
    have e : f N.trace = (N.map f).trace := by simp [Matrix.trace]
    rw [e,normal,Matrix.trace_one,Fintype.card_fin]
  have ft : f t = 1 := by simp [t,tr,nz]
  let T := t • (1 : Matrix (Fin n) (Fin n) K) - N
  refine ⟨t,ht,T,shift_mem L N mem t ht,?_,?_,?_,?_⟩
  · have e : (n : ℚ) • t = N.trace := by simp [t,smul_smul,nz]
    rw [show T = t • 1 - N from rfl,trace_sub,trace_smul,Matrix.trace_one,Fintype.card_fin,
      smul_eq_mul,mul_comm]
    rw [Algebra.smul_def,map_natCast] at e
    exact sub_eq_zero.mpr e
  · intro v nv y
    obtain ⟨g,gy⟩ := transitive N full v nv (-y)
    refine ⟨g,-g t,?_⟩
    unfold T
    rw [apply_shift,sub_mulVec,smul_mulVec,one_mulVec,gy,neg_smul]
    abel
  · unfold T
    rwa [sub_sub_cancel]
  · have sub : Submodule.span ℚ (Set.range fun ij : Fin n × Fin n => T ij.1 ij.2)
        ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨ij,rfl⟩
      have z : T.map f = 0 := by unfold T;rw [apply_shift,ft,one_smul,normal,sub_self]
      exact congrArg (fun U => U ij.1 ij.2) z
    intro bad
    have : f t = 0 := sub bad
    exact one_ne_zero (ft.symm.trans this)

/-- Conversely a new eigenvalue in a rational subspace makes
t I - T a counterexample whenever T satisfies the orbit condition. -/
theorem spectral_necessity (L : Submodule ℚ K)
    (property : HasMatrixCoefficientProperty K (fun z => z ∈ L)) :
  ∀ n : ℕ, ∀ T : Matrix (Fin n) (Fin n) K,
    (∀ i j, T i j ∈ L) → T.trace = 0 →
    (∀ v : Fin n → ℚ, v ≠ 0 → ∀ y : Fin n → ℚ,
      ∃ g : K →ₗ[ℚ] ℚ, ∃ c : ℚ, (T.map g) *ᵥ v + c • v = y) →
    ∀ t ∈ L, (t • (1 : Matrix (Fin n) (Fin n) K) - T).det = 0 →
      t ∈ Submodule.span ℚ (Set.range fun ij : Fin n × Fin n => T ij.1 ij.2) := by
  intro n T mem _ orbit t ht sing
  let N := t • (1 : Matrix (Fin n) (Fin n) K) - T
  obtain ⟨w,v,nw,nv,eq⟩ := property n N (shift_mem L T mem t ht) sing
  rw [← expand] at eq
  have all (g : K →ₗ[ℚ] ℚ) :
      g t * (w ⬝ᵥ v) - w ⬝ᵥ (T.map g) *ᵥ v = 0 := by
    have u := congrArg g eq
    rw [apply_coeff,map_zero] at u
    unfold N at u
    rw [apply_shift,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul] at u
    exact u
  by_contra bad
  obtain ⟨f,ft,hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem bad inferInstance
  have z : T.map f = 0 := by
    ext i j
    have e : T i j ∈ Submodule.span ℚ (Set.range fun ij : Fin n × Fin n => T ij.1 ij.2) :=
      Submodule.subset_span ⟨(i,j),rfl⟩
    have h := Submodule.mem_map_of_mem (f := f) e
    rw [hf,Submodule.mem_bot] at h
    exact h
  have zero : w ⬝ᵥ v = 0 := by
    have s := all f
    rw [z,zero_mulVec,dotProduct_zero,sub_zero] at s
    exact (mul_eq_zero.mp s).resolve_left ft
  apply nw
  apply (dotProductEquiv ℚ (Fin n)).injective
  apply LinearMap.ext
  intro y
  obtain ⟨g,c,rfl⟩ := orbit v nv y
  have h := all g
  rw [zero,mul_zero,zero_sub,neg_eq_zero] at h
  rw [map_zero]
  change w ⬝ᵥ ((T.map g) *ᵥ v + c • v) = 0
  rw [dotProduct_add,dotProduct_smul,h,zero,smul_zero,zero_add]

theorem spectral_sufficiency (h : H1) (L : Submodule ℚ K)
    (spectral :
      ∀ n : ℕ, ∀ T : Matrix (Fin n) (Fin n) K,
        (∀ i j, T i j ∈ L) → T.trace = 0 →
        (∀ v : Fin n → ℚ, v ≠ 0 → ∀ y : Fin n → ℚ,
          ∃ g : K →ₗ[ℚ] ℚ, ∃ c : ℚ, (T.map g) *ᵥ v + c • v = y) →
        ∀ t ∈ L, (t • (1 : Matrix (Fin n) (Fin n) K) - T).det = 0 →
          t ∈ Submodule.span ℚ (Set.range fun ij : Fin n × Fin n => T ij.1 ij.2)) :
    HasMatrixCoefficientProperty K (fun z => z ∈ L) := by
  intro n M mem sing
  by_contra! no
  have full (w v : Fin n → ℚ) (nw : w ≠ 0) (nv : v ≠ 0) :
      (algebraMap ℚ K ∘ w) ⬝ᵥ M *ᵥ (algebraMap ℚ K ∘ v) ≠ 0 := by
    rw [expand]
    exact no w v nw nv
  obtain ⟨f,u⟩ := specialization h M full
  obtain ⟨N,cols,det,normal,nfull⟩ := normalize M L mem sing full f u
  obtain ⟨t,ht,T,ent,tr,orb,e,bad⟩ := center N L cols det f normal nfull
  exact bad (spectral n T ent tr orb t ht e)

theorem criterion (L : Submodule ℚ K) :
    HasMatrixCoefficientProperty K (fun z => z ∈ L) ↔
    ∀ n : ℕ, ∀ T : Matrix (Fin n) (Fin n) K,
      (∀ i j, T i j ∈ L) → T.trace = 0 →
      (∀ v : Fin n → ℚ, v ≠ 0 → ∀ y : Fin n → ℚ,
        ∃ g : K →ₗ[ℚ] ℚ, ∃ c : ℚ, (T.map g) *ᵥ v + c • v = y) →
      ∀ t ∈ L, (t • (1 : Matrix (Fin n) (Fin n) K) - T).det = 0 →
        t ∈ Submodule.span ℚ (Set.range fun ij : Fin n × Fin n => T ij.1 ij.2) :=
  ⟨spectral_necessity L,spectral_sufficiency pencil L⟩

/-- The off-diagonal entries in every column are independent. This
gives a lower bound on the number of parameters after centering. -/
theorem column_bound (T : Matrix (Fin n) (Fin n) K)
    (orbit : ∀ v : Fin n → ℚ, v ≠ 0 → ∀ y : Fin n → ℚ,
      ∃ g : K →ₗ[ℚ] ℚ, ∃ c : ℚ, (T.map g) *ᵥ v + c • v = y)
    (U : Submodule ℚ K) [FiniteDimensional ℚ U] (mem : ∀ i j, T i j ∈ U) :
    n ≤ finrank ℚ U + 1 := by
  by_cases hn : n = 0
  · omega
  let j : Fin n := ⟨0,by omega⟩
  let v : Fin n → ℚ := Pi.single j 1
  have nz : v ≠ 0 := by intro e;simpa [v] using congrFun e j
  let I := {i : Fin n // ¬ i = j}
  let z (i : I) : U := ⟨T i.1 j,mem _ _⟩
  have find (i : I) : ∃ f : Module.Dual ℚ U,
      ∀ l : I, f (z l) = if l = i then 1 else 0 := by
    obtain ⟨g,c,e⟩ := orbit v nz (Pi.single i.val 1)
    refine ⟨g.comp U.subtype,?_⟩
    intro l
    unfold v at e
    rw [mulVec_single_one] at e
    have h := congrFun e l.val
    by_cases eq : l = i
    · subst l
      simpa [z,Pi.single_apply,i.property] using h
    · have ne : l.val ≠ i.val := fun a => eq (Subtype.ext a)
      simpa [z,Pi.single_apply,l.property,ne,eq] using h
  choose f hf using find
  have li := LinearIndependent.of_pairwise_dual_eq_zero_one z f
    (fun i l ne => by change f i (z l) = 0;rw [hf,if_neg ne.symm]) (fun i => by rw [hf,if_pos rfl])
  have size := li.fintype_card_le_finrank
  have e : Fintype.card I = n-1 := by
    unfold I
    rw [Fintype.card_subtype_compl]
    simp
  omega

/-- If T lies on a single rational line, any eigenvalue divided
by the scale is algebraic, with witness the rational characteristic
polynomial. -/
theorem line_ratio (T : Matrix (Fin n) (Fin n) K) (t u : K) (hu : u ≠ 0)
    (mem : ∀ i j, T i j ∈ Submodule.span ℚ {u})
    (sing : (t • (1 : Matrix (Fin n) (Fin n) K) - T).det = 0) :
    IsAlgebraic ℚ (t / u) := by
  choose a ha using fun i j => Submodule.mem_span_singleton.mp (mem i j)
  let A : Matrix (Fin n) (Fin n) ℚ := Matrix.of a
  have rep : u • A.map (algebraMap ℚ K) = T := by
    ext i j
    change u * algebraMap ℚ K (a i j) = T i j
    rw [mul_comm,← Algebra.smul_def,ha]
  have fac : u • ((t/u) • (1 : Matrix (Fin n) (Fin n) K) - A.map (algebraMap ℚ K)) =
      t • 1 - T := by
    rw [smul_sub,rep,smul_smul,mul_div_cancel₀ _ hu]
  rw [← fac,Matrix.det_smul] at sing
  refine ⟨A.charpoly,A.charpoly_monic.ne_zero,?_⟩
  rw [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map,← Matrix.charpoly_map,
    Matrix.eval_charpoly,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal]
  exact (mul_eq_zero.mp sing).resolve_left (pow_ne_zero _ hu)

/-- Any eigenvalue outside the entry span either has an algebraic
ratio with a nonzero element of that span, or the span is at least
two-dimensional. -/
theorem separate (T : Matrix (Fin n) (Fin n) K) (t : K)
    (sing : (t • (1 : Matrix (Fin n) (Fin n) K) - T).det = 0)
    (U : Submodule ℚ K) [FiniteDimensional ℚ U] (mem : ∀ i j, T i j ∈ U)
    (outside : t ∉ U)
    (away : ∀ u ∈ U, u ≠ 0 → ¬ IsAlgebraic ℚ (t/u)) :
    2 ≤ finrank ℚ U := by
  by_contra! small
  obtain ⟨u,gen⟩ := finrank_le_one_iff.mp (show finrank ℚ U ≤ 1 by omega)
  have expr (i j : Fin n) : T i j ∈ Submodule.span ℚ {(u : K)} := by
    obtain ⟨a,e⟩ := gen ⟨T i j,mem i j⟩
    exact Submodule.mem_span_singleton.mpr ⟨a,congrArg Subtype.val e⟩
  by_cases z : (u : K) = 0
  · have eq : T = 0 := by
      ext i j
      simpa [z] using expr i j
    rw [eq,sub_zero,Matrix.det_smul,Matrix.det_one,mul_one] at sing
    exact pow_ne_zero _ (show t ≠ 0 from fun e => outside (e ▸ U.zero_mem)) sing
  · exact away u u.property z (line_ratio T t u z expr sing)

/-- Over a subspace of dimension at most two, only the linear
independence input about algebraic ratios is required. -/
theorem plane (L : Submodule ℚ K) [FiniteDimensional ℚ L] (size : finrank ℚ L ≤ 2)
    (ratios : ∀ t ∈ L, ∀ u ∈ L, u ≠ 0 → IsAlgebraic ℚ (t/u) →
      t ∈ Submodule.span ℚ {u}) :
    HasMatrixCoefficientProperty K (fun z => z ∈ L) := by
  apply (criterion L).mpr
  intro n T mem _ _ t ht sing
  let U := Submodule.span ℚ (Set.range fun ij : Fin n × Fin n => T ij.1 ij.2)
  let _ : FiniteDimensional ℚ U :=
    Module.Finite.span_of_finite ℚ (Set.finite_range (fun ij : Fin n × Fin n => T ij.1 ij.2))
  have sub : U ≤ L := Submodule.span_le.mpr (by rintro _ ⟨ij,rfl⟩;exact mem _ _)
  have ent (i j : Fin n) : T i j ∈ U := Submodule.subset_span ⟨(i,j),rfl⟩
  change t ∈ U
  by_contra bad
  have lt : U < L := lt_of_le_of_ne sub (fun e => bad (e.symm ▸ ht))
  have := Submodule.finrank_lt_finrank_of_lt lt
  have large := separate T t sing U ent bad (by
    intro u hu nz alg
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (ratios t ht u (sub hu) nz alg)
    exact bad (eq ▸ U.smul_mem a hu))
  omega

/-- Two-logarithm consequence of the Baker-Brumer theorem. The span
is rational, so clearing denominators reduces its elements to scaled
logarithms of products of powers. This input still needs formalization. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    let L := Submodule.span ℚ {x : ℂ_[p] | IsPadicLogValue p x}
    ∀ t ∈ L, ∀ u ∈ L, u ≠ 0 → IsAlgebraic ℚ (t/u) → t ∈ Submodule.span ℚ {u}

/-- Open spectral step. Only traceless matrices with the orbit
condition and a multi-dimensional span need to be tested. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    let L := Submodule.span ℚ {x : ℂ_[p] | IsPadicLogValue p x}
    ∀ n : ℕ, ∀ T : Matrix (Fin n) (Fin n) ℂ_[p],
      let U := Submodule.span ℚ (Set.range fun ij : Fin n × Fin n => T ij.1 ij.2)
      U ≤ L → T.trace = 0 → 2 ≤ finrank ℚ U → n ≤ finrank ℚ U + 1 →
      (∀ v : Fin n → ℚ, v ≠ 0 → ∀ y : Fin n → ℚ,
        ∃ g : ℂ_[p] →ₗ[ℚ] ℚ, ∃ c : ℚ, (T.map g) *ᵥ v + c • v = y) →
      ∀ t ∈ L, (∀ u ∈ U, u ≠ 0 → ¬ IsAlgebraic ℚ (t/u)) →
        (t • (1 : Matrix (Fin n) (Fin n) ℂ_[p]) - T).det ≠ 0

theorem padic_span (h : H1) (ratios : H2) (test : H3) (p : ℕ) [Fact p.Prime] :
    HasMatrixCoefficientProperty ℂ_[p]
      (fun z => z ∈ Submodule.span ℚ {x : ℂ_[p] | IsPadicLogValue p x}) := by
  let L := Submodule.span ℚ {x : ℂ_[p] | IsPadicLogValue p x}
  apply spectral_sufficiency h L
  intro n T mem tr orbit t ht sing
  let U := Submodule.span ℚ (Set.range fun ij : Fin n × Fin n => T ij.1 ij.2)
  let _ : FiniteDimensional ℚ U :=
    Module.Finite.span_of_finite ℚ (Set.finite_range (fun ij : Fin n × Fin n => T ij.1 ij.2))
  have sub : U ≤ L := Submodule.span_le.mpr (by rintro _ ⟨ij,rfl⟩;exact mem _ _)
  have ent (i j : Fin n) : T i j ∈ U := Submodule.subset_span ⟨(i,j),rfl⟩
  change t ∈ U
  by_contra bad
  have away (u : ℂ_[p]) (hu : u ∈ U) (nz : u ≠ 0) : ¬ IsAlgebraic ℚ (t/u) := by
    intro alg
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (ratios p t ht u (sub hu) nz alg)
    exact bad (eq ▸ U.smul_mem a hu)
  exact test p n T sub tr (separate T t sing U ent bad away)
    (column_bound T orbit U ent) orbit t ht away sing

/-- A direct application to the original logarithm predicate, when
the entries need at most two independent rational parameters. -/
theorem two_parameters (ratios : H2) (p : ℕ) [Fact p.Prime] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) ℂ_[p])
    (mem : ∀ i j, IsPadicLogValue p (M i j))
    (size : finrank ℚ (Submodule.span ℚ (Set.range fun ij : Fin n × Fin n => M ij.1 ij.2)) ≤ 2)
    (sing : M.det = 0) :
    ∃ w v : Fin n → ℚ, w ≠ 0 ∧ v ≠ 0 ∧
      (∑ i, ∑ j, algebraMap ℚ ℂ_[p] (w i) * M i j * algebraMap ℚ ℂ_[p] (v j)) = 0 := by
  let U := Submodule.span ℚ (Set.range fun ij : Fin n × Fin n => M ij.1 ij.2)
  let _ : FiniteDimensional ℚ U :=
    Module.Finite.span_of_finite ℚ (Set.finite_range (fun ij : Fin n × Fin n => M ij.1 ij.2))
  have sub : U ≤ Submodule.span ℚ {x : ℂ_[p] | IsPadicLogValue p x} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨ij,rfl⟩
    exact Submodule.subset_span (mem _ _)
  exact plane U size (fun t ht u hu => ratios p t (sub ht) u (sub hu)) n M
    (fun i j => Submodule.subset_span ⟨(i,j),rfl⟩) sing

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2408_08178_R1.H2 := by
  intro h ratios test p hp n M mem sing
  exact padic_span h ratios test p n M (fun i j => Submodule.subset_span (mem i j)) sing

end OMA.R_arxiv_2408_08178_R1_H2_R1
